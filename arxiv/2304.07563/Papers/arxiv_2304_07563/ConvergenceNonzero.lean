module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhimin Zhang,
   "Error estimates of invariant-preserving difference schemes for the rotation-two-component
   Camassa--Holm system with small energy", arXiv:2304.07563 (v1),
   https://arxiv.org/abs/2304.07563v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_07563/README.md.
-/

public import Papers.arxiv_2304_07563.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2304_07563.Conservation
import Papers.arxiv_2304_07563.Existence
import Papers.arxiv_2304_07563.GridLemmas
import Papers.arxiv_2304_07563.TruncationError

/-!
# Convergence for the Nonzero-Rotation R2CH Difference Scheme

Unconditional second-order convergence analysis for the two-level coupled nonlinear
invariant-preserving difference scheme for the periodic rotation-two-component Camassa--Holm (R2CH)
system with nonzero rotation parameter ($\Omega > 0$) under the small-energy condition
$c_{10} < \frac{1}{2\Omega} - \kappa$ (`arXiv:2304.07563v1`, Section 4.2):

1. Coercivity of the modified discrete error energy functional
   $G^n = \|e^n\|^2 + |e^n|_1^2 + (1 - 2\Omega\kappa)\|f^n\|^2 - 2\Omega(f^n, f^n U^n)$.
2. Exact 12-term error energy identity $\frac{1}{2\tau}(G^{n+1} - G^n) = \sum_{j=1}^{12} P_j$
   incorporating all four skew-symmetry and summation-by-parts cancellations.
3. Single-step discrete energy inequality and repaired-constant discrete Gronwall convergence
   estimates in $L^2$, $H^1$, and $L^\infty$ (Theorem 4.2, Remark 4.1).
4. Explicit smooth periodic counterexamples documenting Section 4.2 errata (the missing square root
   in Remark 4.1 and non-positive denominators in the printed $c_8$ formula) and non-vacuity
   witnesses (constant small-energy state and non-constant periodic traveling wave).

## Main declarations

- `Papers.arxiv_2304_07563.modifiedErrorEnergy_ge_of_bound`,
  `Papers.arxiv_2304_07563.modifiedErrorEnergy_ge_of_c10`
- `Papers.arxiv_2304_07563.nonzero_rotation_error_energy_identity`,
  `Papers.arxiv_2304_07563.nonzero_rotation_error_energy_step_le`
- `Papers.arxiv_2304_07563.theorem4_2_nonzero_rotation_energy_of_truncationBound`,
  `Papers.arxiv_2304_07563.theorem4_2_nonzero_rotation_of_truncationBound`,
  `Papers.arxiv_2304_07563.theorem4_2_nonzero_rotation`,
  `Papers.arxiv_2304_07563.theorem4_2_nonzero_rotation_sup_of_truncationBound`,
  `Papers.arxiv_2304_07563.theorem4_2_nonzero_rotation_sup`
- `Papers.arxiv_2304_07563.remark4_1_small_energy_iff`,
  `Papers.arxiv_2304_07563.remark4_1_velocity_bound`
- `Papers.arxiv_2304_07563.not_remark4_1_unrooted_velocity_bound`,
  `Papers.arxiv_2304_07563.printed_c8_denominator_neg_example`,
  `Papers.arxiv_2304_07563.printed_c8_denominator_zero_example`
- `Papers.arxiv_2304_07563.nonvacuous_theorem4_2_nonzero_rotation`,
  `Papers.arxiv_2304_07563.nonvacuous_travelingWave_exact_and_scheme`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- : `modifiedErrorEnergy_ge_of_bound`, `modifiedErrorEnergy_ge_of_c10`
- , , , , ,
  , , :
  `nonzero_rotation_error_energy_identity`, `nonzero_rotation_error_energy_step_le`
- : `theorem4_2_nonzero_rotation_energy_of_truncationBound`,
  `theorem4_2_nonzero_rotation_of_truncationBound`, `theorem4_2_nonzero_rotation`,
  `theorem4_2_nonzero_rotation_sup_of_truncationBound`, `theorem4_2_nonzero_rotation_sup`
- , : `remark4_1_small_energy_iff`,
  `remark4_1_velocity_bound`, `not_remark4_1_unrooted_velocity_bound`

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on Section 4.2 constant formulas
(`printed_c8_denominator_neg_example`, `printed_c8_denominator_zero_example`) and Remark 4.1
(`not_remark4_1_unrooted_velocity_bound`).
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### 1. Coercivity of the Modified Discrete Error Energy -/

/-- Pointwise velocity bound $|U_i| \le B$ on $\mathbb{I}_M$ yields the coercivity lower bound
$\|e\|^2 + |e|_1^2 + (1 - 2\Omega(\kappa + B))\|f\|^2 \le G(e, f, U)$ for $h \ge 0$ and
$\Omega \ge 0$. -/
theorem modifiedErrorEnergy_ge_of_bound
    {M : ℕ} {h Ω κ B : ℝ} (hh : 0 ≤ h) (hΩ : 0 ≤ Ω) {e f U : ℤ → ℝ}
    (hU : ∀ i ∈ spatialIdx M, |U i| ≤ B) :
    gridNorm M h e ^ 2 + gridSeminorm1 M h e ^ 2 +
        (1 - 2 * Ω * (κ + B)) * gridNorm M h f ^ 2 ≤
      modifiedErrorEnergy M h Ω κ e f U := by
  have hcubic : gridInner M h f (fun i ↦ f i * U i) ≤ B * gridNorm M h f ^ 2 := by
    rw [gridNorm_sq hh, gridInner_def, gridInner_def, mul_left_comm B h]
    refine mul_le_mul_of_nonneg_left ?_ hh
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hUi : U i ≤ B := (le_abs_self (U i)).trans (hU i hi)
    have hmul := mul_le_mul_of_nonneg_left hUi (mul_self_nonneg (f i))
    linarith [mul_assoc (f i) (f i) (U i), mul_comm (f i * f i) B]
  rw [modifiedErrorEnergy_def]
  have hmul := mul_le_mul_of_nonneg_left hcubic (by linarith : 0 ≤ 2 * Ω)
  linarith

/-- For any classical $L$-periodic solution $(u, \rho)$ of the R2CH system with
$1 - 2\Omega\kappa \ge 0$ and $\Omega \ge 0$, the exact velocity bound $c_{\max} \le c_{10}$ gives
coercivity $\|e^n\|^2 + |e^n|_1^2 + (1 - 2\Omega(\kappa + c_{10}))\|f^n\|^2 \le G^n$. -/
theorem modifiedErrorEnergy_ge_of_c10
    {L T κ σ μ Ω : ℝ} (M : ℕ) {N : ℕ} (hL : 0 < L) (hT : 0 < T) (hΩ : 0 ≤ Ω)
    (hΩκ : 0 ≤ 1 - 2 * Ω * κ) {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (huEx : IsMixedContDiff 3 1 T uEx) (hρEx : IsMixedContDiff 1 1 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx)
    (e f : ℕ → ℤ → ℝ) {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M
    let τ := timeStep T N
    gridNorm M h (e n) ^ 2 + gridSeminorm1 M h (e n) ^ 2 +
        (1 - 2 * Ω * (κ + c10Val L Ω κ u0 ρ0)) * gridNorm M h (f n) ^ 2 ≤
      modifiedErrorEnergy M h Ω κ (e n) (f n) (exactGridU h τ uEx n) := by
  intro h τ
  have hh : 0 ≤ h := by dsimp only [h]; rw [gridStep_def]; positivity
  have hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ uEx (x, t)) L := fun t ht ↦
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).1
  have hcmax_le : cMaxVal L T uEx ≤ c10Val L Ω κ u0 ρ0 :=
    cMaxVal_le_c10Val hL hT hΩκ huEx hρEx hsol
  refine modifiedErrorEnergy_ge_of_bound hh hΩ fun i _ ↦ ?_
  exact (abs_exactGridU_le (M := M) hL hT.le huEx hperu hn i).trans hcmax_le

/-! ### 2. Exact 12-Term Error Energy Identity -/

private lemma gridInner_eq_of_eq_on_spatialIdx {M : ℕ} (h : ℝ) {a b v : ℤ → ℝ}
    (hab : ∀ i ∈ spatialIdx M, a i = b i) :
    gridInner M h a v = gridInner M h b v := by
  rw [gridInner_def, gridInner_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hab i hi]

private lemma periodic_sub {M : ℕ} {a b : ℤ → ℝ}
    (ha : Function.Periodic a (M : ℤ)) (hb : Function.Periodic b (M : ℤ)) :
    Function.Periodic (fun i ↦ a i - b i) (M : ℤ) := fun i ↦ by
  dsimp only; rw [ha i, hb i]

private lemma periodic_mul {M : ℕ} {a b : ℤ → ℝ}
    (ha : Function.Periodic a (M : ℤ)) (hb : Function.Periodic b (M : ℤ)) :
    Function.Periodic (fun i ↦ a i * b i) (M : ℤ) := fun i ↦ by
  dsimp only; rw [ha i, hb i]

/-- Exact 12-term error energy identity (`arXiv:2304.07563v1`, Section 4.2, equation (3.42)):
for $h \ge 0$, $M$-periodic grid sequences $(U, \Pi)$ and $(u, \rho)$ satisfying the difference
scheme step at level $n$, the errors $e = U - u$ and $f = \Pi - \rho$ satisfy
$\frac{1}{2\tau}(G^{n+1} - G^n) = \sum_{j=1}^{12} P_j$. -/
theorem nonzero_rotation_error_energy_identity
    {M : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) {U PiGrid u ρ : ℕ → ℤ → ℝ} {n : ℕ}
    (hstep : IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n)
    (hUn : Function.Periodic (U n) (M : ℤ)) (hUn1 : Function.Periodic (U (n + 1)) (M : ℤ))
    (hPin : Function.Periodic (PiGrid n) (M : ℤ))
    (hPin1 : Function.Periodic (PiGrid (n + 1)) (M : ℤ))
    (hun : Function.Periodic (u n) (M : ℤ)) (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ)) (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ)) :
    let e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
    let f : ℕ → ℤ → ℝ := fun k i ↦ PiGrid k i - ρ k i
    let em := timeAvg e n
    let fm := timeAvg f n
    let Um := timeAvg U n
    let Pim := timeAvg PiGrid n
    (1 / (2 * τ)) *
        (modifiedErrorEnergy M h Ω κ (e (n + 1)) (f (n + 1)) (U (n + 1)) -
          modifiedErrorEnergy M h Ω κ (e n) (f n) (U n)) =
      -gridInner M h (fun i ↦ em i * centralFirstDiff h Um i) em +
        gridInner M h (fun i ↦ em i * Um i) (centralFirstDiff h em) +
        σ * gridInner M h (centralSecondDiff h em) (fun i ↦ centralFirstDiff h Um i * em i) -
        σ * gridInner M h (fun i ↦ centralSecondDiff h em i * Um i) (centralFirstDiff h em) -
        (1 - 2 * Ω * κ) * gridInner M h (fun i ↦ fm i * centralFirstDiff h Pim i) em -
        (1 - 2 * Ω * κ) * gridInner M h (centralFirstDiff h (fun j ↦ fm j * Um j)) fm +
        gridInner M h (truncResidualQ h τ κ σ μ Ω U PiGrid n) em +
        (1 - 2 * Ω * κ) * gridInner M h (truncResidualR h τ U PiGrid n) fm +
        2 * Ω * gridInner M h
          (fun i ↦ fm i * centralFirstDiff h (fun j ↦ Pim j * Um j) i) em -
        2 * Ω * gridInner M h (truncResidualR h τ U PiGrid n) (fun i ↦ fm i * Um i) -
        Ω * gridInner M h (fun i ↦ f n i * f (n + 1) i) (timeDiff τ U n) -
        (Ω / 2) * gridInner M h (fun i ↦ f (n + 1) i - f n i)
          (fun i ↦ (f (n + 1) i - f n i) * timeDiff τ U n i) := by
  intro e f em fm Um Pim
  set um := timeAvg u n
  set ρm := timeAvg ρ n
  have hUm_per : Function.Periodic Um (M : ℤ) := periodic_timeAvg hUn hUn1
  have hPim_per : Function.Periodic Pim (M : ℤ) := periodic_timeAvg hPin hPin1
  have hum_per : Function.Periodic um (M : ℤ) := periodic_timeAvg hun hun1
  have hρm_per : Function.Periodic ρm (M : ℤ) := periodic_timeAvg hρn hρn1
  have hen_per : Function.Periodic (e n) (M : ℤ) := periodic_sub hUn hun
  have hen1_per : Function.Periodic (e (n + 1)) (M : ℤ) := periodic_sub hUn1 hun1
  have hfn_per : Function.Periodic (f n) (M : ℤ) := periodic_sub hPin hρn
  have hfn1_per : Function.Periodic (f (n + 1)) (M : ℤ) := periodic_sub hPin1 hρn1
  have hem_per : Function.Periodic em (M : ℤ) := periodic_timeAvg hen_per hen1_per
  have hfm_per : Function.Periodic fm (M : ℤ) := periodic_timeAvg hfn_per hfn1_per
  have hdet_per : Function.Periodic (timeDiff τ e n) (M : ℤ) := periodic_timeDiff τ hen_per hen1_per
  have hem_sub : ∀ i : ℤ, em i = Um i - um i := fun i ↦ by
    simp only [em, Um, um, e, timeAvg_apply]; ring
  have hfm_sub : ∀ i : ℤ, fm i = Pim i - ρm i := fun i ↦ by
    simp only [fm, Pim, ρm, f, timeAvg_apply]; ring
  rw [isDifferenceSchemeStep_def] at hstep
  have hmom_pt : ∀ i ∈ spatialIdx M,
      (timeDiff τ e n i - centralSecondDiff h (timeDiff τ e n) i -
        κ * centralFirstDiff h em i +
        3 * (psiOp h Um Um i - psiOp h um um i) -
        3 * σ * (psiOp h (centralSecondDiff h Um) Um i -
          psiOp h (centralSecondDiff h um) um i) +
        μ * centralFirstDiff h (centralSecondDiff h em) i +
        (1 - 2 * Ω * κ) * (Pim i * centralFirstDiff h Pim i -
          ρm i * centralFirstDiff h ρm i) -
        2 * Ω * (Pim i * centralFirstDiff h (fun j ↦ Pim j * Um j) i -
          ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i)) =
      truncResidualQ h τ κ σ μ Ω U PiGrid n i := by
    intro i hi
    have hs1 := hstep.1 i hi
    have htd : timeDiff τ e n i = timeDiff τ U n i - timeDiff τ u n i := by
      simp only [e, timeDiff_apply]; ring
    have hd2td : centralSecondDiff h (timeDiff τ e n) i =
        centralSecondDiff h (timeDiff τ U n) i - centralSecondDiff h (timeDiff τ u n) i := by
      rw [centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def]
      simp only [e, timeDiff_apply, smul_eq_mul]; ring
    have hd1em : centralFirstDiff h em i =
        centralFirstDiff h Um i - centralFirstDiff h um i := by
      rw [centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def,
        hem_sub (i + 1), hem_sub (i - 1)]; simp only [smul_eq_mul]; ring
    have hd3em : centralFirstDiff h (centralSecondDiff h em) i =
        centralFirstDiff h (centralSecondDiff h Um) i -
          centralFirstDiff h (centralSecondDiff h um) i := by
      have hd2em : ∀ j : ℤ, centralSecondDiff h em j =
          centralSecondDiff h Um j - centralSecondDiff h um j := fun j ↦ by
        rw [centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def,
          hem_sub (j + 1), hem_sub j, hem_sub (j - 1)]; simp only [smul_eq_mul]; ring
      rw [centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def,
        hd2em (i + 1), hd2em (i - 1)]; simp only [smul_eq_mul]; ring
    rw [truncResidualQ_apply, spatialMomOp_apply]
    rw [spatialMomOp_apply] at hs1
    change _ = timeDiff τ U n i - centralSecondDiff h (timeDiff τ U n) i +
      (-κ * centralFirstDiff h Um i + 3 * psiOp h Um Um i -
        3 * σ * psiOp h (centralSecondDiff h Um) Um i +
        μ * centralFirstDiff h (centralSecondDiff h Um) i +
        (1 - 2 * Ω * κ) * Pim i * centralFirstDiff h Pim i -
        2 * Ω * Pim i * centralFirstDiff h (fun j ↦ Pim j * Um j) i)
    linear_combination -hs1 + htd - hd2td - κ * hd1em + μ * hd3em
  have hcont_pt : ∀ i ∈ spatialIdx M,
      (timeDiff τ f n i +
        (centralFirstDiff h (fun j ↦ Pim j * Um j) i -
          centralFirstDiff h (fun j ↦ ρm j * um j) i)) =
      truncResidualR h τ U PiGrid n i := by
    intro i hi
    have hs2 := hstep.2 i hi
    have htd : timeDiff τ f n i = timeDiff τ PiGrid n i - timeDiff τ ρ n i := by
      simp only [f, timeDiff_apply]; ring
    rw [truncResidualR_apply]
    change _ = timeDiff τ PiGrid n i + centralFirstDiff h (fun j ↦ Pim j * Um j) i
    linear_combination -hs2 + htd
  have hmom_in := gridInner_eq_of_eq_on_spatialIdx h hmom_pt (v := em)
  rw [gridInner_sub_left, gridInner_add_left, gridInner_add_left, gridInner_sub_left,
    gridInner_add_left, gridInner_sub_left, gridInner_sub_left,
    gridInner_timeDiff_timeAvg hh τ e n,
    gridInner_centralSecondDiff_eq_neg_gradInner h hdet_per hem_per,
    gradInner_timeDiff_timeAvg hh τ e n,
    gridInner_smul_left, gridInner_centralFirstDiff_self h hem_per,
    gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
    gridInner_centralFirstDiff_centralSecondDiff_self h hem_per,
    gridInner_smul_left, gridInner_smul_left] at hmom_in
  have hpsi1 := psiOp_error_inner h hUm_per hum_per hem_sub
  have hpsi2 := psiOp_secondDiff_error_inner h hUm_per hum_per hem_sub
  have hrho := rho_grad_error_inner h hPim_per hρm_per hem_per hfm_sub
  have hrot := rot_flux_error_inner h hPim_per hρm_per hUm_per hum_per hfm_sub hem_sub
  have hcont1 := gridInner_eq_of_eq_on_spatialIdx h hcont_pt (v := fm)
  rw [gridInner_add_left, gridInner_timeDiff_timeAvg hh τ f n] at hcont1
  have hflux1 := flux_error_inner M h hfm_sub hem_sub fm
  have hcont2 := gridInner_eq_of_eq_on_spatialIdx h hcont_pt (v := fun i ↦ fm i * Um i)
  rw [gridInner_add_left, lemma2_3_timeDiff_inner_mul M h τ f U n] at hcont2
  have hflux2 := flux_error_inner M h hfm_sub hem_sub (fun i ↦ fm i * Um i)
  have hPiem_per := periodic_mul hPim_per hem_per
  have hfmem_per := periodic_mul hfm_per hem_per
  have hfmUm_per := periodic_mul hfm_per hUm_per
  have hcan1 : gridInner M h fm (centralFirstDiff h (fun j ↦ Pim j * em j)) =
      gridInner M h (centralFirstDiff h (fun j ↦ Pim j * em j)) fm := gridInner_comm M h _ _
  have hcan2 : gridInner M h fm (centralFirstDiff h (fun j ↦ fm j * em j)) =
      gridInner M h (centralFirstDiff h (fun j ↦ fm j * em j)) fm := gridInner_comm M h _ _
  have hcan3 : gridInner M h (centralFirstDiff h (fun j ↦ Pim j * em j)) (fun i ↦ fm i * Um i) =
      -gridInner M h (fun i ↦ Pim i * centralFirstDiff h (fun j ↦ fm j * Um j) i) em := by
    rw [gridInner_centralFirstDiff_skew h hPiem_per hfmUm_per]
    congr 1; rw [gridInner_def, gridInner_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcan4 : gridInner M h (centralFirstDiff h (fun j ↦ fm j * em j)) (fun i ↦ fm i * Um i) =
      -gridInner M h (fun i ↦ fm i * centralFirstDiff h (fun j ↦ fm j * Um j) i) em := by
    rw [gridInner_centralFirstDiff_skew h hfmem_per hfmUm_per]
    congr 1; rw [gridInner_def, gridInner_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcan5 : gridInner M h (centralFirstDiff h (fun j ↦ fm j * Um j))
      (fun i ↦ fm i * Um i) = 0 := gridInner_centralFirstDiff_self h hfmUm_per
  have hcomm_f : gridInner M h (fun i ↦ f (n + 1) i * f n i) (timeDiff τ U n) =
      gridInner M h (fun i ↦ f n i * f (n + 1) i) (timeDiff τ U n) := by
    rw [gridInner_def, gridInner_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [modifiedErrorEnergy_def, modifiedErrorEnergy_def]
  linear_combination hmom_in + 3 * hpsi1 + 3 * σ * hpsi2 + (1 - 2 * Ω * κ) * hrho +
    2 * Ω * hrot + (1 - 2 * Ω * κ) * hcont1 + (1 - 2 * Ω * κ) * hflux1 -
    2 * Ω * hcont2 - 2 * Ω * hflux2 + (1 - 2 * Ω * κ) * hcan1 - (1 - 2 * Ω * κ) * hcan2 +
    2 * Ω * hcan3 - 2 * Ω * hcan4 + 2 * Ω * hcan5 - Ω * hcomm_f

/-! ### 3. Single-Step Energy Inequality and Repaired Constants -/

private lemma c4Repaired_ge_half {σ Ω κ c0 cMax : ℝ} (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω)
    (hΩκ : 0 ≤ 1 - 2 * Ω * κ) (hc0 : 0 ≤ c0) (hcMax : 0 ≤ cMax) :
    (1 / 2 : ℝ) ≤ c4Repaired σ Ω κ c0 cMax := by
  rw [c4Repaired_def]
  have h1 : 0 ≤ σ * c0 := mul_nonneg hσ hc0
  have h2 : 0 ≤ (1 - 2 * Ω * κ) * c0 := mul_nonneg hΩκ hc0
  have h3 : 0 ≤ Ω * c0 * (c0 + cMax) := mul_nonneg (mul_nonneg hΩ hc0) (add_nonneg hc0 hcMax)
  linarith

private lemma c5Repaired_nonneg {σ c0 : ℝ} (hσ : 0 ≤ σ) (hc0 : 0 ≤ c0) :
    0 ≤ c5Repaired σ c0 := by
  rw [c5Repaired_def]; positivity

private lemma c6Repaired_nonneg {Ω κ c0 cMax : ℝ} (hΩ : 0 ≤ Ω) (hΩκ : 0 ≤ 1 - 2 * Ω * κ)
    (hc0 : 0 ≤ c0) (hcMax : 0 ≤ cMax) :
    0 ≤ c6Repaired Ω κ c0 cMax := by
  rw [c6Repaired_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (2 * c0 + 1) * (1 - 2 * Ω * κ) := by
    exact mul_nonneg (by linarith) hΩκ
  have h2 : 0 ≤ Ω * (c0 * (c0 + cMax) + cMax) :=
    mul_nonneg hΩ (add_nonneg (mul_nonneg hc0 (add_nonneg hc0 hcMax)) hcMax)
  linarith

private lemma c7Repaired_ge_half (Ω κ cMax : ℝ) :
    (1 / 2 : ℝ) ≤ c7Repaired Ω κ cMax := by
  rw [c7Repaired_def]
  linarith [le_max_left (1 : ℝ) (1 - 2 * Ω * κ + 2 * Ω * cMax)]

private lemma c8Repaired_ge_quarter {σ Ω κ c0 cMax c10 : ℝ} (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω)
    (hΩκ : 0 ≤ 1 - 2 * Ω * κ) (hc0 : 0 ≤ c0) (hcMax : 0 ≤ cMax) :
    (1 / 4 : ℝ) ≤ c8Repaired Ω κ c0 c10 (c4Repaired σ Ω κ c0 cMax)
      (c5Repaired σ c0) (c6Repaired Ω κ c0 cMax) := by
  rw [c8Repaired_def]
  have hc4 := c4Repaired_ge_half hσ hΩ hΩκ hc0 hcMax
  have hle := le_max_left (c4Repaired σ Ω κ c0 cMax)
    (max (c5Repaired σ c0)
      ((c6Repaired Ω κ c0 cMax + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10))))
  linarith

private lemma mul_le_half_sq_add (a b : ℝ) : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma scaled_mul_le_half_sq_add {C : ℝ} (hC : 0 ≤ C) (a b : ℝ) :
    C * a * b ≤ (1 / 2 : ℝ) * C * (a ^ 2 + b ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (mul_le_half_sq_add a b) hC
  linarith

private lemma nonzero_rotation_step_mid_le
    {M : ℕ} {h τ κ σ μ Ω c0 cMax : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω)
    (hΩκ : 0 ≤ 1 - 2 * Ω * κ) (hc0 : 0 ≤ c0) (hcMax : 0 ≤ cMax)
    {U PiG u ρ : ℕ → ℤ → ℝ} {n : ℕ}
    (hstep : IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n)
    (hUn : Function.Periodic (U n) (M : ℤ)) (hUn1 : Function.Periodic (U (n + 1)) (M : ℤ))
    (hPin : Function.Periodic (PiG n) (M : ℤ)) (hPin1 : Function.Periodic (PiG (n + 1)) (M : ℤ))
    (hun : Function.Periodic (u n) (M : ℤ)) (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ)) (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ))
    (hUm_bd : ∀ i : ℤ, |timeAvg U n i| ≤ cMax)
    (hd1Um_bd : ∀ i : ℤ, |centralFirstDiff h (timeAvg U n) i| ≤ c0)
    (hbdUm_bd : ∀ i : ℤ, |backwardDiff h (timeAvg U n) i| ≤ c0)
    (hbdd1Um_bd : ∀ i : ℤ, |backwardDiff h (centralFirstDiff h (timeAvg U n)) i| ≤ c0)
    (hd1Pim_bd : ∀ i : ℤ, |centralFirstDiff h (timeAvg PiG n) i| ≤ c0)
    (hd1Prod_bd : ∀ i : ℤ,
      |centralFirstDiff h (fun j ↦ timeAvg PiG n j * timeAvg U n j) i| ≤ c0 * (c0 + cMax))
    (hdtU_bd : ∀ i : ℤ, |timeDiff τ U n i| ≤ c0) :
    let e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
    let f : ℕ → ℤ → ℝ := fun k i ↦ PiG k i - ρ k i
    (1 / (2 * τ)) *
        (modifiedErrorEnergy M h Ω κ (e (n + 1)) (f (n + 1)) (U (n + 1)) -
          modifiedErrorEnergy M h Ω κ (e n) (f n) (U n)) ≤
      c4Repaired σ Ω κ c0 cMax * gridNorm M h (timeAvg e n) ^ 2 +
        c5Repaired σ c0 * gridSeminorm1 M h (timeAvg e n) ^ 2 +
        c6Repaired Ω κ c0 cMax * gridNorm M h (timeAvg f n) ^ 2 +
        (3 / 2 : ℝ) * c0 * Ω * (gridNorm M h (f n) ^ 2 + gridNorm M h (f (n + 1)) ^ 2) +
        (1 / 2 : ℝ) * gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG n) ^ 2 +
        (1 / 2 : ℝ) * (1 - 2 * Ω * κ + 2 * Ω * cMax) *
          gridNorm M h (truncResidualR h τ U PiG n) ^ 2 := by
  intro e f
  set em := timeAvg e n; set fm := timeAvg f n
  set Um := timeAvg U n; set Pim := timeAvg PiG n
  set Q := truncResidualQ h τ κ σ μ Ω U PiG n
  set R := truncResidualR h τ U PiG n
  have hUm_per : Function.Periodic Um (M : ℤ) := periodic_timeAvg hUn hUn1
  have hem_per : Function.Periodic em (M : ℤ) :=
    periodic_timeAvg (periodic_sub hUn hun) (periodic_sub hUn1 hun1)
  have hfm_per : Function.Periodic fm (M : ℤ) :=
    periodic_timeAvg (periodic_sub hPin hρn) (periodic_sub hPin1 hρn1)
  have hid := nonzero_rotation_error_energy_identity hh.le hstep hUn hUn1 hPin hPin1
    hun hun1 hρn hρn1
  change (1 / (2 * τ)) * _ = _ at hid
  have hP1 : -gridInner M h (fun i ↦ em i * centralFirstDiff h Um i) em ≤
      c0 * gridNorm M h em ^ 2 := by
    have h1 := (neg_le_abs _).trans (abs_gridInner_mul_le (M := M) hh.le em
      (centralFirstDiff h Um) em hd1Um_bd)
    linarith [sq (gridNorm M h em)]
  have hP2 : gridInner M h (fun i ↦ em i * Um i) (centralFirstDiff h em) ≤
      (c0 / 2) * gridNorm M h em ^ 2 :=
    (le_abs_self _).trans (gridInner_mul_centralFirstDiff_le hh hem_per hUm_per hbdUm_bd)
  have hP3 : σ * gridInner M h (centralSecondDiff h em)
        (fun i ↦ centralFirstDiff h Um i * em i) ≤
      (3 / 2 : ℝ) * σ * c0 * gridSeminorm1 M h em ^ 2 +
        (1 / 2 : ℝ) * σ * c0 * gridNorm M h em ^ 2 := by
    have h1 := j3_inner_le hσ hh hem_per hUm_per hd1Um_bd hbdd1Um_bd
    have h2 := scaled_mul_le_half_sq_add (mul_nonneg hσ hc0)
      (gridSeminorm1 M h em) (gridNorm M h em)
    linarith
  have hP4 : -σ * gridInner M h (fun i ↦ centralSecondDiff h em i * Um i)
        (centralFirstDiff h em) ≤
      (σ * c0 / 2) * gridSeminorm1 M h em ^ 2 :=
    j4_inner_le hσ hh hem_per hUm_per hbdUm_bd
  have hP5 : -(1 - 2 * Ω * κ) * gridInner M h (fun i ↦ fm i * centralFirstDiff h Pim i) em ≤
      (1 / 2 : ℝ) * (1 - 2 * Ω * κ) * c0 * (gridNorm M h fm ^ 2 + gridNorm M h em ^ 2) := by
    have h1 := ((neg_le_abs _).trans (abs_gridInner_mul_le (M := M) hh.le fm
      (centralFirstDiff h Pim) em hd1Pim_bd)).trans
      (scaled_mul_le_half_sq_add hc0 (gridNorm M h fm) (gridNorm M h em))
    have h2 := mul_le_mul_of_nonneg_left h1 hΩκ
    linarith
  have hP6 : -(1 - 2 * Ω * κ) *
        gridInner M h (centralFirstDiff h (fun j ↦ fm j * Um j)) fm ≤
      (1 / 2 : ℝ) * (1 - 2 * Ω * κ) * c0 * gridNorm M h fm ^ 2 := by
    have hskew : -gridInner M h (centralFirstDiff h (fun j ↦ fm j * Um j)) fm =
        gridInner M h (fun j ↦ fm j * Um j) (centralFirstDiff h fm) := by
      rw [gridInner_centralFirstDiff_skew h (periodic_mul hfm_per hUm_per) hfm_per, neg_neg]
    have h1 := (le_abs_self _).trans (gridInner_mul_centralFirstDiff_le hh hfm_per hUm_per hbdUm_bd)
    have h2 := mul_le_mul_of_nonneg_left h1 hΩκ
    rw [← hskew] at h2; linarith
  have hP7 : gridInner M h Q em ≤ (1 / 2 : ℝ) * gridNorm M h Q ^ 2 +
      (1 / 2 : ℝ) * gridNorm M h em ^ 2 := by
    have h1 := ((le_abs_self _).trans (abs_gridInner_le (M := M) hh.le Q em)).trans
      (mul_le_half_sq_add (gridNorm M h Q) (gridNorm M h em))
    linarith
  have hP8 : (1 - 2 * Ω * κ) * gridInner M h R fm ≤
      (1 / 2 : ℝ) * (1 - 2 * Ω * κ) * (gridNorm M h R ^ 2 + gridNorm M h fm ^ 2) := by
    have h1 := ((le_abs_self _).trans (abs_gridInner_le (M := M) hh.le R fm)).trans
      (mul_le_half_sq_add (gridNorm M h R) (gridNorm M h fm))
    exact (mul_le_mul_of_nonneg_left h1 hΩκ).trans_eq (by ring)
  have hP9 : 2 * Ω * gridInner M h
        (fun i ↦ fm i * centralFirstDiff h (fun j ↦ Pim j * Um j) i) em ≤
      Ω * c0 * (c0 + cMax) * (gridNorm M h fm ^ 2 + gridNorm M h em ^ 2) := by
    have h1 := ((le_abs_self _).trans (abs_gridInner_mul_le (M := M) hh.le fm
      (centralFirstDiff h (fun j ↦ Pim j * Um j)) em hd1Prod_bd)).trans
      (scaled_mul_le_half_sq_add (mul_nonneg hc0 (add_nonneg hc0 hcMax))
        (gridNorm M h fm) (gridNorm M h em))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * Ω)
    linarith
  have hP10 : -2 * Ω * gridInner M h R (fun i ↦ fm i * Um i) ≤
      Ω * cMax * (gridNorm M h R ^ 2 + gridNorm M h fm ^ 2) := by
    have h1 : -gridInner M h R (fun i ↦ fm i * Um i) ≤
        cMax * gridNorm M h fm * gridNorm M h R := by
      rw [gridInner_comm]
      exact (neg_le_abs _).trans (abs_gridInner_mul_le (M := M) hh.le fm Um R hUm_bd)
    have h2 := h1.trans (scaled_mul_le_half_sq_add hcMax (gridNorm M h fm) (gridNorm M h R))
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * Ω)
    linarith
  have hP11 : -Ω * gridInner M h (fun i ↦ f n i * f (n + 1) i) (timeDiff τ U n) ≤
      (1 / 2 : ℝ) * c0 * Ω * (gridNorm M h (f n) ^ 2 + gridNorm M h (f (n + 1)) ^ 2) := by
    have hrew : gridInner M h (fun i ↦ f n i * f (n + 1) i) (timeDiff τ U n) =
        gridInner M h (fun i ↦ f n i * timeDiff τ U n i) (f (n + 1)) := by
      rw [gridInner_def, gridInner_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : -gridInner M h (fun i ↦ f n i * f (n + 1) i) (timeDiff τ U n) ≤
        c0 * gridNorm M h (f n) * gridNorm M h (f (n + 1)) := by
      rw [hrew]
      exact (neg_le_abs _).trans (abs_gridInner_mul_le (M := M) hh.le (f n) (timeDiff τ U n)
        (f (n + 1)) hdtU_bd)
    have h2 := h1.trans
      (scaled_mul_le_half_sq_add hc0 (gridNorm M h (f n)) (gridNorm M h (f (n + 1))))
    have h3 := mul_le_mul_of_nonneg_left h2 hΩ
    linarith
  have hP12 : -(Ω / 2) * gridInner M h (fun i ↦ f (n + 1) i - f n i)
        (fun i ↦ (f (n + 1) i - f n i) * timeDiff τ U n i) ≤
      c0 * Ω * (gridNorm M h (f n) ^ 2 + gridNorm M h (f (n + 1)) ^ 2) := by
    have h1 : -gridInner M h (fun i ↦ f (n + 1) i - f n i)
          (fun i ↦ (f (n + 1) i - f n i) * timeDiff τ U n i) ≤
        c0 * gridNorm M h (fun i ↦ f (n + 1) i - f n i) ^ 2 := by
      rw [gridInner_comm]
      have habs := (neg_le_abs _).trans (abs_gridInner_mul_le (M := M) hh.le
        (fun i ↦ f (n + 1) i - f n i) (timeDiff τ U n) (fun i ↦ f (n + 1) i - f n i) hdtU_bd)
      linarith [sq (gridNorm M h (fun i ↦ f (n + 1) i - f n i))]
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (gridNorm_sub_sq_le hh.le (f (n + 1)) (f n)) hc0)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Ω / 2)
    linarith
  rw [hid, c4Repaired_def, c5Repaired_def, c6Repaired_def]
  linarith

/-- Single-step discrete error energy inequality for the nonzero-rotation scheme:
$\frac{1}{2\tau}(G^{n+1} - G^n) \le c_8^R (G^n + G^{n+1}) + c_7^R (\|Q^{n+1/2}\|^2 +
\|R^{n+1/2}\|^2)$ using the repaired constants `c4Repaired`--`c8Repaired`. -/
theorem nonzero_rotation_error_energy_step_le
    {L T κ σ μ Ω : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M)
    (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω) (hΩκ : 0 ≤ 1 - 2 * Ω * κ)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hcoer : 0 < 1 - 2 * Ω * (κ + c10Val L Ω κ u0 ρ0))
    (huEx : IsMixedContDiff 3 1 T uEx) (hρEx : IsMixedContDiff 1 1 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx)
    {u ρ : ℕ → ℤ → ℝ} {n : ℕ} (hn : n < N)
    (hstep : IsDifferenceSchemeStep M (gridStep L M) (timeStep T N) κ σ μ Ω u ρ n)
    (hun : Function.Periodic (u n) (M : ℤ)) (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ)) (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ)) :
    let h := gridStep L M
    let τ := timeStep T N
    let U := exactGridU h τ uEx
    let PiG := exactGridRho h τ ρEx
    let e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
    let f : ℕ → ℤ → ℝ := fun k i ↦ PiG k i - ρ k i
    let c0 := c0Val L T uEx ρEx
    let cMax := cMaxVal L T uEx
    let c10 := c10Val L Ω κ u0 ρ0
    let c4R := c4Repaired σ Ω κ c0 cMax
    let c5R := c5Repaired σ c0
    let c6R := c6Repaired Ω κ c0 cMax
    let c7R := c7Repaired Ω κ cMax
    let c8R := c8Repaired Ω κ c0 c10 c4R c5R c6R
    (1 / (2 * τ)) *
        (modifiedErrorEnergy M h Ω κ (e (n + 1)) (f (n + 1)) (U (n + 1)) -
          modifiedErrorEnergy M h Ω κ (e n) (f n) (U n)) ≤
      c8R * (modifiedErrorEnergy M h Ω κ (e n) (f n) (U n) +
        modifiedErrorEnergy M h Ω κ (e (n + 1)) (f (n + 1)) (U (n + 1))) +
      c7R * (gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG n) ^ 2 +
        gridNorm M h (truncResidualR h τ U PiG n) ^ 2) := by
  intro h τ U PiG e f c0 cMax c10 c4R c5R c6R c7R c8R
  have hh : 0 < h := gridStep_pos hL hM
  have hc0 : 0 ≤ c0 := c0Val_nonneg hL.le hT.le uEx ρEx
  have hcMax : 0 ≤ cMax := cMaxVal_nonneg hL.le hT.le uEx
  have hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ uEx (x, t)) L := fun t ht ↦
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).1
  have hperρ : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρEx (x, t)) L := fun t ht ↦
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).2
  have hsum12 := nonzero_rotation_step_mid_le hh hσ hΩ hΩκ hc0 hcMax hstep
    (periodic_exactGridU hM hperu hT.le hn.le) (periodic_exactGridU hM hperu hT.le hn)
    (periodic_exactGridRho hM hperρ hT.le hn.le) (periodic_exactGridRho hM hperρ hT.le hn)
    hun hun1 hρn hρn1
    (abs_timeAvg_exactGridU_le hL hT.le huEx hperu hn)
    (abs_centralFirstDiff_timeAvg_exactGridU_le (p := 2) hL hT.le hM huEx hperu hn)
    (abs_backwardDiff_timeAvg_exactGridU_le (p := 2) hL hT.le hM huEx hperu hn)
    (abs_backwardDiff_centralFirstDiff_timeAvg_exactGridU_le (p := 1) hL hT.le hM huEx hperu hn)
    (abs_centralFirstDiff_timeAvg_exactGridRho_le (p := 0) hL hT.le hM hρEx hperρ hn)
    (abs_centralFirstDiff_mul_timeAvg_le (p₁ := 2) (p₂ := 0) hL hT.le hM huEx hρEx hperu hperρ hn)
    (abs_timeDiff_exactGridU_le (q := 0) hL hT huEx hperu hn)
  have hQ_c7 : (1 / 2 : ℝ) * gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG n) ^ 2 ≤
      c7R * gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG n) ^ 2 :=
    mul_le_mul_of_nonneg_right (c7Repaired_ge_half Ω κ cMax) (sq_nonneg _)
  have hR_c7 : (1 / 2 : ℝ) * (1 - 2 * Ω * κ + 2 * Ω * cMax) *
        gridNorm M h (truncResidualR h τ U PiG n) ^ 2 ≤
      c7R * gridNorm M h (truncResidualR h τ U PiG n) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    dsimp only [c7R]; rw [c7Repaired_def]
    linarith [le_max_right (1 : ℝ) (1 - 2 * Ω * κ + 2 * Ω * cMax)]
  have hc4_nn : 0 ≤ c4R := by linarith [c4Repaired_ge_half hσ hΩ hΩκ hc0 hcMax]
  have hc5_nn : 0 ≤ c5R := c5Repaired_nonneg hσ hc0
  have hc6_nn : 0 ≤ c6R := c6Repaired_nonneg hΩ hΩκ hc0 hcMax
  have hmid_e := mul_le_mul_of_nonneg_left (gridNorm_timeAvg_sq_le (M := M) hh.le e n) hc4_nn
  have hmid_g := mul_le_mul_of_nonneg_left (gridSeminorm1_timeAvg_sq_le (M := M) hh.le e n) hc5_nn
  have hmid_f := mul_le_mul_of_nonneg_left (gridNorm_timeAvg_sq_le (M := M) hh.le f n) hc6_nn
  have hc8_c4 : c4R / 2 ≤ c8R := by
    dsimp only [c8R]; rw [c8Repaired_def]
    linarith [le_max_left c4R (max c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10))))]
  have hc8_c5 : c5R / 2 ≤ c8R := by
    dsimp only [c8R]; rw [c8Repaired_def]
    linarith [(le_max_left c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10)))).trans
      (le_max_right c4R (max c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10)))))]
  have hc8_c6 : (1 / 2 : ℝ) * (c6R + 3 * c0 * Ω) ≤ c8R * (1 - 2 * Ω * (κ + c10)) := by
    have hdiv : (1 / 2 : ℝ) * ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10))) ≤ c8R := by
      dsimp only [c8R]; rw [c8Repaired_def]
      linarith [(le_max_right c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10)))).trans
        (le_max_right c4R (max c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10)))))]
    have hmul := mul_le_mul_of_nonneg_right hdiv hcoer.le
    rw [mul_assoc, div_mul_cancel₀ _ hcoer.ne'] at hmul
    exact hmul
  have hc8_nn : 0 ≤ c8R := by linarith [c8Repaired_ge_quarter (c10 := c10) hσ hΩ hΩκ hc0 hcMax]
  have hGn := mul_le_mul_of_nonneg_left
    (modifiedErrorEnergy_ge_of_c10 M hL hT hΩ hΩκ huEx hρEx hsol e f hn.le) hc8_nn
  have hGn1 := mul_le_mul_of_nonneg_left
    (modifiedErrorEnergy_ge_of_c10 M hL hT hΩ hΩκ huEx hρEx hsol e f hn) hc8_nn
  have hcomp_n : (c4R / 2) * gridNorm M h (e n) ^ 2 + (c5R / 2) * gridSeminorm1 M h (e n) ^ 2 +
        (1 / 2 : ℝ) * (c6R + 3 * c0 * Ω) * gridNorm M h (f n) ^ 2 ≤
      c8R * modifiedErrorEnergy M h Ω κ (e n) (f n) (U n) := by
    have h1 := mul_le_mul_of_nonneg_right hc8_c4 (sq_nonneg (gridNorm M h (e n)))
    have h2 := mul_le_mul_of_nonneg_right hc8_c5 (sq_nonneg (gridSeminorm1 M h (e n)))
    have h3 := mul_le_mul_of_nonneg_right hc8_c6 (sq_nonneg (gridNorm M h (f n)))
    linarith
  have hcomp_n1 : (c4R / 2) * gridNorm M h (e (n + 1)) ^ 2 +
        (c5R / 2) * gridSeminorm1 M h (e (n + 1)) ^ 2 +
        (1 / 2 : ℝ) * (c6R + 3 * c0 * Ω) * gridNorm M h (f (n + 1)) ^ 2 ≤
      c8R * modifiedErrorEnergy M h Ω κ (e (n + 1)) (f (n + 1)) (U (n + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hc8_c4 (sq_nonneg (gridNorm M h (e (n + 1))))
    have h2 := mul_le_mul_of_nonneg_right hc8_c5 (sq_nonneg (gridSeminorm1 M h (e (n + 1))))
    have h3 := mul_le_mul_of_nonneg_right hc8_c6 (sq_nonneg (gridNorm M h (f (n + 1))))
    linarith
  linarith

/-! ### 4. Theorem 4.2: Second-Order Convergence for Nonzero Rotation -/

private lemma eq_zero_of_periodic_zero_on_spatialIdx {M : ℕ} (hM : 0 < M) {v : ℤ → ℝ}
    (hv : Function.Periodic v (M : ℤ)) (hzero : ∀ i ∈ spatialIdx M, v i = 0) (i : ℤ) :
    v i = 0 := by
  set q : ℤ := (i - 1) / (M : ℤ)
  set r : ℤ := ((i - 1) % (M : ℤ)) + 1
  have hpos : (0 : ℤ) < (M : ℤ) := by omega
  have hr_mem : r ∈ spatialIdx M := by
    rw [mem_spatialIdx]; dsimp only [r]
    have hnn := Int.emod_nonneg (i - 1) hpos.ne'
    have hlt := Int.emod_lt_of_pos (i - 1) hpos
    omega
  have hi_decomp : r + q * (M : ℤ) = i := by
    dsimp only [q, r]; linarith [Int.emod_add_mul_ediv (i - 1) (M : ℤ)]
  have hvq := hv.int_mul q r
  simp only [Int.cast_id] at hvq
  rw [← hi_decomp, hvq, hzero r hr_mem]

private lemma coercivity_pos_of_lt {Ω κ c10 : ℝ} (hΩ : 0 < Ω) (h : c10 < 1 / (2 * Ω) - κ) :
    0 < 1 - 2 * Ω * (κ + c10) := by
  have h1 : κ + c10 < 1 / (2 * Ω) := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * Ω)
  rw [mul_one_div_cancel (by positivity : (2 * Ω) ≠ 0)] at h2
  linarith

/-- Modified error energy bound $G^n \le (c_9^R)^2 (\tau^2 + h^2)^2$ for all $n \le N$ given a
local truncation error bound `HasTruncationBound` and time-step restriction $6 c_8^R \tau \le 1$. -/
theorem theorem4_2_nonzero_rotation_energy_of_truncationBound
    {L T κ σ μ Ω c1 : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    (hσ : 0 ≤ σ) (hΩ : 0 < Ω) (hΩκ : 0 < 1 - 2 * Ω * κ) (hc1 : 0 ≤ c1)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hc10 : c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ)
    (huEx : IsMixedContDiff 3 1 T uEx) (hρEx : IsMixedContDiff 1 1 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx)
    {u ρ : ℕ → ℤ → ℝ}
    (hnum : IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ)
    (htrunc : HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ Ω c1
      (exactGridU (gridStep L M) (timeStep T N) uEx)
      (exactGridRho (gridStep L M) (timeStep T N) ρEx))
    (htau : 6 * c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
      (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
      (c5Repaired σ (c0Val L T uEx ρEx))
      (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx)) * timeStep T N ≤ 1)
    {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M; let τ := timeStep T N
    let U := exactGridU h τ uEx; let PiG := exactGridRho h τ ρEx
    let c0 := c0Val L T uEx ρEx; let cMax := cMaxVal L T uEx; let c10 := c10Val L Ω κ u0 ρ0
    let c9R := c9Repaired L T c1 (c7Repaired Ω κ cMax)
      (c8Repaired Ω κ c0 c10 (c4Repaired σ Ω κ c0 cMax)
        (c5Repaired σ c0) (c6Repaired Ω κ c0 cMax))
    modifiedErrorEnergy M h Ω κ (fun i ↦ U n i - u n i) (fun i ↦ PiG n i - ρ n i) (U n) ≤
      c9R ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
  intro h τ U PiG c0 cMax c10 c9R
  set e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
  set f : ℕ → ℤ → ℝ := fun k i ↦ PiG k i - ρ k i
  set c7R := c7Repaired Ω κ cMax
  set c8R := c8Repaired Ω κ c0 c10 (c4Repaired σ Ω κ c0 cMax)
    (c5Repaired σ c0) (c6Repaired Ω κ c0 cMax)
  have hh : 0 < h := gridStep_pos hL hM
  have hτ : 0 < τ := timeStep_pos hT hN
  have hc0 : 0 ≤ c0 := c0Val_nonneg hL.le hT.le uEx ρEx
  have hcMax : 0 ≤ cMax := cMaxVal_nonneg hL.le hT.le uEx
  have hcoer : 0 < 1 - 2 * Ω * (κ + c10) := coercivity_pos_of_lt hΩ hc10
  have hc7_pos : 0 < c7R := by linarith [c7Repaired_ge_half Ω κ cMax]
  have hc8_pos : 0 < c8R := by
    linarith [c8Repaired_ge_quarter (c10 := c10) hσ hΩ.le hΩκ.le hc0 hcMax]
  have hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ uEx (x, t)) L := fun t ht ↦
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).1
  have hperρ : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρEx (x, t)) L := fun t ht ↦
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).2
  have hinit_ex := ((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.1
  rcases (isDifferenceSchemeSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hnum with
    ⟨hsteps, hinit_num, hper_num⟩
  rw [hasTruncationBound_def] at htrunc
  set G : ℕ → ℝ := fun k ↦ modifiedErrorEnergy M h Ω κ (e k) (f k) (U k)
  have hG_nn : ∀ k ≤ N, 0 ≤ G k := fun k hk ↦ by
    have hge := modifiedErrorEnergy_ge_of_c10 M hL hT hΩ.le hΩκ.le huEx hρEx hsol e f hk
    have hterm : 0 ≤ (1 - 2 * Ω * (κ + c10)) * gridNorm M h (f k) ^ 2 :=
      mul_nonneg hcoer.le (sq_nonneg _)
    linarith [sq_nonneg (gridNorm M h (e k)), sq_nonneg (gridSeminorm1 M h (e k))]
  have hG0 : G 0 = 0 := by
    have he0_per : Function.Periodic (e 0) (M : ℤ) :=
      periodic_sub (periodic_exactGridU hM hperu hT.le (Nat.zero_le N))
        (hper_num 0 (Nat.zero_le N)).1
    have hf0_per : Function.Periodic (f 0) (M : ℤ) :=
      periodic_sub (periodic_exactGridRho hM hperρ hT.le (Nat.zero_le N))
        (hper_num 0 (Nat.zero_le N)).2
    have he0_all : ∀ i : ℤ, e 0 i = 0 := eq_zero_of_periodic_zero_on_spatialIdx hM he0_per
      fun i hi ↦ by
        simp only [e, U, exactGridU_apply, timeNode_apply, Nat.cast_zero, zero_mul]
        rw [(hinit_ex (gridNode h i)).1, (hinit_num i hi).1, sub_self]
    have hf0_all : ∀ i : ℤ, f 0 i = 0 := eq_zero_of_periodic_zero_on_spatialIdx hM hf0_per
      fun i hi ↦ by
        simp only [f, PiG, exactGridRho_apply, timeNode_apply, Nat.cast_zero, zero_mul]
        rw [(hinit_ex (gridNode h i)).2, (hinit_num i hi).2, sub_self]
    have hne0 : gridNorm M h (e 0) = 0 := (gridNorm_eq_zero_iff hh).mpr fun i _ ↦ he0_all i
    have hnf0 : gridNorm M h (f 0) = 0 := (gridNorm_eq_zero_iff hh).mpr fun i _ ↦ hf0_all i
    have hge0 : gridSeminorm1 M h (e 0) ^ 2 = 0 := by
      rw [gridSeminorm1_sq hh.le, gradInner_def]
      have hb0 : ∀ i : ℤ, backwardDiff h (e 0) i = 0 := fun i ↦ by
        rw [backwardDiff_def, he0_all i, he0_all (i - 1), sub_self, smul_zero]
      simp only [hb0, mul_zero, Finset.sum_const_zero]
    have hcub0 : gridInner M h (f 0) (fun i ↦ f 0 i * U 0 i) = 0 := by
      rw [gridInner_def]
      simp only [hf0_all, zero_mul, Finset.sum_const_zero, mul_zero]
    dsimp only [G]; rw [modifiedErrorEnergy_def, hne0, hnf0, hge0, hcub0]; ring
  have hG_step : ∀ k < N,
      G (k + 1) ≤ (1 + 6 * c8R * τ) * G k + 6 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2 := by
    intro k hk
    have hstep_le := nonzero_rotation_error_energy_step_le hL hT hM hσ hΩ.le hΩκ.le hcoer
      huEx hρEx hsol hk (hsteps k hk) (hper_num k hk.le).1 (hper_num (k + 1) hk).1
      (hper_num k hk.le).2 (hper_num (k + 1) hk).2
    change (1 / (2 * τ)) * (G (k + 1) - G k) ≤
      c8R * (G k + G (k + 1)) +
        c7R * (gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG k) ^ 2 +
          gridNorm M h (truncResidualR h τ U PiG k) ^ 2) at hstep_le
    have hC_nn : 0 ≤ c1 * (τ ^ 2 + h ^ 2) := mul_nonneg hc1 (by positivity)
    have hQ2 : gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG k) ^ 2 ≤
        L * (c1 * (τ ^ 2 + h ^ 2)) ^ 2 :=
      gridNorm_sq_le_of_pointwise hL.le hM hC_nn fun i hi ↦ (htrunc k hk i hi).1
    have hR2 : gridNorm M h (truncResidualR h τ U PiG k) ^ 2 ≤
        L * (c1 * (τ ^ 2 + h ^ 2)) ^ 2 :=
      gridNorm_sq_le_of_pointwise hL.le hM hC_nn fun i hi ↦ (htrunc k hk i hi).2
    have hmul2τ := mul_le_mul_of_nonneg_left hstep_le (by positivity : 0 ≤ 2 * τ)
    have hcancel : (2 * τ) * ((1 / (2 * τ)) * (G (k + 1) - G k)) = G (k + 1) - G k := by
      field_simp [hτ.ne']
    rw [hcancel] at hmul2τ
    have h1 : (1 - 2 * c8R * τ) * G (k + 1) ≤
        (1 + 2 * c8R * τ) * G k + 4 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2 := by
      have hQR : gridNorm M h (truncResidualQ h τ κ σ μ Ω U PiG k) ^ 2 +
            gridNorm M h (truncResidualR h τ U PiG k) ^ 2 ≤
          2 * L * c1 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hQR (by positivity : 0 ≤ 2 * τ * c7R)]
    have hden_pos : 0 < 1 - 2 * c8R * τ := by linarith
    have hGk_nn : 0 ≤ G k := hG_nn k hk.le
    have hA : (1 + 2 * c8R * τ) * G k ≤
        (1 - 2 * c8R * τ) * ((1 + 6 * c8R * τ) * G k) := by
      have hcoeff : 1 + 2 * c8R * τ ≤ (1 - 2 * c8R * τ) * (1 + 6 * c8R * τ) := by
        nlinarith [mul_pos hc8_pos hτ]
      exact (mul_le_mul_of_nonneg_right hcoeff hGk_nn).trans_eq (mul_assoc _ _ _)
    have hB : 4 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2 ≤
        (1 - 2 * c8R * τ) * (6 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2) := by
      have hterm_nn : 0 ≤ c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2 := by positivity
      nlinarith
    have hcomb : (1 - 2 * c8R * τ) * G (k + 1) ≤
        (1 - 2 * c8R * τ) * ((1 + 6 * c8R * τ) * G k +
          6 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2) := by linarith
    exact le_of_mul_le_mul_left hcomb hden_pos
  have ha_pos : 0 < 6 * c8R * τ := by positivity
  have hb_nn : 0 ≤ 6 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2 := by positivity
  have hgron := discrete_gronwall_zero_init ha_pos hb_nn hG0.le hG_step hn
  have hexp_le : Real.exp ((n : ℝ) * (6 * c8R * τ)) ≤ Real.exp (6 * c8R * T) := by
    refine Real.exp_le_exp.mpr ?_
    have hnN : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    have hmul := mul_le_mul_of_nonneg_right hnN ha_pos.le
    have hNT : (N : ℝ) * (6 * c8R * τ) = 6 * c8R * T := by
      calc (N : ℝ) * (6 * c8R * τ) = 6 * c8R * ((N : ℝ) * τ) := by ring
        _ = 6 * c8R * T := by rw [timeStep_mul_nat T hN]
    linarith
  have hratio : (6 * c7R * c1 ^ 2 * L * τ * (τ ^ 2 + h ^ 2) ^ 2) / (6 * c8R * τ) =
      c1 ^ 2 * (L * (c7R / c8R)) * (τ ^ 2 + h ^ 2) ^ 2 := by
    field_simp [hc8_pos.ne', hτ.ne']
  have hc9_sq : c9R ^ 2 = c1 ^ 2 * Real.exp (6 * c8R * T) * (L * (c7R / c8R)) := by
    change c9Repaired L T c1 c7R c8R ^ 2 = _
    rw [c9Repaired_def, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hL.le (div_nonneg hc7_pos.le hc8_pos.le)), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (3 * c8R * T) = 6 * c8R * T by push_cast; ring]
  have hstep_final := hgron.trans
    (mul_le_mul_of_nonneg_right hexp_le (div_nonneg hb_nn ha_pos.le))
  rw [hratio] at hstep_final
  rw [hc9_sq]
  linarith

/-- **Theorem 4.2** (`arXiv:2304.07563v1`, , with repaired constants
`c4Repaired`--`c9Repaired`) given an explicit local truncation error bound: for all $n \le N$,
$\|e^n\| \le c_9^R (\tau^2 + h^2)$, $|e^n|_1 \le c_9^R (\tau^2 + h^2)$, and
$\|f^n\| \le \frac{c_9^R}{\sqrt{1 - 2\Omega(\kappa + c_{10})}}(\tau^2 + h^2)$. -/
theorem theorem4_2_nonzero_rotation_of_truncationBound
    {L T κ σ μ Ω c1 : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    (hσ : 0 ≤ σ) (hΩ : 0 < Ω) (hΩκ : 0 < 1 - 2 * Ω * κ) (hc1 : 0 ≤ c1)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hc10 : c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ)
    (huEx : IsMixedContDiff 3 1 T uEx) (hρEx : IsMixedContDiff 1 1 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx)
    {u ρ : ℕ → ℤ → ℝ}
    (hnum : IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ)
    (htrunc : HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ Ω c1
      (exactGridU (gridStep L M) (timeStep T N) uEx)
      (exactGridRho (gridStep L M) (timeStep T N) ρEx))
    (htau : 6 * c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
      (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
      (c5Repaired σ (c0Val L T uEx ρEx))
      (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx)) * timeStep T N ≤ 1)
    {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M; let τ := timeStep T N
    let e : ℕ → ℤ → ℝ := fun k i ↦ exactGridU h τ uEx k i - u k i
    let f : ℕ → ℤ → ℝ := fun k i ↦ exactGridRho h τ ρEx k i - ρ k i
    let c9R := c9Repaired L T c1 (c7Repaired Ω κ (cMaxVal L T uEx))
      (c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
        (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
        (c5Repaired σ (c0Val L T uEx ρEx))
        (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx)))
    gridNorm M h (e n) ≤ c9R * (τ ^ 2 + h ^ 2) ∧
      gridSeminorm1 M h (e n) ≤ c9R * (τ ^ 2 + h ^ 2) ∧
      gridNorm M h (f n) ≤
        (c9R / Real.sqrt (1 - 2 * Ω * (κ + c10Val L Ω κ u0 ρ0))) * (τ ^ 2 + h ^ 2) := by
  intro h τ e f c9R
  set c10 := c10Val L Ω κ u0 ρ0
  have hcoer : 0 < 1 - 2 * Ω * (κ + c10) := coercivity_pos_of_lt hΩ hc10
  have hG_le := theorem4_2_nonzero_rotation_energy_of_truncationBound hL hT hM hN hσ hΩ hΩκ hc1
    hc10 huEx hρEx hsol hnum htrunc htau hn
  have hG_ge := modifiedErrorEnergy_ge_of_c10 M hL hT hΩ.le hΩκ.le huEx hρEx hsol e f hn
  have htot : gridNorm M h (e n) ^ 2 + gridSeminorm1 M h (e n) ^ 2 +
        (1 - 2 * Ω * (κ + c10)) * gridNorm M h (f n) ^ 2 ≤
      c9R ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := hG_ge.trans hG_le
  have hc9_nn : 0 ≤ c9R := by dsimp only [c9R]; rw [c9Repaired_def]; positivity
  have hrhs_nn : 0 ≤ c9R * (τ ^ 2 + h ^ 2) := mul_nonneg hc9_nn (by positivity)
  have hnorm_e : gridNorm M h (e n) ≤ c9R * (τ ^ 2 + h ^ 2) := by
    have hsq : gridNorm M h (e n) ^ 2 ≤ (c9R * (τ ^ 2 + h ^ 2)) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (gridSeminorm1 M h (e n)),
        mul_nonneg hcoer.le (sq_nonneg (gridNorm M h (f n)))]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hrhs_nn)
  have hsemi_e : gridSeminorm1 M h (e n) ≤ c9R * (τ ^ 2 + h ^ 2) := by
    have hsq : gridSeminorm1 M h (e n) ^ 2 ≤ (c9R * (τ ^ 2 + h ^ 2)) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (gridNorm M h (e n)),
        mul_nonneg hcoer.le (sq_nonneg (gridNorm M h (f n)))]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hrhs_nn)
  have hnorm_f : gridNorm M h (f n) ≤
      (c9R / Real.sqrt (1 - 2 * Ω * (κ + c10))) * (τ ^ 2 + h ^ 2) := by
    have hsq_coef : (1 - 2 * Ω * (κ + c10)) * gridNorm M h (f n) ^ 2 ≤
        c9R ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (gridNorm M h (e n)), sq_nonneg (gridSeminorm1 M h (e n))]
    have hsq : gridNorm M h (f n) ^ 2 ≤
        ((c9R / Real.sqrt (1 - 2 * Ω * (κ + c10))) * (τ ^ 2 + h ^ 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hcoer.le, div_mul_eq_mul_div, le_div_iff₀ hcoer]
      linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))
  exact ⟨hnorm_e, hsemi_e, hnorm_f⟩

/-- End-to-end **Theorem 4.2** (`arXiv:2304.07563v1`, , repaired constants):
for any classical $L$-periodic R2CH solution $(u_{\text{ex}}, \rho_{\text{ex}}) \in C^{5,3} \times
C^{3,3}$ satisfying the small-energy condition $c_{10} < \frac{1}{2\Omega} - \kappa$, there exists
a mesh-independent constant $c_1 \ge 0$ such that every numerical solution $(u, \rho)$ with
$6 c_8^R \tau \le 1$ satisfies the second-order $L^2$ and $H^1$ error estimates uniformly for all
$n \le N$. -/
theorem theorem4_2_nonzero_rotation
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T) (hσ : 0 ≤ σ) (hΩ : 0 < Ω)
    (hΩκ : 0 < 1 - 2 * Ω * κ) {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hc10 : c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ)
    (huEx : IsMixedContDiff 5 3 T uEx) (hρEx : IsMixedContDiff 3 3 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx) :
    let c8R := c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
      (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
      (c5Repaired σ (c0Val L T uEx ρEx))
      (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
    ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      6 * c8R * timeStep T N ≤ 1 →
      ∀ u ρ : ℕ → ℤ → ℝ,
        IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ →
        ∀ n ≤ N,
          let h := gridStep L M; let τ := timeStep T N
          let c9R := c9Repaired L T c1 (c7Repaired Ω κ (cMaxVal L T uEx)) c8R
          gridNorm M h (fun i ↦ exactGridU h τ uEx n i - u n i) ≤ c9R * (τ ^ 2 + h ^ 2) ∧
            gridSeminorm1 M h (fun i ↦ exactGridU h τ uEx n i - u n i) ≤
              c9R * (τ ^ 2 + h ^ 2) ∧
            gridNorm M h (fun i ↦ exactGridRho h τ ρEx n i - ρ n i) ≤
              (c9R / Real.sqrt (1 - 2 * Ω * (κ + c10Val L Ω κ u0 ρ0))) * (τ ^ 2 + h ^ 2) := by
  intro c8R
  obtain ⟨c1, hc1, htrunc_all⟩ := exists_truncation_error_bound hL hT huEx hρEx hsol
  refine ⟨c1, hc1, fun M N hM hN htau u ρ hnum n hn ↦ ?_⟩
  exact theorem4_2_nonzero_rotation_of_truncationBound hL hT hM hN hσ hΩ hΩκ hc1 hc10
    (huEx.mono (by decide) (by decide)) (hρEx.mono (by decide) (by decide))
    hsol hnum (htrunc_all M N hM hN) htau hn

/-- $L^\infty$ velocity error corollary of Theorem 4.2 via the discrete periodic Sobolev embedding
`lemma2_2_gridSupNorm_sq_le`: $\|e^n\|_\infty \le \sqrt{1 + 1/L} \cdot c_9^R (\tau^2 + h^2)$. -/
theorem theorem4_2_nonzero_rotation_sup_of_truncationBound
    {L T κ σ μ Ω c1 : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    (hσ : 0 ≤ σ) (hΩ : 0 < Ω) (hΩκ : 0 < 1 - 2 * Ω * κ) (hc1 : 0 ≤ c1)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hc10 : c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ)
    (huEx : IsMixedContDiff 3 1 T uEx) (hρEx : IsMixedContDiff 1 1 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx)
    {u ρ : ℕ → ℤ → ℝ}
    (hnum : IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ)
    (htrunc : HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ Ω c1
      (exactGridU (gridStep L M) (timeStep T N) uEx)
      (exactGridRho (gridStep L M) (timeStep T N) ρEx))
    (htau : 6 * c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
      (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
      (c5Repaired σ (c0Val L T uEx ρEx))
      (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx)) * timeStep T N ≤ 1)
    {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M; let τ := timeStep T N
    let c9R := c9Repaired L T c1 (c7Repaired Ω κ (cMaxVal L T uEx))
      (c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
        (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
        (c5Repaired σ (c0Val L T uEx ρEx))
        (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx)))
    gridSupNorm M (fun i ↦ exactGridU h τ uEx n i - u n i) ≤
      Real.sqrt (1 + 1 / L) * c9R * (τ ^ 2 + h ^ 2) := by
  intro h τ c9R
  set e : ℕ → ℤ → ℝ := fun k i ↦ exactGridU h τ uEx k i - u k i
  set f : ℕ → ℤ → ℝ := fun k i ↦ exactGridRho h τ ρEx k i - ρ k i
  set c10 := c10Val L Ω κ u0 ρ0
  have hcoer : 0 < 1 - 2 * Ω * (κ + c10) := coercivity_pos_of_lt hΩ hc10
  have hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ uEx (x, t)) L := fun t ht ↦
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).1
  have hper_un : Function.Periodic (u n) (M : ℤ) :=
    (((isDifferenceSchemeSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hnum).2.2 n hn).1
  have hen_per : Function.Periodic (e n) (M : ℤ) :=
    periodic_sub (periodic_exactGridU hM hperu hT.le hn) hper_un
  have hsob := lemma2_2_gridSupNorm_sq_le hM hL zero_lt_one hen_per
  have hG_le := theorem4_2_nonzero_rotation_energy_of_truncationBound hL hT hM hN hσ hΩ hΩκ hc1
    hc10 huEx hρEx hsol hnum htrunc htau hn
  have hG_ge := modifiedErrorEnergy_ge_of_c10 M hL hT hΩ.le hΩκ.le huEx hρEx hsol e f hn
  have hH1 : gridNorm M h (e n) ^ 2 + gridSeminorm1 M h (e n) ^ 2 ≤
      c9R ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
    have hfn : 0 ≤ (1 - 2 * Ω * (κ + c10)) * gridNorm M h (f n) ^ 2 :=
      mul_nonneg hcoer.le (sq_nonneg _)
    linarith [hG_ge.trans hG_le]
  have hsq : gridSupNorm M (e n) ^ 2 ≤ (Real.sqrt (1 + 1 / L) * c9R * (τ ^ 2 + h ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + 1 / L)]
    have h1 : 1 * gridSeminorm1 M h (e n) ^ 2 + (1 / 1 + 1 / L) * gridNorm M h (e n) ^ 2 ≤
        (1 + 1 / L) * (gridNorm M h (e n) ^ 2 + gridSeminorm1 M h (e n) ^ 2) := by
      have hL_inv : 0 ≤ 1 / L := by positivity
      nlinarith [sq_nonneg (gridSeminorm1 M h (e n))]
    exact hsob.trans (h1.trans (by nlinarith [show 0 ≤ 1 + 1 / L by positivity]))
  have hc9_nn : 0 ≤ c9R := by dsimp only [c9R]; rw [c9Repaired_def]; positivity
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

/-- End-to-end discrete $L^\infty$ velocity error corollary of Theorem 4.2
(`arXiv:2304.07563v1`, , repaired constants): for any smooth $L$-periodic
classical R2CH solution $(u_{\text{ex}}, \rho_{\text{ex}}) \in C^{5,3} \times C^{3,3}$ with
$c_{10} < \frac{1}{2\Omega} - \kappa$, there exists a mesh-independent constant $c_1 \ge 0$ such
that every numerical solution with $6 c_8^R \tau \le 1$ satisfies
$\|e^n\|_\infty \le \sqrt{1 + 1/L} \cdot c_9^R (\tau^2 + h^2)$ for all $n \le N$. -/
theorem theorem4_2_nonzero_rotation_sup
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T) (hσ : 0 ≤ σ) (hΩ : 0 < Ω)
    (hΩκ : 0 < 1 - 2 * Ω * κ) {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hc10 : c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ)
    (huEx : IsMixedContDiff 5 3 T uEx) (hρEx : IsMixedContDiff 3 3 T ρEx)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx) :
    let c8R := c8Repaired Ω κ (c0Val L T uEx ρEx) (c10Val L Ω κ u0 ρ0)
      (c4Repaired σ Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
      (c5Repaired σ (c0Val L T uEx ρEx))
      (c6Repaired Ω κ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
    ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      6 * c8R * timeStep T N ≤ 1 →
      ∀ u ρ : ℕ → ℤ → ℝ,
        IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ →
        ∀ n ≤ N,
          let h := gridStep L M; let τ := timeStep T N
          let c9R := c9Repaired L T c1 (c7Repaired Ω κ (cMaxVal L T uEx)) c8R
          gridSupNorm M (fun i ↦ exactGridU h τ uEx n i - u n i) ≤
            Real.sqrt (1 + 1 / L) * c9R * (τ ^ 2 + h ^ 2) := by
  intro c8R
  obtain ⟨c1, hc1, htrunc_all⟩ := exists_truncation_error_bound hL hT huEx hρEx hsol
  refine ⟨c1, hc1, fun M N hM hN htau u ρ hnum n hn ↦ ?_⟩
  exact theorem4_2_nonzero_rotation_sup_of_truncationBound hL hT hM hN hσ hΩ hΩκ hc1 hc10
    (huEx.mono (by decide) (by decide)) (hρEx.mono (by decide) (by decide))
    hsol hnum (htrunc_all M N hM hN) htau hn

/-! ### 5. Remark 4.1: Small-Energy Equivalence and Velocity Bound -/

/-- **Remark 4.1** (`arXiv:2304.07563v1`, ): for $L > 0$, $\Omega > 0$,
and $1 - 2\Omega\kappa > 0$, the small-energy condition $c_{10} < \frac{1}{2\Omega} - \kappa$ is
equivalent to $E(0) < \big(\frac{1 - 2\Omega\kappa}{2\Omega}\big)^2 \cdot
\frac{\sqrt{1 + 4L^2} - 1}{4L}$. -/
theorem remark4_1_small_energy_iff
    {L Ω κ : ℝ} (hL : 0 < L) (hΩ : 0 < Ω) (hΩκ : 0 < 1 - 2 * Ω * κ) (u0 ρ0 : ℝ → ℝ) :
    c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ ↔
      contEnergy L Ω κ u0 ρ0 <
        ((1 - 2 * Ω * κ) / (2 * Ω)) ^ 2 * ((Real.sqrt (1 + 4 * L ^ 2) - 1) / (4 * L)) := by
  set S : ℝ := Real.sqrt (1 + 4 * L ^ 2)
  set A : ℝ := (1 + S) / L
  set B : ℝ := (1 - 2 * Ω * κ) / (2 * Ω)
  have hS_sq : S ^ 2 = 1 + 4 * L ^ 2 := Real.sq_sqrt (by positivity)
  have hA_pos : 0 < A := by dsimp only [A, S]; positivity
  have hB_pos : 0 < B := div_pos hΩκ (by positivity)
  have hB_eq : 1 / (2 * Ω) - κ = B := by dsimp only [B]; field_simp [hΩ.ne']
  have hE0_nn : 0 ≤ contEnergy L Ω κ u0 ρ0 := contEnergy_nonneg hL.le hΩκ.le u0 ρ0
  have hA_inv : ((S - 1) / (4 * L)) = A⁻¹ := by
    have hS1_ne : 1 + S ≠ 0 := by positivity
    dsimp only [A]
    field_simp [hL.ne', hS1_ne]
    linear_combination hS_sq
  rw [c10Val_def, hB_eq]
  change Real.sqrt (A * contEnergy L Ω κ u0 ρ0) < B ↔
    contEnergy L Ω κ u0 ρ0 < B ^ 2 * ((S - 1) / (4 * L))
  rw [hA_inv, Real.sqrt_lt' hB_pos, show B ^ 2 * A⁻¹ = B ^ 2 / A from div_eq_mul_inv _ _,
    lt_div_iff₀' hA_pos]

/-- **Remark 4.1** velocity bound: under the hypotheses of `cMaxVal_le_c10Val` and the small-energy
condition $c_{10} < \frac{1}{2\Omega} - \kappa$, the exact fluid velocity satisfies
$c_{\max} < \frac{1}{2\Omega} - \kappa$. -/
theorem remark4_1_velocity_bound
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T) (hΩκ : 0 ≤ 1 - 2 * Ω * κ)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 3 1 T u) (hρ : IsMixedContDiff 1 1 T ρ)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ)
    (hc10 : c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ) :
    cMaxVal L T u < 1 / (2 * Ω) - κ :=
  (cMaxVal_le_c10Val hL hT hΩκ hu hρ hsol).trans_lt hc10

/-! ### 6. Section 4.2 Errata Counterexamples -/

private lemma supOnBox_const {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (a : ℝ) :
    supOnBox L T (fun _ ↦ a) = |a| := by
  rw [supOnBox_def]
  have himg : (fun _ : ℝ × ℝ ↦ |a|) '' boxLT L T = {|a|} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨(0, 0), mem_boxLT.mpr ⟨⟨le_rfl, hL⟩, ⟨le_rfl, hT⟩⟩, rfl⟩
  rw [himg, csSup_singleton]

private lemma contEnergy_const {L Ω κ a b : ℝ} :
    contEnergy L Ω κ (fun _ ↦ a) (fun _ ↦ b) =
      (1 / 2 : ℝ) * (L * (a ^ 2 + (1 - 2 * Ω * κ) * (b - 1) ^ 2)) := by
  rw [contEnergy_def]
  have hder : ∀ x : ℝ, deriv (fun _ : ℝ ↦ a) x = 0 := fun _ ↦ deriv_const _ _
  simp only [hder, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma c0Val_const {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (a b : ℝ) :
    c0Val L T (fun _ ↦ a) (fun _ ↦ b) = |b| := by
  have hx : ∀ k : ℕ, k ≠ 0 → ∀ c : ℝ,
      (fun xt : ℝ × ℝ ↦ partialX k (fun _ ↦ c) xt.1 xt.2) = fun _ ↦ 0 := fun k hk c ↦
    funext fun xt ↦ by simp [partialX_apply, iteratedDeriv_const, hk]
  have ht : ∀ c : ℝ,
      (fun xt : ℝ × ℝ ↦ partialT 1 T (fun _ ↦ c) xt.1 xt.2) = fun _ ↦ 0 := fun c ↦
    funext fun xt ↦ by simp [partialT_apply, iteratedDerivWithin_const]
  rw [c0Val_def, hx 1 (by decide) a, hx 2 (by decide) a, ht a, hx 1 (by decide) b,
    supOnBox_const hL hT 0, supOnBox_const hL hT b, abs_zero]
  simp only [max_eq_left (abs_nonneg b), max_eq_right (abs_nonneg b)]

/-- Counterexample to the un-rooted velocity inequality printed in Remark 4.1: the exact smooth
periodic constant solution
$u \equiv \frac{1}{10}$, $\rho \equiv 1$ on $L = 1, T = 1$ with $\kappa = 0, \sigma = 1, \mu = 0,
\Omega = \frac{1}{8}$ satisfies every standing hypothesis and $c_{10} < \frac{1}{2\Omega} - \kappa$,
yet violates $c_{\max} < \frac{1 + \sqrt{1 + 4L^2}}{L} E(0)$. -/
theorem not_remark4_1_unrooted_velocity_bound :
    let L : ℝ := 1
    let T : ℝ := 1
    let κ : ℝ := 0
    let σ : ℝ := 1
    let μ : ℝ := 0
    let Ω : ℝ := 1 / 8
    let u0 : ℝ → ℝ := fun _ ↦ 1 / 10
    let ρ0 : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ × ℝ → ℝ := fun _ ↦ 1 / 10
    let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1
    IsMixedContDiff 5 3 T u ∧ IsMixedContDiff 3 3 T ρ ∧
      IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ ∧
      0 < 1 - 2 * Ω * κ ∧
      c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ ∧
      ¬ (cMaxVal L T u < ((1 + Real.sqrt (1 + 4 * L ^ 2)) / L) * contEnergy L Ω κ u0 ρ0) := by
  intro L T κ σ μ Ω u0 ρ0 u ρ
  have hE0 : contEnergy L Ω κ u0 ρ0 = 1 / 200 := by
    dsimp only [L, Ω, κ, u0, ρ0]; rw [contEnergy_const]; norm_num
  have hcmax : cMaxVal L T u = 1 / 10 := by
    dsimp only [L, T, u]; rw [cMaxVal_def, supOnBox_const zero_le_one zero_le_one]; norm_num
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]; norm_num
  refine ⟨isMixedContDiff_const 5 3 zero_lt_one _, isMixedContDiff_const 3 3 zero_lt_one _,
    isExactR2CHSolution_const _ _, by dsimp only [Ω, κ]; norm_num, ?_, ?_⟩
  · rw [c10Val_def, hE0]
    have hval : 1 / (2 * Ω) - κ = 4 := by dsimp only [Ω, κ]; norm_num
    rw [hval, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)]
    dsimp only [L]; norm_num; linarith
  · rw [hcmax, hE0, not_lt]
    dsimp only [L]; norm_num; linarith

private lemma printed_c8_zero_rho_one_base (κ : ℝ) (hκ : κ < 4) :
    let u0 : ℝ → ℝ := fun _ ↦ 0; let ρ0 : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ × ℝ → ℝ := fun _ ↦ 0; let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1
    IsMixedContDiff 5 3 1 u ∧ IsMixedContDiff 3 3 1 ρ ∧
      IsExactR2CHSolution 1 1 κ 1 0 (1 / 8) u0 ρ0 u ρ ∧
      ((0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 4) ∧
      0 < 1 - 2 * (1 / 8 : ℝ) * κ ∧
      c10Val 1 (1 / 8) κ u0 ρ0 < 1 / (2 * (1 / 8 : ℝ)) - κ ∧
      c0Val 1 1 u ρ = 1 := by
  intro u0 ρ0 u ρ
  have hE0 : contEnergy 1 (1 / 8) κ u0 ρ0 = 0 := by
    dsimp only [u0, ρ0]; rw [contEnergy_const]; norm_num
  have hc10 : c10Val 1 (1 / 8) κ u0 ρ0 = 0 := by
    rw [c10Val_def, hE0, mul_zero, Real.sqrt_zero]
  have hc0 : c0Val 1 1 u ρ = 1 := by
    dsimp only [u, ρ]; rw [c0Val_const zero_le_one zero_le_one]; norm_num
  refine ⟨isMixedContDiff_const 5 3 zero_lt_one _, isMixedContDiff_const 3 3 zero_lt_one _,
    isExactR2CHSolution_const _ _, ⟨by norm_num, by norm_num⟩, by linarith, ?_, hc0⟩
  rw [hc10]; linarith

/-- Counterexample showing that the denominator $1 - 2\Omega(\kappa + c_0)$ in the printed Section
4.2 formula `c8Val` can be strictly negative ($-1/8 < 0$) even when $\Omega \in (0, 1/4)$,
$1 - 2\Omega\kappa > 0$, and $c_{10} = 0 < \frac{1}{2\Omega} - \kappa$ all hold. -/
theorem printed_c8_denominator_neg_example :
    let L : ℝ := 1; let T : ℝ := 1; let κ : ℝ := 7 / 2; let σ : ℝ := 1; let μ : ℝ := 0
    let Ω : ℝ := 1 / 8
    let u0 : ℝ → ℝ := fun _ ↦ 0; let ρ0 : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ × ℝ → ℝ := fun _ ↦ 0; let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1
    IsMixedContDiff 5 3 T u ∧ IsMixedContDiff 3 3 T ρ ∧
      IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ ∧
      (0 < Ω ∧ Ω < 1 / 4) ∧
      0 < 1 - 2 * Ω * κ ∧
      c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ ∧
      1 - 2 * Ω * (κ + c0Val L T u ρ) < 0 := by
  rcases printed_c8_zero_rho_one_base (7 / 2) (by norm_num) with
    ⟨h1, h2, h3, h4, h5, h6, hc0⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  rw [hc0]; norm_num

/-- Boundary counterexample showing that the denominator $1 - 2\Omega(\kappa + c_0)$ in the printed
Section 4.2 formula `c8Val` vanishes identically ($= 0$) for $\kappa = 3, \Omega = 1/8, u \equiv 0,
\rho \equiv 1$ while all hypotheses of Theorem 4.2 hold. -/
theorem printed_c8_denominator_zero_example :
    let L : ℝ := 1; let T : ℝ := 1; let κ : ℝ := 3; let σ : ℝ := 1; let μ : ℝ := 0
    let Ω : ℝ := 1 / 8
    let u0 : ℝ → ℝ := fun _ ↦ 0; let ρ0 : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ × ℝ → ℝ := fun _ ↦ 0; let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1
    IsMixedContDiff 5 3 T u ∧ IsMixedContDiff 3 3 T ρ ∧
      IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ ∧
      (0 < Ω ∧ Ω < 1 / 4) ∧
      0 < 1 - 2 * Ω * κ ∧
      c10Val L Ω κ u0 ρ0 < 1 / (2 * Ω) - κ ∧
      1 - 2 * Ω * (κ + c0Val L T u ρ) = 0 := by
  rcases printed_c8_zero_rho_one_base 3 (by norm_num) with
    ⟨h1, h2, h3, h4, h5, h6, hc0⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  rw [hc0]; norm_num

/-! ### 7. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorem 4.2 (`theorem4_2_nonzero_rotation`): concrete parameters
$L = 1, T = 1, \kappa = 0, \sigma = 1, \mu = 0, \Omega = 1/8$ and nonzero smooth exact solution
$(u_{\text{ex}} \equiv 1/4, \rho_{\text{ex}} \equiv 1)$ satisfying all smoothness, PDE,
small-energy, and time-step hypotheses together with a numerical solution from
`theorem2_1_existence`. -/
theorem nonvacuous_theorem4_2_nonzero_rotation :
    let L : ℝ := 1; let T : ℝ := 1; let κ : ℝ := 0; let σ : ℝ := 1; let μ : ℝ := 0
    let Ω : ℝ := 1 / 8
    let u0 : ℝ → ℝ := fun _ ↦ 1 / 4; let ρ0 : ℝ → ℝ := fun _ ↦ 1
    let uEx : ℝ × ℝ → ℝ := fun _ ↦ 1 / 4; let ρEx : ℝ × ℝ → ℝ := fun _ ↦ 1
    let c0 := c0Val L T uEx ρEx; let cMax := cMaxVal L T uEx
    let c10 := c10Val L Ω κ u0 ρ0
    let c8R := c8Repaired Ω κ c0 c10 (c4Repaired σ Ω κ c0 cMax)
      (c5Repaired σ c0) (c6Repaired Ω κ c0 cMax)
    IsMixedContDiff 5 3 T uEx ∧ IsMixedContDiff 3 3 T ρEx ∧
      IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 uEx ρEx ∧
      0 < 1 - 2 * Ω * κ ∧
      c10 < 1 / (2 * Ω) - κ ∧
      ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ 6 * c8R * timeStep T N ≤ 1 ∧
        ∃ u ρ : ℕ → ℤ → ℝ,
          IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ := by
  intro L T κ σ μ Ω u0 ρ0 uEx ρEx c0 cMax c10 c8R
  have hΩκ : 0 < 1 - 2 * Ω * κ := by dsimp only [Ω, κ]; norm_num
  have hE0 : contEnergy L Ω κ u0 ρ0 = 1 / 32 := by
    dsimp only [L, Ω, κ, u0, ρ0]; rw [contEnergy_const]; norm_num
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hc10_lt : c10 < 1 / (2 * Ω) - κ := by
    dsimp only [c10]; rw [c10Val_def, hE0]
    have hval : 1 / (2 * Ω) - κ = 4 := by dsimp only [Ω, κ]; norm_num
    rw [hval, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)]
    dsimp only [L]; norm_num; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (6 * c8R))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast (zero_lt_one.trans this)
  have htau : 6 * c8R * timeStep T N ≤ 1 := by
    have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hge : 6 * c8R ≤ (N : ℝ) := (le_max_right (1 : ℝ) (6 * c8R)).trans hN_gt.le
    rw [timeStep_def]; dsimp only [T]
    rw [mul_one_div, div_le_one hN_real]; exact hge
  refine ⟨isMixedContDiff_const 5 3 zero_lt_one _, isMixedContDiff_const 3 3 zero_lt_one _,
    isExactR2CHSolution_const _ _, hΩκ, hc10_lt,
    4, N, by decide, hN_pos, htau,
    theorem2_1_existence (by decide) hN_pos zero_lt_one zero_lt_one hΩκ u0 ρ0⟩

/-- Non-vacuity witness with a concrete non-constant $1$-periodic traveling wave
$\rho(x, t) = 1 + \frac{1}{4}\sin(2\pi(x - 4t))$ and $u \equiv 4$ for $L = 1, T = 1, \kappa = 0,
\sigma = 1, \mu = 0, \Omega = 1/8$, certifying mixed smoothness, exact R2CH solvability,
non-constancy, and existence of numerical solutions via `theorem2_1_existence`. -/
theorem nonvacuous_travelingWave_exact_and_scheme :
    let L : ℝ := 1; let T : ℝ := 1; let κ : ℝ := 0; let σ : ℝ := 1; let μ : ℝ := 0
    let Ω : ℝ := 1 / 8
    let φ : ℝ → ℝ := fun y ↦ 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * y)
    let uEx : ℝ × ℝ → ℝ := fun _ ↦ 4
    let ρEx : ℝ × ℝ → ℝ := fun xt ↦ φ (xt.1 - 4 * xt.2)
    φ (1 / 4) ≠ φ 0 ∧
      IsMixedContDiff 5 3 T uEx ∧ IsMixedContDiff 3 3 T ρEx ∧
      IsExactR2CHSolution L T κ σ μ Ω (fun _ ↦ 4) φ uEx ρEx ∧
      ∀ M N : ℕ, 0 < M → 0 < N →
        ∃ u ρ : ℕ → ℤ → ℝ,
          IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω
            (fun _ ↦ 4) φ u ρ := by
  intro L T κ σ μ Ω φ uEx ρEx
  have hφ_cd_inf : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp only [φ]
    exact contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hφ_cd6 : ContDiff ℝ (3 + 3 : ℕ) φ := hφ_cd_inf.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ_cd_inf.of_le (by simp)
  have hφ_per : Function.Periodic φ 1 := fun y ↦ by
    dsimp only [φ]
    rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hnonconst : φ (1 / 4) ≠ φ 0 := by
    dsimp only [φ]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      mul_zero, Real.sin_zero]
    norm_num
  have hΩκ : 0 < 1 - 2 * Ω * κ := by dsimp only [Ω, κ]; norm_num
  have hex : IsExactR2CHSolution L T κ σ μ Ω (fun _ ↦ 4) φ uEx ρEx := by
    have h4 : (1 / (2 * Ω) - κ : ℝ) = 4 := by dsimp only [Ω, κ]; norm_num
    have htw := isExactR2CHSolution_travelingWave_rho (L := L) (T := T) (κ := κ) (σ := σ)
      (μ := μ) (Ω := Ω) zero_lt_one (by dsimp only [Ω]; norm_num) hφ_cd1 hφ_per
    simpa only [h4] using htw
  exact ⟨hnonconst, isMixedContDiff_const 5 3 zero_lt_one _,
    isMixedContDiff_travelingWave zero_lt_one 4 hφ_cd6, hex,
    fun M N hM hN ↦ theorem2_1_existence hM hN zero_lt_one zero_lt_one hΩκ (fun _ ↦ 4) φ⟩

end

end Papers.arxiv_2304_07563
