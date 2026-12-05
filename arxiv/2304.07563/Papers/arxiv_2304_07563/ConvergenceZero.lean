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

import Papers.arxiv_2304_07563.Existence
import Papers.arxiv_2304_07563.GridLemmas
import Papers.arxiv_2304_07563.TruncationError

/-!
# Convergence for the Zero-Rotation R2CH Difference Scheme

Unconditional second-order convergence analysis for the two-level coupled nonlinear
invariant-preserving difference scheme for the periodic rotation-two-component Camassa--Holm (R2CH)
system with zero rotation parameter ($\Omega = 0$, the generalized two-component
Dullin--Gottwald--Holm system) (`arXiv:2304.07563v1`, Section 4.1):

1. Exact eight-term discrete error energy identity
   $\frac{1}{2\tau}(F^{n+1} - F^n) = \sum_{j=1}^8 J_j$ for the error energy
   $F^n = \|e^n\|^2 + |e^n|_1^2 + \|f^n\|^2$, incorporating the skew-symmetry and
   summation-by-parts cancellations.
2. Single-step discrete error energy inequality
   $\frac{1}{2\tau}(F^{n+1} - F^n) \le \frac{c_2}{2}(F^{n+1} + F^n) +
   \frac{1}{2}(\|Q^{n+1/2}\|^2 + \|R^{n+1/2}\|^2)$ with the sharp constant
   $c_2 = \frac{1}{2}\max\{1 + c_{\max} + 3c_0 + \sigma c_0, c_{\max} + 4\sigma c_0\}$.
3. Discrete Gronwall convergence estimates in discrete $H^1 \times L^2$ energy, individual
   $L^2$/$H^1$ norms, and discrete $L^\infty$ velocity norm under $3 c_2 \tau \le 1$, both from a
   given truncation bound and end-to-end from mixed smoothness of the exact PDE solution.

## Main declarations

- `Papers.arxiv_2304_07563.zero_rotation_error_energy_identity`
- `Papers.arxiv_2304_07563.zero_rotation_error_energy_step_le`
- `Papers.arxiv_2304_07563.theorem4_1_zero_rotation_energy_of_truncationBound`
- `Papers.arxiv_2304_07563.theorem4_1_zero_rotation_of_truncationBound`
- `Papers.arxiv_2304_07563.theorem4_1_zero_rotation`
- `Papers.arxiv_2304_07563.theorem4_1_zero_rotation_sup_of_truncationBound`
- `Papers.arxiv_2304_07563.theorem4_1_zero_rotation_sup`
- `Papers.arxiv_2304_07563.nonvacuous_theorem4_1_zero_rotation`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- , , , , ,
  , , , , ,
  , : `zero_rotation_error_energy_identity`
- : `zero_rotation_error_energy_step_le`
- : `theorem4_1_zero_rotation_energy_of_truncationBound`,
  `theorem4_1_zero_rotation_of_truncationBound`, `theorem4_1_zero_rotation`,
  `theorem4_1_zero_rotation_sup_of_truncationBound`, `theorem4_1_zero_rotation_sup`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### Private Algebraic and Constant Helpers -/

private lemma periodic_sub {M : ℕ} {a b : ℤ → ℝ}
    (ha : Function.Periodic a (M : ℤ)) (hb : Function.Periodic b (M : ℤ)) :
    Function.Periodic (fun i ↦ a i - b i) (M : ℤ) := fun i ↦ by
  dsimp only; rw [ha i, hb i]

private lemma timeAvg_sub (a b : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    timeAvg (fun k j ↦ a k j - b k j) n i = timeAvg a n i - timeAvg b n i := by
  simp only [timeAvg_apply]; ring

private lemma timeDiff_sub (τ : ℝ) (a b : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    timeDiff τ (fun k j ↦ a k j - b k j) n i = timeDiff τ a n i - timeDiff τ b n i := by
  simp only [timeDiff_apply]; ring

private lemma centralFirstDiff_sub (h : ℝ) (a b : ℤ → ℝ) (i : ℤ) :
    centralFirstDiff h (fun j ↦ a j - b j) i = centralFirstDiff h a i - centralFirstDiff h b i :=
  by simp only [centralFirstDiff_def, smul_eq_mul]; ring

private lemma centralSecondDiff_sub (h : ℝ) (a b : ℤ → ℝ) (i : ℤ) :
    centralSecondDiff h (fun j ↦ a j - b j) i =
      centralSecondDiff h a i - centralSecondDiff h b i := by
  simp only [centralSecondDiff_def, smul_eq_mul]; ring

private lemma gridInner_congr_left {M : ℕ} {h : ℝ} {u₁ u₂ v : ℤ → ℝ}
    (heq : ∀ i ∈ spatialIdx M, u₁ i = u₂ i) :
    gridInner M h u₁ v = gridInner M h u₂ v := by
  rw [gridInner_def, gridInner_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]

private lemma c2Val_ge_half {σ c0 cMax : ℝ} (hσ : 0 ≤ σ) (hc0 : 0 ≤ c0) (hcMax : 0 ≤ cMax) :
    (1 / 2 : ℝ) ≤ c2Val σ c0 cMax := by
  rw [c2Val_def]
  have h1 : (1 : ℝ) ≤ 1 + cMax + 3 * c0 + σ * c0 := by nlinarith
  have hmax : (1 : ℝ) ≤ max (1 + cMax + 3 * c0 + σ * c0) (cMax + 4 * σ * c0) :=
    le_max_of_le_left h1
  linarith

private lemma c3Val_nonneg {L T c1 c2 : ℝ} (hc1 : 0 ≤ c1) : 0 ≤ c3Val L T c1 c2 := by
  rw [c3Val_def]; positivity

private lemma gridSeminorm1_eq_zero_of_eq_zero {M : ℕ} {h : ℝ} (hM : 0 < M) (hh : 0 ≤ h)
    {v : ℤ → ℝ} (hv_per : Function.Periodic v (M : ℤ)) (hv0 : ∀ i ∈ spatialIdx M, v i = 0) :
    gridSeminorm1 M h v = 0 := by
  rw [gridSeminorm1_def, Real.sqrt_eq_zero (gradInner_self_nonneg hh v), gradInner_def]
  have hsum : (∑ i ∈ spatialIdx M, backwardDiff h v i * backwardDiff h v i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_mem := mem_spatialIdx.mp hi
    have hvi : v i = 0 := hv0 i hi
    have hvim1 : v (i - 1) = 0 := by
      by_cases hi1 : i = 1
      · subst hi1
        have hM_mem : (M : ℤ) ∈ spatialIdx M := mem_spatialIdx.mpr ⟨by omega, le_rfl⟩
        have hper0 := hv_per 0
        rw [zero_add] at hper0
        simpa only [sub_self] using hper0.symm.trans (hv0 (M : ℤ) hM_mem)
      · exact hv0 (i - 1) (mem_spatialIdx.mpr ⟨by omega, by omega⟩)
    rw [backwardDiff_def, hvi, hvim1, sub_self, smul_zero, mul_zero]
  rw [hsum, mul_zero]

private lemma epsOpt_inv_add_inv {L : ℝ} (hL : 0 < L) :
    1 / ((1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)) + 1 / L =
      (1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L) := by
  set s := Real.sqrt (1 + 4 * L ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + 4 * L ^ 2 := Real.sq_sqrt (by positivity)
  have hden1 : 1 + s ≠ 0 := by linarith
  have hden2 : 2 * L ≠ 0 := by positivity
  field_simp [hL.ne', hden1, hden2]
  nlinarith

/-! ### 1. Exact Zero-Rotation Error Energy Identity -/

/-- Exact eight-term discrete error energy identity for the zero-rotation ($\Omega = 0$) difference
scheme. Subtracting the coupled scheme from the truncation residual equations and pairing with the
midpoint errors $e^{n+1/2}$ and $f^{n+1/2}$ cancels the dispersive, linear convective, and
nonlinear elevation-velocity coupling terms by skew-symmetry and summation by parts. -/
theorem zero_rotation_error_energy_identity
    {M : ℕ} {h τ κ σ μ : ℝ} (hh : 0 ≤ h)
    {U PiGrid u ρ : ℕ → ℤ → ℝ} {n : ℕ}
    (hUn : Function.Periodic (U n) (M : ℤ))
    (hUn1 : Function.Periodic (U (n + 1)) (M : ℤ))
    (hPin : Function.Periodic (PiGrid n) (M : ℤ))
    (hPin1 : Function.Periodic (PiGrid (n + 1)) (M : ℤ))
    (hun : Function.Periodic (u n) (M : ℤ))
    (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ))
    (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ))
    (hstep : IsDifferenceSchemeStep M h τ κ σ μ 0 u ρ n) :
    let e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
    let f : ℕ → ℤ → ℝ := fun k i ↦ PiGrid k i - ρ k i
    let em : ℤ → ℝ := timeAvg e n
    let fm : ℤ → ℝ := timeAvg f n
    let Um : ℤ → ℝ := timeAvg U n
    let Pim : ℤ → ℝ := timeAvg PiGrid n
    (1 / (2 * τ)) *
        ((gridNorm M h (e (n + 1)) ^ 2 - gridNorm M h (e n) ^ 2) +
          (gridSeminorm1 M h (e (n + 1)) ^ 2 - gridSeminorm1 M h (e n) ^ 2) +
          (gridNorm M h (f (n + 1)) ^ 2 - gridNorm M h (f n) ^ 2)) =
      -gridInner M h (fun i ↦ em i * centralFirstDiff h Um i) em +
        gridInner M h (fun i ↦ em i * Um i) (centralFirstDiff h em) +
        σ * gridInner M h (centralSecondDiff h em) (fun i ↦ centralFirstDiff h Um i * em i) -
        σ * gridInner M h (fun i ↦ centralSecondDiff h em i * Um i) (centralFirstDiff h em) -
        gridInner M h (fun i ↦ fm i * centralFirstDiff h Pim i) em -
        gridInner M h (centralFirstDiff h (fun j ↦ fm j * Um j)) fm +
        gridInner M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) em +
        gridInner M h (truncResidualR h τ U PiGrid n) fm := by
  intro e f em fm Um Pim
  rcases (isDifferenceSchemeStep_def M h τ κ σ μ 0 u ρ n).mp hstep with ⟨hstep1, hstep2⟩
  set um : ℤ → ℝ := timeAvg u n
  set ρm : ℤ → ℝ := timeAvg ρ n
  have hUm_per : Function.Periodic Um (M : ℤ) := periodic_timeAvg hUn hUn1
  have hum_per : Function.Periodic um (M : ℤ) := periodic_timeAvg hun hun1
  have hPim_per : Function.Periodic Pim (M : ℤ) := periodic_timeAvg hPin hPin1
  have hρm_per : Function.Periodic ρm (M : ℤ) := periodic_timeAvg hρn hρn1
  have hen_per : Function.Periodic (e n) (M : ℤ) := periodic_sub hUn hun
  have hen1_per : Function.Periodic (e (n + 1)) (M : ℤ) := periodic_sub hUn1 hun1
  have hem_per : Function.Periodic em (M : ℤ) := periodic_timeAvg hen_per hen1_per
  have hdte_per : Function.Periodic (timeDiff τ e n) (M : ℤ) := periodic_timeDiff τ hen_per hen1_per
  have hem_sub : ∀ i, em i = Um i - um i := fun i ↦ timeAvg_sub U u n i
  have hfm_sub : ∀ i, fm i = Pim i - ρm i := fun i ↦ timeAvg_sub PiGrid ρ n i
  have hmom_pt : ∀ i ∈ spatialIdx M,
      truncResidualQ h τ κ σ μ 0 U PiGrid n i =
        timeDiff τ e n i - centralSecondDiff h (timeDiff τ e n) i -
          κ * centralFirstDiff h em i +
          3 * (psiOp h Um Um i - psiOp h um um i) -
          3 * σ * (psiOp h (centralSecondDiff h Um) Um i -
            psiOp h (centralSecondDiff h um) um i) +
          μ * centralFirstDiff h (centralSecondDiff h em) i +
          (Pim i * centralFirstDiff h Pim i - ρm i * centralFirstDiff h ρm i) := by
    intro i hi
    have h0 := hstep1 i hi
    simp only [spatialMomOp_apply] at h0
    rw [truncResidualQ_apply, spatialMomOp_apply]
    have hdte_i : timeDiff τ e n i = timeDiff τ U n i - timeDiff τ u n i := timeDiff_sub τ U u n i
    have hd2dte_i : centralSecondDiff h (timeDiff τ e n) i =
        centralSecondDiff h (timeDiff τ U n) i - centralSecondDiff h (timeDiff τ u n) i := by
      have heq : timeDiff τ e n = fun j ↦ timeDiff τ U n j - timeDiff τ u n j :=
        funext fun j ↦ timeDiff_sub τ U u n j
      rw [heq, centralSecondDiff_sub]
    have hd1e_i : centralFirstDiff h em i = centralFirstDiff h Um i - centralFirstDiff h um i := by
      have heq : em = fun j ↦ Um j - um j := funext hem_sub
      rw [heq, centralFirstDiff_sub]
    have hd3e_i : centralFirstDiff h (centralSecondDiff h em) i =
        centralFirstDiff h (centralSecondDiff h Um) i -
          centralFirstDiff h (centralSecondDiff h um) i := by
      have heq : em = fun j ↦ Um j - um j := funext hem_sub
      have heq2 : centralSecondDiff h em =
          fun j ↦ centralSecondDiff h Um j - centralSecondDiff h um j :=
        funext fun j ↦ by rw [heq, centralSecondDiff_sub]
      rw [heq2, centralFirstDiff_sub]
    rw [hdte_i, hd2dte_i, hd1e_i, hd3e_i]
    change timeDiff τ U n i - centralSecondDiff h (timeDiff τ U n) i +
        (-κ * centralFirstDiff h Um i + 3 * psiOp h Um Um i -
          3 * σ * psiOp h (centralSecondDiff h Um) Um i +
          μ * centralFirstDiff h (centralSecondDiff h Um) i +
          (1 - 2 * 0 * κ) * Pim i * centralFirstDiff h Pim i -
          2 * 0 * Pim i * centralFirstDiff h (fun j ↦ Pim j * Um j) i) = _
    change timeDiff τ u n i - centralSecondDiff h (timeDiff τ u n) i +
        (-κ * centralFirstDiff h um i + 3 * psiOp h um um i -
          3 * σ * psiOp h (centralSecondDiff h um) um i +
          μ * centralFirstDiff h (centralSecondDiff h um) i +
          (1 - 2 * 0 * κ) * ρm i * centralFirstDiff h ρm i -
          2 * 0 * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i) = 0 at h0
    linarith
  have hQ_inner : gridInner M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) em =
      (1 / (2 * τ)) * (gridNorm M h (e (n + 1)) ^ 2 - gridNorm M h (e n) ^ 2) +
        (1 / (2 * τ)) * (gridSeminorm1 M h (e (n + 1)) ^ 2 - gridSeminorm1 M h (e n) ^ 2) +
        3 * gridInner M h (fun i ↦ psiOp h Um Um i - psiOp h um um i) em -
        3 * σ * gridInner M h
          (fun i ↦ psiOp h (centralSecondDiff h Um) Um i -
            psiOp h (centralSecondDiff h um) um i) em +
        gridInner M h
          (fun i ↦ Pim i * centralFirstDiff h Pim i - ρm i * centralFirstDiff h ρm i) em := by
    rw [gridInner_congr_left hmom_pt,
      gridInner_add_left, gridInner_add_left, gridInner_sub_left, gridInner_add_left,
      gridInner_sub_left, gridInner_sub_left,
      gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
      gridInner_timeDiff_timeAvg hh τ e n,
      gridInner_centralSecondDiff_eq_neg_gradInner h hdte_per hem_per,
      gradInner_timeDiff_timeAvg hh τ e n,
      gridInner_centralFirstDiff_self h hem_per,
      gridInner_centralFirstDiff_centralSecondDiff_self h hem_per]
    ring
  have hcont_pt : ∀ i ∈ spatialIdx M,
      truncResidualR h τ U PiGrid n i =
        timeDiff τ f n i +
          (centralFirstDiff h (fun j ↦ Pim j * Um j) i -
            centralFirstDiff h (fun j ↦ ρm j * um j) i) := by
    intro i hi
    have h0 := hstep2 i hi
    rw [truncResidualR_apply, timeDiff_sub]
    change timeDiff τ PiGrid n i + centralFirstDiff h (fun j ↦ Pim j * Um j) i = _
    change timeDiff τ ρ n i + centralFirstDiff h (fun j ↦ ρm j * um j) i = 0 at h0
    linarith
  have hR_inner : gridInner M h (truncResidualR h τ U PiGrid n) fm =
      (1 / (2 * τ)) * (gridNorm M h (f (n + 1)) ^ 2 - gridNorm M h (f n) ^ 2) +
        gridInner M h
          (fun i ↦ centralFirstDiff h (fun j ↦ Pim j * Um j) i -
            centralFirstDiff h (fun j ↦ ρm j * um j) i) fm := by
    rw [gridInner_congr_left hcont_pt, gridInner_add_left, gridInner_timeDiff_timeAvg hh τ f n]
  have hpsi1 := psiOp_error_inner h hUm_per hum_per hem_sub
  have hpsi2 := psiOp_secondDiff_error_inner h hUm_per hum_per hem_sub
  have hrho := rho_grad_error_inner h hPim_per hρm_per hem_per hfm_sub
  have hflux := flux_error_inner M h hfm_sub hem_sub fm
  have hcomm1 : gridInner M h fm (centralFirstDiff h (fun j ↦ Pim j * em j)) =
      gridInner M h (centralFirstDiff h (fun j ↦ Pim j * em j)) fm := gridInner_comm _ _ _ _
  have hcomm2 : gridInner M h fm (centralFirstDiff h (fun j ↦ fm j * em j)) =
      gridInner M h (centralFirstDiff h (fun j ↦ fm j * em j)) fm := gridInner_comm _ _ _ _
  linear_combination -hQ_inner - hR_inner + 3 * hpsi1 + 3 * σ * hpsi2 + hrho + hflux +
    hcomm1 - hcomm2

/-! ### 2. Single-Step Error Energy Inequality -/

/-- Single-step discrete error energy inequality for the zero-rotation ($\Omega = 0$) difference
scheme. Bounding each of the eight terms $J_1, \dots, J_8$ via Cauchy--Schwarz, Young's inequality,
discrete product-rule commutator estimates, midpoint convexity, and exact-solution mean-value
bounds yields
$\frac{1}{2\tau}(F^{n+1} - F^n) \le \frac{c_2}{2}(F^{n+1} + F^n) +
\frac{1}{2}(\|Q^{n+1/2}\|^2 + \|R^{n+1/2}\|^2)$. -/
theorem zero_rotation_error_energy_step_le
    {L T κ σ μ : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hσ : 0 ≤ σ)
    {uEx ρEx : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 2 0 T uEx) (hρ : IsMixedContDiff 1 0 T ρEx)
    (hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ uEx (x, t)) L)
    (hperρ : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρEx (x, t)) L)
    {u ρ : ℕ → ℤ → ℝ} {n : ℕ} (hn : n < N)
    (hun : Function.Periodic (u n) (M : ℤ))
    (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ))
    (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ))
    (hstep : IsDifferenceSchemeStep M (gridStep L M) (timeStep T N) κ σ μ 0 u ρ n) :
    let h := gridStep L M
    let τ := timeStep T N
    let U := exactGridU h τ uEx
    let PiGrid := exactGridRho h τ ρEx
    let e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
    let f : ℕ → ℤ → ℝ := fun k i ↦ PiGrid k i - ρ k i
    let F : ℕ → ℝ := fun k ↦
      gridNorm M h (e k) ^ 2 + gridSeminorm1 M h (e k) ^ 2 + gridNorm M h (f k) ^ 2
    let c2 := c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx)
    (1 / (2 * τ)) * (F (n + 1) - F n) ≤
      (c2 / 2) * (F (n + 1) + F n) +
        (1 / 2 : ℝ) *
          (gridNorm M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) ^ 2 +
            gridNorm M h (truncResidualR h τ U PiGrid n) ^ 2) := by
  intro h τ U PiGrid e f F c2
  have hh : 0 < h := gridStep_pos hL hM
  set c0 := c0Val L T uEx ρEx
  set cMax := cMaxVal L T uEx
  have hc0 : 0 ≤ c0 := c0Val_nonneg hL.le hT.le uEx ρEx
  have hcMax : 0 ≤ cMax := cMaxVal_nonneg hL.le hT.le uEx
  have hUn_per : Function.Periodic (U n) (M : ℤ) := periodic_exactGridU hM hperu hT.le hn.le
  have hUn1_per : Function.Periodic (U (n + 1)) (M : ℤ) := periodic_exactGridU hM hperu hT.le hn
  have hPin_per : Function.Periodic (PiGrid n) (M : ℤ) := periodic_exactGridRho hM hperρ hT.le hn.le
  have hPin1_per : Function.Periodic (PiGrid (n + 1)) (M : ℤ) :=
    periodic_exactGridRho hM hperρ hT.le hn
  set em : ℤ → ℝ := timeAvg e n
  set fm : ℤ → ℝ := timeAvg f n
  set Um : ℤ → ℝ := timeAvg U n
  set Pim : ℤ → ℝ := timeAvg PiGrid n
  have hUm_per : Function.Periodic Um (M : ℤ) := periodic_timeAvg hUn_per hUn1_per
  have hem_per : Function.Periodic em (M : ℤ) :=
    periodic_timeAvg (periodic_sub hUn_per hun) (periodic_sub hUn1_per hun1)
  have hfm_per : Function.Periodic fm (M : ℤ) :=
    periodic_timeAvg (periodic_sub hPin_per hρn) (periodic_sub hPin1_per hρn1)
  have hfmUm_per : Function.Periodic (fun j ↦ fm j * Um j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hfm_per j, hUm_per j]
  have hid := zero_rotation_error_energy_identity hh.le hUn_per hUn1_per hPin_per hPin1_per
    hun hun1 hρn hρn1 hstep
  dsimp only at hid
  have hUm_bd : ∀ i : ℤ, |Um i| ≤ cMax :=
    fun i ↦ abs_timeAvg_exactGridU_le (M := M) hL hT.le hu hperu hn i
  have hd1Um_bd : ∀ i : ℤ, |centralFirstDiff h Um i| ≤ c0 := fun i ↦
    abs_centralFirstDiff_timeAvg_exactGridU_le (p := 1) (ρ := ρEx) hL hT.le hM hu hperu hn i
  have hbdUm_bd : ∀ i : ℤ, |backwardDiff h Um i| ≤ c0 := fun i ↦
    abs_backwardDiff_timeAvg_exactGridU_le (p := 1) (ρ := ρEx) hL hT.le hM hu hperu hn i
  have hbdd1Um_bd : ∀ i : ℤ, |backwardDiff h (centralFirstDiff h Um) i| ≤ c0 := fun i ↦
    abs_backwardDiff_centralFirstDiff_timeAvg_exactGridU_le (p := 0) (ρ := ρEx) hL hT.le hM
      hu hperu hn i
  have hd1Pim_bd : ∀ i : ℤ, |centralFirstDiff h Pim i| ≤ c0 := fun i ↦
    abs_centralFirstDiff_timeAvg_exactGridRho_le (p := 0) (u := uEx) hL hT.le hM hρ hperρ hn i
  have hJ1 : -gridInner M h (fun i ↦ em i * centralFirstDiff h Um i) em ≤
      c0 * gridNorm M h em ^ 2 := by
    have h1 := (neg_le_abs _).trans
      (abs_gridInner_mul_le (M := M) hh.le em (centralFirstDiff h Um) em hd1Um_bd)
    linarith [sq (gridNorm M h em)]
  have hJ2 : gridInner M h (fun i ↦ em i * Um i) (centralFirstDiff h em) ≤
      (cMax / 2) * gridNorm M h em ^ 2 + (cMax / 2) * gridSeminorm1 M h em ^ 2 := by
    have h1 := (le_abs_self _).trans
      (abs_gridInner_mul_le (M := M) hh.le em Um (centralFirstDiff h em) hUm_bd)
    have h2 : cMax * gridNorm M h em * gridNorm M h (centralFirstDiff h em) ≤
        cMax * gridNorm M h em * gridSeminorm1 M h em :=
      mul_le_mul_of_nonneg_left (gridNorm_centralFirstDiff_le_seminorm1 hh.le hem_per)
        (mul_nonneg hcMax (gridNorm_nonneg M h em))
    nlinarith [sq_nonneg (gridNorm M h em - gridSeminorm1 M h em)]
  have hJ3 : σ * gridInner M h (centralSecondDiff h em) (fun i ↦ centralFirstDiff h Um i * em i) ≤
      (3 / 2 : ℝ) * σ * c0 * gridSeminorm1 M h em ^ 2 +
        (1 / 2 : ℝ) * σ * c0 * gridNorm M h em ^ 2 := by
    have h1 := j3_inner_le hσ hh hem_per hUm_per hd1Um_bd hbdd1Um_bd
    have hσc0 : 0 ≤ σ * c0 := mul_nonneg hσ hc0
    nlinarith [sq_nonneg (gridSeminorm1 M h em - gridNorm M h em)]
  have hJ4 : -σ * gridInner M h (fun i ↦ centralSecondDiff h em i * Um i)
        (centralFirstDiff h em) ≤
      (σ * c0 / 2) * gridSeminorm1 M h em ^ 2 :=
    j4_inner_le hσ hh hem_per hUm_per hbdUm_bd
  have hJ5 : -gridInner M h (fun i ↦ fm i * centralFirstDiff h Pim i) em ≤
      (c0 / 2) * gridNorm M h fm ^ 2 + (c0 / 2) * gridNorm M h em ^ 2 := by
    have h1 := (neg_le_abs _).trans
      (abs_gridInner_mul_le (M := M) hh.le fm (centralFirstDiff h Pim) em hd1Pim_bd)
    nlinarith [sq_nonneg (gridNorm M h fm - gridNorm M h em)]
  have hJ6 : -gridInner M h (centralFirstDiff h (fun j ↦ fm j * Um j)) fm ≤
      (c0 / 2) * gridNorm M h fm ^ 2 := by
    rw [gridInner_centralFirstDiff_skew h hfmUm_per hfm_per, neg_neg]
    exact (le_abs_self _).trans (gridInner_mul_centralFirstDiff_le hh hfm_per hUm_per hbdUm_bd)
  have hJ7 : gridInner M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) em ≤
      (1 / 2 : ℝ) * gridNorm M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) ^ 2 +
        (1 / 2 : ℝ) * gridNorm M h em ^ 2 := by
    have h1 := (le_abs_self _).trans
      (abs_gridInner_le (M := M) hh.le (truncResidualQ h τ κ σ μ 0 U PiGrid n) em)
    nlinarith [sq_nonneg (gridNorm M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) - gridNorm M h em)]
  have hJ8 : gridInner M h (truncResidualR h τ U PiGrid n) fm ≤
      (1 / 2 : ℝ) * gridNorm M h (truncResidualR h τ U PiGrid n) ^ 2 +
        (1 / 2 : ℝ) * gridNorm M h fm ^ 2 := by
    have h1 := (le_abs_self _).trans
      (abs_gridInner_le (M := M) hh.le (truncResidualR h τ U PiGrid n) fm)
    nlinarith [sq_nonneg (gridNorm M h (truncResidualR h τ U PiGrid n) - gridNorm M h fm)]
  have hc2_1 : (1 / 2 : ℝ) + cMax / 2 + (3 / 2 : ℝ) * c0 + (1 / 2 : ℝ) * σ * c0 ≤ c2 := by
    dsimp only [c2]; rw [c2Val_def]
    have hle := le_max_left (1 + cMax + 3 * c0 + σ * c0) (cMax + 4 * σ * c0)
    linarith
  have hc2_2 : cMax / 2 + 2 * σ * c0 ≤ c2 := by
    dsimp only [c2]; rw [c2Val_def]
    have hle := le_max_right (1 + cMax + 3 * c0 + σ * c0) (cMax + 4 * σ * c0)
    linarith
  have hc2_3 : c0 + 1 / 2 ≤ c2 := by
    have hσc0 : 0 ≤ σ * c0 := mul_nonneg hσ hc0
    linarith
  have hc2_nn : 0 ≤ c2 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (c2Val_ge_half hσ hc0 hcMax)
  have havg_e := gridNorm_timeAvg_sq_le (M := M) hh.le e n
  have havg_e1 := gridSeminorm1_timeAvg_sq_le (M := M) hh.le e n
  have havg_f := gridNorm_timeAvg_sq_le (M := M) hh.le f n
  have hlhs_eq : (1 / (2 * τ)) * (F (n + 1) - F n) =
      (1 / (2 * τ)) *
        ((gridNorm M h (e (n + 1)) ^ 2 - gridNorm M h (e n) ^ 2) +
          (gridSeminorm1 M h (e (n + 1)) ^ 2 - gridSeminorm1 M h (e n) ^ 2) +
          (gridNorm M h (f (n + 1)) ^ 2 - gridNorm M h (f n) ^ 2)) := by
    dsimp only [F]; ring
  have hsum_mid : (1 / (2 * τ)) * (F (n + 1) - F n) ≤
      c2 * (gridNorm M h em ^ 2 + gridSeminorm1 M h em ^ 2 + gridNorm M h fm ^ 2) +
        (1 / 2 : ℝ) *
          (gridNorm M h (truncResidualQ h τ κ σ μ 0 U PiGrid n) ^ 2 +
            gridNorm M h (truncResidualR h τ U PiGrid n) ^ 2) := by
    rw [hlhs_eq, hid]
    have h1 := mul_le_mul_of_nonneg_right hc2_1 (sq_nonneg (gridNorm M h em))
    have h2 := mul_le_mul_of_nonneg_right hc2_2 (sq_nonneg (gridSeminorm1 M h em))
    have h3 := mul_le_mul_of_nonneg_right hc2_3 (sq_nonneg (gridNorm M h fm))
    dsimp only [em, fm, Um, Pim, e, f, τ] at hJ1 hJ2 hJ3 hJ4 hJ5 hJ6 hJ7 hJ8 h1 h2 h3 ⊢
    linarith
  have hmid_le : gridNorm M h em ^ 2 + gridSeminorm1 M h em ^ 2 + gridNorm M h fm ^ 2 ≤
      (1 / 2 : ℝ) * (F (n + 1) + F n) := by
    dsimp only [F, em, fm]; linarith
  have hmul := mul_le_mul_of_nonneg_left hmid_le hc2_nn
  linarith

/-! ### 3. Discrete Gronwall Convergence Theorems ($\Omega = 0$) -/

/-- Zero-rotation discrete error energy convergence bound from a given $O(\tau^2 + h^2)$ local
truncation bound: under $3 c_2 \tau \le 1$, the combined discrete $H^1 \times L^2$ error energy
satisfies $\|e^n\|^2 + |e^n|_1^2 + \|f^n\|^2 \le c_3^2 (\tau^2 + h^2)^2$ for every $n \le N$. -/
theorem theorem4_1_zero_rotation_energy_of_truncationBound
    {L T κ σ μ c1 : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N) (hσ : 0 ≤ σ) (hc1 : 0 ≤ c1)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hu : IsMixedContDiff 2 0 T uEx) (hρ : IsMixedContDiff 1 0 T ρEx)
    (hexact : IsExactR2CHSolution L T κ σ μ 0 u0 ρ0 uEx ρEx)
    (hnum : IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ 0 u0 ρ0 u ρ)
    (htrunc : HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ 0 c1
      (exactGridU (gridStep L M) (timeStep T N) uEx)
      (exactGridRho (gridStep L M) (timeStep T N) ρEx))
    (hcfl : 3 * c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx) * timeStep T N ≤ 1)
    {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M
    let τ := timeStep T N
    let U := exactGridU h τ uEx
    let PiGrid := exactGridRho h τ ρEx
    let c3 := c3Val L T c1 (c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
    gridNorm M h (fun i ↦ U n i - u n i) ^ 2 +
      gridSeminorm1 M h (fun i ↦ U n i - u n i) ^ 2 +
      gridNorm M h (fun i ↦ PiGrid n i - ρ n i) ^ 2 ≤
      c3 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
  intro h τ U PiGrid c3
  rcases (isExactR2CHSolution_def L T κ σ μ 0 u0 ρ0 uEx ρEx).mp hexact with
    ⟨-, -, hinit_ex, hper_ex⟩
  rcases (isDifferenceSchemeSolution_def M N h τ κ σ μ 0 u0 ρ0 u ρ).mp hnum with
    ⟨hsteps, hinit_num, hper_num⟩
  set c0 := c0Val L T uEx ρEx
  set cMax := cMaxVal L T uEx
  set c2 := c2Val σ c0 cMax
  have hh : 0 < h := gridStep_pos hL hM
  have hτ : 0 < τ := timeStep_pos hT hN
  have hc0 : 0 ≤ c0 := c0Val_nonneg hL.le hT.le uEx ρEx
  have hcMax : 0 ≤ cMax := cMaxVal_nonneg hL.le hT.le uEx
  have hc2_pos : 0 < c2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (c2Val_ge_half hσ hc0 hcMax)
  have hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ uEx (x, t)) L :=
    fun t ht ↦ (hper_ex t ht).1
  have hperρ : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρEx (x, t)) L :=
    fun t ht ↦ (hper_ex t ht).2
  let e : ℕ → ℤ → ℝ := fun k i ↦ U k i - u k i
  let f : ℕ → ℤ → ℝ := fun k i ↦ PiGrid k i - ρ k i
  let F : ℕ → ℝ := fun k ↦
    gridNorm M h (e k) ^ 2 + gridSeminorm1 M h (e k) ^ 2 + gridNorm M h (f k) ^ 2
  have hF_nn : ∀ k, 0 ≤ F k := fun k ↦ by dsimp only [F]; positivity
  have hF0 : F 0 ≤ 0 := by
    have he0_pt : ∀ i ∈ spatialIdx M, e 0 i = 0 := fun i hi ↦ by
      dsimp only [e, U]
      rw [exactGridU_apply, timeNode_apply, Nat.cast_zero, zero_mul, (hinit_ex _).1,
        (hinit_num i hi).1, sub_self]
    have hf0_pt : ∀ i ∈ spatialIdx M, f 0 i = 0 := fun i hi ↦ by
      dsimp only [f, PiGrid]
      rw [exactGridRho_apply, timeNode_apply, Nat.cast_zero, zero_mul, (hinit_ex _).2,
        (hinit_num i hi).2, sub_self]
    have he0_per : Function.Periodic (e 0) (M : ℤ) :=
      periodic_sub (periodic_exactGridU hM hperu hT.le (Nat.zero_le N))
        (hper_num 0 (Nat.zero_le N)).1
    have hne0 : gridNorm M h (e 0) = 0 := (gridNorm_eq_zero_iff hh).mpr he0_pt
    have hse0 : gridSeminorm1 M h (e 0) = 0 :=
      gridSeminorm1_eq_zero_of_eq_zero hM hh.le he0_per he0_pt
    have hnf0 : gridNorm M h (f 0) = 0 := (gridNorm_eq_zero_iff hh).mpr hf0_pt
    dsimp only [F]; rw [hne0, hse0, hnf0]; norm_num
  let a : ℝ := 3 * c2 * τ
  let b : ℝ := 3 * L * c1 ^ 2 * τ * (τ ^ 2 + h ^ 2) ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hgron_step : ∀ k < N, F (k + 1) ≤ (1 + a) * F k + b := by
    intro k hk
    have hstep_le := zero_rotation_error_energy_step_le hL hT hM hσ hu hρ hperu hperρ hk
      (hper_num k hk.le).1 (hper_num (k + 1) hk).1 (hper_num k hk.le).2 (hper_num (k + 1) hk).2
      (hsteps k hk)
    have htr := (hasTruncationBound_def M N h τ κ σ μ 0 c1 U PiGrid).mp htrunc k hk
    have hC_nn : 0 ≤ c1 * (τ ^ 2 + h ^ 2) := by positivity
    have hQ2 : gridNorm M h (truncResidualQ h τ κ σ μ 0 U PiGrid k) ^ 2 ≤
        L * (c1 * (τ ^ 2 + h ^ 2)) ^ 2 :=
      gridNorm_sq_le_of_pointwise hL.le hM hC_nn fun i hi ↦ (htr i hi).1
    have hR2 : gridNorm M h (truncResidualR h τ U PiGrid k) ^ 2 ≤
        L * (c1 * (τ ^ 2 + h ^ 2)) ^ 2 :=
      gridNorm_sq_le_of_pointwise hL.le hM hC_nn fun i hi ↦ (htr i hi).2
    have hcomb : (1 / (2 * τ)) * (F (k + 1) - F k) ≤
        (c2 / 2) * (F (k + 1) + F k) + L * c1 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
      have hsq : L * (c1 * (τ ^ 2 + h ^ 2)) ^ 2 = L * c1 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by ring
      dsimp only [F, e, f, c2, c0, cMax] at hstep_le ⊢
      linarith
    have hmul2τ := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * τ)
    have hlhs2τ : (2 * τ) * ((1 / (2 * τ)) * (F (k + 1) - F k)) = F (k + 1) - F k := by
      field_simp [hτ.ne']
    rw [hlhs2τ] at hmul2τ
    have h1mc : 0 < 1 - c2 * τ := by linarith
    have hc2τ_nn : 0 ≤ c2 * τ := by positivity
    have hFk_nn : 0 ≤ F k := hF_nn k
    have hrem_nn : 0 ≤ L * c1 ^ 2 * τ * (τ ^ 2 + h ^ 2) ^ 2 := by positivity
    have hineq : (1 - c2 * τ) * F (k + 1) ≤ (1 - c2 * τ) * ((1 + a) * F k + b) := by
      dsimp only [a, b]
      have hcoef1 : 1 + c2 * τ ≤ (1 - c2 * τ) * (1 + 3 * c2 * τ) := by nlinarith
      have hcoef2 : (2 : ℝ) ≤ (1 - c2 * τ) * 3 := by linarith
      have hm1 := mul_le_mul_of_nonneg_right hcoef1 hFk_nn
      have hm2 := mul_le_mul_of_nonneg_right hcoef2 hrem_nn
      linarith
    exact le_of_mul_le_mul_left hineq h1mc
  have hgron := discrete_gronwall_zero_init ha hb hF0 hgron_step hn
  have hna : (n : ℝ) * a ≤ 3 * c2 * T := by
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    have hnt : (n : ℝ) * τ ≤ T := by
      calc (n : ℝ) * τ ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right hn_le hτ.le
        _ = T := timeStep_mul_nat T hN
    dsimp only [a]
    nlinarith
  have hba : b / a = (L / c2) * c1 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
    dsimp only [a, b]; field_simp [hc2_pos.ne', hτ.ne']
  have hc3_sq : c3 ^ 2 = Real.exp (3 * c2 * T) * ((L / c2) * c1 ^ 2) := by
    dsimp only [c3]; rw [c3Val_def, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hL.le hc2_pos.le), ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * ((3 / 2 : ℝ) * c2 * T) = 3 * c2 * T by push_cast; ring]
    ring
  have hba_nn : 0 ≤ b / a := div_nonneg hb ha.le
  calc
    F n ≤ Real.exp ((n : ℝ) * a) * (b / a) := hgron
    _ ≤ Real.exp (3 * c2 * T) * (b / a) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hna) hba_nn
    _ = c3 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by rw [hba, hc3_sq]; ring

/-- Componentwise $L^2$ velocity, $H^1$-seminorm velocity, and $L^2$ elevation error estimates for
the zero-rotation ($\Omega = 0$) difference scheme from a given $O(\tau^2 + h^2)$ local truncation
bound under $3 c_2 \tau \le 1$. -/
theorem theorem4_1_zero_rotation_of_truncationBound
    {L T κ σ μ c1 : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N) (hσ : 0 ≤ σ) (hc1 : 0 ≤ c1)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hu : IsMixedContDiff 2 0 T uEx) (hρ : IsMixedContDiff 1 0 T ρEx)
    (hexact : IsExactR2CHSolution L T κ σ μ 0 u0 ρ0 uEx ρEx)
    (hnum : IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ 0 u0 ρ0 u ρ)
    (htrunc : HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ 0 c1
      (exactGridU (gridStep L M) (timeStep T N) uEx)
      (exactGridRho (gridStep L M) (timeStep T N) ρEx))
    (hcfl : 3 * c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx) * timeStep T N ≤ 1)
    {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M
    let τ := timeStep T N
    let U := exactGridU h τ uEx
    let PiGrid := exactGridRho h τ ρEx
    let c3 := c3Val L T c1 (c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
    gridNorm M h (fun i ↦ U n i - u n i) ≤ c3 * (τ ^ 2 + h ^ 2) ∧
      gridSeminorm1 M h (fun i ↦ U n i - u n i) ≤ c3 * (τ ^ 2 + h ^ 2) ∧
      gridNorm M h (fun i ↦ PiGrid n i - ρ n i) ≤ c3 * (τ ^ 2 + h ^ 2) := by
  intro h τ U PiGrid c3
  have hen := theorem4_1_zero_rotation_energy_of_truncationBound hL hT hM hN hσ hc1 hu hρ
    hexact hnum htrunc hcfl hn
  dsimp only at hen
  have hrhs_nn : 0 ≤ c3 * (τ ^ 2 + h ^ 2) := mul_nonneg (c3Val_nonneg hc1) (by positivity)
  have hsq_eq : c3 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 = (c3 * (τ ^ 2 + h ^ 2)) ^ 2 := (mul_pow _ _ 2).symm
  rw [hsq_eq] at hen
  have he_sq : gridNorm M h (fun i ↦ U n i - u n i) ^ 2 ≤ (c3 * (τ ^ 2 + h ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (gridSeminorm1 M h (fun i ↦ U n i - u n i)),
      sq_nonneg (gridNorm M h (fun i ↦ PiGrid n i - ρ n i))]
  have he1_sq : gridSeminorm1 M h (fun i ↦ U n i - u n i) ^ 2 ≤ (c3 * (τ ^ 2 + h ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (gridNorm M h (fun i ↦ U n i - u n i)),
      sq_nonneg (gridNorm M h (fun i ↦ PiGrid n i - ρ n i))]
  have hf_sq : gridNorm M h (fun i ↦ PiGrid n i - ρ n i) ^ 2 ≤ (c3 * (τ ^ 2 + h ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (gridNorm M h (fun i ↦ U n i - u n i)),
      sq_nonneg (gridSeminorm1 M h (fun i ↦ U n i - u n i))]
  exact ⟨(le_abs_self _).trans (abs_le_of_sq_le_sq he_sq hrhs_nn),
    (le_abs_self _).trans (abs_le_of_sq_le_sq he1_sq hrhs_nn),
    (le_abs_self _).trans (abs_le_of_sq_le_sq hf_sq hrhs_nn)⟩

/-- End-to-end second-order convergence theorem for the zero-rotation ($\Omega = 0$) invariant-
preserving difference scheme: for any smooth $L$-periodic classical solution
$(u_{\text{ex}}, \rho_{\text{ex}}) \in C^{5, 3} \times C^{3, 3}$ on $\mathbb{R} \times [0, T]$ with
$\sigma \ge 0$, there exists a mesh-independent constant $c_1 \ge 0$ such that every difference
scheme solution under $3 c_2 \tau \le 1$ satisfies
$\|e^n\|, |e^n|_1, \|f^n\| \le c_3(\tau^2 + h^2)$ for all $n \le N$. -/
theorem theorem4_1_zero_rotation
    {L T κ σ μ : ℝ} (hL : 0 < L) (hT : 0 < T) (hσ : 0 ≤ σ)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 5 3 T uEx) (hρ : IsMixedContDiff 3 3 T ρEx)
    (hexact : IsExactR2CHSolution L T κ σ μ 0 u0 ρ0 uEx ρEx) :
    let c2 := c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx)
    ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ (M N : ℕ), 0 < M → 0 < N →
      3 * c2 * timeStep T N ≤ 1 →
      ∀ u ρ, IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ 0 u0 ρ0 u ρ →
        ∀ n ≤ N,
          gridNorm M (gridStep L M)
              (fun i ↦ exactGridU (gridStep L M) (timeStep T N) uEx n i - u n i) ≤
            c3Val L T c1 c2 * (timeStep T N ^ 2 + gridStep L M ^ 2) ∧
          gridSeminorm1 M (gridStep L M)
              (fun i ↦ exactGridU (gridStep L M) (timeStep T N) uEx n i - u n i) ≤
            c3Val L T c1 c2 * (timeStep T N ^ 2 + gridStep L M ^ 2) ∧
          gridNorm M (gridStep L M)
              (fun i ↦ exactGridRho (gridStep L M) (timeStep T N) ρEx n i - ρ n i) ≤
            c3Val L T c1 c2 * (timeStep T N ^ 2 + gridStep L M ^ 2) := by
  intro c2
  obtain ⟨c1, hc1, htrunc⟩ := exists_truncation_error_bound hL hT hu hρ hexact
  refine ⟨c1, hc1, fun M N hM hN hcfl u ρ hnum n hn ↦ ?_⟩
  exact theorem4_1_zero_rotation_of_truncationBound hL hT hM hN hσ hc1
    (hu.mono (by omega) (by omega)) (hρ.mono (by omega) (by omega))
    hexact hnum (htrunc M N hM hN) hcfl hn

/-! ### 4. Discrete $L^\infty$ Velocity Convergence Corollaries -/

/-- Discrete maximum-norm velocity error bound from a given $O(\tau^2 + h^2)$ local truncation
bound in the zero-rotation ($\Omega = 0$) case, obtained by applying the periodic discrete Sobolev
embedding with the optimal parameter $\varepsilon = \frac{1 + \sqrt{1 + 4L^2}}{2L}$ to the discrete
energy estimate. -/
theorem theorem4_1_zero_rotation_sup_of_truncationBound
    {L T κ σ μ c1 : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N) (hσ : 0 ≤ σ) (hc1 : 0 ≤ c1)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hu : IsMixedContDiff 2 0 T uEx) (hρ : IsMixedContDiff 1 0 T ρEx)
    (hexact : IsExactR2CHSolution L T κ σ μ 0 u0 ρ0 uEx ρEx)
    (hnum : IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ 0 u0 ρ0 u ρ)
    (htrunc : HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ 0 c1
      (exactGridU (gridStep L M) (timeStep T N) uEx)
      (exactGridRho (gridStep L M) (timeStep T N) ρEx))
    (hcfl : 3 * c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx) * timeStep T N ≤ 1)
    {n : ℕ} (hn : n ≤ N) :
    let h := gridStep L M
    let τ := timeStep T N
    let U := exactGridU h τ uEx
    let c3 := c3Val L T c1 (c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx))
    gridSupNorm M (fun i ↦ U n i - u n i) ≤
      Real.sqrt ((1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)) * c3 * (τ ^ 2 + h ^ 2) := by
  intro h τ U c3
  have hen := theorem4_1_zero_rotation_energy_of_truncationBound hL hT hM hN hσ hc1 hu hρ
    hexact hnum htrunc hcfl hn
  rcases (isExactR2CHSolution_def L T κ σ μ 0 u0 ρ0 uEx ρEx).mp hexact with ⟨-, -, -, hper_ex⟩
  rcases (isDifferenceSchemeSolution_def M N h τ κ σ μ 0 u0 ρ0 u ρ).mp hnum with ⟨-, -, hper_num⟩
  have hUn_per : Function.Periodic (U n) (M : ℤ) :=
    periodic_exactGridU hM (fun t ht ↦ (hper_ex t ht).1) hT.le hn
  have hen_per : Function.Periodic (fun i ↦ U n i - u n i) (M : ℤ) :=
    periodic_sub hUn_per (hper_num n hn).1
  set ε : ℝ := (1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact div_pos (by linarith [Real.sqrt_nonneg (1 + 4 * L ^ 2)]) (by positivity)
  have hsob := lemma2_2_gridSupNorm_sq_le hM hL hε_pos hen_per
  rw [epsOpt_inv_add_inv hL] at hsob
  have he_sum : gridNorm M h (fun i ↦ U n i - u n i) ^ 2 +
      gridSeminorm1 M h (fun i ↦ U n i - u n i) ^ 2 ≤ c3 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (gridNorm M h (fun i ↦ exactGridRho h τ ρEx n i - ρ n i))]
  have hsup_sq : gridSupNorm M (fun i ↦ U n i - u n i) ^ 2 ≤
      (Real.sqrt ε * c3 * (τ ^ 2 + h ^ 2)) ^ 2 := by
    have hrhs_eq : (Real.sqrt ε * c3 * (τ ^ 2 + h ^ 2)) ^ 2 =
        ε * (c3 ^ 2 * (τ ^ 2 + h ^ 2) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε_pos.le]; ring
    rw [hrhs_eq]
    have hmul := mul_le_mul_of_nonneg_left he_sum hε_pos.le
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt ε * c3 * (τ ^ 2 + h ^ 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg ε) (c3Val_nonneg hc1)) (by positivity)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsup_sq hrhs_nn)

/-- End-to-end discrete $L^\infty$ velocity convergence corollary for the zero-rotation
($\Omega = 0$) difference scheme: for any smooth $L$-periodic classical solution
$(u_{\text{ex}}, \rho_{\text{ex}}) \in C^{5, 3} \times C^{3, 3}$ on $\mathbb{R} \times [0, T]$ with
$\sigma \ge 0$, there exists a mesh-independent constant $c_1 \ge 0$ such that every difference
scheme solution under $3 c_2 \tau \le 1$ satisfies
$\|e^n\|_\infty \le \sqrt{\frac{1 + \sqrt{1 + 4L^2}}{2L}}\, c_3 (\tau^2 + h^2)$ for all
$n \le N$. -/
theorem theorem4_1_zero_rotation_sup
    {L T κ σ μ : ℝ} (hL : 0 < L) (hT : 0 < T) (hσ : 0 ≤ σ)
    {u0 ρ0 : ℝ → ℝ} {uEx ρEx : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 5 3 T uEx) (hρ : IsMixedContDiff 3 3 T ρEx)
    (hexact : IsExactR2CHSolution L T κ σ μ 0 u0 ρ0 uEx ρEx) :
    let c2 := c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx)
    ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ (M N : ℕ), 0 < M → 0 < N →
      3 * c2 * timeStep T N ≤ 1 →
      ∀ u ρ, IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ 0 u0 ρ0 u ρ →
        ∀ n ≤ N,
          gridSupNorm M (fun i ↦ exactGridU (gridStep L M) (timeStep T N) uEx n i - u n i) ≤
            Real.sqrt ((1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)) *
              c3Val L T c1 c2 * (timeStep T N ^ 2 + gridStep L M ^ 2) := by
  intro c2
  obtain ⟨c1, hc1, htrunc⟩ := exists_truncation_error_bound hL hT hu hρ hexact
  refine ⟨c1, hc1, fun M N hM hN hcfl u ρ hnum n hn ↦ ?_⟩
  exact theorem4_1_zero_rotation_sup_of_truncationBound hL hT hM hN hσ hc1
    (hu.mono (by omega) (by omega)) (hρ.mono (by omega) (by omega))
    hexact hnum (htrunc M N hM hN) hcfl hn

/-- Non-vacuity witness for Theorem 4.1 (`theorem4_1_zero_rotation`): concrete parameters
$L = 1, T = 1, \kappa = 0, \sigma = 1, \mu = 0, \Omega = 0$ and nonzero smooth periodic exact
solution $(u_{\text{ex}} \equiv 1/4, \rho_{\text{ex}} \equiv 1)$ satisfying all smoothness, PDE,
and time-step hypotheses together with a numerical solution from `theorem2_1_existence`. -/
theorem nonvacuous_theorem4_1_zero_rotation :
    let L : ℝ := 1; let T : ℝ := 1; let κ : ℝ := 0; let σ : ℝ := 1; let μ : ℝ := 0
    let u0 : ℝ → ℝ := fun _ ↦ 1 / 4; let ρ0 : ℝ → ℝ := fun _ ↦ 1
    let uEx : ℝ × ℝ → ℝ := fun _ ↦ 1 / 4; let ρEx : ℝ × ℝ → ℝ := fun _ ↦ 1
    let c2 := c2Val σ (c0Val L T uEx ρEx) (cMaxVal L T uEx)
    IsMixedContDiff 5 3 T uEx ∧ IsMixedContDiff 3 3 T ρEx ∧
      IsExactR2CHSolution L T κ σ μ 0 u0 ρ0 uEx ρEx ∧
      ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ 3 * c2 * timeStep T N ≤ 1 ∧
        ∃ u ρ : ℕ → ℤ → ℝ,
          IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ 0 u0 ρ0 u ρ := by
  intro L T κ σ μ u0 ρ0 uEx ρEx c2
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (3 * c2))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast (zero_lt_one.trans this)
  have htau : 3 * c2 * timeStep T N ≤ 1 := by
    have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hge : 3 * c2 ≤ (N : ℝ) := (le_max_right (1 : ℝ) (3 * c2)).trans hN_gt.le
    rw [timeStep_def]; dsimp only [T]
    rw [mul_one_div, div_le_one hN_real]; exact hge
  exact ⟨isMixedContDiff_const 5 3 zero_lt_one _, isMixedContDiff_const 3 3 zero_lt_one _,
    isExactR2CHSolution_const _ _, 4, N, by decide, hN_pos, htau,
    theorem2_1_existence (by decide) hN_pos zero_lt_one zero_lt_one (by norm_num) u0 ρ0⟩

end

end Papers.arxiv_2304_07563
