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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact

/-!
# Periodic Grid Operators, Summation by Parts, Embedded Inequalities, and Bilinear Estimates

Discrete and continuous analysis tools for the periodic finite-difference discretization of the
rotation-two-component Camassa--Holm system in `arXiv:2304.07563v1`:

1. Periodic index-set properties on $\mathbb{I}_M = \{1, \dots, M\}$, spatial/temporal step-size
   identities, periodic index shifts, and preservation of spatial periodicity under difference
   operators.
2. Bilinearity, symmetry, nonnegativity, Cauchy--Schwarz, midpoint convexity, and triangle
   inequalities for `gridInner`, `gradInner`, `gridNorm`, `gridSeminorm1`, and `gridSupNorm`.
3. Discrete summation-by-parts identities and skew-symmetry of $\psi(u, v)$ and $\Delta_x$,
   both discrete and continuous periodic $H^1 \hookrightarrow L^\infty$ Sobolev inequalities,
   and the temporal midpoint-product difference identity.
4. Bilinear nonlinear error decompositions, discrete product-rule and commutator bounds, and the
   zero-initial-value discrete Gronwall inequality.

## Main declarations

- `Papers.arxiv_2304_07563.sum_spatialIdx_shift_add_one`,
  `Papers.arxiv_2304_07563.sum_spatialIdx_shift_sub_one`
- `Papers.arxiv_2304_07563.abs_gridInner_le`, `Papers.arxiv_2304_07563.abs_gradInner_le`,
  `Papers.arxiv_2304_07563.gridNorm_add_le`, `Papers.arxiv_2304_07563.gridSeminorm1_add_le`
- `Papers.arxiv_2304_07563.gridInner_psiOp_self`,
  `Papers.arxiv_2304_07563.gridInner_centralFirstDiff_skew`,
  `Papers.arxiv_2304_07563.gridInner_centralSecondDiff_eq_neg_gradInner`,
  `Papers.arxiv_2304_07563.lemma2_1`
- `Papers.arxiv_2304_07563.lemma2_2_gridSupNorm_sq_le`,
  `Papers.arxiv_2304_07563.cont_periodic_sq_le`
- `Papers.arxiv_2304_07563.lemma2_3_timeDiff_inner_mul`
- `Papers.arxiv_2304_07563.psiOp_error_inner`,
  `Papers.arxiv_2304_07563.psiOp_secondDiff_error_inner`,
  `Papers.arxiv_2304_07563.rho_grad_error_inner`,
  `Papers.arxiv_2304_07563.flux_error_inner`,
  `Papers.arxiv_2304_07563.rot_flux_error_inner`
- `Papers.arxiv_2304_07563.gridInner_mul_centralFirstDiff_le`,
  `Papers.arxiv_2304_07563.j3_inner_le`, `Papers.arxiv_2304_07563.j4_inner_le`,
  `Papers.arxiv_2304_07563.discrete_gronwall_zero_init`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- : periodic index shifts, inner-product and norm properties
- : `gridInner_psiOp_self`, `gridInner_centralFirstDiff_self`,
  `gridInner_centralFirstDiff_skew`, `gridInner_centralSecondDiff_eq_neg_gradInner`, `lemma2_1`
- : `lemma2_2_gridSupNorm_sq_le`, `cont_periodic_sq_le`
- : `lemma2_3_timeDiff_inner_mul`
- , , , , :
  `psiOp_error_inner`, `psiOp_secondDiff_error_inner`, `rho_grad_error_inner`,
  `flux_error_inner`, `rot_flux_error_inner`, `gridInner_mul_centralFirstDiff_le`,
  `j3_inner_le`, `j4_inner_le`, `discrete_gronwall_zero_init`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### 1. Periodic Index Shifts, Step Sizes, and Operator Periodicity -/

/-- For positive $M$, the spatial index set $\mathbb{I}_M = \{1, \dots, M\}$ is nonempty. -/
theorem spatialIdx_nonempty {M : ℕ} (hM : 0 < M) : (spatialIdx M).Nonempty :=
  ⟨1, mem_spatialIdx.mpr ⟨le_rfl, by omega⟩⟩

/-- The cardinality of $\mathbb{I}_M = \{1, \dots, M\}$ equals $M$. -/
theorem card_spatialIdx (M : ℕ) : (spatialIdx M).card = M := by
  rw [spatialIdx_def, Int.card_Icc]; omega

/-- Spatial mesh size $h = L / M$ is strictly positive when $L > 0$ and $M > 0$. -/
theorem gridStep_pos {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M) : 0 < gridStep L M := by
  rw [gridStep_def]; positivity

/-- Identity $M \cdot (L / M) = L$ for $M > 0$. -/
theorem gridStep_mul_nat (L : ℝ) {M : ℕ} (hM : 0 < M) : (M : ℝ) * gridStep L M = L := by
  rw [gridStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- Temporal step size $\tau = T / N$ is strictly positive when $T > 0$ and $N > 0$. -/
theorem timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < timeStep T N := by
  rw [timeStep_def]; positivity

/-- Identity $N \cdot (T / N) = T$ for $N > 0$. -/
theorem timeStep_mul_nat (T : ℝ) {N : ℕ} (hN : 0 < N) : (N : ℝ) * timeStep T N = T := by
  rw [timeStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

private lemma sum_Icc_periodic_step {M : ℕ} {f : ℤ → ℝ}
    (hf : Function.Periodic f (M : ℤ)) (a : ℤ) :
    (∑ i ∈ Finset.Icc (a + 2) (a + 1 + (M : ℤ)), f i) =
      ∑ i ∈ Finset.Icc (a + 1) (a + (M : ℤ)), f i := by
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM
  · have h1 : Finset.Icc (a + 2) (a + 1 + ((0 : ℕ) : ℤ)) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    have h2 : Finset.Icc (a + 1) (a + ((0 : ℕ) : ℤ)) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    rw [h1, h2]
  · have hleft : Finset.Icc (a + 1) (a + (M : ℤ)) =
        insert (a + 1) (Finset.Icc (a + 2) (a + (M : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hright : Finset.Icc (a + 2) (a + 1 + (M : ℤ)) =
        insert (a + 1 + (M : ℤ)) (Finset.Icc (a + 2) (a + (M : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnin1 : a + 1 ∉ Finset.Icc (a + 2) (a + (M : ℤ)) := by simp only [Finset.mem_Icc]; omega
    have hnin2 : a + 1 + (M : ℤ) ∉ Finset.Icc (a + 2) (a + (M : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hright, hleft, Finset.sum_insert hnin2, Finset.sum_insert hnin1, hf (a + 1)]

private lemma sum_Icc_eq_sum_spatialIdx {M : ℕ} {f : ℤ → ℝ}
    (hf : Function.Periodic f (M : ℤ)) (a : ℤ) :
    (∑ i ∈ Finset.Icc (a + 1) (a + (M : ℤ)), f i) = ∑ i ∈ spatialIdx M, f i := by
  rw [spatialIdx_def]
  induction a using Int.induction_on with
  | zero => simp only [zero_add]
  | succ k ih =>
    rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
    exact (sum_Icc_periodic_step hf k).trans ih
  | pred k ih =>
    have hstep := sum_Icc_periodic_step hf (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by ring,
      show -(k : ℤ) - 1 + 1 + (M : ℤ) = -(k : ℤ) + (M : ℤ) by ring] at hstep
    exact hstep.symm.trans ih

/-- Shifting the summation index by $+1$ preserves the sum over $\mathbb{I}_M$ for any
$M$-periodic grid function. -/
theorem sum_spatialIdx_shift_add_one {M : ℕ} {f : ℤ → ℝ}
    (hf : Function.Periodic f (M : ℤ)) :
    (∑ i ∈ spatialIdx M, f (i + 1)) = ∑ i ∈ spatialIdx M, f i := by
  have hbij : (∑ i ∈ spatialIdx M, f (i + 1)) =
      ∑ j ∈ Finset.Icc (1 + 1) (1 + (M : ℤ)), f j := by
    rw [spatialIdx_def]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; refine ⟨j - 1, ?_, by ring⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
  exact hbij.trans (sum_Icc_eq_sum_spatialIdx hf 1)

/-- Shifting the summation index by $-1$ preserves the sum over $\mathbb{I}_M$ for any
$M$-periodic grid function. -/
theorem sum_spatialIdx_shift_sub_one {M : ℕ} {f : ℤ → ℝ}
    (hf : Function.Periodic f (M : ℤ)) :
    (∑ i ∈ spatialIdx M, f (i - 1)) = ∑ i ∈ spatialIdx M, f i := by
  have hg : Function.Periodic (fun i ↦ f (i - 1)) (M : ℤ) := fun i ↦ by
    dsimp only; rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hf (i - 1)]
  simpa only [add_sub_cancel_right] using (sum_spatialIdx_shift_add_one hg).symm

/-- Backward spatial difference preserves periodicity of period $p$. -/
theorem periodic_backwardDiff (h : ℝ) {v : ℤ → ℝ} {p : ℤ} (hv : Function.Periodic v p) :
    Function.Periodic (backwardDiff h v) p := fun i ↦ by
  rw [backwardDiff_def, backwardDiff_def, show i + p - 1 = (i - 1) + p by ring, hv i, hv (i - 1)]

/-- Central first spatial difference preserves periodicity of period $p$. -/
theorem periodic_centralFirstDiff (h : ℝ) {v : ℤ → ℝ} {p : ℤ} (hv : Function.Periodic v p) :
    Function.Periodic (centralFirstDiff h v) p := fun i ↦ by
  rw [centralFirstDiff_def, centralFirstDiff_def,
    show i + p + 1 = (i + 1) + p by ring, show i + p - 1 = (i - 1) + p by ring,
    hv (i + 1), hv (i - 1)]

/-- Central second spatial difference preserves periodicity of period $p$. -/
theorem periodic_centralSecondDiff (h : ℝ) {v : ℤ → ℝ} {p : ℤ} (hv : Function.Periodic v p) :
    Function.Periodic (centralSecondDiff h v) p := fun i ↦ by
  rw [centralSecondDiff_def, centralSecondDiff_def,
    show i + p + 1 = (i + 1) + p by ring, show i + p - 1 = (i - 1) + p by ring,
    hv (i + 1), hv i, hv (i - 1)]

/-- The discrete skew-symmetric bilinear operator $\psi(u, v)$ preserves periodicity. -/
theorem periodic_psiOp (h : ℝ) {u v : ℤ → ℝ} {p : ℤ}
    (hu : Function.Periodic u p) (hv : Function.Periodic v p) :
    Function.Periodic (psiOp h u v) p := fun i ↦ by
  have huv : Function.Periodic (fun j ↦ u j * v j) p := fun j ↦ by dsimp only; rw [hu j, hv j]
  simp only [psiOp_apply, hu i, periodic_centralFirstDiff h hv i,
    periodic_centralFirstDiff h huv i]

/-- Temporal midpoint averaging preserves spatial periodicity. -/
theorem periodic_timeAvg {v : ℕ → ℤ → ℝ} {n : ℕ} {p : ℤ}
    (hvn : Function.Periodic (v n) p) (hvn1 : Function.Periodic (v (n + 1)) p) :
    Function.Periodic (timeAvg v n) p := fun i ↦ by
  simp only [timeAvg_apply, hvn i, hvn1 i]

/-- Temporal forward difference quotient preserves spatial periodicity. -/
theorem periodic_timeDiff (τ : ℝ) {v : ℕ → ℤ → ℝ} {n : ℕ} {p : ℤ}
    (hvn : Function.Periodic (v n) p) (hvn1 : Function.Periodic (v (n + 1)) p) :
    Function.Periodic (timeDiff τ v n) p := fun i ↦ by
  simp only [timeDiff_apply, hvn i, hvn1 i]

/-- The spatial nonlinear momentum operator preserves spatial periodicity. -/
theorem periodic_spatialMomOp (h κ σ μ Ω : ℝ) {um ρm : ℤ → ℝ} {p : ℤ}
    (hum : Function.Periodic um p) (hρm : Function.Periodic ρm p) :
    Function.Periodic (spatialMomOp h κ σ μ Ω um ρm) p := fun i ↦ by
  have hd2 := periodic_centralSecondDiff h hum
  have hprod : Function.Periodic (fun j ↦ ρm j * um j) p := fun j ↦ by
    dsimp only; rw [hρm j, hum j]
  simp only [spatialMomOp_apply, periodic_centralFirstDiff h hum i,
    periodic_psiOp h hum hum i, periodic_psiOp h hd2 hum i,
    periodic_centralFirstDiff h hd2 i, hρm i, periodic_centralFirstDiff h hρm i,
    periodic_centralFirstDiff h hprod i]

/-! ### 2. Inner Products, Norms, Cauchy--Schwarz, and Midpoint Inequalities -/

/-- Symmetry of the discrete $L^2$ inner product. -/
theorem gridInner_comm (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gridInner M h u v = gridInner M h v u := by
  rw [gridInner_def, gridInner_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

/-- Left additivity of `gridInner`. -/
theorem gridInner_add_left (M : ℕ) (h : ℝ) (u₁ u₂ v : ℤ → ℝ) :
    gridInner M h (fun i ↦ u₁ i + u₂ i) v = gridInner M h u₁ v + gridInner M h u₂ v := by
  rw [gridInner_def, gridInner_def, gridInner_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ add_mul (u₁ i) (u₂ i) (v i)

/-- Right additivity of `gridInner`. -/
theorem gridInner_add_right (M : ℕ) (h : ℝ) (u v₁ v₂ : ℤ → ℝ) :
    gridInner M h u (fun i ↦ v₁ i + v₂ i) = gridInner M h u v₁ + gridInner M h u v₂ := by
  rw [gridInner_comm, gridInner_add_left, gridInner_comm M h v₁ u, gridInner_comm M h v₂ u]

/-- Left subtraction linearity of `gridInner`. -/
theorem gridInner_sub_left (M : ℕ) (h : ℝ) (u₁ u₂ v : ℤ → ℝ) :
    gridInner M h (fun i ↦ u₁ i - u₂ i) v = gridInner M h u₁ v - gridInner M h u₂ v := by
  rw [gridInner_def, gridInner_def, gridInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ sub_mul (u₁ i) (u₂ i) (v i)

/-- Right subtraction linearity of `gridInner`. -/
theorem gridInner_sub_right (M : ℕ) (h : ℝ) (u v₁ v₂ : ℤ → ℝ) :
    gridInner M h u (fun i ↦ v₁ i - v₂ i) = gridInner M h u v₁ - gridInner M h u v₂ := by
  rw [gridInner_comm, gridInner_sub_left, gridInner_comm M h v₁ u, gridInner_comm M h v₂ u]

/-- Left scalar homogeneity of `gridInner`. -/
theorem gridInner_smul_left (M : ℕ) (h c : ℝ) (u v : ℤ → ℝ) :
    gridInner M h (fun i ↦ c * u i) v = c * gridInner M h u v := by
  rw [gridInner_def, gridInner_def, mul_left_comm c h]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc c (u i) (v i)

/-- Right scalar homogeneity of `gridInner`. -/
theorem gridInner_smul_right (M : ℕ) (h c : ℝ) (u v : ℤ → ℝ) :
    gridInner M h u (fun i ↦ c * v i) = c * gridInner M h u v := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]

/-- Zero left argument in `gridInner`. -/
theorem gridInner_zero_left (M : ℕ) (h : ℝ) (v : ℤ → ℝ) :
    gridInner M h (fun _ ↦ 0) v = 0 := by
  rw [gridInner_def]; simp only [zero_mul, Finset.sum_const_zero, mul_zero]

/-- Zero right argument in `gridInner`. -/
theorem gridInner_zero_right (M : ℕ) (h : ℝ) (u : ℤ → ℝ) :
    gridInner M h u (fun _ ↦ 0) = 0 := by
  rw [gridInner_comm, gridInner_zero_left]

/-- Left negation in `gridInner`. -/
theorem gridInner_neg_left (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gridInner M h (fun i ↦ -u i) v = -gridInner M h u v := by
  simpa only [neg_one_mul] using gridInner_smul_left M h (-1) u v

/-- Right negation in `gridInner`. -/
theorem gridInner_neg_right (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gridInner M h u (fun i ↦ -v i) = -gridInner M h u v := by
  rw [gridInner_comm, gridInner_neg_left, gridInner_comm]

private lemma gradInner_eq_gridInner_backwardDiff (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gradInner M h u v = gridInner M h (backwardDiff h u) (backwardDiff h v) := by
  rw [gradInner_def, gridInner_def]

private lemma gridSeminorm1_eq_gridNorm_backwardDiff (M : ℕ) (h : ℝ) (v : ℤ → ℝ) :
    gridSeminorm1 M h v = gridNorm M h (backwardDiff h v) := by
  rw [gridSeminorm1_def, gridNorm_def, gradInner_eq_gridInner_backwardDiff]

/-- Symmetry of the discrete gradient inner product `gradInner`. -/
theorem gradInner_comm (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gradInner M h u v = gradInner M h v u := by
  rw [gradInner_eq_gridInner_backwardDiff, gradInner_eq_gridInner_backwardDiff, gridInner_comm]

/-- Left additivity of `gradInner`. -/
theorem gradInner_add_left (M : ℕ) (h : ℝ) (u₁ u₂ v : ℤ → ℝ) :
    gradInner M h (fun i ↦ u₁ i + u₂ i) v = gradInner M h u₁ v + gradInner M h u₂ v := by
  have hadd : backwardDiff h (fun i ↦ u₁ i + u₂ i) =
      fun i ↦ backwardDiff h u₁ i + backwardDiff h u₂ i :=
    funext fun i ↦ backwardDiff_add h u₁ u₂ i
  rw [gradInner_eq_gridInner_backwardDiff, hadd, gridInner_add_left,
    ← gradInner_eq_gridInner_backwardDiff, ← gradInner_eq_gridInner_backwardDiff]

/-- Right additivity of `gradInner`. -/
theorem gradInner_add_right (M : ℕ) (h : ℝ) (u v₁ v₂ : ℤ → ℝ) :
    gradInner M h u (fun i ↦ v₁ i + v₂ i) = gradInner M h u v₁ + gradInner M h u v₂ := by
  rw [gradInner_comm, gradInner_add_left, gradInner_comm M h v₁ u, gradInner_comm M h v₂ u]

/-- Left subtraction linearity of `gradInner`. -/
theorem gradInner_sub_left (M : ℕ) (h : ℝ) (u₁ u₂ v : ℤ → ℝ) :
    gradInner M h (fun i ↦ u₁ i - u₂ i) v = gradInner M h u₁ v - gradInner M h u₂ v := by
  have hsub : backwardDiff h (fun i ↦ u₁ i - u₂ i) =
      fun i ↦ backwardDiff h u₁ i - backwardDiff h u₂ i := funext fun i ↦ by
    rw [backwardDiff_def, backwardDiff_def, backwardDiff_def]; simp only [smul_eq_mul]; ring
  rw [gradInner_eq_gridInner_backwardDiff, hsub, gridInner_sub_left,
    ← gradInner_eq_gridInner_backwardDiff, ← gradInner_eq_gridInner_backwardDiff]

/-- Right subtraction linearity of `gradInner`. -/
theorem gradInner_sub_right (M : ℕ) (h : ℝ) (u v₁ v₂ : ℤ → ℝ) :
    gradInner M h u (fun i ↦ v₁ i - v₂ i) = gradInner M h u v₁ - gradInner M h u v₂ := by
  rw [gradInner_comm, gradInner_sub_left, gradInner_comm M h v₁ u, gradInner_comm M h v₂ u]

/-- Left scalar homogeneity of `gradInner`. -/
theorem gradInner_smul_left (M : ℕ) (h c : ℝ) (u v : ℤ → ℝ) :
    gradInner M h (fun i ↦ c * u i) v = c * gradInner M h u v := by
  have hsmul : backwardDiff h (fun i ↦ c * u i) = fun i ↦ c * backwardDiff h u i :=
    funext fun i ↦ backwardDiff_smul h c u i
  rw [gradInner_eq_gridInner_backwardDiff, hsmul, gridInner_smul_left,
    ← gradInner_eq_gridInner_backwardDiff]

/-- Right scalar homogeneity of `gradInner`. -/
theorem gradInner_smul_right (M : ℕ) (h c : ℝ) (u v : ℤ → ℝ) :
    gradInner M h u (fun i ↦ c * v i) = c * gradInner M h u v := by
  rw [gradInner_comm, gradInner_smul_left, gradInner_comm]

/-- Nonnegativity of $(v, v)$ for $h \ge 0$. -/
theorem gridInner_self_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℤ → ℝ) :
    0 ≤ gridInner M h v v := by
  rw [gridInner_def]
  exact mul_nonneg hh (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

/-- Nonnegativity of $\langle \delta_x v, \delta_x v \rangle$ for $h \ge 0$. -/
theorem gradInner_self_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℤ → ℝ) :
    0 ≤ gradInner M h v v := by
  rw [gradInner_eq_gridInner_backwardDiff]
  exact gridInner_self_nonneg hh (backwardDiff h v)

/-- Nonnegativity of `gridNorm`. -/
theorem gridNorm_nonneg (M : ℕ) (h : ℝ) (v : ℤ → ℝ) : 0 ≤ gridNorm M h v := by
  rw [gridNorm_def]; exact Real.sqrt_nonneg _

/-- Nonnegativity of `gridSeminorm1`. -/
theorem gridSeminorm1_nonneg (M : ℕ) (h : ℝ) (v : ℤ → ℝ) : 0 ≤ gridSeminorm1 M h v := by
  rw [gridSeminorm1_def]; exact Real.sqrt_nonneg _

/-- Nonnegativity of `gridSupNorm`. -/
theorem gridSupNorm_nonneg (M : ℕ) (v : ℤ → ℝ) : 0 ≤ gridSupNorm M v := by
  rw [gridSupNorm_def]
  split_ifs with hM
  · obtain ⟨i, hi⟩ := hM
    exact (abs_nonneg (v i)).trans (Finset.le_sup' (fun j ↦ |v j|) hi)
  · exact le_rfl

/-- Square of `gridNorm` equals `gridInner` for $h \ge 0$. -/
theorem gridNorm_sq {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℤ → ℝ) :
    gridNorm M h v ^ 2 = gridInner M h v v := by
  rw [gridNorm_def, Real.sq_sqrt (gridInner_self_nonneg hh v)]

/-- Square of `gridSeminorm1` equals `gradInner` for $h \ge 0$. -/
theorem gridSeminorm1_sq {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℤ → ℝ) :
    gridSeminorm1 M h v ^ 2 = gradInner M h v v := by
  rw [gridSeminorm1_def, Real.sq_sqrt (gradInner_self_nonneg hh v)]

/-- For $h > 0$, `gridNorm M h v = 0` if and only if $v_i = 0$ for all $i \in \mathbb{I}_M$. -/
theorem gridNorm_eq_zero_iff {M : ℕ} {h : ℝ} (hh : 0 < h) {v : ℤ → ℝ} :
    gridNorm M h v = 0 ↔ ∀ i ∈ spatialIdx M, v i = 0 := by
  rw [gridNorm_def, Real.sqrt_eq_zero (gridInner_self_nonneg hh.le v), gridInner_def,
    mul_eq_zero, or_iff_right hh.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))]
  exact forall₂_congr fun i _ ↦ mul_self_eq_zero

/-- Pointwise bound $|v_i| \le \|v\|_\infty$ for every $i \in \mathbb{I}_M$. -/
theorem abs_le_gridSupNorm {M : ℕ} (v : ℤ → ℝ) {i : ℤ} (hi : i ∈ spatialIdx M) :
    |v i| ≤ gridSupNorm M v := by
  have hne : (spatialIdx M).Nonempty := ⟨i, hi⟩
  rw [gridSupNorm_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |v j|) hi

/-- Characterization of $\|v\|_\infty \le B$ when $M > 0$. -/
theorem gridSupNorm_le_iff {M : ℕ} (hM : 0 < M) {v : ℤ → ℝ} {B : ℝ} :
    gridSupNorm M v ≤ B ↔ ∀ i ∈ spatialIdx M, |v i| ≤ B := by
  have hne := spatialIdx_nonempty hM
  rw [gridSupNorm_def]
  simp only [hne, ↓reduceDIte, Finset.sup'_le_iff]

/-- Pointwise bound $|v_i| \le C$ on $\mathbb{I}_M$ implies $\|v\|^2 \le L C^2$. -/
theorem gridNorm_sq_le_of_pointwise {M : ℕ} {L C : ℝ} (hL : 0 ≤ L) (hM : 0 < M)
    {v : ℤ → ℝ} (hC : 0 ≤ C) (hv : ∀ i ∈ spatialIdx M, |v i| ≤ C) :
    gridNorm M (gridStep L M) v ^ 2 ≤ L * C ^ 2 := by
  have hh : 0 ≤ gridStep L M := by rw [gridStep_def]; positivity
  rw [gridNorm_sq hh, gridInner_def]
  have hsum : (∑ i ∈ spatialIdx M, v i * v i) ≤ ∑ _ ∈ spatialIdx M, C ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hsq : |v i| ^ 2 ≤ C ^ 2 := (sq_le_sq₀ (abs_nonneg (v i)) hC).mpr (hv i hi)
    rw [sq_abs] at hsq
    linarith [sq (v i)]
  calc
    gridStep L M * ∑ i ∈ spatialIdx M, v i * v i
      ≤ gridStep L M * ∑ _ ∈ spatialIdx M, C ^ 2 := mul_le_mul_of_nonneg_left hsum hh
    _ = ((M : ℝ) * gridStep L M) * C ^ 2 := by
      rw [Finset.sum_const, card_spatialIdx, nsmul_eq_mul]; ring
    _ = L * C ^ 2 := by rw [gridStep_mul_nat L hM]

/-- Pointwise backward-difference bound $|\delta_x v_{i-1/2}| \le C$ on $\mathbb{I}_M$ implies
$|v|_1^2 \le L C^2$. -/
theorem gridSeminorm1_sq_le_of_backwardDiff_le {M : ℕ} {L C : ℝ} (hL : 0 ≤ L) (hM : 0 < M)
    {v : ℤ → ℝ} (hC : 0 ≤ C)
    (hv : ∀ i ∈ spatialIdx M, |backwardDiff (gridStep L M) v i| ≤ C) :
    gridSeminorm1 M (gridStep L M) v ^ 2 ≤ L * C ^ 2 := by
  rw [gridSeminorm1_eq_gridNorm_backwardDiff]
  exact gridNorm_sq_le_of_pointwise hL hM hC hv

/-- Discrete Cauchy--Schwarz inequality $|(u, v)| \le \|u\| \|v\|$ for $h \ge 0$. -/
theorem abs_gridInner_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v : ℤ → ℝ) :
    |gridInner M h u v| ≤ gridNorm M h u * gridNorm M h v := by
  have hcs := mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq (spatialIdx M) u v)
    (sq_nonneg h)
  simp only [sq] at hcs
  have hsq : gridInner M h u v ^ 2 ≤ (gridNorm M h u * gridNorm M h v) ^ 2 := by
    rw [mul_pow, gridNorm_sq hh, gridNorm_sq hh, gridInner_def, gridInner_def, gridInner_def, sq]
    linarith
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (gridNorm_nonneg M h u) (gridNorm_nonneg M h v))

/-- Discrete Cauchy--Schwarz inequality $|\langle \delta_x u, \delta_x v \rangle| \le |u|_1 |v|_1$
for $h \ge 0$. -/
theorem abs_gradInner_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v : ℤ → ℝ) :
    |gradInner M h u v| ≤ gridSeminorm1 M h u * gridSeminorm1 M h v := by
  rw [gradInner_eq_gridInner_backwardDiff, gridSeminorm1_eq_gridNorm_backwardDiff,
    gridSeminorm1_eq_gridNorm_backwardDiff]
  exact abs_gridInner_le hh (backwardDiff h u) (backwardDiff h v)

/-- Midpoint convexity inequality $\|v^{n+1/2}\|^2 \le \frac{1}{2}(\|v^n\|^2 + \|v^{n+1}\|^2)$. -/
theorem gridNorm_timeAvg_sq_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℕ → ℤ → ℝ) (n : ℕ) :
    gridNorm M h (timeAvg v n) ^ 2 ≤
      (1 / 2 : ℝ) * (gridNorm M h (v n) ^ 2 + gridNorm M h (v (n + 1)) ^ 2) := by
  rw [gridNorm_sq hh, gridNorm_sq hh, gridNorm_sq hh, gridInner_def, gridInner_def, gridInner_def]
  have hsum : (∑ i ∈ spatialIdx M, timeAvg v n i * timeAvg v n i) ≤
      (1 / 2 : ℝ) *
        ((∑ i ∈ spatialIdx M, v n i * v n i) + ∑ i ∈ spatialIdx M, v (n + 1) i * v (n + 1) i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [timeAvg_apply]
    nlinarith [sq_nonneg (v n i - v (n + 1) i)]
  linarith [mul_le_mul_of_nonneg_left hsum hh]

/-- Midpoint convexity inequality $|v^{n+1/2}|_1^2 \le \frac{1}{2}(|v^n|_1^2 + |v^{n+1}|_1^2)$. -/
theorem gridSeminorm1_timeAvg_sq_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℕ → ℤ → ℝ) (n : ℕ) :
    gridSeminorm1 M h (timeAvg v n) ^ 2 ≤
      (1 / 2 : ℝ) * (gridSeminorm1 M h (v n) ^ 2 + gridSeminorm1 M h (v (n + 1)) ^ 2) := by
  have hcomm : backwardDiff h (timeAvg v n) = timeAvg (fun k ↦ backwardDiff h (v k)) n :=
    funext fun i ↦ by
      rw [backwardDiff_def, timeAvg_apply, timeAvg_apply, timeAvg_apply, backwardDiff_def,
        backwardDiff_def]
      simp only [smul_eq_mul]; ring
  rw [gridSeminorm1_eq_gridNorm_backwardDiff, hcomm,
    gridSeminorm1_eq_gridNorm_backwardDiff, gridSeminorm1_eq_gridNorm_backwardDiff]
  exact gridNorm_timeAvg_sq_le hh (fun k ↦ backwardDiff h (v k)) n

/-- Squared norm of a difference satisfies $\|u - v\|^2 \le 2(\|u\|^2 + \|v\|^2)$ for $h \ge 0$. -/
theorem gridNorm_sub_sq_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v : ℤ → ℝ) :
    gridNorm M h (fun i ↦ u i - v i) ^ 2 ≤ 2 * (gridNorm M h u ^ 2 + gridNorm M h v ^ 2) := by
  rw [gridNorm_sq hh, gridNorm_sq hh, gridNorm_sq hh, gridInner_def, gridInner_def, gridInner_def]
  have hsum : (∑ i ∈ spatialIdx M, (u i - v i) * (u i - v i)) ≤
      2 * ((∑ i ∈ spatialIdx M, u i * u i) + ∑ i ∈ spatialIdx M, v i * v i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u i + v i)]
  linarith [mul_le_mul_of_nonneg_left hsum hh]

/-- Triangle inequality $\|u + v\| \le \|u\| + \|v\|$ for $h \ge 0$. -/
theorem gridNorm_add_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v : ℤ → ℝ) :
    gridNorm M h (fun i ↦ u i + v i) ≤ gridNorm M h u + gridNorm M h v := by
  have hcs := (le_abs_self (gridInner M h u v)).trans (abs_gridInner_le hh u v)
  have hsq : gridNorm M h (fun i ↦ u i + v i) ^ 2 ≤ (gridNorm M h u + gridNorm M h v) ^ 2 := by
    rw [gridNorm_sq hh, gridInner_add_left, gridInner_add_right, gridInner_add_right,
      gridInner_comm M h v u, ← gridNorm_sq hh u, ← gridNorm_sq hh v]
    nlinarith
  exact (le_abs_self _).trans
    (abs_le_of_sq_le_sq hsq (add_nonneg (gridNorm_nonneg M h u) (gridNorm_nonneg M h v)))

/-- Triangle inequality $|u + v|_1 \le |u|_1 + |v|_1$ for $h \ge 0$. -/
theorem gridSeminorm1_add_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v : ℤ → ℝ) :
    gridSeminorm1 M h (fun i ↦ u i + v i) ≤ gridSeminorm1 M h u + gridSeminorm1 M h v := by
  have hadd : backwardDiff h (fun i ↦ u i + v i) =
      fun i ↦ backwardDiff h u i + backwardDiff h v i :=
    funext fun i ↦ backwardDiff_add h u v i
  rw [gridSeminorm1_eq_gridNorm_backwardDiff, hadd,
    gridSeminorm1_eq_gridNorm_backwardDiff, gridSeminorm1_eq_gridNorm_backwardDiff]
  exact gridNorm_add_le hh (backwardDiff h u) (backwardDiff h v)

/-! ### 3. Summation by Parts, Periodic Sobolev Embeddings, and Temporal Product Identity -/

/-- Discrete summation by parts for the central first difference: $(\Delta_x u, v) = -(u, \Delta_x
v)$ for $M$-periodic $u, v$. -/
theorem gridInner_centralFirstDiff_skew {M : ℕ} (h : ℝ) {u v : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) (hv : Function.Periodic v (M : ℤ)) :
    gridInner M h (centralFirstDiff h u) v = -gridInner M h u (centralFirstDiff h v) := by
  have hf1 : Function.Periodic (fun i ↦ u i * v (i - 1)) (M : ℤ) := fun i ↦ by
    dsimp only; rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hu i, hv (i - 1)]
  have hf2 : Function.Periodic (fun i ↦ u (i - 1) * v i) (M : ℤ) := fun i ↦ by
    dsimp only; rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hu (i - 1), hv i]
  have hs1 : (∑ i ∈ spatialIdx M, u (i + 1) * v i) = ∑ i ∈ spatialIdx M, u i * v (i - 1) := by
    simpa only [add_sub_cancel_right] using sum_spatialIdx_shift_add_one hf1
  have hs2 : (∑ i ∈ spatialIdx M, u (i - 1) * v i) = ∑ i ∈ spatialIdx M, u i * v (i + 1) := by
    simpa only [add_sub_cancel_right] using (sum_spatialIdx_shift_add_one hf2).symm
  rw [gridInner_def, gridInner_def]
  have hlhs : (∑ i ∈ spatialIdx M, centralFirstDiff h u i * v i) =
      (2 * h)⁻¹ * ((∑ i ∈ spatialIdx M, u (i + 1) * v i) -
        ∑ i ∈ spatialIdx M, u (i - 1) * v i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralFirstDiff_def]; simp only [smul_eq_mul]; ring
  have hrhs : (∑ i ∈ spatialIdx M, u i * centralFirstDiff h v i) =
      (2 * h)⁻¹ * ((∑ i ∈ spatialIdx M, u i * v (i + 1)) -
        ∑ i ∈ spatialIdx M, u i * v (i - 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralFirstDiff_def]; simp only [smul_eq_mul]; ring
  rw [hlhs, hrhs, hs1, hs2]; ring

/-- Skew-symmetry corollary $(\Delta_x u, u) = 0$ for any $M$-periodic $u$. -/
theorem gridInner_centralFirstDiff_self {M : ℕ} (h : ℝ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) :
    gridInner M h (centralFirstDiff h u) u = 0 := by
  have hskew := gridInner_centralFirstDiff_skew h hu hu
  rw [gridInner_comm M h u] at hskew
  linarith

/-- Orthogonality $(\psi(u, v), v) = 0$ for any $M$-periodic $u, v$. -/
theorem gridInner_psiOp_self {M : ℕ} (h : ℝ) {u v : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) (hv : Function.Periodic v (M : ℤ)) :
    gridInner M h (psiOp h u v) v = 0 := by
  have huv : Function.Periodic (fun j ↦ u j * v j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hu j, hv j]
  have hexp : psiOp h u v = fun i ↦
      (1 / 3 : ℝ) * (u i * centralFirstDiff h v i) +
        (1 / 3 : ℝ) * centralFirstDiff h (fun j ↦ u j * v j) i :=
    funext fun i ↦ by simp only [psiOp_apply]; ring
  have hmul : gridInner M h (fun i ↦ u i * centralFirstDiff h v i) v =
      gridInner M h (fun j ↦ u j * v j) (centralFirstDiff h v) := by
    rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, gridInner_add_left, gridInner_smul_left, gridInner_smul_left, hmul,
    gridInner_centralFirstDiff_skew h huv hv]; ring

/-- Discrete summation by parts for the central second difference:
$(\delta_x^2 u, v) = -\langle \delta_x u, \delta_x v \rangle$ for $M$-periodic $u, v$. -/
theorem gridInner_centralSecondDiff_eq_neg_gradInner {M : ℕ} (h : ℝ) {u v : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) (hv : Function.Periodic v (M : ℤ)) :
    gridInner M h (centralSecondDiff h u) v = -gradInner M h u v := by
  have hf : Function.Periodic (fun i ↦ (u i - u (i - 1)) * v (i - 1)) (M : ℤ) := fun i ↦ by
    dsimp only
    rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hu i, hu (i - 1), hv (i - 1)]
  have hshift : (∑ i ∈ spatialIdx M, (u (i + 1) - u i) * v i) =
      ∑ i ∈ spatialIdx M, (u i - u (i - 1)) * v (i - 1) := by
    simpa only [add_sub_cancel_right] using sum_spatialIdx_shift_add_one hf
  rw [gridInner_def, gradInner_def]
  have hlhs : (∑ i ∈ spatialIdx M, centralSecondDiff h u i * v i) =
      (h ^ 2)⁻¹ * ((∑ i ∈ spatialIdx M, (u (i + 1) - u i) * v i) -
        ∑ i ∈ spatialIdx M, (u i - u (i - 1)) * v i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralSecondDiff_def]; simp only [smul_eq_mul]; ring
  have hrhs : (∑ i ∈ spatialIdx M, backwardDiff h u i * backwardDiff h v i) =
      (h ^ 2)⁻¹ * ∑ i ∈ spatialIdx M, (u i - u (i - 1)) * (v i - v (i - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [backwardDiff_def, backwardDiff_def, sq, mul_inv]; simp only [smul_eq_mul]; ring
  have hdiff : (∑ i ∈ spatialIdx M, (u i - u (i - 1)) * v (i - 1)) -
        (∑ i ∈ spatialIdx M, (u i - u (i - 1)) * v i) =
      -∑ i ∈ spatialIdx M, (u i - u (i - 1)) * (v i - v (i - 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, hrhs, hshift, hdiff]; ring

/-- Bundled four-part periodic summation-by-parts and skew-symmetry identities. -/
theorem lemma2_1 {M : ℕ} (h : ℝ) {u v : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) (hv : Function.Periodic v (M : ℤ)) :
    gridInner M h (psiOp h u v) v = 0 ∧
      gridInner M h (centralFirstDiff h u) u = 0 ∧
      gridInner M h (centralFirstDiff h u) v = -gridInner M h u (centralFirstDiff h v) ∧
      gridInner M h (centralSecondDiff h u) v = -gradInner M h u v :=
  ⟨gridInner_psiOp_self h hu hv, gridInner_centralFirstDiff_self h hu,
    gridInner_centralFirstDiff_skew h hu hv, gridInner_centralSecondDiff_eq_neg_gradInner h hu hv⟩

/-- Skew-symmetry of the dispersive third-difference operator:
$(\Delta_x \delta_x^2 u, u) = 0$ for $M$-periodic $u$. -/
theorem gridInner_centralFirstDiff_centralSecondDiff_self {M : ℕ} (h : ℝ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) :
    gridInner M h (centralFirstDiff h (centralSecondDiff h u)) u = 0 := by
  have hcomm : centralFirstDiff h (centralSecondDiff h u) =
      centralSecondDiff h (centralFirstDiff h u) := funext fun i ↦ by
    rw [centralFirstDiff_def, centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def,
      centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def]
    simp only [smul_eq_mul, show i + 1 + 1 = i + 2 by ring, add_sub_cancel_right,
      sub_add_cancel, show i - 1 - 1 = i - 2 by ring]; ring
  have hbcomm : backwardDiff h (centralFirstDiff h u) =
      centralFirstDiff h (backwardDiff h u) := funext fun i ↦ by
    rw [backwardDiff_def, centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def,
      backwardDiff_def, backwardDiff_def]
    simp only [smul_eq_mul, add_sub_cancel_right, show i - 1 + 1 = i by ring]; ring
  rw [hcomm, gridInner_centralSecondDiff_eq_neg_gradInner h (periodic_centralFirstDiff h hu) hu,
    gradInner_eq_gridInner_backwardDiff, hbcomm,
    gridInner_centralFirstDiff_self h (periodic_backwardDiff h hu), neg_zero]

/-- Commuted dispersive skew-symmetry $(\delta_x^2 \Delta_x u, u) = 0$ for $M$-periodic $u$. -/
theorem gridInner_centralSecondDiff_centralFirstDiff_self {M : ℕ} (h : ℝ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) :
    gridInner M h (centralSecondDiff h (centralFirstDiff h u)) u = 0 := by
  have hcomm : centralSecondDiff h (centralFirstDiff h u) =
      centralFirstDiff h (centralSecondDiff h u) := funext fun i ↦ by
    rw [centralFirstDiff_def, centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def,
      centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def]
    simp only [smul_eq_mul, show i + 1 + 1 = i + 2 by ring, add_sub_cancel_right,
      sub_add_cancel, show i - 1 - 1 = i - 2 by ring]; ring
  rw [hcomm, gridInner_centralFirstDiff_centralSecondDiff_self h hu]

/-- Conservation identity $(\Delta_x u, 1) = 0$ for $M$-periodic $u$. -/
theorem gridInner_centralFirstDiff_one {M : ℕ} (h : ℝ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) :
    gridInner M h (centralFirstDiff h u) (fun _ ↦ 1) = 0 := by
  have hone : Function.Periodic (fun _ : ℤ ↦ (1 : ℝ)) (M : ℤ) := fun _ ↦ rfl
  have hd1 : centralFirstDiff h (fun _ : ℤ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun i ↦ by
    rw [centralFirstDiff_def]; simp only [sub_self, smul_zero]
  rw [gridInner_centralFirstDiff_skew h hu hone, hd1, gridInner_zero_right, neg_zero]

/-- Conservation identity $(\delta_x^2 u, 1) = 0$ for $M$-periodic $u$. -/
theorem gridInner_centralSecondDiff_one {M : ℕ} (h : ℝ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) :
    gridInner M h (centralSecondDiff h u) (fun _ ↦ 1) = 0 := by
  have hone : Function.Periodic (fun _ : ℤ ↦ (1 : ℝ)) (M : ℤ) := fun _ ↦ rfl
  have hgrad : gradInner M h u (fun _ ↦ 1) = 0 := by
    rw [gradInner_def]
    have hb1 : ∀ i : ℤ, backwardDiff h (fun _ : ℤ ↦ (1 : ℝ)) i = 0 := fun i ↦ by
      rw [backwardDiff_def]; simp only [sub_self, smul_zero]
    simp only [hb1, mul_zero, Finset.sum_const_zero, mul_zero]
  rw [gridInner_centralSecondDiff_eq_neg_gradInner h hu hone, hgrad, neg_zero]

/-- Bound $\|\Delta_x v\| \le |v|_1$ for $h \ge 0$ and $M$-periodic $v$. -/
theorem gridNorm_centralFirstDiff_le_seminorm1 {M : ℕ} {h : ℝ} (hh : 0 ≤ h) {v : ℤ → ℝ}
    (hv : Function.Periodic v (M : ℤ)) :
    gridNorm M h (centralFirstDiff h v) ≤ gridSeminorm1 M h v := by
  have hd : Function.Periodic (fun i ↦ backwardDiff h v i ^ 2) (M : ℤ) := fun i ↦ by
    dsimp only; rw [periodic_backwardDiff h hv i]
  have hshift := sum_spatialIdx_shift_add_one hd
  have hsq : gridNorm M h (centralFirstDiff h v) ^ 2 ≤ gridSeminorm1 M h v ^ 2 := by
    rw [gridNorm_sq hh, gridSeminorm1_sq hh, gridInner_def, gradInner_def]
    refine mul_le_mul_of_nonneg_left ?_ hh
    have hpt : (∑ i ∈ spatialIdx M, centralFirstDiff h v i * centralFirstDiff h v i) ≤
        ∑ i ∈ spatialIdx M,
          (1 / 2 : ℝ) * (backwardDiff h v (i + 1) ^ 2 + backwardDiff h v i ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hid : centralFirstDiff h v i =
          (1 / 2 : ℝ) * (backwardDiff h v (i + 1) + backwardDiff h v i) := by
        rw [centralFirstDiff_eq_half_add, forwardDiff_def, backwardDiff_def, backwardDiff_def]
        simp only [smul_eq_mul, add_sub_cancel_right]
      rw [hid]
      nlinarith [sq_nonneg (backwardDiff h v (i + 1) - backwardDiff h v i)]
    refine hpt.trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    exact (by simp only [sq]; ring :
      (1 / 2 : ℝ) * ((∑ i ∈ spatialIdx M, backwardDiff h v i ^ 2) +
          ∑ i ∈ spatialIdx M, backwardDiff h v i ^ 2) =
        ∑ i ∈ spatialIdx M, backwardDiff h v i * backwardDiff h v i).le
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (gridSeminorm1_nonneg M h v))

/-- Inverse estimate $\|\Delta_x v\| \le \frac{1}{h} \|v\|$ for $h > 0$ and $M$-periodic $v$. -/
theorem gridNorm_centralFirstDiff_le_inv_h {M : ℕ} {h : ℝ} (hh : 0 < h) {v : ℤ → ℝ}
    (hv : Function.Periodic v (M : ℤ)) :
    gridNorm M h (centralFirstDiff h v) ≤ (1 / h) * gridNorm M h v := by
  have hv2 : Function.Periodic (fun i ↦ v i ^ 2) (M : ℤ) := fun i ↦ by dsimp only; rw [hv i]
  have hs1 := sum_spatialIdx_shift_add_one hv2
  have hs2 := sum_spatialIdx_shift_sub_one hv2
  have hsq : gridNorm M h (centralFirstDiff h v) ^ 2 ≤ ((1 / h) * gridNorm M h v) ^ 2 := by
    rw [mul_pow, gridNorm_sq hh.le, gridNorm_sq hh.le, gridInner_def, gridInner_def]
    have hpt : (∑ i ∈ spatialIdx M, centralFirstDiff h v i * centralFirstDiff h v i) ≤
        (1 / h) ^ 2 * ∑ i ∈ spatialIdx M, (1 / 2 : ℝ) * (v (i + 1) ^ 2 + v (i - 1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [centralFirstDiff_def]; simp only [smul_eq_mul]
      rw [show (2 * h)⁻¹ = (1 / 2 : ℝ) * (1 / h) by field_simp]
      have hsub : (v (i + 1) - v (i - 1)) ^ 2 ≤ 2 * (v (i + 1) ^ 2 + v (i - 1) ^ 2) := by
        nlinarith [sq_nonneg (v (i + 1) + v (i - 1))]
      nlinarith [mul_le_mul_of_nonneg_left hsub (sq_nonneg ((1 / 2 : ℝ) * (1 / h)))]
    have hmul := mul_le_mul_of_nonneg_left hpt hh.le
    have hrw : (∑ i ∈ spatialIdx M, (1 / 2 : ℝ) * (v (i + 1) ^ 2 + v (i - 1) ^ 2)) =
        ∑ i ∈ spatialIdx M, v i * v i := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2]; simp only [sq]; ring
    rw [hrw] at hmul; linarith
  exact (le_abs_self _).trans
    (abs_le_of_sq_le_sq hsq (mul_nonneg (by positivity) (gridNorm_nonneg M h v)))

/-- Temporal difference-midpoint identity
$(\delta_t v^{n+1/2}, v^{n+1/2}) = \frac{1}{2\tau}(\|v^{n+1}\|^2 - \|v^n\|^2)$ for $h \ge 0$. -/
theorem gridInner_timeDiff_timeAvg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) (v : ℕ → ℤ → ℝ)
    (n : ℕ) :
    gridInner M h (timeDiff τ v n) (timeAvg v n) =
      (1 / (2 * τ)) * (gridNorm M h (v (n + 1)) ^ 2 - gridNorm M h (v n) ^ 2) := by
  rw [gridNorm_sq hh, gridNorm_sq hh, gridInner_def, gridInner_def, gridInner_def,
    ← mul_sub, mul_left_comm (1 / (2 * τ)) h]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [timeDiff_apply, timeAvg_apply, div_eq_mul_inv, one_mul, mul_inv]; ring

/-- Temporal gradient difference-midpoint identity
$\langle \delta_x \delta_t v^{n+1/2}, \delta_x v^{n+1/2} \rangle =
\frac{1}{2\tau}(|v^{n+1}|_1^2 - |v^n|_1^2)$ for $h \ge 0$. -/
theorem gradInner_timeDiff_timeAvg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) (v : ℕ → ℤ → ℝ)
    (n : ℕ) :
    gradInner M h (timeDiff τ v n) (timeAvg v n) =
      (1 / (2 * τ)) * (gridSeminorm1 M h (v (n + 1)) ^ 2 - gridSeminorm1 M h (v n) ^ 2) := by
  have hd : backwardDiff h (timeDiff τ v n) = timeDiff τ (fun k ↦ backwardDiff h (v k)) n :=
    funext fun i ↦ by
      rw [backwardDiff_def, timeDiff_apply, timeDiff_apply, timeDiff_apply,
        backwardDiff_def, backwardDiff_def]
      simp only [smul_eq_mul, div_eq_mul_inv]; ring
  have ha : backwardDiff h (timeAvg v n) = timeAvg (fun k ↦ backwardDiff h (v k)) n :=
    funext fun i ↦ by
      rw [backwardDiff_def, timeAvg_apply, timeAvg_apply, timeAvg_apply,
        backwardDiff_def, backwardDiff_def]
      simp only [smul_eq_mul]; ring
  rw [gradInner_eq_gridInner_backwardDiff, hd, ha,
    gridSeminorm1_eq_gridNorm_backwardDiff, gridSeminorm1_eq_gridNorm_backwardDiff]
  exact gridInner_timeDiff_timeAvg hh τ (fun k ↦ backwardDiff h (v k)) n

private lemma sum_Icc_sub_pred {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℝ) :
    (∑ m ∈ Finset.Icc (a + 1) b, (g m - g (m - 1))) = g b - g a := by
  have htele : ∀ n : ℕ, (∑ m ∈ Finset.Icc (a + 1) (a + (n : ℤ)), (g m - g (m - 1))) =
      g (a + (n : ℤ)) - g a := by
    intro n
    induction n with
    | zero =>
      have hempty : Finset.Icc (a + 1) (a + ((0 : ℕ) : ℤ)) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty, Nat.cast_zero, add_zero, sub_self]
    | succ k ih =>
      have hins : Finset.Icc (a + 1) (a + ((k + 1 : ℕ) : ℤ)) =
          insert (a + ((k + 1 : ℕ) : ℤ)) (Finset.Icc (a + 1) (a + (k : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnin : a + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (a + 1) (a + (k : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnin, ih,
        show a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) by push_cast; ring]; ring
  have hb : b = a + ((b - a).toNat : ℤ) := by omega
  conv_lhs => rw [hb]
  conv_rhs => rw [hb]
  exact htele (b - a).toNat

/-- Discrete periodic Sobolev embedding inequality: for $M > 0$, $L > 0$, $\varepsilon > 0$, and
$M$-periodic $v$, $\|v\|_\infty^2 \le \varepsilon |v|_1^2 + (\frac{1}{\varepsilon} +
\frac{1}{L}) \|v\|^2$. -/
theorem lemma2_2_gridSupNorm_sq_le {M : ℕ} {L ε : ℝ} (hM : 0 < M) (hL : 0 < L) (hε : 0 < ε)
    {v : ℤ → ℝ} (hv : Function.Periodic v (M : ℤ)) :
    gridSupNorm M v ^ 2 ≤
      ε * gridSeminorm1 M (gridStep L M) v ^ 2 +
        (1 / ε + 1 / L) * gridNorm M (gridStep L M) v ^ 2 := by
  set h := gridStep L M
  have hh : 0 < h := gridStep_pos hL hM
  have hne := spatialIdx_nonempty hM
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (spatialIdx M) (fun i ↦ |v i|) hne
  obtain ⟨j₀, hj₀, hmin_neg⟩ := Finset.exists_max_image (spatialIdx M) (fun j ↦ -(v j ^ 2)) hne
  have hsup_eq : gridSupNorm M v = |v i₀| :=
    le_antisymm ((gridSupNorm_le_iff hM).mpr hmax) (abs_le_gridSupNorm v hi₀)
  have hmin_bound : v j₀ ^ 2 ≤ (1 / L) * gridNorm M h v ^ 2 := by
    have hsum_ge : (∑ _ ∈ spatialIdx M, v j₀ ^ 2) ≤ ∑ j ∈ spatialIdx M, v j * v j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      linarith [hmin_neg j hj, sq (v j)]
    rw [Finset.sum_const, card_spatialIdx, nsmul_eq_mul] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hh.le
    rw [← mul_assoc, mul_comm h (M : ℝ), gridStep_mul_nat L hM, ← gridInner_def,
      ← gridNorm_sq hh.le] at hmul
    rw [one_div_mul_eq_div, le_div_iff₀ hL]; linarith
  let k₀ : ℤ := if j₀ ≤ i₀ then i₀ else i₀ + (M : ℤ)
  have hi₀_mem := mem_spatialIdx.mp hi₀
  have hj₀_mem := mem_spatialIdx.mp hj₀
  have hk₀_le : j₀ ≤ k₀ ∧ k₀ ≤ j₀ + (M : ℤ) := by dsimp only [k₀]; split_ifs <;> omega
  have hvk₀ : v k₀ = v i₀ := by
    dsimp only [k₀]
    by_cases hji : j₀ ≤ i₀ <;> simp only [hji, ↓reduceIte, hv i₀]
  set g : ℤ → ℝ := fun m ↦
    h * (ε * backwardDiff h v m ^ 2 + (1 / (2 * ε)) * (v m ^ 2 + v (m - 1) ^ 2))
  have hg_nn : ∀ m : ℤ, 0 ≤ g m := fun m ↦ by dsimp only [g]; positivity
  have hg_per : Function.Periodic g (M : ℤ) := fun m ↦ by
    dsimp only [g]
    rw [periodic_backwardDiff h hv m, hv m,
      show m + (M : ℤ) - 1 = (m - 1) + (M : ℤ) by ring, hv (m - 1)]
  have hpt : ∀ m : ℤ, v m ^ 2 - v (m - 1) ^ 2 ≤ g m := fun m ↦ by
    dsimp only [g]
    have hbd : v m - v (m - 1) = h * backwardDiff h v m := by
      rw [backwardDiff_def, smul_eq_mul, mul_inv_cancel_left₀ hh.ne']
    have hdiff : v m ^ 2 - v (m - 1) ^ 2 = h * (backwardDiff h v m * (v m + v (m - 1))) := by
      calc v m ^ 2 - v (m - 1) ^ 2 = (v m - v (m - 1)) * (v m + v (m - 1)) := by ring
        _ = h * (backwardDiff h v m * (v m + v (m - 1))) := by rw [hbd]; ring
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * ε)]
    have hrhs : (2 * ε) * (ε * backwardDiff h v m ^ 2 +
          (1 / (2 * ε)) * (v m ^ 2 + v (m - 1) ^ 2)) =
        2 * ε ^ 2 * backwardDiff h v m ^ 2 + v m ^ 2 + v (m - 1) ^ 2 := by field_simp; ring
    rw [hrhs]
    nlinarith [sq_nonneg (ε * backwardDiff h v m - v m),
      sq_nonneg (ε * backwardDiff h v m - v (m - 1))]
  have hsub : Finset.Icc (j₀ + 1) k₀ ⊆ Finset.Icc (j₀ + 1) (j₀ + (M : ℤ)) := by
    intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  have htele : v k₀ ^ 2 - v j₀ ^ 2 ≤ ∑ m ∈ spatialIdx M, g m := by
    calc
      v k₀ ^ 2 - v j₀ ^ 2
        = ∑ m ∈ Finset.Icc (j₀ + 1) k₀, (v m ^ 2 - v (m - 1) ^ 2) :=
          (sum_Icc_sub_pred hk₀_le.1 (fun m ↦ v m ^ 2)).symm
      _ ≤ ∑ m ∈ Finset.Icc (j₀ + 1) k₀, g m := Finset.sum_le_sum fun m _ ↦ hpt m
      _ ≤ ∑ m ∈ Finset.Icc (j₀ + 1) (j₀ + (M : ℤ)), g m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hg_nn m
      _ = ∑ m ∈ spatialIdx M, g m := sum_Icc_eq_sum_spatialIdx hg_per j₀
  have hg_sum : (∑ m ∈ spatialIdx M, g m) =
      ε * gridSeminorm1 M h v ^ 2 + (1 / ε) * gridNorm M h v ^ 2 := by
    have hv2_per : Function.Periodic (fun m ↦ v m ^ 2) (M : ℤ) := fun m ↦ by
      dsimp only; rw [hv m]
    dsimp only [g]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, sum_spatialIdx_shift_sub_one hv2_per,
      gridSeminorm1_sq hh.le, gridNorm_sq hh.le, gradInner_def, gridInner_def]
    simp only [sq]; field_simp; ring
  rw [hsup_eq, sq_abs, ← hvk₀]; linarith

private lemma periodic_sub_int_mul {L : ℝ} {w : ℝ → ℝ} (hper : Function.Periodic w L)
    (k : ℤ) (x : ℝ) : w (x - (k : ℝ) * L) = w x := by
  induction k using Int.induction_on with
  | zero => simp only [Int.cast_zero, zero_mul, sub_zero]
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x - ((n : ℝ) + 1) * L = (x - (n : ℝ) * L) - L by ring, hper.sub_eq, ih]
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x - (-(n : ℝ) - 1) * L = (x - -(n : ℝ) * L) + L by ring, hper, ih]

/-- Continuous periodic Sobolev embedding inequality: for $L > 0$, $\varepsilon > 0$, and an
$L$-periodic $C^1$ function $w : \mathbb{R} \to \mathbb{R}$,
$w(x)^2 \le \varepsilon \int_0^L w'(y)^2\,\mathrm{d}y + (\frac{1}{\varepsilon} + \frac{1}{L})
\int_0^L w(y)^2\,\mathrm{d}y$ for every $x \in \mathbb{R}$. -/
theorem cont_periodic_sq_le {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hper : Function.Periodic w L) (x : ℝ) :
    w x ^ 2 ≤
      ε * (∫ y in (0 : ℝ)..L, deriv w y ^ 2) +
        (1 / ε + 1 / L) * (∫ y in (0 : ℝ)..L, w y ^ 2) := by
  have hw_cont : Continuous w := hw.continuous
  have hw_diff : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hdw_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hdw_per : Function.Periodic (deriv w) L := fun y ↦ by
    have h1 : HasDerivAt (fun z ↦ w (z + L)) (deriv w (y + L)) y :=
      (hw_diff (y + L)).hasDerivAt.comp_add_const y L
    rw [show (fun z ↦ w (z + L)) = w from funext hper] at h1
    exact h1.unique (hw_diff y).hasDerivAt
  obtain ⟨y₀, _, hy₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hL.le⟩ (hw_cont.pow 2).continuousOn
  have hmin_int : w y₀ ^ 2 ≤ (1 / L) * ∫ y in (0 : ℝ)..L, w y ^ 2 := by
    have hint : L * w y₀ ^ 2 ≤ ∫ y in (0 : ℝ)..L, w y ^ 2 := by
      have hc : (∫ _ in (0 : ℝ)..L, w y₀ ^ 2) = L * w y₀ ^ 2 := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        ((hw_cont.pow 2).intervalIntegrable 0 L) fun y hy ↦ hy₀_min hy
    rw [one_div_mul_eq_div, le_div_iff₀ hL]; linarith
  let k : ℤ := ⌊(x - y₀) / L⌋
  let x₀ : ℝ := x - (k : ℝ) * L
  have hx₀_lo : y₀ ≤ x₀ := by
    have hfl : (k : ℝ) * L ≤ x - y₀ := (le_div_iff₀ hL).mp (Int.floor_le ((x - y₀) / L))
    dsimp only [x₀]; linarith
  have hx₀_hi : x₀ ≤ y₀ + L := by
    have hlt : x - y₀ < ((k : ℝ) + 1) * L :=
      (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x - y₀) / L))
    dsimp only [x₀]; linarith
  have hwx₀ : w x₀ = w x := periodic_sub_int_mul hper k x
  have h2wdw_cont : Continuous (fun y : ℝ ↦ (2 : ℝ) * w y * deriv w y) :=
    (continuous_const.mul hw_cont).mul hdw_cont
  have hftc : (∫ y in y₀..x₀, (2 : ℝ) * w y * deriv w y) = w x₀ ^ 2 - w y₀ ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ w z ^ 2) (fun y _ ↦ ?_)
      (h2wdw_cont.intervalIntegrable y₀ x₀)
    convert (hw_diff y).hasDerivAt.pow 2 using 1; ring
  set F : ℝ → ℝ := fun y ↦ ε * deriv w y ^ 2 + (1 / ε) * w y ^ 2
  have hF1_cont : Continuous (fun y : ℝ ↦ ε * deriv w y ^ 2) :=
    continuous_const.mul (hdw_cont.pow 2)
  have hF2_cont : Continuous (fun y : ℝ ↦ (1 / ε) * w y ^ 2) :=
    continuous_const.mul (hw_cont.pow 2)
  have hF_cont : Continuous F := hF1_cont.add hF2_cont
  have hF_nn : ∀ y : ℝ, 0 ≤ F y := fun y ↦ by dsimp only [F]; positivity
  have hF_per : Function.Periodic F L := fun y ↦ by dsimp only [F]; rw [hdw_per y, hper y]
  have hyoung : ∀ y : ℝ, (2 : ℝ) * w y * deriv w y ≤ F y := fun y ↦ by
    dsimp only [F]
    rw [← mul_le_mul_iff_right₀ hε,
      show ε * (ε * deriv w y ^ 2 + (1 / ε) * w y ^ 2) = ε ^ 2 * deriv w y ^ 2 + w y ^ 2 by
        field_simp]
    nlinarith [sq_nonneg (ε * deriv w y - w y)]
  have hstep1 : w x₀ ^ 2 - w y₀ ^ 2 ≤ ∫ y in y₀..x₀, F y := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on hx₀_lo (h2wdw_cont.intervalIntegrable y₀ x₀)
      (hF_cont.intervalIntegrable y₀ x₀) fun y _ ↦ hyoung y
  have hstep2 : (∫ y in y₀..x₀, F y) ≤ ∫ y in y₀..(y₀ + L), F y := by
    have hsplit : (∫ y in y₀..x₀, F y) + (∫ y in x₀..(y₀ + L), F y) =
        ∫ y in y₀..(y₀ + L), F y :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable y₀ x₀) (hF_cont.intervalIntegrable x₀ (y₀ + L))
    have htail : 0 ≤ ∫ y in x₀..(y₀ + L), F y :=
      intervalIntegral.integral_nonneg hx₀_hi fun y _ ↦ hF_nn y
    linarith
  have hstep3 : (∫ y in y₀..(y₀ + L), F y) =
      ε * (∫ y in (0 : ℝ)..L, deriv w y ^ 2) + (1 / ε) * (∫ y in (0 : ℝ)..L, w y ^ 2) := by
    have hper_int := hF_per.intervalIntegral_add_eq y₀ 0
    rw [zero_add] at hper_int
    rw [hper_int, show F = fun y ↦ (fun z ↦ ε * deriv w z ^ 2) y +
      (fun z ↦ (1 / ε) * w z ^ 2) y from rfl,
      intervalIntegral.integral_add (hF1_cont.intervalIntegrable 0 L)
        (hF2_cont.intervalIntegrable 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [← hwx₀]; linarith

/-- Temporal difference-product identity decomposing
$(\delta_t u^{n+1/2}, u^{n+1/2} v^{n+1/2})$ into the exact two-level difference of cubic moments
and quadratic temporal-difference remainder terms. -/
theorem lemma2_3_timeDiff_inner_mul (M : ℕ) (h τ : ℝ) (u v : ℕ → ℤ → ℝ) (n : ℕ) :
    gridInner M h (timeDiff τ u n) (fun i ↦ timeAvg u n i * timeAvg v n i) =
      (1 / (2 * τ)) *
        (gridInner M h (u (n + 1)) (fun i ↦ u (n + 1) i * v (n + 1) i) -
          gridInner M h (u n) (fun i ↦ u n i * v n i)) -
      (1 / 4 : ℝ) *
        gridInner M h (fun i ↦ u (n + 1) i - u n i)
          (fun i ↦ (u (n + 1) i - u n i) * timeDiff τ v n i) -
      (1 / 2 : ℝ) *
        gridInner M h (fun i ↦ u (n + 1) i * u n i) (timeDiff τ v n) := by
  have hpartA : gridInner M h (timeDiff τ u n)
        (fun i ↦ timeAvg u n i * timeAvg v n i - prodTimeAvg u v n i) =
      -(1 / 4 : ℝ) * gridInner M h (fun i ↦ u (n + 1) i - u n i)
        (fun i ↦ (u (n + 1) i - u n i) * timeDiff τ v n i) := by
    rw [gridInner_def, gridInner_def, mul_left_comm (-(1 / 4 : ℝ)) h]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [timeDiff_apply, timeAvg_apply, prodTimeAvg_apply, div_eq_mul_inv]; ring
  have hpartB : gridInner M h (timeDiff τ u n) (prodTimeAvg u v n) =
      (1 / (2 * τ)) *
        (gridInner M h (u (n + 1)) (fun i ↦ u (n + 1) i * v (n + 1) i) -
          gridInner M h (u n) (fun i ↦ u n i * v n i)) -
      (1 / 2 : ℝ) * gridInner M h (fun i ↦ u (n + 1) i * u n i) (timeDiff τ v n) := by
    rw [gridInner_def, gridInner_def, gridInner_def, gridInner_def, ← mul_sub,
      mul_left_comm (1 / (2 * τ)) h, mul_left_comm (1 / 2 : ℝ) h, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [timeDiff_apply, prodTimeAvg_apply, div_eq_mul_inv, one_mul, mul_inv]; ring
  have hsplit : (fun i ↦ timeAvg u n i * timeAvg v n i) =
      fun i ↦ (timeAvg u n i * timeAvg v n i - prodTimeAvg u v n i) + prodTimeAvg u v n i :=
    funext fun i ↦ (sub_add_cancel _ _).symm
  rw [hsplit, gridInner_add_right, hpartA, hpartB]; ring

/-! ### 4. Bilinear Error Decompositions, Commutator Bounds, and Discrete Gronwall -/

private lemma psiOp_bilin_diff (h : ℝ) {A a B b dA dB : ℤ → ℝ}
    (hdA : ∀ i, dA i = A i - a i) (hdB : ∀ i, dB i = B i - b i) :
    (fun i ↦ psiOp h A B i - psiOp h a b i) =
      fun i ↦ psiOp h A dB i + psiOp h dA B i - psiOp h dA dB i := by
  have ha : a = fun i ↦ A i - dA i := funext fun i ↦ by linarith [hdA i]
  have hb : b = fun i ↦ B i - dB i := funext fun i ↦ by linarith [hdB i]
  subst ha hb; ext i
  simp only [psiOp_apply]
  rw [centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def,
    centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def]
  simp only [smul_eq_mul]; ring

/-- Nonlinear convection error identity: for $M$-periodic $U, u$ and $e = U - u$,
$-(\psi(U, U) - \psi(u, u), e) = -\frac{1}{3}(e \Delta_x U, e) + \frac{1}{3}(e U, \Delta_x e)$. -/
theorem psiOp_error_inner {M : ℕ} (h : ℝ) {U u e : ℤ → ℝ}
    (hU : Function.Periodic U (M : ℤ)) (hu : Function.Periodic u (M : ℤ))
    (he : ∀ i, e i = U i - u i) :
    -gridInner M h (fun i ↦ psiOp h U U i - psiOp h u u i) e =
      -(1 / 3 : ℝ) * gridInner M h (fun i ↦ e i * centralFirstDiff h U i) e +
        (1 / 3 : ℝ) * gridInner M h (fun i ↦ e i * U i) (centralFirstDiff h e) := by
  have he_per : Function.Periodic e (M : ℤ) := fun i ↦ by rw [he (i + (M : ℤ)), he i, hU i, hu i]
  have heU_per : Function.Periodic (fun j ↦ e j * U j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [he_per j, hU j]
  rw [psiOp_bilin_diff h he he, gridInner_sub_left, gridInner_add_left,
    gridInner_psiOp_self h hU he_per, gridInner_psiOp_self h he_per he_per]
  have hexp : psiOp h e U = fun i ↦
      (1 / 3 : ℝ) * (e i * centralFirstDiff h U i) +
        (1 / 3 : ℝ) * centralFirstDiff h (fun j ↦ e j * U j) i :=
    funext fun i ↦ by simp only [psiOp_apply]; ring
  rw [hexp, gridInner_add_left, gridInner_smul_left, gridInner_smul_left,
    gridInner_centralFirstDiff_skew h heU_per he_per]; ring

/-- Nonlinear dispersive error identity: for $M$-periodic $U, u$ and $e = U - u$,
$(\psi(\delta_x^2 U, U) - \psi(\delta_x^2 u, u), e) = \frac{1}{3}(\delta_x^2 e, \Delta_x U \cdot e)
- \frac{1}{3}(\delta_x^2 e \cdot U, \Delta_x e)$. -/
theorem psiOp_secondDiff_error_inner {M : ℕ} (h : ℝ) {U u e : ℤ → ℝ}
    (hU : Function.Periodic U (M : ℤ)) (hu : Function.Periodic u (M : ℤ))
    (he : ∀ i, e i = U i - u i) :
    gridInner M h (fun i ↦
      psiOp h (centralSecondDiff h U) U i - psiOp h (centralSecondDiff h u) u i) e =
      (1 / 3 : ℝ) * gridInner M h (centralSecondDiff h e) (fun i ↦ centralFirstDiff h U i * e i) -
        (1 / 3 : ℝ) * gridInner M h (fun i ↦ centralSecondDiff h e i * U i)
          (centralFirstDiff h e) := by
  have he_per : Function.Periodic e (M : ℤ) := fun i ↦ by rw [he (i + (M : ℤ)), he i, hU i, hu i]
  have hd2 : ∀ i, centralSecondDiff h e i = centralSecondDiff h U i - centralSecondDiff h u i :=
    fun i ↦ by
      rw [centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def,
        he (i + 1), he i, he (i - 1)]; simp only [smul_eq_mul]; ring
  have hd2U_per := periodic_centralSecondDiff h hU
  have hd2e_per := periodic_centralSecondDiff h he_per
  have hprod_per : Function.Periodic (fun j ↦ centralSecondDiff h e j * U j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hd2e_per j, hU j]
  rw [psiOp_bilin_diff h hd2 he, gridInner_sub_left, gridInner_add_left,
    gridInner_psiOp_self h hd2U_per he_per, gridInner_psiOp_self h hd2e_per he_per]
  have hexp : psiOp h (centralSecondDiff h e) U = fun i ↦
      (1 / 3 : ℝ) * (centralSecondDiff h e i * centralFirstDiff h U i) +
        (1 / 3 : ℝ) * centralFirstDiff h (fun j ↦ centralSecondDiff h e j * U j) i :=
    funext fun i ↦ by simp only [psiOp_apply]; ring
  have hassoc : gridInner M h (fun i ↦ centralSecondDiff h e i * centralFirstDiff h U i) e =
      gridInner M h (centralSecondDiff h e) (fun i ↦ centralFirstDiff h U i * e i) := by
    rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hexp, gridInner_add_left, gridInner_smul_left, gridInner_smul_left, hassoc,
    gridInner_centralFirstDiff_skew h hprod_per he_per]; ring

/-- Elevation-gradient error identity: for $M$-periodic $\Pi, \rho, e$ and $f = \Pi - \rho$,
$-(\Pi \Delta_x \Pi - \rho \Delta_x \rho, e) = (f, \Delta_x(\Pi e)) - (f \Delta_x \Pi, e) -
(f, \Delta_x(f e))$. -/
theorem rho_grad_error_inner {M : ℕ} (h : ℝ) {PiGrid ρ f e : ℤ → ℝ}
    (hPi : Function.Periodic PiGrid (M : ℤ)) (hρ : Function.Periodic ρ (M : ℤ))
    (he : Function.Periodic e (M : ℤ)) (hf : ∀ i, f i = PiGrid i - ρ i) :
    -gridInner M h
      (fun i ↦ PiGrid i * centralFirstDiff h PiGrid i - ρ i * centralFirstDiff h ρ i) e =
      gridInner M h f (centralFirstDiff h (fun i ↦ PiGrid i * e i)) -
        gridInner M h (fun i ↦ f i * centralFirstDiff h PiGrid i) e -
        gridInner M h f (centralFirstDiff h (fun i ↦ f i * e i)) := by
  have hf_per : Function.Periodic f (M : ℤ) := fun i ↦ by
    rw [hf (i + (M : ℤ)), hf i, hPi i, hρ i]
  have hPie_per : Function.Periodic (fun i ↦ PiGrid i * e i) (M : ℤ) := fun i ↦ by
    dsimp only; rw [hPi i, he i]
  have hfe_per : Function.Periodic (fun i ↦ f i * e i) (M : ℤ) := fun i ↦ by
    dsimp only; rw [hf_per i, he i]
  have hρ_eq : ρ = fun i ↦ PiGrid i - f i := funext fun i ↦ by linarith [hf i]
  have hdecomp : (fun i ↦ PiGrid i * centralFirstDiff h PiGrid i - ρ i * centralFirstDiff h ρ i) =
      fun i ↦ PiGrid i * centralFirstDiff h f i + f i * centralFirstDiff h PiGrid i -
        f i * centralFirstDiff h f i := by
    subst hρ_eq; ext i
    rw [centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def]
    simp only [smul_eq_mul]; ring
  have h1 : gridInner M h (fun i ↦ PiGrid i * centralFirstDiff h f i) e =
      -gridInner M h f (centralFirstDiff h (fun i ↦ PiGrid i * e i)) := by
    have hmul : gridInner M h (fun i ↦ PiGrid i * centralFirstDiff h f i) e =
        gridInner M h (centralFirstDiff h f) (fun i ↦ PiGrid i * e i) := by
      rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, gridInner_centralFirstDiff_skew h hf_per hPie_per]
  have h2 : gridInner M h (fun i ↦ f i * centralFirstDiff h f i) e =
      -gridInner M h f (centralFirstDiff h (fun i ↦ f i * e i)) := by
    have hmul : gridInner M h (fun i ↦ f i * centralFirstDiff h f i) e =
        gridInner M h (centralFirstDiff h f) (fun i ↦ f i * e i) := by
      rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, gridInner_centralFirstDiff_skew h hf_per hfe_per]
  rw [hdecomp, gridInner_sub_left, gridInner_add_left, h1, h2]; ring

/-- Continuity-equation flux error identity: for $f = \Pi - \rho$, $e = U - u$, and any test grid
function $w$, $-(\Delta_x(\Pi U) - \Delta_x(\rho u), w) = -(\Delta_x(\Pi e), w) -
(\Delta_x(f U), w) + (\Delta_x(f e), w)$. -/
theorem flux_error_inner (M : ℕ) (h : ℝ) {PiGrid ρ f U u e : ℤ → ℝ}
    (hf : ∀ i, f i = PiGrid i - ρ i) (he : ∀ i, e i = U i - u i) (w : ℤ → ℝ) :
    -gridInner M h
      (fun i ↦ centralFirstDiff h (fun j ↦ PiGrid j * U j) i -
        centralFirstDiff h (fun j ↦ ρ j * u j) i) w =
      -gridInner M h (centralFirstDiff h (fun j ↦ PiGrid j * e j)) w -
        gridInner M h (centralFirstDiff h (fun j ↦ f j * U j)) w +
        gridInner M h (centralFirstDiff h (fun j ↦ f j * e j)) w := by
  have hdecomp : (fun i ↦ centralFirstDiff h (fun j ↦ PiGrid j * U j) i -
        centralFirstDiff h (fun j ↦ ρ j * u j) i) =
      fun i ↦ centralFirstDiff h (fun j ↦ PiGrid j * e j) i +
        centralFirstDiff h (fun j ↦ f j * U j) i -
        centralFirstDiff h (fun j ↦ f j * e j) i := funext fun i ↦ by
    have hprod : ∀ j, ρ j * u j = PiGrid j * U j - PiGrid j * e j - f j * U j + f j * e j :=
      fun j ↦ by
        rw [show ρ j = PiGrid j - f j by linarith [hf j],
          show u j = U j - e j by linarith [he j]]; ring
    rw [centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def,
      centralFirstDiff_def, centralFirstDiff_def, hprod (i + 1), hprod (i - 1)]
    simp only [smul_eq_mul]; ring
  rw [hdecomp, gridInner_sub_left, gridInner_add_left]; ring

/-- Rotational flux-coupling error identity: for $M$-periodic $\Pi, \rho, U, u$ with $f = \Pi -
\rho$ and $e = U - u$,
$(\Pi \Delta_x(\Pi U) - \rho \Delta_x(\rho u), e) = (\Pi \Delta_x(f U), e) +
(f \Delta_x(\Pi U), e) - (f \Delta_x(f U), e)$. -/
theorem rot_flux_error_inner {M : ℕ} (h : ℝ) {PiGrid ρ f U u e : ℤ → ℝ}
    (hPi : Function.Periodic PiGrid (M : ℤ)) (hρ : Function.Periodic ρ (M : ℤ))
    (hU : Function.Periodic U (M : ℤ)) (hu : Function.Periodic u (M : ℤ))
    (hf : ∀ i, f i = PiGrid i - ρ i) (he : ∀ i, e i = U i - u i) :
    gridInner M h
      (fun i ↦ PiGrid i * centralFirstDiff h (fun j ↦ PiGrid j * U j) i -
        ρ i * centralFirstDiff h (fun j ↦ ρ j * u j) i) e =
      gridInner M h (fun i ↦ PiGrid i * centralFirstDiff h (fun j ↦ f j * U j) i) e +
        gridInner M h (fun i ↦ f i * centralFirstDiff h (fun j ↦ PiGrid j * U j) i) e -
        gridInner M h (fun i ↦ f i * centralFirstDiff h (fun j ↦ f j * U j) i) e := by
  have hf_per : Function.Periodic f (M : ℤ) := fun i ↦ by
    rw [hf (i + (M : ℤ)), hf i, hPi i, hρ i]
  have he_per : Function.Periodic e (M : ℤ) := fun i ↦ by
    rw [he (i + (M : ℤ)), he i, hU i, hu i]
  have hPie_per : Function.Periodic (fun j ↦ PiGrid j * e j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hPi j, he_per j]
  have hfe_per : Function.Periodic (fun j ↦ f j * e j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hf_per j, he_per j]
  have hmul_eq : ∀ a b c : ℤ → ℝ,
      gridInner M h (fun i ↦ a i * centralFirstDiff h b i) c =
        gridInner M h (centralFirstDiff h b) (fun i ↦ a i * c i) := fun a b c ↦ by
    rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdecomp : (fun i ↦ PiGrid i * centralFirstDiff h (fun j ↦ PiGrid j * U j) i -
        ρ i * centralFirstDiff h (fun j ↦ ρ j * u j) i) =
      fun i ↦
        (PiGrid i * centralFirstDiff h (fun j ↦ f j * U j) i +
          f i * centralFirstDiff h (fun j ↦ PiGrid j * U j) i -
          f i * centralFirstDiff h (fun j ↦ f j * U j) i) +
        (PiGrid i * centralFirstDiff h (fun j ↦ PiGrid j * e j) i +
          f i * centralFirstDiff h (fun j ↦ f j * e j) i) -
        (PiGrid i * centralFirstDiff h (fun j ↦ f j * e j) i +
          f i * centralFirstDiff h (fun j ↦ PiGrid j * e j) i) := funext fun i ↦ by
    have hprod : ∀ j, ρ j * u j = PiGrid j * U j - PiGrid j * e j - f j * U j + f j * e j :=
      fun j ↦ by
        rw [show ρ j = PiGrid j - f j by linarith [hf j],
          show u j = U j - e j by linarith [he j]]; ring
    rw [show ρ i = PiGrid i - f i by linarith [hf i],
      centralFirstDiff_def h (fun j ↦ ρ j * u j), hprod (i + 1), hprod (i - 1),
      centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def, centralFirstDiff_def]
    simp only [smul_eq_mul]; ring
  have hz1 : gridInner M h
      (fun i ↦ PiGrid i * centralFirstDiff h (fun j ↦ PiGrid j * e j) i) e = 0 := by
    rw [hmul_eq, gridInner_centralFirstDiff_self h hPie_per]
  have hz2 : gridInner M h
      (fun i ↦ f i * centralFirstDiff h (fun j ↦ f j * e j) i) e = 0 := by
    rw [hmul_eq, gridInner_centralFirstDiff_self h hfe_per]
  have hz3 : gridInner M h
        (fun i ↦ PiGrid i * centralFirstDiff h (fun j ↦ f j * e j) i) e +
      gridInner M h
        (fun i ↦ f i * centralFirstDiff h (fun j ↦ PiGrid j * e j) i) e = 0 := by
    rw [hmul_eq, hmul_eq, gridInner_centralFirstDiff_skew h hfe_per hPie_per,
      gridInner_comm M h (fun j ↦ f j * e j)]; ring
  rw [hdecomp, gridInner_sub_left, gridInner_add_left, gridInner_sub_left, gridInner_add_left,
    gridInner_add_left, gridInner_add_left, hz1, hz2, hz3]; ring

/-- Pointwise multiplier Cauchy--Schwarz bound $|(u W, v)| \le C \|u\| \|v\|$ when $h \ge 0$ and
$|W_i| \le C$ for all $i \in \mathbb{Z}$. -/
theorem abs_gridInner_mul_le {M : ℕ} {h C : ℝ} (hh : 0 ≤ h) (u W v : ℤ → ℝ)
    (hW : ∀ i : ℤ, |W i| ≤ C) :
    |gridInner M h (fun i ↦ u i * W i) v| ≤ C * gridNorm M h u * gridNorm M h v := by
  have hC : 0 ≤ C := (abs_nonneg (W 0)).trans (hW 0)
  have hnorm : gridNorm M h (fun i ↦ u i * W i) ≤ C * gridNorm M h u := by
    have hsq : gridNorm M h (fun i ↦ u i * W i) ^ 2 ≤ (C * gridNorm M h u) ^ 2 := by
      rw [mul_pow, gridNorm_sq hh, gridNorm_sq hh, gridInner_def, gridInner_def]
      have hsum : (∑ i ∈ spatialIdx M, (u i * W i) * (u i * W i)) ≤
          C ^ 2 * ∑ i ∈ spatialIdx M, u i * u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hw2 : W i ^ 2 ≤ C ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (W i)) (hW i) 2
        nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg (u i)), sq (u i), sq (W i)]
      linarith [mul_le_mul_of_nonneg_left hsum hh]
    exact (le_abs_self _).trans
      (abs_le_of_sq_le_sq hsq (mul_nonneg hC (gridNorm_nonneg M h u)))
  exact (abs_gridInner_le hh _ v).trans
    (mul_le_mul_of_nonneg_right hnorm (gridNorm_nonneg M h v))

/-- Discrete commutator bound $|(v W, \Delta_x v)| \le \frac{C}{2} \|v\|^2$ for $h > 0$,
$M$-periodic $v, W$, and $|\delta_x W_{i-1/2}| \le C$ for all $i \in \mathbb{Z}$. -/
theorem gridInner_mul_centralFirstDiff_le {M : ℕ} {h C : ℝ} (hh : 0 < h) {v W : ℤ → ℝ}
    (hv : Function.Periodic v (M : ℤ)) (hW : Function.Periodic W (M : ℤ))
    (hW_diff : ∀ i : ℤ, |backwardDiff h W i| ≤ C) :
    |gridInner M h (fun i ↦ v i * W i) (centralFirstDiff h v)| ≤
      (C / 2) * gridNorm M h v ^ 2 := by
  have hf1 : Function.Periodic (fun i ↦ v i * v (i - 1) * W i) (M : ℤ) := fun i ↦ by
    dsimp only; rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hv i, hv (i - 1), hW i]
  have hf2 : Function.Periodic (fun i ↦ v (i - 1) * v i * backwardDiff h W i) (M : ℤ) := fun i ↦ by
    dsimp only
    rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring,
      hv (i - 1), hv i, periodic_backwardDiff h hW i]
  have hs1 : (∑ i ∈ spatialIdx M, v i * v (i - 1) * W i) =
      ∑ i ∈ spatialIdx M, v (i + 1) * v i * W (i + 1) := by
    simpa only [add_sub_cancel_right] using (sum_spatialIdx_shift_add_one hf1).symm
  have hs2 : (∑ i ∈ spatialIdx M, v i * v (i + 1) * backwardDiff h W (i + 1)) =
      ∑ i ∈ spatialIdx M, v (i - 1) * v i * backwardDiff h W i := by
    simpa only [add_sub_cancel_right] using sum_spatialIdx_shift_add_one hf2
  have hid : gridInner M h (fun i ↦ v i * W i) (centralFirstDiff h v) =
      -(h / 2) * ∑ i ∈ spatialIdx M, v (i - 1) * v i * backwardDiff h W i := by
    rw [gridInner_def]
    have hlhs : h * (∑ i ∈ spatialIdx M, v i * W i * centralFirstDiff h v i) =
        (1 / 2 : ℝ) * ((∑ i ∈ spatialIdx M, v i * v (i + 1) * W i) -
          ∑ i ∈ spatialIdx M, v i * v (i - 1) * W i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [centralFirstDiff_def]; simp only [smul_eq_mul]; field_simp
    have hbd : (∑ i ∈ spatialIdx M, v i * v (i + 1) * W i) -
          (∑ i ∈ spatialIdx M, v (i + 1) * v i * W (i + 1)) =
        -h * ∑ i ∈ spatialIdx M, v i * v (i + 1) * backwardDiff h W (i + 1) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [backwardDiff_def]; simp only [smul_eq_mul, add_sub_cancel_right]; field_simp; ring
    rw [hlhs, hs1, hbd, hs2]; ring
  have hv2 : Function.Periodic (fun i ↦ v i ^ 2) (M : ℤ) := fun i ↦ by dsimp only; rw [hv i]
  have hsv := sum_spatialIdx_shift_sub_one hv2
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < h / 2)]
  calc
    (h / 2) * |∑ i ∈ spatialIdx M, v (i - 1) * v i * backwardDiff h W i|
      ≤ (h / 2) * ∑ i ∈ spatialIdx M, |v (i - 1) * v i * backwardDiff h W i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (h / 2) * ∑ i ∈ spatialIdx M, (1 / 2 : ℝ) * (v (i - 1) ^ 2 + v i ^ 2) * C := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      rw [abs_mul, abs_mul]
      have hab : |v (i - 1)| * |v i| ≤ (1 / 2 : ℝ) * (v (i - 1) ^ 2 + v i ^ 2) := by
        nlinarith [sq_nonneg (|v (i - 1)| - |v i|), sq_abs (v (i - 1)), sq_abs (v i)]
      exact mul_le_mul hab (hW_diff i) (abs_nonneg _) (by positivity)
    _ = (C / 2) * gridNorm M h v ^ 2 := by
      have hsum : (∑ i ∈ spatialIdx M, (1 / 2 : ℝ) * (v (i - 1) ^ 2 + v i ^ 2) * C) =
          C * ∑ i ∈ spatialIdx M, v i * v i := by
        have hpull : (∑ i ∈ spatialIdx M, (1 / 2 : ℝ) * (v (i - 1) ^ 2 + v i ^ 2) * C) =
            (C / 2) * ((∑ i ∈ spatialIdx M, v (i - 1) ^ 2) + ∑ i ∈ spatialIdx M, v i ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hpull, hsv]; simp only [sq]; ring
      rw [hsum, gridNorm_sq hh.le, gridInner_def]; ring

/-- Discrete product-rule estimate on $\sigma (\delta_x^2 e, \Delta_x U \cdot e)$ for $\sigma \ge
0$, $h > 0$, and $M$-periodic $e, U$. -/
theorem j3_inner_le {M : ℕ} {h σ C₁ C₂ : ℝ} (hσ : 0 ≤ σ) (hh : 0 < h) {e U : ℤ → ℝ}
    (he : Function.Periodic e (M : ℤ)) (hU : Function.Periodic U (M : ℤ))
    (hU₁ : ∀ i : ℤ, |centralFirstDiff h U i| ≤ C₁)
    (hU₂ : ∀ i : ℤ, |backwardDiff h (centralFirstDiff h U) i| ≤ C₂) :
    σ * gridInner M h (centralSecondDiff h e) (fun i ↦ centralFirstDiff h U i * e i) ≤
      σ * C₁ * gridSeminorm1 M h e ^ 2 + σ * C₂ * gridSeminorm1 M h e * gridNorm M h e := by
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hU₂ 0)
  set W := centralFirstDiff h U
  have hW_per : Function.Periodic W (M : ℤ) := periodic_centralFirstDiff h hU
  have hWe_per : Function.Periodic (fun i ↦ W i * e i) (M : ℤ) := fun i ↦ by
    dsimp only; rw [hW_per i, he i]
  have hprod : ∀ i : ℤ, backwardDiff h (fun j ↦ W j * e j) i =
      W i * backwardDiff h e i + backwardDiff h W i * e (i - 1) := fun i ↦ by
    rw [backwardDiff_def, backwardDiff_def, backwardDiff_def]
    simp only [smul_eq_mul]; field_simp; ring
  have hinner : gridInner M h (centralSecondDiff h e) (fun i ↦ W i * e i) ≤
      C₁ * gridSeminorm1 M h e ^ 2 + C₂ * gridSeminorm1 M h e * gridNorm M h e := by
    rw [gridInner_centralSecondDiff_eq_neg_gradInner h he hWe_per, gradInner_def]
    have hsplit : -(h * ∑ i ∈ spatialIdx M,
          backwardDiff h e i * backwardDiff h (fun j ↦ W j * e j) i) =
        -(h * ∑ i ∈ spatialIdx M, W i * (backwardDiff h e i * backwardDiff h e i)) -
          h * ∑ i ∈ spatialIdx M, backwardDiff h e i * (backwardDiff h W i * e (i - 1)) := by
      have hsum_eq : (∑ i ∈ spatialIdx M,
            backwardDiff h e i * backwardDiff h (fun j ↦ W j * e j) i) =
          (∑ i ∈ spatialIdx M, W i * (backwardDiff h e i * backwardDiff h e i)) +
            ∑ i ∈ spatialIdx M, backwardDiff h e i * (backwardDiff h W i * e (i - 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hprod i]; ring
      rw [hsum_eq]; ring
    have hb1 : -(h * ∑ i ∈ spatialIdx M, W i * (backwardDiff h e i * backwardDiff h e i)) ≤
        C₁ * gridSeminorm1 M h e ^ 2 := by
      rw [gridSeminorm1_sq hh.le, gradInner_def, mul_left_comm C₁ h]
      have hsum : -(∑ i ∈ spatialIdx M, W i * (backwardDiff h e i * backwardDiff h e i)) ≤
          C₁ * ∑ i ∈ spatialIdx M, backwardDiff h e i * backwardDiff h e i := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : -W i ≤ C₁ := (neg_le_abs (W i)).trans (hU₁ i)
        linarith [mul_le_mul_of_nonneg_right hle (mul_self_nonneg (backwardDiff h e i))]
      linarith [mul_le_mul_of_nonneg_left hsum hh.le]
    have hb2 : -(h * ∑ i ∈ spatialIdx M, backwardDiff h e i * (backwardDiff h W i * e (i - 1))) ≤
        C₂ * gridSeminorm1 M h e * gridNorm M h e := by
      have he2_per : Function.Periodic (fun i ↦ e i ^ 2) (M : ℤ) := fun i ↦ by
        dsimp only; rw [he i]
      have hshift := sum_spatialIdx_shift_sub_one he2_per
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (spatialIdx M)
        (fun i ↦ |backwardDiff h e i|) (fun i ↦ |e (i - 1)|)
      have hnorm_shift : h * (∑ i ∈ spatialIdx M, |backwardDiff h e i| * |e (i - 1)|) ≤
          gridSeminorm1 M h e * gridNorm M h e := by
        have hsq : (h * ∑ i ∈ spatialIdx M, |backwardDiff h e i| * |e (i - 1)|) ^ 2 ≤
            (gridSeminorm1 M h e * gridNorm M h e) ^ 2 := by
          rw [mul_pow, mul_pow, gridSeminorm1_sq hh.le, gridNorm_sq hh.le, gradInner_def,
            gridInner_def]
          have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg h)
          simp only [sq_abs] at h1
          rw [hshift] at h1
          simp only [sq] at h1 ⊢
          linarith
        exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq
          (mul_nonneg (gridSeminorm1_nonneg M h e) (gridNorm_nonneg M h e)))
      have habs : -(∑ i ∈ spatialIdx M, backwardDiff h e i * (backwardDiff h W i * e (i - 1))) ≤
          C₂ * ∑ i ∈ spatialIdx M, |backwardDiff h e i| * |e (i - 1)| := by
        calc
          -(∑ i ∈ spatialIdx M, backwardDiff h e i * (backwardDiff h W i * e (i - 1)))
            ≤ |∑ i ∈ spatialIdx M, backwardDiff h e i * (backwardDiff h W i * e (i - 1))| :=
            neg_le_abs _
          _ ≤ ∑ i ∈ spatialIdx M, |backwardDiff h e i * (backwardDiff h W i * e (i - 1))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ C₂ * ∑ i ∈ spatialIdx M, |backwardDiff h e i| * |e (i - 1)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul]
            linarith [mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hU₂ i) (abs_nonneg (backwardDiff h e i)))
              (abs_nonneg (e (i - 1)))]
      linarith [mul_le_mul_of_nonneg_left habs hh.le,
        mul_le_mul_of_nonneg_left hnorm_shift hC₂]
    rw [hsplit]; linarith
  linarith [mul_le_mul_of_nonneg_left hinner hσ]

/-- Discrete difference-of-squares summation-by-parts bound on
$-\sigma (\delta_x^2 e \cdot U, \Delta_x e)$ for $\sigma \ge 0$, $h > 0$, and $M$-periodic
$e, U$. -/
theorem j4_inner_le {M : ℕ} {h σ C : ℝ} (hσ : 0 ≤ σ) (hh : 0 < h) {e U : ℤ → ℝ}
    (he : Function.Periodic e (M : ℤ)) (hU : Function.Periodic U (M : ℤ))
    (hU_diff : ∀ i : ℤ, |backwardDiff h U i| ≤ C) :
    -σ * gridInner M h (fun i ↦ centralSecondDiff h e i * U i) (centralFirstDiff h e) ≤
      (σ * C / 2) * gridSeminorm1 M h e ^ 2 := by
  set d := backwardDiff h e
  have hd_per : Function.Periodic d (M : ℤ) := periodic_backwardDiff h he
  have hg_per : Function.Periodic (fun i ↦ d i ^ 2 * U (i - 1)) (M : ℤ) := fun i ↦ by
    dsimp only; rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hd_per i, hU (i - 1)]
  have hshift : (∑ i ∈ spatialIdx M, d (i + 1) ^ 2 * U i) =
      ∑ i ∈ spatialIdx M, d i ^ 2 * U (i - 1) := by
    simpa only [add_sub_cancel_right] using sum_spatialIdx_shift_add_one hg_per
  have hid : -gridInner M h (fun i ↦ centralSecondDiff h e i * U i) (centralFirstDiff h e) =
      (h / 2) * ∑ i ∈ spatialIdx M, d i ^ 2 * backwardDiff h U i := by
    rw [gridInner_def]
    have hpt : ∀ i : ℤ, h * ((centralSecondDiff h e i * U i) * centralFirstDiff h e i) =
        (1 / 2 : ℝ) * (d (i + 1) ^ 2 * U i - d i ^ 2 * U i) := fun i ↦ by
      have hd2 : centralSecondDiff h e i = h⁻¹ * (d (i + 1) - d i) := by
        rw [← forwardDiff_backwardDiff_eq_centralSecondDiff, forwardDiff_def]
        simp only [d, smul_eq_mul]
      have hd1 : centralFirstDiff h e i = (1 / 2 : ℝ) * (d (i + 1) + d i) := by
        dsimp only [d]
        rw [centralFirstDiff_eq_half_add, forwardDiff_def, backwardDiff_def, backwardDiff_def]
        simp only [smul_eq_mul, add_sub_cancel_right]
      rw [hd2, hd1]; field_simp; ring
    have hlhs : -(h * ∑ i ∈ spatialIdx M, centralSecondDiff h e i * U i * centralFirstDiff h e i) =
        (1 / 2 : ℝ) * ((∑ i ∈ spatialIdx M, d i ^ 2 * U i) -
          ∑ i ∈ spatialIdx M, d (i + 1) ^ 2 * U i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linarith [hpt i]
    have hrhs : (∑ i ∈ spatialIdx M, d i ^ 2 * U i) -
          (∑ i ∈ spatialIdx M, d i ^ 2 * U (i - 1)) =
        h * ∑ i ∈ spatialIdx M, d i ^ 2 * backwardDiff h U i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [backwardDiff_def]; simp only [smul_eq_mul]; field_simp
    rw [hlhs, hshift, hrhs]; ring
  have hinner : -gridInner M h (fun i ↦ centralSecondDiff h e i * U i) (centralFirstDiff h e) ≤
      (C / 2) * gridSeminorm1 M h e ^ 2 := by
    rw [hid, gridSeminorm1_sq hh.le, gradInner_def]
    have hsum : (∑ i ∈ spatialIdx M, d i ^ 2 * backwardDiff h U i) ≤
        C * ∑ i ∈ spatialIdx M, d i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle : backwardDiff h U i ≤ C := (le_abs_self _).trans (hU_diff i)
      linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (d i)), sq (d i)]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ h / 2)
    dsimp only [d] at hmul; linarith
  linarith [mul_le_mul_of_nonneg_left hinner hσ]

/-- Discrete Gronwall inequality for a sequence satisfying $F(0) \le 0$ and
$F(n + 1) \le (1 + a) F(n) + b$ for $n < N$ with $a > 0$ and $b \ge 0$. -/
theorem discrete_gronwall_zero_init {N : ℕ} {F : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (h0 : F 0 ≤ 0)
    (hstep : ∀ n < N, F (n + 1) ≤ (1 + a) * F n + b) {n : ℕ} (hn : n ≤ N) :
    F n ≤ Real.exp ((n : ℝ) * a) * (b / a) := by
  have hpow : ∀ k ≤ N, F k ≤ ((1 + a) ^ k - 1) * (b / a) := by
    intro k
    induction k with
    | zero => intro _; simpa only [pow_zero, sub_self, zero_mul] using h0
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have hmul := mul_le_mul_of_nonneg_left (ih hm_lt.le) (by linarith : 0 ≤ 1 + a)
      have hab : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
      calc
        F (m + 1) ≤ (1 + a) * F m + b := hstep m hm_lt
        _ ≤ (1 + a) * (((1 + a) ^ m - 1) * (b / a)) + a * (b / a) := by linarith
        _ = ((1 + a) ^ (m + 1) - 1) * (b / a) := by rw [pow_succ']; ring
  have hexp : (1 + a) ^ n ≤ Real.exp ((n : ℝ) * a) := by
    calc
      (1 + a) ^ n ≤ Real.exp a ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) n
      _ = Real.exp ((n : ℝ) * a) := (Real.exp_nat_mul a n).symm
  exact (hpow n hn).trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hb ha.le))

end

end Papers.arxiv_2304_07563
