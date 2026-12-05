module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.WFTransition

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Wright–Fisher Slice Moments and Kingman–Moran Generator Intertwining

Exact multinomial-Dirichlet slice moments $M_m(x, \mathbf{r}) =
\int h(x', \mathbf{r}) K_m(x, x')\,\mathrm{d}\mu(x')$, uniform bounds, exact Kingman–Moran
generator intertwining $\mu_m (M_{m-1}(x, \mathbf{r}) - M_m(x, \mathbf{r})) =
(\mathcal{B} M_m(x, \cdot))(\mathbf{r})$, and asymptotic convergence
$M_m(x, \mathbf{r}) \to h(x, \mathbf{r})$ as $m \to \infty$ from Guillaume Kon Kam King, Andrea
Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate filtering via discrete dual processes*
(`arXiv:2310.00599`, Section 5), proved under standard Lean axioms.

## Main declarations

* `wfSliceMomentCoeff`, `wfSliceMoment`: exact multinomial-Dirichlet slice moments
  $\int h(x', \mathbf{r}) K_m(x, x')\,\mathrm{d}\mu(x')$, normalization at $m = 0$, and uniform
  simplex bounds.
* `kingman_sum_wfSliceMomentCoeff_eq_moranGenerator`, `kingmanDeathRate_mul_sub_wfSliceMoment`:
  exact algebraic Kingman–Moran generator intertwining on slice moments.
* `tendsto_wfSliceMoment`: asymptotic convergence $M_m(x, \mathbf{r}) \to h(x, \mathbf{r})$ as
  $m \to \infty$.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 5, L821–888):
  slice moment expansion, Kingman–Moran generator intertwining, and $m \to \infty$ convergence
  for Proposition `\ref{prop: WF duality}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_00599

/-! ### Multinomial-Dirichlet slice moments and Kingman–Moran generator intertwining -/

section WFSliceMoments

/-- Moment overlap factor $\int h(x', \mathbf{r}) h(x', \mathbf{k}) \pi_\alpha(x')\,\mathrm{d}
\mu(x')$ for multi-indices $\mathbf{k}, \mathbf{r} \in \mathcal{M}$. -/
def wfSliceMomentCoeff {K : ℕ} (α : Fin K → ℝ) (k r : MultiIndex K) : ℝ :=
  ((Real.Gamma ((∑ i, α i) + multiIndexTotal k) *
      Real.Gamma ((∑ i, α i) + multiIndexTotal r)) /
    (Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal (k + r)))) *
    ∏ i, ((Real.Gamma (α i) * Real.Gamma (α i + ((k + r) i : ℝ))) /
      (Real.Gamma (α i + k i) * Real.Gamma (α i + r i)))

/-- Definitional equality for `wfSliceMomentCoeff`. -/
lemma wfSliceMomentCoeff_def {K : ℕ} (α : Fin K → ℝ) (k r : MultiIndex K) :
    wfSliceMomentCoeff α k r =
      ((Real.Gamma ((∑ i, α i) + multiIndexTotal k) *
          Real.Gamma ((∑ i, α i) + multiIndexTotal r)) /
        (Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal (k + r)))) *
        ∏ i, ((Real.Gamma (α i) * Real.Gamma (α i + ((k + r) i : ℝ))) /
          (Real.Gamma (α i + k i) * Real.Gamma (α i + r i))) := by rfl

/-- Exact slice moment $M_m(x, \mathbf{r}) =
\sum_{|\mathbf{k}|=m} \binom{m}{\mathbf{k}} x^{\mathbf{k}} C_{\mathbf{k}, \mathbf{r}}$
integrating $h(x', \mathbf{r})$ against `wfSliceKernel α m x x'`. -/
def wfSliceMoment {K : ℕ} (α : Fin K → ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin K))
    (r : MultiIndex K) : ℝ :=
  ∑ k ∈ Finset.piAntidiag Finset.univ m,
    ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * wfSliceMomentCoeff α k r

/-- Definitional equality for `wfSliceMoment`. -/
lemma wfSliceMoment_def {K : ℕ} (α : Fin K → ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin K))
    (r : MultiIndex K) :
    wfSliceMoment α m x r = ∑ k ∈ Finset.piAntidiag Finset.univ m,
      ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfSliceMomentCoeff α k r := by rfl

private def wfSliceDualityConst {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K) : ℝ :=
  (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i))

private lemma wfDualityFun_eq_sliceConst_mul_monom {K : ℕ} (α : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (n : MultiIndex K) :
    wfDualityFun α x n = wfSliceDualityConst α n * ∏ i, x i ^ n i := by
  rw [wfDualityFun_apply, wfSliceDualityConst, Finset.prod_mul_distrib, mul_assoc]

/-- Product identity for `wfDualityFun`: $h(x, \mathbf{k}) h(x, \mathbf{r}) =
C_{\mathbf{k}, \mathbf{r}} h(x, \mathbf{k} + \mathbf{r})$. -/
lemma wfDualityFun_mul_wfDualityFun {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (k r : MultiIndex K) (x : EuclideanSpace ℝ (Fin K)) :
    wfDualityFun α x k * wfDualityFun α x r =
      wfSliceMomentCoeff α k r * wfDualityFun α x (k + r) := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have hΓs : Real.Gamma (∑ i, α i) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
  have hΓkr : Real.Gamma ((∑ i, α i) + multiIndexTotal (k + r)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓi : ∀ (i : Fin K) (u : MultiIndex K), Real.Gamma (α i + u i) ≠ 0 := fun i u ↦
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
  have hpow : (∏ i, x i ^ k i) * ∏ i, x i ^ r i = ∏ i, x i ^ (k + r) i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Pi.add_apply, pow_add]
  have h1 : (∏ i, Real.Gamma (α i + k i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hΓi i k
  have h2 : (∏ i, Real.Gamma (α i + r i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hΓi i r
  have h3 : (∏ i, Real.Gamma (α i + ((k + r) i : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hΓi i (k + r)
  simp only [wfDualityFun_apply, wfSliceMomentCoeff_def, Finset.prod_mul_distrib,
    Finset.prod_div_distrib]
  calc (Real.Gamma ((∑ i, α i) + multiIndexTotal k) / Real.Gamma (∑ i, α i) *
          (((∏ i, Real.Gamma (α i)) / ∏ i, Real.Gamma (α i + k i)) * ∏ i, x i ^ k i)) *
        (Real.Gamma ((∑ i, α i) + multiIndexTotal r) / Real.Gamma (∑ i, α i) *
          (((∏ i, Real.Gamma (α i)) / ∏ i, Real.Gamma (α i + r i)) * ∏ i, x i ^ r i))
      = ((Real.Gamma ((∑ i, α i) + multiIndexTotal k) *
            Real.Gamma ((∑ i, α i) + multiIndexTotal r)) /
          (Real.Gamma (∑ i, α i) * Real.Gamma (∑ i, α i)) *
          ((∏ i, Real.Gamma (α i)) * ∏ i, Real.Gamma (α i)) /
          ((∏ i, Real.Gamma (α i + k i)) * ∏ i, Real.Gamma (α i + r i))) *
          ((∏ i, x i ^ k i) * ∏ i, x i ^ r i) := by ring
    _ = _ := by rw [hpow]; field_simp [hΓs, hΓkr, h1, h2, h3]

lemma wfSliceMomentCoeff_origin {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (r : MultiIndex K) : wfSliceMomentCoeff α (multiIndexOrigin K) r = 1 := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have hΓs : Real.Gamma (∑ i, α i) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
  have hΓr : Real.Gamma ((∑ i, α i) + multiIndexTotal r) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hzero : multiIndexOrigin K + r = r := by ext i; simp [multiIndexOrigin_apply]
  rw [wfSliceMomentCoeff_def, multiIndexTotal_origin, Nat.cast_zero, add_zero, hzero,
    show Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal r) /
      (Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal r)) = 1 from
      div_self (mul_ne_zero hΓs hΓr), one_mul]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hΓa : Real.Gamma (α i) ≠ 0 := (Real.Gamma_pos_of_pos (hα i)).ne'
  have hΓar : Real.Gamma (α i + r i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
  simp only [multiIndexOrigin_apply, Nat.cast_zero, add_zero]
  exact div_self (mul_ne_zero hΓa hΓar)

lemma wfSliceMomentCoeff_nonneg {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (k r : MultiIndex K) : 0 ≤ wfSliceMomentCoeff α k r := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  rw [wfSliceMomentCoeff_def]
  refine mul_nonneg (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by positivity)).le)
    (mul_nonneg (Real.Gamma_pos_of_pos hsum).le (Real.Gamma_pos_of_pos (by positivity)).le))
    (Finset.prod_nonneg fun i _ ↦ div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (hα i)).le
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).le)
      (mul_nonneg
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).le
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).le))

/-- Exact integration of `wfDualityFun α · r` against `wfSliceKernel α m x ·`. -/
theorem integral_wfDualityFun_mul_wfSliceKernel {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : ℕ) (x : EuclideanSpace ℝ (Fin K)) (r : MultiIndex K) :
    ∫ x', wfDualityFun α x' r * wfSliceKernel α m x x' ∂wfBaseMeasure K =
      wfSliceMoment α m x r := by
  simp_rw [wfSliceKernel_apply, Finset.mul_sum]
  have hint : ∀ k : MultiIndex K,
      Integrable (fun x' ↦ wfDualityFun α x' r *
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          wfDirichletDensity (fun i ↦ α i + k i) x')) (wfBaseMeasure K) := fun k ↦ by
    have hfun : (fun x' ↦ wfDualityFun α x' r *
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          wfDirichletDensity (fun i ↦ α i + k i) x')) = fun x' ↦
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * wfSliceMomentCoeff α k r) *
          wfDirichletDensity (fun i ↦ α i + (k + r) i) x' := funext fun x' ↦ by
      rw [← wfDualityFun_mul_prior_eq hα k x', ← wfDualityFun_mul_prior_eq hα (k + r) x']
      calc wfDualityFun α x' r * (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
            (wfDualityFun α x' k * wfDirichletDensity α x'))
          = ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
              (wfDualityFun α x' k * wfDualityFun α x' r) * wfDirichletDensity α x' := by ring
        _ = _ := by rw [wfDualityFun_mul_wfDualityFun hα k r x']; ring
    rw [hfun]
    exact (integrable_wfDirichletDensity fun i ↦
      add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint k, wfSliceMoment_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfun : (fun x' ↦ wfDualityFun α x' r *
      (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x')) = fun x' ↦
      (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * wfSliceMomentCoeff α k r) *
        wfDirichletDensity (fun i ↦ α i + (k + r) i) x' := funext fun x' ↦ by
    rw [← wfDualityFun_mul_prior_eq hα k x', ← wfDualityFun_mul_prior_eq hα (k + r) x']
    calc wfDualityFun α x' r * (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          (wfDualityFun α x' k * wfDirichletDensity α x'))
        = ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
            (wfDualityFun α x' k * wfDualityFun α x' r) * wfDirichletDensity α x' := by ring
      _ = _ := by rw [wfDualityFun_mul_wfDualityFun hα k r x']; ring
  rw [hfun, integral_const_mul, integral_wfDirichletDensity
    (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)), mul_one]

@[simp] lemma wfSliceMoment_zero {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin K)} (_hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    wfSliceMoment α 0 x r = 1 := by
  have h0 : Finset.piAntidiag (Finset.univ : Finset (Fin K)) 0 = {multiIndexOrigin K} := by
    ext k; rw [Finset.mem_piAntidiag, Finset.mem_singleton]
    refine ⟨fun ⟨hs, _⟩ ↦ funext fun i ↦ ?_, fun h ↦ ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩⟩
    · have := (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
      simpa [multiIndexOrigin_apply] using this
    · subst h; simp [multiIndexOrigin_apply]
  have hmult : Nat.multinomial Finset.univ (multiIndexOrigin K) = 1 := by
    have h0' : multiIndexOrigin K = 0 := by ext i; simp [multiIndexOrigin_apply]
    rw [h0']
    have hspec := Nat.multinomial_spec Finset.univ (0 : MultiIndex K)
    simpa using hspec
  rw [wfSliceMoment_def, h0, Finset.sum_singleton, hmult, wfSliceMomentCoeff_origin hα r]
  simp [multiIndexOrigin_apply]

lemma wfSliceMoment_bounds {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    0 ≤ wfSliceMoment α m x r ∧
      wfSliceMoment α m x r ≤
        (Real.Gamma ((∑ i, α i) + multiIndexTotal r) / Real.Gamma (∑ i, α i)) *
          ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + r i)) := by
  obtain ⟨hx_nn, _⟩ := mem_wfSimplex_iff.mp hx
  let B : ℝ := (Real.Gamma ((∑ i, α i) + multiIndexTotal r) / Real.Gamma (∑ i, α i)) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + r i))
  have hnonneg : 0 ≤ wfSliceMoment α m x r := by
    rw [wfSliceMoment_def]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _)) (wfSliceMomentCoeff_nonneg hα k r)
  have hkern_nn : ∀ x', 0 ≤ wfSliceKernel α m x x' := fun x' ↦ by
    rw [wfSliceKernel_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _))
      (wfDirichletDensity_nonneg (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)) x')
  have hint_kern : Integrable (fun x' ↦ wfSliceKernel α m x x') (wfBaseMeasure K) := by
    simp_rw [wfSliceKernel_apply]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (integrable_wfDirichletDensity fun i ↦
      add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _
  have hint_prod : Integrable (fun x' ↦ wfDualityFun α x' r * wfSliceKernel α m x x')
      (wfBaseMeasure K) := by
    simp_rw [wfSliceKernel_apply, Finset.mul_sum]
    refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
    have hfun : (fun x' ↦ wfDualityFun α x' r *
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          wfDirichletDensity (fun i ↦ α i + k i) x')) = fun x' ↦
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * wfSliceMomentCoeff α k r) *
          wfDirichletDensity (fun i ↦ α i + (k + r) i) x' := funext fun x' ↦ by
      rw [← wfDualityFun_mul_prior_eq hα k x', ← wfDualityFun_mul_prior_eq hα (k + r) x']
      calc wfDualityFun α x' r * (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
            (wfDualityFun α x' k * wfDirichletDensity α x'))
          = ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
              (wfDualityFun α x' k * wfDualityFun α x' r) * wfDirichletDensity α x' := by ring
        _ = _ := by rw [wfDualityFun_mul_wfDualityFun hα k r x']; ring
    rw [hfun]
    exact (integrable_wfDirichletDensity fun i ↦
      add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _
  have hae : ∀ᵐ x' ∂wfBaseMeasure K,
      wfDualityFun α x' r * wfSliceKernel α m x x' ≤ B * wfSliceKernel α m x x' := by
    filter_upwards [ae_mem_wfOpenSimplex_wfBaseMeasure K] with x' hx'
    exact mul_le_mul_of_nonneg_right
      (wfDualityFun_le hα (wfOpenSimplex_subset_wfSimplex K hx') r) (hkern_nn x')
  refine ⟨hnonneg, ?_⟩
  rw [← integral_wfDualityFun_mul_wfSliceKernel hα m x r]
  calc ∫ x', wfDualityFun α x' r * wfSliceKernel α m x x' ∂wfBaseMeasure K
      ≤ ∫ x', B * wfSliceKernel α m x x' ∂wfBaseMeasure K :=
        integral_mono_ae hint_prod (hint_kern.const_mul B) hae
    _ = B := by rw [integral_const_mul, integral_wfSliceKernel_eq_one hα m hx, mul_one]

/-! ### Exact Kingman–Moran algebraic intertwining identity -/

private lemma wfSliceMomentCoeff_decr_ratio {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {k : MultiIndex K} {j : Fin K} (hkj : 1 ≤ k j) (r : MultiIndex K) :
    ((∑ i, α i) + (multiIndexTotal k : ℝ) - 1) * wfSliceMomentCoeff α (wfDecr k j) r =
      ((∑ i, α i) + (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ) - 1) *
        ((α j + (k j : ℝ) - 1) / (α j + (k j : ℝ) + (r j : ℝ) - 1)) *
        wfSliceMomentCoeff α k r := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have htot_decr : multiIndexTotal (wfDecr k j) = multiIndexTotal k - 1 := by
    rw [multiIndexTotal_apply, multiIndexTotal_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), wfDecr_self,
      ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, wfDecr k j i = ∑ i ∈ Finset.univ.erase j, k i :=
      Finset.sum_congr rfl fun i hi ↦ wfDecr_of_ne k (Finset.ne_of_mem_erase hi)
    rw [hrest]; omega
  have htot_k : 1 ≤ multiIndexTotal k := hkj.trans
    (by rw [multiIndexTotal_apply]
        exact Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  have htot_add : multiIndexTotal (wfDecr k j + r) = multiIndexTotal k + multiIndexTotal r - 1 := by
    rw [multiIndexTotal_apply, show ∑ i, (wfDecr k j + r) i = multiIndexTotal (wfDecr k j) +
      multiIndexTotal r from by simp [multiIndexTotal_apply, Finset.sum_add_distrib], htot_decr]
    omega
  have htot_kr : multiIndexTotal (k + r) = multiIndexTotal k + multiIndexTotal r := by
    simp [multiIndexTotal_apply, Finset.sum_add_distrib]
  have hkj1 : ((k j - 1 : ℕ) : ℝ) + 1 = (k j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hkj
  have ha1 : 0 < α j + ((k j - 1 : ℕ) : ℝ) := add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _)
  have ha2 : 0 < α j + ((k j - 1 : ℕ) : ℝ) + (r j : ℝ) :=
    add_pos_of_pos_of_nonneg ha1 (Nat.cast_nonneg _)
  have hθ1 : 0 < (∑ i, α i) + ((multiIndexTotal k - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hsum (Nat.cast_nonneg _)
  have hθ2 : 0 < (∑ i, α i) + ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hsum (Nat.cast_nonneg _)
  have hΓ_num : Real.Gamma ((∑ i, α i) + (multiIndexTotal k : ℝ)) =
      ((∑ i, α i) + (multiIndexTotal k : ℝ) - 1) *
        Real.Gamma ((∑ i, α i) + ((multiIndexTotal k - 1 : ℕ) : ℝ)) := by
    have hs : ((multiIndexTotal k - 1 : ℕ) : ℝ) + 1 = (multiIndexTotal k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel htot_k
    calc Real.Gamma ((∑ i, α i) + (multiIndexTotal k : ℝ))
        = Real.Gamma (((∑ i, α i) + ((multiIndexTotal k - 1 : ℕ) : ℝ)) + 1) := by rw [← hs]; ring_nf
      _ = ((∑ i, α i) + ((multiIndexTotal k - 1 : ℕ) : ℝ)) *
            Real.Gamma ((∑ i, α i) + ((multiIndexTotal k - 1 : ℕ) : ℝ)) :=
          Real.Gamma_add_one hθ1.ne'
      _ = _ := by rw [← hs]; ring_nf
  have hΓ_den : Real.Gamma ((∑ i, α i) + (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ)) =
      ((∑ i, α i) + (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ) - 1) *
        Real.Gamma ((∑ i, α i) + ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ)) := by
    have hs : ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ) + 1 =
        (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ multiIndexTotal k + multiIndexTotal r)
    have hsub : (∑ i, α i) + ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ) =
        (∑ i, α i) + (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ) - 1 := by linarith [hs]
    calc Real.Gamma ((∑ i, α i) + (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ))
        = Real.Gamma (((∑ i, α i) +
            ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ)) + 1) := by
          congr 1; linarith [hs]
      _ = ((∑ i, α i) + ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ)) *
            Real.Gamma ((∑ i, α i) + ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ)) :=
          Real.Gamma_add_one hθ2.ne'
      _ = _ := by rw [hsub]
  have hΓ_j1 : Real.Gamma (α j + (k j : ℝ)) =
      (α j + (k j : ℝ) - 1) * Real.Gamma (α j + ((k j - 1 : ℕ) : ℝ)) := by
    calc Real.Gamma (α j + (k j : ℝ))
        = Real.Gamma ((α j + ((k j - 1 : ℕ) : ℝ)) + 1) := by rw [← hkj1]; ring_nf
      _ = (α j + ((k j - 1 : ℕ) : ℝ)) * Real.Gamma (α j + ((k j - 1 : ℕ) : ℝ)) :=
          Real.Gamma_add_one ha1.ne'
      _ = _ := by rw [← hkj1]; ring_nf
  have hΓ_j2 : Real.Gamma (α j + (k j : ℝ) + (r j : ℝ)) =
      (α j + (k j : ℝ) + (r j : ℝ) - 1) *
        Real.Gamma (α j + ((k j - 1 : ℕ) : ℝ) + (r j : ℝ)) := by
    calc Real.Gamma (α j + (k j : ℝ) + (r j : ℝ))
        = Real.Gamma ((α j + ((k j - 1 : ℕ) : ℝ) + (r j : ℝ)) + 1) := by
          rw [← hkj1]; ring_nf
      _ = (α j + ((k j - 1 : ℕ) : ℝ) + (r j : ℝ)) *
            Real.Gamma (α j + ((k j - 1 : ℕ) : ℝ) + (r j : ℝ)) := Real.Gamma_add_one ha2.ne'
      _ = _ := by rw [← hkj1]; ring_nf
  rw [wfSliceMomentCoeff_def, wfSliceMomentCoeff_def, htot_decr, htot_add, htot_kr,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hprod_rest : (∏ i ∈ Finset.univ.erase j,
        (Real.Gamma (α i) * Real.Gamma (α i + ((wfDecr k j + r) i : ℝ)) /
          (Real.Gamma (α i + wfDecr k j i) * Real.Gamma (α i + r i)))) =
      ∏ i ∈ Finset.univ.erase j,
        (Real.Gamma (α i) * Real.Gamma (α i + ((k + r) i : ℝ)) /
          (Real.Gamma (α i + k i) * Real.Gamma (α i + r i))) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [Pi.add_apply, wfDecr_of_ne k (Finset.ne_of_mem_erase hi)]
  rw [hprod_rest]
  simp only [Pi.add_apply, wfDecr_self, Nat.cast_add, ← add_assoc]
  rw [hΓ_num, hΓ_den, hΓ_j1, hΓ_j2]
  have hD1 : Real.Gamma (∑ i, α i) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
  have hD2 : Real.Gamma ((∑ i, α i) + ((multiIndexTotal k + multiIndexTotal r - 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos hθ2).ne'
  have hD3 : Real.Gamma (α j + ((k j - 1 : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
  have hD4 : Real.Gamma (α j + (r j : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _))).ne'
  have hD5 : α j + (k j : ℝ) - 1 ≠ 0 := by
    rw [← hkj1]; linarith [hα j, Nat.cast_nonneg (α := ℝ) (k j - 1)]
  have hD6 : α j + (k j : ℝ) + (r j : ℝ) - 1 ≠ 0 := by
    rw [← hkj1]; linarith [hα j, Nat.cast_nonneg (α := ℝ) (k j - 1), Nat.cast_nonneg (α := ℝ) (r j)]
  have hD7 : (∑ i, α i) + (multiIndexTotal k : ℝ) + (multiIndexTotal r : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (multiIndexTotal k : ℝ) := by exact_mod_cast htot_k
    linarith [Nat.cast_nonneg (α := ℝ) (multiIndexTotal r)]
  field_simp [hD1, hD2, hD3, hD4, hD5, hD6, hD7]

private lemma wfSliceMomentCoeff_moranStep_ratio {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (k : MultiIndex K) {r : MultiIndex K} {i j : Fin K} (hri : 1 ≤ r i)
    (hij : j ≠ i) :
    (r i : ℝ) * (α j + (r j : ℝ)) * wfSliceMomentCoeff α k (moranStep r i j) =
      (r i : ℝ) * (α i + (r i : ℝ) - 1) *
        ((α j + (k j : ℝ) + (r j : ℝ)) / (α i + (k i : ℝ) + (r i : ℝ) - 1)) *
        wfSliceMomentCoeff α k r := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have htot_step : multiIndexTotal (moranStep r i j) = multiIndexTotal r :=
    multiIndexTotal_moranStep hri j
  have htot_add : multiIndexTotal (k + moranStep r i j) = multiIndexTotal (k + r) := by
    rw [multiIndexTotal_apply, multiIndexTotal_apply]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp_rw [← multiIndexTotal_apply]; rw [htot_step]
  have hr_i : ((r i - 1 : ℕ) : ℝ) + 1 = (r i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hri
  have hai : 0 < α i + ((r i - 1 : ℕ) : ℝ) := add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
  have haki : 0 < α i + (k i : ℝ) + ((r i - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have haj : 0 < α j + (r j : ℝ) := add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _)
  have hakj : 0 < α j + (k j : ℝ) + (r j : ℝ) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hΓ_i1 : Real.Gamma (α i + (r i : ℝ)) =
      (α i + (r i : ℝ) - 1) * Real.Gamma (α i + ((r i - 1 : ℕ) : ℝ)) := by
    calc Real.Gamma (α i + (r i : ℝ))
        = Real.Gamma ((α i + ((r i - 1 : ℕ) : ℝ)) + 1) := by rw [← hr_i]; ring_nf
      _ = (α i + ((r i - 1 : ℕ) : ℝ)) * Real.Gamma (α i + ((r i - 1 : ℕ) : ℝ)) :=
          Real.Gamma_add_one hai.ne'
      _ = _ := by rw [← hr_i]; ring_nf
  have hΓ_i2 : Real.Gamma (α i + (k i : ℝ) + (r i : ℝ)) =
      (α i + (k i : ℝ) + (r i : ℝ) - 1) *
        Real.Gamma (α i + (k i : ℝ) + ((r i - 1 : ℕ) : ℝ)) := by
    calc Real.Gamma (α i + (k i : ℝ) + (r i : ℝ))
        = Real.Gamma ((α i + (k i : ℝ) + ((r i - 1 : ℕ) : ℝ)) + 1) := by
          rw [← hr_i]; ring_nf
      _ = (α i + (k i : ℝ) + ((r i - 1 : ℕ) : ℝ)) *
            Real.Gamma (α i + (k i : ℝ) + ((r i - 1 : ℕ) : ℝ)) := Real.Gamma_add_one haki.ne'
      _ = _ := by rw [← hr_i]; ring_nf
  have hΓ_j1 : Real.Gamma (α j + ((r j + 1 : ℕ) : ℝ)) =
      (α j + (r j : ℝ)) * Real.Gamma (α j + (r j : ℝ)) := by
    push_cast; rw [← add_assoc]; exact Real.Gamma_add_one haj.ne'
  have hΓ_j2 : Real.Gamma (α j + (k j : ℝ) + ((r j : ℝ) + 1)) =
      (α j + (k j : ℝ) + (r j : ℝ)) * Real.Gamma (α j + (k j : ℝ) + (r j : ℝ)) := by
    rw [show α j + (k j : ℝ) + ((r j : ℝ) + 1) = (α j + (k j : ℝ) + (r j : ℝ)) + 1 by ring]
    exact Real.Gamma_add_one hakj.ne'
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩
  rw [wfSliceMomentCoeff_def, wfSliceMomentCoeff_def, htot_step, htot_add,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
  have hrest : (∏ l ∈ (Finset.univ.erase j).erase i,
        (Real.Gamma (α l) * Real.Gamma (α l + ((k + moranStep r i j) l : ℝ)) /
          (Real.Gamma (α l + k l) * Real.Gamma (α l + moranStep r i j l)))) =
      ∏ l ∈ (Finset.univ.erase j).erase i,
        (Real.Gamma (α l) * Real.Gamma (α l + ((k + r) l : ℝ)) /
          (Real.Gamma (α l + k l) * Real.Gamma (α l + r l))) :=
    Finset.prod_congr rfl fun l hl ↦ by
      simp [Pi.add_apply, moranStep_apply, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1,
        (Finset.mem_erase.mp hl).1]
  rw [hrest]
  simp only [Pi.add_apply, moranStep_apply, Function.update_self, Function.update_of_ne hij,
    Function.update_of_ne hij.symm]
  have hadd_ri : ((k i + (r i - 1) : ℕ) : ℝ) = (k i : ℝ) + ((r i - 1 : ℕ) : ℝ) := by push_cast; rfl
  have hadd_kr_i : ((k i + r i : ℕ) : ℝ) = (k i : ℝ) + (r i : ℝ) := by push_cast; rfl
  have hadd_kr_j : ((k j + r j : ℕ) : ℝ) = (k j : ℝ) + (r j : ℝ) := by push_cast; rfl
  have hadd_kj : ((k j + (r j + 1) : ℕ) : ℝ) = (k j : ℝ) + ((r j : ℝ) + 1) := by push_cast; rfl
  rw [hadd_ri, hadd_kj, hadd_kr_i, hadd_kr_j, ← add_assoc (α i), ← add_assoc (α j),
    ← add_assoc (α i), ← add_assoc (α j), hΓ_i1, hΓ_i2, hΓ_j1, hΓ_j2]
  have hD1 : Real.Gamma (∑ l, α l) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
  have hD2 : Real.Gamma ((∑ l, α l) + multiIndexTotal (k + r)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hD3 : Real.Gamma (α i + k i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
  have hD4 : Real.Gamma (α j + k j) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _))).ne'
  have hD5 : Real.Gamma (α i + ((r i - 1 : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hai).ne'
  have hD6 : Real.Gamma (α j + (r j : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos haj).ne'
  have hD7 : α i + (r i : ℝ) - 1 ≠ 0 := by
    rw [← hr_i]; linarith [hα i, Nat.cast_nonneg (α := ℝ) (r i - 1)]
  have hD8 : α i + (k i : ℝ) + (r i : ℝ) - 1 ≠ 0 := by
    rw [← hr_i]; linarith [hα i, Nat.cast_nonneg (α := ℝ) (k i), Nat.cast_nonneg (α := ℝ) (r i - 1)]
  field_simp [hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, haj.ne']

/-- Exact Kingman–Moran generator intertwining on `wfSliceMomentCoeff`:
$\frac{\theta + |\mathbf{k}| - 1}{2}\sum_{j} k_j (C_{\mathbf{k}-e_j,\mathbf{r}} -
C_{\mathbf{k},\mathbf{r}}) = (\mathcal{B} C_{\mathbf{k}, \cdot})(\mathbf{r})$. -/
lemma kingman_sum_wfSliceMomentCoeff_eq_moranGenerator {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (k r : MultiIndex K) :
    (1 / 2 : ℝ) * ((∑ i, α i) + (multiIndexTotal k : ℝ) - 1) *
        ∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) *
          (wfSliceMomentCoeff α (wfDecr k j) r - wfSliceMomentCoeff α k r) else 0) =
      moranGenerator α (fun u ↦ wfSliceMomentCoeff α k u) r := by
  set θ : ℝ := ∑ i, α i
  set M_k : ℝ := (multiIndexTotal k : ℝ); set M_r : ℝ := (multiIndexTotal r : ℝ)
  have hL : (1 / 2 : ℝ) * (θ + M_k - 1) * ∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) *
        (wfSliceMomentCoeff α (wfDecr k j) r - wfSliceMomentCoeff α k r) else 0) =
      (1 / 2 : ℝ) * (M_k * M_r - (θ + M_k + M_r - 1) * ∑ j : Fin K,
        ((k j : ℝ) * (r j : ℝ) / (α j + (k j : ℝ) + (r j : ℝ) - 1))) *
        wfSliceMomentCoeff α k r := by
    have hterm : ∀ j : Fin K, (θ + M_k - 1) * (if 1 ≤ k j then (k j : ℝ) *
          (wfSliceMomentCoeff α (wfDecr k j) r - wfSliceMomentCoeff α k r) else 0) =
        ((k j : ℝ) * M_r - (θ + M_k + M_r - 1) *
          ((k j : ℝ) * (r j : ℝ) / (α j + (k j : ℝ) + (r j : ℝ) - 1))) *
          wfSliceMomentCoeff α k r := fun j ↦ by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (k j)) with hj0 | hj_pos
      · simp [← hj0]
      · simp only [Nat.succ_le_of_lt hj_pos, ↓reduceIte]
        have hratio := wfSliceMomentCoeff_decr_ratio hα hj_pos r
        have hD : α j + (k j : ℝ) + (r j : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast hj_pos
          linarith [hα j, Nat.cast_nonneg (α := ℝ) (r j)]
        calc (θ + M_k - 1) * ((k j : ℝ) * (wfSliceMomentCoeff α (wfDecr k j) r -
              wfSliceMomentCoeff α k r))
            = (k j : ℝ) * ((θ + M_k - 1) * wfSliceMomentCoeff α (wfDecr k j) r -
                (θ + M_k - 1) * wfSliceMomentCoeff α k r) := by ring
          _ = (k j : ℝ) * (((θ + M_k + M_r - 1) *
                ((α j + (k j : ℝ) - 1) / (α j + (k j : ℝ) + (r j : ℝ) - 1)) -
                (θ + M_k - 1)) * wfSliceMomentCoeff α k r) := by rw [hratio]; ring
          _ = _ := by field_simp [hD]; ring
    rw [mul_assoc, Finset.mul_sum, Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      show (∑ j : Fin K, (k j : ℝ)) = M_k by simp [M_k, multiIndexTotal_apply, Nat.cast_sum]]
    ring
  have hR : moranGenerator α (fun u ↦ wfSliceMomentCoeff α k u) r =
      (1 / 2 : ℝ) * (M_k * M_r - (θ + M_k + M_r - 1) * ∑ i : Fin K,
        ((k i : ℝ) * (r i : ℝ) / (α i + (k i : ℝ) + (r i : ℝ) - 1))) *
        wfSliceMomentCoeff α k r := by
    rw [moranGenerator_apply]
    have htermR : ∀ i : Fin K, (∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
          (wfSliceMomentCoeff α k (moranStep r i j) - wfSliceMomentCoeff α k r)) =
        ((r i : ℝ) * M_k - (θ + M_k + M_r - 1) *
          ((k i : ℝ) * (r i : ℝ) / (α i + (k i : ℝ) + (r i : ℝ) - 1))) *
          wfSliceMomentCoeff α k r := fun i ↦ by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (r i)) with hi0 | hi_pos
      · simp [← hi0]
      · have hD : α i + (k i : ℝ) + (r i : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hi_pos
          linarith [hα i, Nat.cast_nonneg (α := ℝ) (k i)]
        have hstep_sum : (∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
              wfSliceMomentCoeff α k (moranStep r i j)) =
            (r i : ℝ) * ((α i + (r i : ℝ) - 1) / (α i + (k i : ℝ) + (r i : ℝ) - 1)) *
              (∑ j ∈ Finset.univ.erase i, (α j + (k j : ℝ) + (r j : ℝ))) *
              wfSliceMomentCoeff α k r := by
          have hcongr : ∀ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
                wfSliceMomentCoeff α k (moranStep r i j) =
              ((r i : ℝ) * ((α i + (r i : ℝ) - 1) / (α i + (k i : ℝ) + (r i : ℝ) - 1)) *
                wfSliceMomentCoeff α k r) * (α j + (k j : ℝ) + (r j : ℝ)) := fun j hj ↦ by
            rw [wfSliceMomentCoeff_moranStep_ratio hα k hi_pos (Finset.ne_of_mem_erase hj)]; ring
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]; ring
        have hself_sum : (∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
              wfSliceMomentCoeff α k r) =
            (r i : ℝ) * (∑ j ∈ Finset.univ.erase i, (α j + (r j : ℝ))) *
              wfSliceMomentCoeff α k r := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        have herase1 : (∑ j ∈ Finset.univ.erase i, (α j + (k j : ℝ) + (r j : ℝ))) =
            θ + M_k + M_r - (α i + (k i : ℝ) + (r i : ℝ)) := by
          have htot := Finset.add_sum_erase Finset.univ
            (fun j ↦ α j + (k j : ℝ) + (r j : ℝ)) (Finset.mem_univ i)
          have hsum_all : (∑ j : Fin K, (α j + (k j : ℝ) + (r j : ℝ))) = θ + M_k + M_r := by
            simp only [Finset.sum_add_distrib, θ, M_k, M_r, multiIndexTotal_apply, Nat.cast_sum]
          linarith
        have herase2 : (∑ j ∈ Finset.univ.erase i, (α j + (r j : ℝ))) =
            θ + M_r - (α i + (r i : ℝ)) := by
          have htot := Finset.add_sum_erase Finset.univ
            (fun j ↦ α j + (r j : ℝ)) (Finset.mem_univ i)
          have hsum_all : (∑ j : Fin K, (α j + (r j : ℝ))) = θ + M_r := by
            simp only [Finset.sum_add_distrib, θ, M_r, multiIndexTotal_apply, Nat.cast_sum]
          linarith
        simp_rw [mul_sub, Finset.sum_sub_distrib, hstep_sum, hself_sum, herase1, herase2]
        field_simp [hD]; ring
    rw [Finset.sum_congr rfl (fun i _ ↦ htermR i), ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum,
      show (∑ i : Fin K, (r i : ℝ)) = M_r by simp [M_r, multiIndexTotal_apply, Nat.cast_sum]]
    ring
  exact hL.trans hR.symm

/-- Pure-death generator identity on `wfSliceMoment`: for $m \ge 1$ and $x \in \Delta_K$,
$\mu_m (M_{m-1}(x, \mathbf{r}) - M_m(x, \mathbf{r})) = (\mathcal{B} M_m(x, \cdot))(\mathbf{r})$. -/
theorem kingmanDeathRate_mul_sub_wfSliceMoment {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {m : ℕ} (hm : 1 ≤ m) {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    kingmanBlockDeathRate (∑ i, α i) m * (wfSliceMoment α (m - 1) x r - wfSliceMoment α m x r) =
      moranGenerator α (fun u ↦ wfSliceMoment α m x u) r := by
  set θ : ℝ := ∑ i, α i
  have hRHS : moranGenerator α (fun u ↦ wfSliceMoment α m x u) r =
      ∑ k ∈ Finset.piAntidiag Finset.univ m,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          moranGenerator α (fun u ↦ wfSliceMomentCoeff α k u) r := by
    rw [moranGenerator_apply]
    simp_rw [wfSliceMoment_def, ← Finset.sum_sub_distrib]
    have hinner : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
        (r i : ℝ) * (α j + (r j : ℝ)) * ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * (∏ l, x l ^ k l) *
            wfSliceMomentCoeff α k (moranStep r i j) -
           (Nat.multinomial Finset.univ k : ℝ) * (∏ l, x l ^ k l) * wfSliceMomentCoeff α k r) =
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ l, x l ^ k l) *
            ((r i : ℝ) * (α j + (r j : ℝ)) *
              (wfSliceMomentCoeff α k (moranStep r i j) - wfSliceMomentCoeff α k r)) :=
      fun i j _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hcongr1 : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
          ∑ k ∈ Finset.piAntidiag Finset.univ m,
            ((Nat.multinomial Finset.univ k : ℝ) * (∏ l, x l ^ k l) *
              wfSliceMomentCoeff α k (moranStep r i j) -
             (Nat.multinomial Finset.univ k : ℝ) * (∏ l, x l ^ k l) * wfSliceMomentCoeff α k r)) =
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ l, x l ^ k l) *
            ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
              (wfSliceMomentCoeff α k (moranStep r i j) - wfSliceMomentCoeff α k r) := by
      calc (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
            ∑ k ∈ Finset.piAntidiag Finset.univ m, _)
          = ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.piAntidiag Finset.univ m,
              ((Nat.multinomial Finset.univ k : ℝ) * ∏ l, x l ^ k l) *
                ((r i : ℝ) * (α j + (r j : ℝ)) *
                  (wfSliceMomentCoeff α k (moranStep r i j) - wfSliceMomentCoeff α k r)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hinner i j hj
        _ = ∑ i : Fin K, ∑ k ∈ Finset.piAntidiag Finset.univ m, ∑ j ∈ Finset.univ.erase i, _ :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k ∈ Finset.piAntidiag Finset.univ m, ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, _ :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcongr1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [moranGenerator_apply]; ring
  rw [hRHS]
  have hstep : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
      ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        moranGenerator α (fun u ↦ wfSliceMomentCoeff α k u) r =
      (1 / 2 : ℝ) * (θ + (m : ℝ) - 1) * ∑ j : Fin K, (if 1 ≤ k j then
        ((Nat.multinomial Finset.univ k : ℝ) * (k j : ℝ) * ∏ i, x i ^ k i) *
          wfSliceMomentCoeff α (wfDecr k j) r else 0) -
      kingmanBlockDeathRate θ m *
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * wfSliceMomentCoeff α k r) := by
    intro k hk
    have hk_tot : multiIndexTotal k = m := by
      simpa [multiIndexTotal_apply] using (Finset.mem_piAntidiag.mp hk).1
    rw [← kingman_sum_wfSliceMomentCoeff_eq_moranGenerator hα k r, hk_tot]
    have hsplit : (∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) *
          (wfSliceMomentCoeff α (wfDecr k j) r - wfSliceMomentCoeff α k r) else 0)) =
        (∑ j : Fin K,
            (if 1 ≤ k j then (k j : ℝ) * wfSliceMomentCoeff α (wfDecr k j) r else 0)) -
          (m : ℝ) * wfSliceMomentCoeff α k r := by
      have hsub : (∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) *
            (wfSliceMomentCoeff α (wfDecr k j) r - wfSliceMomentCoeff α k r) else 0)) =
          (∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) * wfSliceMomentCoeff α (wfDecr k j) r else 0)) -
            ∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) * wfSliceMomentCoeff α k r else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      have htot_k : (∑ j : Fin K, (if 1 ≤ k j then (k j : ℝ) * wfSliceMomentCoeff α k r else 0)) =
          (m : ℝ) * wfSliceMomentCoeff α k r := by
        have h1 : ∀ j : Fin K, (if 1 ≤ k j then (k j : ℝ) * wfSliceMomentCoeff α k r else 0) =
            (k j : ℝ) * wfSliceMomentCoeff α k r := fun j ↦ by
          rcases Nat.eq_or_lt_of_le (Nat.zero_le (k j)) with hj0 | hj_pos
          · rw [← hj0]; simp
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hj_pos) h]
        rw [Finset.sum_congr rfl (fun j _ ↦ h1 j), ← Finset.sum_mul, ← Nat.cast_sum,
          (Finset.mem_piAntidiag.mp hk).1]
      rw [hsub, htot_k]
    rw [hsplit, mul_sub (1 / 2 * (∑ i, α i + (m : ℝ) - 1)),
      mul_sub ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i),
      kingmanBlockDeathRate_apply]
    have hleft : ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          ((1 / 2 : ℝ) * (∑ i, α i + (m : ℝ) - 1) * ∑ j : Fin K,
            (if 1 ≤ k j then (k j : ℝ) * wfSliceMomentCoeff α (wfDecr k j) r else 0)) =
        (1 / 2 : ℝ) * (θ + (m : ℝ) - 1) * ∑ j : Fin K, (if 1 ≤ k j then
          ((Nat.multinomial Finset.univ k : ℝ) * (k j : ℝ) * ∏ i, x i ^ k i) *
            wfSliceMomentCoeff α (wfDecr k j) r else 0) := by
      rw [← mul_assoc ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i),
        mul_comm ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i)
          ((1 / 2 : ℝ) * (∑ i, α i + (m : ℝ) - 1)),
        mul_assoc ((1 / 2 : ℝ) * (∑ i, α i + (m : ℝ) - 1)), Finset.mul_sum]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      split_ifs <;> ring
    rw [hleft]; dsimp only [θ]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  have hreindex : ∀ j : Fin K,
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m, if 1 ≤ k j then
        ((Nat.multinomial Finset.univ k : ℝ) * (k j : ℝ) * ∏ i, x i ^ k i) *
          wfSliceMomentCoeff α (wfDecr k j) r else 0) =
      ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (m - 1),
        (m : ℝ) * x j * ((Nat.multinomial Finset.univ l : ℝ) * ∏ i, x i ^ l i) *
          wfSliceMomentCoeff α l r := fun j ↦ by
    have hsplit : (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m, if 1 ≤ k j then
          ((Nat.multinomial Finset.univ k : ℝ) * (k j : ℝ) * ∏ i, x i ^ k i) *
            wfSliceMomentCoeff α (wfDecr k j) r else 0) =
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin K)) m).filter (fun k ↦ 1 ≤ k j),
          ((Nat.multinomial Finset.univ k : ℝ) * (k j : ℝ) * ∏ i, x i ^ k i) *
            wfSliceMomentCoeff α (wfDecr k j) r := by
      rw [Finset.sum_filter]
    rw [hsplit]
    have hupd_sum : ∀ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (m - 1),
        ∑ i : Fin K, Function.update l j (l j + 1) i = m := fun l hl ↦ by
      have hl_sum := (Finset.mem_piAntidiag.mp hl).1
      rw [← Finset.add_sum_erase Finset.univ l (Finset.mem_univ j)] at hl_sum
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hr : ∑ i ∈ Finset.univ.erase j, Function.update l j (l j + 1) i =
          ∑ i ∈ Finset.univ.erase j, l i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      simp only [Function.update_self]
      rw [hr]; omega
    refine (Finset.sum_bij (fun (l : MultiIndex K) _ ↦ Function.update l j (l j + 1))
      ?_ ?_ ?_ ?_).symm
    · exact fun l hl ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_piAntidiag.mpr ⟨hupd_sum l hl, fun _ _ ↦ Finset.mem_univ _⟩, by simp⟩
    · intro l₁ _ l₂ _ h; ext i; have hi := congrFun h i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self] at hi; omega
      · simpa [Function.update_of_ne hij] using hi
    · intro k hk; obtain ⟨hk_mem, hkj⟩ := Finset.mem_filter.mp hk
      have hk_sum := (Finset.mem_piAntidiag.mp hk_mem).1
      refine ⟨wfDecr k j, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), wfDecr_self]
        rw [← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)] at hk_sum
        have hr : ∑ i ∈ Finset.univ.erase j, wfDecr k j i = ∑ i ∈ Finset.univ.erase j, k i :=
          Finset.sum_congr rfl fun i hi ↦ wfDecr_of_ne k (Finset.ne_of_mem_erase hi)
        rw [hr]; omega
      · ext i; rcases eq_or_ne i j with rfl | hij
        · simp [Function.update_self]; omega
        · simp [Function.update_of_ne hij, wfDecr_of_ne k hij]
    · intro l hl
      set l' : MultiIndex K := Function.update l j (l j + 1)
      have hl_sum := (Finset.mem_piAntidiag.mp hl).1
      have hl'_sum : ∑ i : Fin K, l' i = m := hupd_sum l hl
      have hsub : wfDecr l' j = l := by
        ext i; rcases eq_or_ne i j with rfl | hij <;> simp [l', *]
      have hpow : (∏ i, x i ^ l' i) = x j * ∏ i, x i ^ l i := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ l i) (Finset.mem_univ j)]
        have hj : l' j = l j + 1 := Function.update_self j (l j + 1) l
        have hr : ∏ i ∈ Finset.univ.erase j, x i ^ l' i =
            ∏ i ∈ Finset.univ.erase j, x i ^ l i :=
          Finset.prod_congr rfl fun i hi ↦ by simp [l', Finset.ne_of_mem_erase hi]
        rw [hj, hr, pow_succ']; ring
      have hmn : (Nat.multinomial Finset.univ l' : ℝ) * (l' j : ℝ) =
          (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) := by
        have h1 : (∏ i : Fin K, (l' i).factorial) * Nat.multinomial Finset.univ l' =
            m.factorial := by simpa [hl'_sum] using Nat.multinomial_spec Finset.univ l'
        have h2 : (∏ i : Fin K, (l i).factorial) * Nat.multinomial Finset.univ l =
            (m - 1).factorial := by simpa [hl_sum] using Nat.multinomial_spec Finset.univ l
        have hpfac : (∏ i : Fin K, (l' i).factorial) =
            (l j + 1) * ∏ i : Fin K, (l i).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ (l i).factorial) (Finset.mem_univ j)]
          have hj : (l' j).factorial = (l j + 1) * (l j).factorial := by
            simp only [l', Function.update_self, Nat.factorial_succ]
          have hr : ∏ i ∈ Finset.univ.erase j, (l' i).factorial =
              ∏ i ∈ Finset.univ.erase j, (l i).factorial :=
            Finset.prod_congr rfl fun i hi ↦ by simp [l', Finset.ne_of_mem_erase hi]
          rw [hj, hr, mul_assoc]
        have hmfac : m.factorial = m * (m - 1).factorial := by
          rcases m with _ | m' <;> [omega; simp [Nat.factorial_succ]]
        have hnat : Nat.multinomial Finset.univ l' * l' j = m * Nat.multinomial Finset.univ l := by
          rw [show l' j = l j + 1 from Function.update_self j (l j + 1) l]
          apply Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (l i))
          calc Nat.multinomial Finset.univ l' * (l j + 1) * ∏ i : Fin K, (l i).factorial
              = ((l j + 1) * ∏ i : Fin K, (l i).factorial) * Nat.multinomial Finset.univ l' := by
                  ring
            _ = m * ((∏ i : Fin K, (l i).factorial) * Nat.multinomial Finset.univ l) := by
                rw [← hpfac, h1, hmfac, h2]
            _ = (m * Nat.multinomial Finset.univ l) * ∏ i : Fin K, (l i).factorial := by ring
        exact_mod_cast hnat
      rw [hsub, hpow]
      calc (m : ℝ) * x j * ((Nat.multinomial Finset.univ l : ℝ) * ∏ i, x i ^ l i) *
            wfSliceMomentCoeff α l r
          = ((m : ℝ) * (Nat.multinomial Finset.univ l : ℝ)) *
              (x j * ∏ i, x i ^ l i) * wfSliceMomentCoeff α l r := by ring
        _ = ((Nat.multinomial Finset.univ l' : ℝ) * (l' j : ℝ)) *
              (x j * ∏ i, x i ^ l i) * wfSliceMomentCoeff α l r := by rw [← hmn]
        _ = _ := by ring
  have hpos : (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
        ∑ j : Fin K, if 1 ≤ k j then
          ((Nat.multinomial Finset.univ k : ℝ) * (k j : ℝ) * ∏ i, x i ^ k i) *
            wfSliceMomentCoeff α (wfDecr k j) r else 0) =
      (m : ℝ) * wfSliceMoment α (m - 1) x r := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ ↦ hreindex j), Finset.sum_comm]
    rw [wfSliceMoment_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : (∑ j : Fin K, (m : ℝ) * x j * ((Nat.multinomial Finset.univ l : ℝ) * ∏ i, x i ^ l i) *
          wfSliceMomentCoeff α l r) =
        (∑ j : Fin K, x j) * ((m : ℝ) * ((Nat.multinomial Finset.univ l : ℝ) * ∏ i, x i ^ l i) *
          wfSliceMomentCoeff α l r) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hl, (mem_wfSimplex_iff.mp hx).2, one_mul]; ring
  rw [← Finset.mul_sum, hpos, ← Finset.mul_sum, ← wfSliceMoment_def, kingmanBlockDeathRate_apply]
  ring

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hPf : |∏ i ∈ s, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)
    have hga : |g a| ≤ 1 := hg a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := by
          congr 1; ring
      _ ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ s, |f i - g i| := add_le_add
          (mul_le_mul_of_nonneg_left hPf (abs_nonneg _))
          (mul_le_mul hga hih (abs_nonneg _) (by norm_num))
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

private lemma tendsto_finset_prod_one {ι α : Type*} (s : Finset ι) {l : Filter α}
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 1)) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    simpa only [mul_one] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma descFactorial_eq_prod_range_sub (m t : ℕ) (ht : t ≤ m) :
    (m.descFactorial t : ℝ) = ∏ j ∈ Finset.range t, ((m : ℝ) - (j : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih (Nat.le_of_lt ht),
      Nat.cast_sub (Nat.le_of_lt ht)]
    ring

private lemma sum_piAntidiag_descFactorial_eq {K : ℕ} {m : ℕ} (x : EuclideanSpace ℝ (Fin K))
    (hx : ∑ i, x i = 1) {r : MultiIndex K} (hmr : multiIndexTotal r ≤ m) :
    (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          ∏ i, ((k i).descFactorial (r i) : ℝ)) =
      (m.descFactorial (multiIndexTotal r) : ℝ) * ∏ i, x i ^ r i := by
  set M_r : ℕ := multiIndexTotal r
  have hfilt : (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          ∏ i, ((k i).descFactorial (r i) : ℝ)) =
      ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin K)) m).filter (fun k ↦ ∀ i, r i ≤ k i),
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          ∏ i, ((k i).descFactorial (r i) : ℝ) := by
    refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm
    by_contra hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
    exact hne (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi,
      Finset.prod_eq_zero (Finset.mem_univ i)])
  rw [hfilt]
  have hbij : (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin K)) m).filter
        (fun k ↦ ∀ i, r i ≤ k i),
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          ∏ i, ((k i).descFactorial (r i) : ℝ)) =
      ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (m - M_r),
        ((m.descFactorial M_r : ℝ) * ∏ i, x i ^ r i) *
          ((Nat.multinomial Finset.univ l : ℝ) * ∏ i, x i ^ l i) := by
    refine (Finset.sum_bij (fun (l : MultiIndex K) _ ↦ l + r) ?_ ?_ ?_ ?_).symm
    · intro l hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩,
        fun i ↦ Nat.le_add_left _ _⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_piAntidiag.mp hl).1,
        ← multiIndexTotal_apply]
      change m - M_r + M_r = m; exact Nat.sub_add_cancel hmr
    · intro l₁ _ l₂ _ h; ext i; exact Nat.add_right_cancel (congrFun h i)
    · intro k hk; obtain ⟨hk_mem, hkr⟩ := Finset.mem_filter.mp hk
      refine ⟨fun i ↦ k i - r i, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · have htot : (∑ i, (k i - r i)) + M_r = m := by
          dsimp only [M_r]
          rw [multiIndexTotal_apply, ← Finset.sum_add_distrib]
          simpa [Nat.sub_add_cancel (hkr _)] using (Finset.mem_piAntidiag.mp hk_mem).1
        omega
      · ext i; exact Nat.sub_add_cancel (hkr i)
    · intro l hl
      have hl_sum : ∑ i, l i = m - M_r := (Finset.mem_piAntidiag.mp hl).1
      have hlr_sum : ∑ i, (l + r) i = m := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hl_sum, ← multiIndexTotal_apply]
        exact Nat.sub_add_cancel hmr
      have hmn : Nat.multinomial Finset.univ (l + r) * ∏ i, (l i + r i).descFactorial (r i) =
          m.descFactorial M_r * Nat.multinomial Finset.univ l := by
        have hpos : 0 < (∏ i : Fin K, (l i).factorial) * (m - M_r).factorial :=
          mul_pos (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos
        have h1 : (∏ i, (l i).factorial) * ∏ i, (l i + r i).descFactorial (r i) =
            ∏ i, (l i + r i).factorial := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simpa [Nat.add_sub_cancel_right] using
            Nat.factorial_mul_descFactorial (Nat.le_add_left (r i) (l i))
        have h2 : (∏ i, (l i + r i).factorial) * Nat.multinomial Finset.univ (l + r) =
            m.factorial := by
          have hs := Nat.multinomial_spec Finset.univ (l + r)
          have hsum_lr : ∑ x, (l + r) x = m := hlr_sum
          change (∏ x, (l x + r x).factorial) * Nat.multinomial Finset.univ (l + r) =
            (∑ x, (l + r) x).factorial at hs
          simpa only [hsum_lr] using hs
        have h3 : (∏ i, (l i).factorial) * Nat.multinomial Finset.univ l =
            (m - M_r).factorial := by simpa [hl_sum] using Nat.multinomial_spec Finset.univ l
        have h4 : (m - M_r).factorial * m.descFactorial M_r = m.factorial :=
          Nat.factorial_mul_descFactorial hmr
        calc (Nat.multinomial Finset.univ (l + r) * ∏ i, (l i + r i).descFactorial (r i)) *
              ((∏ i, (l i).factorial) * (m - M_r).factorial)
            = (((∏ i, (l i).factorial) * ∏ i, (l i + r i).descFactorial (r i)) *
                Nat.multinomial Finset.univ (l + r)) * (m - M_r).factorial := by ring
          _ = m.factorial * (m - M_r).factorial := by rw [h1, h2]
          _ = (m.descFactorial M_r * ((∏ i, (l i).factorial) * Nat.multinomial Finset.univ l)) *
                (m - M_r).factorial := by rw [← h4, h3]; ring
          _ = (m.descFactorial M_r * Nat.multinomial Finset.univ l) *
                ((∏ i, (l i).factorial) * (m - M_r).factorial) := by ring
      have hmnR : (Nat.multinomial Finset.univ (l + r) : ℝ) *
            ∏ i, ((l i + r i).descFactorial (r i) : ℝ) =
          (m.descFactorial M_r : ℝ) * (Nat.multinomial Finset.univ l : ℝ) := by
        exact_mod_cast hmn
      have hpow : (∏ i, x i ^ (l + r) i) = (∏ i, x i ^ r i) * ∏ i, x i ^ l i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [Pi.add_apply, pow_add]; ring
      have hpow' : (∏ i, x i ^ (l i + r i)) = (∏ i, x i ^ r i) * ∏ i, x i ^ l i := by
        simpa [Pi.add_apply] using hpow
      simp only [Pi.add_apply]
      calc ((m.descFactorial M_r : ℝ) * ∏ i, x i ^ r i) *
            ((Nat.multinomial Finset.univ l : ℝ) * ∏ i, x i ^ l i)
          = ((m.descFactorial M_r : ℝ) * (Nat.multinomial Finset.univ l : ℝ)) *
              ((∏ i, x i ^ r i) * ∏ i, x i ^ l i) := by ring
        _ = ((Nat.multinomial Finset.univ (l + r) : ℝ) *
              ∏ i, ((l i + r i).descFactorial (r i) : ℝ)) * (∏ i, x i ^ (l i + r i)) := by
            rw [← hmnR, ← hpow']
        _ = _ := by ring
  rw [hbij, ← Finset.mul_sum,
    ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x i) (m - M_r),
    hx, one_pow, mul_one]

/-- Asymptotic limit of slice moments: $M_m(x, \mathbf{r}) \to h(x, \mathbf{r})$ as $m \to \infty$
for every $x \in \Delta_K$ and $\mathbf{r} \in \mathcal{M}$. -/
theorem tendsto_wfSliceMoment {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    Tendsto (fun m ↦ wfSliceMoment α m x r) atTop (nhds (wfDualityFun α x r)) := by
  obtain ⟨hx_nn, hx_sum⟩ := mem_wfSimplex_iff.mp hx
  set θ : ℝ := ∑ i, α i
  set M_r : ℕ := multiIndexTotal r
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let C₀ : ℝ := 1 + ∑ i : Fin K, (α i + (r i : ℝ))
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ ∑ i : Fin K, (α i + (r i : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (hα i).le (Nat.cast_nonneg _)
    linarith
  have hαr_le : ∀ i : Fin K, α i + 2 * (r i : ℝ) ≤ 2 * C₀ := fun i ↦ by
    have hle : α i + (r i : ℝ) ≤ ∑ j : Fin K, (α j + (r j : ℝ)) :=
      Finset.single_le_sum (f := fun j ↦ α j + (r j : ℝ))
        (fun j _ ↦ add_nonneg (hα j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have hri : (r i : ℝ) ≤ ∑ j : Fin K, (α j + (r j : ℝ)) :=
      le_trans (le_add_of_nonneg_left (hα i).le) hle
    dsimp [C₀]; linarith
  have hαr_C₀ : ∀ i : Fin K, α i + (r i : ℝ) ≤ C₀ := fun i ↦ by
    have hle := Finset.single_le_sum (f := fun j ↦ α j + (r j : ℝ))
      (fun j _ ↦ add_nonneg (hα j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    dsimp [C₀]; linarith
  let P : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.piAntidiag Finset.univ m,
    ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
      ∏ i, ∏ j ∈ Finset.range (r i), ((α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀))
  let Q : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.piAntidiag Finset.univ m,
    ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
      ∏ i, (((k i).descFactorial (r i) : ℝ) / ((m : ℝ) + C₀) ^ r i)
  have hQ_lim : Tendsto Q atTop (nhds (∏ i, x i ^ r i)) := by
    have hdesc : Tendsto (fun m : ℕ ↦ (m.descFactorial M_r : ℝ) / ((m : ℝ) + C₀) ^ M_r)
        atTop (nhds 1) := by
      have hfactor : ∀ j ∈ Finset.range M_r,
          Tendsto (fun m : ℕ ↦ ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + C₀)) atTop (nhds 1) := fun j _ ↦ by
        have hnum : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (j : ℝ) / (m : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have hden : Tendsto (fun m : ℕ ↦ (1 : ℝ) + C₀ / (m : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        refine ((hnum.div hden one_ne_zero).congr' ?_).trans (by simp)
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (m : ℝ) + C₀ ≠ 0 := by positivity
        simp only [Pi.div_apply]; field_simp [hm0, hd0]
      refine (tendsto_finset_prod_one (Finset.range M_r) _ hfactor).congr' ?_
      filter_upwards [eventually_ge_atTop M_r] with m hm
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        descFactorial_eq_prod_range_sub m M_r hm]
    have hQ_eq : ∀ᶠ m in atTop,
        Q m = ((m.descFactorial M_r : ℝ) / ((m : ℝ) + C₀) ^ M_r) * ∏ i, x i ^ r i := by
      filter_upwards [eventually_ge_atTop M_r] with m hm
      have heq : ∀ k : MultiIndex K,
          (∏ i : Fin K, (((k i).descFactorial (r i) : ℝ) / ((m : ℝ) + C₀) ^ r i)) =
          (∏ i : Fin K, ((k i).descFactorial (r i) : ℝ)) / ((m : ℝ) + C₀) ^ M_r := fun k ↦ by
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← multiIndexTotal_apply]
      dsimp only [Q]; simp_rw [heq, mul_div_assoc', ← Finset.sum_div,
        sum_piAntidiag_descFactorial_eq x hx_sum hm]
      ring
    refine ((hdesc.mul (tendsto_const_nhds (x := ∏ i, x i ^ r i))).congr' ?_).trans (by simp)
    filter_upwards [hQ_eq] with m hm; exact hm.symm
  have hPQ_lim : Tendsto (fun m ↦ P m - Q m) atTop (nhds 0) := by
    let D : ℝ := ((M_r + K : ℕ) : ℝ) * (2 * C₀)
    have hD_nn : 0 ≤ D := by positivity
    have hbound : ∀ (m : ℕ) (k : MultiIndex K), k ∈ Finset.piAntidiag Finset.univ m →
        |(∏ i : Fin K, ∏ j ∈ Finset.range (r i),
            ((α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀))) -
          ∏ i : Fin K, (((k i).descFactorial (r i) : ℝ) / ((m : ℝ) + C₀) ^ r i)| ≤
        D / ((m : ℝ) + C₀) := fun m k hk ↦ by
      have hm_den : 0 < (m : ℝ) + C₀ := by positivity
      have hk_le : ∀ i : Fin K, k i ≤ m := fun i ↦
        (Finset.mem_piAntidiag.mp hk).1 ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      let f : Fin K → ℝ := fun i ↦
        ∏ j ∈ Finset.range (r i), ((α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀))
      let g : Fin K → ℝ := fun i ↦ ((k i).descFactorial (r i) : ℝ) / ((m : ℝ) + C₀) ^ r i
      have hf1 : ∀ i ∈ Finset.univ, |f i| ≤ 1 := fun i _ ↦ by
        have hnn : 0 ≤ f i := Finset.prod_nonneg fun j _ ↦
          div_nonneg (add_nonneg (add_nonneg (hα i).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            hm_den.le
        rw [abs_of_nonneg hnn]
        refine Finset.prod_le_one₀ (fun j _ ↦
          div_nonneg (add_nonneg (add_nonneg (hα i).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            hm_den.le) fun j hj ↦ ?_
        have hj' : (j : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        have hki : (k i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le i
        exact (div_le_one hm_den).mpr (by linarith [hαr_C₀ i])
      have hg1 : ∀ i ∈ Finset.univ, |g i| ≤ 1 := fun i _ ↦ by
        have hnn : 0 ≤ g i := by dsimp [g]; positivity
        rw [abs_of_nonneg hnn]
        refine (div_le_one (pow_pos hm_den (r i))).mpr ?_
        have hd : ((k i).descFactorial (r i) : ℝ) ≤ ((m : ℝ) + C₀) ^ r i := by
          have h1 : (k i).descFactorial (r i) ≤ (k i) ^ r i := Nat.descFactorial_le_pow _ _
          have h2 : ((k i : ℝ) ^ r i) ≤ ((m : ℝ) + C₀) ^ r i :=
            pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by linarith [show (k i : ℝ) ≤ m from by exact_mod_cast hk_le i, hC₀_pos]) (r i)
          exact le_trans (by exact_mod_cast h1) h2
        exact hd
      have hcoord : ∀ i : Fin K, |f i - g i| ≤ (((r i : ℝ) + 1) * (2 * C₀)) / ((m : ℝ) + C₀) :=
        fun i ↦ by
          by_cases hri : r i ≤ k i
          · have hg_eq : g i =
                ∏ j ∈ Finset.range (r i), (((k i : ℝ) - (j : ℝ)) / ((m : ℝ) + C₀)) := by
              dsimp [g]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
                descFactorial_eq_prod_range_sub (k i) (r i) hri]
            rw [hg_eq]
            have hsub := abs_prod_sub_prod_le (Finset.range (r i))
              (fun j ↦ (α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀))
              (fun j ↦ ((k i : ℝ) - (j : ℝ)) / ((m : ℝ) + C₀))
              (fun j hj ↦ by
                have hnn : 0 ≤ (α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀) :=
                  div_nonneg (add_nonneg (add_nonneg (hα i).le (Nat.cast_nonneg _))
                    (Nat.cast_nonneg _)) hm_den.le
                rw [abs_of_nonneg hnn]
                have hj' : (j : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
                have hki : (k i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le i
                exact (div_le_one hm_den).mpr (by linarith [hαr_C₀ i]))
              (fun j hj ↦ by
                have hj_lt : j < r i := Finset.mem_range.mp hj
                have hj_le : (j : ℝ) ≤ (k i : ℝ) := by exact_mod_cast le_trans hj_lt.le hri
                have hnn : 0 ≤ ((k i : ℝ) - (j : ℝ)) / ((m : ℝ) + C₀) :=
                  div_nonneg (by linarith) hm_den.le
                rw [abs_of_nonneg hnn]
                have hki : (k i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le i
                exact (div_le_one hm_den).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
            refine hsub.trans ?_
            have hle_j : ∀ j ∈ Finset.range (r i),
                |(α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀) -
                  ((k i : ℝ) - (j : ℝ)) / ((m : ℝ) + C₀)| ≤
                (2 * C₀) / ((m : ℝ) + C₀) := fun j hj ↦ by
              have hdiff : (α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀) -
                    ((k i : ℝ) - (j : ℝ)) / ((m : ℝ) + C₀) =
                  (α i + 2 * (j : ℝ)) / ((m : ℝ) + C₀) := by ring
              have hnum_nn : 0 ≤ α i + 2 * (j : ℝ) :=
                add_nonneg (hα i).le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              rw [hdiff, abs_of_nonneg (div_nonneg hnum_nn hm_den.le)]
              have hj' : (j : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
              exact div_le_div_of_nonneg_right (by linarith [hαr_le i]) hm_den.le
            refine (Finset.sum_le_sum hle_j).trans ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hm_den.le
          · have hlt : k i < r i := Nat.lt_of_not_ge hri
            have hg0 : g i = 0 := by
              simp [g, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
            have h0_mem : 0 ∈ Finset.range (r i) := Finset.mem_range.mpr (by omega)
            have hf_le : f i ≤ (α i + (k i : ℝ)) / ((m : ℝ) + C₀) := by
              dsimp [f]
              rw [← Finset.mul_prod_erase (Finset.range (r i)) _ h0_mem, Nat.cast_zero, add_zero]
              refine mul_le_of_le_one_right
                (div_nonneg (add_nonneg (hα i).le (Nat.cast_nonneg _)) hm_den.le) ?_
              exact Finset.prod_le_one₀ (fun j _ ↦
                div_nonneg (add_nonneg (add_nonneg (hα i).le (Nat.cast_nonneg _))
                  (Nat.cast_nonneg _)) hm_den.le) fun j hj ↦ by
                have hj' : (j : ℝ) ≤ (r i : ℝ) :=
                  by exact_mod_cast (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)).le
                have hki : (k i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le i
                exact (div_le_one hm_den).mpr (by linarith [hαr_C₀ i])
            have hf_nn : 0 ≤ f i := Finset.prod_nonneg fun j _ ↦
              div_nonneg (add_nonneg (add_nonneg (hα i).le (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)) hm_den.le
            rw [hg0, sub_zero, abs_of_nonneg hf_nn]
            refine hf_le.trans ?_
            have hki : (k i : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hlt.le
            exact div_le_div_of_nonneg_right
              (by nlinarith [hαr_C₀ i, Nat.cast_nonneg (α := ℝ) (r i), hC₀_pos])
              hm_den.le
      refine (abs_prod_sub_prod_le Finset.univ f g hf1 hg1).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans (le_of_eq ?_)
      simp only [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, D, M_r, multiIndexTotal_apply,
        Nat.cast_add, Nat.cast_sum]
    have hPQ_le : ∀ m : ℕ, |P m - Q m| ≤ D / ((m : ℝ) + C₀) := fun m ↦ by
      dsimp only [P, Q]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
          |((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
              (∏ i, ∏ j ∈ Finset.range (r i), ((α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀))) -
            ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
              ∏ i, (((k i).descFactorial (r i) : ℝ) / ((m : ℝ) + C₀) ^ r i)| ≤
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * (D / ((m : ℝ) + C₀)) :=
        fun k hk ↦ by
          rw [← mul_sub, abs_mul,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _))]
          exact mul_le_mul_of_nonneg_left (hbound m k hk)
            (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _))
      refine (Finset.sum_le_sum hterm_le).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x i) m]
      change (∑ i, x i) ^ m * (D / ((m : ℝ) + C₀)) = D / ((m : ℝ) + C₀)
      rw [hx_sum, one_pow, one_mul]
    have hD_lim : Tendsto (fun m : ℕ ↦ D / ((m : ℝ) + C₀)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have habs_lim : Tendsto (fun m : ℕ ↦ |P m - Q m|) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD_lim
        (fun _ ↦ abs_nonneg _) hPQ_le
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
  have hP_lim : Tendsto P atTop (nhds (∏ i, x i ^ r i)) := by
    have h := hPQ_lim.add hQ_lim
    simpa [sub_add_cancel, zero_add] using h
  have hratio_lim : Tendsto (fun m : ℕ ↦
        ((m : ℝ) + C₀) ^ M_r / ∏ j ∈ Finset.range M_r, (θ + (m : ℝ) + (j : ℝ)))
      atTop (nhds 1) := by
    have hfac : ∀ j ∈ Finset.range M_r,
        Tendsto (fun m : ℕ ↦ ((m : ℝ) + C₀) / (θ + (m : ℝ) + (j : ℝ))) atTop (nhds 1) :=
      fun j _ ↦ by
        have hnum : Tendsto (fun m : ℕ ↦ (1 : ℝ) + C₀ / (m : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have hden : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (θ + (j : ℝ)) / (m : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        refine ((hnum.div hden one_ne_zero).congr' ?_).trans (by simp)
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : θ + (m : ℝ) + (j : ℝ) ≠ 0 := by positivity
        simp only [Pi.div_apply]; field_simp [hm0, hd0]; ring
    refine (tendsto_finset_prod_one (Finset.range M_r) _ hfac).congr' ?_
    filter_upwards with m
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hM_eq : ∀ m : ℕ, wfSliceMoment α m x r =
      wfSliceDualityConst α r *
        (((m : ℝ) + C₀) ^ M_r / ∏ j ∈ Finset.range M_r, (θ + (m : ℝ) + (j : ℝ))) * P m := by
    intro m
    rw [wfSliceMoment_def]
    show (∑ k ∈ Finset.piAntidiag Finset.univ m, _) =
      wfSliceDualityConst α r *
        (((m : ℝ) + C₀) ^ M_r / ∏ j ∈ Finset.range M_r, (θ + (m : ℝ) + (j : ℝ))) * P m
    dsimp only [P]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_tot : multiIndexTotal k = m := by
      simpa [multiIndexTotal_apply] using (Finset.mem_piAntidiag.mp hk).1
    have hk_add : multiIndexTotal (k + r) = m + M_r := by
      rw [multiIndexTotal_apply]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [← multiIndexTotal_apply, ← multiIndexTotal_apply, hk_tot]
    have hG_den : Real.Gamma (θ + ((m + M_r : ℕ) : ℝ)) / Real.Gamma (θ + (m : ℝ)) =
        ∏ j ∈ Finset.range M_r, (θ + (m : ℝ) + (j : ℝ)) := by
      have hm_pos : 0 < θ + (m : ℝ) := by positivity
      have hs := Real.prod_range_add_mul_Gamma hm_pos M_r
      have hG0 : Real.Gamma (θ + (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
      rw [show θ + (m : ℝ) + (M_r : ℝ) = θ + ((m + M_r : ℕ) : ℝ) by push_cast; ring] at hs
      rw [← hs]; field_simp [hG0]
    have hG_num : ∀ i : Fin K,
        Real.Gamma (α i + ((k i + r i : ℕ) : ℝ)) / Real.Gamma (α i + (k i : ℝ)) =
        ∏ j ∈ Finset.range (r i), (α i + (k i : ℝ) + (j : ℝ)) := fun i ↦ by
      have haki_pos : 0 < α i + (k i : ℝ) := add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
      have hs := Real.prod_range_add_mul_Gamma haki_pos (r i)
      have hG0 : Real.Gamma (α i + (k i : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos haki_pos).ne'
      rw [show α i + (k i : ℝ) + (r i : ℝ) = α i + ((k i + r i : ℕ) : ℝ) by push_cast; ring] at hs
      rw [← hs]; field_simp [hG0]
    have hprod_den : (∏ i : Fin K, ∏ j ∈ Finset.range (r i),
          ((α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀))) =
        (∏ i : Fin K, ∏ j ∈ Finset.range (r i), (α i + (k i : ℝ) + (j : ℝ))) /
          ((m : ℝ) + C₀) ^ M_r := by
      simp_rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum]
      rw [← multiIndexTotal_apply]
    have hG_tot_ne : Real.Gamma (θ + (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG_sum_ne : Real.Gamma (θ + ((m + M_r : ℕ) : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hden_ne : (∏ j ∈ Finset.range M_r, (θ + (m : ℝ) + (j : ℝ))) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ by positivity).ne'
    have hmC_ne : ((m : ℝ) + C₀) ^ M_r ≠ 0 := by positivity
    rw [wfSliceMomentCoeff_def, hk_tot, hk_add]
    change ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        ((Real.Gamma (θ + (m : ℝ)) * Real.Gamma (θ + M_r) /
          (Real.Gamma θ * Real.Gamma (θ + ((m + M_r : ℕ) : ℝ)))) *
          ∏ i, Real.Gamma (α i) * Real.Gamma (α i + ((k i + r i : ℕ) : ℝ)) /
            (Real.Gamma (α i + (k i : ℝ)) * Real.Gamma (α i + (r i : ℝ)))) =
      wfSliceDualityConst α r *
        (((m : ℝ) + C₀) ^ M_r / ∏ j ∈ Finset.range M_r, (θ + (m : ℝ) + (j : ℝ))) *
        (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          ∏ i, ∏ j ∈ Finset.range (r i), ((α i + (k i : ℝ) + (j : ℝ)) / ((m : ℝ) + C₀)))
    rw [hprod_den]
    simp_rw [← hG_num, ← hG_den]
    have hprod_split : (∏ i : Fin K, Real.Gamma (α i) * Real.Gamma (α i + ((k i + r i : ℕ) : ℝ)) /
          (Real.Gamma (α i + (k i : ℝ)) * Real.Gamma (α i + (r i : ℝ)))) =
        (∏ i : Fin K, Real.Gamma (α i) / Real.Gamma (α i + (r i : ℝ))) *
          ∏ i : Fin K, Real.Gamma (α i + ((k i + r i : ℕ) : ℝ)) / Real.Gamma (α i + (k i : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hprod_split, wfSliceDualityConst]
    dsimp only [θ, M_r]
    field_simp [hG_tot_ne, hG_sum_ne, hmC_ne]
  simp_rw [hM_eq]
  rw [wfDualityFun_eq_sliceConst_mul_monom]
  simpa only [mul_one] using ((tendsto_const_nhds.mul hratio_lim).mul hP_lim)

end WFSliceMoments

end Papers.arxiv_2310_00599

end
