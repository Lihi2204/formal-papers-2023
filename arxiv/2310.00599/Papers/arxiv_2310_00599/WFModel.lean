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

public import Papers.arxiv_2310_00599.WFDuality
public import Papers.arxiv_2310_00599.WFSemigroupDuality
public import Papers.arxiv_2310_00599.RecursiveFiltering
public import Papers.arxiv_2310_00599.Smoothing
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic

import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Wright–Fisher Categorical and Multinomial Filtering, Smoothing, and Product Stability

Formalization of Wright–Fisher (WF) categorical and multinomial observation models, Dirichlet
conjugacy (Assumption 2), Dirichlet–Multinomial component marginals, product stability
(Assumption 4), unconditional finite-slice WF HMM recursive filtering and algorithm soundness,
concrete end-to-end instantiations on `wfTransitionDensity`, and unconditional WF marginal
smoothing under standard Lean axioms, from Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto,
and Matteo Ruggiero, *Approximate filtering via discrete dual processes* (`arXiv:2310.00599`,
Sections 3 and 5).

## Main declarations

* `wfCategoricalEmission`, `wfMultinomialEmission`: categorical and multinomial likelihoods on
  `wfSimplex K`, bridged to `categoricalMeasure` and `multinomialMeasure`.
* `wf_categorical_componentMarginal_eq`, `wf_categorical_componentMarginal_pos`,
  `wf_multinomial_componentMarginal_eq`, `wf_multinomial_componentMarginal_eq_dirichletMultinomial`,
  `wf_multinomial_componentMarginal_pos`: exact component marginals and strict positivity.
* `wf_categorical_isConjugateDualityFamily`, `wf_multinomial_isConjugateDualityFamily`:
  Assumption 2 (`IsConjugateDualityFamily`) for categorical and multinomial observations.
* `wfProductConst`, `wf_isDualityProductStable`: Assumption 4 (`IsDualityProductStable`).
* `wf_categorical_marginalLikelihood_pred_pos`, `wf_multinomial_marginalLikelihood_pred_pos`,
  `wf_categorical_hmmFilterDensity_eq_finite_dirichlet_mixture`,
  `wf_multinomial_hmmFilterDensity_eq_finite_dirichlet_mixture`,
  `wf_categorical_filteringAlg_sound`, `wf_multinomial_filteringAlg_sound`: unconditional WF HMM
  filtering and algorithm soundness for any dual-compatible signal kernel `P`, plus concrete
  specializations to `wfTransitionDensity α`.
* `wf_categorical_hmmSmoothDensity_eq_dirichlet_mixture`,
  `wf_multinomial_hmmSmoothDensity_eq_dirichlet_mixture`: unconditional WF marginal smoothing
  expansions instantiating Assumptions 1–4 jointly on `wfTransitionDensity α`.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Sections 3 and 5):
  - L527–533 (Assumption 4, `\label{hh_stab}` instantiated for WF): `wfProductConst`,
    `wf_isDualityProductStable`.
  - L548–581 (Proposition `\ref{prop: smoothing}` instantiated for WF):
    `wf_categorical_hmmSmoothDensity_eq_dirichlet_mixture`,
    `wf_multinomial_hmmSmoothDensity_eq_dirichlet_mixture`.
  - L890–896 (Dirichlet conjugacy and `\eqref{WF propagation}` filtering): `wfCategoricalEmission`,
    `wfMultinomialEmission`, component marginals, Assumption 2, and unconditional filtering and
    algorithm soundness.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_00599

/-! ### Categorical and Multinomial WF observation models and Bayesian conjugacy -/

section WFCategoricalAndMultinomial

/-- Categorical observation likelihood $f_x(j) = x_j$ on `wfSimplex K` (0 outside). -/
def wfCategoricalEmission {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (j : Fin K) : ℝ :=
  (wfSimplex K).indicator (fun z ↦ z j) x

/-- Definitional equality for `wfCategoricalEmission`. -/
lemma wfCategoricalEmission_def {K : ℕ} :
    wfCategoricalEmission (K := K) = fun x j ↦ (wfSimplex K).indicator (fun z ↦ z j) x := by rfl

/-- Pointwise evaluation of `wfCategoricalEmission`. -/
@[simp, grind =] lemma wfCategoricalEmission_apply {K : ℕ} (x : EuclideanSpace ℝ (Fin K))
    (j : Fin K) : wfCategoricalEmission x j = (wfSimplex K).indicator (fun z ↦ z j) x := by rfl

/-- Evaluation of `wfCategoricalEmission` on `wfSimplex K`. -/
lemma wfCategoricalEmission_of_mem {K : ℕ} {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (j : Fin K) : wfCategoricalEmission x j = x j := by
  rw [wfCategoricalEmission_apply, Set.indicator_of_mem hx]

/-- Outside `wfSimplex K`, `wfCategoricalEmission` vanishes. -/
lemma wfCategoricalEmission_of_notMem {K : ℕ} {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∉ wfSimplex K) (j : Fin K) : wfCategoricalEmission x j = 0 := by
  rw [wfCategoricalEmission_apply, Set.indicator_of_notMem hx]

/-- Nonnegativity of `wfCategoricalEmission`. -/
lemma wfCategoricalEmission_nonneg {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    0 ≤ wfCategoricalEmission x j := by
  by_cases hx : x ∈ wfSimplex K
  · rw [wfCategoricalEmission_of_mem hx]; exact (mem_wfSimplex_iff.mp hx).1 j
  · rw [wfCategoricalEmission_of_notMem hx]

/-- Upper bound `wfCategoricalEmission x j ≤ 1`. -/
lemma wfCategoricalEmission_le_one {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    wfCategoricalEmission x j ≤ 1 := by
  by_cases hx : x ∈ wfSimplex K
  · rw [wfCategoricalEmission_of_mem hx]; exact wfSimplex_coord_le_one hx j
  · rw [wfCategoricalEmission_of_notMem hx]; exact zero_le_one

/-- Measurability of $x \mapsto \mathrm{wfCategoricalEmission}\,x\,j$. -/
@[fun_prop] lemma measurable_wfCategoricalEmission {K : ℕ} (j : Fin K) :
    Measurable (fun x : EuclideanSpace ℝ (Fin K) ↦ wfCategoricalEmission x j) := by
  rw [wfCategoricalEmission_def]
  exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.indicator
    (measurableSet_wfSimplex K)

/-- Bridge from `wfCategoricalEmission` on `wfSimplex K` to `categoricalMeasure`. -/
theorem wfCategoricalEmission_eq_categoricalMeasure {K : ℕ} {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) (p : Convexity.StdSimplex ℝ≥0 (Fin K))
    (hp : ∀ i, (p.weights i : ℝ) = x i) (j : Fin K) :
    wfCategoricalEmission x j = (TauCeti.Probability.categoricalMeasure p).real {j} := by
  rw [wfCategoricalEmission_of_mem hx, TauCeti.Probability.categoricalMeasure_real_singleton, hp j]

/-- Multinomial observation likelihood
$f_x(\mathbf{y}) = \binom{|\mathbf{y}|}{y_1,\dots,y_K} \prod_{i=1}^K x_i^{y_i}$ on `wfSimplex K`. -/
def wfMultinomialEmission {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (y : MultiIndex K) : ℝ :=
  (wfSimplex K).indicator (fun z ↦ (Nat.multinomial Finset.univ y : ℝ) * ∏ i, z i ^ y i) x

/-- Definitional equality for `wfMultinomialEmission`. -/
lemma wfMultinomialEmission_def {K : ℕ} :
    wfMultinomialEmission (K := K) = fun x y ↦ (wfSimplex K).indicator
      (fun z ↦ (Nat.multinomial Finset.univ y : ℝ) * ∏ i, z i ^ y i) x := by rfl

/-- Pointwise evaluation of `wfMultinomialEmission`. -/
@[simp, grind =] lemma wfMultinomialEmission_apply {K : ℕ} (x : EuclideanSpace ℝ (Fin K))
    (y : MultiIndex K) : wfMultinomialEmission x y = (wfSimplex K).indicator
      (fun z ↦ (Nat.multinomial Finset.univ y : ℝ) * ∏ i, z i ^ y i) x := by rfl

/-- Evaluation of `wfMultinomialEmission` on `wfSimplex K`. -/
lemma wfMultinomialEmission_of_mem {K : ℕ} {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (y : MultiIndex K) :
    wfMultinomialEmission x y = (Nat.multinomial Finset.univ y : ℝ) * ∏ i, x i ^ y i := by
  rw [wfMultinomialEmission_apply, Set.indicator_of_mem hx]

/-- Outside `wfSimplex K`, `wfMultinomialEmission` vanishes. -/
lemma wfMultinomialEmission_of_notMem {K : ℕ} {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∉ wfSimplex K) (y : MultiIndex K) : wfMultinomialEmission x y = 0 := by
  rw [wfMultinomialEmission_apply, Set.indicator_of_notMem hx]

/-- Nonnegativity of `wfMultinomialEmission`. -/
lemma wfMultinomialEmission_nonneg {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (y : MultiIndex K) :
    0 ≤ wfMultinomialEmission x y := by
  by_cases hx : x ∈ wfSimplex K
  · rw [wfMultinomialEmission_of_mem hx]; exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg ((mem_wfSimplex_iff.mp hx).1 i) _)
  · rw [wfMultinomialEmission_of_notMem hx]

/-- Upper bound `wfMultinomialEmission x y ≤ 1`. -/
lemma wfMultinomialEmission_le_one {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (y : MultiIndex K) :
    wfMultinomialEmission x y ≤ 1 := by
  by_cases hx : x ∈ wfSimplex K
  · rw [wfMultinomialEmission_of_mem hx]
    have hy : y ∈ Finset.piAntidiag Finset.univ (multiIndexTotal y) :=
      Finset.mem_piAntidiag.mpr ⟨by simp [multiIndexTotal_apply], fun _ _ ↦ Finset.mem_univ _⟩
    have hsum : (∑ k ∈ Finset.piAntidiag Finset.univ (multiIndexTotal y),
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) = 1 := by
      rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x i) (multiIndexTotal y),
        (mem_wfSimplex_iff.mp hx).2, one_pow]
    rw [← hsum]; exact Finset.single_le_sum (f := fun k : MultiIndex K ↦
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg ((mem_wfSimplex_iff.mp hx).1 i) _)) hy
  · rw [wfMultinomialEmission_of_notMem hx]; exact zero_le_one

/-- Measurability of $x \mapsto \mathrm{wfMultinomialEmission}\,x\,\mathbf{y}$. -/
@[fun_prop] lemma measurable_wfMultinomialEmission {K : ℕ} (y : MultiIndex K) :
    Measurable (fun x : EuclideanSpace ℝ (Fin K) ↦ wfMultinomialEmission x y) := by
  rw [wfMultinomialEmission_def]
  exact (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.pow_const _)).indicator
    (measurableSet_wfSimplex K)

private lemma nat_multinomial_eq_div {K : ℕ} (y : MultiIndex K) :
    (Nat.multinomial Finset.univ y : ℝ) =
      ((multiIndexTotal y).factorial : ℝ) / ∏ i, ((y i).factorial : ℝ) := by
  have hprod : (∏ i, ((y i).factorial : ℝ)) ≠ 0 := by positivity
  apply (eq_div_iff hprod).mpr; rw [mul_comm, multiIndexTotal_apply]
  exact_mod_cast Nat.multinomial_spec Finset.univ y

/-- Bridge from `wfMultinomialEmission` on `wfSimplex K` to `multinomialMeasure`. -/
theorem wfMultinomialEmission_eq_multinomialMeasure {K : ℕ} {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) (p : Convexity.StdSimplex ℝ≥0 (Fin K))
    (hp : ∀ i, (p.weights i : ℝ) = x i) (y : MultiIndex K) : wfMultinomialEmission x y =
      (TauCeti.Probability.multinomialMeasure (multiIndexTotal y) p).real {y} := by
  rw [wfMultinomialEmission_of_mem hx, TauCeti.Probability.multinomialMeasure_real_singleton,
    ite_eq_left_iff.mpr fun h ↦ absurd (multiIndexTotal_apply y).symm h]
  simp_rw [hp, nat_multinomial_eq_div]

private lemma prod_pow_mul_wfDirichletDensity_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m y : MultiIndex K) (x : EuclideanSpace ℝ (Fin K)) :
    (∏ i, x i ^ y i) * wfDirichletDensity (fun i ↦ α i + m i) x =
      ((Real.Gamma ((∑ i, α i) + multiIndexTotal m) /
          Real.Gamma ((∑ i, α i) + multiIndexTotal m + multiIndexTotal y)) *
          ∏ i, (Real.Gamma (α i + m i + y i) / Real.Gamma (α i + m i))) *
        wfDirichletDensity (fun i ↦ α i + ((m + y) i : ℝ)) x := by
  by_cases hx : x ∈ wfOpenSimplex K
  · rw [wfDirichletDensity_of_mem_openSimplex _ hx, wfDirichletDensity_of_mem_openSimplex _ hx]
    have hx_pos := (mem_wfOpenSimplex_iff.mp hx).1
    have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
    have hs1 : (∑ i, (α i + (m i : ℝ))) = (∑ i, α i) + multiIndexTotal m := by
      rw [Finset.sum_add_distrib, multiIndexTotal_apply, Nat.cast_sum]
    have hs2 : (∑ i, (α i + ((m + y) i : ℝ))) =
        (∑ i, α i) + multiIndexTotal m + multiIndexTotal y := by
      simp_rw [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, multiIndexTotal_apply,
        Nat.cast_sum]; ring
    have hpow : (∏ i, x i ^ y i) * (∏ i, x i ^ (α i + (m i : ℝ) - 1)) =
        ∏ i, x i ^ (α i + ((m + y) i : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast (x i) (y i), ← Real.rpow_add (hx_pos i)]
      congr 1; simp [Pi.add_apply]; ring
    have hΓm : (∏ i, Real.Gamma (α i + (m i : ℝ))) ≠ 0 := (Finset.prod_pos fun i _ ↦
      Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
    have hΓmy : (∏ i, Real.Gamma (α i + ((m + y) i : ℝ))) ≠ 0 := (Finset.prod_pos fun i _ ↦
      Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
    have hΓs : Real.Gamma ((∑ i, α i) + multiIndexTotal m + multiIndexTotal y) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓp : (∏ i, Real.Gamma (α i + (m i : ℝ) + (y i : ℝ))) =
        ∏ i, Real.Gamma (α i + ((m + y) i : ℝ)) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [Pi.add_apply, add_assoc]
    rw [hs1, hs2, Finset.prod_div_distrib, hΓp, mul_left_comm, hpow,
      ← mul_assoc _ _ (∏ i, x i ^ (α i + ((m + y) i : ℝ) - 1))]
    congr 1; field_simp [hΓm, hΓmy, hΓs]
  · rw [wfDirichletDensity_of_notMem_openSimplex _ hx,
      wfDirichletDensity_of_notMem_openSimplex _ hx, mul_zero, mul_zero]

private lemma wf_categorical_mul_prior_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) (j : Fin K) (x : EuclideanSpace ℝ (Fin K)) :
    wfCategoricalEmission x j * (wfDualityFun α x m * wfDirichletDensity α x) =
      ((α j + (m j : ℝ)) / ((∑ i, α i) + multiIndexTotal m)) *
        (wfDualityFun α x (m + (Pi.single j 1 : MultiIndex K)) * wfDirichletDensity α x) := by
  rw [wfDualityFun_mul_prior_eq hα m x, wfDualityFun_mul_prior_eq hα _ x]
  by_cases hx : x ∈ wfOpenSimplex K
  · rw [wfCategoricalEmission_of_mem (wfOpenSimplex_subset_wfSimplex K hx)]
    have hβ : ∀ i, 0 < α i + (m i : ℝ) := fun i ↦
      add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
    have hsum : (∑ i, (α i + (m i : ℝ))) = (∑ i, α i) + multiIndexTotal m := by
      rw [Finset.sum_add_distrib, multiIndexTotal_apply, Nat.cast_sum]
    have hshift : (fun i ↦ α i + ((m + (Pi.single j 1 : MultiIndex K)) i : ℝ)) =
        (fun i ↦ α i + (m i : ℝ)) + Pi.single j 1 := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> simp [Pi.add_apply, *]; ring
    rw [hshift, ← mul_wfDirichletDensity_shift_eq hβ j x, hsum]
  · rw [wfDirichletDensity_of_notMem_openSimplex _ hx,
      wfDirichletDensity_of_notMem_openSimplex _ hx]; ring

/-- Exact categorical component marginal likelihood under a Dirichlet mixture component. -/
theorem wf_categorical_componentMarginal_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) (u : Unit) (j : Fin K) :
    componentMarginal (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m u j =
      (α j + (m j : ℝ)) / ((∑ i, α i) + multiIndexTotal m) := by
  rw [componentMarginal_apply]
  simp_rw [wf_categorical_mul_prior_eq hα m j, wfDualityFun_mul_prior_eq hα]
  rw [integral_const_mul, integral_wfDirichletDensity
    (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)), mul_one]

/-- Strict positivity of every Wright–Fisher categorical component marginal. -/
theorem wf_categorical_componentMarginal_pos {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) (u : Unit) (j : Fin K) :
    0 < componentMarginal (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m u j := by
  rw [wf_categorical_componentMarginal_eq hα m u j]
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  exact div_pos (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _)) (by positivity)

private lemma wf_multinomial_mul_prior_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m y : MultiIndex K) (x : EuclideanSpace ℝ (Fin K)) :
    wfMultinomialEmission x y * (wfDualityFun α x m * wfDirichletDensity α x) =
      ((Nat.multinomial Finset.univ y : ℝ) *
        (Real.Gamma ((∑ i, α i) + multiIndexTotal m) /
          Real.Gamma ((∑ i, α i) + multiIndexTotal m + multiIndexTotal y)) *
        ∏ i, (Real.Gamma (α i + m i + y i) / Real.Gamma (α i + m i))) *
        (wfDualityFun α x (m + y) * wfDirichletDensity α x) := by
  rw [wfDualityFun_mul_prior_eq hα m x, wfDualityFun_mul_prior_eq hα (m + y) x]
  by_cases hx : x ∈ wfOpenSimplex K
  · rw [wfMultinomialEmission_of_mem (wfOpenSimplex_subset_wfSimplex K hx), mul_assoc,
      prod_pow_mul_wfDirichletDensity_eq hα m y x]; ring
  · rw [wfDirichletDensity_of_notMem_openSimplex _ hx,
      wfDirichletDensity_of_notMem_openSimplex _ hx]; ring

/-- Exact Dirichlet–Multinomial closed form for the WF multinomial component marginal. -/
theorem wf_multinomial_componentMarginal_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) (u : Unit) (y : MultiIndex K) :
    componentMarginal (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m u y =
      (Nat.multinomial Finset.univ y : ℝ) *
        (Real.Gamma ((∑ i, α i) + multiIndexTotal m) /
          Real.Gamma ((∑ i, α i) + multiIndexTotal m + multiIndexTotal y)) *
        ∏ i, (Real.Gamma (α i + m i + y i) / Real.Gamma (α i + m i)) := by
  rw [componentMarginal_apply]
  simp_rw [wf_multinomial_mul_prior_eq hα m y, wfDualityFun_mul_prior_eq hα]
  rw [integral_const_mul, integral_wfDirichletDensity
    (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)), mul_one]

/-- Bridge identifying the WF multinomial component marginal with `dirichletMultinomialMeasure`. -/
theorem wf_multinomial_componentMarginal_eq_dirichletMultinomial {K : ℕ} [NeZero K]
    {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) (m : MultiIndex K) (u : Unit) (y : MultiIndex K) :
    componentMarginal (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m u y =
      (TauCeti.Probability.dirichletMultinomialMeasure
        (multiIndexTotal y) (fun i ↦ α i + m i)).real {y} := by
  have : Nonempty (Fin K) := ⟨wfLastIdx K⟩
  have hβ : ∀ i, 0 < α i + (m i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
  rw [wf_multinomial_componentMarginal_eq hα m u y,
    TauCeti.Probability.dirichletMultinomialMeasure_real_singleton hβ,
    ite_eq_left_iff.mpr fun h ↦ absurd (multiIndexTotal_apply y).symm h]
  have hs1 : (∑ i, (α i + (m i : ℝ))) = (∑ i, α i) + multiIndexTotal m := by
    rw [Finset.sum_add_distrib, multiIndexTotal_apply, Nat.cast_sum]
  rw [nat_multinomial_eq_div, hs1]; ring

/-- Strict positivity of every Wright–Fisher multinomial component marginal. -/
theorem wf_multinomial_componentMarginal_pos {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) (u : Unit) (y : MultiIndex K) :
    0 < componentMarginal (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m u y := by
  rw [wf_multinomial_componentMarginal_eq hα m u y]
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have hmn : 0 < (Nat.multinomial Finset.univ y : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ y)
  have hΓ1 := Real.Gamma_pos_of_pos (by positivity : 0 < (∑ i, α i) + multiIndexTotal m)
  have hΓ2 := Real.Gamma_pos_of_pos
    (by positivity : 0 < (∑ i, α i) + multiIndexTotal m + multiIndexTotal y)
  exact mul_pos (mul_pos hmn (div_pos hΓ1 hΓ2)) (Finset.prod_pos fun i _ ↦ div_pos
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hα i)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))))

private lemma wf_isConjugateDualityFamily_mk {K : ℕ} [NeZero K] {Y : Type*} {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {f : EuclideanSpace ℝ (Fin K) → Y → ℝ}
    {tMap : Y → MultiIndex K → MultiIndex K}
    (hf_nn : ∀ x y, 0 ≤ f x y) (hf_meas : ∀ y, Measurable fun x ↦ f x y)
    (hf_int : ∀ y m, Integrable (fun x ↦ f x y * (wfDualityFun α x m * wfDirichletDensity α x))
      (wfBaseMeasure K))
    (hf_conj : ∀ y m x, f x y * (wfDualityFun α x m * wfDirichletDensity α x) =
      (∫ x', f x' y * (wfDualityFun α x' m * wfDirichletDensity α x') ∂wfBaseMeasure K) *
        (wfDualityFun α x (tMap y m) * wfDirichletDensity α x)) :
    IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K) tMap (fun _ u ↦ u) where
  measurable_h n _ := measurable_wfDualityFun α n; nonneg_h _ hx n _ := wfDualityFun_nonneg hα hx n
  bounded_h n _ := ⟨_, fun _ hx ↦ wfDualityFun_le hα hx n⟩
  exists_origin_eq_one := ⟨(), fun x _ ↦ wfDualityFun_origin hα x⟩
  integral_g n _ := by
    simp_rw [wfDualityFun_mul_prior_eq hα n]
    exact integral_wfDirichletDensity fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
  nonneg_f x _ y := hf_nn x y; measurable_f y := hf_meas y
  integrable_f_mul_g y m _ := hf_int y m; conjugate y m _ x _ := hf_conj y m x

/-- Bayesian conjugacy (`IsConjugateDualityFamily`) for WF diffusion and categorical
observations. -/
theorem wf_categorical_isConjugateDualityFamily {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) :
    IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α)
      wfCategoricalEmission (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) :=
  wf_isConjugateDualityFamily_mk hα wfCategoricalEmission_nonneg measurable_wfCategoricalEmission
    (fun j m ↦ by
      simp_rw [wf_categorical_mul_prior_eq hα m j, wfDualityFun_mul_prior_eq hα]
      exact (integrable_wfDirichletDensity fun i ↦
        add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _)
    (fun j m x ↦ by
      have hcm := wf_categorical_componentMarginal_eq hα m () j
      rw [componentMarginal_apply] at hcm; rw [wf_categorical_mul_prior_eq hα m j x, hcm])

/-- Bayesian conjugacy (`IsConjugateDualityFamily`) for WF diffusion and multinomial
observations. -/
theorem wf_multinomial_isConjugateDualityFamily {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) :
    IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α)
      wfMultinomialEmission (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K)
      (fun y m ↦ m + y) (fun _ u ↦ u) :=
  wf_isConjugateDualityFamily_mk hα wfMultinomialEmission_nonneg measurable_wfMultinomialEmission
    (fun y m ↦ by
      simp_rw [wf_multinomial_mul_prior_eq hα m y, wfDualityFun_mul_prior_eq hα]
      exact (integrable_wfDirichletDensity fun i ↦
        add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _)
    (fun y m x ↦ by
      have hcm := wf_multinomial_componentMarginal_eq hα m () y
      rw [componentMarginal_apply] at hcm; rw [wf_multinomial_mul_prior_eq hα m y x, hcm])

end WFCategoricalAndMultinomial

/-! ### Multiplicative product stability of Wright–Fisher duality functions -/

section WFProductStability

/-- Multiplicative closure factor $C_{\mathbf{m}, \mathbf{m}'}$ for WF duality products. -/
def wfProductConst {K : ℕ} (α : Fin K → ℝ) (m m' : MultiIndex K) : ℝ :=
  ((Real.Gamma ((∑ i, α i) + multiIndexTotal m) *
      Real.Gamma ((∑ i, α i) + multiIndexTotal m')) /
    (Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal (m + m')))) *
    ∏ i, ((Real.Gamma (α i) * Real.Gamma (α i + ((m + m') i : ℝ))) /
      (Real.Gamma (α i + m i) * Real.Gamma (α i + m' i)))

/-- Definitional equality for `wfProductConst`. -/
lemma wfProductConst_def {K : ℕ} (α : Fin K → ℝ) : wfProductConst α = fun m m' ↦
    ((Real.Gamma ((∑ i, α i) + multiIndexTotal m) *
        Real.Gamma ((∑ i, α i) + multiIndexTotal m')) /
      (Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal (m + m')))) *
      ∏ i, ((Real.Gamma (α i) * Real.Gamma (α i + ((m + m') i : ℝ))) /
        (Real.Gamma (α i + m i) * Real.Gamma (α i + m' i))) := by rfl

/-- Pointwise evaluation of `wfProductConst`. -/
@[simp, grind =] lemma wfProductConst_apply {K : ℕ} (α : Fin K → ℝ) (m m' : MultiIndex K) :
    wfProductConst α m m' = ((Real.Gamma ((∑ i, α i) + multiIndexTotal m) *
          Real.Gamma ((∑ i, α i) + multiIndexTotal m')) /
        (Real.Gamma (∑ i, α i) * Real.Gamma ((∑ i, α i) + multiIndexTotal (m + m')))) *
        ∏ i, ((Real.Gamma (α i) * Real.Gamma (α i + ((m + m') i : ℝ))) /
          (Real.Gamma (α i + m i) * Real.Gamma (α i + m' i))) := by rfl

/-- Multiplicative product stability (`IsDualityProductStable`) for `wfDualityFun`. -/
theorem wf_isDualityProductStable {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) :
    IsDualityProductStable (wfSimplex K)
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (· + ·) (fun _ _ ↦ ())
      (fun m m' _ _ ↦ wfProductConst α m m') where
  nonneg_C m m' _ _ := by
    have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
    have hpos : ∀ (i : Fin K) (k : MultiIndex K), 0 ≤ Real.Gamma (α i + k i) := fun i k ↦
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).le
    rw [wfProductConst_apply]
    refine mul_nonneg (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le)
      (mul_nonneg (Real.Gamma_pos_of_pos hsum).le (Real.Gamma_pos_of_pos (by positivity)).le))
      (Finset.prod_nonneg fun i _ ↦ div_nonneg
        (mul_nonneg (Real.Gamma_pos_of_pos (hα i)).le (hpos i (m + m')))
        (mul_nonneg (hpos i m) (hpos i m')))
  prod_eq x _ m m' _ _ := by
    have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
    have hΓs : Real.Gamma (∑ i, α i) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
    have hΓsm : Real.Gamma ((∑ i, α i) + multiIndexTotal (m + m')) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓk : ∀ (i : Fin K) (k : MultiIndex K), Real.Gamma (α i + k i) ≠ 0 := fun i k ↦
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
    have hΓi : ∀ i, Real.Gamma (α i) ≠ 0 := fun i ↦ (Real.Gamma_pos_of_pos (hα i)).ne'
    rw [wfDualityFun_apply, wfDualityFun_apply, wfDualityFun_apply, wfProductConst_apply]
    have hprod_eq : (∏ i, (Real.Gamma (α i) / Real.Gamma (α i + m i)) * x i ^ m i) *
        (∏ i, (Real.Gamma (α i) / Real.Gamma (α i + m' i)) * x i ^ m' i) =
        (∏ i, (Real.Gamma (α i) * Real.Gamma (α i + ((m + m') i : ℝ))) /
          (Real.Gamma (α i + m i) * Real.Gamma (α i + m' i))) *
        ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + ((m + m') i : ℝ))) * x i ^ (m + m') i := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxp : x i ^ m i * x i ^ m' i = x i ^ (m + m') i := by simp [Pi.add_apply, pow_add]
      have h1 := hΓk i m; have h2 := hΓk i m'; have h3 := hΓk i (m + m'); have h4 := hΓi i
      rw [mul_mul_mul_comm, hxp, ← mul_assoc]; congr 1; field_simp
    rw [mul_mul_mul_comm, hprod_eq, ← mul_assoc, ← mul_assoc]; congr 1; field_simp [hΓs, hΓsm]

end WFProductStability

/-! ### Unconditional Wright–Fisher HMM recursive filtering, algorithm soundness, and smoothing -/

section WFFilteringAndSoundness

private lemma wf_marginalLikelihood_dualityMixture_pos {K : ℕ} [NeZero K] {Y : Type*}
    {α : Fin K → ℝ} {P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ}
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    {f : EuclideanSpace ℝ (Fin K) → Y → ℝ} {tMap : Y → MultiIndex K → MultiIndex K}
    (h2 : IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K) tMap (fun _ u ↦ u))
    (hf_nn : ∀ x y₀, 0 ≤ f x y₀) (hf_le : ∀ x y₀, f x y₀ ≤ 1)
    (hcm_pos : ∀ m y₀, 0 < componentMarginal (wfBaseMeasure K) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m () y₀)
    {w : MultiIndex K → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (hw_one : ∑' m, w m = 1)
    (y₀ : Y) : 0 < marginalLikelihood (wfBaseMeasure K) f
      (dualityMixture (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) w ())
      y₀ := by
  let h : EuclideanSpace ℝ (Fin K) → MultiIndex K → Unit → ℝ := fun x n _ ↦ wfDualityFun α x n
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : MultiIndex K, 0 < w m₀ := by
    by_contra hnone; push Not at hnone
    have hz : ∀ m, w m = 0 := fun m ↦ le_antisymm (hnone m) (hw_nn m); simp [hz] at hw_one
  let mix := dualityMixture h (wfDirichletDensity α) w ()
  have hmix_int : Integrable mix (wfBaseMeasure K) :=
    integrable_dualityMixture h1 h2 hw_nn hw_sum ()
  have hprod_int : Integrable (fun x ↦ f x y₀ * mix x) (wfBaseMeasure K) := by
    refine hmix_int.mono' ((h2.measurable_f y₀).aestronglyMeasurable.mul
      hmix_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmix_nn : 0 ≤ mix x := dualityMixture_nonneg h1 h2 hw_nn () x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x y₀), abs_of_nonneg hmix_nn]
    exact mul_le_of_le_one_left hmix_nn (hf_le x y₀)
  have hae_le : ∀ᵐ x ∂wfBaseMeasure K,
      w m₀ * (f x y₀ * (h x m₀ () * wfDirichletDensity α x)) ≤ f x y₀ * mix x := by
    filter_upwards [ae_summable_dualityMixture h1 h2 hw_nn hw_sum ()] with x hx
    have hle_mix : w m₀ * (h x m₀ () * wfDirichletDensity α x) ≤ mix x := by
      dsimp [mix]; rw [dualityMixture_apply, ← dualityFamilyDensity_apply (h := h)]
      exact hx.le_tsum m₀ fun m _ ↦
        mul_nonneg (hw_nn m) (dualityFamilyDensity_nonneg h1 h2 x m ())
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hle_mix (hf_nn x y₀)
  have hint_le := integral_mono_ae ((h2.integrable_f_mul_g y₀ m₀ ()).const_mul (w m₀))
    hprod_int hae_le
  rw [integral_const_mul, ← componentMarginal_apply (h := h), ← marginalLikelihood_apply] at hint_le
  exact lt_of_lt_of_le (mul_pos hm₀ (hcm_pos m₀ y₀)) hint_le

private lemma wf_marginalLikelihood_pred_pos_gen {K : ℕ} [NeZero K] {Y : Type*} {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {f : EuclideanSpace ℝ (Fin K) → Y → ℝ} {tMap : Y → MultiIndex K → MultiIndex K}
    (h2 : IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K) tMap (fun _ u ↦ u))
    (hf_nn : ∀ x y₀, 0 ≤ f x y₀) (hf_le : ∀ x y₀, f x y₀ ≤ 1)
    (hcm_pos : ∀ m y₀, 0 < componentMarginal (wfBaseMeasure K) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) m () y₀)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (k : ℕ) :
    0 < marginalLikelihood (wfBaseMeasure K) f
      (hmmPredDensity (wfBaseMeasure K) P f Δ (wfDirichletDensity α) y k) (y k) := by
  refine Nat.strong_induction_on k fun j ih ↦ ?_; rcases j with _ | i
  · rw [hmmPredDensity_zero]
    let h : EuclideanSpace ℝ (Fin K) → MultiIndex K → Unit → ℝ := fun x n _ ↦ wfDualityFun α x n
    have heq : wfDirichletDensity α = fun x ↦
        h x (multiIndexOrigin K) () * wfDirichletDensity α x := by
      ext x; dsimp [h]; rw [wfDualityFun_origin hα x, one_mul]
    rw [heq, marginalLikelihood_apply, ← componentMarginal_apply (h := h)]
    exact hcm_pos (multiIndexOrigin K) (y 0)
  · have hθ₀ : ∀ x ∈ wfSimplex K, wfDualityFun α x (multiIndexOrigin K) = 1 :=
      fun x _ ↦ wfDualityFun_origin hα x
    obtain ⟨_, _, _, _, hwF_nn, hwF_sum, hwF_one, hF_eq⟩ := hmmFilterDensity_eq_dualityMixture h1
      h2 h3 hΔ hθ₀ y i (fun l hl ↦ ih l (Nat.lt_succ_of_le hl))
    obtain ⟨hwP_nn, hwP_sum, hwP_one, hP_eq, _⟩ := cor_recursive_filtering h1 h2 h3 hΔ
      (wfDirichletDensity α) () y i hwF_nn hwF_sum hwF_one (Filter.Eventually.of_forall hF_eq)
    rw [funext hP_eq]; exact wf_marginalLikelihood_dualityMixture_pos h1 h2 hf_nn hf_le hcm_pos
      hwP_nn hwP_sum hwP_one (y (i + 1))

/-- Unconditional strict positivity of every predictive marginal likelihood in the WF categorical
HMM. -/
theorem wf_categorical_marginalLikelihood_pred_pos {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Fin K) (k : ℕ) :
    0 < marginalLikelihood (wfBaseMeasure K) wfCategoricalEmission
      (hmmPredDensity (wfBaseMeasure K) P wfCategoricalEmission Δ (wfDirichletDensity α) y k)
      (y k) :=
  wf_marginalLikelihood_pred_pos_gen hα P h1 h3 (wf_categorical_isConjugateDualityFamily hα)
    wfCategoricalEmission_nonneg wfCategoricalEmission_le_one
    (fun m j ↦ wf_categorical_componentMarginal_pos hα m () j) hΔ y k

/-- Unconditional strict positivity of every predictive marginal likelihood in the WF multinomial
HMM. -/
theorem wf_multinomial_marginalLikelihood_pred_pos {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → MultiIndex K) (k : ℕ) :
    0 < marginalLikelihood (wfBaseMeasure K) wfMultinomialEmission
      (hmmPredDensity (wfBaseMeasure K) P wfMultinomialEmission Δ (wfDirichletDensity α) y k)
      (y k) :=
  wf_marginalLikelihood_pred_pos_gen hα P h1 h3 (wf_multinomial_isConjugateDualityFamily hα)
    wfMultinomialEmission_nonneg wfMultinomialEmission_le_one
    (fun m y₀ ↦ wf_multinomial_componentMarginal_pos hα m () y₀) hΔ y k

private lemma wf_forwardWeights_support_gen {K : ℕ} [NeZero K] {Y : Type*}
    (α : Fin K → ℝ) (f : EuclideanSpace ℝ (Fin K) → Y → ℝ)
    (tMap : Y → MultiIndex K → MultiIndex K) (step : Y → MultiIndex K)
    (htMap : ∀ y₀ : Y, tMap y₀ = fun m ↦ m + step y₀) (Δ : ℝ) (y : ℕ → Y) (i : ℕ)
    {m : MultiIndex K} (hm : m ∉ Finset.piAntidiag Finset.univ
      (∑ r ∈ Finset.range (i + 1), multiIndexTotal (step (y r)))) :
    forwardWeights (wfBaseMeasure K) f (fun x n (_ : Unit) ↦ wfDualityFun α x n)
      (wfDirichletDensity α) (multiIndexOrigin K) tMap (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i m = 0 := by
  have hpush : ∀ (d : MultiIndex K) (y₀ : Y), tMap y₀ = (fun m ↦ m + d) →
      ∀ (w : MultiIndex K → ℝ) (N : ℕ),
      (∀ m, multiIndexTotal m ≠ N → w m = 0) → ∀ m, multiIndexTotal m ≠ N + multiIndexTotal d →
      pushedUpdateWeights (wfBaseMeasure K) f (fun x n (_ : Unit) ↦ wfDualityFun α x n)
        (wfDirichletDensity α) tMap y₀ () w m = 0 := fun d y₀ htd w N hw m hm ↦ by
    rw [pushedUpdateWeights_apply]
    have hnum : (∑' n : MultiIndex K, (tMap y₀ ⁻¹' {m}).indicator
        (fun k ↦ w k * componentMarginal (wfBaseMeasure K) f
          (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) k () y₀) n) = 0 := by
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      by_cases hn : n ∈ (tMap y₀ ⁻¹' {m})
      · have hnm : n + d = m := by simpa [Set.mem_preimage, Set.mem_singleton_iff, htd] using hn
        have htot_n : multiIndexTotal n ≠ N := fun hN ↦ hm <| by
          rw [← hnm, multiIndexTotal_apply]; simp only [Pi.add_apply, Finset.sum_add_distrib]
          rw [← multiIndexTotal_apply, ← multiIndexTotal_apply, hN]
        rw [Set.indicator_of_mem hn, hw n htot_n, zero_mul]
      · exact Set.indicator_of_notMem hn _
    rw [hnum, zero_div]
  have hslice : ∀ s : ℕ, ∀ k : MultiIndex K,
      multiIndexTotal k ≠ ∑ r ∈ Finset.range (s + 1), multiIndexTotal (step (y r)) →
      forwardWeights (wfBaseMeasure K) f (fun x n (_ : Unit) ↦ wfDualityFun α x n)
        (wfDirichletDensity α) (multiIndexOrigin K) tMap (fun _ u ↦ u) (fun _ u ↦ u)
        (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y s k = 0 := by
    intro s; induction s with
    | zero =>
      intro k hk; rw [forwardWeights_apply, forwardPredWeights_zero]
      exact hpush (step (y 0)) (y 0) (htMap (y 0)) _ 0 (fun n hn ↦ Set.indicator_of_notMem
        (fun h ↦ hn (by rw [Set.mem_singleton_iff.mp h, multiIndexTotal_origin])) _) k
        (by simpa using hk)
    | succ s ih =>
      intro k hk; rw [forwardWeights_apply, forwardPredWeights_succ]
      refine hpush (step (y (s + 1))) (y (s + 1)) (htMap (y (s + 1))) _
        (∑ r ∈ Finset.range (s + 1), multiIndexTotal (step (y r))) (fun n hn ↦ ?_) k
        (by simpa [Finset.sum_range_succ] using hk)
      rw [propWeights_apply]; refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      by_cases hm' : multiIndexTotal m = ∑ r ∈ Finset.range (s + 1), multiIndexTotal (step (y r))
      · rw [moranTransitionProb_eq_zero_of_total_ne α Δ (by omega), mul_zero]
      · rw [ih m hm', zero_mul]
  exact hslice i m fun htot ↦ hm (Finset.mem_piAntidiag.mpr
    ⟨by simpa [multiIndexTotal_apply] using htot, fun _ _ ↦ Finset.mem_univ _⟩)

/-- At step `i`, WF categorical filtering weights vanish outside `Finset.piAntidiag Finset.univ
(i + 1)`. -/
theorem wf_categorical_forwardWeights_support {K : ℕ} [NeZero K] (α : Fin K → ℝ) (Δ : ℝ)
    (y : ℕ → Fin K) (i : ℕ) {m : MultiIndex K}
    (hm : m ∉ Finset.piAntidiag Finset.univ (i + 1)) :
    forwardWeights (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i m = 0 := by
  have hsum : (∑ r ∈ Finset.range (i + 1), multiIndexTotal (Pi.single (y r) 1 : MultiIndex K)) =
      i + 1 := by simp [multiIndexTotal_apply, Pi.single_apply]
  rw [← hsum] at hm; exact wf_forwardWeights_support_gen α wfCategoricalEmission
    (fun j m ↦ m + Pi.single j 1) (fun j ↦ Pi.single j 1) (fun _ ↦ rfl) Δ y i hm

/-- At step `i`, WF multinomial filtering weights vanish outside the finite slice of cumulative
sample size `∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r)`. -/
theorem wf_multinomial_forwardWeights_support {K : ℕ} [NeZero K] (α : Fin K → ℝ) (Δ : ℝ)
    (y : ℕ → MultiIndex K) (i : ℕ) {m : MultiIndex K}
    (hm : m ∉ Finset.piAntidiag Finset.univ (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r))) :
    forwardWeights (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i m = 0 :=
  wf_forwardWeights_support_gen α wfMultinomialEmission (fun y₀ m ↦ m + y₀) (fun y₀ ↦ y₀)
    (fun _ ↦ rfl) Δ y i hm

private lemma wf_hmmFilterDensity_eq_finite_dirichlet_mixture_gen {K : ℕ} [NeZero K] {Y : Type*}
    {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {f : EuclideanSpace ℝ (Fin K) → Y → ℝ} {tMap : Y → MultiIndex K → MultiIndex K}
    (h2 : IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K) tMap (fun _ u ↦ u))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood (wfBaseMeasure K) f
      (hmmPredDensity (wfBaseMeasure K) P f Δ (wfDirichletDensity α) y k) (y k))
    (slice : Finset (MultiIndex K))
    (hsupp : ∀ m ∉ slice, forwardWeights (wfBaseMeasure K) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      tMap (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i m = 0) :
    let wPred := forwardPredWeights (wfBaseMeasure K) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      tMap (fun _ u ↦ u) (fun _ u ↦ u) (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      tMap (fun _ u ↦ u) (fun _ u ↦ u) (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x, hmmPredDensity (wfBaseMeasure K) P f Δ (wfDirichletDensity α) y i x =
      ∑' m : MultiIndex K, wPred m * wfDirichletDensity (fun j ↦ α j + m j) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) P f Δ (wfDirichletDensity α) y i x =
      ∑ m ∈ slice, wFilt m * wfDirichletDensity (fun j ↦ α j + m j) x := by
  dsimp only
  have hθ₀ : ∀ x ∈ wfSimplex K, wfDualityFun α x (multiIndexOrigin K) = 1 :=
    fun x _ ↦ wfDualityFun_origin hα x
  obtain ⟨hwP_nn, hwP_sum, hwP_one, hP_eq, hwF_nn, hwF_sum, hwF_one, hF_eq⟩ :=
    hmmFilterDensity_eq_dualityMixture h1 h2 h3 hΔ hθ₀ y i hmarg
  refine ⟨hwP_nn, hwP_sum, hwP_one, fun x ↦ ?_, hwF_nn, hwF_sum, hwF_one, fun x ↦ ?_⟩
  · rw [hP_eq x, dualityMixture_apply]; exact tsum_congr fun m ↦ congrArg (_ * ·) <| by
      rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα]
  · rw [hF_eq x, dualityMixture_eq_sum_of_support _ _ hsupp]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (_ * ·) <| by
      rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα]

private lemma wf_filteringAlg_sound_gen {K : ℕ} [NeZero K] {Y : Type*} {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {f : EuclideanSpace ℝ (Fin K) → Y → ℝ} {tMap : Y → MultiIndex K → MultiIndex K}
    (h2 : IsConjugateDualityFamily (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (multiIndexOrigin K) tMap (fun _ u ↦ u))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood (wfBaseMeasure K) f
      (hmmPredDensity (wfBaseMeasure K) P f Δ (wfDirichletDensity α) y k) (y k))
    (slice : Finset (MultiIndex K))
    (hsupp : ∀ m ∉ slice, forwardWeights (wfBaseMeasure K) f
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      tMap (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i m = 0) :
    let h := fun x n (_ : Unit) ↦ wfDualityFun α x n
    let pDual := fun t (_ : Unit) m n ↦ moranTransitionProb α t m n
    let st := filteringAlg (wfBaseMeasure K) f h (wfDirichletDensity α)
      (multiIndexOrigin K) tMap (fun _ u ↦ u) (fun _ u ↦ u) pDual Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) f h (wfDirichletDensity α)
      (multiIndexOrigin K) tMap (fun _ u ↦ u) (fun _ u ↦ u) pDual Δ () y i
    st.weights = wFilt ∧ st.support = activeSupport wFilt ∧ (∀ m ∈ st.support, m ∈ slice) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) P f Δ (wfDirichletDensity α) y i x =
      ∑' m : st.support, st.weights m * wfDirichletDensity (fun j ↦ α j + m.1 j) x := by
  dsimp only
  have hθ₀ : ∀ x ∈ wfSimplex K, wfDualityFun α x (multiIndexOrigin K) = 1 :=
    fun x _ ↦ wfDualityFun_origin hα x
  obtain ⟨_, hweights, hsupp_eq, hdens⟩ := filteringAlg_sound h1 h2 h3 hΔ hθ₀ y i hmarg
  refine ⟨hweights, hsupp_eq, fun m hm ↦ ?_, fun x ↦ ?_⟩
  · rw [hsupp_eq, mem_activeSupport_iff] at hm; by_contra hnot
    rw [hsupp m hnot] at hm; exact lt_irrefl 0 hm
  · rw [hdens x]; exact tsum_congr fun m ↦ congrArg (_ * ·) <| by
      rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα]

/-- **Unconditional Wright–Fisher Categorical Exact Finite Dirichlet-Mixture Filtering**. -/
theorem wf_categorical_hmmFilterDensity_eq_finite_dirichlet_mixture {K : ℕ} [NeZero K]
    {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Fin K) (i : ℕ) :
    let wPred := forwardPredWeights (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x, hmmPredDensity (wfBaseMeasure K) P wfCategoricalEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : MultiIndex K, wPred m * wfDirichletDensity (fun j ↦ α j + m j) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) P wfCategoricalEmission Δ
        (wfDirichletDensity α) y i x =
      ∑ m ∈ Finset.piAntidiag Finset.univ (i + 1),
        wFilt m * wfDirichletDensity (fun j ↦ α j + m j) x :=
  wf_hmmFilterDensity_eq_finite_dirichlet_mixture_gen hα P h1 h3
    (wf_categorical_isConjugateDualityFamily hα) hΔ y i
    (fun k _ ↦ wf_categorical_marginalLikelihood_pred_pos hα P h1 h3 hΔ y k)
    (Finset.piAntidiag Finset.univ (i + 1))
    (fun _ hm ↦ wf_categorical_forwardWeights_support α Δ y i hm)

/-- **Unconditional Wright–Fisher Multinomial Exact Finite Dirichlet-Mixture Filtering**. -/
theorem wf_multinomial_hmmFilterDensity_eq_finite_dirichlet_mixture {K : ℕ} [NeZero K]
    {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → MultiIndex K) (i : ℕ) :
    let wPred := forwardPredWeights (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x, hmmPredDensity (wfBaseMeasure K) P wfMultinomialEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : MultiIndex K, wPred m * wfDirichletDensity (fun j ↦ α j + m j) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) P wfMultinomialEmission Δ
        (wfDirichletDensity α) y i x =
      ∑ m ∈ Finset.piAntidiag Finset.univ (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r)),
        wFilt m * wfDirichletDensity (fun j ↦ α j + m j) x :=
  wf_hmmFilterDensity_eq_finite_dirichlet_mixture_gen hα P h1 h3
    (wf_multinomial_isConjugateDualityFamily hα) hΔ y i
    (fun k _ ↦ wf_multinomial_marginalLikelihood_pred_pos hα P h1 h3 hΔ y k)
    (Finset.piAntidiag Finset.univ (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r)))
    (fun _ hm ↦ wf_multinomial_forwardWeights_support α Δ y i hm)

/-- **Unconditional Soundness of the WF Categorical Active-Support Filtering Algorithm**. -/
theorem wf_categorical_filteringAlg_sound {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Fin K) (i : ℕ) :
    let h := fun x n (_ : Unit) ↦ wfDualityFun α x n
    let pDual := fun t (_ : Unit) m n ↦ moranTransitionProb α t m n
    let st := filteringAlg (wfBaseMeasure K) wfCategoricalEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      pDual Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfCategoricalEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      pDual Δ () y i
    st.weights = wFilt ∧ st.support = activeSupport wFilt ∧
    (∀ m ∈ st.support, m ∈ Finset.piAntidiag Finset.univ (i + 1)) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) P wfCategoricalEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : st.support, st.weights m * wfDirichletDensity (fun j ↦ α j + m.1 j) x :=
  wf_filteringAlg_sound_gen hα P h1 h3 (wf_categorical_isConjugateDualityFamily hα) hΔ y i
    (fun k _ ↦ wf_categorical_marginalLikelihood_pred_pos hα P h1 h3 hΔ y k)
    (Finset.piAntidiag Finset.univ (i + 1))
    (fun _ hm ↦ wf_categorical_forwardWeights_support α Δ y i hm)

/-- **Unconditional Soundness of the WF Multinomial Active-Support Filtering Algorithm**. -/
theorem wf_multinomial_filteringAlg_sound {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (P : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → ℝ)
    (h1 : IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K) (wfDirichletDensity α) P)
    (h3 : IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) P
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n))
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → MultiIndex K) (i : ℕ) :
    let h := fun x n (_ : Unit) ↦ wfDualityFun α x n
    let pDual := fun t (_ : Unit) m n ↦ moranTransitionProb α t m n
    let st := filteringAlg (wfBaseMeasure K) wfMultinomialEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u) pDual Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfMultinomialEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u) pDual Δ () y i
    st.weights = wFilt ∧ st.support = activeSupport wFilt ∧
    (∀ m ∈ st.support, m ∈ Finset.piAntidiag Finset.univ
      (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r))) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) P wfMultinomialEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : st.support, st.weights m * wfDirichletDensity (fun j ↦ α j + m.1 j) x :=
  wf_filteringAlg_sound_gen hα P h1 h3 (wf_multinomial_isConjugateDualityFamily hα) hΔ y i
    (fun k _ ↦ wf_multinomial_marginalLikelihood_pred_pos hα P h1 h3 hΔ y k)
    (Finset.piAntidiag Finset.univ (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r)))
    (fun _ hm ↦ wf_multinomial_forwardWeights_support α Δ y i hm)

/-- Concrete unconditional WF categorical exact finite Dirichlet-mixture filtering on the actual
Wright–Fisher transition density `wfTransitionDensity α`. -/
theorem wf_categorical_transition_hmmFilterDensity_eq_finite_dirichlet_mixture
    {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Fin K) (i : ℕ) :
    let wPred := forwardPredWeights (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfCategoricalEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x, hmmPredDensity (wfBaseMeasure K) (wfTransitionDensity α) wfCategoricalEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : MultiIndex K, wPred m * wfDirichletDensity (fun j ↦ α j + m j) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) (wfTransitionDensity α) wfCategoricalEmission Δ
        (wfDirichletDensity α) y i x =
      ∑ m ∈ Finset.piAntidiag Finset.univ (i + 1),
        wFilt m * wfDirichletDensity (fun j ↦ α j + m j) x :=
  wf_categorical_hmmFilterDensity_eq_finite_dirichlet_mixture hα (wfTransitionDensity α)
    (wf_isReversibleSignalDensity hα) (wf_isDiscreteDualProcess hα) hΔ y i

/-- Concrete unconditional WF multinomial exact finite Dirichlet-mixture filtering on the actual
Wright–Fisher transition density `wfTransitionDensity α`. -/
theorem wf_multinomial_transition_hmmFilterDensity_eq_finite_dirichlet_mixture
    {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → MultiIndex K) (i : ℕ) :
    let wPred := forwardPredWeights (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfMultinomialEmission
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) Δ () y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x, hmmPredDensity (wfBaseMeasure K) (wfTransitionDensity α) wfMultinomialEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : MultiIndex K, wPred m * wfDirichletDensity (fun j ↦ α j + m j) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) (wfTransitionDensity α) wfMultinomialEmission Δ
        (wfDirichletDensity α) y i x =
      ∑ m ∈ Finset.piAntidiag Finset.univ (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r)),
        wFilt m * wfDirichletDensity (fun j ↦ α j + m j) x :=
  wf_multinomial_hmmFilterDensity_eq_finite_dirichlet_mixture hα (wfTransitionDensity α)
    (wf_isReversibleSignalDensity hα) (wf_isDiscreteDualProcess hα) hΔ y i

/-- Concrete unconditional soundness of the WF categorical active-support filtering algorithm on
`wfTransitionDensity α`. -/
theorem wf_categorical_transition_filteringAlg_sound {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Fin K) (i : ℕ) :
    let h := fun x n (_ : Unit) ↦ wfDualityFun α x n
    let pDual := fun t (_ : Unit) m n ↦ moranTransitionProb α t m n
    let st := filteringAlg (wfBaseMeasure K) wfCategoricalEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      pDual Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfCategoricalEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      pDual Δ () y i
    st.weights = wFilt ∧ st.support = activeSupport wFilt ∧
    (∀ m ∈ st.support, m ∈ Finset.piAntidiag Finset.univ (i + 1)) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) (wfTransitionDensity α) wfCategoricalEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : st.support, st.weights m * wfDirichletDensity (fun j ↦ α j + m.1 j) x :=
  wf_categorical_filteringAlg_sound hα (wfTransitionDensity α)
    (wf_isReversibleSignalDensity hα) (wf_isDiscreteDualProcess hα) hΔ y i

/-- Concrete unconditional soundness of the WF multinomial active-support filtering algorithm on
`wfTransitionDensity α`. -/
theorem wf_multinomial_transition_filteringAlg_sound {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → MultiIndex K) (i : ℕ) :
    let h := fun x n (_ : Unit) ↦ wfDualityFun α x n
    let pDual := fun t (_ : Unit) m n ↦ moranTransitionProb α t m n
    let st := filteringAlg (wfBaseMeasure K) wfMultinomialEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u) pDual Δ () y i
    let wFilt := forwardWeights (wfBaseMeasure K) wfMultinomialEmission h (wfDirichletDensity α)
      (multiIndexOrigin K) (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u) pDual Δ () y i
    st.weights = wFilt ∧ st.support = activeSupport wFilt ∧
    (∀ m ∈ st.support, m ∈ Finset.piAntidiag Finset.univ
      (∑ r ∈ Finset.range (i + 1), multiIndexTotal (y r))) ∧
    ∀ x, hmmFilterDensity (wfBaseMeasure K) (wfTransitionDensity α) wfMultinomialEmission Δ
        (wfDirichletDensity α) y i x =
      ∑' m : st.support, st.weights m * wfDirichletDensity (fun j ↦ α j + m.1 j) x :=
  wf_multinomial_filteringAlg_sound hα (wfTransitionDensity α)
    (wf_isReversibleSignalDensity hα) (wf_isDiscreteDualProcess hα) hΔ y i

/-- Concrete unconditional Wright–Fisher categorical marginal smoothing as a normalized Dirichlet
mixture over `MultiIndex K × MultiIndex K` for `wfTransitionDensity α`. -/
theorem wf_categorical_hmmSmoothDensity_eq_dirichlet_mixture {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Fin K) {n i : ℕ} (hi : i < n) :
    let wSmooth := smoothingWeights (wfBaseMeasure K) wfCategoricalEmission
      (fun x m (_ : Unit) ↦ wfDualityFun α x m) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun j m ↦ m + Pi.single j 1) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m k ↦ moranTransitionProb α t m k) (fun m m' _ _ ↦ wfProductConst α m m')
      Δ () y n i
    (∀ p : MultiIndex K × MultiIndex K, 0 ≤ wSmooth p) ∧ Summable wSmooth ∧
    (∑' p : MultiIndex K × MultiIndex K, wSmooth p = 1) ∧
    ∀ x : EuclideanSpace ℝ (Fin K),
      hmmSmoothDensity (wfBaseMeasure K) (wfTransitionDensity α) wfCategoricalEmission Δ
        (wfDirichletDensity α) y n i x =
      ∑' p : MultiIndex K × MultiIndex K,
        wSmooth p * wfDirichletDensity (fun j ↦ α j + ((p.1 + p.2) j : ℝ)) x := by
  dsimp only
  have h1 := wf_isReversibleSignalDensity hα
  have h2 := wf_categorical_isConjugateDualityFamily hα
  have h3 := wf_isDiscreteDualProcess hα
  have h4 := wf_isDualityProductStable hα
  have hθ₀ : ∀ x ∈ wfSimplex K, wfDualityFun α x (multiIndexOrigin K) = 1 :=
    fun x _ ↦ wfDualityFun_origin hα x
  obtain ⟨hw_nn, hw_sum, hw_one, hsm⟩ := prop_smoothing h1 h2 h3 h4 hΔ hθ₀ y hi
    (fun k _ ↦ wf_categorical_marginalLikelihood_pred_pos hα (wfTransitionDensity α) h1 h3 hΔ y k)
  refine ⟨hw_nn, hw_sum, hw_one, fun x ↦ ?_⟩
  rw [hsm x]; exact tsum_congr fun p ↦ congrArg (_ * ·) <| by
    rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα]

/-- Concrete unconditional Wright–Fisher multinomial marginal smoothing as a normalized Dirichlet
mixture over `MultiIndex K × MultiIndex K` for `wfTransitionDensity α`. -/
theorem wf_multinomial_hmmSmoothDensity_eq_dirichlet_mixture {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → MultiIndex K) {n i : ℕ} (hi : i < n) :
    let wSmooth := smoothingWeights (wfBaseMeasure K) wfMultinomialEmission
      (fun x m (_ : Unit) ↦ wfDualityFun α x m) (wfDirichletDensity α) (multiIndexOrigin K)
      (fun y₀ m ↦ m + y₀) (fun _ u ↦ u) (fun _ u ↦ u)
      (fun t _ m k ↦ moranTransitionProb α t m k) (fun m m' _ _ ↦ wfProductConst α m m')
      Δ () y n i
    (∀ p : MultiIndex K × MultiIndex K, 0 ≤ wSmooth p) ∧ Summable wSmooth ∧
    (∑' p : MultiIndex K × MultiIndex K, wSmooth p = 1) ∧
    ∀ x : EuclideanSpace ℝ (Fin K),
      hmmSmoothDensity (wfBaseMeasure K) (wfTransitionDensity α) wfMultinomialEmission Δ
        (wfDirichletDensity α) y n i x =
      ∑' p : MultiIndex K × MultiIndex K,
        wSmooth p * wfDirichletDensity (fun j ↦ α j + ((p.1 + p.2) j : ℝ)) x := by
  dsimp only
  have h1 := wf_isReversibleSignalDensity hα
  have h2 := wf_multinomial_isConjugateDualityFamily hα
  have h3 := wf_isDiscreteDualProcess hα
  have h4 := wf_isDualityProductStable hα
  have hθ₀ : ∀ x ∈ wfSimplex K, wfDualityFun α x (multiIndexOrigin K) = 1 :=
    fun x _ ↦ wfDualityFun_origin hα x
  obtain ⟨hw_nn, hw_sum, hw_one, hsm⟩ := prop_smoothing h1 h2 h3 h4 hΔ hθ₀ y hi
    (fun k _ ↦ wf_multinomial_marginalLikelihood_pred_pos hα (wfTransitionDensity α) h1 h3 hΔ y k)
  refine ⟨hw_nn, hw_sum, hw_one, fun x ↦ ?_⟩
  rw [hsm x]; exact tsum_congr fun p ↦ congrArg (_ * ·) <| by
    rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα]

end WFFilteringAndSoundness

end Papers.arxiv_2310_00599

end
