module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalin Rao, Vivekananda Roy, "Necessary and
   sufficient conditions for posterior propriety for generalized linear mixed models",
   arXiv:2302.00665 (v2), https://arxiv.org/abs/2302.00665v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2302_00665.Defs
public import Papers.arxiv_2302_00665.JeffreysPrior

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2302_00665.Sufficiency

/-!
# Sufficient Conditions for Posterior Propriety under Power and Approximate Jeffreys' Priors

This module formalizes Section 2.3 and the posterior propriety theorems
of Section 4.1 of Yalin Rao and Vivekananda Roy, *"Necessary and sufficient conditions for posterior
propriety for generalized linear mixed models"* (`arXiv:2302.00665v2`), establishing posterior
propriety under an improper uniform prior $\pi(\beta) \propto 1$ on fixed effects together with:

1. **Power priors $\pi(\tau_j) \propto \tau_j^{a_j - 1}$ ($b_j = 0$)**:
   - Binomial GLMMs (`theosuf_binomial_powerPrior`, `isProperPosterior_binomial_powerPrior`):
     finiteness and strict propriety of $c(y)$ when $(X, Z)$ has full column rank, there exists
     $e > 0$ with $e^\top (X^*_\Delta, Z^*_\Delta) = 0$, $-q_j / 2 < a_j < 0$ for all $j$, and
     $\mathbb{E}|\delta_\circ|^{p - 2 \sum_{j=1}^r a_j} < \infty$.
   - Binary GLMMs (`corsuf_binary_powerPrior`, `isProperPosterior_binary_powerPrior`): the
     specialization $m_i = 1$ using the unaugmented signed matrix $(X^*, Z^*)$.
   - Poisson GLMMs with log link (`suf_poisson_powerPrior`, `isProperPosterior_poisson_powerPrior`):
     finiteness and strict propriety of $c(y)$ under full column rank of $(X, Z)$,
     $e^\top (X^*_\Delta, Z^*_\Delta) = 0$ with $m_i = \max(y_{(n)}, 1)$, and $-q_j / 2 < a_j < 0$.
2. **Approximate independence Jeffreys' prior $\pi_J(\beta, \tau)$ (Section 4.1)**:
   - Domination comparison `marginalConst_le_of_prior_le` reducing prior bounds on
     $\mathbb{R}_+^r$ to marginal normalizing constant inequalities.
   - Finiteness and strict propriety (`suf_binomial_approxJeffreysPrior`,
     `isProperPosterior_binomial_approxJeffreysPrior`,
     `isProperPosterior_logistic_approxJeffreysPrior_glm`,
     `isProperPosterior_binomial_logistic_approxJeffreysPrior_glm`,
     `suf_poisson_approxJeffreysPrior`, `isProperPosterior_poisson_approxJeffreysPrior`,
     `isProperPosterior_poisson_approxJeffreysPrior_glm`) via the power-prior bound $a_j = -1 / 4$;
     for the canonical logistic and Poisson GLMM specializations, nonvanishing of a column in
     each random-effect block of $Z$ is derived directly from full column rank of $(X, Z)$ and
     $q_j > 0$ without an extra column-nonvanishing hypothesis.

## Main declarations

- `Papers.arxiv_2302_00665.exists_pos_vecMul_fromCols_matStarDelta_iff`
- `Papers.arxiv_2302_00665.exists_pos_vecMul_matStarDelta_poissonPseudoTrials_iff_sup`
- `Papers.arxiv_2302_00665.theosuf_binomial_powerPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_binomial_powerPrior`
- `Papers.arxiv_2302_00665.corsuf_binary_powerPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_binary_powerPrior`
- `Papers.arxiv_2302_00665.suf_poisson_powerPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_poisson_powerPrior`
- `Papers.arxiv_2302_00665.marginalConst_le_of_prior_le`
- `Papers.arxiv_2302_00665.measurable_approxJeffreysPrior`
- `Papers.arxiv_2302_00665.suf_binomial_approxJeffreysPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_binomial_approxJeffreysPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_logistic_approxJeffreysPrior_glm`
- `Papers.arxiv_2302_00665.isProperPosterior_binomial_logistic_approxJeffreysPrior_glm`
- `Papers.arxiv_2302_00665.suf_poisson_approxJeffreysPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_poisson_approxJeffreysPrior`
- `Papers.arxiv_2302_00665.isProperPosterior_poisson_approxJeffreysPrior_glm`

## Source correspondence

Anchored to `glmmpropriety_final.tex` (`arXiv:2302.00665v2`):
- Section 2.3 (, lines 425–492) and Appendix (lines 1153–1183):
  `theosuf_binomial_powerPrior`, `corsuf_binary_powerPrior`, `suf_poisson_powerPrior`.
- Section 4.1 (lines 696–726): `suf_binomial_approxJeffreysPrior`,
  `isProperPosterior_binomial_approxJeffreysPrior`,
  `isProperPosterior_logistic_approxJeffreysPrior_glm`,
  `isProperPosterior_binomial_logistic_approxJeffreysPrior_glm`,
  `suf_poisson_approxJeffreysPrior`, `isProperPosterior_poisson_approxJeffreysPrior`,
  `isProperPosterior_poisson_approxJeffreysPrior_glm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00665

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### 1. Matrix Cone and Pseudo-Trial Equivalences -/

section MatrixHelpers

/-- Splitting $e^\top (X^*_\Delta, Z^*_\Delta) = 0$ into $e^\top X^*_\Delta = 0$ and
$e^\top Z^*_\Delta = 0$. -/
theorem exists_pos_vecMul_fromCols_matStarDelta_iff {n p r : ℕ} {q : Fin r → ℕ}
    (m y : Fin n → ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) :
    (∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
        e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0) ↔
      (∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
        e ᵥ* matStarDelta m y X = 0 ∧ e ᵥ* matStarDelta m y Z = 0) := by
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext c
      have hc := congrFun h (Sum.inl c)
      simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.fromCols_apply_inl] using hc
    · ext idx
      have hidx := congrFun h (Sum.inr idx)
      simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.fromCols_apply_inr] using hidx
  · rintro ⟨hX, hZ⟩
    ext (c | idx)
    · have hc := congrFun hX c
      simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.fromCols_apply_inl] using hc
    · have hidx := congrFun hZ idx
      simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.fromCols_apply_inr] using hidx

/-- Equivalence between `matStarBinary y (Matrix.fromCols X Z)` and
`Matrix.fromCols (matStarBinary y X) (matStarBinary y Z)`. -/
private lemma matStarBinary_fromCols {n p r : ℕ} {q : Fin r → ℕ}
    (y : Fin n → ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) :
    matStarBinary y (Matrix.fromCols X Z) =
      Matrix.fromCols (matStarBinary y X) (matStarBinary y Z) := by
  ext i (c | idx) <;> rfl

/-- For Poisson GLMMs, the cone condition $e^\top M^*_\Delta = 0$ using positive pseudo-trials
$m_i = \max(y_{(n)}, 1)$ is equivalent to using $m_i = y_{(n)}$ even when $y = 0$. -/
theorem exists_pos_vecMul_matStarDelta_poissonPseudoTrials_iff_sup {n : ℕ} {κ : Type*}
    (y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    (∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ,
        (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta (poissonPseudoTrials y) y M = 0) ↔
      (∃ e : Fin (n + cardI3 (fun _ ↦ Finset.univ.sup y) y) → ℝ,
        (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta (fun _ ↦ Finset.univ.sup y) y M = 0) := by
  by_cases hy : ∃ i, 0 < y i
  · have hm_eq : poissonPseudoTrials y = fun _ ↦ Finset.univ.sup y :=
      funext (poissonPseudoTrials_eq_sup hy)
    rw [hm_eq]
  · push Not at hy
    have hy0 : ∀ i, y i = 0 := fun i ↦ Nat.eq_zero_of_le_zero (hy i)
    have hsup0 : (fun _ : Fin n ↦ Finset.univ.sup y) = fun _ ↦ 0 := by
      ext i; exact le_antisymm (Finset.sup_le fun j _ ↦ by simp [hy0 j]) (Nat.zero_le _)
    have hm1 : poissonPseudoTrials y = fun _ ↦ 1 :=
      funext (poissonPseudoTrials_eq_one_of_eq_zero hy0)
    have hk1 : cardI3 (poissonPseudoTrials y) y = 0 := by
      rw [hm1]; exact cardI3_eq_zero_of_binary (fun _ ↦ rfl)
    have hk0 : cardI3 (fun _ ↦ Finset.univ.sup y) y = 0 := by
      rw [hsup0, cardI3_def]
      have hemp : idxSetI3 (fun _ : Fin n ↦ 0) y = ∅ := by
        ext i; simp only [mem_idxSetI3, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.card_empty]
    have hcast1 : n + cardI3 (poissonPseudoTrials y) y = n := by omega
    have hcast0 : n + cardI3 (fun _ ↦ Finset.univ.sup y) y = n := by omega
    constructor
    · rintro ⟨e, he_pos, he_null⟩
      refine ⟨fun ℓ ↦ e (ℓ.cast (hcast0.trans hcast1.symm)), fun ℓ ↦ he_pos _, ?_⟩
      ext col
      have hcol := congrFun he_null col
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add] at hcol ⊢
      rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hk1 ▸ j)), add_zero] at hcol
      rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hk0 ▸ j)), add_zero]
      have hneg :
          (∑ i : Fin n, e ((Fin.castAdd (cardI3 (fun _ ↦ Finset.univ.sup y) y) i).cast
              (hcast0.trans hcast1.symm)) *
            matStarDelta (fun _ ↦ Finset.univ.sup y) y M (Fin.castAdd _ i) col) =
          -(∑ i : Fin n, e (Fin.castAdd (cardI3 (poissonPseudoTrials y) y) i) *
            matStarDelta (poissonPseudoTrials y) y M (Fin.castAdd _ i) col) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : (Fin.castAdd (cardI3 (fun _ ↦ Finset.univ.sup y) y) i).cast
            (hcast0.trans hcast1.symm) = Fin.castAdd (cardI3 (poissonPseudoTrials y) y) i :=
          Fin.ext rfl
        have hsup_i : Finset.univ.sup y = 0 := congrFun hsup0 i
        have hm1_i : poissonPseudoTrials y i = 1 := congrFun hm1 i
        rw [hidx, matStarDelta_castAdd, matStarDelta_castAdd, augSign_castAdd, augSign_castAdd]
        simp only [hy0 i, hsup_i, hm1_i, ↓reduceIte, zero_ne_one, one_mul, neg_one_mul]
        ring
      rw [hneg, hcol, neg_zero]
    · rintro ⟨e, he_pos, he_null⟩
      refine ⟨fun ℓ ↦ e (ℓ.cast (hcast1.trans hcast0.symm)), fun ℓ ↦ he_pos _, ?_⟩
      ext col
      have hcol := congrFun he_null col
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add] at hcol ⊢
      rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hk0 ▸ j)), add_zero] at hcol
      rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hk1 ▸ j)), add_zero]
      have hneg :
          (∑ i : Fin n, e ((Fin.castAdd (cardI3 (poissonPseudoTrials y) y) i).cast
              (hcast1.trans hcast0.symm)) *
            matStarDelta (poissonPseudoTrials y) y M (Fin.castAdd _ i) col) =
          -(∑ i : Fin n, e (Fin.castAdd (cardI3 (fun _ ↦ Finset.univ.sup y) y) i) *
            matStarDelta (fun _ ↦ Finset.univ.sup y) y M (Fin.castAdd _ i) col) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : (Fin.castAdd (cardI3 (poissonPseudoTrials y) y) i).cast
            (hcast1.trans hcast0.symm) =
            Fin.castAdd (cardI3 (fun _ ↦ Finset.univ.sup y) y) i := Fin.ext rfl
        have hsup_i : Finset.univ.sup y = 0 := congrFun hsup0 i
        have hm1_i : poissonPseudoTrials y i = 1 := congrFun hm1 i
        rw [hidx, matStarDelta_castAdd, matStarDelta_castAdd, augSign_castAdd, augSign_castAdd]
        simp only [hy0 i, hsup_i, hm1_i, ↓reduceIte, zero_ne_one, one_mul, neg_one_mul]
        ring
      rw [hneg, hcol, neg_zero]

end MatrixHelpers

/-! ### 2. Analytic Helpers for Power Priors -/

section PowerPriorHelpers

private lemma rpow_nat_mul_prod_rpow_neg_two {p r : ℕ} {a : Fin r → ℝ}
    (ha : ∀ j, a j < 0) {R : ℝ} (hR : 0 ≤ R) :
    R ^ p * ∏ j : Fin r, R ^ (-2 * a j) = R ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j) := by
  rcases hR.lt_or_eq with hR_pos | rfl
  · have hprod : (∏ j : Fin r, R ^ (-2 * a j)) = R ^ (∑ j : Fin r, (-2 * a j)) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun k ↦ ha k.succ),
          ← Real.rpow_add hR_pos]
    rw [hprod, ← Real.rpow_natCast R p, ← Real.rpow_add hR_pos]
    congr 1
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    ring
  · cases r with
    | zero =>
      simp [Real.rpow_natCast]
    | succ r =>
      have h0 : (0 : ℝ) ^ (-2 * a 0) = 0 := Real.zero_rpow (by linarith [ha 0])
      have hprod0 : (∏ j : Fin (r + 1), (0 : ℝ) ^ (-2 * a j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (r + 1))) h0
      have hsum_neg : ∑ j : Fin (r + 1), a j < 0 :=
        Finset.sum_neg (fun j _ ↦ ha j) (Finset.univ_nonempty)
      have hexp_pos : 0 < (p : ℝ) - 2 * ∑ j : Fin (r + 1), a j := by
        have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        linarith
      rw [hprod0, mul_zero, Real.zero_rpow hexp_pos.ne']

private lemma lintegral_box_gaussian_block {q_j : ℕ} {τ_j R : ℝ} (hτ : 0 < τ_j) :
    (∫⁻ u_j : Fin q_j → ℝ,
      (Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-R) R)).indicator (fun _ ↦ (1 : ℝ≥0∞)) u_j *
        ENNReal.ofReal (τ_j ^ ((q_j : ℝ) / 2) *
          Real.exp (-τ_j * (∑ k : Fin q_j, (u_j k) ^ 2) / 2))) =
      ENNReal.ofReal (∫ u_j : Fin q_j → ℝ,
        (Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-R) R)).indicator
          (fun u_j ↦ τ_j ^ ((q_j : ℝ) / 2) *
            Real.exp (-τ_j * (∑ k : Fin q_j, (u_j k) ^ 2) / 2)) u_j) := by
  let box : Set (Fin q_j → ℝ) := Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-R) R)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let φ : (Fin q_j → ℝ) → ℝ := fun u_j ↦
    τ_j ^ ((q_j : ℝ) / 2) * Real.exp (-τ_j * (∑ k : Fin q_j, (u_j k) ^ 2) / 2)
  have hφ_eq : φ = fun u_j : Fin q_j → ℝ ↦
      τ_j ^ ((q_j : ℝ) / 2) * ∏ k : Fin q_j, Real.exp (-(τ_j / 2) * (u_j k) ^ 2) := by
    ext u_j; simp only [φ]; congr 1
    rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hφ_int : Integrable φ := by
    rw [hφ_eq]
    exact (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by linarith)).const_mul _
  have hφ_nn : ∀ u_j : Fin q_j → ℝ, 0 ≤ φ u_j := fun u_j ↦
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hind_eq :
      (fun u_j : Fin q_j → ℝ ↦ box.indicator (fun _ ↦ (1 : ℝ≥0∞)) u_j * ENNReal.ofReal (φ u_j)) =
        fun u_j : Fin q_j → ℝ ↦ ENNReal.ofReal (box.indicator φ u_j) := by
    ext u_j
    by_cases hu : u_j ∈ box <;> simp [hu]
  rw [hind_eq, ofReal_integral_eq_lintegral_ofReal (hφ_int.indicator hbox_meas)
    (Filter.Eventually.of_forall fun u_j ↦ Set.indicator_nonneg (fun u _ ↦ hφ_nn u) u_j)]

private lemma lintegral_box_powerPrior_prod {r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ τ in posOrthant r,
      ∫⁻ u : RandomIdx q → ℝ,
        (∏ j : Fin r, (Set.pi Set.univ (fun _ : Fin (q j) ↦ Set.Icc (-R) R)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
          gammaPowerPrior a 0 τ)) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
        (∏ j : Fin r, (2 ^ (q j) / (a j + (q j : ℝ) / 2) +
          (2 * Real.pi) ^ ((q j : ℝ) / 2) / (-a j)))) *
        ENNReal.ofReal (R ^ (-2 * ∑ j : Fin r, a j)) := by
  let box_u (j : Fin r) : Set (Fin (q j) → ℝ) :=
    Set.pi Set.univ (fun _ : Fin (q j) ↦ Set.Icc (-R) R)
  have hbox_u_meas : ∀ j : Fin r, MeasurableSet (box_u j) := fun j ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let C_gam : ℝ := ∏ j : Fin r,
    (2 ^ (q j) / (a j + (q j : ℝ) / 2) + (2 * Real.pi) ^ ((q j : ℝ) / 2) / (-a j))
  have hC_gam_nn : 0 ≤ C_gam := Finset.prod_nonneg fun j _ ↦
    add_nonneg (div_nonneg (by positivity) (by linarith [ha_low j]))
      (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith [ha_high j]))
  let f_τ (j : Fin r) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (t ^ (a j - 1) *
      ∫ u_j : Fin (q j) → ℝ,
        (box_u j).indicator (fun u_j ↦ t ^ ((q j : ℝ) / 2) *
          Real.exp (-t * (∑ k : Fin (q j), (u_j k) ^ 2) / 2)) u_j)
  have hf_τ_meas : ∀ j : Fin r, Measurable (f_τ j) := by
    intro j
    have hsum_m : Measurable (fun u_j : Fin (q j) → ℝ ↦ ∑ k : Fin (q j), (u_j k) ^ 2) :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2
    have harg_m : Measurable (fun p_pair : ℝ × (Fin (q j) → ℝ) ↦
        (box_u j).indicator (fun _ ↦ (1 : ℝ)) p_pair.2 *
          (p_pair.1 ^ ((q j : ℝ) / 2) *
            Real.exp (-p_pair.1 * (∑ k : Fin (q j), (p_pair.2 k) ^ 2) / 2))) :=
      ((measurable_const.indicator (hbox_u_meas j)).comp measurable_snd).mul
        ((measurable_fst.pow_const _).mul
          (Real.measurable_exp.comp
            (((measurable_fst.neg).mul (hsum_m.comp measurable_snd)).div_const 2)))
    have hint_m : Measurable (fun t : ℝ ↦
        ∫ u_j : Fin (q j) → ℝ,
          (box_u j).indicator (fun u_j ↦ t ^ ((q j : ℝ) / 2) *
            Real.exp (-t * (∑ k : Fin (q j), (u_j k) ^ 2) / 2)) u_j) := by
      have heq_fn :
          (fun t : ℝ ↦ ∫ u_j : Fin (q j) → ℝ,
            (box_u j).indicator (fun u_j ↦ t ^ ((q j : ℝ) / 2) *
              Real.exp (-t * (∑ k : Fin (q j), (u_j k) ^ 2) / 2)) u_j) =
            fun t : ℝ ↦ ∫ u_j : Fin (q j) → ℝ,
              (box_u j).indicator (fun _ ↦ (1 : ℝ)) u_j *
                (t ^ ((q j : ℝ) / 2) *
                  Real.exp (-t * (∑ k : Fin (q j), (u_j k) ^ 2) / 2)) := by
        ext t; refine integral_congr_ae (Filter.Eventually.of_forall fun u_j ↦ ?_)
        by_cases hu : u_j ∈ box_u j <;> simp [hu]
      rw [heq_fn]
      exact harg_m.stronglyMeasurable.integral_prod_right'.measurable
    exact ((measurable_id.pow_const _).mul hint_m).ennreal_ofReal
  have hτ_eq : ∀ τ ∈ posOrthant r,
      (∫⁻ u : RandomIdx q → ℝ,
        (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
          ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
            gammaPowerPrior a 0 τ)) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
          ∏ j : Fin r, f_τ j (τ j) := by
    intro τ hτ
    have hτj := (mem_posOrthant τ).mp hτ
    let g_u (j : Fin r) (u_j : Fin (q j) → ℝ) : ℝ≥0∞ :=
      (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) u_j *
        ENNReal.ofReal ((τ j) ^ (a j - 1) * ((τ j) ^ ((q j : ℝ) / 2) *
          Real.exp (-τ j * (∑ k : Fin (q j), (u_j k) ^ 2) / 2)))
    have hg_u_meas : ∀ j : Fin r, Measurable (g_u j) := by
      intro j
      have hsum_m : Measurable (fun u_j : Fin (q j) → ℝ ↦ ∑ k : Fin (q j), (u_j k) ^ 2) :=
        Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2
      exact (measurable_const.indicator (hbox_u_meas j)).mul
        ((measurable_const.mul (measurable_const.mul
          (Real.measurable_exp.comp
            ((measurable_const.mul hsum_m).div_const 2)))).ennreal_ofReal)
    have hpt_u : ∀ u : RandomIdx q → ℝ,
        (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
          ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
            gammaPowerPrior a 0 τ) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
            ∏ j : Fin r, g_u j (randomBlock u j) := by
      intro u
      rw [multivariateGaussianPDFReal_blockDiagCov q hτj u, gammaPowerPrior_apply, mul_assoc,
        ← Finset.prod_mul_distrib,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (hτj j).le _) (Real.exp_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (hτj j).le _) (Real.exp_nonneg _))),
        mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [g_u, randomBlock_apply, randomBlockNormSq_apply, Pi.zero_apply,
        mul_zero, Real.exp_zero, mul_one]
      rw [mul_comm _ (τ j ^ (a j - 1))]
    have hprod_gu_meas :
        Measurable (fun u : RandomIdx q → ℝ ↦ ∏ j : Fin r, g_u j (randomBlock u j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hg_u_meas j).comp (measurable_randomBlock j)
    simp_rw [hpt_u]
    rw [lintegral_const_mul _ hprod_gu_meas,
      lintegral_fintype_prod_randomBlocks q g_u hg_u_meas]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsum_m : Measurable (fun u_j : Fin (q j) → ℝ ↦ ∑ k : Fin (q j), (u_j k) ^ 2) :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2
    have hsub_m : Measurable (fun u_j : Fin (q j) → ℝ ↦
        (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) u_j *
          ENNReal.ofReal ((τ j) ^ ((q j : ℝ) / 2) *
            Real.exp (-τ j * (∑ k : Fin (q j), (u_j k) ^ 2) / 2))) :=
      (measurable_const.indicator (hbox_u_meas j)).mul
        ((measurable_const.mul
          (Real.measurable_exp.comp
            ((measurable_const.mul hsum_m).div_const 2))).ennreal_ofReal)
    have hgu_eq : ∀ u_j : Fin (q j) → ℝ,
        g_u j u_j = ENNReal.ofReal ((τ j) ^ (a j - 1)) *
          ((box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) u_j *
            ENNReal.ofReal ((τ j) ^ ((q j : ℝ) / 2) *
              Real.exp (-τ j * (∑ k : Fin (q j), (u_j k) ^ 2) / 2))) := fun u_j ↦ by
      dsimp only [g_u]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hτj j).le _)]
      ring
    simp_rw [hgu_eq]
    rw [lintegral_const_mul _ hsub_m, lintegral_box_gaussian_block (hτj j),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hτj j).le _)]
  have hprod_ft_meas : Measurable (fun τ : Fin r → ℝ ↦ ∏ j : Fin r, f_τ j (τ j)) :=
    Finset.measurable_prod _ fun j _ ↦ (hf_τ_meas j).comp (measurable_pi_apply j)
  rw [setLIntegral_congr_fun (measurableSet_posOrthant r) hτ_eq,
    lintegral_const_mul _ hprod_ft_meas, setLIntegral_posOrthant_prod f_τ hf_τ_meas]
  calc
    ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
        ∏ j : Fin r, ∫⁻ t in Set.Ioi (0 : ℝ), f_τ j t
        ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
            ∏ j : Fin r, ENNReal.ofReal
              ((2 ^ (q j) / (a j + (q j : ℝ) / 2) +
                (2 * Real.pi) ^ ((q j : ℝ) / 2) / (-a j)) * R ^ (-2 * a j)) := by
      refine mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ ?_) _
      exact lintegral_power_prior_box_lt_top (hq j) (ha_low j) (ha_high j) hR
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * C_gam) *
          ENNReal.ofReal (R ^ (-2 * ∑ j : Fin r, a j)) := by
      have hfac_nn : ∀ j : Fin r,
          0 ≤ (2 ^ (q j) / (a j + (q j : ℝ) / 2) +
            (2 * Real.pi) ^ ((q j : ℝ) / 2) / (-a j)) * R ^ (-2 * a j) := fun j ↦
        mul_nonneg
          (add_nonneg (div_nonneg (by positivity) (by linarith [ha_low j]))
            (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith [ha_high j])))
          (Real.rpow_nonneg hR _)
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hfac_nn j),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) hC_gam_nn)]
      congr 1
      rw [Finset.prod_mul_distrib]
      dsimp only [C_gam]
      have hrpow_eq := rpow_nat_mul_prod_rpow_neg_two (p := 0) ha_high hR
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub] at hrpow_eq
      rw [mul_assoc, hrpow_eq, show -(2 * ∑ j : Fin r, a j) = -2 * ∑ j : Fin r, a j by ring]

private lemma lintegral_rpow_sum_abs_lt_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) (m_dim : ℕ)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ s) μ) :
    (∫⁻ δ : Fin m_dim → ℝ, ENNReal.ofReal ((L * ∑ ℓ : Fin m_dim, |δ ℓ|) ^ s)
      ∂(Measure.pi fun _ ↦ μ)) < ⊤ := by
  let μ_aug : Measure (Fin m_dim → ℝ) := Measure.pi fun _ ↦ μ
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [Real.rpow_zero, ENNReal.ofReal_one, lintegral_const, measure_univ,
      one_mul, ENNReal.one_lt_top]
  · let C_δ : ℝ := L ^ s * (m_dim : ℝ) ^ s
    have hC_δ_nn : 0 ≤ C_δ := by positivity
    have hcoord_meas : ∀ ℓ : Fin m_dim,
        Measurable (fun δ : Fin m_dim → ℝ ↦ ENNReal.ofReal (|δ ℓ| ^ s)) := fun ℓ ↦
      ((@measurable_pi_apply (Fin m_dim) (fun _ ↦ ℝ) _ ℓ).norm.pow_const s).ennreal_ofReal
    have hcoord_lt_top : ∀ ℓ : Fin m_dim,
        (∫⁻ δ : Fin m_dim → ℝ, ENNReal.ofReal (|δ ℓ| ^ s) ∂μ_aug) < ⊤ := by
      intro ℓ
      have heval :
          (∫⁻ δ : Fin m_dim → ℝ, ENNReal.ofReal (|δ ℓ| ^ s) ∂μ_aug) =
            ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ s) ∂μ := by
        calc
          (∫⁻ δ : Fin m_dim → ℝ, ENNReal.ofReal (|δ ℓ| ^ s) ∂μ_aug)
              = ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ s) ∂Measure.map (Function.eval ℓ) μ_aug :=
            (lintegral_map ((measurable_norm.pow_const s).ennreal_ofReal)
              (@measurable_pi_apply (Fin m_dim) (fun _ ↦ ℝ) _ ℓ)).symm
          _ = ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ s) ∂μ := by
            rw [show Measure.map (Function.eval ℓ) μ_aug = μ from
              (measurePreserving_eval (fun _ : Fin m_dim ↦ μ) ℓ).map_eq]
      rw [heval]
      exact hmom.lintegral_lt_top
    have hsum_le : ∀ δ : Fin m_dim → ℝ,
        ENNReal.ofReal ((L * ∑ ℓ : Fin m_dim, |δ ℓ|) ^ s) ≤
          ENNReal.ofReal C_δ * ∑ ℓ : Fin m_dim, ENNReal.ofReal (|δ ℓ| ^ s) := by
      intro δ
      have h1 :
          (∑ ℓ : Fin m_dim, |δ ℓ|) ^ s ≤ (m_dim : ℝ) ^ s * ∑ ℓ : Fin m_dim, |δ ℓ| ^ s := by
        simpa only [Fintype.card_fin] using
          rpow_sum_nonneg_le (fun ℓ : Fin m_dim ↦ |δ ℓ|) (fun _ ↦ abs_nonneg _) hs_pos
      have h2 : (L * ∑ ℓ : Fin m_dim, |δ ℓ|) ^ s ≤ C_δ * ∑ ℓ : Fin m_dim, |δ ℓ| ^ s := by
        dsimp [C_δ]
        rw [Real.mul_rpow hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL _)
      refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
      rw [ENNReal.ofReal_mul hC_δ_nn,
        ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ Real.rpow_nonneg (abs_nonneg _) s)]
    calc
      (∫⁻ δ : Fin m_dim → ℝ, ENNReal.ofReal ((L * ∑ ℓ : Fin m_dim, |δ ℓ|) ^ s) ∂μ_aug)
          ≤ ∫⁻ δ : Fin m_dim → ℝ,
              ENNReal.ofReal C_δ * ∑ ℓ : Fin m_dim, ENNReal.ofReal (|δ ℓ| ^ s) ∂μ_aug :=
        lintegral_mono hsum_le
      _ = ENNReal.ofReal C_δ *
            ∑ ℓ : Fin m_dim, ∫⁻ δ : Fin m_dim → ℝ, ENNReal.ofReal (|δ ℓ| ^ s) ∂μ_aug := by
        rw [lintegral_const_mul (ENNReal.ofReal C_δ)
              (Finset.measurable_sum _ fun ℓ _ ↦ hcoord_meas ℓ),
          lintegral_finsetSum _ fun ℓ _ ↦ hcoord_meas ℓ]
      _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.sum_lt_top.mpr fun ℓ _ ↦ hcoord_lt_top ℓ)

private lemma lintegral_const_mul_triple {α γ δ_ty : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ_ty]
    (μα : Measure α) (μγ : Measure γ) (μδ : Measure δ_ty)
    [SFinite μγ] [SFinite μδ] (s : Set α) (c₀ : ℝ≥0∞)
    (F : α → γ → δ_ty → ℝ≥0∞) (hF : Measurable (fun z : (α × γ) × δ_ty ↦ F z.1.1 z.1.2 z.2)) :
    (∫⁻ a in s, ∫⁻ c, c₀ * (∫⁻ d, F a c d ∂μδ) ∂μγ ∂μα) =
      c₀ * (∫⁻ a in s, ∫⁻ c, ∫⁻ d, F a c d ∂μδ ∂μγ ∂μα) := by
  have h1 : ∀ a : α,
      (∫⁻ c, c₀ * (∫⁻ d, F a c d ∂μδ) ∂μγ) = c₀ * (∫⁻ c, ∫⁻ d, F a c d ∂μδ ∂μγ) := fun a ↦ by
    have ha : Measurable (fun p_pair : γ × δ_ty ↦ F a p_pair.1 p_pair.2) :=
      hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact lintegral_const_mul c₀ (ha.lintegral_prod_right' (ν := μδ))
  simp_rw [h1]
  have hmid : Measurable (fun p_pair : α × γ ↦ ∫⁻ d, F p_pair.1 p_pair.2 d ∂μδ) :=
    hF.lintegral_prod_right' (ν := μδ)
  exact lintegral_const_mul c₀ (hmid.lintegral_prod_right' (ν := μγ))

private lemma lintegral_triple_swap_mul {α β γ δ_ty : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ_ty]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ_ty)
    [SFinite μα] [SFinite μβ] [SFinite μγ] [SFinite μδ] (s : Set α)
    (H : ((β × γ) × δ_ty) → ℝ≥0∞) (hH : Measurable H)
    (G : α × γ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ a in s, ∫⁻ c, (∫⁻ d, (∫⁻ b, H ((b, c), d) ∂μβ) * G (a, c) ∂μδ) ∂μγ ∂μα) =
      ∫⁻ d, (∫⁻ a in s, ∫⁻ c, (∫⁻ b, H ((b, c), d) ∂μβ) * G (a, c) ∂μγ ∂μα) ∂μδ := by
  let ψ : ((α × γ) × δ_ty) × β → (β × γ) × δ_ty := fun z ↦ ((z.2, z.1.1.2), z.1.2)
  have hψ : Measurable ψ :=
    (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)
  have hβ_int : Measurable (fun z : (α × γ) × δ_ty ↦ ∫⁻ b, H ((b, z.1.2), z.2) ∂μβ) :=
    (hH.comp hψ).lintegral_prod_right' (ν := μβ)
  have hg : Measurable (fun z : (α × γ) × δ_ty ↦
      (∫⁻ b, H ((b, z.1.2), z.2) ∂μβ) * G z.1) :=
    hβ_int.mul (hG.comp measurable_fst)
  exact lintegral_triple_swap μα μγ μδ s
    (fun a c d ↦ (∫⁻ b, H ((b, c), d) ∂μβ) * G (a, c)) hg

end PowerPriorHelpers

/-! ### 3. Main Sufficiency Theorems for Power Priors (Section 2.3) -/

section PowerPriorSufficiency

/-- Sufficient conditions for posterior propriety for binomial GLMMs with an improper uniform
prior on $\beta$ and improper power priors $\pi(\tau_j) \propto \tau_j^{a_j - 1}$ ($b_j = 0$). -/
theorem theosuf_binomial_powerPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) μ) :
    marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a 0 < ⊤ := by
  classical
  let F : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf μ x
  have hF_meas : Measurable F := (ProbabilityTheory.monotone_cdf μ).measurable
  have hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  let μ_aug : Measure (Fin (n + cardI3 m y) → ℝ) := Measure.pi fun _ ↦ μ
  obtain ⟨L, hL_pos, hL_bound⟩ :=
    chen_shao_norm_bound (Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z))
      (injective_mulVec_fromCols_matStarDelta hXZ) he
  let C_cho : ℝ := ∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)
  have hC_cho_nn : 0 ≤ C_cho := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let C_gam : ℝ := ∏ j : Fin r,
    (2 ^ (q j) / (a j + (q j : ℝ) / 2) + (2 * Real.pi) ^ ((q j : ℝ) / 2) / (-a j))
  have hC_gam_nn : 0 ≤ C_gam := Finset.prod_nonneg fun j _ ↦
    add_nonneg (div_nonneg (by positivity) (by linarith [ha_low j]))
      (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith [ha_high j]))
  let K₀ : ℝ := C_cho * (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * 2 ^ p * C_gam
  let R (δ : Fin (n + cardI3 m y) → ℝ) : ℝ := L * ∑ ℓ : Fin (n + cardI3 m y), |δ ℓ|
  have hR_nn : ∀ δ, 0 ≤ R δ := fun δ ↦ by dsimp [R]; positivity
  let E : Set (((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ)) :=
    {x | ∀ ℓ : Fin (n + cardI3 m y), augSign m y ℓ * ((X *ᵥ x.1.1) (augSourceIdx m y ℓ) +
      (Z *ᵥ x.1.2) (augSourceIdx m y ℓ)) ≤ augSign m y ℓ * x.2 ℓ}
  have hE_meas : MeasurableSet E := by
    have hE_eq :
        E = ⋂ ℓ : Fin (n + cardI3 m y),
          {x : ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ) |
            augSign m y ℓ * ((X *ᵥ x.1.1) (augSourceIdx m y ℓ) +
              (Z *ᵥ x.1.2) (augSourceIdx m y ℓ)) ≤ augSign m y ℓ * x.2 ℓ} := by
      ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hE_eq]
    refine MeasurableSet.iInter fun ℓ : Fin (n + cardI3 m y) ↦ measurableSet_le ?_ ?_
    · have hX_m :
          Measurable fun x : ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ) ↦
            (X *ᵥ x.1.1) (augSourceIdx m y ℓ) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun c _ ↦
          measurable_const.mul ((@measurable_pi_apply (Fin p) (fun _ ↦ ℝ) _ c).comp
            (measurable_fst.comp measurable_fst))
      have hZ_m :
          Measurable fun x : ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ) ↦
            (Z *ᵥ x.1.2) (augSourceIdx m y ℓ) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul ((@measurable_pi_apply (RandomIdx q) (fun _ ↦ ℝ) _ idx).comp
            (measurable_snd.comp measurable_fst))
      exact measurable_const.mul (hX_m.add hZ_m)
    · exact measurable_const.mul
        ((@measurable_pi_apply (Fin (n + cardI3 m y)) (fun _ ↦ ℝ) _ ℓ).comp measurable_snd)
  have hE_box : ∀ (β : Fin p → ℝ) (u : RandomIdx q → ℝ) (δ : Fin (n + cardI3 m y) → ℝ),
      ((β, u), δ) ∈ E →
        β ∈ Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc (-R δ) (R δ)) ∧
          ∀ j : Fin r, randomBlock u j ∈
            Set.pi Set.univ (fun _ : Fin (q j) ↦ Set.Icc (-R δ) (R δ)) := by
    intro β u δ hβu
    have hlin : ∀ ℓ : Fin (n + cardI3 m y),
        (Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) *ᵥ Sum.elim β u) ℓ ≤
          augSign m y ℓ * δ ℓ := by
      intro ℓ
      change (∑ col : Fin p ⊕ RandomIdx q,
        Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) ℓ col * Sum.elim β u col) ≤ _
      rw [Fintype.sum_sum_type]
      simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]
      change (matStarDelta m y X *ᵥ β) ℓ + (matStarDelta m y Z *ᵥ u) ℓ ≤ _
      rw [matStarDelta_mulVec_apply, matStarDelta_mulVec_apply, ← mul_add]
      exact hβu ℓ
    have hsum :
        ∑ ℓ : Fin (n + cardI3 m y), |augSign m y ℓ * δ ℓ| =
          ∑ ℓ : Fin (n + cardI3 m y), |δ ℓ| :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [abs_mul, abs_augSign, one_mul]
    have hcol := hL_bound (Sum.elim β u) (fun ℓ ↦ augSign m y ℓ * δ ℓ) hlin
    refine ⟨fun c _ ↦ abs_le.mp ?_, fun j m_idx _ ↦ abs_le.mp ?_⟩
    · have hc := hcol (Sum.inl c)
      rw [Sum.elim_inl, hsum] at hc
      exact hc
    · have hu := hcol (Sum.inr ⟨j, m_idx⟩)
      rw [Sum.elim_inr, hsum] at hu
      exact hu
  let gaussClosed (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
    (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
      ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2)
  have hgauss_meas : Measurable (Function.uncurry gaussClosed) := by
    unfold Function.uncurry gaussClosed
    have hnorm := measurable_randomBlockNormSq (q := q)
    fun_prop
  have hlik_meas := measurable_binomialCondLik hF_meas X Z m y
  have hG_meas : Measurable (fun p_pair : (Fin r → ℝ) × (RandomIdx q → ℝ) ↦
      ENNReal.ofReal (gaussClosed p_pair.1 p_pair.2 * gammaPowerPrior a 0 p_pair.1)) :=
    ((hgauss_meas.mul ((measurable_gammaPowerPrior a 0).comp measurable_fst))).ennreal_ofReal
  have hinner_δ : ∀ δ : Fin (n + cardI3 m y) → ℝ,
      (∫⁻ τ in posOrthant r,
        ∫⁻ u : RandomIdx q → ℝ,
          (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * 2 ^ p * C_gam) *
          ENNReal.ofReal ((R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) := by
    intro δ
    let box_β : Set (Fin p → ℝ) := Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc (-R δ) (R δ))
    let box_u (j : Fin r) : Set (Fin (q j) → ℝ) :=
      Set.pi Set.univ (fun _ : Fin (q j) ↦ Set.Icc (-R δ) (R δ))
    have hbox_β_meas : MeasurableSet box_β := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hβ_le : ∀ u : RandomIdx q → ℝ,
        (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) ≤
          ENNReal.ofReal ((2 * R δ) ^ p) *
            ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j) := by
      intro u
      have hpt : ∀ β : Fin p → ℝ,
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ) ≤
            box_β.indicator (fun _ ↦ (1 : ℝ≥0∞)) β *
              ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j) := by
        intro β
        by_cases hmem : ((β, u), δ) ∈ E
        · obtain ⟨hβ_mem, hu_mem⟩ := hE_box β u δ hmem
          have hprod1 :
              (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) = 1 :=
            Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hu_mem j) _
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hβ_mem, hprod1, mul_one]
        · rw [Set.indicator_of_notMem hmem]
          exact bot_le
      calc
        (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ))
            ≤ ∫⁻ β : Fin p → ℝ,
                box_β.indicator (fun _ ↦ (1 : ℝ≥0∞)) β *
                  ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j) :=
          lintegral_mono hpt
        _ = (∫⁻ β : Fin p → ℝ, box_β.indicator (fun _ ↦ (1 : ℝ≥0∞)) β) *
              ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j) :=
          lintegral_mul_const _ (measurable_const.indicator hbox_β_meas)
        _ = ENNReal.ofReal ((2 * R δ) ^ p) *
              ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j) := by
          rw [lintegral_indicator_const hbox_β_meas (1 : ℝ≥0∞), one_mul,
            volume_box_pi (hR_nn δ)]
    have hbox_bound := lintegral_box_powerPrior_prod hq ha_low ha_high (hR_nn δ)
    have hτ_mono :
        (∫⁻ τ in posOrthant r,
          ∫⁻ u : RandomIdx q → ℝ,
            (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
              ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) ≤
          ENNReal.ofReal ((2 * R δ) ^ p) *
            ∫⁻ τ in posOrthant r,
              ∫⁻ u : RandomIdx q → ℝ,
                (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
                ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
                  gammaPowerPrior a 0 τ) := by
      have hmid_box : Measurable (fun τ : Fin r → ℝ ↦
          ∫⁻ u : RandomIdx q → ℝ,
            (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
              ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) := by
        have hbox_u_m : ∀ j : Fin r, MeasurableSet (box_u j) := fun j ↦
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        have hprod_ind_m : Measurable (fun u : RandomIdx q → ℝ ↦
            ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) :=
          Finset.measurable_prod _ fun j _ ↦
            (measurable_const.indicator (hbox_u_m j)).comp (measurable_randomBlock j)
        exact ((hprod_ind_m.comp measurable_snd).mul hG_meas).lintegral_prod_right' (ν := volume)
      have heq_box :
          (∫⁻ τ in posOrthant r,
            ∫⁻ u : RandomIdx q → ℝ,
              (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
              ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
                gammaPowerPrior a 0 τ)) =
            ∫⁻ τ in posOrthant r,
              ∫⁻ u : RandomIdx q → ℝ,
                (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
                  ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ) := by
        refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
        refine lintegral_congr fun u ↦ ?_
        dsimp only [gaussClosed]
        rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
      rw [heq_box, ← lintegral_const_mul _ hmid_box]
      refine setLIntegral_mono' (measurableSet_posOrthant r) fun τ _ ↦ ?_
      have hτ_u_m : Measurable (fun u : RandomIdx q → ℝ ↦
          (∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) := by
        have hbox_u_m : ∀ j : Fin r, MeasurableSet (box_u j) := fun j ↦
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        have hprod_ind_m : Measurable (fun u : RandomIdx q → ℝ ↦
            ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) :=
          Finset.measurable_prod _ fun j _ ↦
            (measurable_const.indicator (hbox_u_m j)).comp (measurable_randomBlock j)
        have hG_τ : Measurable (fun u : RandomIdx q → ℝ ↦
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) :=
          ((hgauss_meas.comp ((measurable_const (a := τ)).prodMk measurable_id)).mul
            measurable_const).ennreal_ofReal
        exact hprod_ind_m.mul hG_τ
      rw [← lintegral_const_mul _ hτ_u_m]
      refine lintegral_mono fun u ↦ ?_
      calc
        (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)
            ≤ (ENNReal.ofReal ((2 * R δ) ^ p) *
                ∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
                ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ) :=
          mul_le_mul_left (hβ_le u) _
        _ = ENNReal.ofReal ((2 * R δ) ^ p) *
              ((∏ j : Fin r, (box_u j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (randomBlock u j)) *
                ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) := by
          rw [mul_assoc]
    calc
      (∫⁻ τ in posOrthant r,
        ∫⁻ u : RandomIdx q → ℝ,
          (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ))
          ≤ ENNReal.ofReal ((2 * R δ) ^ p) *
              (ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * C_gam) *
                ENNReal.ofReal ((R δ) ^ (-2 * ∑ j : Fin r, a j))) :=
        hτ_mono.trans (mul_le_mul_right hbox_bound _)
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * 2 ^ p * C_gam) *
            ENNReal.ofReal ((R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) := by
        rw [← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) (hR_nn δ)) p),
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (hR_nn δ)) p)
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) hC_gam_nn)),
          ← ENNReal.ofReal_mul (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) hC_gam_nn)]
        refine congrArg ENNReal.ofReal ?_
        rw [mul_pow]
        have hrpow_eq := rpow_nat_mul_prod_rpow_neg_two (p := p) ha_high (hR_nn δ)
        have hrpow0 := rpow_nat_mul_prod_rpow_neg_two (p := 0) ha_high (hR_nn δ)
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub] at hrpow0
        calc
          2 ^ p * (R δ) ^ p *
              ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * C_gam) *
              (R δ) ^ (-2 * ∑ j : Fin r, a j)
              = (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * 2 ^ p * C_gam *
                  ((R δ) ^ p * (R δ) ^ (-2 * ∑ j : Fin r, a j)) := by ring
          _ = (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * 2 ^ p * C_gam *
                (R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j) := by
            rw [show -2 * ∑ j : Fin r, a j = -(2 * ∑ j : Fin r, a j) by ring, ← hrpow0, hrpow_eq]
  have houter_le :
      marginalConstBinomial F X Z m y a 0 ≤
        ENNReal.ofReal K₀ *
          ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
            ENNReal.ofReal ((R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) ∂μ_aug := by
    rw [marginalConstBinomial_apply, marginalConstBinomialWithPrior_apply]
    have hg_eq :
        (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (binomialCondLik F X Z m y β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
            gammaPowerPrior a 0 τ)) =
          ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
            ENNReal.ofReal (binomialCondLik F X Z m y β u *
              (gaussClosed τ u * gammaPowerPrior a 0 τ)) := by
      refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
      refine lintegral_congr fun β ↦ lintegral_congr fun u ↦ ?_
      dsimp only [gaussClosed]
      rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u, mul_assoc]
    have hstep1 :
        (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (binomialCondLik F X Z m y β u *
            (gaussClosed τ u * gammaPowerPrior a 0 τ))) ≤
          ∫⁻ τ in posOrthant r, ∫⁻ u : RandomIdx q → ℝ,
            ENNReal.ofReal C_cho *
              ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
                  ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ) ∂μ_aug := by
      refine setLIntegral_mono' (measurableSet_posOrthant r) fun τ _ ↦ ?_
      have hβu_m :
          Measurable (Function.uncurry fun (β : Fin p → ℝ) (u : RandomIdx q → ℝ) ↦
            ENNReal.ofReal (binomialCondLik F X Z m y β u *
              (gaussClosed τ u * gammaPowerPrior a 0 τ))) :=
        (hlik_meas.mul ((hgauss_meas.comp ((measurable_const (a := τ)).prodMk measurable_snd)).mul
          measurable_const)).ennreal_ofReal
      rw [lintegral_lintegral_swap hβu_m.aemeasurable]
      refine lintegral_mono fun u ↦ ?_
      have hβ_lik_m : Measurable fun β : Fin p → ℝ ↦
          ENNReal.ofReal (binomialCondLik F X Z m y β u) :=
        (hlik_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      have hE_ind_m : Measurable (fun q_pair : (Fin p → ℝ) × (Fin (n + cardI3 m y) → ℝ) ↦
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((q_pair.1, u), q_pair.2)) :=
        (measurable_const.indicator hE_meas).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      have hprod_eq :
          (∫⁻ β : Fin p → ℝ,
            ENNReal.ofReal (binomialCondLik F X Z m y β u *
              (gaussClosed τ u * gammaPowerPrior a 0 τ))) =
            (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) *
              ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ) := by
        rw [← lintegral_mul_const _ hβ_lik_m]
        refine lintegral_congr fun β ↦ ?_
        exact ENNReal.ofReal_mul (binomialCondLik_nonneg hF_Icc X Z m y β u)
      rw [hprod_eq]
      calc
        (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) *
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)
            ≤ (ENNReal.ofReal C_cho *
                ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                  (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) ∂μ_aug) *
                ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ) := by
          refine mul_le_mul_left ?_ _
          calc
            (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u))
                ≤ ∫⁻ β : Fin p → ℝ,
                    ENNReal.ofReal C_cho *
                      ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ) ∂μ_aug :=
              lintegral_mono fun β ↦ ofReal_binomialCondLik_le_lintegral_indicator μ X Z hm hy β u
            _ = ENNReal.ofReal C_cho *
                  ∫⁻ β : Fin p → ℝ,
                    ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ) ∂μ_aug :=
              lintegral_const_mul _ (hE_ind_m.lintegral_prod_right' (ν := μ_aug))
            _ = ENNReal.ofReal C_cho *
                  ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                    (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) ∂μ_aug := by
              rw [lintegral_lintegral_swap hE_ind_m.aemeasurable]
        _ = ENNReal.ofReal C_cho *
              ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
                  ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ) ∂μ_aug := by
          rw [mul_assoc, ← lintegral_mul_const _ (hE_ind_m.lintegral_prod_left' (μ := volume))]
    have hF_meas_triple :
        Measurable (fun z : ((Fin r → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ) ↦
          (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, z.1.2), z.2)) *
            ENNReal.ofReal (gaussClosed z.1.1 z.1.2 * gammaPowerPrior a 0 z.1.1)) := by
      let ψ : (((Fin r → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ)) × (Fin p → ℝ) →
          ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + cardI3 m y) → ℝ) :=
        fun z ↦ ((z.2, z.1.1.2), z.1.2)
      have hψ : Measurable ψ :=
        (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)
      exact (((measurable_const.indicator hE_meas).comp hψ).lintegral_prod_right'
        (ν := volume)).mul (hG_meas.comp measurable_fst)
    rw [hg_eq]
    calc
      (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (binomialCondLik F X Z m y β u *
          (gaussClosed τ u * gammaPowerPrior a 0 τ)))
          ≤ ENNReal.ofReal C_cho *
              ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
                (∫⁻ τ in posOrthant r,
                  ∫⁻ u : RandomIdx q → ℝ,
                    (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
                      ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) ∂μ_aug := by
        refine hstep1.trans_eq ?_
        rw [lintegral_const_mul_triple volume volume μ_aug (posOrthant r) (ENNReal.ofReal C_cho)
          (fun τ u δ ↦ (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) *
            ENNReal.ofReal (gaussClosed τ u * gammaPowerPrior a 0 τ)) hF_meas_triple,
          lintegral_triple_swap_mul volume volume volume μ_aug (posOrthant r)
            (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hE_meas)
            (fun p_pair ↦ ENNReal.ofReal (gaussClosed p_pair.1 p_pair.2 *
              gammaPowerPrior a 0 p_pair.1)) hG_meas]
      _ ≤ ENNReal.ofReal C_cho *
            ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
              ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * 2 ^ p * C_gam) *
                ENNReal.ofReal ((R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) ∂μ_aug :=
        mul_le_mul_right (lintegral_mono hinner_δ) _
      _ = ENNReal.ofReal K₀ *
            ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
              ENNReal.ofReal ((R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) ∂μ_aug := by
        have hRpow_m : Measurable (fun δ : Fin (n + cardI3 m y) → ℝ ↦
            ENNReal.ofReal ((R δ) ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j))) := by
          have hR_m : Measurable R := by
            unfold R
            exact measurable_const.mul (Finset.measurable_sum _ fun ℓ _ ↦
              (@measurable_pi_apply (Fin (n + cardI3 m y)) (fun _ ↦ ℝ) _ ℓ).norm)
          exact (hR_m.pow_const _).ennreal_ofReal
        rw [lintegral_const_mul _ hRpow_m, ← mul_assoc, ← ENNReal.ofReal_mul hC_cho_nn]
        congr 2
        dsimp only [K₀]
        ring
  have hs_nn : 0 ≤ (p : ℝ) - 2 * ∑ j : Fin r, a j := by
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hsum_np : ∑ j : Fin r, a j ≤ 0 := Finset.sum_nonpos fun j _ ↦ (ha_high j).le
    linarith
  have hmom_lt_top := lintegral_rpow_sum_abs_lt_top μ hL_pos.le hs_nn (n + cardI3 m y) hmom
  exact lt_of_le_of_lt houter_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmom_lt_top)

/-- Strict propriety $0 < c(y) < \infty$ of the binomial GLMM posterior under power priors when
the link cdf takes values in $(0, 1)$. -/
theorem isProperPosterior_binomial_powerPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF_Ioo : ∀ x, ProbabilityTheory.cdf μ x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) μ) :
    IsProperPosterior (marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a 0) :=
  ⟨marginalConstBinomial_pos_of_cdf_mem_Ioo
      (ProbabilityTheory.monotone_cdf μ).measurable hF_Ioo X Z hy a 0,
    theosuf_binomial_powerPrior hq μ X Z hm hy hXZ he ha_low ha_high hmom⟩

/-- Sufficient conditions for posterior propriety for binary GLMMs ($m_i = 1$) with an improper
uniform prior on $\beta$ and improper power priors $\pi(\tau_j) \propto \tau_j^{a_j - 1}$
($b_j = 0$, $-q_j / 2 < a_j < 0$). -/
theorem corsuf_binary_powerPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧
      e ᵥ* Matrix.fromCols (matStarBinary y X) (matStarBinary y Z) = 0)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) μ) :
    marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a 0 < ⊤ := by
  have he' : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0 := by
    rw [← matStarDelta_fromCols, exists_pos_vecMul_matStarDelta_iff_binary hm hy,
      matStarBinary_fromCols]
    exact he
  exact theosuf_binomial_powerPrior hq μ X Z (fun i ↦ by rw [hm i]; exact zero_lt_one) hy
    hXZ he' ha_low ha_high hmom

/-- Strict propriety $0 < c(y) < \infty$ of the binary GLMM posterior under power priors when the
link cdf takes values in $(0, 1)$. -/
theorem isProperPosterior_binary_powerPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF_Ioo : ∀ x, ProbabilityTheory.cdf μ x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧
      e ᵥ* Matrix.fromCols (matStarBinary y X) (matStarBinary y Z) = 0)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) μ) :
    IsProperPosterior (marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a 0) :=
  ⟨marginalConstBinomial_pos_of_cdf_mem_Ioo
      (ProbabilityTheory.monotone_cdf μ).measurable hF_Ioo X Z hy a 0,
    corsuf_binary_powerPrior hq μ X Z hm hy hXZ he ha_low ha_high hmom⟩

/-- Sufficient conditions for posterior propriety for Poisson GLMMs with the log link, an improper
uniform prior on $\beta$, and power priors $\pi(\tau_j) \propto \tau_j^{a_j - 1}$ ($b_j = 0$,
$-q_j / 2 < a_j < 0$). -/
theorem suf_poisson_powerPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta (poissonPseudoTrials y) y X)
        (matStarDelta (poissonPseudoTrials y) y Z) = 0)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0) :
    marginalConstPoisson X Z y a 0 < ⊤ := by
  obtain ⟨C, hC_nn, hC_le⟩ := poissonCondLik_le_const_mul_binomialCondLik X Z y
  have hs_nn : 0 ≤ (p : ℝ) - 2 * ∑ j : Fin r, a j := by
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hsum_np : ∑ j : Fin r, a j ≤ 0 := Finset.sum_nonpos fun j _ ↦ (ha_high j).le
    linarith
  have hmom := integrable_abs_rpow_logisticMeasure hs_nn
  have hbin := theosuf_binomial_powerPrior hq logisticMeasure X Z (poissonPseudoTrials_pos y)
    (le_poissonPseudoTrials y) hXZ he ha_low ha_high hmom
  have hlik_b :=
    measurable_binomialCondLik (ProbabilityTheory.monotone_cdf logisticMeasure).measurable
      X Z (poissonPseudoTrials y) y
  have hle : marginalConstPoisson X Z y a 0 ≤
      ENNReal.ofReal C * marginalConstBinomial
        (fun x ↦ ProbabilityTheory.cdf logisticMeasure x) X Z (poissonPseudoTrials y) y a 0 :=
    marginalConst_le_of_condLik_le hlik_b hC_nn hC_le
      (measurable_gammaPowerPrior a 0) (fun _ hτ ↦ (gammaPowerPrior_pos a 0 hτ).le)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbin)

/-- Strict propriety $0 < c(y) < \infty$ of the Poisson GLMM posterior under power priors. -/
theorem isProperPosterior_poisson_powerPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta (poissonPseudoTrials y) y X)
        (matStarDelta (poissonPseudoTrials y) y Z) = 0)
    {a : Fin r → ℝ} (ha_low : ∀ j, -(q j : ℝ) / 2 < a j) (ha_high : ∀ j, a j < 0) :
    IsProperPosterior (marginalConstPoisson X Z y a 0) :=
  ⟨marginalConstPoisson_pos X Z y a 0, suf_poisson_powerPrior hq X Z y hXZ he ha_low ha_high⟩

end PowerPriorSufficiency

/-! ### 4. Posterior Propriety under Approximate Jeffreys' Prior (Section 4.1) -/

section JeffreysPropriety

/-- Monotonicity of the marginal normalizing constant with respect to pointwise prior domination
$\pi_1(\tau) \le C \pi_2(\tau)$ on $\mathbb{R}_+^r$. -/
lemma marginalConst_le_of_prior_le {p r : ℕ} {q : Fin r → ℕ}
    {lik : (Fin p → ℝ) → (RandomIdx q → ℝ) → ℝ}
    (hlik_meas : Measurable (Function.uncurry lik)) (hlik_nn : ∀ β u, 0 ≤ lik β u)
    {π₁ π₂ : (Fin r → ℝ) → ℝ} (hπ₂_meas : Measurable π₂)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ τ ∈ posOrthant r, π₁ τ ≤ C * π₂ τ) :
    (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
      ENNReal.ofReal (lik β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π₁ τ)) ≤
      ENNReal.ofReal C *
        (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (lik β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π₂ τ)) := by
  let gaussClosed (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
    (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
      ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2)
  have hgauss_meas : Measurable (Function.uncurry gaussClosed) := by
    unfold Function.uncurry gaussClosed
    have hnorm := measurable_randomBlockNormSq (q := q)
    fun_prop
  let g₂ (τ : Fin r → ℝ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (lik β u * gaussClosed τ u * π₂ τ)
  have hg₂_meas : Measurable (fun x : ((Fin r → ℝ) × (Fin p → ℝ)) × (RandomIdx q → ℝ) ↦
      g₂ x.1.1 x.1.2 x.2) :=
    Measurable.ennreal_ofReal
      (((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (hπ₂_meas.comp (measurable_fst.comp measurable_fst)))
  have hmid_meas := hg₂_meas.lintegral_prod_right' (ν := volume)
  have hout_meas := hmid_meas.lintegral_prod_right' (ν := volume)
  have hrhs_eq :
      (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (lik β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π₂ τ)) =
        ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, g₂ τ β u := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    refine lintegral_congr fun β ↦ lintegral_congr fun u ↦ ?_
    simp only [g₂, gaussClosed]
    rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
  rw [hrhs_eq, ← lintegral_const_mul _ hout_meas]
  refine setLIntegral_mono' (measurableSet_posOrthant r) fun τ hτ ↦ ?_
  have hτ_inner : Measurable (fun z : (Fin p → ℝ) × (RandomIdx q → ℝ) ↦ g₂ τ z.1 z.2) :=
    hg₂_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [← lintegral_const_mul _ (hτ_inner.lintegral_prod_right' (ν := volume))]
  refine lintegral_mono fun β ↦ ?_
  have hτβ_meas : Measurable (fun u : RandomIdx q → ℝ ↦ g₂ τ β u) :=
    hg₂_meas.comp ((measurable_const (a := (τ, β))).prodMk measurable_id)
  rw [← lintegral_const_mul (ENNReal.ofReal C) hτβ_meas]
  refine lintegral_mono fun u ↦ ?_
  have hτj := (mem_posOrthant τ).mp hτ
  have hgauss_nn : 0 ≤ gaussClosed τ u := by
    simp only [gaussClosed]
    rw [← multivariateGaussianPDFReal_blockDiagCov q hτj u]
    exact multivariateGaussianPDFReal_nonneg _ _ _
  have h1 :
      lik β u * multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π₁ τ ≤
        C * (lik β u * gaussClosed τ u * π₂ τ) := by
    rw [multivariateGaussianPDFReal_blockDiagCov q hτj u]
    calc
      lik β u * gaussClosed τ u * π₁ τ
          ≤ lik β u * gaussClosed τ u * (C * π₂ τ) :=
        mul_le_mul_of_nonneg_left (hle τ hτ) (mul_nonneg (hlik_nn β u) hgauss_nn)
      _ = C * (lik β u * gaussClosed τ u * π₂ τ) := by ring
  exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_mul hC)

/-- Measurability of the approximate independence Jeffreys' prior `approxJeffreysPrior q c`. -/
@[fun_prop]
lemma measurable_approxJeffreysPrior {r : ℕ} (q : Fin r → ℕ)
    (c : (i : Fin r) → Fin (q i) → ℝ) :
    Measurable (approxJeffreysPrior q c) := by
  have heq : approxJeffreysPrior q c = fun τ : Fin r → ℝ ↦
      ∏ i : Fin r, Real.sqrt ((q i : ℝ) * τ i ^ (-2 : ℤ) / 2 -
        ∑ m : Fin (q i), (τ i + c i m) ^ (-2 : ℤ) / 2) := rfl
  rw [heq]
  fun_prop

/-- Finiteness $c(y) < \infty$ of the marginal normalizing constant for binomial GLMMs under the
approximate independence Jeffreys' prior $\pi_J(\beta, \tau)$. -/
theorem suf_binomial_approxJeffreysPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0)
    {c : (i : Fin r) → Fin (q i) → ℝ} (hc : ∀ (i : Fin r) (m_idx : Fin (q i)), 0 ≤ c i m_idx)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) + (r : ℝ) / 2)) μ) :
    marginalConstBinomialWithPrior (fun x ↦ ProbabilityTheory.cdf μ x)
      X Z m y (approxJeffreysPrior q c) < ⊤ := by
  let a : Fin r → ℝ := fun _ ↦ -(1 : ℝ) / 4
  have ha_low : ∀ j : Fin r, -(q j : ℝ) / 2 < a j := fun j ↦ by
    have hqj : (1 : ℝ) ≤ (q j : ℝ) := Nat.one_le_cast.mpr (hq j)
    dsimp [a]; linarith
  have ha_high : ∀ j : Fin r, a j < 0 := fun _ ↦ by dsimp [a]; norm_num
  have hmom_a : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) - 2 * ∑ j : Fin r, a j)) μ := by
    have hexp : (p : ℝ) - 2 * ∑ j : Fin r, a j = (p : ℝ) + (r : ℝ) / 2 := by
      simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simpa only [hexp] using hmom
  have hpow := theosuf_binomial_powerPrior hq μ X Z hm hy hXZ he ha_low ha_high hmom_a
  let C_J : ℝ := ∏ i : Fin r, (∑ m_idx : Fin (q i), Real.sqrt (c i m_idx) / 2) ^ ((1 : ℝ) / 2)
  have hCJ_nn : 0 ≤ C_J := Finset.prod_nonneg fun i _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun m_idx _ ↦ by positivity) _
  have hprior_le : ∀ τ ∈ posOrthant r, approxJeffreysPrior q c τ ≤ C_J * gammaPowerPrior a 0 τ := by
    intro τ hτ
    have h := approxJeffreysPrior_le q hc ((mem_posOrthant τ).mp hτ)
    refine h.trans_eq ?_
    congr 1
    rw [gammaPowerPrior_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [a, Pi.zero_apply, mul_zero, Real.exp_zero, mul_one]
  have hlik_m := measurable_binomialCondLik (ProbabilityTheory.monotone_cdf μ).measurable X Z m y
  have hlik_nn := binomialCondLik_nonneg
    (fun x ↦ ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩) X Z m y
  rw [marginalConstBinomialWithPrior_apply]
  have hle := marginalConst_le_of_prior_le hlik_m hlik_nn
    (measurable_gammaPowerPrior a 0) hCJ_nn hprior_le
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpow)

/-- Strict propriety $0 < c(y) < \infty$ of the binomial GLMM posterior under the approximate
independence Jeffreys' prior $\pi_J(\beta, \tau)$ when the link cdf takes values in $(0, 1)$
and every random-effect block has at least one strictly positive precision-shift coefficient. -/
theorem isProperPosterior_binomial_approxJeffreysPrior {n p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF_Ioo : ∀ x, ProbabilityTheory.cdf μ x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0)
    {c : (i : Fin r) → Fin (q i) → ℝ} (hc : ∀ (i : Fin r) (m_idx : Fin (q i)), 0 ≤ c i m_idx)
    (hc_pos : ∀ i : Fin r, ∃ m_idx : Fin (q i), 0 < c i m_idx)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ ((p : ℝ) + (r : ℝ) / 2)) μ) :
    IsProperPosterior (marginalConstBinomialWithPrior (fun x ↦ ProbabilityTheory.cdf μ x)
      X Z m y (approxJeffreysPrior q c)) := by
  refine ⟨marginalConstBinomialWithPrior_pos (ProbabilityTheory.monotone_cdf μ).measurable
      hF_Ioo X Z hy (measurable_approxJeffreysPrior q c) ?_,
    suf_binomial_approxJeffreysPrior hq μ X Z hm hy hXZ he hc hmom⟩
  intro τ hτ
  rw [approxJeffreysPrior_def]
  exact Finset.prod_pos fun i _ ↦
    approxJeffreysComponent_pos (q i) (hc i) (hc_pos i) ((mem_posOrthant τ).mp hτ i)

private lemma exists_Z_entry_ne_zero_of_injective {n p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec) (i : Fin r) :
    ∃ (m_idx : Fin (q i)) (k : Fin n), Z k ⟨i, m_idx⟩ ≠ 0 := by
  let m_idx : Fin (q i) := ⟨0, hq i⟩
  refine ⟨m_idx, ?_⟩
  by_contra! hzero
  let v : Fin p ⊕ RandomIdx q → ℝ := Pi.single (Sum.inr ⟨i, m_idx⟩) 1
  have hv0 : (Matrix.fromCols X Z).mulVec v = (Matrix.fromCols X Z).mulVec 0 := by
    ext k
    rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hX : ∑ c : Fin p, Matrix.fromCols X Z k (Sum.inl c) * v (Sum.inl c) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [v]
    have hZ : ∑ idx : RandomIdx q, Matrix.fromCols X Z k (Sum.inr idx) * v (Sum.inr idx) = 0 := by
      rw [Finset.sum_eq_single ⟨i, m_idx⟩]
      · simp [v, hzero k]
      · intro idx _ hne
        have hne' : (Sum.inr idx : Fin p ⊕ RandomIdx q) ≠ Sum.inr ⟨i, m_idx⟩ :=
          fun h ↦ hne (Sum.inr.inj h)
        simp [v, Pi.single_eq_of_ne hne']
      · intro hnotmem
        exact absurd (Finset.mem_univ _) hnotmem
    rw [hX, hZ, add_zero]
  have hv : v = 0 := hXZ hv0
  have h1 : (1 : ℝ) = 0 := by
    simpa [v] using congrFun hv (Sum.inr ⟨i, m_idx⟩)
  exact one_ne_zero h1

/-- Strict propriety $0 < c(y) < \infty$ of the canonical logistic binomial GLMM posterior under the
approximate independence Jeffreys' prior constructed from `glmJeffreysCoeff` at linear predictor
`η`. -/
theorem isProperPosterior_logistic_approxJeffreysPrior_glm {n p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0)
    (η : Fin n → ℝ) :
    IsProperPosterior (marginalConstBinomialWithPrior Real.sigmoid X Z m y
      (approxJeffreysPrior q (fun i ↦
        glmJeffreysCoeff (fun k m_idx ↦ Z k ⟨i, m_idx⟩) (deriv Real.sigmoid) η))) := by
  have hsig : (fun x ↦ ProbabilityTheory.cdf logisticMeasure x) = Real.sigmoid :=
    funext cdf_logisticMeasure
  have hmem : ∀ x, ProbabilityTheory.cdf logisticMeasure x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦ by
    rw [cdf_logisticMeasure, Set.mem_Ioo]
    exact ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩
  have hmain := isProperPosterior_binomial_approxJeffreysPrior hq logisticMeasure hmem X Z hm hy
    hXZ he (fun i m_idx ↦ glmJeffreysCoeff_logistic_nonneg (fun k idx ↦ Z k ⟨i, idx⟩) η m_idx)
    (fun i ↦ let ⟨m_idx, k, hk⟩ := exists_Z_entry_ne_zero_of_injective hq X Z hXZ i; ⟨m_idx,
      glmJeffreysCoeff_logistic_pos (Z_block := fun k idx ↦ Z k ⟨i, idx⟩) η ⟨k, hk⟩⟩)
    (integrable_abs_rpow_logisticMeasure (by positivity))
  simpa only [hsig] using hmain

/-- Strict propriety $0 < c(y) < \infty$ of the general-binomial canonical logistic GLMM posterior
under the approximate independence Jeffreys' prior constructed from `binomialLogisticJeffreysCoeff`
accounting for per-observation trial counts `m` and linear predictor `η`. -/
theorem isProperPosterior_binomial_logistic_approxJeffreysPrior_glm {n p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) = 0)
    (η : Fin n → ℝ) :
    IsProperPosterior (marginalConstBinomialWithPrior Real.sigmoid X Z m y
      (approxJeffreysPrior q (fun i ↦
        binomialLogisticJeffreysCoeff (fun k m_idx ↦ Z k ⟨i, m_idx⟩) m η))) := by
  have hsig : (fun x ↦ ProbabilityTheory.cdf logisticMeasure x) = Real.sigmoid :=
    funext cdf_logisticMeasure
  have hmem : ∀ x, ProbabilityTheory.cdf logisticMeasure x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦ by
    rw [cdf_logisticMeasure, Set.mem_Ioo]
    exact ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩
  have hmain := isProperPosterior_binomial_approxJeffreysPrior hq logisticMeasure hmem X Z hm hy
    hXZ he
    (fun i m_idx ↦ binomialLogisticJeffreysCoeff_nonneg (fun k idx ↦ Z k ⟨i, idx⟩) m η m_idx)
    (fun i ↦ let ⟨m_idx, k, hk⟩ := exists_Z_entry_ne_zero_of_injective hq X Z hXZ i; ⟨m_idx,
      binomialLogisticJeffreysCoeff_pos (Z_block := fun k idx ↦ Z k ⟨i, idx⟩) hm η ⟨k, hk⟩⟩)
    (integrable_abs_rpow_logisticMeasure (by positivity))
  simpa only [hsig] using hmain

/-- Finiteness $c(y) < \infty$ of the marginal normalizing constant for Poisson GLMMs with log link
under the approximate independence Jeffreys' prior $\pi_J(\beta, \tau)$. -/
theorem suf_poisson_approxJeffreysPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta (poissonPseudoTrials y) y X)
        (matStarDelta (poissonPseudoTrials y) y Z) = 0)
    {c : (i : Fin r) → Fin (q i) → ℝ} (hc : ∀ (i : Fin r) (m_idx : Fin (q i)), 0 ≤ c i m_idx) :
    marginalConstPoissonWithPrior X Z y (approxJeffreysPrior q c) < ⊤ := by
  let a : Fin r → ℝ := fun _ ↦ -(1 : ℝ) / 4
  have ha_low : ∀ j : Fin r, -(q j : ℝ) / 2 < a j := fun j ↦ by
    have hqj : (1 : ℝ) ≤ (q j : ℝ) := Nat.one_le_cast.mpr (hq j)
    dsimp [a]; linarith
  have ha_high : ∀ j : Fin r, a j < 0 := fun _ ↦ by dsimp [a]; norm_num
  have hpow := suf_poisson_powerPrior hq X Z y hXZ he ha_low ha_high
  let C_J : ℝ := ∏ i : Fin r, (∑ m_idx : Fin (q i), Real.sqrt (c i m_idx) / 2) ^ ((1 : ℝ) / 2)
  have hCJ_nn : 0 ≤ C_J := Finset.prod_nonneg fun i _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun m_idx _ ↦ by positivity) _
  have hprior_le : ∀ τ ∈ posOrthant r, approxJeffreysPrior q c τ ≤ C_J * gammaPowerPrior a 0 τ := by
    intro τ hτ
    have h := approxJeffreysPrior_le q hc ((mem_posOrthant τ).mp hτ)
    refine h.trans_eq ?_
    congr 1
    rw [gammaPowerPrior_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [a, Pi.zero_apply, mul_zero, Real.exp_zero, mul_one]
  have hlik_m :
      Measurable (Function.uncurry fun (β : Fin p → ℝ) (u : RandomIdx q → ℝ) ↦
        poissonCondLik X Z y β u) := by
    simp only [poissonCondLik_apply, poissonPMF_apply]
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hlin : Measurable fun x : (Fin p → ℝ) × (RandomIdx q → ℝ) ↦
        (X *ᵥ x.1) i + (Z *ᵥ x.2) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum _ fun c _ ↦
          measurable_const.mul ((measurable_pi_apply c).comp measurable_fst)).add
        (Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul ((measurable_pi_apply idx).comp measurable_snd))
    fun_prop
  rw [marginalConstPoissonWithPrior_apply]
  have hle := marginalConst_le_of_prior_le hlik_m (poissonCondLik_nonneg X Z y)
    (measurable_gammaPowerPrior a 0) hCJ_nn hprior_le
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpow)

/-- Strict propriety $0 < c(y) < \infty$ of the Poisson GLMM posterior under the approximate
independence Jeffreys' prior $\pi_J(\beta, \tau)$. -/
theorem isProperPosterior_poisson_approxJeffreysPrior {n p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta (poissonPseudoTrials y) y X)
        (matStarDelta (poissonPseudoTrials y) y Z) = 0)
    {c : (i : Fin r) → Fin (q i) → ℝ} (hc : ∀ (i : Fin r) (m_idx : Fin (q i)), 0 ≤ c i m_idx)
    (hc_pos : ∀ i : Fin r, ∃ m_idx : Fin (q i), 0 < c i m_idx) :
    IsProperPosterior (marginalConstPoissonWithPrior X Z y (approxJeffreysPrior q c)) := by
  refine ⟨marginalConstPoissonWithPrior_pos X Z y (measurable_approxJeffreysPrior q c) ?_,
    suf_poisson_approxJeffreysPrior hq X Z y hXZ he hc⟩
  intro τ hτ
  rw [approxJeffreysPrior_def]
  exact Finset.prod_pos fun i _ ↦
    approxJeffreysComponent_pos (q i) (hc i) (hc_pos i) ((mem_posOrthant τ).mp hτ i)

/-- Strict propriety $0 < c(y) < \infty$ of the canonical Poisson log-link GLMM posterior under the
approximate independence Jeffreys' prior constructed from `glmJeffreysCoeff` at linear predictor
`η`. -/
theorem isProperPosterior_poisson_approxJeffreysPrior_glm {n p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧
      e ᵥ* Matrix.fromCols (matStarDelta (poissonPseudoTrials y) y X)
        (matStarDelta (poissonPseudoTrials y) y Z) = 0)
    (η : Fin n → ℝ) :
    IsProperPosterior (marginalConstPoissonWithPrior X Z y (approxJeffreysPrior q (fun i ↦
      glmJeffreysCoeff (fun k m_idx ↦ Z k ⟨i, m_idx⟩) (deriv Real.exp) η))) :=
  isProperPosterior_poisson_approxJeffreysPrior hq X Z y hXZ he
    (fun i m_idx ↦ glmJeffreysCoeff_poisson_nonneg (fun k idx ↦ Z k ⟨i, idx⟩) η m_idx)
    (fun i ↦ let ⟨m_idx, k, hk⟩ := exists_Z_entry_ne_zero_of_injective hq X Z hXZ i; ⟨m_idx,
      glmJeffreysCoeff_poisson_pos (Z_block := fun k idx ↦ Z k ⟨i, idx⟩) η ⟨k, hk⟩⟩)

end JeffreysPropriety

end Papers.arxiv_2302_00665
