module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.Sion
public import Papers.arxiv_2306_00629.Identifiability

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Occupancy Measures, Sion Minimax, and Uniform Error Bounds

Formalization of empirical and truncated occupancy measures, IPM distances, the Sion minimax dual
(`\eqref{eq:cirl_occ_emp}`), $\ell_1$-bounded linear rewards (`\eqref{eq:reward_classes}`), and
the uniform empirical error bound (Step 1 of Theorem 5.1, `\eqref{app:eq:uniform_bound_f}`) from
Section 5 and Appendix D of Schlaginhaufen and Kamgarpour (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.empOccupancyMeasure`,
  `Papers.arxiv_2306_00629.truncOccupancyMeasure`, `Papers.arxiv_2306_00629.iidTrajMeasure`:
  empirical and truncated occupancy measures and i.i.d. trajectory sampling measure.
- `Papers.arxiv_2306_00629.sum_abs_occupancyMeasure_sub_truncOccupancyMeasure`,
  `Papers.arxiv_2306_00629.integral_inner_empOccupancyMeasure_eq`: $\ell_1$ truncation error
  $\gamma^{T+1}$ and empirical feature unbiasedness.
- `Papers.arxiv_2306_00629.ipmDist`, `Papers.arxiv_2306_00629.l1BoundedLinearRewards`,
  `Papers.arxiv_2306_00629.ipmDist_l1BoundedLinearRewards_eq`: IPM distance and its $\ell_\infty$
  feature-matching identity on $\mathcal{R}^{\|\cdot\|_1}$.
- `Papers.arxiv_2306_00629.exists_isSaddlePointOn_irlGap`,
  `Papers.arxiv_2306_00629.sion_minimax_irl_eq`: Sion minimax saddle-point existence and
  occupancy-matching equivalence (`\eqref{eq:cirl_occ_emp}`).
- `Papers.arxiv_2306_00629.featInfBound`,
  `Papers.arxiv_2306_00629.uniform_l1LinearReward_empOccupancy_bound`,
  `Papers.arxiv_2306_00629.uniform_irlGap_emp_error_bound`: uniform Hoeffding plus truncation
  error bound (`\eqref{app:eq:uniform_bound_f}`).

## Source correspondence

- Section 5 (`\label{sec:finite_sample}`, `\eqref{eq:cirl_occ_emp}`, `\eqref{eq:reward_classes}`):
  `empOccupancyMeasure`, `ipmDist`, `l1BoundedLinearRewards`, `ipmDist_l1BoundedLinearRewards_eq`,
  `exists_isSaddlePointOn_irlGap`, `sion_minimax_irl_eq`, `sion_minimax_irl_l1_eq`.
- Appendix D (`\label{app:sec:sample_complexity}`, `\eqref{app:eq:uniform_bound_f}`):
  `truncOccupancyMeasure`, `sum_abs_occupancyMeasure_sub_truncOccupancyMeasure`, `iidTrajMeasure`,
  `integral_inner_empOccupancyMeasure_eq`, `featInfBound`,
  `uniform_l1LinearReward_empOccupancy_bound`, `uniform_irlGap_emp_error_bound`.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Empirical and Truncated Occupancy Measures -/

section EmpiricalOccupancy
variable {S A D : Type*}

/-- Empirical discounted occupancy measure $\hat{\boldsymbol{\mu}}^E_{\mathcal{D}}(s, a) =
\frac{1 - \gamma}{N} \sum_{i=1}^N \sum_{t=0}^T \gamma^t \mathbf{1}(s_t^i = s, a_t^i = a)$. -/
def empOccupancyMeasure (γ : ℝ) {N T : ℕ}
    (D : Fin N → Fin (T + 1) → S × A) : EuclideanSpace ℝ (S × A) :=
  ((1 - γ) / (N : ℝ)) • toEuclid fun sa : S × A ↦
    ∑ i : Fin N, ∑ t : Fin (T + 1), @ite ℝ (D i t = sa) (Classical.propDecidable _) (γ ^ t.1) 0

/-- Definitional unfolding of `empOccupancyMeasure`. -/
lemma empOccupancyMeasure_def (γ : ℝ) {N T : ℕ}
    (D : Fin N → Fin (T + 1) → S × A) : empOccupancyMeasure γ D = ((1 - γ) / (N : ℝ)) •
      toEuclid fun sa : S × A ↦ ∑ i : Fin N, ∑ t : Fin (T + 1),
        @ite ℝ (D i t = sa) (Classical.propDecidable _) (γ ^ t.1) 0 := rfl

/-- Coordinate evaluation of `empOccupancyMeasure`. -/
@[simp, grind =] lemma empOccupancyMeasure_apply [DecidableEq S] [DecidableEq A] (γ : ℝ) {N T : ℕ}
    (D : Fin N → Fin (T + 1) → S × A) (sa : S × A) :
    empOccupancyMeasure γ D sa = ((1 - γ) / (N : ℝ)) *
      ∑ i : Fin N, ∑ t : Fin (T + 1), if D i t = sa then γ ^ t.1 else 0 := by
  classical
  simp only [empOccupancyMeasure_def, PiLp.smul_apply, smul_eq_mul, toEuclid_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : D i t = sa <;> simp [h]

/-- Inner product of any vector with `empOccupancyMeasure γ D`. -/
lemma inner_empOccupancyMeasure_eq [Fintype S] [Fintype A] (γ : ℝ) {N T : ℕ}
    (h : EuclideanSpace ℝ (S × A)) (D : Fin N → Fin (T + 1) → S × A) :
    ⟪h, empOccupancyMeasure γ D⟫_ℝ =
      ((1 - γ) / (N : ℝ)) * ∑ i : Fin N, ∑ t : Fin (T + 1), γ ^ t.1 * h (D i t) := by
  classical
  rw [empOccupancyMeasure_def, real_inner_smul_right, inner_euclid_eq_sum]; congr 1
  simp only [toEuclid_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht (sa : S × A) : h sa * (@ite ℝ (D i t = sa) (Classical.propDecidable _) (γ ^ t.1) 0) =
      if D i t = sa then γ ^ t.1 * h sa else 0 := by
    by_cases heq : D i t = sa <;> simp [heq, mul_comm]
  simp_rw [ht, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Nonnegativity of `empOccupancyMeasure γ D` for $0 \le \gamma \le 1$. -/
lemma empOccupancyMeasure_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {N T : ℕ} (D : Fin N → Fin (T + 1) → S × A) (sa : S × A) :
    0 ≤ empOccupancyMeasure γ D sa := by
  classical
  rw [empOccupancyMeasure_apply]
  refine mul_nonneg (div_nonneg (sub_nonneg.2 hγ₁) (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun t _ ↦ ?_)
  split_ifs <;> [exact pow_nonneg hγ₀ t.1; exact le_rfl]

private lemma geom_fin_sum_eq (γ : ℝ) (T : ℕ) :
    (1 - γ) * ∑ t : Fin (T + 1), γ ^ t.1 = 1 - γ ^ (T + 1) := by
  rw [Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  have hsub (t : ℕ) : (1 - γ) * γ ^ t = γ ^ t - γ ^ (t + 1) := by rw [pow_succ]; ring
  simp_rw [hsub]
  simpa [pow_zero] using Finset.sum_range_sub' (fun t ↦ γ ^ t) (T + 1)

/-- Total mass of `empOccupancyMeasure γ D` is at most $1$ for $\gamma \in [0, 1)$. -/
lemma sum_empOccupancyMeasure_le_one [Fintype S] [Fintype A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {N T : ℕ} (D : Fin N → Fin (T + 1) → S × A) :
    ∑ sa : S × A, empOccupancyMeasure γ D sa ≤ 1 := by
  have h1 := inner_empOccupancyMeasure_eq γ (onesVec (S × A)) D
  simp only [inner_onesVec_left, onesVec_apply, mul_one] at h1; rw [h1]
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hdiv : (1 - γ) / (N : ℝ) * ((N : ℝ) * ∑ t : Fin (T + 1), γ ^ t.1) =
        (1 - γ) * ∑ t : Fin (T + 1), γ ^ t.1 := by field_simp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiv,
      geom_fin_sum_eq γ T]
    exact sub_le_self _ (pow_nonneg hγ₀ _)

/-- Truncated $T$-step expected occupancy measure $\boldsymbol{\mu}^{\boldsymbol{\pi}}_T$. -/
def truncOccupancyMeasure (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (π : S → PMF A) (T : ℕ) : EuclideanSpace ℝ (S × A) :=
  (1 - γ) • toEuclid fun sa : S × A ↦ ∑ t : Fin (T + 1), γ ^ t.1 * (stepPMF P ν₀ π t.1 sa).toReal

/-- Definitional unfolding of `truncOccupancyMeasure`. -/
lemma truncOccupancyMeasure_def (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (π : S → PMF A) (T : ℕ) : truncOccupancyMeasure P ν₀ γ π T = (1 - γ) • toEuclid fun sa : S × A ↦
      ∑ t : Fin (T + 1), γ ^ t.1 * (stepPMF P ν₀ π t.1 sa).toReal := rfl

/-- Coordinate evaluation of `truncOccupancyMeasure`. -/
@[simp, grind =] lemma truncOccupancyMeasure_apply (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (π : S → PMF A) (T : ℕ) (sa : S × A) :
    truncOccupancyMeasure P ν₀ γ π T sa =
      (1 - γ) * ∑ t : Fin (T + 1), γ ^ t.1 * (stepPMF P ν₀ π t.1 sa).toReal := rfl

/-- Inner product of any vector with `truncOccupancyMeasure P ν₀ γ π T`. -/
lemma inner_truncOccupancyMeasure_eq [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (π : S → PMF A) (T : ℕ) (h : EuclideanSpace ℝ (S × A)) :
    ⟪h, truncOccupancyMeasure P ν₀ γ π T⟫_ℝ = (1 - γ) * ∑ t : Fin (T + 1), γ ^ t.1 *
      ∑ sa : S × A, (stepPMF P ν₀ π t.1 sa).toReal * h sa := by
  rw [truncOccupancyMeasure_def, real_inner_smul_right, inner_euclid_eq_sum]; congr 1
  simp only [toEuclid_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun sa _ ↦ by ring

private lemma summable_geom_stepPMF (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * (stepPMF P ν₀ π t sa).toReal) :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) ENNReal.toReal_nonneg)
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ t)
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)))
    (summable_geometric_of_lt_one hγ₀ hγ₁)

/-- Exact $\ell_1$ truncation tail identity: for $\gamma \in [0, 1)$,
$\|\boldsymbol{\mu}^{\boldsymbol{\pi}} - \boldsymbol{\mu}^{\boldsymbol{\pi}}_T\|_1 =
\gamma^{T + 1}$. -/
theorem sum_abs_occupancyMeasure_sub_truncOccupancyMeasure [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (T : ℕ) : ∑ sa : S × A,
      |(occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T) sa| = γ ^ (T + 1) := by
  have hsum := summable_geom_stepPMF P ν₀ hγ₀ hγ₁ π
  have hdiff (sa : S × A) :
      (occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T) sa =
        (1 - γ) * ∑' k : ℕ, γ ^ (k + (T + 1)) * (stepPMF P ν₀ π (k + (T + 1)) sa).toReal := by
    rw [PiLp.sub_apply, occupancyMeasure_apply_eq_tsum, truncOccupancyMeasure_apply,
      Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ γ ^ t * (stepPMF P ν₀ π t sa).toReal),
      ← (hsum sa).sum_add_tsum_nat_add (T + 1)]; ring
  have hnn (sa : S × A) :
      0 ≤ (occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T) sa :=
    hdiff sa ▸ mul_nonneg (sub_nonneg.2 hγ₁.le)
      (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ₀ _) ENNReal.toReal_nonneg)
  calc
    ∑ sa : S × A, |(occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T) sa|
      = (1 - γ) * ∑ sa : S × A,
          ∑' k : ℕ, γ ^ (k + (T + 1)) * (stepPMF P ν₀ π (k + (T + 1)) sa).toReal := by
          simp_rw [abs_of_nonneg (hnn _), hdiff, ← Finset.mul_sum]
    _ = (1 - γ) * ∑' k : ℕ, ∑ sa : S × A,
          γ ^ (k + (T + 1)) * (stepPMF P ν₀ π (k + (T + 1)) sa).toReal := by
          rw [(Summable.tsum_finsetSum fun sa _ ↦ (summable_nat_add_iff (T + 1)).2 (hsum sa)).symm]
    _ = (1 - γ) * ∑' k : ℕ, γ ^ (T + 1) * γ ^ k := by
          congr 1; refine tsum_congr fun k ↦ ?_
          rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, pow_add, mul_comm (γ ^ k)]
    _ = γ ^ (T + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁, mul_left_comm,
            mul_inv_cancel₀ (sub_ne_zero.2 hγ₁.ne'), mul_one]

/-- Inner-product truncation bound: if $|h(s, a)| \le R$, then $|\langle \mathbf{h},
\boldsymbol{\mu}^{\boldsymbol{\pi}} - \boldsymbol{\mu}^{\boldsymbol{\pi}}_T \rangle| \le
R \gamma^{T+1}$. -/
lemma abs_inner_occupancyMeasure_sub_truncOccupancyMeasure_le [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (T : ℕ) (h : EuclideanSpace ℝ (S × A)) {R : ℝ} (hR : ∀ sa, |h sa| ≤ R) :
    |⟪h, occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T⟫_ℝ| ≤
      R * γ ^ (T + 1) := by
  rw [inner_euclid_eq_sum]
  calc |∑ sa : S × A,
          h sa * (occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T) sa|
    _ ≤ ∑ sa : S × A, R *
          |(occupancyMeasure P ν₀ hγ₀ hγ₁ π - truncOccupancyMeasure P ν₀ γ π T) sa| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun sa _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hR sa) (abs_nonneg _)
    _ = R * γ ^ (T + 1) := by
          rw [← Finset.mul_sum, sum_abs_occupancyMeasure_sub_truncOccupancyMeasure]

/-- Product probability measure $\mathbb{P}_{\boldsymbol{\nu}_0}^{\boldsymbol{\pi}, N, T}$
over $N$ i.i.d. trajectories of length $T + 1$. -/
def iidTrajMeasure [MeasurableSpace S] [MeasurableSpace A] (P : S → A → PMF S) (ν₀ : PMF S)
    (π : S → PMF A) (N T : ℕ) : Measure (Fin N → Fin (T + 1) → S × A) :=
  Measure.pi fun _ : Fin N ↦ (trajPMF P ν₀ π T).toMeasure

/-- Definitional unfolding of `iidTrajMeasure`. -/
lemma iidTrajMeasure_def [MeasurableSpace S] [MeasurableSpace A] (P : S → A → PMF S) (ν₀ : PMF S)
    (π : S → PMF A) (N T : ℕ) :
    iidTrajMeasure P ν₀ π N T = Measure.pi fun _ : Fin N ↦ (trajPMF P ν₀ π T).toMeasure := rfl

/-- `iidTrajMeasure P ν₀ π N T` is a probability measure. -/
instance instIsProbabilityMeasureIidTrajMeasure [MeasurableSpace S] [MeasurableSpace A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) (N T : ℕ) :
    IsProbabilityMeasure (iidTrajMeasure P ν₀ π N T) := by rw [iidTrajMeasure_def]; infer_instance

private def trajFeat (γ : ℝ) {T : ℕ} (h : EuclideanSpace ℝ (S × A))
    (ω : Fin (T + 1) → S × A) : ℝ := (1 - γ) * ∑ t : Fin (T + 1), γ ^ t.1 * h (ω t)

private lemma integral_trajFeat_eq [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (π : S → PMF A) (T : ℕ)
    (h : EuclideanSpace ℝ (S × A)) :
    ∫ ω, trajFeat γ h ω ∂(trajPMF P ν₀ π T).toMeasure =
      ⟪h, truncOccupancyMeasure P ν₀ γ π T⟫_ℝ := by
  simp only [trajFeat]
  rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    inner_truncOccupancyMeasure_eq]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [integral_const_mul]; congr 1
  have hmap : (∫ ω : Fin (T + 1) → S × A, h (ω t) ∂(trajPMF P ν₀ π T).toMeasure) =
      ∫ sa : S × A, h sa ∂((trajPMF P ν₀ π T).toMeasure.map fun ω ↦ ω t) :=
    (integral_map (measurable_pi_apply t).aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable h))).symm
  rw [hmap, PMF.toMeasure_map (fun ω ↦ ω t) (trajPMF P ν₀ π T) (measurable_pi_apply t),
    trajPMF_map_coord, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun sa _ ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton sa), smul_eq_mul]

/-- Unbiasedness of empirical feature expectations for $N > 0$:
$\mathbb{E}[\langle \mathbf{h}, \hat{\boldsymbol{\mu}}_{\mathcal{D}} \rangle] =
\langle \mathbf{h}, \boldsymbol{\mu}^{\boldsymbol{\pi}}_T \rangle$. -/
theorem integral_inner_empOccupancyMeasure_eq [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (π : S → PMF A) {N T : ℕ} (hN : 0 < N)
    (h : EuclideanSpace ℝ (S × A)) :
    ∫ D, ⟪h, empOccupancyMeasure γ D⟫_ℝ ∂(iidTrajMeasure P ν₀ π N T) =
      ⟪h, truncOccupancyMeasure P ν₀ γ π T⟫_ℝ := by
  have heq : (fun D : Fin N → Fin (T + 1) → S × A ↦ ⟪h, empOccupancyMeasure γ D⟫_ℝ) =
      fun D ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, trajFeat γ h (D i) := funext fun D ↦ by
    rw [inner_empOccupancyMeasure_eq]; simp only [trajFeat, ← Finset.mul_sum]; ring
  rw [heq, integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm (i : Fin N) :
      ∫ D : Fin N → Fin (T + 1) → S × A, trajFeat γ h (D i) ∂(iidTrajMeasure P ν₀ π N T) =
        ⟪h, truncOccupancyMeasure P ν₀ γ π T⟫_ℝ := by
    have hmap : ∫ D : Fin N → Fin (T + 1) → S × A, trajFeat γ h (D i)
        ∂(iidTrajMeasure P ν₀ π N T) =
        ∫ ω, trajFeat γ h ω ∂((iidTrajMeasure P ν₀ π N T).map (fun D ↦ D i)) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_countable (trajFeat γ h)))).symm
    rw [hmap, iidTrajMeasure_def, (measurePreserving_eval _ i).map_eq]
    exact integral_trajFeat_eq P ν₀ γ π T h
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]

end EmpiricalOccupancy

/-! ### Integral Probability Metrics, Bounded Linear Rewards, and Sion Minimax -/

section IPMAndSion
variable {S A K D : Type*}

/-- Integral probability metric distance $\delta_{\mathcal{R}}(\boldsymbol{\mu},
\hat{\boldsymbol{\mu}}) = \sup_{\mathbf{r} \in \mathcal{R}} \langle \mathbf{r},
\hat{\boldsymbol{\mu}} - \boldsymbol{\mu} \rangle$. -/
def ipmDist [Fintype S] [Fintype A] (R : Set (EuclideanSpace ℝ (S × A)))
    (μ μHat : EuclideanSpace ℝ (S × A)) : ℝ := sSup ((fun r ↦ ⟪r, μHat - μ⟫_ℝ) '' R)

/-- Definitional unfolding of `ipmDist`. -/
lemma ipmDist_def [Fintype S] [Fintype A] (R : Set (EuclideanSpace ℝ (S × A)))
    (μ μHat : EuclideanSpace ℝ (S × A)) :
    ipmDist R μ μHat = sSup ((fun r ↦ ⟪r, μHat - μ⟫_ℝ) '' R) := rfl

/-- Boundedness of the image defining `ipmDist` when $\mathcal{R}$ is compact. -/
lemma bddAbove_ipmDist_image [Fintype S] [Fintype A] {R : Set (EuclideanSpace ℝ (S × A))}
    (hR : IsCompact R) (μ μHat : EuclideanSpace ℝ (S × A)) :
    BddAbove ((fun r ↦ ⟪r, μHat - μ⟫_ℝ) '' R) :=
  (hR.image_of_continuousOn (continuous_id.inner continuous_const).continuousOn).bddAbove

/-- Bounded linear reward class $\mathcal{R}^{\|\cdot\|_1} = \{\mathbf{\Phi}\mathbf{w} :
\|\mathbf{w}\|_1 \le 1\}$. -/
def l1BoundedLinearRewards [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) : Set (EuclideanSpace ℝ (S × A)) :=
  {r | ∃ w : D → ℝ, (∑ j : D, |w j|) ≤ 1 ∧ r = ∑ j : D, w j • Φ j}

/-- Definitional unfolding of `l1BoundedLinearRewards`. -/
lemma l1BoundedLinearRewards_def [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) : l1BoundedLinearRewards Φ =
      {r | ∃ w : D → ℝ, (∑ j : D, |w j|) ≤ 1 ∧ r = ∑ j : D, w j • Φ j} := rfl

/-- Membership characterization of `l1BoundedLinearRewards`. -/
@[simp, grind =] lemma mem_l1BoundedLinearRewards_iff [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) (r : EuclideanSpace ℝ (S × A)) :
    r ∈ l1BoundedLinearRewards Φ ↔
      ∃ w : D → ℝ, (∑ j : D, |w j|) ≤ 1 ∧ r = ∑ j : D, w j • Φ j := Iff.rfl

/-- `0` always belongs to `l1BoundedLinearRewards Φ`. -/
lemma zero_mem_l1BoundedLinearRewards [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) :
    (0 : EuclideanSpace ℝ (S × A)) ∈ l1BoundedLinearRewards Φ := ⟨0, by simp, by simp⟩

/-- `l1BoundedLinearRewards Φ` is nonempty. -/
lemma nonempty_l1BoundedLinearRewards [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) : (l1BoundedLinearRewards Φ).Nonempty :=
  ⟨0, zero_mem_l1BoundedLinearRewards Φ⟩

/-- Convexity of `l1BoundedLinearRewards Φ`. -/
lemma convex_l1BoundedLinearRewards [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) : Convex ℝ (l1BoundedLinearRewards Φ) := by
  rintro r₁ ⟨w₁, hw₁, rfl⟩ r₂ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨fun j ↦ a * w₁ j + b * w₂ j, ?_, by
    simp only [add_smul, smul_smul, Finset.sum_add_distrib, Finset.smul_sum]⟩
  calc ∑ j : D, |a * w₁ j + b * w₂ j|
    _ ≤ ∑ j : D, (|a * w₁ j| + |b * w₂ j|) := Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
    _ = a * (∑ j : D, |w₁ j|) + b * (∑ j : D, |w₂ j|) := by
        simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
          ← Finset.mul_sum]
    _ ≤ 1 := by nlinarith

/-- Compactness of `l1BoundedLinearRewards Φ`. -/
lemma isCompact_l1BoundedLinearRewards [Finite S] [Finite A] [Fintype D]
    (Φ : D → EuclideanSpace ℝ (S × A)) : IsCompact (l1BoundedLinearRewards Φ) := by
  cases nonempty_fintype S; cases nonempty_fintype A
  let B : Set (D → ℝ) := {w | (∑ j : D, |w j|) ≤ 1}
  have hB_closed : IsClosed B := isClosed_le (continuous_finsetSum _ fun j _ ↦
    continuous_abs.comp (continuous_apply j)) continuous_const
  have hB_bounded : Bornology.IsBounded B := isBounded_iff_forall_norm_le.2 ⟨1, fun w hw ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ (Real.norm_eq_abs _).symm ▸
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (w k)) (Finset.mem_univ j)).trans hw⟩
  have himg : (fun w : D → ℝ ↦ ∑ j : D, w j • Φ j) '' B = l1BoundedLinearRewards Φ := by
    ext r; simp only [mem_image, B, mem_ofPred_eq, mem_l1BoundedLinearRewards_iff]
    exact ⟨fun ⟨w, hw, hr⟩ ↦ ⟨w, hw, hr.symm⟩, fun ⟨w, hw, hr⟩ ↦ ⟨w, hw, hr.symm⟩⟩
  rw [← himg]
  exact (Metric.isCompact_of_isClosed_isBounded hB_closed hB_bounded).image
    (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const)

/-- When `IsEmpty D`, `ipmDist (l1BoundedLinearRewards Φ) μ μHat = 0`. -/
lemma ipmDist_l1BoundedLinearRewards_eq_of_isEmpty [Fintype S] [Fintype A] [Fintype D] [IsEmpty D]
    (Φ : D → EuclideanSpace ℝ (S × A)) (μ μHat : EuclideanSpace ℝ (S × A)) :
    ipmDist (l1BoundedLinearRewards Φ) μ μHat = 0 := by
  have heq : l1BoundedLinearRewards Φ = {0} := by ext r; simp [mem_l1BoundedLinearRewards_iff]
  rw [ipmDist_def, heq, Set.image_singleton, inner_zero_left, csSup_singleton]

/-- Feature-matching dual norm identity: for nonempty `D`,
$\delta_{\mathcal{R}^{\|\cdot\|_1}}(\boldsymbol{\mu}, \hat{\boldsymbol{\mu}}) =
\max_{j \in D} |\langle \mathbf{\Phi}_j, \hat{\boldsymbol{\mu}} - \boldsymbol{\mu} \rangle|$.
-/
theorem ipmDist_l1BoundedLinearRewards_eq [Fintype S] [Fintype A] [Fintype D] [Nonempty D]
    (Φ : D → EuclideanSpace ℝ (S × A)) (μ μHat : EuclideanSpace ℝ (S × A)) :
    ipmDist (l1BoundedLinearRewards Φ) μ μHat =
      Finset.univ.sup' Finset.univ_nonempty (fun j : D ↦ |⟪Φ j, μHat - μ⟫_ℝ|) := by
  classical
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : D ↦ |⟪Φ j, μHat - μ⟫_ℝ|)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : D ↦ |⟪Φ j, μHat - μ⟫_ℝ|) (Finset.mem_univ (Classical.arbitrary D)))
  refine le_antisymm (csSup_le ⟨0, 0, zero_mem_l1BoundedLinearRewards Φ, by simp⟩ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; dsimp only; rw [sum_inner]
    calc ∑ j : D, ⟪w j • Φ j, μHat - μ⟫_ℝ
      _ ≤ ∑ j : D, |w j| * M := Finset.sum_le_sum fun j _ ↦ by
          rw [real_inner_smul_left]
          exact (le_abs_self _).trans ((abs_mul (w j) _).le.trans <| mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k : D ↦ |⟪Φ k, μHat - μ⟫_ℝ|) (Finset.mem_univ j)) (abs_nonneg _))
      _ = (∑ j : D, |w j|) * M := by rw [Finset.sum_mul]
      _ ≤ M := (mul_le_mul_of_nonneg_right hw hM0).trans_eq (one_mul M)
  · let sgn : ℝ := if 0 ≤ ⟪Φ j, μHat - μ⟫_ℝ then 1 else -1
    let w : D → ℝ := fun k ↦ if k = j then sgn else 0
    have hw_norm : ∑ k : D, |w k| ≤ 1 := by
      have ht (k : D) : |w k| = if k = j then 1 else 0 := by
        dsimp only [w, sgn]; split_ifs <;> norm_num
      simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_rfl]
    have hip : |⟪Φ j, μHat - μ⟫_ℝ| = ⟪∑ k : D, w k • Φ k, μHat - μ⟫_ℝ := by
      rw [sum_inner]
      have ht (k : D) : ⟪w k • Φ k, μHat - μ⟫_ℝ =
          if k = j then sgn * ⟪Φ j, μHat - μ⟫_ℝ else 0 := by
        dsimp only [w]; split_ifs with hk
        · subst hk; rw [real_inner_smul_left]
        · rw [zero_smul, inner_zero_left]
      simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp only [sgn]; split_ifs with hpos
      · rw [one_mul, abs_of_nonneg hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
    exact hip ▸ le_csSup (bddAbove_ipmDist_image (isCompact_l1BoundedLinearRewards Φ) μ μHat)
      ⟨∑ k : D, w k • Φ k, ⟨w, hw_norm, rfl⟩, rfl⟩

/-- **Sion saddle-point existence on compact convex sets** `F` and `R`. -/
theorem exists_isSaddlePointOn_irlGap_on [Fintype S] [Fintype A]
    {F R : Set (EuclideanSpace ℝ (S × A))}
    (hF_ne : F.Nonempty) (hF_conv : Convex ℝ F) (hF_comp : IsCompact F)
    (hR_ne : R.Nonempty) (hR_conv : Convex ℝ R) (hR_comp : IsCompact R)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ F f) (hf_cont : ContinuousOn f F)
    (μHat : EuclideanSpace ℝ (S × A)) :
    ∃ r₀ ∈ R, ∃ μ₀ ∈ F, IsSaddlePointOn R F (fun r μ ↦ ⟪r, μ - μHat⟫_ℝ - f μ) r₀ μ₀ := by
  refine Sion.exists_isSaddlePointOn hR_ne hR_conv hR_comp ?_ ?_ hF_conv hF_ne hF_comp ?_ ?_
  · exact fun _ _ ↦ ((continuous_id.inner continuous_const).sub
      continuous_const).continuousOn.lowerSemicontinuousOn
  · refine fun μ _ ↦ ConvexOn.quasiconvexOn ⟨hR_conv, fun r₁ _ r₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    have hsum : a * f μ + b * f μ = f μ := by rw [← add_mul, hab, one_mul]
    linarith [hsum]
  · exact fun _ _ ↦ ((continuous_const.inner (continuous_id.sub
      continuous_const)).continuousOn.sub hf_cont).upperSemicontinuousOn
  · refine fun r _ ↦ ConcaveOn.quasiconcaveOn ⟨hF_conv, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
    have hcx := hf_conv.2 hμ₁ hμ₂ ha hb hab
    have hcomb : a • μ₁ + b • μ₂ - μHat = a • (μ₁ - μHat) + b • (μ₂ - μHat) := by
      calc a • μ₁ + b • μ₂ - μHat = a • μ₁ + b • μ₂ - (a + b) • μHat := by rw [hab, one_smul]
        _ = a • (μ₁ - μHat) + b • (μ₂ - μHat) := by rw [smul_sub, smul_sub, add_smul]; abel
    simp only [smul_eq_mul] at hcx ⊢
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith

/-- **Sion saddle-point existence for constrained IRL**. -/
theorem exists_isSaddlePointOn_irlGap [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {R : Set (EuclideanSpace ℝ (S × A))} (hF_ne : (feasibleSet P ν₀ γ Ψ b).Nonempty)
    (hR_ne : R.Nonempty) (hR_conv : Convex ℝ R) (hR_comp : IsCompact R)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b)) (μHat : EuclideanSpace ℝ (S × A)) :
    ∃ r₀ ∈ R, ∃ μ₀ ∈ feasibleSet P ν₀ γ Ψ b,
      IsSaddlePointOn R (feasibleSet P ν₀ γ Ψ b) (fun r μ ↦ ⟪r, μ - μHat⟫_ℝ - f μ) r₀ μ₀ :=
  exists_isSaddlePointOn_irlGap_on hF_ne (convex_feasibleSet P ν₀ γ Ψ b)
    (isCompact_feasibleSet P ν₀ hγ₁ Ψ b) hR_ne hR_conv hR_comp hf_conv hf_cont μHat

/-- **Sion minimax occupancy-matching theorem**:
$\inf_{\mathbf{r} \in \mathcal{R}} \sup_{\boldsymbol{\mu} \in \mathcal{F}}
(\langle \mathbf{r}, \boldsymbol{\mu} - \hat{\boldsymbol{\mu}} \rangle - f(\boldsymbol{\mu})) =
-\inf_{\boldsymbol{\mu} \in \mathcal{F}}
(\delta_{\mathcal{R}}(\boldsymbol{\mu}, \hat{\boldsymbol{\mu}}) + f(\boldsymbol{\mu}))$. -/
theorem sion_minimax_irl_eq [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {R : Set (EuclideanSpace ℝ (S × A))} (hF_ne : (feasibleSet P ν₀ γ Ψ b).Nonempty)
    (hR_ne : R.Nonempty) (hR_conv : Convex ℝ R) (hR_comp : IsCompact R)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b)) (μHat : EuclideanSpace ℝ (S × A)) :
    sInf ((irlGapObj (feasibleSet P ν₀ γ Ψ b) f μHat) '' R) =
      -sInf ((fun μ ↦ ipmDist R μ μHat + f μ) '' feasibleSet P ν₀ γ Ψ b) := by
  let F := feasibleSet P ν₀ γ Ψ b
  obtain ⟨r₀, hr₀, μ₀, hμ₀, hsad⟩ := exists_isSaddlePointOn_irlGap P ν₀ hγ₁ Ψ b hF_ne hR_ne
    hR_conv hR_comp hf_conv hf_cont μHat
  have hval_r₀ : irlGapObj F f μHat r₀ = ⟪r₀, μ₀ - μHat⟫_ℝ - f μ₀ := irlGapObj_def F f μHat r₀ ▸
    IsGreatest.csSup_eq ⟨⟨μ₀, hμ₀, rfl⟩, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hsad r₀ hr₀ μ hμ⟩
  have hinf_lhs : sInf ((irlGapObj F f μHat) '' R) = ⟪r₀, μ₀ - μHat⟫_ℝ - f μ₀ :=
    IsLeast.csInf_eq ⟨⟨r₀, hr₀, hval_r₀⟩, by
      rintro _ ⟨r, hr, rfl⟩; exact (hsad r hr μ₀ hμ₀).trans
        (le_csSup (bddAbove_irlGapObj_image P ν₀ hγ₁ Ψ b hf_cont μHat r) ⟨μ₀, hμ₀, rfl⟩)⟩
  have hipm_μ₀ : ipmDist R μ₀ μHat = ⟪r₀, μHat - μ₀⟫_ℝ := IsGreatest.csSup_eq ⟨⟨r₀, hr₀, rfl⟩, by
    rintro _ ⟨r, hr, rfl⟩; have hle := hsad r hr μ₀ hμ₀; dsimp only at hle
    simp only [← neg_sub μHat μ₀, inner_neg_right] at hle ⊢; linarith⟩
  have hinf_rhs : sInf ((fun μ ↦ ipmDist R μ μHat + f μ) '' F) = ipmDist R μ₀ μHat + f μ₀ :=
    IsLeast.csInf_eq ⟨⟨μ₀, hμ₀, rfl⟩, by
      rintro _ ⟨μ, hμ, rfl⟩
      have h1 := hsad r₀ hr₀ μ hμ
      have h2 := le_csSup (bddAbove_ipmDist_image hR_comp μ μHat) ⟨r₀, hr₀, rfl⟩
      dsimp only at h1 h2 ⊢; rw [hipm_μ₀, ipmDist_def]
      rw [← neg_sub μHat μ₀, inner_neg_right, ← neg_sub μHat μ, inner_neg_right] at h1; linarith⟩
  rw [hinf_lhs, hinf_rhs, hipm_μ₀, ← neg_sub μHat μ₀, inner_neg_right]; ring

/-- Specialization of `sion_minimax_irl_eq` to `R = l1BoundedLinearRewards Φ`. -/
theorem sion_minimax_irl_l1_eq [Fintype S] [Fintype A] [Fintype D] (P : S → A → PMF S)
    (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (Φ : D → EuclideanSpace ℝ (S × A)) (hF_ne : (feasibleSet P ν₀ γ Ψ b).Nonempty)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b)) (μHat : EuclideanSpace ℝ (S × A)) :
    sInf ((irlGapObj (feasibleSet P ν₀ γ Ψ b) f μHat) '' l1BoundedLinearRewards Φ) =
      -sInf ((fun μ ↦ ipmDist (l1BoundedLinearRewards Φ) μ μHat + f μ) ''
        feasibleSet P ν₀ γ Ψ b) :=
  sion_minimax_irl_eq P ν₀ hγ₁ Ψ b hF_ne (nonempty_l1BoundedLinearRewards Φ)
    (convex_l1BoundedLinearRewards Φ) (isCompact_l1BoundedLinearRewards Φ) hf_conv hf_cont μHat

end IPMAndSion

/-! ### Uniform Empirical Error Bound (Step 1 of Theorem 5.1) -/

section UniformErrorBound
variable {S A D : Type*}

/-- Uniform $\ell_\infty$ feature bound $R = \max_{(s,a)} \max_{j \in D} |\Phi_j(s, a)|$. -/
def featInfBound (Φ : D → EuclideanSpace ℝ (S × A)) : ℝ :=
  sSup (Set.range fun p : D × S × A ↦ |Φ p.1 p.2|)

/-- Definitional unfolding of `featInfBound`. -/
lemma featInfBound_def (Φ : D → EuclideanSpace ℝ (S × A)) :
    featInfBound Φ = sSup (Set.range fun p : D × S × A ↦ |Φ p.1 p.2|) := rfl

/-- Every coordinate of every feature vector is bounded in absolute value by `featInfBound Φ`. -/
lemma abs_le_featInfBound [Finite S] [Finite A] [Finite D] (Φ : D → EuclideanSpace ℝ (S × A))
    (j : D) (sa : S × A) : |Φ j sa| ≤ featInfBound Φ :=
  le_csSup (Set.finite_range _).bddAbove ⟨(j, sa), rfl⟩

/-- Nonnegativity of `featInfBound Φ` on finite nonempty index sets. -/
lemma featInfBound_nonneg [Finite S] [Finite A] [Finite D]
    [Nonempty D] [Nonempty S] [Nonempty A] (Φ : D → EuclideanSpace ℝ (S × A)) :
    0 ≤ featInfBound Φ :=
  (abs_nonneg (Φ (Classical.arbitrary D) (Classical.arbitrary (S × A)))).trans
    (abs_le_featInfBound Φ _ _)

private lemma trunc_err_le_eps_div_eight {R ε γ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : R * γ ^ (Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ) + 1) ≤ ε / 8 := by
  set T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
  by_cases hγz : γ = 0
  · subst hγz; simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; positivity
  have hγpos : 0 < γ := lt_of_le_of_ne hγ₀ (Ne.symm hγz)
  refine (mul_le_mul_of_nonneg_left
    (pow_succ γ T ▸ mul_le_of_le_one_right (pow_nonneg hγ₀ T) hγ₁.le) hR.le).trans ?_
  by_cases hbig : 8 * R ≤ ε
  · exact (mul_le_of_le_one_right hR.le (pow_le_one₀ hγ₀ hγ₁.le)).trans (by linarith)
  · push Not at hbig
    have hlogγ : Real.log γ < 0 := Real.log_neg hγpos hγ₁
    have hmul : (T : ℝ) * Real.log γ ≤ Real.log (ε / (8 * R)) := by
      have h := mul_le_mul_of_nonpos_right (Nat.le_ceil _ : _ ≤ (T : ℝ)) hlogγ.le
      rwa [div_mul_cancel₀ _ hlogγ.ne] at h
    have hexp := Real.exp_le_exp.2 hmul
    rw [Real.exp_nat_mul, Real.exp_log hγpos, Real.exp_log (by positivity)] at hexp
    exact (mul_le_mul_of_nonneg_left hexp hR.le).trans_eq (by field_simp)

private lemma coord_hoeffding_tail [Fintype S] [Fintype A] [Fintype D]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πE : S → PMF A)
    (Φ : D → EuclideanSpace ℝ (S × A)) {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : 0 < featInfBound Φ) [Nonempty D] (T : ℕ) (j : D) :
    let N : ℕ :=
      Nat.ceil ((32 * featInfBound Φ ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card D / δ))
    iidTrajMeasure P ν₀ πE N T {Dset | ε / 4 ≤ |⟪Φ j, empOccupancyMeasure γ Dset⟫_ℝ -
      ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T⟫_ℝ|} ≤
      ENNReal.ofReal (δ / (Fintype.card D : ℝ)) := by
  intro N; set R : ℝ := featInfBound Φ; let Rnn : ℝ≥0 := ⟨R, hR.le⟩
  have hRnn : (Rnn : ℝ) = R := rfl
  have hlog_pos : 0 < Real.log (2 * (Fintype.card D : ℝ) / δ) := Real.log_pos <| by
    have hd1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
    rw [lt_div_iff₀ hδ₀]; linarith
  have hN_ge : (32 * R ^ 2 / ε ^ 2) * Real.log (2 * (Fintype.card D : ℝ) / δ) ≤ N := Nat.le_ceil _
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
  let μ₀ := (trajPMF P ν₀ πE T).toMeasure; let μ := iidTrajMeasure P ν₀ πE N T
  let X : (Fin (T + 1) → S × A) → ℝ := trajFeat γ (Φ j); let E : ℝ := ∫ ω, X ω ∂μ₀
  have hE : E = ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T⟫_ℝ :=
    integral_trajFeat_eq P ν₀ γ πE T (Φ j)
  let Z : (Fin N → Fin (T + 1) → S × A) → ℝ := fun Dset ↦
    ⟪Φ j, empOccupancyMeasure γ Dset⟫_ℝ - ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T⟫_ℝ
  have hX_bound (ω : Fin (T + 1) → S × A) : X ω ∈ Set.Icc (-R) R := abs_le.1 <| by
    dsimp only [X, trajFeat]; rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hγ₁.le)]
    calc (1 - γ) * |∑ t : Fin (T + 1), γ ^ t.1 * Φ j (ω t)|
      _ ≤ (1 - γ) * ∑ t : Fin (T + 1), γ ^ t.1 * R := mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun t _ ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t.1)]
            exact mul_le_mul_of_nonneg_left (abs_le_featInfBound Φ j (ω t)) (pow_nonneg hγ₀ t.1))
          (sub_nonneg.2 hγ₁.le)
      _ = R * (1 - γ ^ (T + 1)) := by
          rw [← Finset.sum_mul, ← mul_assoc, geom_fin_sum_eq γ T, mul_comm]
      _ ≤ R := mul_le_of_le_one_right hR.le (sub_le_self _ (pow_nonneg hγ₀ _))
  have hsg₀ : HasSubgaussianMGF (fun ω ↦ X ω - E) (Rnn ^ 2) μ₀ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ₀)
      (measurable_of_countable X).aemeasurable (ae_of_all _ hX_bound)
    have hc : (‖R - -R‖₊ / 2) ^ 2 = Rnn ^ 2 := NNReal.coe_injective <| by
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ R - -R), NNReal.coe_pow, hRnn]; ring
    rwa [hc] at h
  let Y : Fin N → (Fin N → Fin (T + 1) → S × A) → ℝ := fun i Dset ↦ X (Dset i) - E
  have hindep : iIndepFun Y μ :=
    iIndepFun_pi fun _ ↦ (measurable_of_countable (fun ω ↦ X ω - E)).aemeasurable
  have hsgY (i : Fin N) : HasSubgaussianMGF (Y i) (Rnn ^ 2) μ := by
    have hmap : μ.map (fun Dset : Fin N → Fin (T + 1) → S × A ↦ Dset i) = μ₀ :=
      (measurePreserving_eval _ i).map_eq
    exact HasSubgaussianMGF.of_map (Y := fun Dset : Fin N → Fin (T + 1) → S × A ↦ Dset i)
      (X := fun ω ↦ X ω - E) (measurable_pi_apply i).aemeasurable (hmap ▸ hsg₀)
  let invSq : ℝ≥0 := ⟨(N : ℝ)⁻¹ ^ 2, sq_nonneg _⟩; let c : ℝ≥0 := invSq * ∑ _i : Fin N, Rnn ^ 2
  have hsg_avg : HasSubgaussianMGF Z c μ := by
    have havg := (HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
      (fun i _ ↦ hsgY i)).const_mul (N : ℝ)⁻¹
    have heq : (fun Dset : Fin N → Fin (T + 1) → S × A ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Y i Dset) =
        Z := funext fun Dset ↦ by
      dsimp only [Z]; rw [inner_empOccupancyMeasure_eq, ← hE]
      simp only [Y, trajFeat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, ← Finset.mul_sum, X]; field_simp [hN_pos.ne']
    rwa [heq] at havg
  have hc_val : (c : ℝ) = R ^ 2 / N := by
    have hcoe : (c : ℝ) = (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * R ^ 2) := by
      change ((invSq * ∑ _i : Fin N, Rnn ^ 2 : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul, NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, NNReal.coe_pow, hRnn]; rfl
    rw [hcoe]; field_simp [hN_pos.ne']
  have hexp_bound : Real.exp (-(ε / 4) ^ 2 / (2 * (c : ℝ))) ≤ δ / (2 * Fintype.card D) := by
    have h1 := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ ε ^ 2 / (32 * R ^ 2))
    have hcan : (ε ^ 2 / (32 * R ^ 2)) *
        ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * (Fintype.card D : ℝ) / δ)) =
        Real.log (2 * (Fintype.card D : ℝ) / δ) := by field_simp
    have hle : Real.log (2 * (Fintype.card D : ℝ) / δ) ≤ ε ^ 2 * N / (32 * R ^ 2) := by
      rw [hcan] at h1; exact h1.trans_eq (by ring)
    have hre : -(ε / 4) ^ 2 / (2 * (c : ℝ)) = -(ε ^ 2 * N / (32 * R ^ 2)) := by
      rw [hc_val]; field_simp; ring
    exact (Real.exp_le_exp.2 (hre ▸ neg_le_neg hle)).trans_eq <| by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsub : {Dset | ε / 4 ≤ |Z Dset|} ⊆ {Dset | ε / 4 ≤ Z Dset} ∪ {Dset | ε / 4 ≤ -Z Dset} :=
    fun Dset hD ↦ by
      rcases le_or_gt 0 (Z Dset) with h0 | h0
      exacts [Or.inl (by simpa [abs_of_nonneg h0] using hD),
        Or.inr (by simpa [abs_of_neg h0] using hD)]
  calc μ {Dset | ε / 4 ≤ |Z Dset|}
    _ ≤ μ {Dset | ε / 4 ≤ Z Dset} + μ {Dset | ε / 4 ≤ -Z Dset} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ / (2 * Fintype.card D)) + ENNReal.ofReal (δ / (2 * Fintype.card D)) := by
        refine add_le_add ?_ ?_ <;> rw [← ofReal_measureReal (μ := μ) (measure_ne_top _ _)]
        · exact ENNReal.ofReal_le_ofReal
            ((hsg_avg.measure_ge_le (ε := ε / 4) (by positivity)).trans hexp_bound)
        · exact ENNReal.ofReal_le_ofReal
            ((hsg_avg.neg.measure_ge_le (ε := ε / 4) (by positivity)).trans hexp_bound)
    _ = ENNReal.ofReal (δ / (Fintype.card D : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Uniform empirical error bound**: with probability at least $1 - \delta$ over
$\mathcal{D} \sim \mathbb{P}_{\boldsymbol{\nu}_0}^{\boldsymbol{\pi}^E, N, T}$,
$|\langle \mathbf{r}, \hat{\boldsymbol{\mu}}^E_{\mathcal{D}} - \boldsymbol{\mu}^E \rangle| \le
\varepsilon / 2$ uniformly over $\mathbf{r} \in \mathcal{R}^{\|\cdot\|_1}$. -/
theorem uniform_l1LinearReward_empOccupancy_bound [Fintype S] [Fintype A] [Fintype D]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πE : S → PMF A)
    (Φ : D → EuclideanSpace ℝ (S × A)) {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let R : ℝ := featInfBound Φ
    let N : ℕ := Nat.ceil ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card D / δ))
    let T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
    1 - δ ≤ (iidTrajMeasure P ν₀ πE N T).real {Dset | ∀ r ∈ l1BoundedLinearRewards Φ,
      |⟪r, empOccupancyMeasure γ Dset - occupancyMeasure P ν₀ hγ₀ hγ₁ πE⟫_ℝ| ≤ ε / 2} := by
  intro R N T; let μ := iidTrajMeasure P ν₀ πE N T; let μE := occupancyMeasure P ν₀ hγ₀ hγ₁ πE
  let good : Set (Fin N → Fin (T + 1) → S × A) :=
    {Dset | ∀ r ∈ l1BoundedLinearRewards Φ, |⟪r, empOccupancyMeasure γ Dset - μE⟫_ℝ| ≤ ε / 2}
  by_cases htrivial : R = 0 ∨ IsEmpty D
  · have huniv : good = Set.univ := Set.eq_univ_iff_forall.2 fun Dset r ⟨w, _, hr⟩ ↦ by
      have hr0 : r = 0 := hr.symm ▸ by
        rcases htrivial with hR0 | _
        · ext sa; simp [fun j ↦ abs_nonpos_iff.1 ((abs_le_featInfBound Φ j sa).trans_eq hR0)]
        · simp
      rw [hr0, inner_zero_left, abs_zero]; linarith
    have hreal : μ.real good = 1 := by simp [huniv, Measure.real]
    rw [hreal]; linarith
  · push Not at htrivial
    obtain ⟨s₀, _⟩ := ν₀.support_nonempty
    have : Nonempty S := ⟨s₀⟩
    obtain ⟨a₀, _⟩ := (πE s₀).support_nonempty
    have : Nonempty A := ⟨a₀⟩
    have : Nonempty D := htrivial.2
    have hR_pos : 0 < R := lt_of_le_of_ne (featInfBound_nonneg Φ) (Ne.symm htrivial.1)
    let bad : Set (Fin N → Fin (T + 1) → S × A) := ⋃ j : D, {Dset | ε / 4 ≤
      |⟪Φ j, empOccupancyMeasure γ Dset⟫_ℝ - ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T⟫_ℝ|}
    have hbad_le : μ bad ≤ ENNReal.ofReal δ := calc
      μ bad ≤ ∑ j : D, μ {Dset | ε / 4 ≤ |⟪Φ j, empOccupancyMeasure γ Dset⟫_ℝ -
          ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T⟫_ℝ|} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : D, ENNReal.ofReal (δ / (Fintype.card D : ℝ)) := Finset.sum_le_sum fun j _ ↦
          coord_hoeffding_tail P ν₀ hγ₀ hγ₁ πE Φ hε hδ₀ hδ₁ hR_pos T j
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    have hsub : badᶜ ⊆ good := fun Dset hnot r ⟨w, hw, hr⟩ ↦ by
      simp only [bad, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq, not_le] at hnot
      have hcoord (j : D) : |⟪Φ j, empOccupancyMeasure γ Dset - μE⟫_ℝ| ≤ ε / 2 := by
        have htrunc : |⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T - μE⟫_ℝ| ≤ ε / 8 := by
          rw [← neg_sub μE, inner_neg_right, abs_neg]
          exact (abs_inner_occupancyMeasure_sub_truncOccupancyMeasure_le P ν₀ hγ₀ hγ₁ πE T (Φ j)
            (abs_le_featInfBound Φ j)).trans (trunc_err_le_eps_div_eight hR_pos hε hγ₀ hγ₁)
        have hsplit : ⟪Φ j, empOccupancyMeasure γ Dset - μE⟫_ℝ =
            (⟪Φ j, empOccupancyMeasure γ Dset⟫_ℝ - ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T⟫_ℝ) +
              ⟪Φ j, truncOccupancyMeasure P ν₀ γ πE T - μE⟫_ℝ := by
          simp only [inner_sub_right]; ring
        rw [hsplit]; exact (abs_add_le _ _).trans (by linarith [hnot j])
      rw [hr, sum_inner]
      calc |∑ j : D, ⟪w j • Φ j, empOccupancyMeasure γ Dset - μE⟫_ℝ|
        _ ≤ ∑ j : D, |w j| * (ε / 2) := (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun j _ ↦ by
              rw [real_inner_smul_left, abs_mul]
              exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
        _ = (∑ j : D, |w j|) * (ε / 2) := by rw [← Finset.sum_mul]
        _ ≤ ε / 2 := (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (one_mul _)
    have hbad_real : μ.real bad ≤ δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le).trans_eq (ENNReal.toReal_ofReal hδ₀.le)
    have hcompl : 1 - δ ≤ μ.real (badᶜ) := by
      rw [Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
        (measure_ne_top _ _), measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp),
        ENNReal.toReal_one]
      exact sub_le_sub_left hbad_real 1
    exact hcompl.trans (measureReal_mono hsub)

/-- **Uniform empirical min-max objective error bound**. -/
theorem uniform_irlGap_emp_error_bound [Fintype S] [Fintype A] [Fintype D]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πE : S → PMF A)
    (Φ : D → EuclideanSpace ℝ (S × A)) (F : Set (EuclideanSpace ℝ (S × A)))
    (f : EuclideanSpace ℝ (S × A) → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let R : ℝ := featInfBound Φ
    let N : ℕ := Nat.ceil ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card D / δ))
    let T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
    let μE := occupancyMeasure P ν₀ hγ₀ hγ₁ πE
    1 - δ ≤ (iidTrajMeasure P ν₀ πE N T).real {Dset | ∀ r ∈ l1BoundedLinearRewards Φ, ∀ μ ∈ F,
      |(⟪r, μ - μE⟫_ℝ - f μ) - (⟪r, μ - empOccupancyMeasure γ Dset⟫_ℝ - f μ)| ≤ ε / 2} := by
  intro R N T μE
  refine (uniform_l1LinearReward_empOccupancy_bound P ν₀ hγ₀ hγ₁ πE Φ hε hδ₀ hδ₁).trans
    (measureReal_mono fun Dset hD r hr μ _ ↦ ?_)
  have hdiff : (⟪r, μ - μE⟫_ℝ - f μ) - (⟪r, μ - empOccupancyMeasure γ Dset⟫_ℝ - f μ) =
      ⟪r, empOccupancyMeasure γ Dset - μE⟫_ℝ := by simp only [inner_sub_right]; ring
  rw [hdiff]; exact hD r hr

end UniformErrorBound
end Papers.arxiv_2306_00629
end
