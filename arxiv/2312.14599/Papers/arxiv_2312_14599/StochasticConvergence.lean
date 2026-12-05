module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14599.StochasticBounds
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Moments.Variance

/-!
# Stochastic Concentration and Time-Step Convergence

Formalization of Chebyshev concentration and `\Delta t → 0^+` convergence in Theorem 2 (Section 4)
of Jacek Cyranka and Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded Confidence
Communications*, `arXiv:2312.14599v1`).

## Main declarations

* `Papers.arxiv_2312_14599.thetaPooled` and `Papers.arxiv_2312_14599.friendPooled`: pooled
  gradient estimator `\theta_{pS}[k]` and leader selector `l_{pS}(k)` over `p` subsamples of size
  `S`.
* `Papers.arxiv_2312_14599.prob_norm_thetaPooled_sub_ge_le`: Chebyshev concentration bound
  `P(\|\theta_{pS}[k] - \theta[k]\| \ge \varepsilon) \le D^2 B^2 / (p S \varepsilon^2)` (Section 4,
  Eq. (27)).
* `Papers.arxiv_2312_14599.tendsto_prob_friendPooled_eq`: `\Delta t \to 0^+` convergence
  `P(\forall l,\; l \Delta t \le \Delta t_0 \to l_{pS}(k)[t_0] = l(k)[t_0 + l \Delta t]) \to 1`
  (Section 4, Eq. (28)).

## Source correspondence

* Section 4 (Theorem 2, Eqs. (24), (26)–(28)) of `arXiv:2312.14599v1`; see
  `Papers/arxiv_2312_14599/README.md` (Formalization Notes, item 2) and
  `Papers.arxiv_2312_14599.StochasticCounterexample`.
-/

public section

namespace Papers.arxiv_2312_14599

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

/-- Pooled gradient estimator over `p` subsamples of size `S`:
`\theta_{pS}[k] = \frac{1}{pS} \sum_{r=1}^p \sum_{s=1}^S \nabla g(z_k - z_{\xi_{r,s}})`. -/
def thetaPooled {N D p S : ℕ} {Ω : Type*} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (ξ : Fin p → Fin S → Ω → Fin N) (k : Fin N) (ω : Ω) :
    EuclideanSpace ℝ (Fin D) :=
  ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) •
    ∑ r : Fin p, ∑ s : Fin S, gradient g (z k - z (ξ r s ω))

/-- Unapplied definitional equation for `thetaPooled`. -/
theorem thetaPooled_def {N D p S : ℕ} {Ω : Type*} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (ξ : Fin p → Fin S → Ω → Fin N) (k : Fin N) (ω : Ω) :
    thetaPooled g z ξ k ω =
      ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) •
        ∑ r : Fin p, ∑ s : Fin S, gradient g (z k - z (ξ r s ω)) := by
  exact rfl

/-- Pooled stochastic leader selector over `p` subsamples of size `S`. -/
def friendPooled {N D p S : ℕ} [NeZero N] {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D)
    (ξ : Fin p → Fin S → Ω → Fin N) (k : Fin N) (ω : Ω) : Fin N :=
  argStarMax (vchIndices z) (vchIndices_nonempty z) fun j ↦
    inner ℝ (thetaPooled g z ξ k ω) (z j - z k)

/-- Unapplied definitional equation for `friendPooled`. -/
theorem friendPooled_def {N D p S : ℕ} [NeZero N] {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D)
    (ξ : Fin p → Fin S → Ω → Fin N) (k : Fin N) (ω : Ω) :
    friendPooled g z ξ k ω =
      argStarMax (vchIndices z) (vchIndices_nonempty z) fun j ↦
        inner ℝ (thetaPooled g z ξ k ω) (z j - z k) := by
  exact rfl

private lemma integrable_comp_fin {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin N} (hU : Measurable U)
    (f : Fin N → ℝ) :
    Integrable (fun ω ↦ f (U ω)) P := by
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖f i‖
  refine Integrable.of_bound ((measurable_of_finite f).comp hU).aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun i ↦ ‖f i‖) (Finset.mem_univ _)

private lemma integrable_finset_sum' {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_uniform_fin_comp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin N} (hU : Measurable U)
    (hunif : ∀ i : Fin N, P {ω | U ω = i} = ENNReal.ofReal (1 / (N : ℝ)))
    (f : Fin N → ℝ) :
    ∫ ω, f (U ω) ∂P = (1 / (N : ℝ)) * ∑ i : Fin N, f i := by
  have hpoint :
      (fun ω ↦ f (U ω)) =
        fun ω ↦ ∑ i : Fin N, ({ω' | U ω' = i}.indicator (fun _ ↦ f i)) ω := by
    ext ω
    symm
    rw [Finset.sum_eq_single (U ω)]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hpoint, integral_finset_sum']
  · have hreal : ∀ i : Fin N, P.real {ω | U ω = i} = 1 / (N : ℝ) := by
      intro i
      unfold Measure.real
      rw [hunif i, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    calc
      ∑ i : Fin N, ∫ ω, ({ω' | U ω' = i}.indicator (fun _ ↦ f i)) ω ∂P
        = ∑ i : Fin N, P.real {ω | U ω = i} * f i :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hpre : {ω' | U ω' = i} = U ⁻¹' {i} := rfl
            rw [hpre, integral_indicator_const (f i) (hU (measurableSet_singleton i)), smul_eq_mul]
      _ = ∑ i : Fin N, (1 / (N : ℝ)) * f i := by simp_rw [hreal]
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, f i := by rw [← Finset.mul_sum]
  · intro i _
    exact (integrable_const (f i)).indicator (hU (measurableSet_singleton i))

private lemma integral_thetaPooled_coord {N D p S : ℕ} [NeZero N] (hp : 0 < p) (hS : 0 < S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) (k : Fin N)
    (ξ : Fin p → Fin S → Ω → Fin N)
    (hmeas : ∀ r s, Measurable (ξ r s))
    (hunif : ∀ r s (i : Fin N), P {ω | ξ r s ω = i} = ENNReal.ofReal (1 / (N : ℝ)))
    (d : Fin D) :
    ∫ ω, (thetaPooled g z ξ k ω) d ∂P = (thetaVec g z k) d := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let f : Fin N → ℝ := fun i ↦ (gradient g (z k - z i)) d
  have hcoord :
      (fun ω ↦ (thetaPooled g z ξ k ω) d) =
        fun ω ↦ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) *
          ∑ r : Fin p, ∑ s : Fin S, f (ξ r s ω) := by
    ext ω
    simp [thetaPooled_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, f]
  rw [hcoord, integral_const_mul, integral_finset_sum']
  · have hinner_sum :
        ∀ r : Fin p,
          ∫ ω, ∑ s : Fin S, f (ξ r s ω) ∂P =
            ∑ s : Fin S, ∫ ω, f (ξ r s ω) ∂P :=
      fun r ↦ integral_finset_sum' _ fun s _ ↦ integrable_comp_fin (hmeas r s) f
    have hterm :
        ∀ r s,
          ∫ ω, f (ξ r s ω) ∂P = (thetaVec g z k) d := by
      intro r s
      rw [integral_uniform_fin_comp (hmeas r s) (hunif r s)]
      simp only [thetaVec_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, f]
    simp_rw [hinner_sum, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp_pos.ne', hS_pos.ne']
  · intro r _
    exact integrable_finset_sum' _ fun s _ ↦ integrable_comp_fin (hmeas r s) f

private lemma variance_thetaPooled_coord_le {N D p S : ℕ} (hp : 0 < p) (hS : 0 < S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) (k : Fin N)
    (ξ : Fin p → Fin S → Ω → Fin N)
    (hmeas : ∀ r s, Measurable (ξ r s))
    (hindep : iIndepFun (fun q : Fin p × Fin S ↦ ξ q.1 q.2) P)
    {B : ℝ} (hB : ∀ m : Fin N, ‖gradient g (z k - z m)‖ ≤ B)
    (d : Fin D) :
    variance (fun ω ↦ (thetaPooled g z ξ k ω) d) P ≤ B ^ 2 / ((p : ℝ) * (S : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let f : Fin N → ℝ := fun i ↦ (gradient g (z k - z i)) d
  let Y : Fin p × Fin S → Ω → ℝ := fun q ω ↦ f (ξ q.1 q.2 ω)
  have hY_meas : ∀ q, Measurable (Y q) := fun q ↦ (measurable_of_finite f).comp (hmeas q.1 q.2)
  have hY_bound : ∀ q ω, ‖Y q ω‖ ≤ B := by
    intro q ω
    have hcomp : |Y q ω| ≤ ‖gradient g (z k - z (ξ q.1 q.2 ω))‖ := by
      simpa [Real.norm_eq_abs, Y, f] using
        PiLp.norm_apply_le (gradient g (z k - z (ξ q.1 q.2 ω))) d
    rw [Real.norm_eq_abs]
    exact le_trans hcomp (hB (ξ q.1 q.2 ω))
  have hY_memLp : ∀ q, MemLp (Y q) 2 P := fun q ↦
    MemLp.of_bound (hY_meas q).aestronglyMeasurable B (Filter.Eventually.of_forall (hY_bound q))
  have hY_var : ∀ q, variance (Y q) P ≤ B ^ 2 := by
    intro q
    have hIcc : ∀ᵐ ω ∂P, Y q ω ∈ Set.Icc (-B) B := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have habs := hY_bound q ω
      rw [Real.norm_eq_abs, abs_le] at habs
      exact habs
    calc
      variance (Y q) P ≤ ((B - -B) / 2) ^ 2 :=
        variance_le_sq_of_bounded hIcc (hY_meas q).aemeasurable
      _ = B ^ 2 := by ring
  have hY_cov : ∀ q₁ q₂, q₁ ≠ q₂ → cov[Y q₁, Y q₂; P] = 0 := by
    intro q₁ q₂ hne
    have hind : IndepFun (Y q₁) (Y q₂) P :=
      (hindep.indepFun hne).comp (measurable_of_finite f) (measurable_of_finite f)
    exact hind.covariance_eq_zero (hY_memLp q₁) (hY_memLp q₂)
  have hsum_var :
      variance (fun ω ↦ ∑ q : Fin p × Fin S, Y q ω) P ≤ (p : ℝ) * (S : ℝ) * B ^ 2 := by
    rw [variance_fun_sum hY_memLp]
    calc
      ∑ q₁ : Fin p × Fin S, ∑ q₂ : Fin p × Fin S, cov[Y q₁, Y q₂; P]
        = ∑ q₁ : Fin p × Fin S, cov[Y q₁, Y q₁; P] := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.sum_eq_single q₁]
          · intro q₂ _ hne
            exact hY_cov q₁ q₂ hne.symm
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
      _ = ∑ q₁ : Fin p × Fin S, variance (Y q₁) P :=
          Finset.sum_congr rfl fun q₁ _ ↦ covariance_self (hY_meas q₁).aemeasurable
      _ ≤ ∑ _q₁ : Fin p × Fin S, B ^ 2 := Finset.sum_le_sum fun q₁ _ ↦ hY_var q₁
      _ = (p : ℝ) * (S : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hcoord :
      (fun ω ↦ (thetaPooled g z ξ k ω) d) =
        fun ω ↦ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) * ∑ q : Fin p × Fin S, Y q ω := by
    ext ω
    simp only [thetaPooled_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      Y, f]
    rw [Fintype.sum_prod_type]
  rw [hcoord, variance_const_mul]
  calc
    ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) ^ 2 * variance (fun ω ↦ ∑ q : Fin p × Fin S, Y q ω) P
      ≤ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) ^ 2 * ((p : ℝ) * (S : ℝ) * B ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)
    _ = B ^ 2 / ((p : ℝ) * (S : ℝ)) := by
        field_simp [hp_pos.ne', hS_pos.ne']

/-- Chebyshev concentration bound (Section 4, Eq. (27)) for the `p S` pooled gradient estimator:
`P(‖\theta_{pS}[k] - \theta[k]‖ ≥ ε) ≤ D^2 B^2 / (p S ε^2)`. -/
theorem prob_norm_thetaPooled_sub_ge_le {N D p S : ℕ} [NeZero N] (hp : 0 < p) (hS : 0 < S)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) (k : Fin N)
    (ξ : Fin p → Fin S → Ω → Fin N)
    (hmeas : ∀ r s, Measurable (ξ r s))
    (hindep : iIndepFun (fun q : Fin p × Fin S ↦ ξ q.1 q.2) P)
    (hunif : ∀ r s (i : Fin N), P {ω | ξ r s ω = i} = ENNReal.ofReal (1 / (N : ℝ)))
    {B : ℝ} (hB : ∀ m : Fin N, ‖gradient g (z k - z m)‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ ‖thetaPooled g z ξ k ω - thetaVec g z k‖} ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * B ^ 2 / ((p : ℝ) * (S : ℝ) * ε ^ 2)) := by
  by_cases hD : D = 0
  · subst hD
    have hemp : {ω | ε ≤ ‖thetaPooled g z ξ k ω - thetaVec g z k‖} = ∅ := by
      ext ω
      have hzero : thetaPooled g z ξ k ω - thetaVec g z k = 0 := Subsingleton.elim _ _
      simp [hzero, not_le.mpr hε]
    simp [hemp]
  · have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
    have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
    have hεd_pos : 0 < ε / Real.sqrt (D : ℝ) := div_pos hε hsqrt_pos
    have hsub :
        {ω | ε ≤ ‖thetaPooled g z ξ k ω - thetaVec g z k‖} ⊆
          ⋃ d : Fin D, {ω | ε / Real.sqrt (D : ℝ) ≤
            |(thetaPooled g z ξ k ω) d - (thetaVec g z k) d|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra hall
      push Not at hall
      have hsq_lt :
          ‖thetaPooled g z ξ k ω - thetaVec g z k‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum_lt :
            ∑ d : Fin D, ‖(thetaPooled g z ξ k ω - thetaVec g z k) d‖ ^ 2 <
              ∑ _d : Fin D, (ε / Real.sqrt (D : ℝ)) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hD⟩⟩) ?_
          intro d _
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hεd_pos]; exact hall d)
        calc
          ∑ d : Fin D, ‖(thetaPooled g z ξ k ω - thetaVec g z k) d‖ ^ 2
            < ∑ _d : Fin D, (ε / Real.sqrt (D : ℝ)) ^ 2 := hsum_lt
          _ = (D : ℝ) * (ε / Real.sqrt (D : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ε ^ 2 := by
              rw [div_pow, Real.sq_sqrt hD_pos.le]
              field_simp [hD_pos.ne']
      have hnorm_lt : ‖thetaPooled g z ξ k ω - thetaVec g z k‖ < ε := by
        nlinarith [norm_nonneg (thetaPooled g z ξ k ω - thetaVec g z k)]
      linarith
    have hcoord_bound :
        ∀ d : Fin D,
          P {ω | ε / Real.sqrt (D : ℝ) ≤
            |(thetaPooled g z ξ k ω) d - (thetaVec g z k) d|} ≤
            ENNReal.ofReal (B ^ 2 / ((p : ℝ) * (S : ℝ) * (ε ^ 2 / (D : ℝ)))) := by
      intro d
      let f : Fin N → ℝ := fun i ↦ (gradient g (z k - z i)) d
      let X : Ω → ℝ := fun ω ↦ (thetaPooled g z ξ k ω) d
      have hcoord :
          X = fun ω ↦ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) *
            ∑ r : Fin p, ∑ s : Fin S, f (ξ r s ω) := by
        ext ω
        simp [X, thetaPooled_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
          f]
      have hX_meas : Measurable X := by
        rw [hcoord]
        refine measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ ?_)
        exact Finset.measurable_sum _ fun s _ ↦ (measurable_of_finite f).comp (hmeas r s)
      have hX_bound : ∀ ω, ‖X ω‖ ≤ B := by
        intro ω
        rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        calc
          ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) * |∑ r : Fin p, ∑ s : Fin S, f (ξ r s ω)|
            ≤ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) * ∑ r : Fin p, |∑ s : Fin S, f (ξ r s ω)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) * ∑ r : Fin p, ∑ s : Fin S, |f (ξ r s ω)| :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ ((1 : ℝ) / ((p : ℝ) * (S : ℝ))) * ∑ _r : Fin p, ∑ _s : Fin S, B :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
                  le_trans (by simpa [Real.norm_eq_abs, f] using
                    PiLp.norm_apply_le (gradient g (z k - z (ξ r s ω))) d) (hB (ξ r s ω)))
                (by positivity)
          _ = B := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hp_pos.ne', hS_pos.ne']
      have hX_memLp : MemLp X 2 P :=
        MemLp.of_bound hX_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hX_bound)
      have hX_mean : P[X] = (thetaVec g z k) d :=
        integral_thetaPooled_coord hp hS g z k ξ hmeas hunif d
      have hcheb := meas_ge_le_variance_div_sq hX_memLp hεd_pos
      rw [hX_mean] at hcheb
      refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hvar := variance_thetaPooled_coord_le hp hS g z k ξ hmeas hindep hB d
      calc
        variance X P / (ε / Real.sqrt (D : ℝ)) ^ 2
          ≤ (B ^ 2 / ((p : ℝ) * (S : ℝ))) / (ε / Real.sqrt (D : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hvar (sq_nonneg _)
        _ = B ^ 2 / ((p : ℝ) * (S : ℝ) * (ε ^ 2 / (D : ℝ))) := by
            rw [div_pow, Real.sq_sqrt hD_pos.le, div_div]
    calc
      P {ω | ε ≤ ‖thetaPooled g z ξ k ω - thetaVec g z k‖}
        ≤ P (⋃ d : Fin D, {ω | ε / Real.sqrt (D : ℝ) ≤
            |(thetaPooled g z ξ k ω) d - (thetaVec g z k) d|}) := measure_mono hsub
      _ ≤ ∑ d : Fin D, P {ω | ε / Real.sqrt (D : ℝ) ≤
            |(thetaPooled g z ξ k ω) d - (thetaVec g z k) d|} :=
          measure_iUnion_fintype_le P _
      _ ≤ ∑ _d : Fin D, ENNReal.ofReal (B ^ 2 / ((p : ℝ) * (S : ℝ) * (ε ^ 2 / (D : ℝ)))) :=
          Finset.sum_le_sum fun d _ ↦ hcoord_bound d
      _ = ENNReal.ofReal ((D : ℝ) ^ 2 * B ^ 2 / ((p : ℝ) * (S : ℝ) * ε ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]
          congr 1
          field_simp [hD_pos.ne', hp_pos.ne', hS_pos.ne', hε.ne']

/-- Theorem 2 (Section 4, Eq. (28)): combining local constancy of `friendVCH` on `[n₀, n₀ + l]`
(`l * Δt ≤ Δt₀`) with Chebyshev concentration of the `p(Δt) = ⌊Δt₀ / Δt⌋`-block pooled estimator
`thetaPooled`, the probability that `friendPooled` equals `friendVCH` simultaneously for all steps
`l` with `l * Δt ≤ Δt₀` converges to `1` as `Δt → 0^+` (under the standing regime `0 < Δt < 1`).
-/
theorem tendsto_prob_friendPooled_eq {N D S : ℕ} [NeZero N] (hS : 0 < S)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : EuclideanSpace ℝ (Fin D) → ℝ} {M : ℝ≥0} (hg : LipschitzWith M (gradient g))
    (z₀ : Config N D) (k : Fin N) (n₀ : ℕ)
    {R B δ Δt₀ : ℝ} (hΔt₀ : 0 < Δt₀)
    (hR : ∀ Δt, 0 < Δt → Δt < 1 → ∀ n i j,
      ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ R)
    (hB : ∀ Δt, 0 < Δt → Δt < 1 → ∀ m : Fin N,
      ‖gradient g (detTrajectory g Δt z₀ n₀ k - detTrajectory g Δt z₀ n₀ m)‖ ≤ B)
    (hstab : ∀ Δt, 0 < Δt → Δt < 1 → IsPerturbationStable g (detTrajectory g Δt z₀ n₀) k δ)
    (hsmall : (2 * (M : ℝ) * R + R + 1) * Δt₀ < δ)
    (ξ : ∀ Δt : ℝ, Fin (Nat.floor (Δt₀ / Δt)) → Fin S → Ω → Fin N)
    (hmeas : ∀ Δt, 0 < Δt → Δt < 1 → ∀ r s, Measurable (ξ Δt r s))
    (hindep : ∀ Δt, 0 < Δt → Δt < 1 →
      iIndepFun (fun q : Fin (Nat.floor (Δt₀ / Δt)) × Fin S ↦ ξ Δt q.1 q.2) P)
    (hunif : ∀ Δt, 0 < Δt → Δt < 1 → ∀ r s (i : Fin N),
      P {ω | ξ Δt r s ω = i} = ENNReal.ofReal (1 / (N : ℝ))) :
    Tendsto
      (fun Δt ↦ P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
        friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
          friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k})
      (𝓝[>] 0) (𝓝 1) := by
  have hδ_pos : 0 < δ :=
    ((isPerturbationStable_iff g (detTrajectory g (1 / 2) z₀ n₀) k δ).mp
      (hstab (1 / 2) (by norm_num) (by norm_num))).1
  have hε_pos : 0 < δ / 2 := half_pos hδ_pos
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set B' : ℝ := max B 0
  let Δt_bound : ℝ := min Δt₀ 1
  have hΔt_bound_pos : 0 < Δt_bound := lt_min hΔt₀ zero_lt_one
  have hcompl_bound :
      ∀ Δt ∈ Set.Ioo (0 : ℝ) Δt_bound,
        P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
            friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
              friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k}ᶜ ≤
          ENNReal.ofReal ((D : ℝ) ^ 2 * B' ^ 2 /
            ((Nat.floor (Δt₀ / Δt) : ℝ) * (S : ℝ) * (δ / 2) ^ 2)) := by
    rintro Δt ⟨hΔt_pos, hΔt_lt_bound⟩
    have hΔt_lt : Δt < Δt₀ := lt_of_lt_of_le hΔt_lt_bound (min_le_left _ _)
    have hΔt_lt1 : Δt < 1 := lt_of_lt_of_le hΔt_lt_bound (min_le_right _ _)
    have hp_pos_nat : 0 < Nat.floor (Δt₀ / Δt) :=
      Nat.floor_pos.mpr ((one_le_div hΔt_pos).mpr hΔt_lt.le)
    set z := detTrajectory g Δt z₀ n₀
    have hsub :
        {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
            friendPooled g z (ξ Δt) k ω =
              friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k}ᶜ ⊆
          {ω | δ / 2 ≤ ‖thetaPooled g z (ξ Δt) k ω - thetaVec g z k‖} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω ⊢
      by_contra hlt
      push Not at hlt
      obtain ⟨l, hl, hne⟩ := hω
      have hZ_lt : ‖thetaPooled g z (ξ Δt) k ω - thetaVec g z k‖ < δ := by linarith
      have hrew : thetaVec g z k + (thetaPooled g z (ξ Δt) k ω - thetaVec g z k) =
          thetaPooled g z (ξ Δt) k ω := add_sub_cancel _ _
      have hpool_eq : friendPooled g z (ξ Δt) k ω = friendVCH g z k := by
        rw [friendPooled_def, ← hrew]
        exact ((isPerturbationStable_iff g z k δ).mp (hstab Δt hΔt_pos hΔt_lt1)).2 _ z hZ_lt
          (fun j ↦ by rw [sub_self, norm_zero]; exact hδ_pos)
      have hloc_eq := friendVCH_locally_constant hg hΔt_pos hΔt₀ z₀
        (hR Δt hΔt_pos hΔt_lt1) k n₀ (hstab Δt hΔt_pos hΔt_lt1) hsmall hl
      exact hne (hpool_eq.trans hloc_eq.symm)
    refine (measure_mono hsub).trans ?_
    exact prob_norm_thetaPooled_sub_ge_le hp_pos_nat hS P g z k (ξ Δt)
      (hmeas Δt hΔt_pos hΔt_lt1) (hindep Δt hΔt_pos hΔt_lt1) (hunif Δt hΔt_pos hΔt_lt1)
      (fun m ↦ (hB Δt hΔt_pos hΔt_lt1 m).trans (le_max_left B 0)) hε_pos
  have hcompl_tendsto :
      Tendsto
        (fun Δt ↦ P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
            friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
              friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k}ᶜ)
        (𝓝[>] 0) (𝓝 0) := by
    have hdiv_atTop : Tendsto (fun Δt : ℝ ↦ Δt₀ / Δt) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul_atTop hΔt₀ tendsto_inv_nhdsGT_zero
    have hfloor_atTop : Tendsto (fun Δt : ℝ ↦ (Nat.floor (Δt₀ / Δt) : ℝ)) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono (fun Δt ↦ (Nat.sub_one_lt_floor (Δt₀ / Δt)).le) ?_
      exact tendsto_atTop_add_const_right (𝓝[>] 0) (-1) hdiv_atTop
    have hdenom_atTop :
        Tendsto (fun Δt : ℝ ↦ (Nat.floor (Δt₀ / Δt) : ℝ) * (S : ℝ) * (δ / 2) ^ 2)
          (𝓝[>] 0) atTop := by
      have hc_pos : 0 < (S : ℝ) * (δ / 2) ^ 2 := by positivity
      simpa [mul_assoc] using Tendsto.atTop_mul_const hc_pos hfloor_atTop
    have hreal_zero :
        Tendsto
          (fun Δt : ℝ ↦ (D : ℝ) ^ 2 * B' ^ 2 /
            ((Nat.floor (Δt₀ / Δt) : ℝ) * (S : ℝ) * (δ / 2) ^ 2))
          (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdenom_atTop
    have henn_zero :
        Tendsto
          (fun Δt : ℝ ↦ ENNReal.ofReal ((D : ℝ) ^ 2 * B' ^ 2 /
            ((Nat.floor (Δt₀ / Δt) : ℝ) * (S : ℝ) * (δ / 2) ^ 2)))
          (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal hreal_zero
      rwa [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn_zero
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hΔt_bound_pos] with Δt hΔt
    exact hcompl_bound Δt hΔt
  have hmeas_event :
      ∀ᶠ Δt in 𝓝[>] (0 : ℝ),
        MeasurableSet {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
          friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
            friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k} := by
    filter_upwards [Ioo_mem_nhdsGT hΔt_bound_pos] with Δt ⟨hΔt_pos, hΔt_lt_bound⟩
    have hΔt_lt1 : Δt < 1 := lt_of_lt_of_le hΔt_lt_bound (min_le_right _ _)
    set z := detTrajectory g Δt z₀ n₀
    have hpool_meas : Measurable (friendPooled g z (ξ Δt) k) := by
      let tuple : Ω → (Fin (Nat.floor (Δt₀ / Δt)) → Fin S → Fin N) := fun ω r s ↦ ξ Δt r s ω
      have htuple : Measurable tuple :=
        Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ hmeas Δt hΔt_pos hΔt_lt1 r s
      let evalFn : (Fin (Nat.floor (Δt₀ / Δt)) → Fin S → Fin N) → Fin N := fun f ↦
        argStarMax (vchIndices z) (vchIndices_nonempty z) fun j ↦
          inner ℝ (((1 : ℝ) / ((Nat.floor (Δt₀ / Δt) : ℝ) * (S : ℝ))) •
            ∑ r, ∑ s, gradient g (z k - z (f r s))) (z j - z k)
      change Measurable (evalFn ∘ tuple)
      exact (measurable_of_finite evalFn).comp htuple
    have heq_iInter :
        {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
          friendPooled g z (ξ Δt) k ω = friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k} =
        ⋂ l ∈ Finset.Iic (Nat.floor (Δt₀ / Δt)),
          {ω | (l : ℝ) * Δt ≤ Δt₀ →
            friendPooled g z (ξ Δt) k ω = friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Iic]
      refine ⟨fun h l _ ↦ h l, fun h l hl ↦ h l ?_ hl⟩
      exact Nat.le_floor ((le_div_iff₀ hΔt_pos).mpr hl)
    rw [heq_iInter]
    refine Finset.measurableSet_biInter _ fun l _ ↦ ?_
    by_cases hl : (l : ℝ) * Δt ≤ Δt₀
    · simp only [hl, forall_true_left]
      exact hpool_meas (measurableSet_singleton _)
    · simp [hl]
  have hsum_one :
      ∀ᶠ Δt in 𝓝[>] (0 : ℝ),
        P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
            friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
              friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k} +
          P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
            friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
              friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k}ᶜ = 1 := by
    filter_upwards [hmeas_event] with Δt hm
    exact prob_add_prob_compl hm
  have h_eq :
      (fun Δt ↦ P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
          friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
            friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k}) =ᶠ[𝓝[>] 0]
        fun Δt ↦ 1 - P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
          friendPooled g (detTrajectory g Δt z₀ n₀) (ξ Δt) k ω =
            friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k}ᶜ := by
    filter_upwards [hsum_one] with Δt hs
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top P _) hs
  rw [tendsto_congr' h_eq]
  have hsub1 := ENNReal.Tendsto.sub tendsto_const_nhds hcompl_tendsto (Or.inl ENNReal.one_ne_top)
  rwa [tsub_zero] at hsub1

end

end Papers.arxiv_2312_14599
