module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v1),
   https://arxiv.org/abs/2306.15865v1, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceOptimality
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2306_15865.SpectralContraction

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Minimum Variance Unbiased Estimation with Signal DP

This module formalizes Theorem 3.1 of Marios Papachristou and M. Amin Rahimian, *Differentially
Private Distributed Estimation and Learning* (`arXiv:2306.15865v1`, Section `\label{sec:MVUE}`
and Subsection `\label{proof:theorem:cop_min_var_unbiased_estimation_signal}`), covering:

- Cost of Privacy (CoP) MSE and expected $\ell_2$ bounds for general zero-mean uncorrelated or
  pairwise independent perturbations;
- Total Error (TE) bounds for fixed and random private signals;
- Variance and CoP optimality of Laplace noise over all
  $(\varepsilon / \Delta)$-metric-shift-indistinguishable perturbations in $L^2$, including the
  differentiable log-Lipschitz density criterion;
- Sharp and linear-in-$n$ Signal DP Total Error bounds with a joint non-vacuity witness on
  $K_2$ with Metropolis--Hastings weights and independent Laplace noise.

## Main declarations

- `Papers.arxiv_2306_15865.mvue_cop_sq_bound`, `Papers.arxiv_2306_15865.mvue_cop_bound`,
  `Papers.arxiv_2306_15865.mvue_cop_sq_bound_of_pairwise_indep`,
  `Papers.arxiv_2306_15865.mvue_cop_bound_of_pairwise_indep`: Cost of Privacy bounds.
- `Papers.arxiv_2306_15865.mvue_totalError_bound`,
  `Papers.arxiv_2306_15865.mvue_totalError_bound_random`: Total Error bounds.
- `Papers.arxiv_2306_15865.mvue_laplace_optimal_signalDP`,
  `Papers.arxiv_2306_15865.mvue_laplace_optimal_signalDP_density`: Laplace variance and CoP
  optimality under Signal DP.
- `Papers.arxiv_2306_15865.mvue_signalDP_totalError_laplace`,
  `Papers.arxiv_2306_15865.mvue_signalDP_totalError_laplace_linear`,
  `Papers.arxiv_2306_15865.mvue_signalDP_joint_witness`: sharp and $O(n(\beta^\star)^t
  (M_n + \Delta/\varepsilon) + \Delta/\varepsilon)$ Signal DP Total Error bounds and witness.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v1`):

- Section `\label{sec:MVUE}` (lines 407--436): Theorem
  `\label{theorem:cop_min_var_unbiased_estimation_signal}` and `\label{eq:MVUE-signal-DP-bound}`.
- Subsection `\label{proof:theorem:cop_min_var_unbiased_estimation_signal}` (lines 688--736):
  `\label{supp:eq:mvue_total_bound}` and variance minimization via Laplace noise.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_15865

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Reusable Bochner $L^2$ and Laplace Helpers -/

/-- Strong measurability of `ω ↦ toEuclid (M *ᵥ (fun j ↦ d j ω))` from coordinatewise strong
measurability. -/
theorem aesm_toEuclid_mulVec {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → Ω → ℝ}
    (hd : ∀ i : Fin n, AEStronglyMeasurable (d i) P) :
    AEStronglyMeasurable (fun ω ↦ toEuclid (M *ᵥ (fun j ↦ d j ω))) P := by
  have hpi : AEStronglyMeasurable (fun ω ↦ M *ᵥ (fun j ↦ d j ω)) P := by
    refine AEMeasurable.aestronglyMeasurable ?_
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    have hcoord : (fun ω ↦ (M *ᵥ (fun j ↦ d j ω)) i) =
        fun ω ↦ ∑ j : Fin n, M i j * d j ω := by
      ext ω; simp [Matrix.mulVec, dotProduct]
    rw [hcoord]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hd j).const_mul (M i j)).aemeasurable
  simp_rw [toEuclid_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_aestronglyMeasurable hpi

/-- Integrability of `ω ↦ ‖toEuclid (M *ᵥ (fun j ↦ d j ω))‖ ^ 2` when each `d i` is in
$L^2(P)$. -/
theorem integrable_sq_norm_mulVec {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → Ω → ℝ} (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) :
    Integrable (fun ω ↦ ‖toEuclid (M *ᵥ (fun j ↦ d j ω))‖ ^ 2) P := by
  have hcoord : ∀ i : Fin n, Integrable (fun ω ↦ (∑ j : Fin n, M i j * d j ω) ^ 2) P := by
    intro i
    have hm : MemLp (fun ω ↦ ∑ j : Fin n, M i j * d j ω) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hL2 j).const_mul (M i j)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have heq : (fun ω ↦ ‖toEuclid (M *ᵥ (fun j ↦ d j ω))‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, (∑ j : Fin n, M i j * d j ω) ^ 2 := by
    ext ω; rw [norm_toEuclid_sq]; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ hcoord i

/-- $L^2(P)$ membership of `ω ↦ ‖toEuclid (M *ᵥ (fun j ↦ d j ω))‖` when each `d i` is in
$L^2(P)$. -/
theorem memLp_pow_mulVec {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → Ω → ℝ} (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) :
    MemLp (fun ω ↦ ‖toEuclid (M *ᵥ (fun j ↦ d j ω))‖) 2 P := by
  have haesm := (aesm_toEuclid_mulVec M fun i ↦ (hL2 i).aestronglyMeasurable).norm
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_sq_norm_mulVec M hL2

/-- Integrability of `(∑ j : ι, d j ω) ^ 2` for finite sums of $L^2(P)$ random variables. -/
theorem integrable_sq_sum_of_memLp {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ι → Ω → ℝ} (hL2 : ∀ i : ι, MemLp (d i) 2 P) :
    Integrable (fun ω ↦ (∑ j : ι, d j ω) ^ 2) P := by
  have hsum : MemLp (fun ω ↦ ∑ j : ι, d j ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hL2 j
  exact (memLp_two_iff_integrable_sq hsum.aestronglyMeasurable).mp hsum

/-- Second moment equals variance for zero-mean $L^2(P)$ random variables. -/
theorem integral_sq_eq_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hL2 : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    ∫ ω, X ω ^ 2 ∂P = variance X P :=
  (variance_of_integral_eq_zero hL2.aemeasurable hmean).symm

/-- Variance additivity $\mathbb{E}[(\sum_j d_j)^2] = \sum_j \mathrm{Var}(d_j)$ for zero-mean
pairwise uncorrelated $L^2(P)$ random variables indexed by any finite type `ι`. -/
theorem integral_sq_sum_eq_sum_variance {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ι → Ω → ℝ}
    (hL2 : ∀ i : ι, MemLp (d i) 2 P) (hmean : ∀ i : ι, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : ι ↦ cov[d i, d j; P] = 0) :
    ∫ ω, (∑ j : ι, d j ω) ^ 2 ∂P = ∑ j : ι, variance (d j) P := by
  have hsum_L2 : MemLp (fun ω ↦ ∑ j : ι, d j ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hL2 j
  have hsum_mean : ∫ ω, ∑ j : ι, d j ω ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hL2 j).integrable one_le_two]
    simp [hmean]
  rw [integral_sq_eq_variance hsum_L2 hsum_mean, variance_fun_sum hL2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hL2 i).aemeasurable
  · exact fun j _ hji ↦ huncorr hji.symm
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Jensen / Cauchy--Schwarz $L^1$--$L^2$ inequality $\mathbb{E}[f] \le \sqrt{\mathbb{E}[f^2]}$
on a probability space. -/
theorem integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, f ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf h1
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Centered Laplace distribution $\mathrm{Lap}(0, b)$ lies in $L^2$ for every
$b \in \mathbb{R}$. -/
theorem memLp_two_id_laplaceMeasure_zero (b : ℝ) :
    MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 b) := by
  by_cases hb : b ≤ 0
  · rw [TauCeti.Probability.laplaceMeasure_of_nonpos hb]
    exact memLp_measure_zero
  · have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.laplaceMeasure 0 b) := by
      simpa [sub_zero, sq_abs] using h2
    exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq

/-! ### 2. Theorem 3.1(1): Cost of Privacy and Total Error Bounds -/

private lemma integral_sq_norm_sub_nonPrivateMVUE_le {S : Type*} {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Fin n → S) {d : Fin n → Ω → ℝ}
    (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    ∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2 ∂P ≤
      (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)) *
        ∑ j : Fin n, variance (d j) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hpowDS : A ^ t ∈ doublyStochastic ℝ (Fin n) := (doublyStochastic ℝ (Fin n)).pow_mem hDS t
  have hpowSymm : (A ^ t).IsSymm := hA.pow t
  let x : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ toEuclid (fun j ↦ d j ω)
  have hpt : ∀ ω : Ω,
      ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
          toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2 ≤
        ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 +
          spectralBeta A hA ^ (2 * t) * ‖perpConsensus (x ω)‖ ^ 2 := by
    intro ω
    rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    have hx_split :
        toEuclid ((A ^ t) *ᵥ (x ω).ofLp) =
          ⟪unitConsensusVec n, x ω⟫_ℝ • unitConsensusVec n +
            toEuclid ((A ^ t) *ᵥ (perpConsensus (x ω)).ofLp) := by
      have hde : (x ω).ofLp =
          (⟪unitConsensusVec n, x ω⟫_ℝ • unitConsensusVec n).ofLp +
            (perpConsensus (x ω)).ofLp := by
        ext i; simp [perpConsensus_def]
      rw [hde, Matrix.mulVec_add, toEuclid_add]
      congr 1
      have hsm : (A ^ t) *ᵥ (⟪unitConsensusVec n, x ω⟫_ℝ • unitConsensusVec n).ofLp =
          (⟪unitConsensusVec n, x ω⟫_ℝ • unitConsensusVec n).ofLp := by
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, mulVec_unitConsensusVec hpowDS]
      rw [hsm, toEuclid_ofLp]
    have horth :
        ⟪⟪unitConsensusVec n, x ω⟫_ℝ • unitConsensusVec n,
          toEuclid ((A ^ t) *ᵥ (perpConsensus (x ω)).ofLp)⟫_ℝ = 0 := by
      rw [inner_smul_left, conj_trivial, inner_toEuclid_mulVec_symm hpowSymm,
        mulVec_unitConsensusVec hpowDS, toEuclid_ofLp, inner_unitConsensusVec_perpConsensus,
        mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← sq] at hpyth
    rw [← hx_split] at hpyth
    rw [norm_smul, norm_unitConsensusVec, mul_one, Real.norm_eq_abs, sq_abs] at hpyth
    have hcon := norm_pow_mulVec_le_spectralBeta hA hDS
      (inner_unitConsensusVec_perpConsensus (x ω)) t
    have hcon_sq :
        ‖toEuclid ((A ^ t) *ᵥ (perpConsensus (x ω)).ofLp)‖ ^ 2 ≤
          spectralBeta A hA ^ (2 * t) * ‖perpConsensus (x ω)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcon 2
      simpa [mul_pow, ← pow_mul, mul_comm t 2] using hsq
    have hx_ofLp : (x ω).ofLp = fun j ↦ d j ω := ofLp_toEuclid _
    rw [← hx_ofLp]
    linarith
  have hu_eq : ∀ ω : Ω, ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 =
      (n : ℝ)⁻¹ * (∑ j : Fin n, d j ω) ^ 2 := by
    intro ω
    rw [inner_unitConsensusVec, mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
    simp_rw [x, toEuclid_apply]
  have hperp_eq : ∀ ω : Ω, ‖perpConsensus (x ω)‖ ^ 2 =
      (∑ j : Fin n, d j ω ^ 2) - (n : ℝ)⁻¹ * (∑ j : Fin n, d j ω) ^ 2 := by
    intro ω
    have hpy := norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq (x ω)
    rw [hu_eq ω, norm_toEuclid_sq] at hpy
    linarith
  have hint_lhs : Integrable (fun ω ↦
      ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2) P := by
    have hrew : (fun ω ↦
        ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
          toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2) =
        fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖ ^ 2 := by
      ext ω; rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    rw [hrew]
    exact integrable_sq_norm_mulVec (A ^ t) hL2
  have hint_sum : Integrable (fun ω ↦ (∑ j : Fin n, d j ω) ^ 2) P :=
    integrable_sq_sum_of_memLp hL2
  have hint_u : Integrable (fun ω ↦ ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2) P := by
    simpa [hu_eq] using hint_sum.const_mul (n : ℝ)⁻¹
  have hint_sq : Integrable (fun ω ↦ ∑ j : Fin n, d j ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq (hL2 j).aestronglyMeasurable).mp (hL2 j)
  have hint_perp : Integrable (fun ω ↦ ‖perpConsensus (x ω)‖ ^ 2) P := by
    convert hint_sq.sub (hint_sum.const_mul (n : ℝ)⁻¹) using 1
    ext ω; exact hperp_eq ω
  have hint_rhs : Integrable (fun ω ↦
      ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 +
        spectralBeta A hA ^ (2 * t) * ‖perpConsensus (x ω)‖ ^ 2) P :=
    hint_u.add (hint_perp.const_mul _)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add hint_u (hint_perp.const_mul _), integral_const_mul] at hint_le
  have hIu : ∫ ω, ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 ∂P =
      (n : ℝ)⁻¹ * ∑ j : Fin n, variance (d j) P := by
    simp_rw [hu_eq]
    rw [integral_const_mul, integral_sq_sum_eq_sum_variance hL2 hmean huncorr]
  have hIsq : ∫ ω, ∑ j : Fin n, d j ω ^ 2 ∂P = ∑ j : Fin n, variance (d j) P := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq (hL2 j).aestronglyMeasurable).mp (hL2 j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_sq_eq_variance (hL2 j) (hmean j)
  have hIperp : ∫ ω, ‖perpConsensus (x ω)‖ ^ 2 ∂P =
      ((n : ℝ) - 1) / (n : ℝ) * ∑ j : Fin n, variance (d j) P := by
    simp_rw [hperp_eq]
    rw [integral_sub hint_sq (hint_sum.const_mul (n : ℝ)⁻¹), integral_const_mul, hIsq,
      integral_sq_sum_eq_sum_variance hL2 hmean huncorr]
    field_simp [hn_pos.ne']
  rw [hIu, hIperp] at hint_le
  refine hint_le.trans_eq ?_
  rw [one_div]
  ring

/-- Sharp Cost of Privacy MSE bound for distributed MVUE:
$\mathbb{E}[\|\vec{\nu}_t - \vec{\mu}_t\|_2^2] \le
\bigl(\frac{1}{n} + \frac{n-1}{n}(\beta^\star)^{2t}\bigr) \sum_{j=1}^n \mathrm{Var}(d_j)$. -/
theorem mvue_cop_sq_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S) {d : Fin n → Ω → ℝ}
    (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    ∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2 ∂P ≤
      (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)) *
        ∑ j : Fin n, variance (d j) P :=
  integral_sq_norm_sub_nonPrivateMVUE_le hA hDS ξ s hL2 hmean huncorr t

/-- Theorem 3.1(1) Cost of Privacy bound:
$\mathbb{E}[\|\vec{\nu}_t - \vec{\mu}_t\|_2] \le (1 + \sqrt{n-1}(\beta^\star)^t)
\sqrt{\sum_{j=1}^n \mathrm{Var}(d_j)}$. -/
theorem mvue_cop_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S) {d : Fin n → Ω → ℝ}
    (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ ↦ nonPrivateMVUE A ξ s t) ≤
      (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
        Real.sqrt (∑ j : Fin n, variance (d j) P) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hL2_norm : MemLp (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ s t)‖) 2 P := by
    have hrew : (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖) =
        fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖ := by
      ext ω; rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    rw [hrew]
    exact memLp_pow_mulVec (A ^ t) hL2
  have hjensen := integral_le_sqrt_integral_sq hL2_norm
  have hsq := mvue_cop_sq_bound hA hDS ξ s hL2 hmean huncorr t
  have hcoeff_le :
      1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t) ≤
        (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 := by
    have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 hn_pos.le
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn_ge1
    have h2n : ((n : ℝ) - 1) / (n : ℝ) ≤ (n : ℝ) - 1 := div_le_self hn1_nn hn_ge1
    have hβ_nn : 0 ≤ spectralBeta A hA ^ (2 * t) := pow_nonneg (spectralBeta_nonneg A hA) _
    have hsq_term : (Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 =
        ((n : ℝ) - 1) * spectralBeta A hA ^ (2 * t) := by
      rw [mul_pow, Real.sq_sqrt hn1_nn, ← pow_mul, mul_comm t 2]
    have hcross : 0 ≤ Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralBeta_nonneg A hA) t)
    calc
      1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)
          ≤ 1 + ((n : ℝ) - 1) * spectralBeta A hA ^ (2 * t) :=
            add_le_add h1n (mul_le_mul_of_nonneg_right h2n hβ_nn)
      _ ≤ (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 := by
            nlinarith [hsq_term, hcross]
  have hvar_nn : 0 ≤ ∑ j : Fin n, variance (d j) P :=
    Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _
  have hfac_nn : 0 ≤ 1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t :=
    add_nonneg zero_le_one
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralBeta_nonneg A hA) t))
  rw [expectedL2Error_def]
  calc
    ∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖ ∂P
        ≤ Real.sqrt (∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
            toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2 ∂P) := hjensen
    _ ≤ Real.sqrt ((1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 *
          ∑ j : Fin n, variance (d j) P) :=
          Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_right hcoeff_le hvar_nn))
    _ = (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
          Real.sqrt (∑ j : Fin n, variance (d j) P) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nn]

/-- Pairwise-independent Cost of Privacy MSE corollary. -/
theorem mvue_cop_sq_bound_of_pairwise_indep {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S)
    {d : Fin n → Ω → ℝ} (hL2 : ∀ i : Fin n, MemLp (d i) 2 P)
    (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (hindep : Pairwise fun i j : Fin n ↦ d i ⟂ᵢ[P] d j) (t : ℕ) :
    ∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2 ∂P ≤
      (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)) *
        ∑ j : Fin n, variance (d j) P :=
  mvue_cop_sq_bound hA hDS ξ s hL2 hmean
    (fun i j hij ↦ (hindep hij).covariance_eq_zero (hL2 i) (hL2 j)) t

/-- Pairwise-independent Cost of Privacy bound corollary. -/
theorem mvue_cop_bound_of_pairwise_indep {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S)
    {d : Fin n → Ω → ℝ} (hL2 : ∀ i : Fin n, MemLp (d i) 2 P)
    (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (hindep : Pairwise fun i j : Fin n ↦ d i ⟂ᵢ[P] d j) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ ↦ nonPrivateMVUE A ξ s t) ≤
      (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
        Real.sqrt (∑ j : Fin n, variance (d j) P) :=
  mvue_cop_bound hA hDS ξ s hL2 hmean
    (fun i j hij ↦ (hindep hij).covariance_eq_zero (hL2 i) (hL2 j)) t

/-- Theorem 3.1(1) Total Error bound (`\label{eq:MVUE-signal-DP-bound}` and
`\label{supp:eq:mvue_total_bound}`) for fixed private signals $s$:
$\mathbb{E}[\|\vec{\nu}_t - \mathbf{1}\hat{m}_\theta\|_2] \le
(1 + \sqrt{n-1}(\beta^\star)^t) \sqrt{\sum_{j=1}^n \mathrm{Var}(d_j)} +
\sqrt{n(n-1)}(\beta^\star)^t M_n$. -/
theorem mvue_totalError_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S) {d : Fin n → Ω → ℝ}
    (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ _ ↦ centralizedMVUE ξ s) ≤
      (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
          Real.sqrt (∑ j : Fin n, variance (d j) P) +
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
  have hXY : Integrable (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ s t)‖) P := by
    have hrew : (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖) =
        fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖ := by
      ext ω; rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    rw [hrew]
    exact (memLp_pow_mulVec (A ^ t) hL2).integrable one_le_two
  have hYZ : Integrable (fun _ : Ω ↦ ‖toEuclid (nonPrivateMVUE A ξ s t) -
      toEuclid (fun _ ↦ centralizedMVUE ξ s)‖) P := integrable_const _
  have htri := expectedL2Error_triangle P hXY hYZ
  have hcop := mvue_cop_bound hA hDS ξ s hL2 hmean huncorr t
  have hcod : expectedL2Error P (fun _ ↦ nonPrivateMVUE A ξ s t)
      (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
    rw [expectedL2Error_def, integral_const, probReal_univ, one_smul, ← consensusVec_eq_toEuclid]
    exact nonPrivateMVUE_sub_consensus_norm_le_mul hA hDS ξ s t
  linarith

/-- Total Error bound for random signals $s(\omega)$ with uniform bound
`maxAbsStat ξ (s ω) ≤ M_n`. -/
theorem mvue_totalError_bound_random {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Ω → Fin n → S) {M_n : ℝ}
    (hs_meas : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ ξ (s ω i)) P)
    (hs_bound : ∀ ω : Ω, maxAbsStat ξ (s ω) ≤ M_n) {d : Fin n → Ω → ℝ}
    (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ (s ω) (fun j ↦ d j ω) t)
        (fun ω _ ↦ centralizedMVUE ξ (s ω)) ≤
      (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
          Real.sqrt (∑ j : Fin n, variance (d j) P) +
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * M_n := by
  have hXY : Integrable (fun ω ↦ ‖toEuclid (privateMVUE A ξ (s ω) (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ (s ω) t)‖) P := by
    have hrew : (fun ω ↦ ‖toEuclid (privateMVUE A ξ (s ω) (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ (s ω) t)‖) =
        fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖ := by
      ext ω; rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    rw [hrew]
    exact (memLp_pow_mulVec (A ^ t) hL2).integrable one_le_two
  have hcod_pt : ∀ ω : Ω,
      ‖toEuclid (nonPrivateMVUE A ξ (s ω) t) -
        toEuclid (fun _ ↦ centralizedMVUE ξ (s ω))‖ ≤
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * M_n := by
    intro ω
    rw [← consensusVec_eq_toEuclid]
    refine (nonPrivateMVUE_sub_consensus_norm_le_mul hA hDS ξ (s ω) t).trans ?_
    exact mul_le_mul_of_nonneg_left (hs_bound ω)
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralBeta_nonneg A hA) t))
  have hYZ_meas : AEStronglyMeasurable
      (fun ω ↦ ‖toEuclid (nonPrivateMVUE A ξ (s ω) t) -
        toEuclid (fun _ ↦ centralizedMVUE ξ (s ω))‖) P := by
    have hpi : AEStronglyMeasurable
        (fun ω ↦ nonPrivateMVUE A ξ (s ω) t -
          (fun _ : Fin n ↦ centralizedMVUE ξ (s ω))) P := by
      refine AEMeasurable.aestronglyMeasurable ?_
      refine aemeasurable_pi_iff.mpr fun i ↦ ?_
      have hcoord : (fun ω ↦ (nonPrivateMVUE A ξ (s ω) t -
          (fun _ : Fin n ↦ centralizedMVUE ξ (s ω))) i) =
          fun ω ↦ (∑ j : Fin n, (A ^ t) i j * ξ (s ω j)) -
            (n : ℝ)⁻¹ * ∑ j : Fin n, ξ (s ω j) := by
        ext ω
        simp [nonPrivateMVUE_eq_pow_mulVec, Matrix.mulVec, dotProduct, centralizedMVUE_def]
      rw [hcoord]
      exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hs_meas j).const_mul ((A ^ t) i j)).sub
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          hs_meas j).const_mul _)).aemeasurable
    have hdiff : AEStronglyMeasurable
        (fun ω ↦ toEuclid (nonPrivateMVUE A ξ (s ω) t) -
          toEuclid (fun _ ↦ centralizedMVUE ξ (s ω))) P := by
      simp_rw [← toEuclid_sub, toEuclid_def]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_aestronglyMeasurable hpi
    exact hdiff.norm
  have hYZ : Integrable (fun ω ↦ ‖toEuclid (nonPrivateMVUE A ξ (s ω) t) -
      toEuclid (fun _ ↦ centralizedMVUE ξ (s ω))‖) P :=
    Integrable.of_bound hYZ_meas
      (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * M_n)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hcod_pt ω)
  have htri := expectedL2Error_triangle P hXY hYZ
  have hcop : expectedL2Error P (fun ω ↦ privateMVUE A ξ (s ω) (fun j ↦ d j ω) t)
      (fun ω ↦ nonPrivateMVUE A ξ (s ω) t) ≤
      (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
        Real.sqrt (∑ j : Fin n, variance (d j) P) := by
    have hcop0 := mvue_cop_bound hA hDS (id : ℝ → ℝ) (fun _ : Fin n ↦ (0 : ℝ))
      hL2 hmean huncorr t
    refine le_trans ?_ hcop0
    rw [expectedL2Error_def, expectedL2Error_def]
    refine le_of_eq (integral_congr_ae (ae_of_all P fun ω ↦ ?_))
    dsimp only
    rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE, ← toEuclid_sub,
      privateMVUE_sub_nonPrivateMVUE]
  have hcod : expectedL2Error P (fun ω ↦ nonPrivateMVUE A ξ (s ω) t)
      (fun ω _ ↦ centralizedMVUE ξ (s ω)) ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * M_n := by
    rw [expectedL2Error_def]
    calc
      ∫ ω, ‖toEuclid (nonPrivateMVUE A ξ (s ω) t) -
          toEuclid (fun _ ↦ centralizedMVUE ξ (s ω))‖ ∂P
          ≤ ∫ _ : Ω, Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) *
              spectralBeta A hA ^ t * M_n ∂P :=
            integral_mono hYZ (integrable_const _) hcod_pt
      _ = Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * M_n := by
            simp [probReal_univ]
  linarith

/-! ### 3. Theorem 3.1(2): Laplace Optimality and Total Error Under Signal DP -/

/-- Theorem 3.1(2) Laplace variance and CoP optimality over all
$(\varepsilon / \Delta)$-metric-shift-indistinguishable noise laws in $L^2$. -/
theorem mvue_laplace_optimal_signalDP {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (ξ : ℝ → ℝ) {Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ)
    (hε : 0 < ε) (μ : Fin n → Measure ℝ)
    (hμ : ∀ j : Fin n, InformationTheory.IsMetricShiftIndistinguishable (ε / Δ) (μ j))
    (hL2 : ∀ j : Fin n, MemLp id 2 (μ j)) (t : ℕ) :
    IsMetricSignalDP ξ (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ε ∧
      variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) = 2 * (Δ / ε) ^ 2 ∧
      (∀ j : Fin n,
        variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ≤ variance id (μ j)) ∧
      (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)) *
          ∑ _j : Fin n, variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ≤
        (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)) *
          ∑ j : Fin n, variance id (μ j) ∧
      (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
          Real.sqrt
            (∑ _j : Fin n, variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε))) ≤
        (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
          Real.sqrt (∑ j : Fin n, variance (id : ℝ → ℝ) (μ j)) := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hvar_eq : variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) = 2 * (Δ / ε) ^ 2 :=
    TauCeti.Probability.variance_id_laplaceMeasure hb 0
  have hvar_le : ∀ j : Fin n,
      variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ≤ variance id (μ j) :=
    fun j ↦ InformationTheory.variance_laplaceMeasure_le_of_isMetricShiftIndistinguishable hΔ hε
      (hμ j) (hL2 j)
  have hsum_le :
      ∑ _j : Fin n, variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ≤
        ∑ j : Fin n, variance id (μ j) := Finset.sum_le_sum fun j _ ↦ hvar_le j
  have hcoeff_nn :
      0 ≤ 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have h1n : 0 ≤ 1 / (n : ℝ) := by positivity
    have h2n : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hn1) (by positivity)
    exact add_nonneg h1n (mul_nonneg h2n (pow_nonneg (spectralBeta_nonneg A hA) _))
  have hfac_nn : 0 ≤ 1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t :=
    add_nonneg zero_le_one
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralBeta_nonneg A hA) t))
  refine ⟨isMetricSignalDP_laplaceMeasure hξ hΔ hε, hvar_eq, hvar_le,
    mul_le_mul_of_nonneg_left hsum_le hcoeff_nn,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) hfac_nn⟩

/-- Differentiable log-Lipschitz density optimality for Theorem 3.1(2): any differentiable
probability density satisfying $|p'(u)| \le \frac{\varepsilon}{\Delta} p(u)$ gives
$\varepsilon$-Signal DP and has second moment at least $2 (\Delta / \varepsilon)^2$, attained by
$\mathrm{Lap}(\Delta/\varepsilon)$. -/
theorem mvue_laplace_optimal_signalDP_density {n : ℕ} (ξ : ℝ → ℝ) {Δ ε : ℝ}
    (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (p : Fin n → ℝ → ℝ)
    (hp_nonneg : ∀ j x, 0 ≤ p j x) (hp_diff : ∀ j, Differentiable ℝ (p j))
    (hp_mass : ∀ j, ∫ x, p j x = 1)
    (hp_lip : ∀ j x, |deriv (p j) x| ≤ (ε / Δ) * p j x)
    (hp_sq : ∀ j, Integrable (fun x : ℝ ↦ x ^ 2 * p j x) volume) :
    (∀ j : Fin n, IsMetricSignalDP ξ (volume.withDensity fun x ↦ ENNReal.ofReal (p j x)) ε) ∧
      (∀ j : Fin n, variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ≤
        ∫ x : ℝ, x ^ 2 * p j x) := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hvar : variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) = 2 / (ε / Δ) ^ 2 := by
    rw [TauCeti.Probability.variance_id_laplaceMeasure hb 0]
    field_simp [hΔ.ne', hε.ne']
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hμ := InformationTheory.isMetricShiftIndistinguishable_withDensity_of_abs_deriv_le
      (hp_nonneg j) (hp_diff j) (hp_mass j) (hp_lip j)
    rw [isMetricSignalDP_iff]
    intro s s'
    rw [signalDPQuery_def, signalDPQuery_def]
    exact hμ.lipschitz_query_of_le_mul hΔ (fun a b ↦ (hasGlobalSensitivity_iff.mp hξ).2 a b) s s'
  · rw [hvar]
    exact InformationTheory.two_div_sq_le_integral_sq_mul_of_abs_deriv_le (hp_nonneg j)
      (hp_diff j) (hp_mass j) (hp_lip j) (hp_sq j)

/-- Sharp Total Error upper bound helper for uncorrelated centered Laplace noise with per-node
scales $b_j \le B$. -/
theorem mvue_laplace_totalError_helper {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S)
    {d : Fin n → Ω → ℝ} {b : Fin n → ℝ} {B : ℝ} (hB : 0 < B)
    (hb_pos : ∀ j : Fin n, 0 < b j) (hb_le : ∀ j : Fin n, b j ≤ B)
    (hd_law : ∀ j : Fin n, HasLaw (d j) (TauCeti.Probability.laplaceMeasure 0 (b j)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt 2 * (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) * B +
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hL2 : ∀ j : Fin n, MemLp (d j) 2 P :=
    fun j ↦ (hd_law j).memLp (memLp_two_id_laplaceMeasure_zero (b j))
  have hmean : ∀ j : Fin n, ∫ ω, d j ω ∂P = 0 := fun j ↦ by
    rw [(hd_law j).integral_eq, TauCeti.Probability.integral_id_laplaceMeasure (hb_pos j) 0]
  have hvar_le : ∀ j : Fin n, variance (d j) P ≤ 2 * B ^ 2 := fun j ↦ by
    rw [(hd_law j).variance_eq, TauCeti.Probability.variance_id_laplaceMeasure (hb_pos j) 0]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hb_pos j).le (hb_le j) 2) (by norm_num)
  have hXY : Integrable (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ s t)‖) P := by
    have hrew : (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖) =
        fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖ := by
      ext ω; rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    rw [hrew]
    exact (memLp_pow_mulVec (A ^ t) hL2).integrable one_le_two
  have hYZ : Integrable (fun _ : Ω ↦ ‖toEuclid (nonPrivateMVUE A ξ s t) -
      toEuclid (fun _ ↦ centralizedMVUE ξ s)‖) P := integrable_const _
  have htri := expectedL2Error_triangle P hXY hYZ
  have hL2_norm : MemLp (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ s t)‖) 2 P := by
    have hrew : (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖) =
        fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖ := by
      ext ω; rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]
    rw [hrew]
    exact memLp_pow_mulVec (A ^ t) hL2
  have hjensen := integral_le_sqrt_integral_sq hL2_norm
  have hsq := mvue_cop_sq_bound hA hDS ξ s hL2 hmean huncorr t
  have hsum_var : ∑ j : Fin n, variance (d j) P ≤ (n : ℝ) * (2 * B ^ 2) := by
    calc
      ∑ j : Fin n, variance (d j) P ≤ ∑ _j : Fin n, (2 * B ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hvar_le j
      _ = (n : ℝ) * (2 * B ^ 2) := by simp
  have hcoeff_nn :
      0 ≤ 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t) := by
    have h2n : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hn_ge1) hn_pos.le
    exact add_nonneg (by positivity) (mul_nonneg h2n (pow_nonneg (spectralBeta_nonneg A hA) _))
  have hcancel :
      (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t)) *
          ((n : ℝ) * (2 * B ^ 2)) =
        (1 + ((n : ℝ) - 1) * spectralBeta A hA ^ (2 * t)) * (2 * B ^ 2) := by
    field_simp [hn_pos.ne']
  have hfac_sq :
      1 + ((n : ℝ) - 1) * spectralBeta A hA ^ (2 * t) ≤
        (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 := by
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn_ge1
    have hsq_term : (Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 =
        ((n : ℝ) - 1) * spectralBeta A hA ^ (2 * t) := by
      rw [mul_pow, Real.sq_sqrt hn1_nn, ← pow_mul, mul_comm t 2]
    have hcross : 0 ≤ Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralBeta_nonneg A hA) t)
    nlinarith [hsq_term, hcross]
  have hfac_nn : 0 ≤ 1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t :=
    add_nonneg zero_le_one
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralBeta_nonneg A hA) t))
  have hcop :
      expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
          (fun _ ↦ nonPrivateMVUE A ξ s t) ≤
        Real.sqrt 2 * (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) * B := by
    rw [expectedL2Error_def]
    calc
      ∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
          toEuclid (nonPrivateMVUE A ξ s t)‖ ∂P
          ≤ Real.sqrt (∫ ω, ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
              toEuclid (nonPrivateMVUE A ξ s t)‖ ^ 2 ∂P) := hjensen
      _ ≤ Real.sqrt ((1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) ^ 2 *
            (2 * B ^ 2)) := by
          refine Real.sqrt_le_sqrt ?_
          refine hsq.trans ((mul_le_mul_of_nonneg_left hsum_var hcoeff_nn).trans ?_)
          rw [hcancel]
          exact mul_le_mul_of_nonneg_right hfac_sq (by positivity)
      _ = Real.sqrt 2 * (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) * B := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nn,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq hB.le]
          ring
  have hcod : expectedL2Error P (fun _ ↦ nonPrivateMVUE A ξ s t)
      (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
    rw [expectedL2Error_def, integral_const, probReal_univ, one_smul, ← consensusVec_eq_toEuclid]
    exact nonPrivateMVUE_sub_consensus_norm_le_mul hA hDS ξ s t
  linarith

/-- Relaxation from the sharp MVUE Total Error bound to the explicit
$O(n(\beta^\star)^t (M_n + B) + B)$ estimate. -/
theorem te_sharp_le_linear {n : ℕ} [NeZero n] (βt M B : ℝ) (hβt : 0 ≤ βt) (hM : 0 ≤ M)
    (hB : 0 ≤ B) :
    Real.sqrt 2 * (1 + Real.sqrt ((n : ℝ) - 1) * βt) * B +
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * βt * M ≤
      2 * (n : ℝ) * βt * (M + B) + 2 * B := by
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn1_le : Real.sqrt ((n : ℝ) - 1) ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hnn1_le : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h1 : Real.sqrt 2 * B ≤ 2 * B := mul_le_mul_of_nonneg_right hsqrt2 hB
  have h2 : Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1) * βt * B ≤ 2 * (n : ℝ) * βt * B := by
    have hmul : Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1) ≤ 2 * (n : ℝ) :=
      mul_le_mul hsqrt2 hn1_le (Real.sqrt_nonneg _) (by norm_num)
    calc
      Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1) * βt * B
          = (Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1)) * (βt * B) := by ring
      _ ≤ (2 * (n : ℝ)) * (βt * B) := mul_le_mul_of_nonneg_right hmul (mul_nonneg hβt hB)
      _ = 2 * (n : ℝ) * βt * B := by ring
  have h3 : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * βt * M ≤ 2 * (n : ℝ) * βt * M := by
    have hmul : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) := by linarith
    calc
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * βt * M
          = Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * (βt * M) := by ring
      _ ≤ (2 * (n : ℝ)) * (βt * M) := mul_le_mul_of_nonneg_right hmul (mul_nonneg hβt hM)
      _ = 2 * (n : ℝ) * βt * M := by ring
  nlinarith

/-- Theorem 3.1(2) sharp Total Error bound for Signal DP with Laplace noise
$d_j \sim \mathrm{Lap}(0, \Delta/\varepsilon)$ (with no $\sqrt{n}$ factor on the constant
$\Delta/\varepsilon$ term) together with `IsMetricSignalDP`. -/
theorem mvue_signalDP_totalError_laplace {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : ℝ → ℝ) (s : Fin n → ℝ) {Δ ε : ℝ}
    (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) {d : Fin n → Ω → ℝ}
    (hd_law : ∀ j : Fin n, HasLaw (d j) (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    IsMetricSignalDP ξ (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ε ∧
      expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE ξ s) ≤
        Real.sqrt 2 * (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) * (Δ / ε) +
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  exact ⟨isMetricSignalDP_laplaceMeasure hξ hΔ hε,
    mvue_laplace_totalError_helper hA hDS ξ s hb (fun _ ↦ hb) (fun _ ↦ le_rfl) hd_law huncorr t⟩

/-- Explicit $O\bigl(n (\beta^\star)^t (M_n + \Delta / \varepsilon) + \Delta / \varepsilon\bigr)$
Total Error bound for Signal DP with Laplace noise
$d_j \sim \mathrm{Lap}(0, \Delta/\varepsilon)$. -/
theorem mvue_signalDP_totalError_laplace_linear {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : ℝ → ℝ) (s : Fin n → ℝ)
    {Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) {d : Fin n → Ω → ℝ}
    (hd_law : ∀ j : Fin n, HasLaw (d j) (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ _ ↦ centralizedMVUE ξ s) ≤
      2 * (n : ℝ) * spectralBeta A hA ^ t * (maxAbsStat ξ s + Δ / ε) + 2 * (Δ / ε) :=
  (mvue_signalDP_totalError_laplace hA hDS ξ s hξ hΔ hε hd_law huncorr t).2.trans
    (te_sharp_le_linear _ (maxAbsStat ξ s) (Δ / ε) (pow_nonneg (spectralBeta_nonneg A hA) t)
      (maxAbsStat_nonneg ξ s) (div_pos hΔ hε).le)

/-- Joint intended-domain non-vacuity witness for Theorem 3.1 on $G = K_2$ (`⊤ : SimpleGraph
(Fin 2)`), Metropolis--Hastings weights `A = metropolisHastingsMatrix G`, `ξ = id`, `Δ = 1`,
privacy budget $\varepsilon > 0$, independent product Laplace noise `laplacePiMeasure`, and
nondegenerate private signals `s = ![0, 1]`. -/
theorem mvue_signalDP_joint_witness {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : Matrix (Fin 2) (Fin 2) ℝ := metropolisHastingsMatrix G
    let P : Measure (Fin 2 → ℝ) :=
      InformationTheory.laplacePiMeasure (fun _ : Fin 2 ↦ (0 : ℝ)) (1 / ε)
    let s : Fin 2 → ℝ := ![0, 1]
    ∃ hA : A.IsSymm,
      A ∈ doublyStochastic ℝ (Fin 2) ∧
        HasGlobalSensitivity (id : ℝ → ℝ) 1 ∧
        IsProbabilityMeasure P ∧
        iIndepFun (fun j (ω : Fin 2 → ℝ) ↦ ω j) P ∧
        (∀ j : Fin 2,
          HasLaw (fun ω : Fin 2 → ℝ ↦ ω j)
            (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) ∧
        IsMetricSignalDP (id : ℝ → ℝ) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) ε ∧
        expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ ω j) t)
            (fun _ _ ↦ centralizedMVUE id s) ≤
          Real.sqrt 2 * (1 + spectralBeta A hA ^ t) * (1 / ε) +
            Real.sqrt 2 * spectralBeta A hA ^ t * maxAbsStat id s ∧
        expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ ω j) t)
            (fun _ _ ↦ centralizedMVUE id s) ≤
          4 * spectralBeta A hA ^ t * (maxAbsStat id s + 1 / ε) + 2 * (1 / ε) := by
  intro G A P s
  have hA : A.IsSymm := isSymm_metropolisHastingsMatrix G
  have hDS : A ∈ doublyStochastic ℝ (Fin 2) := metropolisHastingsMatrix_mem_doublyStochastic G
  have hξ : HasGlobalSensitivity (id : ℝ → ℝ) 1 :=
    hasGlobalSensitivity_iff.mpr ⟨zero_le_one, fun a b ↦ by simp⟩
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (0 : ℝ) (1 / ε)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hP : IsProbabilityMeasure P :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have hindep : iIndepFun (fun j (ω : Fin 2 → ℝ) ↦ ω j) P := by
    rw [show P = Measure.pi fun _ : Fin 2 ↦
        TauCeti.Probability.laplaceMeasure (0 : ℝ) (1 / ε) from
      InformationTheory.laplacePiMeasure_def _ _]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hd_law : ∀ j : Fin 2,
      HasLaw (fun ω : Fin 2 → ℝ ↦ ω j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      InformationTheory.laplacePiMeasure_map_eval hb _ j⟩
  have hL2 : ∀ j : Fin 2, MemLp (fun ω : Fin 2 → ℝ ↦ ω j) 2 P :=
    fun j ↦ (hd_law j).memLp (memLp_two_id_laplaceMeasure_zero (1 / ε))
  have huncorr : Pairwise fun i j : Fin 2 ↦
      cov[fun ω : Fin 2 → ℝ ↦ ω i, fun ω : Fin 2 → ℝ ↦ ω j; P] = 0 :=
    fun i j hij ↦ (hindep.indepFun hij).covariance_eq_zero (hL2 i) (hL2 j)
  have hte := mvue_signalDP_totalError_laplace hA hDS id s hξ zero_lt_one hε hd_law huncorr t
  have hlin :=
    mvue_signalDP_totalError_laplace_linear hA hDS id s hξ zero_lt_one hε hd_law huncorr t
  have hte' : expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ ω j) t)
      (fun _ _ ↦ centralizedMVUE id s) ≤
      Real.sqrt 2 * (1 + spectralBeta A hA ^ t) * (1 / ε) +
        Real.sqrt 2 * spectralBeta A hA ^ t * maxAbsStat id s := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) * 1 = 2 by norm_num] using hte.2
  have hlin' : expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ ω j) t)
      (fun _ _ ↦ centralizedMVUE id s) ≤
      4 * spectralBeta A hA ^ t * (maxAbsStat id s + 1 / ε) + 2 * (1 / ε) := by
    simpa [show 2 * (2 : ℝ) = 4 by norm_num] using hlin
  exact ⟨hA, hDS, hξ, hP, hindep, hd_law, hte.1, hte', hlin'⟩

end Papers.arxiv_2306_15865
