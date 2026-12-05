module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.RiccatiLimits
public import Papers.arxiv_2309_12735.StochasticTargetLoss
public import Papers.arxiv_2309_12735.AimPriceSeries
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stochastic Dynamic Programming Induction and Infinite-Horizon Regularized Optimality

Multi-period stochastic DP induction for Appendix A Lemma 1 and
infinite-horizon optimality of the regularized LINDY policy for Problem (5) in Section 3.2
Theorem 2, including the MPC sensitivity rollout Eq. (6), from
Crapis, Moallemi, and Wang (2023), *Optimal Dynamic Fees for Blockchain Resources*.

## Main definitions

- `IsLindyPolicyAdapted`, `expectedFiniteHorizonLindyCost`, `expectedFiniteHorizonLindyAvgCost`,
  `remainingLindyCost`, `condPredDemand`: adaptedness, Problem (5) objectives, and $a_{k+1}^d$.
- `lindyHHorizon`, `lindyOptPolicyHorizon`, `lindyStageQuadDev`, `lindyInfiniteOptPolicy`:
  remainder $H_{k,K}$, finite-horizon policy $p^{*,K}$, stagewise gap, and infinite-horizon $p^*$.

## Main results

- `condExp_condPredDemand_succ_ae`, `condExp_lindyBellman_step_ae`: tower-law demand prediction
  recurrence and one-step conditional expectation Bellman identity.
- `lemma_1_finiteHorizon_dp_quadratic_costToGo`, `lemma_1_finiteHorizon_dp_opt_eq`,
  `lemma_1_finiteHorizon_optimal_le`, `lemma_1_finiteHorizon_avg_optimal_le`: Lemma 1 DP induction
  and finite-horizon optimality.
- `lindyInfiniteOptPolicy_succ_eq_bellmanOpt`, `lindyInfiniteOptPolicy_aim_eq_tsum`,
  `tendsto_transversality_lindyInfiniteOptPolicy`, `theorem_2_infiniteHorizon_optimal_le`,
  `theorem_2_mpcRollout_optimal_le`, `exists_theorem_2_infiniteHorizon_witness_fin_two`: Theorem 2
  Eq. (7)/(8) coupling, transversality, Problem (5) optimality, MPC rollout, and `Fin 2` witness.

## References

- D. Crapis, C. C. Moallemi, and S. Wang, *Optimal Dynamic Fees for Blockchain Resources*,
  arXiv:2309.12735v1 (2023), Section 3.2 and Appendix A.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix MeasureTheory ProbabilityTheory Filter Topology

/-! ### Private Measurability, $L^2$, Conditional Expectation, and Algebra Helpers -/

section PrivateHelpers

section MeasHelpers
variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι]

private theorem sm_mulVec (M : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ M *ᵥ v ω) :=
  (continuous_const.matrix_mulVec continuous_id).comp_stronglyMeasurable hv

private theorem sm_quadForm (M : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ v ω ⬝ᵥ (M *ᵥ v ω)) :=
  (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).comp_stronglyMeasurable
    hv

private theorem sm_vecNormSq {v : Ω → ι → ℝ} (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ vecNormSq (v ω)) := by
  simp_rw [vecNormSq_def]; exact (continuous_id.dotProduct continuous_id).comp_stronglyMeasurable hv

end MeasHelpers

section L2Helpers
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

private theorem memLp_mulVec_const (M : Matrix ι ι ℝ) {v : Ω → ι → ℝ}
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) (i : ι) : MemLp (fun ω ↦ (M *ᵥ v ω) i) 2 P := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hv j).const_mul (M i j)

private theorem integrable_dotProduct {u v : Ω → ι → ℝ} (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) : Integrable (fun ω ↦ u ω ⬝ᵥ v ω) P := by
  simp only [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    by simpa only [Pi.mul_def] using (hu i).integrable_mul (hv i)

private theorem integrable_vecNormSq {v : Ω → ι → ℝ} (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) :
    Integrable (fun ω ↦ vecNormSq (v ω)) P := by
  simp_rw [vecNormSq_def]; exact integrable_dotProduct hv hv

private theorem integrable_quadForm (M : Matrix ι ι ℝ) {v : Ω → ι → ℝ}
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) : Integrable (fun ω ↦ v ω ⬝ᵥ (M *ᵥ v ω)) P :=
  integrable_dotProduct hv (memLp_mulVec_const M hv)

private theorem integrable_costToGoQuad [IsFiniteMeasure P] (Q R : Matrix ι ι ℝ) (τ : ι → ℝ)
    {H : Ω → ℝ} {p a : Ω → ι → ℝ} (hH : Integrable H P) (hp : ∀ i, MemLp (fun ω ↦ p ω i) 2 P)
    (ha : ∀ i, MemLp (fun ω ↦ a ω i) 2 P) :
    Integrable (fun ω ↦ costToGoQuad Q R τ (H ω) (p ω) (a ω)) P := by
  simp_rw [costToGoQuad_def]
  exact (((integrable_quadForm Q hp).sub
    ((integrable_dotProduct (fun i ↦ memLp_const (τ i)) hp).const_mul 2)).add
    ((integrable_dotProduct ha (memLp_mulVec_const R hp)).const_mul 2)).add hH

private theorem integrable_weightedStageLoss_det [IsFiniteMeasure P] (lam : ℝ) (t : ι → ℝ)
    (B : Matrix ι ι ℝ) {d ε p pPrev : Ω → ι → ℝ} (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) (hp : ∀ i, MemLp (fun ω ↦ p ω i) 2 P)
    (hpPrev : ∀ i, MemLp (fun ω ↦ pPrev ω i) 2 P) :
    Integrable (fun ω ↦ weightedStageLoss lam t (observedDemand (d ω) B (p ω) (ε ω))
      (p ω) (pPrev ω)) P := by
  simp_rw [weightedStageLoss_def, targetStageLoss_def, priceFluctStageLoss_def]
  refine (integrable_vecNormSq fun i ↦ ?_).add
    ((integrable_vecNormSq (fun i ↦ (hp i).sub (hpPrev i))).const_mul lam)
  simpa only [Pi.sub_def, Pi.add_def, Pi.sub_apply, observedDemand_apply] using
    (((hd i).add (memLp_mulVec_const B hp i)).add (hε i)).sub (memLp_const (t i))

end L2Helpers

private theorem condExp_dotProduct_mulVec_right {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Matrix ι ι ℝ) {u v w : Ω → ι → ℝ} (hu_meas : StronglyMeasurable[m] u)
    (hu_mem : ∀ i, MemLp (fun ω ↦ u ω i) 2 P) (hv_mem : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hv_ce : ∀ i, P[fun ω ↦ v ω i | m] =ᵐ[P] fun ω ↦ w ω i) :
    P[fun ω ↦ v ω ⬝ᵥ (M *ᵥ u ω) | m] =ᵐ[P] fun ω ↦ w ω ⬝ᵥ (M *ᵥ u ω) := by
  have hfun : (fun ω ↦ v ω ⬝ᵥ (M *ᵥ u ω)) =
      ∑ i ∈ (Finset.univ : Finset ι), (fun ω ↦ (M *ᵥ u ω) i) * fun ω ↦ v ω i := by
    ext ω; simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hti : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable ((fun ω ↦ (M *ᵥ u ω) i) * fun ω ↦ v ω i) P :=
    fun i _ ↦ (memLp_mulVec_const M hu_mem i).integrable_mul (hv_mem i)
  have htae : ∀ i : ι,
      P[(fun ω ↦ (M *ᵥ u ω) i) * fun ω ↦ v ω i | m] =ᵐ[P] fun ω ↦ (M *ᵥ u ω) i * w ω i :=
    fun i ↦ by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        ((continuous_apply i).comp_stronglyMeasurable (sm_mulVec M hu_meas))
        (hti i (Finset.mem_univ i)) ((hv_mem i).integrable one_le_two), hv_ce i] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢; rw [h1, h2]
  rw [hfun]
  filter_upwards [condExp_finsetSum hti m, ae_all_iff.mpr htae] with ω hωs hωt
  rw [hωs, Finset.sum_apply]; simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hωt i, mul_comm]

private theorem sq_r_mul_add_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℝ) :
    (r * a + b) ^ 2 ≤ r * a ^ 2 + (1 - r)⁻¹ * b ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hdiff : 0 ≤ r * ((1 - r) * a - b) ^ 2 := mul_nonneg hr0 (sq_nonneg _)
  refine le_of_mul_le_mul_left ?_ h1r
  rw [show (1 - r) * (r * a ^ 2 + (1 - r)⁻¹ * b ^ 2) = (1 - r) * r * a ^ 2 + b ^ 2 by
    field_simp [h1r.ne']]; nlinarith

end PrivateHelpers

/-! ### Section 1: Problem (5) Objective, Adaptedness, and Conditional Demand Predictions -/

section Problem5ObjectiveAndPredDemand

section AdaptedDefs
variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} (I : Filtration ℕ m0)

/-- Adaptedness of a regularized dynamic pricing policy (`optimal-policy.tex` line 67):
$p_0$ is $I_0$-strongly measurable and $p_{k+1}$ is $I_k$-strongly measurable. -/
def IsLindyPolicyAdapted (p : ℕ → Ω → ι → ℝ) : Prop :=
  StronglyMeasurable[I 0] (p 0) ∧ ∀ k, StronglyMeasurable[I k] (p (k + 1))

/-- Characterization of `IsLindyPolicyAdapted`. -/
theorem isLindyPolicyAdapted_iff (p : ℕ → Ω → ι → ℝ) :
    IsLindyPolicyAdapted I p ↔
      StronglyMeasurable[I 0] (p 0) ∧ ∀ k, StronglyMeasurable[I k] (p (k + 1)) := by rfl

/-- Any deterministic policy sequence satisfies `IsLindyPolicyAdapted`. -/
theorem isLindyPolicyAdapted_const (c : ℕ → ι → ℝ) : IsLindyPolicyAdapted I (fun k _ ↦ c k) :=
  ⟨stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const⟩

private theorem sm_of_lindyAdapted {p : ℕ → Ω → ι → ℝ} (hp : IsLindyPolicyAdapted I p) (k : ℕ) :
    StronglyMeasurable[I k] (p k) := by
  cases k with
  | zero => exact hp.1
  | succ k => exact (hp.2 k).mono (I.mono (Nat.le_succ k))

end AdaptedDefs

section CondPredDefs
variable {Ω ι : Type*} {m0 : MeasurableSpace Ω}

/-- Conditional one-step demand prediction $a_{k+1}^d = \mathbf{E}[d_{k+1} \mid I_k]$. -/
noncomputable def condPredDemand (P : Measure[m0] Ω) (I : Filtration ℕ m0) (d : ℕ → Ω → ι → ℝ)
    (k : ℕ) (ω : Ω) (i : ι) : ℝ :=
  (P[fun ω' ↦ d (k + 1) ω' i | I k]) ω

/-- Coordinate evaluation of `condPredDemand`. -/
@[grind =] lemma condPredDemand_apply (P : Measure[m0] Ω) (I : Filtration ℕ m0)
    (d : ℕ → Ω → ι → ℝ) (k : ℕ) (ω : Ω) (i : ι) :
    condPredDemand P I d k ω i = (P[fun ω' ↦ d (k + 1) ω' i | I k]) ω := by rfl

/-- `condPredDemand P I d k` is $I_k$-strongly measurable. -/
theorem stronglyMeasurable_condPredDemand [Finite ι] (P : Measure[m0] Ω) (I : Filtration ℕ m0)
    (d : ℕ → Ω → ι → ℝ) (k : ℕ) : StronglyMeasurable[I k] (condPredDemand P I d k) :=
  (@measurable_pi_iff Ω ι (fun _ ↦ ℝ) (I k) _ _).mpr
    (fun _ ↦ stronglyMeasurable_condExp.measurable) |>.stronglyMeasurable

/-- Coordinatewise $L^2(P)$ stability of `condPredDemand`. -/
theorem memLp_condPredDemand {P : Measure[m0] Ω} (I : Filtration ℕ m0) {d : ℕ → Ω → ι → ℝ} {k : ℕ}
    (hd : ∀ i, MemLp (fun ω ↦ d (k + 1) ω i) 2 P) (i : ι) :
    MemLp (fun ω ↦ condPredDemand P I d k ω i) 2 P :=
  (hd i).condExp (by norm_num)

end CondPredDefs

section ObjectiveDefs
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
variable (lam : ℝ) (t : ι → ℝ) (d : ℕ → Ω → ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (εy p : ℕ → Ω → ι → ℝ)

/-- Expected cumulative $K$-block regularized cost under deterministic $B_k$. -/
noncomputable def expectedFiniteHorizonLindyCost (K : ℕ) : ℝ :=
  ∫ ω, finiteHorizonTotalCost lam t
    (fun k ↦ obsDemandProcess d (fun s _ ↦ B s) εy p k ω) (fun k ↦ p k ω) K ∂P

/-- Expected finite-horizon average regularized cost for Problem Eq. (5). -/
noncomputable def expectedFiniteHorizonLindyAvgCost (K : ℕ) : ℝ :=
  ∫ ω, finiteHorizonAvgCost lam t
    (fun k ↦ obsDemandProcess d (fun s _ ↦ B s) εy p k ω) (fun k ↦ p k ω) K ∂P

/-- Zero-horizon expected cumulative regularized cost vanishes. -/
@[simp] theorem expectedFiniteHorizonLindyCost_zero :
    expectedFiniteHorizonLindyCost P lam t d B εy p 0 = 0 := by
  simp [expectedFiniteHorizonLindyCost]

/-- Zero-horizon expected average regularized cost vanishes. -/
@[simp] theorem expectedFiniteHorizonLindyAvgCost_zero :
    expectedFiniteHorizonLindyAvgCost P lam t d B εy p 0 = 0 := by
  simp [expectedFiniteHorizonLindyAvgCost, finiteHorizonAvgCost_def]

/-- Scaling relation between expected finite-horizon average and cumulative regularized costs. -/
theorem expectedFiniteHorizonLindyAvgCost_eq_inv_mul (K : ℕ) :
    expectedFiniteHorizonLindyAvgCost P lam t d B εy p K =
      (K : ℝ)⁻¹ * expectedFiniteHorizonLindyCost P lam t d B εy p K := by
  simp only [expectedFiniteHorizonLindyAvgCost, expectedFiniteHorizonLindyCost,
    finiteHorizonAvgCost_def, integral_const_mul]

end ObjectiveDefs

section TailCost
variable {ι : Type*} [Fintype ι] (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ)

/-- Tail finite-horizon regularized cost from block $k + 1$ through $K$. -/
def remainingLindyCost (k K : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico k K, weightedStageLoss lam t (y (s + 1)) (p (s + 1)) (p s)

/-- Terminal tail cost at $k = K$ vanishes. -/
@[simp] theorem remainingLindyCost_self (K : ℕ) : remainingLindyCost lam t y p K K = 0 := by
  simp [remainingLindyCost]

/-- Full-horizon tail cost from $k = 0$ equals `finiteHorizonTotalCost`. -/
theorem remainingLindyCost_zero_eq (K : ℕ) :
    remainingLindyCost lam t y p 0 K = finiteHorizonTotalCost lam t y p K := by
  simp [remainingLindyCost, finiteHorizonTotalCost_def, Nat.Ico_zero_eq_range]

/-- One-step Bellman splitting of `remainingLindyCost` for $k < K$. -/
theorem remainingLindyCost_eq_add_succ {k K : ℕ} (hk : k < K) :
    remainingLindyCost lam t y p k K =
      weightedStageLoss lam t (y (k + 1)) (p (k + 1)) (p k) +
        remainingLindyCost lam t y p (k + 1) K :=
  Finset.sum_eq_sum_Ico_succ_bot hk _

end TailCost

/-- Tower-law prediction recurrence for the conditional demand forecast
$\mathbf{E}[a_{k+2}^d \mid I_k] = (I - A^d)\mu^d + A^d a_{k+1}^d$ a.e. -/
theorem condExp_condPredDemand_succ_ae {Ω ι : Type*} [m0 : MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {Ad : Matrix ι ι ℝ} {μd : ι → ℝ} {d εd : ℕ → Ω → ι → ℝ}
    (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P) (hεd_mem : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
    (hεd_zero : ∀ k i, P[fun ω ↦ εd (k + 1) ω i | I k] =ᵐ[P] 0) (k : ℕ) (i : ι) :
    P[fun ω ↦ condPredDemand P I d (k + 1) ω i | I k] =ᵐ[P]
      fun ω ↦ kalmanPredMean Ad μd (condPredDemand P I d k ω) i := by
  have hd_eq : (fun ω ↦ d (k + 2) ω i) = (fun _ ↦ ((1 - Ad) *ᵥ μd) i) +
      (∑ j ∈ (Finset.univ : Finset ι), Ad i j • fun ω ↦ d (k + 1) ω j) +
      fun ω ↦ εd (k + 1) ω i := by
    ext ω; rw [hd_dyn (k + 1) ω, demandStep_apply]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct]
  have hInt_term : ∀ j ∈ (Finset.univ : Finset ι), Integrable (Ad i j • fun ω ↦ d (k + 1) ω j) P :=
    fun j _ ↦ ((hd_mem (k + 1) j).integrable one_le_two).smul (Ad i j)
  have hInt_sum : Integrable (∑ j ∈ (Finset.univ : Finset ι),
      Ad i j • fun ω ↦ d (k + 1) ω j) P := by
    rw [show (∑ j ∈ (Finset.univ : Finset ι), Ad i j • fun ω ↦ d (k + 1) ω j) =
      fun ω ↦ ∑ j : ι, (Ad i j • fun ω' ↦ d (k + 1) ω' j) ω by ext ω; simp [Finset.sum_apply]]
    exact integrable_finsetSum Finset.univ hInt_term
  have hInt_c : Integrable (fun _ : Ω ↦ ((1 - Ad) *ᵥ μd) i) P := integrable_const _
  have hsmul : ∀ j : ι, P[Ad i j • fun ω ↦ d (k + 1) ω j | I k] =ᵐ[P]
      fun ω ↦ Ad i j * condPredDemand P I d k ω j := fun j ↦ by
    filter_upwards [condExp_smul (Ad i j) (fun ω ↦ d (k + 1) ω j) (I k)] with ω hω
    simpa only [Pi.smul_apply, smul_eq_mul, condPredDemand_apply] using hω
  have hconst : P[fun _ : Ω ↦ ((1 - Ad) *ᵥ μd) i | I k] = fun _ ↦ ((1 - Ad) *ᵥ μd) i :=
    condExp_const (I.le k) _
  filter_upwards [condExp_condExp_of_le (f := fun ω ↦ d (k + 2) ω i) (I.mono (Nat.le_succ k))
      (I.le (k + 1)),
    hd_eq ▸ condExp_add (hInt_c.add hInt_sum) ((hεd_mem (k + 1) i).integrable one_le_two) (I k),
    condExp_add hInt_c hInt_sum (I k), condExp_finsetSum hInt_term (I k),
    ae_all_iff.mpr hsmul, hεd_zero k i] with ω h1 h2 h3 h4 h5 h6
  simp_rw [condPredDemand_apply]; rw [h1, h2]; simp only [Pi.add_apply, Pi.zero_apply] at h3 h4 h6 ⊢
  rw [h3, hconst, h4, h6, add_zero, Finset.sum_apply, kalmanPredMean_apply]
  congr 1; simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [condPredDemand_apply] using h5 j

end Problem5ObjectiveAndPredDemand

/-! ### Section 2: One-Step Stochastic Bellman Identity and Appendix A Lemma 1 -/

section StochasticDPAndLemma1

/-- **One-step stochastic Bellman completion-of-squares identity** for deterministic $B$. -/
theorem condExp_lindyBellman_step_ae {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (R : Matrix ι ι ℝ) (τ : ι → ℝ) (B : Matrix ι ι ℝ) (hH : IsUnit (lindyHessian lam Q B))
    {dNext εyNext aCur aNext pPrev pCur : Ω → ι → ℝ} {HNext : Ω → ℝ}
    (hpPrev_meas : StronglyMeasurable[m] pPrev) (hpCur_meas : StronglyMeasurable[m] pCur)
    (hdNext : ∀ i, MemLp (fun ω ↦ dNext ω i) 2 P) (hεyNext : ∀ i, MemLp (fun ω ↦ εyNext ω i) 2 P)
    (haNext : ∀ i, MemLp (fun ω ↦ aNext ω i) 2 P) (hpPrev : ∀ i, MemLp (fun ω ↦ pPrev ω i) 2 P)
    (hpCur : ∀ i, MemLp (fun ω ↦ pCur ω i) 2 P) (hHNext : Integrable HNext P)
    (hdNext_ce : ∀ i, P[fun ω ↦ dNext ω i | m] =ᵐ[P] fun ω ↦ aCur ω i)
    (hεyNext_ce : ∀ i, P[fun ω ↦ εyNext ω i | m] =ᵐ[P] 0)
    (haNext_ce : ∀ i, P[fun ω ↦ aNext ω i | m] =ᵐ[P] fun ω ↦ kalmanPredMean Ad μd (aCur ω) i) :
    P[fun ω ↦
        weightedStageLoss lam t (observedDemand (dNext ω) B (pCur ω) (εyNext ω))
          (pCur ω) (pPrev ω) +
        costToGoQuad Q R τ (HNext ω) (pCur ω) (aNext ω) | m] =ᵐ[P]
      fun ω ↦
        costToGoQuad (lindyQStep lam Q B) (lindyRStep lam Ad Q R B)
          (lindyTauStep lam Ad μd t Q R τ B)
          (lindyHStep lam Ad μd t Q R τ ((P[HNext | m]) ω)
            ((P[fun ω' ↦ vecNormSq (dNext ω' + εyNext ω' - t) | m]) ω) B (aCur ω))
          (pPrev ω) (aCur ω) +
        (pCur ω - lindyBellmanOptPrice lam Ad μd t Q R τ B (pPrev ω) (aCur ω)) ⬝ᵥ
          (lindyHessian lam Q B *ᵥ
            (pCur ω - lindyBellmanOptPrice lam Ad μd t Q R τ B (pPrev ω) (aCur ω))) := by
  let fDet : Ω → ℝ := fun ω ↦ pCur ω ⬝ᵥ ((Bᵀ * B) *ᵥ pCur ω) +
    lam * vecNormSq (pCur ω - pPrev ω) + pCur ω ⬝ᵥ (Q *ᵥ pCur ω) - 2 * (τ ⬝ᵥ pCur ω)
  let fC1 : Ω → ℝ := fun ω ↦ (dNext ω + εyNext ω - t) ⬝ᵥ (B *ᵥ pCur ω)
  let fC2 : Ω → ℝ := fun ω ↦ aNext ω ⬝ᵥ (R *ᵥ pCur ω)
  let fRes : Ω → ℝ := fun ω ↦ vecNormSq (dNext ω + εyNext ω - t)
  have hsplit : (fun ω ↦ weightedStageLoss lam t (observedDemand (dNext ω) B (pCur ω) (εyNext ω))
        (pCur ω) (pPrev ω) + costToGoQuad Q R τ (HNext ω) (pCur ω) (aNext ω)) =
      (((fDet + (2 : ℝ) • fC1) + fRes) + (2 : ℝ) • fC2) + HNext := by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fDet, fC1, fC2, fRes,
      weightedStageLoss_def, targetStageLoss_observedDemand_quadForm, priceFluctStageLoss_def,
      costToGoQuad_def]; ring
  have hfDet_int : Integrable fDet P := (((integrable_quadForm (Bᵀ * B) hpCur).add
      ((integrable_vecNormSq (fun i ↦ (hpCur i).sub (hpPrev i))).const_mul lam)).add
    (integrable_quadForm Q hpCur)).sub
    ((integrable_dotProduct (fun i ↦ memLp_const (τ i)) hpCur).const_mul 2)
  have hres_mem : ∀ i, MemLp (fun ω ↦ (dNext ω + εyNext ω - t) i) 2 P :=
    fun i ↦ ((hdNext i).add (hεyNext i)).sub (memLp_const (t i))
  have hfC1 := (integrable_dotProduct hres_mem (memLp_mulVec_const B hpCur)).smul (2 : ℝ)
  have hfR : Integrable fRes P := integrable_vecNormSq hres_mem
  have hfC2 := (integrable_dotProduct haNext (memLp_mulVec_const R hpCur)).smul (2 : ℝ)
  have hres_ce : ∀ i, P[fun ω ↦ (dNext ω + εyNext ω - t) i | m] =ᵐ[P] fun ω ↦ (aCur ω - t) i := by
    intro i
    have hdeq : (fun ω ↦ (dNext ω + εyNext ω - t) i) =
        ((fun ω ↦ dNext ω i) + fun ω ↦ εyNext ω i) - fun _ ↦ t i := by ext ω; simp
    filter_upwards [hdeq ▸ condExp_sub (((hdNext i).integrable one_le_two).add
        ((hεyNext i).integrable one_le_two)) (integrable_const (t i)) m,
      condExp_add ((hdNext i).integrable one_le_two) ((hεyNext i).integrable one_le_two) m,
      hdNext_ce i, hεyNext_ce i] with ω h1 h2 h3 h4
    rw [h1]; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h2 h4 ⊢
    rw [h2, h3, h4, condExp_const hm (t i), add_zero]
  have hce_det : P[fDet | m] = fDet := condExp_of_stronglyMeasurable hm
    ((((sm_quadForm (Bᵀ * B) hpCur_meas).add ((sm_vecNormSq (hpCur_meas.sub hpPrev_meas)).const_mul
      lam)).add (sm_quadForm Q hpCur_meas)).sub
      (((continuous_const.dotProduct continuous_id).comp_stronglyMeasurable hpCur_meas).const_mul
        2)) hfDet_int
  have hce_c1 : P[(2 : ℝ) • fC1 | m] =ᵐ[P] fun ω ↦ 2 * ((aCur ω - t) ⬝ᵥ (B *ᵥ pCur ω)) := by
    filter_upwards [condExp_smul (2 : ℝ) fC1 m,
      condExp_dotProduct_mulVec_right B hpCur_meas hpCur hres_mem hres_ce] with ω h1 h2
    simpa only [Pi.smul_apply, smul_eq_mul] using h1.trans (congrArg (2 * ·) h2)
  have hce_c2 : P[(2 : ℝ) • fC2 | m] =ᵐ[P]
      fun ω ↦ 2 * (kalmanPredMean Ad μd (aCur ω) ⬝ᵥ (R *ᵥ pCur ω)) := by
    filter_upwards [condExp_smul (2 : ℝ) fC2 m,
      condExp_dotProduct_mulVec_right R hpCur_meas hpCur haNext haNext_ce] with ω h1 h2
    simpa only [Pi.smul_apply, smul_eq_mul] using h1.trans (congrArg (2 * ·) h2)
  filter_upwards [hsplit ▸ condExp_add (((hfDet_int.add hfC1).add hfR).add hfC2) hHNext m,
    condExp_add ((hfDet_int.add hfC1).add hfR) hfC2 m, condExp_add (hfDet_int.add hfC1) hfR m,
    condExp_add hfDet_int hfC1 m, hce_c1, hce_c2] with ω h1 h2 h3 h4 hc1 hc2
  rw [h1]; simp only [Pi.add_apply] at h2 h3 h4 ⊢; rw [h2, h3, h4, hce_det, hc1, hc2]
  rw [show fDet ω + 2 * ((aCur ω - t) ⬝ᵥ (B *ᵥ pCur ω)) + (P[fRes | m]) ω +
        2 * (kalmanPredMean Ad μd (aCur ω) ⬝ᵥ (R *ᵥ pCur ω)) + (P[HNext | m]) ω =
      lindyBellmanObj lam Ad μd t Q R τ ((P[HNext | m]) ω) ((P[fRes | m]) ω) B
        (pPrev ω) (aCur ω) (pCur ω) by
    simp only [fDet, lindyBellmanObj_def, priceFluctStageLoss_def, costToGoQuad_def]; ring]
  exact lindyBellmanObj_eq_costToGoQuad_add_quad lam Ad μd t hQ R τ
    ((P[HNext | m]) ω) ((P[fRes | m]) ω) B hH (pPrev ω) (aCur ω) (pCur ω)

section StepHelpers
variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
variable (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ) (Q R B : Matrix ι ι ℝ) (τ : ι → ℝ)

private theorem integrable_lindyHStep_of_condExp {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (HNext cs : Ω → ℝ) {aCur : Ω → ι → ℝ}
    (ha : ∀ i, MemLp (fun ω ↦ aCur ω i) 2 P) :
    Integrable (fun ω ↦
      lindyHStep lam Ad μd t Q R τ ((P[HNext | m]) ω) ((P[cs | m]) ω) B (aCur ω)) P := by
  simp_rw [lindyHStep_def]
  refine (integrable_condExp.add integrable_condExp).sub
    (integrable_quadForm (lindyHessian lam Q B)⁻¹ fun i ↦ ?_)
  exact ((memLp_mulVec_const Bᵀ (fun r ↦ (memLp_const (t r)).sub (ha r)) i).add
    (memLp_const (τ i))).sub (memLp_mulVec_const Rᵀ (fun r ↦ by
      simp_rw [kalmanPredMean_apply]; exact (memLp_const _).add (memLp_mulVec_const Ad ha r)) i)

private theorem sm_lindyBellmanOptPrice {m : MeasurableSpace Ω} {pPrev aCur : Ω → ι → ℝ}
    (hp : StronglyMeasurable[m] pPrev) (ha : StronglyMeasurable[m] aCur) :
    StronglyMeasurable[m]
      (fun ω ↦ lindyBellmanOptPrice lam Ad μd t Q R τ B (pPrev ω) (aCur ω)) := by
  simp_rw [lindyBellmanOptPrice_eq_inv_mulVec, kalmanPredMean_def]
  exact sm_mulVec _ ((hp.const_smul lam).add
    (((sm_mulVec Bᵀ (stronglyMeasurable_const.sub ha)).add stronglyMeasurable_const).sub
      (sm_mulVec Rᵀ (stronglyMeasurable_const.add (sm_mulVec Ad ha)))))

private theorem memLp_lindyBellmanOptPrice [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {pPrev aCur : Ω → ι → ℝ} (hp : ∀ i, MemLp (fun ω ↦ pPrev ω i) 2 P)
    (ha : ∀ i, MemLp (fun ω ↦ aCur ω i) 2 P) (i : ι) :
    MemLp (fun ω ↦ lindyBellmanOptPrice lam Ad μd t Q R τ B (pPrev ω) (aCur ω) i) 2 P := by
  simp_rw [lindyBellmanOptPrice_eq_inv_mulVec, kalmanPredMean_def]
  refine memLp_mulVec_const (lindyHessian lam Q B)⁻¹ (fun j ↦ ?_) i
  exact ((hp j).const_mul lam).add
    (((memLp_mulVec_const Bᵀ (fun r ↦ (memLp_const (t r)).sub (ha r)) j).add
      (memLp_const (τ j))).sub
      (memLp_mulVec_const Rᵀ (fun r ↦ (memLp_const _).add (memLp_mulVec_const Ad ha r)) j))

end StepHelpers

section HorizonDefs
variable {Ω ι : Type*} [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable (P : Measure Ω) (I : Filtration ℕ m0)
variable (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ) (B : ℕ → Matrix ι ι ℝ)

/-- Auxiliary backward recursion for $H_{k,K}$ parametrized by $m = K - k$. -/
noncomputable def lindyHHorizonAux (d εy : ℕ → Ω → ι → ℝ) (K : ℕ) : ℕ → ℕ → Ω → ℝ
  | _, 0 => fun _ ↦ 0
  | k, m + 1 => fun ω ↦
      lindyHStep lam Ad μd t (lindyQHorizon lam B K (k + 1)) (lindyRHorizon lam Ad B K (k + 1))
        (lindyTauHorizon lam Ad μd t B K (k + 1))
        ((P[lindyHHorizonAux d εy K (k + 1) m | I k]) ω)
        ((P[fun ω' ↦ vecNormSq (d (k + 1) ω' + εy (k + 1) ω' - t) | I k]) ω)
        (B (k + 1)) (condPredDemand P I d k ω)

/-- Policy-independent finite-horizon remainder process $H_{k,K}(\omega)$ in Appendix A Lemma 1. -/
noncomputable def lindyHHorizon (d εy : ℕ → Ω → ι → ℝ) (K k : ℕ) : Ω → ℝ :=
  lindyHHorizonAux P I lam Ad μd t B d εy K k (K - k)

/-- Terminal boundary condition $H_{K,K} = 0$ (and $H_{k,K} = 0$ for $k \ge K$). -/
@[simp] theorem lindyHHorizon_of_ge (d εy : ℕ → Ω → ι → ℝ) {K k : ℕ} (hk : K ≤ k) :
    lindyHHorizon P I lam Ad μd t B d εy K k = fun _ ↦ 0 := by
  simp only [lindyHHorizon, Nat.sub_eq_zero_of_le hk, lindyHHorizonAux]

/-- Backward recursion step equation for $H_{k,K}$ when $k < K$. -/
theorem lindyHHorizon_lt (d εy : ℕ → Ω → ι → ℝ) {K k : ℕ} (hk : k < K) (ω : Ω) :
    lindyHHorizon P I lam Ad μd t B d εy K k ω =
      lindyHStep lam Ad μd t (lindyQHorizon lam B K (k + 1)) (lindyRHorizon lam Ad B K (k + 1))
        (lindyTauHorizon lam Ad μd t B K (k + 1))
        ((P[lindyHHorizon P I lam Ad μd t B d εy K (k + 1) | I k]) ω)
        ((P[fun ω' ↦ vecNormSq (d (k + 1) ω' + εy (k + 1) ω' - t) | I k]) ω)
        (B (k + 1)) (condPredDemand P I d k ω) := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  simp only [lindyHHorizon, hsub, lindyHHorizonAux]

/-- Integrability of the policy-independent remainder process `lindyHHorizon`. -/
theorem integrable_lindyHHorizon [IsFiniteMeasure P] {d εy : ℕ → Ω → ι → ℝ}
    (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P) (K k : ℕ) :
    Integrable (lindyHHorizon P I lam Ad μd t B d εy K k) P := by
  unfold lindyHHorizon; cases K - k with
  | zero => exact integrable_zero _ _ _
  | succ _ =>
    exact integrable_lindyHStep_of_condExp (m := I k) lam Ad μd t _ _ _ _ _ _
      (memLp_condPredDemand I (hd (k + 1)))

/-- Finite-horizon optimal dynamic programming policy $p^{*,K}$ (`appendix-a-proofs.tex` l. 49). -/
noncomputable def lindyOptPolicyHorizon (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ) (K : ℕ) :
    ℕ → Ω → ι → ℝ
  | 0 => p₀
  | k + 1 => fun ω ↦
      lindyBellmanOptPrice lam Ad μd t (lindyQHorizon lam B K (k + 1))
        (lindyRHorizon lam Ad B K (k + 1)) (lindyTauHorizon lam Ad μd t B K (k + 1)) (B (k + 1))
        (lindyOptPolicyHorizon d p₀ K k ω) (condPredDemand P I d k ω)

/-- Initial price of `lindyOptPolicyHorizon`. -/
@[simp, grind =] lemma lindyOptPolicyHorizon_zero (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ) (K : ℕ) :
    lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K 0 = p₀ := by rfl

/-- Step `k + 1` of `lindyOptPolicyHorizon`. -/
@[simp, grind =] lemma lindyOptPolicyHorizon_succ (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ)
    (K k : ℕ) :
    lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K (k + 1) = fun ω ↦
      lindyBellmanOptPrice lam Ad μd t (lindyQHorizon lam B K (k + 1))
        (lindyRHorizon lam Ad B K (k + 1)) (lindyTauHorizon lam Ad μd t B K (k + 1)) (B (k + 1))
        (lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K k ω) (condPredDemand P I d k ω) := by rfl

/-- `lindyOptPolicyHorizon` is $I$-adapted whenever $p_0$ is $I_0$-strongly measurable. -/
theorem isLindyPolicyAdapted_lindyOptPolicyHorizon (d : ℕ → Ω → ι → ℝ) {p₀ : Ω → ι → ℝ}
    (hp₀ : StronglyMeasurable[I 0] p₀) (K : ℕ) :
    IsLindyPolicyAdapted I (lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K) := by
  refine ⟨hp₀, fun k ↦ ?_⟩; induction k with
  | zero =>
    exact sm_lindyBellmanOptPrice lam Ad μd t _ _ _ _ hp₀
      (stronglyMeasurable_condPredDemand P I d 0)
  | succ k ih =>
    exact sm_lindyBellmanOptPrice lam Ad μd t _ _ _ _
      (ih.mono (I.mono (Nat.le_succ k))) (stronglyMeasurable_condPredDemand P I d (k + 1))

/-- Coordinatewise $L^2(P)$ integrability of `lindyOptPolicyHorizon`. -/
theorem memLp_lindyOptPolicyHorizon [IsFiniteMeasure P] {d : ℕ → Ω → ι → ℝ} {p₀ : Ω → ι → ℝ}
    (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P) (hp₀ : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P) (K : ℕ) :
    ∀ k i, MemLp (fun ω ↦ lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K k ω i) 2 P := by
  intro k; induction k with
  | zero => exact hp₀
  | succ k ih =>
    exact fun i ↦ memLp_lindyBellmanOptPrice lam Ad μd t _ _ _ _ ih
      (memLp_condPredDemand I (hd (k + 1))) i

/-- Single-stage quadratic optimality gap at block $s + 1$ in Appendix A Lemma 1. -/
noncomputable def lindyStageQuadDev (d p : ℕ → Ω → ι → ℝ) (K s : ℕ) (ω : Ω) : ℝ :=
  let pOpt := lindyBellmanOptPrice lam Ad μd t (lindyQHorizon lam B K (s + 1))
    (lindyRHorizon lam Ad B K (s + 1)) (lindyTauHorizon lam Ad μd t B K (s + 1)) (B (s + 1))
    (p s ω) (condPredDemand P I d s ω)
  (p (s + 1) ω - pOpt) ⬝ᵥ
    (lindyHessian lam (lindyQHorizon lam B K (s + 1)) (B (s + 1)) *ᵥ (p (s + 1) ω - pOpt))

end HorizonDefs

section Lemma1Theorems
variable {Ω ι : Type*} [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
variable {lam : ℝ} (hlam : 0 < lam) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ) (B : ℕ → Matrix ι ι ℝ)
variable {d εd εy : ℕ → Ω → ι → ℝ}
variable (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
variable (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
variable (hεd_mem : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
variable (hεy_mem : ∀ k i, MemLp (fun ω ↦ εy k ω i) 2 P)
variable (hεd_zero : ∀ k i, P[fun ω ↦ εd (k + 1) ω i | I k] =ᵐ[P] 0)
variable (hεy_zero : ∀ k i, P[fun ω ↦ εy (k + 1) ω i | I k] =ᵐ[P] 0)
include hlam hd_dyn hd_mem hεd_mem hεy_mem hεd_zero hεy_zero

/-- **Appendix A Lemma 1 (, $K$-step stochastic DP induction)**:
for every $0 \le k \le K$ and $I$-adapted $L^2$ policy $p$, the conditional expected remaining cost
decomposes a.e. into `costToGoQuad` plus conditional stagewise quadratic gaps. -/
theorem lemma_1_finiteHorizon_dp_quadratic_costToGo {p : ℕ → Ω → ι → ℝ}
    (hp_adapt : IsLindyPolicyAdapted I p) (hp_mem : ∀ k i, MemLp (fun ω ↦ p k ω i) 2 P) (K : ℕ) :
    ∀ k ≤ K,
      P[fun ω ↦ remainingLindyCost lam t
          (fun s ↦ obsDemandProcess d (fun j _ ↦ B j) εy p s ω) (fun s ↦ p s ω) k K | I k] =ᵐ[P]
        fun ω ↦
          costToGoQuad (lindyQHorizon lam B K k) (lindyRHorizon lam Ad B K k)
            (lindyTauHorizon lam Ad μd t B K k) (lindyHHorizon P I lam Ad μd t B d εy K k ω)
            (p k ω) (condPredDemand P I d k ω) +
          ∑ s ∈ Finset.Ico k K, (P[lindyStageQuadDev P I lam Ad μd t B d p K s | I k]) ω := by
  intro k hk; generalize hm : K - k = m; revert k; induction m with
  | zero =>
    intro k hk hm; obtain rfl : k = K := by omega
    simp only [remainingLindyCost_self, lindyQHorizon_of_ge lam B le_rfl,
      lindyRHorizon_of_ge lam Ad B le_rfl, lindyTauHorizon_of_ge lam Ad μd t B le_rfl,
      lindyHHorizon_of_ge P I lam Ad μd t B d εy le_rfl, costToGoQuad_zero_coeffs,
      Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
  | succ m ih =>
    intro k hk hm; have hlt : k < K := by omega
    let Q1 := lindyQHorizon lam B K (k + 1); let R1 := lindyRHorizon lam Ad B K (k + 1)
    let τ1 := lindyTauHorizon lam Ad μd t B K (k + 1)
    let stageF : Ω → ℝ := fun ω ↦ weightedStageLoss lam t
      (observedDemand (d (k + 1) ω) (B (k + 1)) (p (k + 1) ω) (εy (k + 1) ω)) (p (k + 1) ω) (p k ω)
    let tailF : Ω → ℝ := fun ω ↦ remainingLindyCost lam t
      (fun s ↦ obsDemandProcess d (fun j _ ↦ B j) εy p s ω) (fun s ↦ p s ω) (k + 1) K
    let ctgNext : Ω → ℝ := fun ω ↦ costToGoQuad Q1 R1 τ1
      (lindyHHorizon P I lam Ad μd t B d εy K (k + 1) ω) (p (k + 1) ω)
      (condPredDemand P I d (k + 1) ω)
    have hstg : Integrable stageF P := integrable_weightedStageLoss_det lam t (B (k + 1))
      (hd_mem (k + 1)) (hεy_mem (k + 1)) (hp_mem (k + 1)) (hp_mem k)
    have htail : Integrable tailF P := integrable_finsetSum (Finset.Ico (k + 1) K) fun s _ ↦ by
      simp_rw [obsDemandProcess_apply]
      exact integrable_weightedStageLoss_det lam t (B (s + 1)) (hd_mem (s + 1)) (hεy_mem (s + 1))
        (hp_mem (s + 1)) (hp_mem s)
    have hctg : Integrable ctgNext P := integrable_costToGoQuad Q1 R1 τ1
      (integrable_lindyHHorizon P I lam Ad μd t B (εy := εy) hd_mem K (k + 1))
      (hp_mem (k + 1)) (memLp_condPredDemand I (hd_mem (k + 2)))
    have hdev : ∀ s ∈ Finset.Ico (k + 1) K,
        Integrable (P[lindyStageQuadDev P I lam Ad μd t B d p K s | I (k + 1)]) P :=
      fun _ _ ↦ integrable_condExp
    have hsplit : (fun ω ↦ remainingLindyCost lam t
        (fun s ↦ obsDemandProcess d (fun j _ ↦ B j) εy p s ω) (fun s ↦ p s ω) k K) =
        stageF + tailF := by
      ext ω; rw [remainingLindyCost_eq_add_succ lam t _ _ hlt]; simp [stageF, tailF]
    have hQpos := posSemidef_lindyQHorizon hlam B K (k + 1)
    have hbell := condExp_lindyBellman_step_ae (I.le k) lam Ad μd t hQpos.isHermitian.isSymm
      R1 τ1 (B (k + 1)) (isUnit_lindyHessian hlam hQpos (B (k + 1)))
      (sm_of_lindyAdapted I hp_adapt k) (hp_adapt.2 k) (hd_mem (k + 1)) (hεy_mem (k + 1))
      (memLp_condPredDemand I (hd_mem (k + 2))) (hp_mem k) (hp_mem (k + 1))
      (integrable_lindyHHorizon P I lam Ad μd t B (εy := εy) hd_mem K (k + 1))
      (fun _ ↦ EventuallyEq.rfl) (hεy_zero k)
      (condExp_condPredDemand_succ_ae I hd_dyn hd_mem hεd_mem hεd_zero k)
    have hdevk_ce : P[lindyStageQuadDev P I lam Ad μd t B d p K k | I k] =
        lindyStageQuadDev P I lam Ad μd t B d p K k :=
      condExp_of_stronglyMeasurable (I.le k)
        (sm_quadForm _ ((hp_adapt.2 k).sub (sm_lindyBellmanOptPrice lam Ad μd t _ _ _ _
          (sm_of_lindyAdapted I hp_adapt k) (stronglyMeasurable_condPredDemand P I d k))))
        (integrable_quadForm _ fun i ↦ (hp_mem (k + 1) i).sub
          (memLp_lindyBellmanOptPrice lam Ad μd t _ _ _ _ (hp_mem k)
            (memLp_condPredDemand I (hd_mem (k + 1))) i))
    filter_upwards [hsplit ▸ condExp_add hstg htail (I k),
      (condExp_condExp_of_le (I.mono (Nat.le_succ k)) (I.le (k + 1)) (f := tailF)).symm,
      condExp_congr_ae (m := I k) (ih (k + 1) (by omega) (by omega)),
      condExp_add hctg (integrable_finsetSum (Finset.Ico (k + 1) K) hdev) (I k),
      condExp_finsetSum hdev (I k), ae_all_iff.mpr (fun s ↦ condExp_condExp_of_le
        (f := lindyStageQuadDev P I lam Ad μd t B d p K s) (I.mono (Nat.le_succ k)) (I.le (k + 1))),
      condExp_add hstg hctg (I k), hbell] with ω h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1]; simp only [Pi.add_apply] at h2 h3 h4 h5 h7 ⊢; rw [h2, h3]
    rw [show (fun ω ↦ costToGoQuad (lindyQHorizon lam B K (k + 1))
        (lindyRHorizon lam Ad B K (k + 1)) (lindyTauHorizon lam Ad μd t B K (k + 1))
        (lindyHHorizon P I lam Ad μd t B d εy K (k + 1) ω) (p (k + 1) ω)
        (condPredDemand P I d (k + 1) ω) + ∑ s ∈ Finset.Ico (k + 1) K,
          (P[lindyStageQuadDev P I lam Ad μd t B d p K s | I (k + 1)]) ω) =
        ctgNext + fun a ↦ ∑ s ∈ Finset.Ico (k + 1) K,
          (P[lindyStageQuadDev P I lam Ad μd t B d p K s | I (k + 1)]) a from rfl, h4,
      show (fun a ↦ ∑ s ∈ Finset.Ico (k + 1) K,
          (P[lindyStageQuadDev P I lam Ad μd t B d p K s | I (k + 1)]) a) =
        ∑ s ∈ Finset.Ico (k + 1) K, P[lindyStageQuadDev P I lam Ad μd t B d p K s | I (k + 1)] by
          ext; simp, h5, ← add_assoc, ← h7]
    rw [show stageF + ctgNext = fun ω ↦ weightedStageLoss lam t (observedDemand (d (k + 1) ω)
        (B (k + 1)) (p (k + 1) ω) (εy (k + 1) ω)) (p (k + 1) ω) (p k ω) +
        costToGoQuad (lindyQHorizon lam B K (k + 1)) R1 τ1
          (lindyHHorizon P I lam Ad μd t B d εy K (k + 1) ω) (p (k + 1) ω)
          (condPredDemand P I d (k + 1) ω) from rfl, h8, lindyQHorizon_lt lam B hlt,
      lindyRHorizon_lt lam Ad B hlt, lindyTauHorizon_lt lam Ad μd t B hlt,
      lindyHHorizon_lt P I lam Ad μd t B d εy hlt ω, Finset.sum_apply,
      Finset.sum_congr rfl fun s _ ↦ h6 s, add_assoc]
    congr 1; rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hdevk_ce]; rfl

variable {p₀ : Ω → ι → ℝ}

/-- **Appendix A Lemma 1 evaluated at `lindyOptPolicyHorizon`**: conditional remaining cost equals
$J_{k,K}$ almost everywhere (`appendix-a-proofs.tex` line 31). -/
theorem lemma_1_finiteHorizon_dp_opt_eq (hp₀_meas : StronglyMeasurable[I 0] p₀)
    (hp₀_mem : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P) (K : ℕ) {k : ℕ} (hk : k ≤ K) :
    let pStar := lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K
    P[fun ω ↦ remainingLindyCost lam t
        (fun s ↦ obsDemandProcess d (fun j _ ↦ B j) εy pStar s ω)
        (fun s ↦ pStar s ω) k K | I k] =ᵐ[P]
      fun ω ↦ costToGoQuad (lindyQHorizon lam B K k) (lindyRHorizon lam Ad B K k)
        (lindyTauHorizon lam Ad μd t B K k) (lindyHHorizon P I lam Ad μd t B d εy K k ω)
        (pStar k ω) (condPredDemand P I d k ω) := by
  intro pStar
  have hdp := lemma_1_finiteHorizon_dp_quadratic_costToGo I hlam Ad μd t B hd_dyn hd_mem hεd_mem
    hεy_mem hεd_zero hεy_zero
    (isLindyPolicyAdapted_lindyOptPolicyHorizon P I lam Ad μd t B d hp₀_meas K)
    (memLp_lindyOptPolicyHorizon P I lam Ad μd t B hd_mem hp₀_mem K) K k hk
  have hzero : ∀ s, lindyStageQuadDev P I lam Ad μd t B d pStar K s = 0 := fun s ↦ by
    ext ω; unfold lindyStageQuadDev; dsimp only [pStar]
    rw [lindyOptPolicyHorizon_succ, sub_self, Matrix.mulVec_zero, dotProduct_zero]; rfl
  filter_upwards [hdp] with ω hω
  rw [hω]; dsimp only [pStar] at hzero ⊢
  simp only [hzero, condExp_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]

section Optimality
variable {p : ℕ → Ω → ι → ℝ} (hp₀_meas : StronglyMeasurable[I 0] p₀)
variable (hp₀_mem : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P) (hp_init : p 0 = p₀)
variable (hp_adapt : IsLindyPolicyAdapted I p) (hp_mem : ∀ k i, MemLp (fun ω ↦ p k ω i) 2 P)
include hp₀_meas hp₀_mem hp_init hp_adapt hp_mem

/-- **Appendix A Lemma 1 Finite-Horizon Cumulative Optimality**: `lindyOptPolicyHorizon` minimizes
`expectedFiniteHorizonLindyCost` over $I$-adapted $L^2$ policies with $p_0 = p_0^{\mathrm{init}}$.
-/
theorem lemma_1_finiteHorizon_optimal_le (K : ℕ) :
    expectedFiniteHorizonLindyCost P lam t d B εy
        (lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K) K ≤
      expectedFiniteHorizonLindyCost P lam t d B εy p K := by
  have h1 := integral_congr_ae (lemma_1_finiteHorizon_dp_opt_eq I hlam Ad μd t B hd_dyn hd_mem
    hεd_mem hεy_mem hεd_zero hεy_zero hp₀_meas hp₀_mem K (Nat.zero_le K))
  have h2 := integral_congr_ae (lemma_1_finiteHorizon_dp_quadratic_costToGo I hlam Ad μd t B hd_dyn
    hd_mem hεd_mem hεy_mem hεd_zero hεy_zero hp_adapt hp_mem K 0 (Nat.zero_le K))
  rw [integral_condExp (I.le 0)] at h1 h2
  have hctg := integrable_costToGoQuad (lindyQHorizon lam B K 0) (lindyRHorizon lam Ad B K 0)
    (lindyTauHorizon lam Ad μd t B K 0)
    (integrable_lindyHHorizon P I lam Ad μd t B (εy := εy) hd_mem K 0)
    hp₀_mem (memLp_condPredDemand I (hd_mem 1))
  have hsum : Integrable (fun ω ↦ ∑ s ∈ Finset.Ico 0 K,
      (P[lindyStageQuadDev P I lam Ad μd t B d p K s | I 0]) ω) P :=
    integrable_finsetSum (Finset.Ico 0 K) fun _ _ ↦ integrable_condExp
  unfold expectedFiniteHorizonLindyCost; simp_rw [← remainingLindyCost_zero_eq]; rw [h1, h2]
  simp_rw [lindyOptPolicyHorizon_zero, hp_init]
  rw [integral_add hctg hsum, integral_finsetSum (Finset.Ico 0 K) fun _ _ ↦ integrable_condExp]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ ?_)
  rw [integral_condExp (I.le 0)]
  exact integral_nonneg fun _ ↦ (posDef_lindyHessian hlam
    (posSemidef_lindyQHorizon hlam B K (s + 1)) (B (s + 1))).posSemidef.dotProduct_mulVec_nonneg _

/-- **Appendix A Lemma 1 Finite-Horizon Average-Cost Optimality**. -/
theorem lemma_1_finiteHorizon_avg_optimal_le (K : ℕ) :
    expectedFiniteHorizonLindyAvgCost P lam t d B εy
        (lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K) K ≤
      expectedFiniteHorizonLindyAvgCost P lam t d B εy p K := by
  rw [expectedFiniteHorizonLindyAvgCost_eq_inv_mul, expectedFiniteHorizonLindyAvgCost_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (lemma_1_finiteHorizon_optimal_le I hlam Ad μd t B hd_dyn hd_mem
    hεd_mem hεy_mem hεd_zero hεy_zero hp₀_meas hp₀_mem hp_init hp_adapt hp_mem K)
    (inv_nonneg.mpr (Nat.cast_nonneg K))

end Optimality

end Lemma1Theorems

end StochasticDPAndLemma1

/-! ### Section 3: Section 3.2 Theorem 2 Infinite-Horizon Optimality and MPC Rollout -/

section InfiniteHorizonTheorem2

section InfPolicyDefs
variable {Ω ι : Type*} [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable (P : Measure Ω) (I : Filtration ℕ m0)
variable (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ) (B : ℕ → Matrix ι ι ℝ)

/-- Infinite-horizon regularized optimal pricing policy $p^*$ from Section 3.2 Theorem 2. -/
noncomputable def lindyInfiniteOptPolicy (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => p₀
  | k + 1 => fun ω ↦
      lindyRegularizedUpdate lam (lindyQLimit lam B k) (lindyInfiniteOptPolicy d p₀ k ω)
        (lindyAimFromCoeffs (lindyQLimit lam B k) (lindyRLimit lam Ad B k)
          (lindyTauLimit lam Ad μd t B k) (condPredDemand P I d k ω))

/-- Initial price of `lindyInfiniteOptPolicy`. -/
@[simp, grind =] lemma lindyInfiniteOptPolicy_zero (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ) :
    lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ 0 = p₀ := by rfl

/-- Step `k + 1` of `lindyInfiniteOptPolicy`. -/
@[simp, grind =] lemma lindyInfiniteOptPolicy_succ (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ) (k : ℕ) :
    lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ (k + 1) = fun ω ↦
      lindyRegularizedUpdate lam (lindyQLimit lam B k)
        (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ k ω)
        (lindyAimFromCoeffs (lindyQLimit lam B k) (lindyRLimit lam Ad B k)
          (lindyTauLimit lam Ad μd t B k) (condPredDemand P I d k ω)) := by rfl

/-- `lindyInfiniteOptPolicy` is $I$-adapted whenever $p_0$ is $I_0$-strongly measurable. -/
theorem isLindyPolicyAdapted_lindyInfiniteOptPolicy (d : ℕ → Ω → ι → ℝ) {p₀ : Ω → ι → ℝ}
    (hp₀ : StronglyMeasurable[I 0] p₀) :
    IsLindyPolicyAdapted I (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀) := by
  have hstep : ∀ k (m : MeasurableSpace Ω) (pk aCur : Ω → ι → ℝ),
      StronglyMeasurable[m] pk → StronglyMeasurable[m] aCur →
      StronglyMeasurable[m] (fun ω ↦ lindyRegularizedUpdate lam (lindyQLimit lam B k) (pk ω)
        (lindyAimFromCoeffs (lindyQLimit lam B k) (lindyRLimit lam Ad B k)
          (lindyTauLimit lam Ad μd t B k) (aCur ω))) := fun k m pk aCur hpk ha ↦ by
    simp_rw [lindyRegularizedUpdate_def, lindyAimFromCoeffs_def]
    exact (sm_mulVec _ hpk).add
      (sm_mulVec _ (sm_mulVec _ (stronglyMeasurable_const.sub (sm_mulVec _ ha))))
  refine ⟨hp₀, fun k ↦ ?_⟩; induction k with
  | zero => exact hstep 0 (I 0) p₀ _ hp₀ (stronglyMeasurable_condPredDemand P I d 0)
  | succ k ih =>
    exact hstep (k + 1) (I (k + 1)) _ _ (ih.mono (I.mono (Nat.le_succ k)))
      (stronglyMeasurable_condPredDemand P I d (k + 1))

/-- Coordinatewise $L^2(P)$ integrability of `lindyInfiniteOptPolicy`. -/
theorem memLp_lindyInfiniteOptPolicy [IsFiniteMeasure P] {d : ℕ → Ω → ι → ℝ} {p₀ : Ω → ι → ℝ}
    (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P) (hp₀ : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P) :
    ∀ k i, MemLp (fun ω ↦ lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ k ω i) 2 P := by
  intro k; induction k with
  | zero => exact hp₀
  | succ k ih =>
    intro i
    simp_rw [lindyInfiniteOptPolicy_succ, lindyRegularizedUpdate_apply, lindyAimFromCoeffs_def]
    exact (memLp_mulVec_const _ ih i).add (memLp_mulVec_const _ (fun j ↦
      memLp_mulVec_const _ (fun r ↦ (memLp_const _).sub
        (memLp_mulVec_const _ (memLp_condPredDemand I (hd (k + 1))) r)) j) i)

end InfPolicyDefs

section Theorem2Proofs
variable {Ω ι : Type*} [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
variable {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
variable (hContr : (lam / (lam + c)) * ρd < 1)
variable {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
variable (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
variable (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
variable (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v)
include hlam hc hCB hρ hContr hB_lo hB_hi hAd

omit [m0 : MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem exists_lindyLimit_sq_bounds (μd t : ι → ℝ) :
    ∃ CRsq Cτsq : ℝ, 0 ≤ CRsq ∧ 0 ≤ Cτsq ∧
      (∀ k, matFrobSq (lindyRLimit lam Ad B k) ≤ CRsq) ∧
      (∀ k, vecNormSq (lindyTauLimit lam Ad μd t B k) ≤ Cτsq) := by
  refine ⟨(((lam / (lam + c)) * (CB * Real.sqrt (Fintype.card ι : ℝ))) /
      (1 - (lam / (lam + c)) * ρd)) ^ 2, _, sq_nonneg _, sq_nonneg _, fun k ↦ ?_,
    fun k ↦ vecNormSq_lindyTauLimit_le (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi hAd k⟩
  rw [matFrobSq_eq_sum]; exact matFrobSq_lindyRLimit_le hlam hc hCB hρ hContr hB_lo hB_hi hAd k

omit [IsProbabilityMeasure P] in
/-- Equivalence between the Eq. (7) regularized update `lindyInfiniteOptPolicy` and the
infinite-horizon Bellman minimizer `lindyBellmanOptPrice`. -/
theorem lindyInfiniteOptPolicy_succ_eq_bellmanOpt (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ) (k : ℕ)
    (ω : Ω) :
    lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ (k + 1) ω =
      lindyBellmanOptPrice lam Ad μd t (lindyQLimit lam B (k + 1)) (lindyRLimit lam Ad B (k + 1))
        (lindyTauLimit lam Ad μd t B (k + 1)) (B (k + 1))
        (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ k ω) (condPredDemand P I d k ω) := by
  have hQeq := lindyQLimit_eq_lindyQStep hlam B k
  have hReq := lindyRLimit_eq_lindyRStep hlam hc hCB hρ hContr hB_lo hB_hi hAd k
  have hτeq := lindyTauLimit_eq_lindyTauStep (μd := μd) (t := t) hlam hc hCB hρ hContr
    hB_lo hB_hi hAd k
  have hbell := lindyBellmanOptPrice_eq_lindyRegularizedUpdate hlam.ne' Ad μd t
    (lindyQLimit lam B (k + 1)) (lindyRLimit lam Ad B (k + 1))
    (lindyTauLimit lam Ad μd t B (k + 1)) (B (k + 1))
    (by rw [← hQeq]; exact (posDef_lindyQLimit hlam hc (hB_lo (k + 1))).isUnit)
    (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ k ω) (condPredDemand P I d k ω)
  dsimp only at hbell; rw [← hQeq, ← hReq, ← hτeq] at hbell; exact hbell.symm

omit [IsProbabilityMeasure P] in
/-- Connection between the aim price inside `lindyInfiniteOptPolicy` (Theorem 2 Eq. (7)) and the
convergent forward-ordered infinite aim-price series (Theorem 2 Eq. (8)). -/
theorem lindyInfiniteOptPolicy_aim_eq_tsum (d : ℕ → Ω → ι → ℝ) (k : ℕ) (ω : Ω)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ,
      vecNormSq (iterPredMean Ad μd (condPredDemand P I d k ω) m) ≤ C_a) :
    lindyAimFromCoeffs (lindyQLimit lam B k) (lindyRLimit lam Ad B k)
        (lindyTauLimit lam Ad μd t B k) (condPredDemand P I d k ω) =
      ∑' m : ℕ, (aimForwardProd
            (fun j ↦ lindyWeightZ (lindyQLimit lam B (k + 1 + j)) (B (k + 1 + j))) m *
          ((1 : Matrix ι ι ℝ) -
            lindyWeightZ (lindyQLimit lam B (k + 1 + m)) (B (k + 1 + m)))) *ᵥ
          marketClearingPrice (B (k + 1 + m)) t
            (iterPredMean Ad μd (condPredDemand P I d k ω) m) := by
  obtain ⟨CRsq, Cτsq, _, _, hRbdd, hτbdd⟩ :=
    exists_lindyLimit_sq_bounds hlam hc hCB hρ hContr hB_lo hB_hi hAd μd t
  exact (tsum_lindyAimFromCoeffs hlam hc Ad μd t (lindyQLimit lam B) (lindyRLimit lam Ad B) B
    (lindyTauLimit lam Ad μd t B) (fun s ↦ posDef_lindyQLimit hlam hc (hB_lo (s + 1)))
    (fun s v ↦ by rw [vecNormSq_def]; exact hB_lo s v)
    (fun s ↦ lindyQLimit_eq_lindyQStep hlam B s)
    (fun s ↦ lindyRLimit_eq_lindyRStep hlam hc hCB hρ hContr hB_lo hB_hi hAd s)
    (fun s ↦ lindyTauLimit_eq_lindyTauStep hlam hc hCB hρ hContr hB_lo hB_hi hAd s)
    ⟨Real.sqrt CRsq, fun s i j ↦ (abs_entry_le_matFrobNorm _ i j).trans (by
      rw [← Real.sqrt_sq (matFrobNorm_nonneg _), matFrobNorm_sq]
      exact Real.sqrt_le_sqrt (hRbdd s))⟩
    ⟨Cτsq, hτbdd⟩ (condPredDemand P I d k ω) haBound k).symm

omit [IsProbabilityMeasure P] hCB hρ hContr hB_hi hAd in
private theorem lindyInfiniteOptPolicy_affine_form (d : ℕ → Ω → ι → ℝ) (p₀ : Ω → ι → ℝ)
    (k : ℕ) (ω : Ω) :
    lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ (k + 1) ω =
      (lam • (lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1)))⁻¹) *ᵥ
        lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ k ω +
      lam⁻¹ • (lindyTauLimit lam Ad μd t B k -
        (lindyRLimit lam Ad B k)ᵀ *ᵥ condPredDemand P I d k ω) := by
  rw [lindyInfiniteOptPolicy_succ]; dsimp only
  rw [lindyRegularizedUpdate_def, Matrix.smul_mulVec,
    mulVec_lindyAimFromCoeffs (posDef_lindyQLimit hlam hc (hB_lo (k + 1))).isUnit]
  congr 1
  rw [lindyQLimit_eq_lindyQStep hlam B k, lindyQStep_def, smul_sub, smul_smul,
    inv_mul_cancel₀ hlam.ne', one_smul, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hlam.ne',
    one_mul, sub_sub_cancel]

/-- Uniform $L^2$ boundedness of `lindyInfiniteOptPolicy`. -/
theorem integral_vecNormSq_lindyInfiniteOptPolicy_bdd {C_a : ℝ} {d : ℕ → Ω → ι → ℝ} {p₀ : Ω → ι → ℝ}
    (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (ha_bdd : ∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ C_a)
    (hp₀_mem : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P) :
    ∃ M_p : ℝ,
      ∀ k, ∫ ω, vecNormSq (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ k ω) ∂P ≤ M_p := by
  obtain ⟨CRsq, Cτsq, hCR_nn, _, hRbdd, hτbdd⟩ :=
    exists_lindyLimit_sq_bounds hlam hc hCB hρ hContr hB_lo hB_hi hAd μd t
  let pStar := lindyInfiniteOptPolicy P I lam Ad μd t B d p₀; let r : ℝ := lam / (lam + c)
  have hr0 : 0 ≤ r := div_nonneg hlam.le (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1r : 0 < 1 - r := by linarith
  let Cg : ℝ := (lam⁻¹) ^ 2 * (2 * Cτsq + 2 * CRsq * max C_a 0)
  let Mp : ℝ := max (∫ ω, vecNormSq (p₀ ω) ∂P) ((1 - r)⁻¹ * ((1 - r)⁻¹ * Cg))
  refine ⟨Mp, fun k ↦ ?_⟩; induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    let gk : Ω → ι → ℝ := fun ω ↦ lam⁻¹ • (lindyTauLimit lam Ad μd t B k -
      (lindyRLimit lam Ad B k)ᵀ *ᵥ condPredDemand P I d k ω)
    have hpt : ∀ ω, vecNormSq (pStar (k + 1) ω) ≤
        r * vecNormSq (pStar k ω) + (1 - r)⁻¹ * vecNormSq (gk ω) := fun ω ↦ by
      have hM : vecNorm ((lam • (lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1)))⁻¹) *ᵥ
          pStar k ω) ≤ r * vecNorm (pStar k ω) := by
        have hsq := vecNormSq_smul_inv_lindyHessian_mulVec_le hlam hc
          (posSemidef_lindyQLimit hlam B (k + 1)) (hB_lo (k + 1)) (pStar k ω)
        rw [← vecNorm_sq, ← vecNorm_sq] at hsq
        rw [← Real.sqrt_sq (vecNorm_nonneg _), ← Real.sqrt_sq (mul_nonneg hr0 (vecNorm_nonneg _)),
          mul_pow]; exact Real.sqrt_le_sqrt hsq
      have htri : vecNorm (pStar (k + 1) ω) ≤ r * vecNorm (pStar k ω) + vecNorm (gk ω) := by
        change vecNorm (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ (k + 1) ω) ≤ _
        rw [lindyInfiniteOptPolicy_affine_form I hlam hc hB_lo d p₀ k ω]
        exact (vecNorm_add_le _ _).trans (add_le_add hM le_rfl)
      have hsq2 := sq_r_mul_add_le hr0 hr1 (vecNorm (pStar k ω)) (vecNorm (gk ω))
      rw [vecNorm_sq, vecNorm_sq] at hsq2
      exact ((vecNorm_sq _).symm.trans_le (pow_le_pow_left₀ (vecNorm_nonneg _) htri 2)).trans hsq2
    have hgk_pt : ∀ ω, vecNormSq (gk ω) ≤
        (lam⁻¹) ^ 2 * (2 * Cτsq + 2 * CRsq * vecNormSq (condPredDemand P I d k ω)) := fun ω ↦ by
      dsimp only [gk]; rw [vecNormSq_smul]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsub := vecNormSq_add_le (lindyTauLimit lam Ad μd t B k)
        (-((lindyRLimit lam Ad B k)ᵀ *ᵥ condPredDemand P I d k ω))
      rw [← sub_eq_add_neg, vecNormSq_neg] at hsub
      have hRa := (vecNormSq_mulVec_le_matFrobSq (lindyRLimit lam Ad B k)ᵀ
        (condPredDemand P I d k ω)).trans (mul_le_mul_of_nonneg_right
          ((matFrobSq_transpose _).trans_le (hRbdd k)) (vecNormSq_nonneg _))
      linarith [hτbdd k]
    have hpStar_mem := memLp_lindyInfiniteOptPolicy P I lam Ad μd t B hd_mem hp₀_mem
    have ha_int := integrable_vecNormSq (memLp_condPredDemand I (hd_mem (k + 1)))
    have hgk_int : Integrable (fun ω ↦ vecNormSq (gk ω)) P := integrable_vecNormSq fun i ↦
      ((memLp_const _).sub
        (memLp_mulVec_const _ (memLp_condPredDemand I (hd_mem (k + 1))) i)).const_mul _
    have hgk_exp : ∫ ω, vecNormSq (gk ω) ∂P ≤ Cg :=
      (integral_mono hgk_int (((integrable_const _).add (ha_int.const_mul _)).const_mul _)
        hgk_pt).trans (by
          simp only [Pi.add_apply]; rw [integral_const_mul, integral_add (integrable_const _)
            (ha_int.const_mul _), integral_const, smul_eq_mul, probReal_univ, one_mul,
            integral_const_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            ((ha_bdd k).trans (le_max_left _ _)) (by linarith))) (sq_nonneg _))
    have hpk_int := integrable_vecNormSq (hpStar_mem k)
    have hstep_int : ∫ ω, vecNormSq (pStar (k + 1) ω) ∂P ≤
        r * (∫ ω, vecNormSq (pStar k ω) ∂P) + (1 - r)⁻¹ * (∫ ω, vecNormSq (gk ω) ∂P) :=
      (integral_mono (integrable_vecNormSq (hpStar_mem (k + 1)))
        ((hpk_int.const_mul r).add (hgk_int.const_mul (1 - r)⁻¹)) hpt).trans_eq (by
          simp only [Pi.add_apply]; rw [integral_add (hpk_int.const_mul r)
            (hgk_int.const_mul (1 - r)⁻¹), integral_const_mul, integral_const_mul])
    have hCg_bound : (1 - r)⁻¹ * Cg ≤ (1 - r) * Mp := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (∫ ω, vecNormSq (p₀ ω) ∂P)
        ((1 - r)⁻¹ * ((1 - r)⁻¹ * Cg))) h1r.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1r.ne', one_mul] at h1
    exact (hstep_int.trans (add_le_add (mul_le_mul_of_nonneg_left ih hr0)
      (mul_le_mul_of_nonneg_left hgk_exp (inv_nonneg.mpr h1r.le)))).trans
      ((add_le_add le_rfl hCg_bound).trans_eq (by ring))

/-- Transversality of `lindyInfiniteOptPolicy`: $\frac{1}{K} \mathbf{E}[\|p_K^*\|_2^2] \to 0$. -/
theorem tendsto_transversality_lindyInfiniteOptPolicy {C_a : ℝ} {d : ℕ → Ω → ι → ℝ} {p₀ : Ω → ι → ℝ}
    (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (ha_bdd : ∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ C_a)
    (hp₀_mem : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P) :
    Tendsto (fun K : ℕ ↦
      (K : ℝ)⁻¹ * ∫ ω, vecNormSq (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ K ω) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨M_p, hMp⟩ := integral_vecNormSq_lindyInfiniteOptPolicy_bdd I hlam hc hCB hρ hContr
    hB_lo hB_hi hAd hd_mem ha_bdd hp₀_mem
  exact squeeze_zero (fun K ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
    (fun K ↦ mul_le_mul_of_nonneg_left (hMp K) (inv_nonneg.mpr (Nat.cast_nonneg K)))
    (by simpa only [Function.comp_apply, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const M_p)

private theorem tendsto_inv_mul_integral_costToGoQuad_zero {C_a : ℝ} (μd t : ι → ℝ)
    {d p : ℕ → Ω → ι → ℝ} (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (ha_bdd : ∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ C_a)
    (hp_mem : ∀ k i, MemLp (fun ω ↦ p k ω i) 2 P)
    (hp_transv : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∫ ω, vecNormSq (p K ω) ∂P) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦
      (K : ℝ)⁻¹ * ∫ ω, costToGoQuad (lindyQLimit lam B K) (lindyRLimit lam Ad B K)
        (lindyTauLimit lam Ad μd t B K) 0 (p K ω) (condPredDemand P I d K ω) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨CRsq, Cτsq, hCR_nn, _, hRbdd, hτbdd⟩ :=
    exists_lindyLimit_sq_bounds hlam hc hCB hρ hContr hB_lo hB_hi hAd μd t
  let Cconst : ℝ := Cτsq + CRsq * max C_a 0
  refine squeeze_zero_norm (fun K ↦ ?_) (by
    simpa only [Function.comp_apply, mul_zero, zero_mul, add_zero] using
      (hp_transv.const_mul (lam + 2)).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const Cconst))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))]
  let QK := lindyQLimit lam B K; let RK := lindyRLimit lam Ad B K
  let τK := lindyTauLimit lam Ad μd t B K
  have hpt : ∀ ω, |costToGoQuad QK RK τK 0 (p K ω) (condPredDemand P I d K ω)| ≤
      (lam + 2) * vecNormSq (p K ω) + Cτsq + CRsq * vecNormSq (condPredDemand P I d K ω) := by
    intro ω; rw [costToGoQuad_def, add_zero]
    have hQabs : |p K ω ⬝ᵥ (QK *ᵥ p K ω)| ≤ lam * vecNormSq (p K ω) := by
      have hQnn : 0 ≤ p K ω ⬝ᵥ (QK *ᵥ p K ω) :=
        (posSemidef_lindyQLimit hlam B K).dotProduct_mulVec_nonneg (p K ω)
      rw [abs_of_nonneg hQnn, vecNormSq_def]; exact lindyQLimit_le_smul_one hlam B K (p K ω)
    have hτabs : |2 * (τK ⬝ᵥ p K ω)| ≤ Cτsq + vecNormSq (p K ω) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcs := abs_dotProduct_le_vecNorm_mul τK (p K ω)
      have h1 : 2 * (vecNorm τK * vecNorm (p K ω)) ≤ vecNormSq τK + vecNormSq (p K ω) := by
        rw [← vecNorm_sq, ← vecNorm_sq]; nlinarith [sq_nonneg (vecNorm τK - vecNorm (p K ω))]
      linarith [hτbdd K]
    have hRabs : |2 * (condPredDemand P I d K ω ⬝ᵥ (RK *ᵥ p K ω))| ≤
        CRsq * vecNormSq (condPredDemand P I d K ω) + vecNormSq (p K ω) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcs := (abs_dotProduct_le_vecNorm_mul (condPredDemand P I d K ω) (RK *ᵥ p K ω)).trans
        (mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_matFrobNorm _ _) (vecNorm_nonneg _))
      have h1 : 2 * (vecNorm (condPredDemand P I d K ω) * (matFrobNorm RK * vecNorm (p K ω))) ≤
          matFrobSq RK * vecNormSq (condPredDemand P I d K ω) + vecNormSq (p K ω) := by
        rw [← matFrobNorm_sq, ← vecNorm_sq, ← vecNorm_sq]
        nlinarith [sq_nonneg
          (matFrobNorm RK * vecNorm (condPredDemand P I d K ω) - vecNorm (p K ω))]
      linarith [mul_le_mul_of_nonneg_right (hRbdd K) (vecNormSq_nonneg (condPredDemand P I d K ω))]
    linarith [abs_add_le (p K ω ⬝ᵥ (QK *ᵥ p K ω) - 2 * (τK ⬝ᵥ p K ω))
        (2 * (condPredDemand P I d K ω ⬝ᵥ (RK *ᵥ p K ω))),
      abs_sub (p K ω ⬝ᵥ (QK *ᵥ p K ω)) (2 * (τK ⬝ᵥ p K ω))]
  have hInt_p := integrable_vecNormSq (hp_mem K)
  have hInt_a := integrable_vecNormSq (memLp_condPredDemand I (hd_mem (K + 1)))
  have hInt_12 : Integrable (fun ω ↦ (lam + 2) * vecNormSq (p K ω) + Cτsq) P :=
    (hInt_p.const_mul _).add (integrable_const _)
  have habs_int : |∫ ω, costToGoQuad QK RK τK 0 (p K ω) (condPredDemand P I d K ω) ∂P| ≤
      (lam + 2) * (∫ ω, vecNormSq (p K ω) ∂P) + Cconst :=
    abs_integral_le_integral_abs.trans ((integral_mono (integrable_costToGoQuad QK RK τK
      (integrable_zero _ _ _) (hp_mem K) (memLp_condPredDemand I (hd_mem (K + 1)))).abs
      (hInt_12.add (hInt_a.const_mul _)) hpt).trans (by
        simp only [Pi.add_apply]; rw [integral_add hInt_12 (hInt_a.const_mul _),
          integral_add (hInt_p.const_mul _) (integrable_const _), integral_const_mul,
          integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
        have ha_le := (ha_bdd K).trans (le_max_left _ 0); dsimp only [Cconst]; nlinarith))
  exact (mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr (Nat.cast_nonneg K))).trans_eq (by ring)

section TelescopingAndOptimality
variable {d εd εy p : ℕ → Ω → ι → ℝ} {p₀ : Ω → ι → ℝ}
variable (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
variable (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
variable (hεd_mem : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
variable (hεy_mem : ∀ k i, MemLp (fun ω ↦ εy k ω i) 2 P)
variable (hεd_zero : ∀ k i, P[fun ω ↦ εd (k + 1) ω i | I k] =ᵐ[P] 0)
variable (hεy_zero : ∀ k i, P[fun ω ↦ εy (k + 1) ω i | I k] =ᵐ[P] 0)
variable (hp₀_meas : StronglyMeasurable[I 0] p₀) (hp₀_mem : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P)
variable (hp_init : p 0 = p₀) (hp_adapt : IsLindyPolicyAdapted I p)
variable (hp_mem : ∀ k i, MemLp (fun ω ↦ p k ω i) 2 P)
include hd_dyn hd_mem hεd_mem hεy_mem hεd_zero hεy_zero hp₀_meas hp₀_mem hp_init hp_adapt hp_mem

/-- Finite-horizon telescoping comparison identity for the infinite-horizon value function. -/
theorem expectedFiniteHorizonLindyCost_infinite_telescoping (K : ℕ) :
    let pStar := lindyInfiniteOptPolicy P I lam Ad μd t B d p₀
    expectedFiniteHorizonLindyCost P lam t d B εy pStar K +
        ∫ ω, costToGoQuad (lindyQLimit lam B K) (lindyRLimit lam Ad B K)
          (lindyTauLimit lam Ad μd t B K) 0 (pStar K ω) (condPredDemand P I d K ω) ∂P ≤
      expectedFiniteHorizonLindyCost P lam t d B εy p K +
        ∫ ω, costToGoQuad (lindyQLimit lam B K) (lindyRLimit lam Ad B K)
          (lindyTauLimit lam Ad μd t B K) 0 (p K ω) (condPredDemand P I d K ω) ∂P := by
  intro pStar
  let Q := lindyQLimit lam B; let R := lindyRLimit lam Ad B; let τ := lindyTauLimit lam Ad μd t B
  let V : ℕ → (Ω → ι → ℝ) → Ω → ℝ := fun k q ω ↦
    costToGoQuad (Q k) (R k) (τ k) 0 (q ω) (condPredDemand P I d k ω)
  let stageC : ℕ → Ω → ℝ := fun k ω ↦ lindyHStep lam Ad μd t (Q (k + 1)) (R (k + 1)) (τ (k + 1)) 0
    ((P[fun ω' ↦ vecNormSq (d (k + 1) ω' + εy (k + 1) ω' - t) | I k]) ω) (B (k + 1))
    (condPredDemand P I d k ω)
  let dev : (ℕ → Ω → ι → ℝ) → ℕ → Ω → ℝ := fun q k ω ↦
    let pOpt := lindyBellmanOptPrice lam Ad μd t (Q (k + 1)) (R (k + 1)) (τ (k + 1)) (B (k + 1))
      (q k ω) (condPredDemand P I d k ω)
    (q (k + 1) ω - pOpt) ⬝ᵥ (lindyHessian lam (Q (k + 1)) (B (k + 1)) *ᵥ (q (k + 1) ω - pOpt))
  have hStageC_int : ∀ k, Integrable (stageC k) P := fun k ↦ by
    have h0 : P[(fun _ : Ω ↦ (0 : ℝ)) | I k] = fun _ ↦ 0 := by
      rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
    simpa only [stageC, h0] using integrable_lindyHStep_of_condExp (m := I k) lam Ad μd t
      (Q (k + 1)) (R (k + 1)) (B (k + 1)) (τ (k + 1)) (fun _ ↦ 0)
      (fun ω' ↦ vecNormSq (d (k + 1) ω' + εy (k + 1) ω' - t))
      (memLp_condPredDemand I (hd_mem (k + 1)))
  have hTel : ∀ (q : ℕ → Ω → ι → ℝ), IsLindyPolicyAdapted I q →
      (∀ k i, MemLp (fun ω ↦ q k ω i) 2 P) → q 0 = p₀ →
      expectedFiniteHorizonLindyCost P lam t d B εy q K + ∫ ω, V K (q K) ω ∂P =
        (∫ ω, V 0 p₀ ω ∂P) + (∑ k ∈ Finset.range K, ∫ ω, stageC k ω ∂P) +
        ∑ k ∈ Finset.range K, ∫ ω, dev q k ω ∂P := by
    intro q hq_ad hq_m hq_init
    have hStep : ∀ k, (∫ ω, weightedStageLoss lam t
          (obsDemandProcess d (fun s _ ↦ B s) εy q (k + 1) ω) (q (k + 1) ω) (q k ω) ∂P) +
        (∫ ω, V (k + 1) (q (k + 1)) ω ∂P) =
        (∫ ω, V k (q k) ω ∂P) + (∫ ω, stageC k ω ∂P) + ∫ ω, dev q k ω ∂P := fun k ↦ by
      have hQpos := posSemidef_lindyQLimit hlam B (k + 1)
      have hbell := condExp_lindyBellman_step_ae (I.le k) lam Ad μd t hQpos.isHermitian.isSymm
        (R (k + 1)) (τ (k + 1)) (B (k + 1)) (isUnit_lindyHessian hlam hQpos (B (k + 1)))
        (sm_of_lindyAdapted I hq_ad k) (hq_ad.2 k) (hd_mem (k + 1)) (hεy_mem (k + 1))
        (memLp_condPredDemand I (hd_mem (k + 2))) (hq_m k) (hq_m (k + 1)) (integrable_zero _ _ _)
        (fun _ ↦ EventuallyEq.rfl) (hεy_zero k)
        (condExp_condPredDemand_succ_ae I hd_dyn hd_mem hεd_mem hεd_zero k)
      have hInt_V1 : Integrable (V (k + 1) (q (k + 1))) P := integrable_costToGoQuad _ _ _
        (integrable_zero _ _ _) (hq_m (k + 1)) (memLp_condPredDemand I (hd_mem (k + 2)))
      have hInt_V0 : Integrable (V k (q k)) P := integrable_costToGoQuad _ _ _
        (integrable_zero _ _ _) (hq_m k) (memLp_condPredDemand I (hd_mem (k + 1)))
      have hInt_VS : Integrable (fun ω ↦ V k (q k) ω + stageC k ω) P := hInt_V0.add (hStageC_int k)
      have hInt_dev : Integrable (dev q k) P := integrable_quadForm _ fun i ↦ (hq_m (k + 1) i).sub
        (memLp_lindyBellmanOptPrice lam Ad μd t _ _ _ _ (hq_m k)
          (memLp_condPredDemand I (hd_mem (k + 1))) i)
      have hint_eq := integral_congr_ae hbell; rw [integral_condExp (I.le k)] at hint_eq
      have hRHS_eq : ∀ ω, costToGoQuad (lindyQStep lam (Q (k + 1)) (B (k + 1)))
          (lindyRStep lam Ad (Q (k + 1)) (R (k + 1)) (B (k + 1)))
          (lindyTauStep lam Ad μd t (Q (k + 1)) (R (k + 1)) (τ (k + 1)) (B (k + 1)))
          (lindyHStep lam Ad μd t (Q (k + 1)) (R (k + 1)) (τ (k + 1))
            ((P[fun _ : Ω ↦ (0 : ℝ) | I k]) ω)
            ((P[fun ω' ↦ vecNormSq (d (k + 1) ω' + εy (k + 1) ω' - t) | I k]) ω)
            (B (k + 1)) (condPredDemand P I d k ω))
          (q k ω) (condPredDemand P I d k ω) = V k (q k) ω + stageC k ω := fun ω ↦ by
        rw [← lindyQLimit_eq_lindyQStep hlam B k,
          ← lindyRLimit_eq_lindyRStep hlam hc hCB hρ hContr hB_lo hB_hi hAd k,
          ← lindyTauLimit_eq_lindyTauStep (μd := μd) (t := t) hlam hc hCB hρ hContr
            hB_lo hB_hi hAd k]
        have h0 : (P[fun _ : Ω ↦ (0 : ℝ) | I k]) ω = 0 := by
          rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]; rfl
        simp only [V, stageC, Q, R, τ, costToGoQuad_def, h0, add_zero]
      simp_rw [obsDemandProcess_apply]
      rw [← integral_add (integrable_weightedStageLoss_det lam t (B (k + 1)) (hd_mem (k + 1))
          (hεy_mem (k + 1)) (hq_m (k + 1)) (hq_m k)) hInt_V1]
      have hLHS_congr : (∫ ω, (weightedStageLoss lam t (observedDemand (d (k + 1) ω) (B (k + 1))
            (q (k + 1) ω) (εy (k + 1) ω)) (q (k + 1) ω) (q k ω) + V (k + 1) (q (k + 1)) ω) ∂P) =
          ∫ ω, (V k (q k) ω + stageC k ω + dev q k ω) ∂P :=
        hint_eq.trans (integral_congr_ae
          (Eventually.of_forall fun ω ↦ congrArg (· + _) (hRHS_eq ω)))
      rw [hLHS_congr, integral_add hInt_VS hInt_dev, integral_add hInt_V0 (hStageC_int k)]
    have hcost : expectedFiniteHorizonLindyCost P lam t d B εy q K =
        ∑ k ∈ Finset.range K, ∫ ω, weightedStageLoss lam t
          (obsDemandProcess d (fun s _ ↦ B s) εy q (k + 1) ω) (q (k + 1) ω) (q k ω) ∂P := by
      unfold expectedFiniteHorizonLindyCost; simp_rw [finiteHorizonTotalCost_def]
      exact integral_finsetSum (Finset.range K) fun k _ ↦ by
        simp_rw [obsDemandProcess_apply]
        exact integrable_weightedStageLoss_det lam t (B (k + 1)) (hd_mem (k + 1)) (hεy_mem (k + 1))
          (hq_m (k + 1)) (hq_m k)
    have hsum_step := Finset.sum_congr (s₁ := Finset.range K) rfl fun k _ ↦ hStep k
    simp only [Finset.sum_add_distrib] at hsum_step
    have htele : (∑ k ∈ Finset.range K, ∫ ω, V (k + 1) (q (k + 1)) ω ∂P) -
        (∑ k ∈ Finset.range K, ∫ ω, V k (q k) ω ∂P) =
        (∫ ω, V K (q K) ω ∂P) - ∫ ω, V 0 p₀ ω ∂P := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ ∫ ω, V k (q k) ω ∂P) K,
        hq_init]
    rw [hcost]; linarith
  have hStar := hTel pStar
    (isLindyPolicyAdapted_lindyInfiniteOptPolicy P I lam Ad μd t B d hp₀_meas)
    (memLp_lindyInfiniteOptPolicy P I lam Ad μd t B hd_mem hp₀_mem) rfl
  have hComp := hTel p hp_adapt hp_mem hp_init
  have hStar_zero : ∑ k ∈ Finset.range K, ∫ ω, dev pStar k ω ∂P = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [show ∀ ω, dev pStar k ω = 0 from fun ω ↦ by
        dsimp only [dev, pStar, Q, R, τ]
        rw [lindyInfiniteOptPolicy_succ_eq_bellmanOpt I hlam hc hCB hρ hContr hB_lo hB_hi hAd
          d p₀ k ω, sub_self, Matrix.mulVec_zero, dotProduct_zero]]
  have hComp_nn : 0 ≤ ∑ k ∈ Finset.range K, ∫ ω, dev p k ω ∂P :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦
      (posDef_lindyHessian hlam (posSemidef_lindyQLimit hlam B (k + 1))
        (B (k + 1))).posSemidef.dotProduct_mulVec_nonneg _
  change expectedFiniteHorizonLindyCost P lam t d B εy pStar K + ∫ ω, V K (pStar K) ω ∂P ≤
    expectedFiniteHorizonLindyCost P lam t d B εy p K + ∫ ω, V K (p K) ω ∂P
  linarith

/-- **Section 3.2 Theorem 2 (, Infinite-Horizon Problem (5)
Optimality)**: `lindyInfiniteOptPolicy` minimizes the long-term average cost over all $I$-adapted
$L^2$ policies satisfying $p_0 = p_0^{\mathrm{init}}$ and transversality. -/
theorem theorem_2_infiniteHorizon_optimal_le {C_a JStar J : ℝ}
    (ha_bdd : ∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ C_a)
    (hp_transv : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∫ ω, vecNormSq (p K ω) ∂P) atTop (𝓝 0))
    (hLimStar : Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy
      (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀)) atTop (𝓝 JStar))
    (hLim : Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy p) atTop (𝓝 J)) :
    JStar ≤ J := by
  have hVStar := tendsto_inv_mul_integral_costToGoQuad_zero I hlam hc hCB hρ hContr hB_lo hB_hi hAd
    μd t hd_mem ha_bdd (memLp_lindyInfiniteOptPolicy P I lam Ad μd t B hd_mem hp₀_mem)
    (tendsto_transversality_lindyInfiniteOptPolicy I hlam hc hCB hρ hContr hB_lo hB_hi hAd
      hd_mem ha_bdd hp₀_mem)
  have hVp := tendsto_inv_mul_integral_costToGoQuad_zero I hlam hc hCB hρ hContr hB_lo hB_hi hAd
    μd t hd_mem ha_bdd hp_mem hp_transv
  refine le_of_tendsto_of_tendsto (by simpa only [add_zero] using hLimStar.add hVStar)
    (by simpa only [add_zero] using hLim.add hVp) (Eventually.of_forall fun K ↦ ?_)
  rw [expectedFiniteHorizonLindyAvgCost_eq_inv_mul, expectedFiniteHorizonLindyAvgCost_eq_inv_mul,
    ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (expectedFiniteHorizonLindyCost_infinite_telescoping I hlam hc hCB hρ hContr hB_lo hB_hi hAd
      hd_dyn hd_mem hεd_mem hεy_mem hεd_zero hεy_zero hp₀_meas hp₀_mem hp_init hp_adapt hp_mem K)
    (inv_nonneg.mpr (Nat.cast_nonneg K))

end TelescopingAndOptimality

end Theorem2Proofs

/-- **Section 3.2 Theorem 2 on the certainty-equivalent MPC sensitivity rollout Eq. (6)**
(`mpcSensitivityRollout AB μB Bhat`, `optimal-policy.tex` lines 189–203). -/
theorem theorem_2_mpcRollout_optimal_le {Ω ι : Type*} [m0 : MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {lam c CB ρd C_a JStar J : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1) {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ}
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ)
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (((mpcSensitivityRollout AB μB Bhat s)ᵀ * mpcSensitivityRollout AB μB Bhat s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (mpcSensitivityRollout AB μB Bhat s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) {d εd εy p : ℕ → Ω → ι → ℝ}
    {p₀ : Ω → ι → ℝ} (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hd_mem : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P) (hεd_mem : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
    (hεy_mem : ∀ k i, MemLp (fun ω ↦ εy k ω i) 2 P)
    (hεd_zero : ∀ k i, P[fun ω ↦ εd (k + 1) ω i | I k] =ᵐ[P] 0)
    (hεy_zero : ∀ k i, P[fun ω ↦ εy (k + 1) ω i | I k] =ᵐ[P] 0)
    (ha_bdd : ∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ C_a)
    (hp₀_meas : StronglyMeasurable[I 0] p₀) (hp₀_mem : ∀ i, MemLp (fun ω ↦ p₀ ω i) 2 P)
    (hp_init : p 0 = p₀) (hp_adapt : IsLindyPolicyAdapted I p)
    (hp_mem : ∀ k i, MemLp (fun ω ↦ p k ω i) 2 P)
    (hp_transv : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∫ ω, vecNormSq (p K ω) ∂P) atTop (𝓝 0))
    (hLimStar : Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d
      (mpcSensitivityRollout AB μB Bhat) εy
      (lindyInfiniteOptPolicy P I lam Ad μd t (mpcSensitivityRollout AB μB Bhat) d p₀))
      atTop (𝓝 JStar))
    (hLim : Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d
      (mpcSensitivityRollout AB μB Bhat) εy p) atTop (𝓝 J)) : JStar ≤ J :=
  theorem_2_infiniteHorizon_optimal_le I hlam hc hCB hρ hContr hB_lo hB_hi hAd
    hd_dyn hd_mem hεd_mem hεy_mem hεd_zero hεy_zero hp₀_meas hp₀_mem hp_init hp_adapt hp_mem
    ha_bdd hp_transv hLimStar hLim

end InfiniteHorizonTheorem2

/-! ### Section 4: Non-Degenerate `Fin 2` Witness on `Bool × Bool` -/

section NonDegenerateWitness

private noncomputable def uniformBoolProdDP : Measure (Bool × Bool) :=
  (1 / 4 : ENNReal) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private theorem isProbabilityMeasure_uniformBoolProdDP :
    IsProbabilityMeasure uniformBoolProdDP := by
  refine ⟨?_⟩
  simp only [uniformBoolProdDP, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private theorem ae_iff_forall_uniformBoolProdDP {q : Bool × Bool → Prop} :
    (∀ᵐ ω ∂uniformBoolProdDP, q ω) ↔ ∀ ω, q ω := by
  refine ⟨fun h ω ↦ ?_, Filter.Eventually.of_forall⟩; by_contra hq
  have hz : uniformBoolProdDP {ω} = 0 :=
    measure_mono_null (fun x hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hq) (ae_iff.mp h)
  rcases ω with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [uniformBoolProdDP, smul_apply, add_apply] at hz

private theorem setIntegral_uniformBoolProdDP (s : Set (Bool × Bool)) (f : Bool × Bool → ℝ) :
    ∫ ω in s, f ω ∂uniformBoolProdDP = (1 / 4 : ℝ) * (s.indicator f (true, true) +
      s.indicator f (true, false) + s.indicator f (false, true) +
      s.indicator f (false, false)) := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := s))]
  simp only [uniformBoolProdDP, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul, integral_add_measure Integrable.of_finite
      Integrable.of_finite, integral_dirac]

private theorem condExp_comap_fst_uniformBoolProdDP (f : Bool × Bool → ℝ) (ω : Bool × Bool) :
    (uniformBoolProdDP[f | MeasurableSpace.comap Prod.fst inferInstance]) ω =
      (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false)) := by
  have : IsProbabilityMeasure uniformBoolProdDP := isProbabilityMeasure_uniformBoolProdDP
  let m₁ : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst inferInstance
  let g : Bool × Bool → ℝ := fun ω ↦ (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false))
  have hae : g =ᵐ[uniformBoolProdDP] uniformBoolProdDP[f | m₁] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s ⟨u, _, hu⟩ _ ↦ ?_)
      (((measurable_of_finite (fun b : Bool ↦ (1 / 2 : ℝ) * (f (b, true) + f (b, false)))).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable).aestronglyMeasurable
    subst hu; rw [setIntegral_uniformBoolProdDP, setIntegral_uniformBoolProdDP]
    by_cases ht : true ∈ u <;> by_cases hf : false ∈ u <;> simp [g, Set.indicator, ht, hf] <;> ring
  exact (ae_iff_forall_uniformBoolProdDP.mp hae ω).symm

private theorem comap_fst_lt_top_boolProdDP :
    (MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance) <
      (inferInstance : MeasurableSpace (Bool × Bool)) := by
  refine lt_of_le_of_ne measurable_fst.comap_le fun heq ↦ ?_
  rcases (show MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance]
    ({(true, true)} : Set (Bool × Bool)) by rw [heq]; exact MeasurableSet.of_discrete) with
    ⟨u, _, hu⟩
  have htf : (true, false) ∈ ({(true, true)} : Set (Bool × Bool)) := by
    rw [← hu]; exact (show (true, true) ∈ Prod.fst ⁻¹' u by rw [hu]; rfl)
  simp at htf

/-- **Non-degenerate `Fin 2` witness on `Bool × Bool`** with uniform probability measure, strictly
increasing filtration `I 0 < I 1`, $\lambda = 3 > 0$, non-diagonal invertible MPC sensitivity
rollout $B_k$, non-zero $t, \mu^d$, non-constant $d, \epsilon^d, \epsilon^y$, non-constant
`lindyInfiniteOptPolicy`, strict cost improvement $J^* < J_{\mathrm{subopt}}$, and simultaneous
satisfaction of Lemma 1, Theorem 2, and `theorem_2_mpcRollout_optimal_le`. -/
theorem exists_theorem_2_infiniteHorizon_witness_fin_two :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (I : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (lam c CB ρd C_a : ℝ) (Ad : Matrix (Fin 2) (Fin 2) ℝ) (μd t : Fin 2 → ℝ)
      (AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (μB : Fin 2 × Fin 2 → ℝ)
      (Bhat : Matrix (Fin 2) (Fin 2) ℝ) (d εd εy : ℕ → Bool × Bool → Fin 2 → ℝ)
      (p₀ : Bool × Bool → Fin 2 → ℝ) (pSubopt : ℕ → Bool × Bool → Fin 2 → ℝ) (JStar JSubopt : ℝ),
      let B := mpcSensitivityRollout AB μB Bhat
      I 0 < I 1 ∧ 0 < lam ∧ 0 < c ∧ 0 ≤ CB ∧ 0 ≤ ρd ∧ (lam / (lam + c)) * ρd < 1 ∧
      B 0 0 1 ≠ 0 ∧ IsUnit (B 0) ∧ t ≠ 0 ∧ μd ≠ 0 ∧
      (∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω)) ∧
      (∃ ω₁ ω₂, d 1 ω₁ ≠ d 1 ω₂) ∧ (∃ ω₁ ω₂, εd 1 ω₁ ≠ εd 1 ω₂) ∧
      (∃ ω₁ ω₂, εy 1 ω₁ ≠ εy 1 ω₂) ∧
      (∀ k i, P[fun ω ↦ εd (k + 1) ω i | I k] =ᵐ[P] 0) ∧
      (∀ k i, P[fun ω ↦ εy (k + 1) ω i | I k] =ᵐ[P] 0) ∧
      (∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ C_a) ∧
      IsLindyPolicyAdapted I (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀) ∧
      (∃ ω₁ ω₂, lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ 1 ω₁ ≠
        lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ 1 ω₂) ∧
      IsLindyPolicyAdapted I pSubopt ∧
      (∀ K (p : ℕ → Bool × Bool → Fin 2 → ℝ), p 0 = p₀ → IsLindyPolicyAdapted I p →
        expectedFiniteHorizonLindyCost P lam t d B εy
            (lindyOptPolicyHorizon P I lam Ad μd t B d p₀ K) K ≤
          expectedFiniteHorizonLindyCost P lam t d B εy p K) ∧
      Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy
        (lindyInfiniteOptPolicy P I lam Ad μd t B d p₀)) atTop (𝓝 JStar) ∧
      Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy pSubopt) atTop (𝓝 JSubopt) ∧
      JStar < JSubopt ∧
      (∀ (p : ℕ → Bool × Bool → Fin 2 → ℝ) (J : ℝ), p 0 = p₀ → IsLindyPolicyAdapted I p →
        Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∫ ω, vecNormSq (p K ω) ∂P) atTop (𝓝 0) →
        Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy p) atTop (𝓝 J) → JStar ≤ J) := by
  let P : Measure (Bool × Bool) := uniformBoolProdDP
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformBoolProdDP
  have hDisc : ∀ (f : ℕ → Bool × Bool → Fin 2 → ℝ) k i, MemLp (fun ω ↦ f k ω i) 2 P :=
    fun _ _ _ ↦ MemLp.of_discrete
  let I : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
    { seq := fun | 0 => MeasurableSpace.comap Prod.fst inferInstance | _ + 1 => inferInstance
      mono' := fun a b hab ↦ by cases a <;> cases b <;> first | exact le_rfl | omega |
        exact measurable_fst.comap_le
      le' := fun k ↦ by cases k <;> first | exact measurable_fst.comap_le | exact le_rfl }
  let lam : ℝ := 3; let c : ℝ := 4; let CB : ℝ := 2; let ρd : ℝ := 0
  have ⟨hlam, hc, hCB, hρ, hContr⟩ :
      0 < lam ∧ 0 < c ∧ 0 ≤ CB ∧ 0 ≤ ρd ∧ (lam / (lam + c)) * ρd < 1 := by
    norm_num [lam, c, CB, ρd]
  let Ad : Matrix (Fin 2) (Fin 2) ℝ := 0; let μd : Fin 2 → ℝ := fun _ ↦ 10
  let t : Fin 2 → ℝ := fun _ ↦ 6; let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; -2, 0]
  let AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let μB : Fin 2 × Fin 2 → ℝ := matVec B₀
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := mpcSensitivityRollout AB μB B₀
  have hB_eq : ∀ s, mpcSensitivityRollout AB μB B₀ s = B₀ := fun s ↦ by
    induction s with
    | zero => exact mpcSensitivityRollout_zero AB μB B₀
    | succ s ih => rw [mpcSensitivityRollout_succ, ih, detSensitivityStep_def, sensitivityStep_def,
        sensitivityVecStep_def, meanRevertingStep_self_zero, vecMat_matVec]
  have hB0T_mul : B₀ᵀ * B₀ = (4 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v) := fun s v ↦ by
    dsimp only [B]
    rw [hB_eq s, hB0T_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v := fun s v ↦ by
    dsimp only [B]; rw [hB_eq s, vecNormSq_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm, hB0T_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, ← vecNormSq_def]; norm_num [CB]
  have hAd : ∀ v : Fin 2 → ℝ, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v := fun _ ↦ by simp [Ad, ρd]
  let εd : ℕ → Bool × Bool → Fin 2 → ℝ := fun k ω i ↦ match k with
    | 0 => if ω.1 then (if i = 0 then 2 else 0) else 0
    | 1 => if ω.2 then (if i = 0 then 1 else -1) else (if i = 0 then -1 else 1) | _ + 2 => 0
  let εy : ℕ → Bool × Bool → Fin 2 → ℝ := fun k ω i ↦ match k with
    | 1 => if ω.2 then (if i = 0 then 1 else 0) else (if i = 0 then -1 else 0) | _ => 0
  let d : ℕ → Bool × Bool → Fin 2 → ℝ := fun k ω ↦
    meanRevertingTrajectory Ad μd μd (fun j ↦ εd j ω) k
  let p₀ : Bool × Bool → Fin 2 → ℝ := fun _ ↦ 0; let pSubopt : ℕ → Bool × Bool → Fin 2 → ℝ := 0
  have hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω) :=
    fun k ω ↦ by rw [demandStep_def]; exact meanRevertingTrajectory_succ ..
  have hd_val : ∀ k ω i, d (k + 1) ω i = μd i + εd k ω i := fun k ω i ↦ by
    rw [hd_dyn, demandStep_apply]; simp [Ad]
  have hZeroCE : ∀ (e : ℕ → Bool × Bool → Fin 2 → ℝ),
      (∀ b i, e 1 (b, true) i + e 1 (b, false) i = 0) → (∀ k ω i, e (k + 2) ω i = 0) →
      ∀ k i, P[fun ω ↦ e (k + 1) ω i | I k] =ᵐ[P] 0 := fun e h1 h2 k i ↦ by
    change ∀ᵐ ω ∂uniformBoolProdDP, _ = _; rw [ae_iff_forall_uniformBoolProdDP]; intro ω
    cases k with
    | zero =>
      change (uniformBoolProdDP[fun ω' ↦ e 1 ω' i |
        MeasurableSpace.comap Prod.fst inferInstance]) ω = 0
      rw [condExp_comap_fst_uniformBoolProdDP, h1, mul_zero]
    | succ k => rw [show (fun ω' ↦ e (k + 2) ω' i) = 0 by ext ω'; exact h2 k ω' i, condExp_zero]
  have hεd_zero := hZeroCE εd (fun _ i ↦ by fin_cases i <;> simp [εd]) (fun _ _ _ ↦ rfl)
  have hεy_zero := hZeroCE εy (fun _ i ↦ by fin_cases i <;> simp [εy]) (fun _ _ _ ↦ rfl)
  have hcp0 : ∀ ω i, condPredDemand P I d 0 ω i = μd i + εd 0 ω i := fun ω i ↦ by
    change (uniformBoolProdDP[fun ω' ↦ d 1 ω' i |
      MeasurableSpace.comap Prod.fst inferInstance]) ω = _
    rw [condExp_comap_fst_uniformBoolProdDP]
    rcases ω with ⟨b₁, _⟩; cases b₁ <;> fin_cases i <;> simp [hd_val, μd, εd] <;> norm_num
  have ha_bdd : ∀ k, ∫ ω, vecNormSq (condPredDemand P I d k ω) ∂P ≤ 400 := fun k ↦
    (integral_mono Integrable.of_finite (integrable_const (400 : ℝ)) fun ω ↦ by
      match k with
      | 0 =>
        rw [vecNormSq_apply, Fin.sum_univ_two, hcp0 ω 0, hcp0 ω 1]
        rcases ω with ⟨b₁, _⟩; cases b₁ <;> simp [μd, εd] <;> norm_num
      | 1 =>
        have h1 : ∀ i, condPredDemand P I d 1 ω i = d 2 ω i := fun i ↦ congr_fun
          (condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
            Integrable.of_finite) ω
        rw [vecNormSq_apply, Fin.sum_univ_two, h1 0, h1 1]
        rcases ω with ⟨_, b₂⟩; cases b₂ <;> simp [hd_val, μd, εd] <;> norm_num
      | k + 2 =>
        have h2 : condPredDemand P I d (k + 2) ω = μd := by
          ext i; simp only [condPredDemand_apply]
          rw [show (fun ω' ↦ d (k + 3) ω' i) = fun _ ↦ μd i by ext ω'; rw [hd_val]; simp [εd],
            condExp_const (I.le (k + 2))]
        rw [h2, vecNormSq_apply, Fin.sum_univ_two]; norm_num [μd]).trans_eq (by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  let pStar := lindyInfiniteOptPolicy P I lam Ad μd t B d p₀
  have hB0_unit : IsUnit B₀ :=
    (Matrix.isUnit_iff_isUnit_det B₀).mpr
      (isUnit_iff_ne_zero.mpr (by simp [B₀, Matrix.det_fin_two]))
  have hpStar_nonconst : ∃ ω₁ ω₂, pStar 1 ω₁ ≠ pStar 1 ω₂ := by
    refine ⟨(true, true), (false, true), fun h ↦ ?_⟩
    have hR0 : (lindyRLimit lam Ad B 0)ᵀ =
        lam • (lindyHessian lam (lindyQLimit lam B 1) (B 1))⁻¹ * (B 1)ᵀ := by
      rw [lindyRLimit_eq_lindyRStep hlam hc hCB hρ hContr hB_lo hB_hi hAd 0,
        transpose_lindyRStep]; simp [Ad]
    have hdiff : (lindyRLimit lam Ad B 0)ᵀ *ᵥ
        (condPredDemand P I d 0 (true, true) - condPredDemand P I d 0 (false, true)) = 0 := by
      have heq : lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ 1 (true, true) =
          lindyInfiniteOptPolicy P I lam Ad μd t B d p₀ 1 (false, true) := h
      rw [lindyInfiniteOptPolicy_affine_form I hlam hc hB_lo d p₀ 0 _,
        lindyInfiniteOptPolicy_affine_form I hlam hc hB_lo d p₀ 0 _] at heq
      simp only [lindyInfiniteOptPolicy_zero, p₀, Matrix.mulVec_zero, zero_add] at heq
      have hsc := congr_arg (fun v : Fin 2 → ℝ ↦ lam • v) heq
      rw [smul_inv_smul₀ hlam.ne', smul_inv_smul₀ hlam.ne'] at hsc; rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by
        simpa only [sub_sub_cancel] using congr_arg (lindyTauLimit lam Ad μd t B 0 - ·) hsc)
    rw [hR0, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hdiff
    have hBT := congr_arg (fun v : Fin 2 → ℝ ↦
      lam⁻¹ • (lindyHessian lam (lindyQLimit lam B 1) (B 1) *ᵥ v)) hdiff
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_lindyHessian hlam (posSemidef_lindyQLimit hlam B 1) (B 1))),
      Matrix.one_mulVec, inv_smul_smul₀ hlam.ne', Matrix.mulVec_zero, smul_zero] at hBT
    have h0 := congr_fun hBT 1
    simp only [B, hB_eq 1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      B₀, Pi.sub_apply, Pi.zero_apply, hcp0, μd, εd] at h0; norm_num at h0
  have hTailLim : ∀ (r : ℕ → Bool × Bool → Fin 2 → ℝ) (L : ℝ),
      (∀ n ω, weightedStageLoss lam t (obsDemandProcess d (fun s _ ↦ B s) εy r (n + 3) ω)
        (r (n + 3) ω) (r (n + 2) ω) = L) →
      Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy r) atTop (𝓝 L) := by
    intro r L hr
    let c0 := (∫ ω, weightedStageLoss lam t (obsDemandProcess d (fun s _ ↦ B s) εy r 1 ω)
      (r 1 ω) (r 0 ω) ∂P) + ∫ ω, weightedStageLoss lam t
      (obsDemandProcess d (fun s _ ↦ B s) εy r 2 ω) (r 2 ω) (r 1 ω) ∂P
    rw [← Filter.tendsto_add_atTop_iff_nat 2]
    have hEq : ∀ K : ℕ, expectedFiniteHorizonLindyAvgCost P lam t d B εy r (K + 2) =
        L + (((K + 2 : ℕ) : ℝ))⁻¹ * (c0 - 2 * L) := fun K ↦ by
      rw [expectedFiniteHorizonLindyAvgCost_eq_inv_mul]
      have hsum : expectedFiniteHorizonLindyCost P lam t d B εy r (K + 2) = c0 + (K : ℝ) * L := by
        unfold expectedFiniteHorizonLindyCost; simp_rw [finiteHorizonTotalCost_def]
        rw [integral_finsetSum (Finset.range (K + 2)) fun _ _ ↦ Integrable.of_finite,
          Finset.sum_range_succ', Finset.sum_range_succ']
        simp_rw [show ∀ k, k + 1 + 1 + 1 = k + 3 from fun _ ↦ rfl,
          show ∀ k, k + 1 + 1 = k + 2 from fun _ ↦ rfl, hr, integral_const, smul_eq_mul,
          probReal_univ, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [c0]; ring
      rw [hsum]; have hne : ((K + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hne]; ring
    simp_rw [hEq]
    simpa only [Function.comp_apply, zero_mul, add_zero] using tendsto_const_nhds.add
      (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat 2)).mul_const (c0 - 2 * L))
  have hLimStar : Tendsto (expectedFiniteHorizonLindyAvgCost P lam t d B εy pStar) atTop (𝓝 0) := by
    let q : ℕ → Bool × Bool → Fin 2 → ℝ := fun k _ ↦ if k = 0 then 0 else fun _ ↦ 2
    have hq_tr : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∫ ω, vecNormSq (q K ω) ∂P) atTop (𝓝 0) :=
      squeeze_zero (fun K ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
          (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
        (fun K ↦ mul_le_mul_of_nonneg_left ((integral_mono Integrable.of_finite (integrable_const 8)
          fun _ ↦ by cases K <;> simp [q, vecNormSq_apply]; norm_num).trans_eq
          (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]))
          (inv_nonneg.mpr (Nat.cast_nonneg K)))
        (by simpa only [Function.comp_apply, zero_mul] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (8 : ℝ))
    have hq_lim := hTailLim q 0 fun n ω ↦ by
      simp only [weightedStageLoss_apply, obsDemandProcess_apply, observedDemand_apply, B,
        hB_eq, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B₀, hd_val, μd, εd, εy, t]; norm_num
    have hVS := tendsto_inv_mul_integral_costToGoQuad_zero I hlam hc hCB hρ hContr hB_lo hB_hi hAd
      μd t (hDisc d) ha_bdd (p := pStar) (hDisc pStar)
      (tendsto_transversality_lindyInfiniteOptPolicy (μd := μd) (t := t) (p₀ := p₀) I hlam hc hCB
        hρ hContr hB_lo hB_hi hAd (hDisc d) ha_bdd (fun _ ↦ MemLp.of_discrete))
    have hVq := tendsto_inv_mul_integral_costToGoQuad_zero I hlam hc hCB hρ hContr hB_lo hB_hi hAd
      μd t (hDisc d) ha_bdd (p := q) (hDisc q) hq_tr
    refine squeeze_zero (fun K ↦ by
        rw [expectedFiniteHorizonLindyAvgCost_eq_inv_mul]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
          (integral_nonneg fun _ ↦ finiteHorizonTotalCost_nonneg hlam.le _ _ _ _))
      (fun K ↦ ?_) (by simpa only [add_zero, sub_zero] using (hq_lim.add hVq).sub hVS)
    have htel := mul_le_mul_of_nonneg_left
      (expectedFiniteHorizonLindyCost_infinite_telescoping (t := t) (p := q) (p₀ := p₀) I hlam hc
        hCB hρ hContr hB_lo hB_hi hAd hd_dyn (hDisc d) (hDisc εd) (hDisc εy) hεd_zero hεy_zero
        stronglyMeasurable_const (fun _ ↦ MemLp.of_discrete) rfl (isLindyPolicyAdapted_const I _)
        (hDisc q) K) (inv_nonneg.mpr (Nat.cast_nonneg K))
    rw [mul_add, mul_add, ← expectedFiniteHorizonLindyAvgCost_eq_inv_mul,
      ← expectedFiniteHorizonLindyAvgCost_eq_inv_mul] at htel
    exact le_sub_iff_add_le.mpr htel
  have hLimSub := hTailLim pSubopt 32 fun n ω ↦ by
    simp only [weightedStageLoss_apply, obsDemandProcess_apply, observedDemand_apply, pSubopt,
      Matrix.mulVec_zero, Pi.zero_apply, add_zero, sub_self, mul_zero, Finset.sum_const_zero,
      Fin.sum_univ_two, hd_val, μd, εd, εy, t]; norm_num
  refine ⟨P, inferInstance, I, lam, c, CB, ρd, 400, Ad, μd, t, AB, μB, B₀, d, εd, εy, p₀, pSubopt,
    0, 32, comap_fst_lt_top_boolProdDP, hlam, hc, hCB, hρ, hContr,
    by rw [hB_eq 0]; simp [B₀], by rw [hB_eq 0]; exact hB0_unit,
    fun h ↦ by have := congr_fun h 0; simp [t] at this,
    fun h ↦ by have := congr_fun h 0; simp [μd] at this, hd_dyn,
    ⟨(true, true), (false, true), fun h ↦ by have := congr_fun h 0; simp [hd_val, μd, εd] at this⟩,
    ⟨(true, true), (true, false), fun h ↦ by have := congr_fun h 0; simp [εd] at this; linarith⟩,
    ⟨(true, true), (true, false), fun h ↦ by have := congr_fun h 0; simp [εy] at this; linarith⟩,
    hεd_zero, hεy_zero, ha_bdd,
    isLindyPolicyAdapted_lindyInfiniteOptPolicy P I lam Ad μd t B d stronglyMeasurable_const,
    hpStar_nonconst, isLindyPolicyAdapted_const I (fun _ ↦ 0),
    fun K p hp_init hp_ad ↦ lemma_1_finiteHorizon_optimal_le I hlam Ad μd t B hd_dyn
      (hDisc d) (hDisc εd) (hDisc εy) hεd_zero hεy_zero stronglyMeasurable_const
      (fun _ ↦ MemLp.of_discrete) hp_init hp_ad (hDisc p) K,
    hLimStar, hLimSub, by norm_num,
    fun p J hp_init hp_ad hp_tr hLim ↦ theorem_2_mpcRollout_optimal_le I hlam hc hCB hρ hContr
      AB μB B₀ hB_lo hB_hi hAd hd_dyn (hDisc d) (hDisc εd) (hDisc εy) hεd_zero hεy_zero ha_bdd
      stronglyMeasurable_const (fun _ ↦ MemLp.of_discrete) hp_init hp_ad (hDisc p) hp_tr
      hLimStar hLim⟩

end NonDegenerateWitness

end Papers.arxiv_2309_12735
