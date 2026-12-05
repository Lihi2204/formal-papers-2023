module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08104.MainResults
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Intended-Domain Non-Vacuity Witnesses and Single-Agent Specialization

This module verifies that all standing and theorem-level hypotheses of
`qfedTD_finite_time_bound`, `qfedTD_finite_time_bound_of_irreducible_aperiodic`,
`qfedTD_linear_speedup`, and `qfedTD_linear_speedup_of_irreducible_aperiodic` are jointly
inhabited on concrete non-degenerate 2-state, 2-feature, 2-agent federated Markov reward processes
over a Bernoulli erasure channel (`p = 1 / 2`), including both a genuinely correlated non-i.i.d.
Markov chain (`Matrix.flipChainFinTwo`) with a genuinely randomized unbiased quantizer
(`bernoulliScaleQuantizer`, $\zeta = 2 > 1$) and the single-agent noiseless specialization
(`N = 1`, `p = 1`, `ζ = 0`) discussed in Section 3 of `arXiv:2305.08104v1`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2305_08104

section Witnesses

/-- Concrete 2-state irreducible aperiodic Markov transition matrix $P_\mu = \begin{pmatrix}
1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$ built from `ProbabilityTheory.swapMatrixFinTwo.lazyChain`.
-/
noncomputable def twoStateMarkov : Matrix (Fin 2) (Fin 2) ℝ :=
  ProbabilityTheory.swapMatrixFinTwo.lazyChain

private lemma twoStateMarkov_apply (i j : Fin 2) :
    twoStateMarkov i j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [twoStateMarkov, Matrix.lazyChain_apply, ProbabilityTheory.swapMatrixFinTwo_apply]

/-- `twoStateMarkov` is row-stochastic. -/
lemma isStochasticMatrix_twoStateMarkov : IsStochasticMatrix twoStateMarkov := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [twoStateMarkov_apply]
    norm_num
  · simp [twoStateMarkov_apply]

/-- `twoStateMarkov` is primitive, hence both irreducible and aperiodic. -/
lemma isPrimitive_twoStateMarkov : twoStateMarkov.IsPrimitive :=
  Matrix.isPrimitive_lazyChain_swapMatrixFinTwo

/-- The uniform distribution $\pi(0) = \pi(1) = 1/2$ is a stationary probability distribution
with strictly positive entries for `twoStateMarkov`. -/
noncomputable def twoStateStationary : Fin 2 → ℝ := fun _ ↦ 1 / 2

lemma isProbDist_twoStateStationary : IsProbDist twoStateStationary := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by norm_num [twoStateStationary], ?_⟩
  simp [twoStateStationary]

lemma isStationaryMeasure_twoStateMarkov :
    IsStationaryMeasure twoStateMarkov twoStateStationary := by
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, twoStateMarkov_apply, twoStateStationary]

private lemma twoStateMarkov_pow_apply {k : ℕ} (hk : 1 ≤ k) (i j : Fin 2) :
    (twoStateMarkov ^ k) i j = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m generalizing i j with
  | zero =>
    simp [twoStateMarkov_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have h0 := ih i 0 (Nat.succ_pos m)
    have h1 := ih i 1 (Nat.succ_pos m)
    simp [Fin.sum_univ_two, h0, h1, twoStateMarkov_apply]
    norm_num

/-- Identity $2 \times 2$ feature matrix $\Phi = I_2$, which has normalized rows and full column
rank. -/
def twoStateFeatures : Matrix (Fin 2) (Fin 2) ℝ := 1

lemma isNormalizedFeatures_twoStateFeatures : IsNormalizedFeatures twoStateFeatures := by
  rw [isNormalizedFeatures_iff_norm_sq_le]
  intro s
  fin_cases s <;>
    simp [featureRow_norm_sq_eq, Fin.sum_univ_two, twoStateFeatures]

lemma hasFullColumnRank_twoStateFeatures : HasFullColumnRank twoStateFeatures := by
  rw [hasFullColumnRank_def, Fintype.linearIndependent_iff]
  intro g hg j
  have hj := congrFun hg j
  fin_cases j <;> simpa [Fin.sum_univ_two, twoStateFeatures] using hj

/-- Concrete reward vector $r_\mu = (1, 0)$ with bound $\bar{r} = 1$. -/
def twoStateReward : Fin 2 → ℝ := ![1, 0]

lemma twoStateReward_abs_le (s : Fin 2) : |twoStateReward s| ≤ 1 := by
  fin_cases s <;> norm_num [twoStateReward]

/-- Exact projected Bellman fixed point $\theta^* = (3/2, 1/2)$ for `twoStateMarkov`,
`twoStateFeatures`, `twoStateReward`, and discount $\gamma = 1/2$. -/
noncomputable def twoStateThetaStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 2, 1 / 2]

lemma steadyTDDir_twoStateThetaStar_eq_zero :
    steadyTDDir twoStateFeatures twoStateMarkov twoStateReward (1 / 2) twoStateStationary
      twoStateThetaStar = 0 := by
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  ext j
  fin_cases j <;>
    (simp only [steadyTDDir_apply, tdDir_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, twoStateFeatures, twoStateMarkov_apply, twoStateReward,
      twoStateStationary, twoStateThetaStar, featureRow_apply, Matrix.one_apply,
      PiLp.zero_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      h01, h10, ite_true, ite_false]
     norm_num)

/-- Every $2$-step conditional TD direction of `twoStateMarkov` (corresponding to $k - 1 \ge 1$
steps) equals the steady-state TD direction, so $\tau_\epsilon \le 2$ for every $\epsilon \ge 0$. -/
lemma isTDMixingTime_twoStateMarkov {ε : ℝ} (hε : 0 ≤ ε) :
    IsTDMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2) twoStateStationary
      2 ε := by
  refine ⟨by omega, fun k hk s₀ θ ↦ ?_⟩
  have hk1 : 1 ≤ k - 1 := by omega
  have hcond : condTDDir twoStateFeatures twoStateMarkov twoStateReward (1 / 2) (k - 1) s₀ θ =
      steadyTDDir twoStateFeatures twoStateMarkov twoStateReward (1 / 2) twoStateStationary θ := by
    ext j
    simp only [condTDDir_def, steadyTDDir_apply, twoStateMarkov_pow_apply hk1,
      twoStateStationary, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcond, sub_self, norm_zero]
  exact mul_nonneg hε (by positivity)

/-- **Joint Intended-Domain Non-Vacuity Witness**:
Constructs a non-degenerate 2-state, 2-feature, 2-agent federated TD problem over a Bernoulli
erasure channel with $p = 1/2$, $\gamma = 1/2$, $\theta_0 = 0 \neq \theta^* = (3/2, 1/2)$,
step size $\alpha = \frac{\omega(1-\gamma)}{6446 \cdot 2 \cdot 1}$, mixing time $\tau = 2$, and
horizon $T = 4$, demonstrating that all hypotheses of `qfedTD_finite_time_bound`
are jointly consistent and inhabited, and yielding an explicit numerical mean-square error bound.
-/
theorem exists_joint_nondegenerate_qfedTD_instance :
    ∃ (θStar : EuclideanSpace ℝ (Fin 2)),
      θStar ≠ 0 ∧
      steadyTDDir twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
        twoStateStationary θStar = 0 ∧
      IsTDMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2) twoStateStationary 2
        ((covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) /
          (6446 * (2 : ℝ) * max 1 (0 : ℝ))) ^ 2) ∧
      (∫ x : QFedTDProbSpace 2 (Fin 2) Unit,
        δSqAt twoStateFeatures twoStateReward (1 / 2)
          (fun v (_ : Unit) ↦ v) 0
          (covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) /
            (6446 * (2 : ℝ) * max 1 (0 : ℝ)))
          θStar 4 x
        ∂qfedTDMeasure 2 twoStateMarkov isStochasticMatrix_twoStateMarkov 0
          (Measure.dirac ()) (1 / 2) (by norm_num) (by norm_num)) ≤
      (1 - (covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) /
        (6446 * (2 : ℝ) * max 1 (0 : ℝ))) *
        covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ)) ^ 4 *
        (4 * ‖θStar - 0‖ ^ 2 + 2 * (1 / 2 : ℝ) * (max 1 (max 1 ‖θStar‖)) ^ 2) +
      ((2 : ℝ) * (max 1 (max 1 ‖θStar‖)) ^ 2 /
        (covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)))) *
        (5162 * (covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) /
          (6446 * (2 : ℝ) * max 1 (0 : ℝ))) * max 1 (0 : ℝ) / (2 : ℝ) +
          61 * (covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) /
            (6446 * (2 : ℝ) * max 1 (0 : ℝ))) ^ 3) := by
  refine ⟨twoStateThetaStar, ?_, steadyTDDir_twoStateThetaStar_eq_zero, ?_, ?_⟩
  · intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [twoStateThetaStar] at hcoord
  · exact isTDMixingTime_twoStateMarkov (sq_nonneg _)
  · exact qfedTD_finite_time_bound (N := 2) (rbar := 1) (ζ := 0)
      (α := covMinEig twoStateFeatures twoStateStationary * (1 - (1 / 2 : ℝ)) /
        (6446 * (2 : ℝ) * max 1 (0 : ℝ)))
      (p := 1 / 2) (τ := 2) (T := 4)
      (by decide) isNormalizedFeatures_twoStateFeatures hasFullColumnRank_twoStateFeatures
      twoStateMarkov isStochasticMatrix_twoStateMarkov twoStateReward_abs_le
      (by norm_num) (by norm_num) isProbDist_twoStateStationary
      (fun _ ↦ by norm_num [twoStateStationary]) isStationaryMeasure_twoStateMarkov 0
      (idQuantizer_isUnbiasedQuantizer (Measure.dirac ())) 0
      (by
        have hω : 0 < covMinEig twoStateFeatures twoStateStationary :=
          covMinEig_pos hasFullColumnRank_twoStateFeatures
            (fun _ ↦ by norm_num [twoStateStationary])
        positivity)
      twoStateThetaStar steadyTDDir_twoStateThetaStar_eq_zero
      (by norm_num) (by norm_num) (by decide)
      (isTDMixingTime_twoStateMarkov (sq_nonneg _))
      (le_refl _) (by decide)

/-- **Single-Agent Noiseless Specialization (, Section 3)**:
For $N = 1$ agent, $p = 1$ (no erasures), and an unbiased quantizer with $\zeta = 0$
($\zeta' = 1$), `qfedTD_linear_speedup` recovers the centralized Markovian $\mathrm{TD}(0)$
convergence rate $5229 \frac{\max\{\delta_0^2, \sigma^2\}\tau\log T}{\omega^2(1-\gamma)^2 T}$. -/
theorem qfedTD_single_agent_noiseless_specialization {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {m : ℕ} [NeZero m] {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (hΦ_rank : HasFullColumnRank Φ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ s, 0 < π s) (hStat : IsStationaryMeasure Pμ π) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    (hQ : IsUnbiasedQuantizer μq Q 0) (θ₀ : EuclideanSpace ℝ (Fin m))
    (θStar : EuclideanSpace ℝ (Fin m)) (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0)
    {τ T : ℕ} (hτ : 1 ≤ τ) (hT3 : 3 ≤ T)
    (hT : 2 * 6446 * (τ : ℝ) * Real.log (T : ℝ) /
      (covMinEig Φ π ^ 2 * (1 - γ) ^ 2) ≤ (T : ℝ))
    (htau : IsTDMixingTime Φ Pμ rμ γ π τ
      ((Real.log (T : ℝ) / (covMinEig Φ π * (1 - γ) * (T : ℝ))) ^ 2)) :
    (∫ x : QFedTDProbSpace 1 S Ωq,
      δSqAt Φ rμ γ Q θ₀
        (Real.log (T : ℝ) / (covMinEig Φ π * (1 - γ) * (T : ℝ)))
        θStar T x
      ∂qfedTDMeasure 1 Pμ hP s₀ μq 1 zero_le_one (le_refl 1)) ≤
    5229 *
      (max (‖θStar - θ₀‖ ^ 2) ((max 1 (max rbar ‖θStar‖)) ^ 2) *
        (τ : ℝ) * Real.log (T : ℝ) /
        (covMinEig Φ π ^ 2 * (1 - γ) ^ 2 * (T : ℝ))) := by
  have h1 := qfedTD_linear_speedup (N := 1) (le_refl 1) hΦ hΦ_rank Pμ hP hr hγ₀ hγ₁
    hπ hπ_pos hStat s₀ hQ θ₀ θStar hθStar zero_lt_one (le_refl 1) hτ
    (by simpa using hT3)
    (by simpa using hT)
    (by simpa using htau)
  simpa using h1

/-- Randomized unbiased quantizer $\mathcal{Q}(x, b)$ returning $3x$ with probability $1/3$
(`b = true`) and $0$ with probability $2/3$ (`b = false`), yielding variance parameter $\zeta = 2$.
-/
noncomputable def bernoulliScaleQuantizer {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (b : Bool) :
    EuclideanSpace ℝ (Fin m) :=
  if b then (3 : ℝ) • x else 0

/-- Definitional unfolding of `bernoulliScaleQuantizer`. -/
lemma bernoulliScaleQuantizer_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (b : Bool) :
    bernoulliScaleQuantizer x b = if b then (3 : ℝ) • x else 0 :=
  rfl

/-- Evaluation of `bernoulliScaleQuantizer` on `true`. -/
@[simp, grind =]
lemma bernoulliScaleQuantizer_true {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    bernoulliScaleQuantizer x true = (3 : ℝ) • x :=
  rfl

/-- Evaluation of `bernoulliScaleQuantizer` on `false`. -/
@[simp, grind =]
lemma bernoulliScaleQuantizer_false {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    bernoulliScaleQuantizer x false = 0 :=
  rfl

/-- `bernoulliScaleQuantizer` under `bernoulliBool (1 / 3)` is an unbiased quantizer with
variance parameter $\zeta = 2 > 1$. -/
theorem isUnbiasedQuantizer_bernoulliScaleQuantizer {m : ℕ} :
    IsUnbiasedQuantizer (m := m) (bernoulliBool (1 / 3) (by norm_num) (by norm_num))
      bernoulliScaleQuantizer 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have hmeas_set :
        MeasurableSet {p : EuclideanSpace ℝ (Fin m) × Bool | p.2 = true} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact Measurable.ite hmeas_set
      ((continuous_const_smul (3 : ℝ)).comp continuous_fst).measurable measurable_const
  · intro x
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (3 * ‖x‖)
      (ae_of_all _ fun b ↦ ?_)
    cases b <;> simp [norm_smul]
  · intro x
    rw [bernoulliBool_def, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [bernoulliScaleQuantizer_true, bernoulliScaleQuantizer_false, smul_zero, add_zero,
      smul_smul]
    norm_num
  · intro x
    rw [bernoulliBool_def, ProbabilityTheory.integral_bernoulliMeasure]
    have htrue : ‖bernoulliScaleQuantizer x true - x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hsub : bernoulliScaleQuantizer x true - x = (2 : ℝ) • x := by
        rw [bernoulliScaleQuantizer_true]
        ext j
        simp
        ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      norm_num
    have hfalse : ‖bernoulliScaleQuantizer x false - x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [bernoulliScaleQuantizer_false, zero_sub, norm_neg]
    rw [htrue, hfalse]
    simp only [smul_eq_mul]
    nlinarith

/-- Exact minimum covariance eigenvalue `covMinEig twoStateFeatures twoStateStationary = 1 / 2`.
-/
theorem covMinEig_twoStateFeatures_twoStateStationary :
    covMinEig twoStateFeatures twoStateStationary = 1 / 2 := by
  have hcov :
      weightedCov twoStateFeatures twoStateStationary =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedCov_apply, twoStateFeatures, twoStateStationary, Fin.sum_univ_two]
  let hA := isHermitian_weightedCov twoStateFeatures twoStateStationary
  have heig (i : Fin 2) : hA.eigenvalues i = 1 / 2 := by
    let v := hA.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.norm_eq_one i
    have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : v.ofLp ⬝ᵥ star v.ofLp = 1 := by
        rw [← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq, hv_norm, one_pow]
      simpa [dotProduct_comm] using h1
    have hlhs :
        star v.ofLp ⬝ᵥ (weightedCov twoStateFeatures twoStateStationary *ᵥ v.ofLp) =
          hA.eigenvalues i := by
      rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hrhs :
        star v.ofLp ⬝ᵥ (weightedCov twoStateFeatures twoStateStationary *ᵥ v.ofLp) = 1 / 2 := by
      rw [hcov, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hv_dot, smul_eq_mul,
        mul_one]
    exact hlhs.symm.trans hrhs
  rw [covMinEig_def]
  refine le_antisymm ?_ ?_
  · calc
      Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ hA.eigenvalues 0 :=
        Finset.inf'_le _ (Finset.mem_univ 0)
      _ = 1 / 2 := heig 0
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [heig i]

/-- `Matrix.flipChainFinTwo` is primitive (all 1-step transition entries equal $3/4$ or $1/4$). -/
lemma isPrimitive_flipChainFinTwo : Matrix.flipChainFinTwo.IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 1, Nat.zero_lt_one, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipChainFinTwo_apply]
  · rw [pow_one]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipChainFinTwo_apply]

/-- `Matrix.flipChainFinTwo` is irreducible. -/
lemma isIrreducible_flipChainFinTwo : Matrix.flipChainFinTwo.IsIrreducible :=
  isPrimitive_flipChainFinTwo.isIrreducible

/-- `Matrix.flipChainFinTwo` is aperiodic. -/
lemma isAperiodic_flipChainFinTwo : Matrix.flipChainFinTwo.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp isPrimitive_flipChainFinTwo).2

/-- The unique stationary distribution of `Matrix.flipChainFinTwo` is `twoStateStationary`. -/
lemma stationary_flipChainFinTwo_eq :
    (isIrreducible_flipChainFinTwo.isUnichain
      Matrix.isStochasticMatrix_flipChainFinTwo).stationary = twoStateStationary :=
  ((isIrreducible_flipChainFinTwo.isUnichain
    Matrix.isStochasticMatrix_flipChainFinTwo).eq_stationary
      isProbDist_twoStateStationary
      (Matrix.isReversibleMeasure_flipChainFinTwo.isStationaryMeasure
        Matrix.isStochasticMatrix_flipChainFinTwo)).symm

/-- Closed-form $k$-step transition entries of `Matrix.flipChainFinTwo`. -/
lemma flipChainFinTwo_pow_apply (k : ℕ) (i j : Fin 2) :
    (Matrix.flipChainFinTwo ^ k) i j =
      if i = j then (1 + (1 / 2 : ℝ) ^ k) / 2 else (1 - (1 / 2 : ℝ) ^ k) / 2 := by
  induction k generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih i 0, ih i 1]
    fin_cases i <;> fin_cases j <;> simp [Matrix.flipChainFinTwo_apply] <;> ring

/-- Exact $k$-step total-variation distance of `Matrix.flipChainFinTwo` to `twoStateStationary`. -/
lemma tvDistVec_flipChainFinTwo_pow (k : ℕ) (i : Fin 2) :
    tvDistVec ((Matrix.flipChainFinTwo ^ k) i) twoStateStationary = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [tvDistVec_apply, Fin.sum_univ_two, flipChainFinTwo_pow_apply, flipChainFinTwo_pow_apply]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  fin_cases i
  · simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceEq, twoStateStationary]
    rw [show (1 + (1 / 2 : ℝ) ^ k) / 2 - 1 / 2 = (1 / 2 : ℝ) ^ k / 2 by ring,
      show (1 - (1 / 2 : ℝ) ^ k) / 2 - 1 / 2 = -((1 / 2 : ℝ) ^ k / 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, twoStateStationary]
    rw [show (1 - (1 / 2 : ℝ) ^ k) / 2 - 1 / 2 = -((1 / 2 : ℝ) ^ k / 2) by ring,
      show (1 + (1 / 2 : ℝ) ^ k) / 2 - 1 / 2 = (1 / 2 : ℝ) ^ k / 2 by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    ring

/-- Exact projected Bellman fixed point $\theta^* = (5/3, 1/3)$ for `Matrix.flipChainFinTwo`,
`twoStateFeatures`, `twoStateReward`, and $\gamma = 1/2$. -/
noncomputable def flipChainThetaStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 / 3, 1 / 3]

lemma steadyTDDir_flipChainThetaStar_eq_zero :
    steadyTDDir twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2) twoStateStationary
      flipChainThetaStar = 0 := by
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  ext j
  fin_cases j <;>
    (simp only [steadyTDDir_apply, tdDir_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, twoStateFeatures, Matrix.flipChainFinTwo_apply, twoStateReward,
      twoStateStationary, flipChainThetaStar, featureRow_apply, Matrix.one_apply,
      PiLp.zero_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      h01, h10, ite_true, ite_false]
     norm_num)

/-- Canonical `tdOptimalParam` for `Matrix.flipChainFinTwo` equals `flipChainThetaStar`. -/
lemma tdOptimalParam_flipChain :
    tdOptimalParam twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
      twoStateStationary = flipChainThetaStar :=
  (tdOptimalParam_unique twoStateReward hasFullColumnRank_twoStateFeatures
    Matrix.isStochasticMatrix_flipChainFinTwo
    (Matrix.isReversibleMeasure_flipChainFinTwo.isStationaryMeasure
      Matrix.isStochasticMatrix_flipChainFinTwo)
    (fun _ ↦ by norm_num [twoStateStationary]) (by norm_num) (by norm_num)
    steadyTDDir_flipChainThetaStar_eq_zero).symm

/-- For $\alpha = 10^{-7}$, `Matrix.flipChainFinTwo` has $\tau_{\alpha^2} \le 50$. -/
lemma isTDMixingTime_flipChain_50 :
    IsTDMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
      twoStateStationary 50 ((1 / 10000000 : ℝ) ^ 2) := by
  refine ⟨by omega, fun k hk s₁ θ ↦ ?_⟩
  have hbd := norm_condTDDir_sub_steadyTDDir_le isNormalizedFeatures_twoStateFeatures
    Matrix.isStochasticMatrix_flipChainFinTwo (rbar := 1) twoStateReward_abs_le (γ := 1 / 2)
    (by norm_num) (by norm_num) twoStateStationary (k - 1) s₁ θ
  rw [tvDistVec_flipChainFinTwo_pow] at hbd
  have hpow_le : (1 / 2 : ℝ) ^ (k - 1 + 1) ≤ (1 / 2 : ℝ) ^ 50 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hnum : 4 * (1 / 2 : ℝ) ^ 50 ≤ (1 / 10000000 : ℝ) ^ 2 := by norm_num
  have hmax : (max 1 (1 : ℝ)) = 1 := max_self 1
  rw [hmax, mul_one] at hbd
  have h1 : 4 * (‖θ‖ + 1) * (1 / 2 : ℝ) ^ (k - 1 + 1) ≤ 4 * (‖θ‖ + 1) * (1 / 2 : ℝ) ^ 50 :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have h2 : 4 * (‖θ‖ + 1) * (1 / 2 : ℝ) ^ 50 ≤ (1 / 10000000 : ℝ) ^ 2 * (‖θ‖ + 1) := by
    nlinarith [norm_nonneg θ]
  exact hbd.trans (h1.trans h2)

/-- **Joint Non-Degenerate Witness for Assumption-1 Theorem 1**:
Instantiates `qfedTD_finite_time_bound_of_irreducible_aperiodic` on the genuinely correlated
(non-i.i.d.) Markov chain `Matrix.flipChainFinTwo`, genuinely randomized unbiased quantizer
`bernoulliScaleQuantizer` ($\zeta = 2 > 1$), $N = 2$ agents, erasure probability $p = 1/2$,
$\gamma = 1/2$, $\theta_0 = 0$, $\alpha = 10^{-7}$, and horizon $T = 100$. -/
theorem exists_joint_nondegenerate_qfedTD_correlated_quantized_instance :
    Matrix.flipChainFinTwo 0 ≠ Matrix.flipChainFinTwo 1 ∧
      (1 : ℝ) < max 1 (2 : ℝ) ∧
      tdOptimalParam twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
        (isIrreducible_flipChainFinTwo.isUnichain
          Matrix.isStochasticMatrix_flipChainFinTwo).stationary ≠ 0 ∧
      (∫ ω : QFedTDProbSpace 2 (Fin 2) Bool,
        δSqAt twoStateFeatures twoStateReward (1 / 2) bernoulliScaleQuantizer 0
          (1 / 10000000)
          (tdOptimalParam twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
            (isIrreducible_flipChainFinTwo.isUnichain
              Matrix.isStochasticMatrix_flipChainFinTwo).stationary)
          100 ω
        ∂qfedTDMeasure 2 Matrix.flipChainFinTwo Matrix.isStochasticMatrix_flipChainFinTwo 0
          (bernoulliBool (1 / 3) (by norm_num) (by norm_num)) (1 / 2)
          (by norm_num) (by norm_num)) ≤
      (1 - (1 / 10000000 : ℝ) *
        covMinEig twoStateFeatures
          (isIrreducible_flipChainFinTwo.isUnichain
            Matrix.isStochasticMatrix_flipChainFinTwo).stationary *
        (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ)) ^ 100 *
        (4 * ‖tdOptimalParam twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
            (isIrreducible_flipChainFinTwo.isUnichain
              Matrix.isStochasticMatrix_flipChainFinTwo).stationary - 0‖ ^ 2 +
          2 * (1 / 2 : ℝ) * (max 1 (max (1 : ℝ)
            ‖tdOptimalParam twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
              (isIrreducible_flipChainFinTwo.isUnichain
                Matrix.isStochasticMatrix_flipChainFinTwo).stationary‖)) ^ 2) +
      ((tdMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
          (isIrreducible_flipChainFinTwo.isUnichain
            Matrix.isStochasticMatrix_flipChainFinTwo).stationary
          ((1 / 10000000 : ℝ) ^ 2) : ℝ) *
        (max 1 (max (1 : ℝ)
          ‖tdOptimalParam twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
            (isIrreducible_flipChainFinTwo.isUnichain
              Matrix.isStochasticMatrix_flipChainFinTwo).stationary‖)) ^ 2 /
        (covMinEig twoStateFeatures
          (isIrreducible_flipChainFinTwo.isUnichain
            Matrix.isStochasticMatrix_flipChainFinTwo).stationary *
          (1 - (1 / 2 : ℝ)))) *
        (5162 * (1 / 10000000 : ℝ) * max 1 (2 : ℝ) / (2 : ℝ) +
          61 * (1 / 10000000 : ℝ) ^ 3) := by
  have htau_le :
      tdMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
        (isIrreducible_flipChainFinTwo.isUnichain
          Matrix.isStochasticMatrix_flipChainFinTwo).stationary
        ((1 / 10000000 : ℝ) ^ 2) ≤ 50 := by
    rw [stationary_flipChainFinTwo_eq]
    exact Nat.sInf_le isTDMixingTime_flipChain_50
  have htau_ge :
      1 ≤ tdMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
        (isIrreducible_flipChainFinTwo.isUnichain
          Matrix.isStochasticMatrix_flipChainFinTwo).stationary
        ((1 / 10000000 : ℝ) ^ 2) := by
    have hmem := isTDMixingTime_tdMixingTime isNormalizedFeatures_twoStateFeatures
      Matrix.isStochasticMatrix_flipChainFinTwo isIrreducible_flipChainFinTwo
      isAperiodic_flipChainFinTwo (rbar := 1) twoStateReward_abs_le (γ := 1 / 2)
      (by norm_num) (by norm_num)
      (isIrreducible_flipChainFinTwo.isUnichain
        Matrix.isStochasticMatrix_flipChainFinTwo).isStationaryMeasure_stationary
      (isIrreducible_flipChainFinTwo.isUnichain
        Matrix.isStochasticMatrix_flipChainFinTwo).isProbDist_stationary
      (sq_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 10000000))
    exact hmem.1
  have hω :
      covMinEig twoStateFeatures
        (isIrreducible_flipChainFinTwo.isUnichain
          Matrix.isStochasticMatrix_flipChainFinTwo).stationary = 1 / 2 := by
    rw [stationary_flipChainFinTwo_eq, covMinEig_twoStateFeatures_twoStateStationary]
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro hrow
    have h0 := congrFun hrow 0
    norm_num [Matrix.flipChainFinTwo_apply] at h0
  · rw [stationary_flipChainFinTwo_eq, tdOptimalParam_flipChain]
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [flipChainThetaStar] at hcoord
  · refine qfedTD_finite_time_bound_of_irreducible_aperiodic (N := 2) (rbar := 1) (ζ := 2)
      (α := 1 / 10000000) (p := 1 / 2) (T := 100)
      (by decide) isNormalizedFeatures_twoStateFeatures hasFullColumnRank_twoStateFeatures
      Matrix.flipChainFinTwo Matrix.isStochasticMatrix_flipChainFinTwo
      isIrreducible_flipChainFinTwo isAperiodic_flipChainFinTwo twoStateReward_abs_le
      (by norm_num) (by norm_num) 0 isUnbiasedQuantizer_bernoulliScaleQuantizer 0
      (by norm_num) (by norm_num) (by norm_num) ?_ (by omega)
    rw [hω]
    have htau_real_le :
        (tdMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
          (isIrreducible_flipChainFinTwo.isUnichain
            Matrix.isStochasticMatrix_flipChainFinTwo).stationary
          ((1 / 10000000 : ℝ) ^ 2) : ℝ) ≤ 50 := by exact_mod_cast htau_le
    have htau_real_pos :
        (0 : ℝ) < (tdMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward (1 / 2)
          (isIrreducible_flipChainFinTwo.isUnichain
            Matrix.isStochasticMatrix_flipChainFinTwo).stationary
          ((1 / 10000000 : ℝ) ^ 2) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (tdMixingTime twoStateFeatures Matrix.flipChainFinTwo twoStateReward
          (1 / 2) (isIrreducible_flipChainFinTwo.isUnichain
            Matrix.isStochasticMatrix_flipChainFinTwo).stationary
          ((1 / 10000000 : ℝ) ^ 2) : ℝ) := by exact_mod_cast htau_ge
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hmax : max 1 (2 : ℝ) = 2 := by norm_num
    rw [hmax]
    nlinarith

/-- `twoStateMarkov` is irreducible. -/
lemma isIrreducible_twoStateMarkov : twoStateMarkov.IsIrreducible :=
  isPrimitive_twoStateMarkov.isIrreducible

/-- `twoStateMarkov` is aperiodic. -/
lemma isAperiodic_twoStateMarkov : twoStateMarkov.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp isPrimitive_twoStateMarkov).2

/-- The unique stationary distribution of `twoStateMarkov` is `twoStateStationary`. -/
lemma stationary_twoStateMarkov_eq :
    (isIrreducible_twoStateMarkov.isUnichain isStochasticMatrix_twoStateMarkov).stationary =
      twoStateStationary :=
  ((isIrreducible_twoStateMarkov.isUnichain isStochasticMatrix_twoStateMarkov).eq_stationary
    isProbDist_twoStateStationary isStationaryMeasure_twoStateMarkov).symm

/-- Canonical `tdOptimalParam` for `twoStateMarkov` equals `twoStateThetaStar`. -/
lemma tdOptimalParam_twoStateMarkov :
    tdOptimalParam twoStateFeatures twoStateMarkov twoStateReward (1 / 2) twoStateStationary =
      twoStateThetaStar :=
  (tdOptimalParam_unique twoStateReward hasFullColumnRank_twoStateFeatures
    isStochasticMatrix_twoStateMarkov isStationaryMeasure_twoStateMarkov
    (fun _ ↦ by norm_num [twoStateStationary]) (by norm_num) (by norm_num)
    steadyTDDir_twoStateThetaStar_eq_zero).symm

/-- **Unconditional Joint Non-Vacuity Witness for Assumption-1 Corollary 1**:
Instantiates `qfedTD_linear_speedup_of_irreducible_aperiodic` on `twoStateMarkov`,
`twoStateFeatures`, `twoStateReward`, `bernoulliScaleQuantizer` ($\zeta = 2 > 1$), $N = 2$ agents,
$p = 1/2$, $\gamma = 1/2$, $\theta_0 = 0$, and $T = 10^8$ ($92409856 \le 10^8$), establishing
$\theta^* \ne 0$ and the full Corollary 1 linear-speedup bound unconditionally. -/
theorem exists_joint_nondegenerate_qfedTD_linear_speedup_instance :
    tdOptimalParam twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
      (isIrreducible_twoStateMarkov.isUnichain
        isStochasticMatrix_twoStateMarkov).stationary ≠ 0 ∧
      (∫ x : QFedTDProbSpace 2 (Fin 2) Bool,
        δSqAt twoStateFeatures twoStateReward (1 / 2) bernoulliScaleQuantizer 0
          (Real.log ((2 : ℝ) * (100000000 : ℝ)) /
            (covMinEig twoStateFeatures
              (isIrreducible_twoStateMarkov.isUnichain
                isStochasticMatrix_twoStateMarkov).stationary *
              (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ)))
          (tdOptimalParam twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary)
          100000000 x
        ∂qfedTDMeasure 2 twoStateMarkov isStochasticMatrix_twoStateMarkov 0
          (bernoulliBool (1 / 3) (by norm_num) (by norm_num)) (1 / 2)
          (by norm_num) (by norm_num)) ≤
      5229 * (max 1 (2 : ℝ) / (1 / 2 : ℝ)) *
        (max (‖tdOptimalParam twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
              (isIrreducible_twoStateMarkov.isUnichain
                isStochasticMatrix_twoStateMarkov).stationary - 0‖ ^ 2)
            ((max 1 (max (1 : ℝ)
              ‖tdOptimalParam twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
                (isIrreducible_twoStateMarkov.isUnichain
                  isStochasticMatrix_twoStateMarkov).stationary‖)) ^ 2) *
          (tdMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary
            ((Real.log ((2 : ℝ) * (100000000 : ℝ)) /
              (covMinEig twoStateFeatures
                (isIrreducible_twoStateMarkov.isUnichain
                  isStochasticMatrix_twoStateMarkov).stationary *
                (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ))) ^ 2) : ℝ) *
          Real.log ((2 : ℝ) * (100000000 : ℝ)) /
          (covMinEig twoStateFeatures
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary ^ 2 *
            (1 - (1 / 2 : ℝ)) ^ 2 * ((2 : ℝ) * (100000000 : ℝ)))) := by
  have hω :
      covMinEig twoStateFeatures
        (isIrreducible_twoStateMarkov.isUnichain
          isStochasticMatrix_twoStateMarkov).stationary = 1 / 2 := by
    rw [stationary_twoStateMarkov_eq, covMinEig_twoStateFeatures_twoStateStationary]
  have hlog_le : Real.log ((2 : ℝ) * (100000000 : ℝ)) ≤ 28 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp28 : (2 : ℝ) ^ 28 ≤ Real.exp 28 := by
      have h28 : Real.exp 28 = Real.exp 1 ^ 28 := by
        rw [← Real.exp_nat_mul 1 28]
        norm_num
      rw [h28]
      exact pow_le_pow_left₀ (by norm_num) hexp1 28
    linarith [show (2 : ℝ) * (100000000 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
  have hlog_nn : 0 ≤ Real.log ((2 : ℝ) * (100000000 : ℝ)) :=
    Real.log_nonneg (by norm_num)
  have htau_le :
      tdMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
        (isIrreducible_twoStateMarkov.isUnichain
          isStochasticMatrix_twoStateMarkov).stationary
        ((Real.log ((2 : ℝ) * (100000000 : ℝ)) /
          (covMinEig twoStateFeatures
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary *
            (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ))) ^ 2) ≤ 2 := by
    rw [stationary_twoStateMarkov_eq]
    exact Nat.sInf_le (isTDMixingTime_twoStateMarkov (sq_nonneg _))
  have htau_real_le :
      (tdMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
        (isIrreducible_twoStateMarkov.isUnichain
          isStochasticMatrix_twoStateMarkov).stationary
        ((Real.log ((2 : ℝ) * (100000000 : ℝ)) /
          (covMinEig twoStateFeatures
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary *
            (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ))) ^ 2) : ℝ) ≤ 2 := by
    exact_mod_cast htau_le
  refine ⟨?_, ?_⟩
  · rw [stationary_twoStateMarkov_eq, tdOptimalParam_twoStateMarkov]
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [twoStateThetaStar] at hcoord
  · refine qfedTD_linear_speedup_of_irreducible_aperiodic (N := 2) (rbar := 1) (ζ := 2)
      (p := 1 / 2) (T := 100000000)
      (by decide) isNormalizedFeatures_twoStateFeatures hasFullColumnRank_twoStateFeatures
      twoStateMarkov isStochasticMatrix_twoStateMarkov isIrreducible_twoStateMarkov
      isAperiodic_twoStateMarkov twoStateReward_abs_le (by norm_num) (by norm_num) 0
      isUnbiasedQuantizer_bernoulliScaleQuantizer 0 (by norm_num) (by norm_num) (by decide) ?_
    rw [hω]
    have hmax : max 1 (2 : ℝ) = 2 := by norm_num
    rw [hmax]
    have hnum_le :
        2 * 6446 * (2 : ℝ) *
          (tdMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary
            ((Real.log ((2 : ℝ) * (100000000 : ℝ)) /
              (1 / 2 * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ))) ^ 2) : ℝ) *
          2 * Real.log ((2 : ℝ) * (100000000 : ℝ)) ≤ 2 * 6446 * 2 * 2 * 2 * 28 := by
      have hτ' :
          (tdMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary
            ((Real.log ((2 : ℝ) * (100000000 : ℝ)) /
              (1 / 2 * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ))) ^ 2) : ℝ) ≤ 2 := by
        simpa [hω] using htau_real_le
      have hprod :
          (tdMixingTime twoStateFeatures twoStateMarkov twoStateReward (1 / 2)
            (isIrreducible_twoStateMarkov.isUnichain
              isStochasticMatrix_twoStateMarkov).stationary
            ((Real.log ((2 : ℝ) * (100000000 : ℝ)) /
              (1 / 2 * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * (100000000 : ℝ))) ^ 2) : ℝ) *
            Real.log ((2 : ℝ) * (100000000 : ℝ)) ≤ 2 * 28 :=
        mul_le_mul hτ' hlog_le hlog_nn (by norm_num)
      linarith
    rw [div_le_iff₀ (by norm_num)]
    linarith

end Witnesses

end Papers.arxiv_2305_08104
