module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.LeaderFollower

/-!
# Joint `FTVA` Markov Chain, Stationary Distributions, and Conversion Loss Bounds

This module formalizes the joint real-and-virtual $N$-arm Markov chain under Algorithm 1
(`FTVA`), unconditional stationary distribution existence via Krylov–Bogoliubov
Cesàro compactness (including from any prescribed initial real state vector $\mathbf{s}_0$),
induced real stationary $N$-arm state-action distributions, LP-induced state marginals, and the
bad-arm conversion-loss inequality (`\eqref{eq:bound-by-disagreement-number}`) from Section 4 and
Appendices D–E of `arXiv:2306.00196v1`:

1. **Joint `FTVA` transition matrix and virtual marginal preservation**: `ftvaJointMatrix`,
   `sum_real_ftvaJointMatrix_eq`, `sum_virtual_ftvaJointMatrix_eq`,
   `isStochasticMatrix_ftvaJointMatrix`, `IsFTVAStationaryDist`, and
   `sum_real_vecMul_ftvaJointMatrix`.
2. **Unconditional stationary distribution existence**: `exists_isFTVAStationaryDist_of_realInit`,
   `exists_isFTVAStationaryDist`, and `exists_isFTVAStationaryDist_policyStationary`.
3. **Induced real stationary distribution and average reward**: `ftvaRealJointDist`,
   `ftvaAverageReward`, `nArmAverageReward_ftvaRealJointDist`, and
   `isNArmStationaryJointDist_ftvaRealJointDist`.
4. **Conversion loss bad-arm bound and LP-induced state marginals
   (`\eqref{eq:bound-by-disagreement-number}`)**:
   `singleArmRewardWithInit`, `expectedBadArms`,
   `singleArmRewardWithInit_sub_ftvaAverageReward_le`,
   `singleArmAverageReward_sub_ftvaAverageReward_le_badArms`,
   `inducedStateDist`, `isProbDist_inducedStateDist`, `isStationaryMeasure_inducedStateDist`,
   `sum_inducedStateDist_mul_inducedSingleArmPolicy_one`, and
   `singleArmRewardWithInit_inducedSingleArmPolicy`.

## Main declarations

* `Papers.arxiv_2306_00196.ftvaJointMatrix`,
  `Papers.arxiv_2306_00196.isStochasticMatrix_ftvaJointMatrix`,
  `Papers.arxiv_2306_00196.IsFTVAStationaryDist`,
  `Papers.arxiv_2306_00196.exists_isFTVAStationaryDist_of_realInit`,
  `Papers.arxiv_2306_00196.exists_isFTVAStationaryDist`,
  `Papers.arxiv_2306_00196.exists_isFTVAStationaryDist_policyStationary`
* `Papers.arxiv_2306_00196.ftvaRealJointDist`, `Papers.arxiv_2306_00196.ftvaAverageReward`,
  `Papers.arxiv_2306_00196.isNArmStationaryJointDist_ftvaRealJointDist`
* `Papers.arxiv_2306_00196.singleArmRewardWithInit`, `Papers.arxiv_2306_00196.expectedBadArms`,
  `Papers.arxiv_2306_00196.singleArmRewardWithInit_sub_ftvaAverageReward_le`,
  `Papers.arxiv_2306_00196.singleArmAverageReward_sub_ftvaAverageReward_le_badArms`
* `Papers.arxiv_2306_00196.inducedStateDist`,
  `Papers.arxiv_2306_00196.isProbDist_inducedStateDist`,
  `Papers.arxiv_2306_00196.isStationaryMeasure_inducedStateDist`,
  `Papers.arxiv_2306_00196.singleArmRewardWithInit_inducedSingleArmPolicy`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`: `\label{alg:main-alg}`.
* `DT-proof-neurips23f.tex`:
  `\label{lem:virtual-process-distributions}`, `\eqref{eq:bound-by-disagreement-number}`.
* `unichain-neurips23f.tex`: `\label{sec:relax-unichain}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Joint `FTVA` Markov Chain and Stationary Distributions -/

section FTVAJointMatrixDef
variable {S : Type*} [DecidableEq S]

/-- One-step transition matrix of the joint real-and-virtual state Markov chain
$(\mathbf{S}(t), \widehat{\mathbf{S}}(t))$ on `(Fin N → S) × (Fin N → S)` under `FTVA`. -/
def ftvaJointMatrix {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Matrix ((Fin N → S) × (Fin N → S)) ((Fin N → S) × (Fin N → S)) ℝ :=
  Matrix.of fun ssHat ssHat' ↦
    ∑ aHat : Fin N → Fin 2,
      virtualActionDist π ssHat.2 aHat *
        ftvaCoupledStateStep P ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat ssHat'.1 ssHat'.2

lemma ftvaJointMatrix_def {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ftvaJointMatrix P π sel =
      Matrix.of fun ssHat ssHat' ↦
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π ssHat.2 aHat *
            ftvaCoupledStateStep P ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
              ssHat'.1 ssHat'.2 := rfl

@[simp, grind =]
lemma ftvaJointMatrix_apply {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (ssHat ssHat' : (Fin N → S) × (Fin N → S)) :
    ftvaJointMatrix P π sel ssHat ssHat' =
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π ssHat.2 aHat *
          ftvaCoupledStateStep P ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
            ssHat'.1 ssHat'.2 := rfl
end FTVAJointMatrixDef

section FTVAJointMatrixMarginals
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Marginalizing `ftvaJointMatrix` over the real next state vector `s'` yields the $N$-fold
product single-arm policy transition probability
$\prod_{i=1}^N P^{\bar{\pi}}(\widehat{s}_i, \widehat{s}'_i)$. -/
theorem sum_real_ftvaJointMatrix_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat sHat' : Fin N → S) :
    ∑ s' : Fin N → S, ftvaJointMatrix P π sel (s, sHat) (s', sHat') =
      ∏ i : Fin N, mdpPolicyTransitionMatrix P π (sHat i) (sHat' i) := by
  simp_rw [ftvaJointMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_real_ftvaCoupledStateStep_eq hP, virtualActionDist_apply,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦ π (sHat i) a * P (sHat i) a (sHat' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mdpPolicyTransitionMatrix_apply]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Marginalizing `ftvaJointMatrix` over the virtual next state vector `sHat'` yields the
virtual-action-averaged product real transition probability. -/
theorem sum_virtual_ftvaJointMatrix_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat s' : Fin N → S) :
    ∑ sHat' : Fin N → S, ftvaJointMatrix P π sel (s, sHat) (s', sHat') =
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π sHat aHat * ∏ i : Fin N, P (s i) (sel s sHat aHat i) (s' i) := by
  simp_rw [ftvaJointMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_virtual_ftvaCoupledStateStep_eq hP]

/-- `ftvaJointMatrix P π sel` is row-stochastic whenever `P` is an MDP transition kernel and `π` is
a row-stochastic policy matrix. -/
theorem isStochasticMatrix_ftvaJointMatrix {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsStochasticMatrix (ftvaJointMatrix P π sel) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun ssHat ssHat' ↦ ?_, fun ⟨s, sHat⟩ ↦ ?_⟩
  · rw [ftvaJointMatrix_apply]
    refine Finset.sum_nonneg fun aHat _ ↦
      mul_nonneg ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat) ?_
    rw [ftvaCoupledStateStep_apply]
    exact Finset.prod_nonneg fun i _ ↦ coupledArmStep_nonneg hP _ _ _ _ _ _
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [sum_real_ftvaJointMatrix_eq hP]
    rw [← Fintype.prod_sum (fun i u ↦ mdpPolicyTransitionMatrix P π (sHat i) u)]
    have hrow (i : Fin N) : ∑ u : S, mdpPolicyTransitionMatrix P π (sHat i) u = 1 :=
      (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).row_sum (sHat i)
    simp_rw [hrow, Finset.prod_const_one]
end FTVAJointMatrixMarginals

section FTVAStationaryDist
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Predicate characterizing a stationary joint state distribution `μ` of `ftvaJointMatrix P π sel`
whose virtual state marginal is the product distribution `prodStateDist N ν`. -/
def IsFTVAStationaryDist {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (ν : S → ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : Prop :=
  IsProbDist μ ∧ IsStationaryMeasure (ftvaJointMatrix P π sel) μ ∧
    ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat

lemma isFTVAStationaryDist_def {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    IsFTVAStationaryDist P π ν sel μ =
      (IsProbDist μ ∧ IsStationaryMeasure (ftvaJointMatrix P π sel) μ ∧
        ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat) := rfl

@[simp, grind =]
lemma isFTVAStationaryDist_iff {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    IsFTVAStationaryDist P π ν sel μ ↔
      IsProbDist μ ∧ IsStationaryMeasure (ftvaJointMatrix P π sel) μ ∧
        ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat := Iff.rfl

lemma IsFTVAStationaryDist.isProbDist {N : ℕ} {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {ν : S → ℝ} {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    IsProbDist μ := hμ.1

lemma IsFTVAStationaryDist.isStationaryMeasure {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    IsStationaryMeasure (ftvaJointMatrix P π sel) μ := hμ.2.1

lemma IsFTVAStationaryDist.sum_real_eq_prodStateDist {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ)
    (sHat : Fin N → S) : (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat :=
  hμ.2.2 sHat

/-- One step of `ftvaJointMatrix P π sel` preserves the product virtual state marginal
`prodStateDist N ν` whenever `ν` is stationary for `mdpPolicyTransitionMatrix P π`. -/
theorem sum_real_vecMul_ftvaJointMatrix {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat)
    (sHat' : Fin N → S) :
    (∑ s' : Fin N → S, (μ ᵥ* ftvaJointMatrix P π sel) (s', sHat')) = prodStateDist N ν sHat' := by
  simp_rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  have h1 (ssHat : (Fin N → S) × (Fin N → S)) :
      ∑ s' : Fin N → S, μ ssHat * ftvaJointMatrix P π sel ssHat (s', sHat') =
        μ ssHat * ∏ i : Fin N, mdpPolicyTransitionMatrix P π (ssHat.2 i) (sHat' i) := by
    rw [← Finset.mul_sum, sum_real_ftvaJointMatrix_eq hP π sel ssHat.1 ssHat.2 sHat']
  simp_rw [h1]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hvirt, prodStateDist_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i u ↦ ν u * mdpPolicyTransitionMatrix P π u (sHat' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [Matrix.vecMul, dotProduct] using congrFun hstat (sHat' i)

private lemma isProbDist_vecMul_of_isStochasticMatrix {Ω : Type*} [Fintype Ω]
    {Q : Matrix Ω Ω ℝ} (hQ : IsStochasticMatrix Q) {p : Ω → ℝ} (hp : IsProbDist p) :
    IsProbDist (p ᵥ* Q) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hQ.nonneg x y), ?_⟩
  simp_rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one, hp.sum_eq_one]

private lemma isProbDist_apply_le_one {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) (ω : Ω) : p ω ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun x _ ↦ hp.nonneg x) (Finset.mem_univ ω)

private lemma exists_isFTVAStationaryDist_of_initProb {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀_prob : IsProbDist μ₀)
    (hμ₀_virt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsFTVAStationaryDist P π ν sel μ := by
  let Ω := (Fin N → S) × (Fin N → S)
  let Q : Matrix Ω Ω ℝ := ftvaJointMatrix P π sel
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_ftvaJointMatrix hP hπ sel
  have hiter (t : ℕ) :
      IsProbDist (μ₀ ᵥ* (Q ^ t)) ∧
        ∀ sHat : Fin N → S,
          (∑ s : Fin N → S, (μ₀ ᵥ* (Q ^ t)) (s, sHat)) = prodStateDist N ν sHat := by
    induction t with
    | zero =>
      simp only [pow_zero, Matrix.vecMul_one]
      exact ⟨hμ₀_prob, hμ₀_virt⟩
    | succ t ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact ⟨isProbDist_vecMul_of_isStochasticMatrix hQ ih.1,
        sum_real_vecMul_ftvaJointMatrix hP hstat sel ih.2⟩
  let barμ : ℕ → Ω → ℝ := fun n ω ↦
    (1 / ((n : ℝ) + 1)) * ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ t)) ω
  have hbar_nn (n : ℕ) (ω : Ω) : 0 ≤ barμ n ω :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hiter t).1.nonneg ω)
  have hbar_le_one (n : ℕ) (ω : Ω) : barμ n ω ≤ 1 := by
    dsimp only [barμ]
    rw [one_div_mul_eq_div]
    refine (div_le_one (by positivity)).mpr ?_
    calc ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ t)) ω
        ≤ ∑ _t ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ isProbDist_apply_le_one (hiter t).1 ω
      _ = (n : ℝ) + 1 := by simp
  have hbar_sum (n : ℕ) : ∑ ω : Ω, barμ n ω = 1 := by
    dsimp only [barμ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hiter _).1.sum_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    exact one_div_mul_cancel (by positivity)
  have hbar_virt (n : ℕ) (sHat : Fin N → S) :
      (∑ s : Fin N → S, barμ n (s, sHat)) = prodStateDist N ν sHat := by
    dsimp only [barμ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hiter _).2 sHat, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  have hbar_step (n : ℕ) (ω : Ω) :
      (barμ n ᵥ* Q) ω - barμ n ω =
        (1 / ((n : ℝ) + 1)) * ((μ₀ ᵥ* (Q ^ (n + 1))) ω - μ₀ ω) := by
    have hvec :
        (barμ n ᵥ* Q) ω =
          (1 / ((n : ℝ) + 1)) * ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ (t + 1))) ω := by
      rw [Matrix.vecMul, dotProduct]
      dsimp only [barμ]
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    rw [hvec]
    dsimp only [barμ]
    rw [← mul_sub]
    congr 1
    have h1 := Finset.sum_range_succ (fun t ↦ (μ₀ ᵥ* (Q ^ t)) ω) (n + 1)
    have h2 := Finset.sum_range_succ' (fun t ↦ (μ₀ ᵥ* (Q ^ t)) ω) (n + 1)
    simp only [pow_zero, Matrix.vecMul_one] at h2
    linarith
  let K : Set (Ω → ℝ) := Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨μ, hμ_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_compact.tendsto_subseq fun n ω _ ↦ ⟨hbar_nn n ω, hbar_le_one n ω⟩
  have hω_tendsto (ω : Ω) : Tendsto (fun k : ℕ ↦ barμ (φ k) ω) atTop (𝓝 (μ ω)) :=
    (tendsto_pi_nhds.mp hφ_tendsto) ω
  refine ⟨μ, isProbDist_iff.mpr ⟨fun ω ↦ (hμ_mem ω trivial).1, ?_⟩, ?_, fun sHat ↦ ?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun ω _ ↦ hω_tendsto ω)
      (tendsto_const_nhds.congr fun k ↦ (hbar_sum (φ k)).symm)
  · rw [isStationaryMeasure_iff]
    ext ω
    have hQ_tendsto :
        Tendsto (fun k : ℕ ↦ (barμ (φ k) ᵥ* Q) ω - barμ (φ k) ω)
          atTop (𝓝 ((μ ᵥ* Q) ω - μ ω)) :=
      (tendsto_finsetSum Finset.univ fun x _ ↦
        (hω_tendsto x).mul tendsto_const_nhds).sub (hω_tendsto ω)
    have hdiff_zero :
        Tendsto (fun k : ℕ ↦ (barμ (φ k) ᵥ* Q) ω - barμ (φ k) ω) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [hbar_step (φ k) ω, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1))]
      have hbd : |(μ₀ ᵥ* (Q ^ (φ k + 1))) ω - μ₀ ω| ≤ 1 := by
        rw [abs_sub_le_iff]
        constructor <;> linarith [(hiter (φ k + 1)).1.nonneg ω,
          isProbDist_apply_le_one (hiter (φ k + 1)).1 ω, hμ₀_prob.nonneg ω,
          isProbDist_apply_le_one hμ₀_prob ω]
      simpa using mul_le_mul_of_nonneg_left hbd (by positivity)
    exact sub_eq_zero.mp (tendsto_nhds_unique hQ_tendsto hdiff_zero)
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun s _ ↦ hω_tendsto (s, sHat))
      (tendsto_const_nhds.congr fun k ↦ (hbar_virt (φ k) sHat).symm)

/-- Starting from any prescribed deterministic initial real state vector `s₀ : Fin N → S` and
independent stationary virtual state initialization `prodStateDist N ν`, there exists a Cesàro
limit stationary joint distribution `μ` satisfying `IsFTVAStationaryDist P π ν sel μ`. -/
theorem exists_isFTVAStationaryDist_of_realInit {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hν : IsProbDist ν)
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s₀ : Fin N → S) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsFTVAStationaryDist P π ν sel μ := by
  let μ₀ : (Fin N → S) × (Fin N → S) → ℝ := fun ssHat ↦
    (if ssHat.1 = s₀ then 1 else 0) * prodStateDist N ν ssHat.2
  have hprod_prob : IsProbDist (prodStateDist N ν) := isProbDist_prodStateDist hν
  have hμ₀_prob : IsProbDist μ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun ssHat ↦ mul_nonneg (by split_ifs <;> norm_num) (hprod_prob.nonneg ssHat.2), ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
    · simp only [μ₀, ↓reduceIte, one_mul]
      exact hprod_prob.sum_eq_one
    · intro s _ hs; simp [μ₀, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  have hμ₀_virt (sHat : Fin N → S) : (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat := by
    rw [Finset.sum_eq_single s₀]
    · simp only [μ₀, ↓reduceIte, one_mul]
    · intro s _ hs; simp [μ₀, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  exact exists_isFTVAStationaryDist_of_initProb hP hπ hstat sel hμ₀_prob hμ₀_virt

/-- Unconditional existence of a stationary joint `FTVA` distribution: for any finite-state MDP
transition kernel `P`, stochastic policy `π`, and stationary probability distribution `ν` of
`mdpPolicyTransitionMatrix P π`, there exists a stationary joint distribution `μ` of
`ftvaJointMatrix P π sel` with virtual marginal `prodStateDist N ν`. -/
theorem exists_isFTVAStationaryDist {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hν : IsProbDist ν)
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsFTVAStationaryDist P π ν sel μ := by
  let μ₀ : (Fin N → S) × (Fin N → S) → ℝ := fun ssHat ↦
    prodStateDist N ν ssHat.1 * prodStateDist N ν ssHat.2
  have hprod_prob : IsProbDist (prodStateDist N ν) := isProbDist_prodStateDist hν
  have hμ₀_prob : IsProbDist μ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun ssHat ↦ mul_nonneg (hprod_prob.nonneg ssHat.1) (hprod_prob.nonneg ssHat.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [μ₀, ← Finset.mul_sum, hprod_prob.sum_eq_one, mul_one]
    exact hprod_prob.sum_eq_one
  have hμ₀_virt (sHat : Fin N → S) : (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat := by
    simp_rw [μ₀, ← Finset.sum_mul, hprod_prob.sum_eq_one, one_mul]
  exact exists_isFTVAStationaryDist_of_initProb hP hπ hstat sel hμ₀_prob hμ₀_virt

/-- For any unichain single-armed policy `π`, `IsFTVAStationaryDist P π (policyStationary hPπ) sel`
is unconditionally inhabited. -/
theorem exists_isFTVAStationaryDist_policyStationary {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVAStationaryDist P π (policyStationary hPπ) sel μ :=
  exists_isFTVAStationaryDist hP hπ (isProbDist_policyStationary hPπ)
    (isStationaryMeasure_policyStationary hPπ) sel
end FTVAStationaryDist

/-! ### Part 2: Induced Real Stationary Joint Distribution and Average Reward -/

section FTVARealJointDistDefs
variable {S : Type*} [Fintype S]

/-- Induced stationary joint distribution of real states and real actions
$(\mathbf{S}(\infty), \mathbf{A}(\infty))$ on `(Fin N → S) × (Fin N → Fin 2)` under `FTVA(π)` with
joint real-and-virtual state distribution `μ`. -/
def ftvaRealJointDist {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (sa : (Fin N → S) × (Fin N → Fin 2)) : ℝ :=
  ∑ sHat : Fin N → S,
    μ (sa.1, sHat) *
      ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2, virtualActionDist π sHat aHat

lemma ftvaRealJointDist_def {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ftvaRealJointDist π sel μ =
      fun sa ↦
        ∑ sHat : Fin N → S,
          μ (sa.1, sHat) *
            ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
              virtualActionDist π sHat aHat := rfl

@[simp, grind =]
lemma ftvaRealJointDist_apply {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (sa : (Fin N → S) × (Fin N → Fin 2)) :
    ftvaRealJointDist π sel μ sa =
      ∑ sHat : Fin N → S,
        μ (sa.1, sHat) *
          ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
            virtualActionDist π sHat aHat := rfl

/-- Expectation of any test function `F : (Fin N → S) × (Fin N → Fin 2) → ℝ` under
`ftvaRealJointDist π sel μ`. -/
theorem sum_ftvaRealJointDist_mul {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (F : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    ∑ x : (Fin N → S) × (Fin N → Fin 2), ftvaRealJointDist π sel μ x * F x =
      ∑ ssHat : (Fin N → S) × (Fin N → S),
        μ ssHat *
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π ssHat.2 aHat * F (ssHat.1, sel ssHat.1 ssHat.2 aHat) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [ftvaRealJointDist_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  simp

/-- Long-run average reward per arm $V_N^{\mathrm{FTVA}(\bar{\pi})}$ under joint real-and-virtual
state distribution `μ`. -/
noncomputable def ftvaAverageReward {N : ℕ} (r : S → Fin 2 → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ ssHat : (Fin N → S) × (Fin N → S),
      μ ssHat *
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π ssHat.2 aHat *
            ∑ i : Fin N, r (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)

lemma ftvaAverageReward_def {N : ℕ} (r : S → Fin 2 → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ftvaAverageReward r π sel μ =
      (1 / (N : ℝ)) *
        ∑ ssHat : (Fin N → S) × (Fin N → S),
          μ ssHat *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π ssHat.2 aHat *
                ∑ i : Fin N, r (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) := rfl

/-- `nArmAverageReward N r` evaluated at the induced real state-action distribution
`ftvaRealJointDist π sel μ` coincides with `ftvaAverageReward r π sel μ`. -/
theorem nArmAverageReward_ftvaRealJointDist {N : ℕ} (r : S → Fin 2 → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    nArmAverageReward N r (ftvaRealJointDist π sel μ) = ftvaAverageReward r π sel μ := by
  rw [nArmAverageReward_def, ftvaAverageReward_def,
    sum_ftvaRealJointDist_mul π sel μ (fun x ↦ ∑ i : Fin N, r (x.1 i) (x.2 i))]
end FTVARealJointDistDefs

section FTVARealJointDistStationary
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For any stationary `FTVA` distribution `μ` and budget-feasible action selector `sel`, the
induced real state-action distribution `ftvaRealJointDist π sel μ` satisfies
`IsNArmStationaryJointDist N P B`. -/
theorem isNArmStationaryJointDist_ftvaRealJointDist {N B : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    IsNArmStationaryJointDist N P B (ftvaRealJointDist π sel μ) := by
  rw [isNArmStationaryJointDist_iff]
  refine ⟨fun sa ↦ ?_, ?_, fun sa hpos ↦ ?_, fun i u ↦ ?_⟩
  · rw [ftvaRealJointDist_apply]
    exact Finset.sum_nonneg fun sHat _ ↦
      mul_nonneg (hμ.isProbDist.nonneg (sa.1, sHat))
        (Finset.sum_nonneg fun aHat _ ↦ (isProbDist_virtualActionDist hπ sHat).nonneg aHat)
  · have htot := sum_ftvaRealJointDist_mul π sel μ (fun _ ↦ 1)
    simp_rw [mul_one, (isProbDist_virtualActionDist hπ _).sum_eq_one, mul_one,
      hμ.isProbDist.sum_eq_one] at htot
    exact htot
  · rw [ftvaRealJointDist_apply] at hpos
    by_contra hne
    have h0 :
        ∑ sHat : Fin N → S,
            μ (sa.1, sHat) *
              ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
                virtualActionDist π sHat aHat = 0 := by
      refine Finset.sum_eq_zero fun sHat _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun aHat haHat ↦ ?_)
      have hbud := (hsel sa.1 sHat aHat).1
      rw [(Finset.mem_filter.mp haHat).2] at hbud
      exact (hne hbud).elim
    linarith
  · have hLHS :
        ∑ s' : S, ∑ a : Fin 2,
            armMarginal (ftvaRealJointDist π sel μ) i (s', a) * P s' a u =
          ∑ ssHat : (Fin N → S) × (Fin N → S),
            μ ssHat *
              ∑ aHat : Fin N → Fin 2,
                virtualActionDist π ssHat.2 aHat *
                  P (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) u := by
      calc ∑ s' : S, ∑ a : Fin 2,
              armMarginal (ftvaRealJointDist π sel μ) i (s', a) * P s' a u
          = ∑ s' : S, ∑ a : Fin 2,
              P s' a u * armMarginal (ftvaRealJointDist π sel μ) i (s', a) :=
            Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              ftvaRealJointDist π sel μ x * P (x.1 i) (x.2 i) u :=
            sum_mul_armMarginal (ftvaRealJointDist π sel μ) (fun s' a ↦ P s' a u) i
        _ = _ := sum_ftvaRealJointDist_mul π sel μ (fun x ↦ P (x.1 i) (x.2 i) u)
    have hRHS :
        ∑ a : Fin 2, armMarginal (ftvaRealJointDist π sel μ) i (u, a) =
          ∑ ssHat : (Fin N → S) × (Fin N → S),
            μ ssHat * (if ssHat.1 i = u then 1 else 0) := by
      calc ∑ a : Fin 2, armMarginal (ftvaRealJointDist π sel μ) i (u, a)
          = ∑ a : Fin 2, ∑ x : (Fin N → S) × (Fin N → Fin 2),
              ftvaRealJointDist π sel μ x * (if x.1 i = u ∧ x.2 i = a then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [armMarginal_apply, Finset.sum_filter]
            exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              ftvaRealJointDist π sel μ x * (if x.1 i = u then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.mul_sum]
            by_cases hx : x.1 i = u <;> simp [hx]
        _ = _ := by
            rw [sum_ftvaRealJointDist_mul π sel μ (fun x ↦ if x.1 i = u then 1 else 0)]
            refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
            congr 1
            change (∑ aHat : Fin N → Fin 2,
                virtualActionDist π ssHat.2 aHat * (if ssHat.1 i = u then 1 else 0)) =
              if ssHat.1 i = u then 1 else 0
            rw [← Finset.sum_mul, (isProbDist_virtualActionDist hπ ssHat.2).sum_eq_one, one_mul]
    rw [hLHS, hRHS]
    conv_rhs => rw [← hμ.isStationaryMeasure]
    simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨s, sHat⟩ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    have hstep (s' : Fin N → S) :
        ∑ sHat' : Fin N → S,
            ftvaJointMatrix P π sel (s, sHat) (s', sHat') * (if s' i = u then 1 else 0) =
          (∑ sHat' : Fin N → S, ftvaJointMatrix P π sel (s, sHat) (s', sHat')) *
            (if s' i = u then 1 else 0) :=
      (Finset.sum_mul _ _ _).symm
    simp_rw [hstep, sum_virtual_ftvaJointMatrix_eq hP, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    let g : Fin N → S → ℝ := fun k v ↦
      P (s k) (sel s sHat aHat k) v * (if k = i then (if v = u then 1 else 0) else 1)
    have hprod_g (s' : Fin N → S) :
        (∏ k : Fin N, P (s k) (sel s sHat aHat k) (s' k)) *
            (if s' i = u then 1 else 0) =
          ∏ k : Fin N, g k (s' k) := by
      dsimp only [g]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    simp_rw [hprod_g]
    rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
    · simp [g]
    · intro k _ hki; simp [g, hki, hP.sum_eq_one]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
end FTVARealJointDistStationary

/-! ### Part 3: Conversion Loss Disagreement Bound and LP-Induced State Marginals -/

section VirtualRewardAndSingleArmInit
variable {S : Type*} [Fintype S]

/-- Single-armed average reward $V_1^{\bar{\pi}, \nu} = \sum_{s \in \mathbb{S}} \nu(s)
\sum_{a \in \{0, 1\}} \bar{\pi}(a \mid s) r(s, a)$ under policy `π` and stationary state
distribution `ν`. -/
def singleArmRewardWithInit (r : S → Fin 2 → ℝ) (π : Matrix S (Fin 2) ℝ) (ν : S → ℝ) : ℝ :=
  ∑ s : S, ν s * ∑ a : Fin 2, π s a * r s a

lemma singleArmRewardWithInit_def (r : S → Fin 2 → ℝ) (π : Matrix S (Fin 2) ℝ) (ν : S → ℝ) :
    singleArmRewardWithInit r π ν = ∑ s : S, ν s * ∑ a : Fin 2, π s a * r s a := rfl

private lemma sum_prodStateDist_virtualActionDist_coord {N : ℕ} {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (f : S → Fin 2 → ℝ) (i : Fin N) :
    ∑ sHat : Fin N → S,
        prodStateDist N ν sHat *
          ∑ aHat : Fin N → Fin 2, virtualActionDist π sHat aHat * f (sHat i) (aHat i) =
      ∑ s : S, ν s * ∑ a : Fin 2, π s a * f s a := by
  let g : Fin N → S → Fin 2 → ℝ := fun k s a ↦
    (ν s * π s a) * (if k = i then f s a else 1)
  have hrew :
      ∑ sHat : Fin N → S,
          prodStateDist N ν sHat *
            ∑ aHat : Fin N → Fin 2, virtualActionDist π sHat aHat * f (sHat i) (aHat i) =
        ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2, ∏ k : Fin N, g k (sHat k) (aHat k) := by
    refine Finset.sum_congr rfl fun sHat _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    dsimp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [prodStateDist_apply, virtualActionDist_apply, Finset.prod_mul_distrib, mul_assoc]
  rw [hrew]
  have h1 (sHat : Fin N → S) :
      ∑ aHat : Fin N → Fin 2, ∏ k : Fin N, g k (sHat k) (aHat k) =
        ∏ k : Fin N, ∑ a : Fin 2, g k (sHat k) a :=
    (Fintype.prod_sum (fun k a ↦ g k (sHat k) a)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun k s ↦ ∑ a : Fin 2, g k s a)]
  rw [Finset.prod_eq_single i]
  · simp only [g, ↓reduceIte, mul_assoc]
    simp_rw [← Finset.mul_sum]
  · intro k _ hki
    simp only [g, hki, ↓reduceIte, mul_one]
    simp_rw [← Finset.mul_sum, hπ.row_sum, mul_one, hν.sum_eq_one]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Under any joint distribution `μ` with virtual state marginal `prodStateDist N ν`, the expected
average virtual reward equals `singleArmRewardWithInit r π ν`. -/
theorem sum_virtual_reward_eq_singleArmRewardWithInit {N : ℕ} (hN : 0 < N) (r : S → Fin 2 → ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat) :
    (1 / (N : ℝ)) *
        ∑ ssHat : (Fin N → S) × (Fin N → S),
          μ ssHat *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π ssHat.2 aHat * ∑ i : Fin N, r (ssHat.2 i) (aHat i) =
      singleArmRewardWithInit r π ν := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum :
      ∑ ssHat : (Fin N → S) × (Fin N → S),
          μ ssHat *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π ssHat.2 aHat * ∑ i : Fin N, r (ssHat.2 i) (aHat i) =
        (N : ℝ) * singleArmRewardWithInit r π ν := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hvirt, Finset.mul_sum]
    have hcomm :
        ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2, ∑ i : Fin N,
            prodStateDist N ν sHat * (virtualActionDist π sHat aHat * r (sHat i) (aHat i)) =
          ∑ i : Fin N, ∑ sHat : Fin N → S,
            prodStateDist N ν sHat *
              ∑ aHat : Fin N → Fin 2, virtualActionDist π sHat aHat * r (sHat i) (aHat i) := by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hcomm]
    simp_rw [sum_prodStateDist_virtualActionDist_coord hν hπ r, ← singleArmRewardWithInit_def,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
end VirtualRewardAndSingleArmInit

section ConversionLossDisagreementBound
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `singleArmAverageReward r hPπ` equals `singleArmRewardWithInit r π (policyStationary hPπ)`. -/
theorem singleArmAverageReward_eq_singleArmRewardWithInit (r : S → Fin 2 → ℝ)
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    singleArmAverageReward r hPπ = singleArmRewardWithInit r π (policyStationary hPπ) :=
  singleArmAverageReward_eq_sum_stationary r hPπ

/-- Expected number of bad arms
$\mathbb{E}[\sum_{i=1}^N \mathbf{1}\{(\widehat{S}_i(\infty), \widehat{A}_i(\infty)) \neq
(S_i(\infty), A_i(\infty))\}]$ in steady state under joint real-and-virtual state distribution
`μ`. -/
def expectedBadArms {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ ssHat : (Fin N → S) × (Fin N → S),
    μ ssHat *
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π ssHat.2 aHat *
          (((Finset.univ.filter fun i : Fin N ↦
            (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)).card : ℕ) : ℝ)

lemma expectedBadArms_def {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    expectedBadArms π sel μ =
      ∑ ssHat : (Fin N → S) × (Fin N → S),
        μ ssHat *
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π ssHat.2 aHat *
              (((Finset.univ.filter fun i : Fin N ↦
                (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)).card : ℕ) : ℝ) :=
  rfl

/-- `expectedBadArms π sel μ` is nonnegative whenever `μ` is a probability distribution and `π` is
row-stochastic. -/
theorem expectedBadArms_nonneg {N : ℕ} {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ expectedBadArms π sel μ := by
  rw [expectedBadArms_def]
  refine Finset.sum_nonneg fun ssHat _ ↦ mul_nonneg (hμ.nonneg ssHat) ?_
  exact Finset.sum_nonneg fun aHat _ ↦
    mul_nonneg ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat) (Nat.cast_nonneg _)

/-- Conversion loss bound in terms of bad arms (general stationary distribution `ν` form): the
conversion loss between `singleArmRewardWithInit r π ν` and `ftvaAverageReward r π sel μ` is at
most `(2 * maxAbsReward r / N) * expectedBadArms π sel μ`. -/
theorem singleArmRewardWithInit_sub_ftvaAverageReward_le {N : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {ν : S → ℝ} (hν : IsProbDist ν)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ ≤
      (2 * maxAbsReward r / (N : ℝ)) * expectedBadArms π sel μ := by
  rw [← sum_virtual_reward_eq_singleArmRewardWithInit hN r hν hπ hμ.sum_real_eq_prodStateDist,
    ftvaAverageReward_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hrew :
      (2 * maxAbsReward r / (N : ℝ)) * expectedBadArms π sel μ =
        (1 / (N : ℝ)) *
          ∑ ssHat : (Fin N → S) × (Fin N → S),
            μ ssHat *
              ∑ aHat : Fin N → Fin 2,
                virtualActionDist π ssHat.2 aHat *
                  (2 * maxAbsReward r *
                    (((Finset.univ.filter fun i : Fin N ↦
                      (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠
                        (ssHat.2 i, aHat i)).card : ℕ) : ℝ)) := by
    rw [expectedBadArms_def, div_eq_mul_one_div, mul_comm (2 * maxAbsReward r) (1 / (N : ℝ)),
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
    rw [← mul_assoc, mul_comm (2 * maxAbsReward r) (μ ssHat), mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun aHat _ ↦ by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ssHat _ ↦ ?_) (by positivity)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun aHat _ ↦ ?_)
    (hμ.isProbDist.nonneg ssHat)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_
    ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat)
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hbad : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) = (ssHat.2 i, aHat i)
  · simp only [ne_eq, hbad, not_true_eq_false, ↓reduceIte, Nat.cast_zero, mul_zero]
    obtain ⟨hs, ha⟩ := Prod.ext_iff.mp hbad
    dsimp only at hs ha
    rw [hs, ha, sub_self]
  · simp only [ne_eq, hbad, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
    exact reward_sub_le_two_mul_maxAbsReward r (ssHat.2 i) (aHat i)
      (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)

/-- Conversion loss bound in terms of bad arms (unichain form): for any unichain single-armed
policy `π`, the conversion loss $V_1^{\bar{\pi}} - V_N^{\mathrm{FTVA}(\bar{\pi})}$ is at most
$\frac{2 r_{\max}}{N} \mathbb{E}[\text{\# bad arms}]$. -/
theorem singleArmAverageReward_sub_ftvaAverageReward_le_badArms
    {N : ℕ} (hN : 0 < N) (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVAStationaryDist P π (policyStationary hPπ) sel μ) :
    singleArmAverageReward r hPπ - ftvaAverageReward r π sel μ ≤
      (2 * maxAbsReward r / (N : ℝ)) * expectedBadArms π sel μ := by
  rw [singleArmAverageReward_eq_singleArmRewardWithInit]
  exact singleArmRewardWithInit_sub_ftvaAverageReward_le hN r hπ
    (isProbDist_policyStationary hPπ) sel hμ
end ConversionLossDisagreementBound

section InducedStateDistDef
variable {S : Type*}

/-- State marginal distribution $\mu^*(s) = y(s, 0) + y(s, 1)$ induced by a state-action occupancy
vector `y : S × Fin 2 → ℝ`. -/
def inducedStateDist (y : S × Fin 2 → ℝ) (s : S) : ℝ :=
  y (s, 0) + y (s, 1)

lemma inducedStateDist_def (y : S × Fin 2 → ℝ) :
    inducedStateDist y = fun s ↦ y (s, 0) + y (s, 1) := rfl

@[simp, grind =]
lemma inducedStateDist_apply (y : S × Fin 2 → ℝ) (s : S) :
    inducedStateDist y s = y (s, 0) + y (s, 1) := rfl
end InducedStateDistDef

section InducedStateDistProperties
variable {S : Type*} [Fintype S]

/-- For any feasible single-arm LP occupancy vector `y`, `inducedStateDist y` is a probability
distribution on `S`. -/
theorem isProbDist_inducedStateDist {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) : IsProbDist (inducedStateDist y) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ add_nonneg (hy.nonneg (s, 0)) (hy.nonneg (s, 1)), ?_⟩
  have hsum := hy.sum_eq_one
  rw [Fintype.sum_prod_type] at hsum
  simpa only [inducedStateDist_apply, Fin.sum_univ_two] using hsum

/-- For any feasible single-arm LP occupancy vector `y`, `inducedStateDist y` is stationary for
`mdpPolicyTransitionMatrix P (inducedSingleArmPolicy y)` without requiring `IsUnichainMDP P`. -/
theorem isStationaryMeasure_inducedStateDist {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P (inducedSingleArmPolicy y))
      (inducedStateDist y) := by
  rw [isStationaryMeasure_iff]
  ext s
  rw [Matrix.vecMul, dotProduct]
  calc ∑ s' : S, inducedStateDist y s' *
        mdpPolicyTransitionMatrix P (inducedSingleArmPolicy y) s' s
      = ∑ s' : S, ∑ a : Fin 2,
          (inducedStateDist y s' * inducedSingleArmPolicy y s' a) * P s' a s := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s := by
        refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [inducedStateDist_apply, sum_action_mul_inducedSingleArmPolicy hy.nonneg s' a]
    _ = ∑ a : Fin 2, y (s, a) := hy.flow_balance s
    _ = inducedStateDist y s := by rw [Fin.sum_univ_two, inducedStateDist_apply]

/-- For any feasible single-arm LP occupancy vector `y`, the active-action rate under
`inducedStateDist y` and `inducedSingleArmPolicy y` equals `α`. -/
theorem sum_inducedStateDist_mul_inducedSingleArmPolicy_one {P : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hy : IsSingleArmLPFeasible P α y) :
    ∑ s : S, inducedStateDist y s * inducedSingleArmPolicy y s 1 = α := by
  simp_rw [inducedStateDist_apply, sum_action_mul_inducedSingleArmPolicy hy.nonneg, hy.budget]

/-- For any feasible single-arm LP occupancy vector `y`,
`singleArmRewardWithInit r (inducedSingleArmPolicy y) (inducedStateDist y)` equals the LP objective
`singleArmLPObj r y`. -/
theorem singleArmRewardWithInit_inducedSingleArmPolicy (r : S → Fin 2 → ℝ)
    {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) :
    singleArmRewardWithInit r (inducedSingleArmPolicy y) (inducedStateDist y) =
      singleArmLPObj r y := by
  rw [singleArmRewardWithInit_def, singleArmLPObj_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, inducedStateDist_apply, sum_action_mul_inducedSingleArmPolicy hy.nonneg s a,
    mul_comm]
end InducedStateDistProperties

end Papers.arxiv_2306_00196
