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

public import Papers.arxiv_2306_00196.HeterogeneousRelaxation
public import Papers.arxiv_2306_00196.DiscreteOptimality

/-!
# Heterogeneous Disagreement Periods, Survival Domination, and Little's Law

This module formalizes the heterogeneous joint state-action Markov chain under `FTVA({π_k})`,
sample-path disagreement-period survival, survival domination against the type-specific
leader-and-follower chains, and stationary Little's Law for disagreement periods in Appendix H.2
(`\eqref{eq:disagree-littles-law-het}`) of `arXiv:2306.00196v1`:

1. **Joint state-action Markov chain**: `hetFTVAStateActionDist`,
   `isProbDist_hetFTVAStateActionDist`, `hetFTVAStateActionMatrix`,
   `isStochasticMatrix_hetFTVAStateActionMatrix`, `isStationaryMeasure_hetFTVAStateActionDist`,
   `hetFTVAStateActionMeasure`, `hetFTVAStateActionKernel`, and
   `isMarkovKernel_hetFTVAStateActionKernel`.
2. **Disagreement survival, excursion work, and average period length**: `hetArmDisagreeSurv`,
   `hetMarkovChainLaw_coe_succ_le_disagreePeriodEnd_eq`, `hetExpectedBadArms`,
   `hetTotalDisagreePeriodWork`, `hetAvgDisagreePeriodLen`, and
   `sum_hetFTVAStateActionDist_disagree_eq_hetAvgDisagreeRate`.
3. **Survival domination and heterogeneous Little's Law**: `hetMaxMeanSyncTime`,
   `hetArmDisagreeSurv_le_lfSyncSurv`, `summable_hetArmDisagreeSurv`,
   `tsum_hetArmDisagreeSurv_le_maxMeanSyncTime`, `tsum_hetArmDisagreeSurv_le_hetMaxMeanSyncTime`,
   `hetTotalDisagreePeriodWork_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime`,
   `hetAvgDisagreePeriodLen_le_hetMaxMeanSyncTime`,
   `hetTotalDisagreePeriodWork_eq_hetExpectedBadArms`,
   and `hetExpectedBadArms_eq_hetAvgDisagreeRate_mul_hetAvgDisagreePeriodLen`.

## Source correspondence

* `heterogeneous-proof-neurips23f.tex`: Appendix H.2
  (`\eqref{eq:disagree-littles-law-het}` and disagreement-period length bound).
* `DT-proof-neurips23f.tex`:
  Definition 1, `\label{lem:disagree-period-length}`.

## Formalization notes

See `Papers/arxiv_2306_00196/README.md` (`## Formalization Notes`) regarding joint state-action
synchronization time (`HasFiniteSyncTime`) in Assumption 1.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Heterogeneous Joint State-Action Markov Chain and Survival Work -/

section HetStateActionChain

private def hetStateActionEquiv (N : ℕ) (S : Type*) :
    FTVAStateAction N S ≃ (Fin N → S) × (Fin N → Fin 2) × (Fin N → S) × (Fin N → Fin 2) where
  toFun z := (fun j ↦ (z j).1, fun j ↦ (z j).2.1, fun j ↦ (z j).2.2.1, fun j ↦ (z j).2.2.2)
  invFun w j := (w.1 j, w.2.1 j, w.2.2.1 j, w.2.2.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

section HetDistDefs
variable {S : Type*}

/-- Stationary joint state-action distribution on `FTVAStateAction N S` under `FTVA({π_k})`. -/
def hetFTVAStateActionDist {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (z : FTVAStateAction N S) : ℝ :=
  μ (fun j ↦ (z j).1, fun j ↦ (z j).2.2.1) *
    hetVirtualActionDist π armType (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) *
    (if (fun j ↦ (z j).2.1) =
        sel (fun j ↦ (z j).1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) then 1 else 0)

lemma hetFTVAStateActionDist_def {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetFTVAStateActionDist π armType sel μ = fun z ↦
      μ (fun j ↦ (z j).1, fun j ↦ (z j).2.2.1) *
        hetVirtualActionDist π armType (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) *
        (if (fun j ↦ (z j).2.1) =
            sel (fun j ↦ (z j).1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          then 1 else 0) := rfl

@[simp, grind =]
lemma hetFTVAStateActionDist_apply {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (z : FTVAStateAction N S) :
    hetFTVAStateActionDist π armType sel μ z =
      μ (fun j ↦ (z j).1, fun j ↦ (z j).2.2.1) *
        hetVirtualActionDist π armType (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) *
        (if (fun j ↦ (z j).2.1) =
            sel (fun j ↦ (z j).1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          then 1 else 0) := rfl

/-- Summation identity integrating against `hetFTVAStateActionDist π armType sel μ`. -/
theorem sum_hetFTVAStateActionDist_mul [Fintype S] {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (G : FTVAStateAction N S → ℝ) :
    ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z * G z =
      ∑ s : Fin N → S, ∑ sHat : Fin N → S, μ (s, sHat) * ∑ aHat : Fin N → Fin 2,
          hetVirtualActionDist π armType sHat aHat *
            G (fun j ↦ (s j, sel s sHat aHat j, sHat j, aHat j)) := by
  rw [← (hetStateActionEquiv N S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_; rw [Finset.sum_eq_single (sel s sHat aHat)]
  · simp [hetStateActionEquiv, mul_assoc]
  · intro a _ ha; have hne : (fun j ↦ a j) ≠ sel s sHat aHat := ha; simp [hetStateActionEquiv, hne]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- `hetFTVAStateActionDist π armType sel μ` is a probability distribution when `μ` and each `π k`
are valid. -/
theorem isProbDist_hetFTVAStateActionDist [Fintype S] {N K : ℕ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (hetFTVAStateActionDist π armType sel μ) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ mul_nonneg (mul_nonneg (hμ.nonneg _)
    ((isProbDist_hetVirtualActionDist hπ armType _).nonneg _)) (by split_ifs <;> norm_num), ?_⟩
  have h1 := sum_hetFTVAStateActionDist_mul π armType sel μ (fun _ ↦ 1)
  simp_rw [mul_one, (isProbDist_hetVirtualActionDist hπ armType _).sum_eq_one, mul_one] at h1
  rw [h1, ← Fintype.sum_prod_type, hμ.sum_eq_one]
end HetDistDefs

section HetExpectedBadArmsDef
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Expected number of bad arms
$\mathbb{E}[\sum_{i=1}^N \mathbf{1}\{(\widehat{S}_i(\infty), \widehat{A}_i(\infty)) \neq
(S_i(\infty), A_i(\infty))\}]$ in steady state (`\eqref{eq:bound-by-disagreement-number-het}`). -/
def hetExpectedBadArms {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
    ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
      (((Finset.univ.filter fun i : Fin N ↦
        (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)).card : ℕ) : ℝ)

lemma hetExpectedBadArms_def {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetExpectedBadArms π armType sel μ =
      ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
          (((Finset.univ.filter fun i : Fin N ↦
            (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)).card : ℕ) : ℝ) := rfl

/-- `hetExpectedBadArms π armType sel μ` is nonnegative whenever `μ` is a probability
distribution and each `π k` is row-stochastic. -/
theorem hetExpectedBadArms_nonneg {N K : ℕ} {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ hetExpectedBadArms π armType sel μ := by
  rw [hetExpectedBadArms_def]
  exact Finset.sum_nonneg fun ssHat _ ↦ mul_nonneg (hμ.nonneg ssHat)
    (Finset.sum_nonneg fun aHat _ ↦ mul_nonneg
      ((isProbDist_hetVirtualActionDist hπ armType ssHat.2).nonneg aHat) (Nat.cast_nonneg _))
end HetExpectedBadArmsDef

section HetMatrixAndSurv
variable {S : Type*} [DecidableEq S]

/-- One-step transition matrix of the joint $N$-arm state-action chain under `FTVA({π_k})`. -/
def hetFTVAStateActionMatrix {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Matrix (FTVAStateAction N S) (FTVAStateAction N S) ℝ :=
  Matrix.of fun z z' ↦
    hetFTVACoupledStateStep P armType (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
        (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) *
      hetVirtualActionDist π armType (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) *
      (if (fun j ↦ (z' j).2.1) =
          sel (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) then 1 else 0)

lemma hetFTVAStateActionMatrix_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    hetFTVAStateActionMatrix P π armType sel = Matrix.of fun z z' ↦
      hetFTVACoupledStateStep P armType (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
          (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) *
        hetVirtualActionDist π armType (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) *
        (if (fun j ↦ (z' j).2.1) =
            sel (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2)
          then 1 else 0) := rfl

@[simp, grind =]
lemma hetFTVAStateActionMatrix_apply {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (z z' : FTVAStateAction N S) : hetFTVAStateActionMatrix P π armType sel z z' =
      hetFTVACoupledStateStep P armType (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
          (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) *
        hetVirtualActionDist π armType (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) *
        (if (fun j ↦ (z' j).2.1) =
            sel (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2)
          then 1 else 0) := rfl

section HetFintypeProps
variable [Fintype S]

/-- Summation identity for `hetFTVAStateActionMatrix P π armType sel z`. -/
theorem sum_hetFTVAStateActionMatrix_mul {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (z : FTVAStateAction N S) (G : FTVAStateAction N S → ℝ) :
    ∑ z' : FTVAStateAction N S, hetFTVAStateActionMatrix P π armType sel z z' * G z' =
      ∑ s' : Fin N → S, ∑ sHat' : Fin N → S, hetFTVACoupledStateStep P armType (fun j ↦ (z j).1)
          (fun j ↦ (z j).2.1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) s' sHat' *
          ∑ aHat' : Fin N → Fin 2, hetVirtualActionDist π armType sHat' aHat' *
            G (fun j ↦ (s' j, sel s' sHat' aHat' j, sHat' j, aHat' j)) := by
  rw [← (hetStateActionEquiv N S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sHat' _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun aHat' _ ↦ ?_; rw [Finset.sum_eq_single (sel s' sHat' aHat')]
  · simp [hetStateActionEquiv, mul_assoc]
  · intro a' _ ha'
    have hne : (fun j ↦ a' j) ≠ sel s' sHat' aHat' := ha'; simp [hetStateActionEquiv, hne]
  · intro ha'; exact (ha' (Finset.mem_univ _)).elim

/-- `hetFTVAStateActionMatrix P π armType sel` is row-stochastic. -/
theorem isStochasticMatrix_hetFTVAStateActionMatrix {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsStochasticMatrix (hetFTVAStateActionMatrix P π armType sel) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun z z' ↦ mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ coupledArmStep_nonneg (hP (armType i)) _ _ _ _ _ _)
    ((isProbDist_hetVirtualActionDist hπ armType _).nonneg _)) (by split_ifs <;> norm_num),
    fun z ↦ ?_⟩
  have h1 := sum_hetFTVAStateActionMatrix_mul P π armType sel z (fun _ ↦ 1)
  simp_rw [mul_one, (isProbDist_hetVirtualActionDist hπ armType _).sum_eq_one, mul_one,
    sum_virtual_hetFTVACoupledStateStep_eq hP] at h1
  rw [h1, ← Fintype.prod_sum]; simp_rw [(hP (armType _)).sum_eq_one, Finset.prod_const_one]

/-- Whenever `μ` satisfies `IsHetFTVAStationaryDist P π ν armType sel μ`,
`hetFTVAStateActionDist π armType sel μ` is stationary for `hetFTVAStateActionMatrix`. -/
theorem isStationaryMeasure_hetFTVAStateActionDist {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ} {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    IsStationaryMeasure (hetFTVAStateActionMatrix P π armType sel)
      (hetFTVAStateActionDist π armType sel μ) := by
  rw [isStationaryMeasure_iff]; ext z'
  rw [Matrix.vecMul, dotProduct, sum_hetFTVAStateActionDist_mul π armType sel μ
    (fun z ↦ hetFTVAStateActionMatrix P π armType sel z z')]
  let s' : Fin N → S := fun j ↦ (z' j).1; let a' : Fin N → Fin 2 := fun j ↦ (z' j).2.1
  let sHat' : Fin N → S := fun j ↦ (z' j).2.2.1; let aHat' : Fin N → Fin 2 := fun j ↦ (z' j).2.2.2
  let c : ℝ := hetVirtualActionDist π armType sHat' aHat' *
    (if a' = sel s' sHat' aHat' then 1 else 0)
  have hstep (s sHat : Fin N → S) (aHat : Fin N → Fin 2) : hetFTVAStateActionMatrix P π armType sel
        (fun j ↦ (s j, sel s sHat aHat j, sHat j, aHat j)) z' =
      hetFTVACoupledStateStep P armType s (sel s sHat aHat) sHat aHat s' sHat' * c := by
    rw [hetFTVAStateActionMatrix_apply]; dsimp only [s', a', sHat', aHat', c]; ring
  simp_rw [hstep, Finset.mul_sum]
  have hjoint : ∑ s : Fin N → S, ∑ sHat : Fin N → S, μ (s, sHat) *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType sHat aHat *
          hetFTVACoupledStateStep P armType s (sel s sHat aHat) sHat aHat s' sHat' =
            μ (s', sHat') := by
    rw [← Fintype.sum_prod_type (f := fun ssHat : (Fin N → S) × (Fin N → S) ↦
      μ ssHat * ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
        hetFTVACoupledStateStep P armType ssHat.1 (sel ssHat.1 ssHat.2 aHat)
          ssHat.2 aHat s' sHat')]
    simpa only [Matrix.vecMul, dotProduct, hetFTVAJointMatrix_apply] using
      congrFun hμ.isStationaryMeasure (s', sHat')
  have hpull : ∑ x : Fin N → S, ∑ x_1 : Fin N → S, ∑ i : Fin N → Fin 2,
          μ (x, x_1) * (hetVirtualActionDist π armType x_1 i *
            (hetFTVACoupledStateStep P armType x (sel x x_1 i) x_1 i s' sHat' * c)) =
        (∑ x : Fin N → S, ∑ x_1 : Fin N → S, μ (x, x_1) *
          ∑ i : Fin N → Fin 2, hetVirtualActionDist π armType x_1 i *
            hetFTVACoupledStateStep P armType x (sel x x_1 i) x_1 i s' sHat') * c := by
    calc ∑ x, ∑ x_1, ∑ i, μ (x, x_1) * (hetVirtualActionDist π armType x_1 i *
            (hetFTVACoupledStateStep P armType x (sel x x_1 i) x_1 i s' sHat' * c))
        = ∑ x, ∑ x_1, (μ (x, x_1) * ∑ i, hetVirtualActionDist π armType x_1 i *
            hetFTVACoupledStateStep P armType x (sel x x_1 i) x_1 i s' sHat') * c := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by simp_rw [← Finset.sum_mul]
  rw [hpull, hjoint, hetFTVAStateActionDist_apply]; dsimp only [s', a', sHat', aHat', c]; ring

/-- Post-start `k`-step disagreement-period survival probability of arm `i` from `z`. -/
def hetArmDisagreeSurv {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) : ℕ → FTVAStateAction N S → ℝ
  | 0, _ => 1
  | k + 1, z => ∑ z' : FTVAStateAction N S, hetFTVAStateActionMatrix P π armType sel z z' *
      (if z' i ∈ disagreeTermSet S then 0 else hetArmDisagreeSurv P π armType sel i k z')

@[simp, grind =] lemma hetArmDisagreeSurv_zero {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (z : FTVAStateAction N S) : hetArmDisagreeSurv P π armType sel i 0 z = 1 := rfl

@[simp, grind =] lemma hetArmDisagreeSurv_succ {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) :
    hetArmDisagreeSurv P π armType sel i (k + 1) z = ∑ z' : FTVAStateAction N S,
      hetFTVAStateActionMatrix P π armType sel z z' *
        (if z' i ∈ disagreeTermSet S then 0
          else hetArmDisagreeSurv P π armType sel i k z') := rfl

/-- `hetArmDisagreeSurv P π armType sel i k z` is nonnegative. -/
theorem hetArmDisagreeSurv_nonneg {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) :
    0 ≤ hetArmDisagreeSurv P π armType sel i k z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [hetArmDisagreeSurv_succ]
    refine Finset.sum_nonneg fun z' _ ↦ mul_nonneg
      ((isStochasticMatrix_hetFTVAStateActionMatrix hP hπ armType sel).nonneg z z') ?_
    split_ifs; exacts [le_rfl, ih z']

/-- If `z i ∈ syncSet S`, coupled transitions force `z' i ∈ disagreeTermSet S`, so
`hetArmDisagreeSurv P π armType sel i (k + 1) z = 0`. -/
theorem hetArmDisagreeSurv_succ_eq_zero_of_mem_syncSet {N K : ℕ}
    (P : Fin K → S → Fin 2 → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) {z : FTVAStateAction N S} (hz : z i ∈ syncSet S) :
    hetArmDisagreeSurv P π armType sel i (k + 1) z = 0 := by
  rw [hetArmDisagreeSurv_succ]; refine Finset.sum_eq_zero fun z' _ ↦ ?_
  by_cases hterm : z' i ∈ disagreeTermSet S
  · simp [hterm]
  · have hneq : (z' i).1 ≠ (z' i).2.2.1 := ((notMem_disagreeTermSet_iff (z' i)).mp hterm).2
    have hprod0 : hetFTVACoupledStateStep P armType (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
        (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
        (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) = 0 := by
      rw [hetFTVACoupledStateStep_apply]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [coupledArmStep_apply]; simp [hz.1, hz.2, hneq]
    rw [hetFTVAStateActionMatrix_apply, hprod0, zero_mul, zero_mul, zero_mul]

/-- Stationary expected sum of lengths of disagreement periods initiated per step across all `N`
heterogeneous arms. -/
noncomputable def hetTotalDisagreePeriodWork {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ i : Fin N, ∑' k : ℕ, ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
      (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0)

lemma hetTotalDisagreePeriodWork_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetTotalDisagreePeriodWork P π armType sel μ =
      ∑ i : Fin N, ∑' k : ℕ, ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
          (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0) := rfl

/-- `hetTotalDisagreePeriodWork P π armType sel μ` is nonnegative. -/
theorem hetTotalDisagreePeriodWork_nonneg {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ hetTotalDisagreePeriodWork P π armType sel μ := by
  rw [hetTotalDisagreePeriodWork_def]
  have hprob := isProbDist_hetFTVAStateActionDist hπ armType sel hμ
  refine Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hprob.nonneg z) ?_
  split_ifs; exacts [hetArmDisagreeSurv_nonneg hP hπ armType sel i k z, le_rfl]

/-- Palm/excursion long-run average length $D_{\mathrm{avg}}$ of disagreement periods under
heterogeneous `FTVA({π_k})` (`\eqref{eq:disagree-littles-law-het}`). -/
noncomputable def hetAvgDisagreePeriodLen {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (ν : Fin K → S → ℝ) (armType : Fin N → Fin K) (B : ℕ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  if hetAvgDisagreeRate ν π armType B = 0 then 0
  else hetTotalDisagreePeriodWork P π armType sel μ / hetAvgDisagreeRate ν π armType B

lemma hetAvgDisagreePeriodLen_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (ν : Fin K → S → ℝ) (armType : Fin N → Fin K) (B : ℕ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetAvgDisagreePeriodLen P π ν armType B sel μ =
      (if hetAvgDisagreeRate ν π armType B = 0 then 0
      else hetTotalDisagreePeriodWork P π armType sel μ / hetAvgDisagreeRate ν π armType B) := rfl

/-- Stationary expected number of action-disagreement events per step equals
`hetAvgDisagreeRate ν π armType B`. -/
theorem sum_hetFTVAStateActionDist_disagree_eq_hetAvgDisagreeRate {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ}
    {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    (∑ i : Fin N, ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
        (if (z i).2.1 ≠ (z i).2.2.2 then (1 : ℝ) else 0)) = hetAvgDisagreeRate ν π armType B := by
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [sum_hetFTVAStateActionDist_mul]
  have hcard (s sHat : Fin N → S) (aHat : Fin N → Fin 2) :
      (∑ i : Fin N, if sel s sHat aHat i ≠ aHat i then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun i : Fin N ↦ sel s sHat aHat i ≠ aHat i).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hcard,
    sum_card_disagree_eq_hetInstDisagreeRate π armType B _ _ (fun aHat ↦ hsel _ _ aHat)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hμ.sum_real_eq_hetProdStateDist, ← hetAvgDisagreeRate_def]

end HetFintypeProps
end HetMatrixAndSurv

section HetSamplePathLaw
variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Discrete measure on `FTVAStateAction N S` associated with
`hetFTVAStateActionDist π armType sel μ`. -/
noncomputable def hetFTVAStateActionMeasure {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : Measure (FTVAStateAction N S) :=
  ∑ z : FTVAStateAction N S,
    ENNReal.ofReal (hetFTVAStateActionDist π armType sel μ z) • Measure.dirac z

lemma hetFTVAStateActionMeasure_def {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetFTVAStateActionMeasure π armType sel μ =
      ∑ z : FTVAStateAction N S,
        ENNReal.ofReal (hetFTVAStateActionDist π armType sel μ z) • Measure.dirac z := rfl

variable [DecidableEq S] [DiscreteMeasurableSpace S]

/-- Canonical Markov kernel associated with `hetFTVAStateActionMatrix P π armType sel`. -/
noncomputable def hetFTVAStateActionKernel {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Kernel (FTVAStateAction N S) (FTVAStateAction N S) :=
  Matrix.rowStochastic.toKernel
    (isStochasticMatrix_hetFTVAStateActionMatrix hP hπ armType sel).toRowStochastic

lemma hetFTVAStateActionKernel_def {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    hetFTVAStateActionKernel hP hπ armType sel = Matrix.rowStochastic.toKernel
      (isStochasticMatrix_hetFTVAStateActionMatrix hP hπ armType sel).toRowStochastic := rfl

/-- `hetFTVAStateActionKernel hP hπ armType sel` is a Markov kernel. -/
instance isMarkovKernel_hetFTVAStateActionKernel {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsMarkovKernel (hetFTVAStateActionKernel hP hπ armType sel) := by
  rw [hetFTVAStateActionKernel_def]; infer_instance

@[simp, grind =]
theorem hetFTVAStateActionKernel_apply_singleton {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (z z' : FTVAStateAction N S) : hetFTVAStateActionKernel hP hπ armType sel z {z'} =
      ENNReal.ofReal (hetFTVAStateActionMatrix P π armType sel z z') := by
  rw [hetFTVAStateActionKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]; rfl

omit [Fintype S] [MeasurableSpace S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma hittingAfter_zero_eq_one_of_notMem_het {α : Type*} {A : Set α} {w : ℕ → α}
    (hw : w 0 ∉ A) : MeasureTheory.hittingAfter (fun n u ↦ u n) A 0 w =
      MeasureTheory.hittingAfter (fun n u ↦ u n) A 1 w := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [MeasureTheory.hittingAfter_le_iff (i := m), MeasureTheory.hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hj⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hj hw
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hj⟩

private lemma withTop_lt_coe_succ_iff_het {x : WithTop ℕ} {m : ℕ} :
    x < ((m + 1 : ℕ) : WithTop ℕ) ↔ x ≤ (m : WithTop ℕ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r => exact WithTop.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithTop.coe_le_coe.symm)

omit [Fintype S] [MeasurableSpace S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma coe_succ_succ_le_disagreePeriodEnd_zero_iff_het {N : ℕ} (i : Fin N) (k : ℕ)
    (ω : ℕ → FTVAStateAction N S) :
    ((k + 2 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0 ↔
      (shift (FTVAStateAction N S) ω 0) i ∉ disagreeTermSet S ∧
        ((k + 1 : ℕ) : WithTop ℕ) ≤
          disagreePeriodEnd S (fun t ↦ shift (FTVAStateAction N S) ω t i) 0 := by
  have h1 : disagreePeriodEnd S (fun t ↦ ω t i) 0 =
      1 + MeasureTheory.hittingAfter (fun n w ↦ w n) (disagreeTermSet S) 0
        (fun t ↦ shift (FTVAStateAction N S) ω t i) := by
    rw [disagreePeriodEnd_apply, zero_add]
    exact Kernel.hittingAfter_one_eq_one_add_shift (disagreeTermSet S) (fun t ↦ ω t i)
  rw [h1]
  by_cases hmem : (shift (FTVAStateAction N S) ω 0) i ∈ disagreeTermSet S
  · have h0 : MeasureTheory.hittingAfter (fun n w ↦ w n) (disagreeTermSet S) 0
        (fun t ↦ shift (FTVAStateAction N S) ω t i) = 0 :=
      le_bot_iff.mp (MeasureTheory.hittingAfter_le_of_mem le_rfl hmem)
    rw [h0, add_zero]; refine iff_of_false (fun hle ↦ ?_) (fun h ↦ h.1 hmem)
    have : k + 2 ≤ 1 := WithTop.coe_le_coe.mp hle; omega
  · rw [hittingAfter_zero_eq_one_of_notMem_het hmem, ← disagreePeriodEnd_apply]
    simp only [hmem, not_false_eq_true, true_and]
    induction disagreePeriodEnd S (fun t ↦ shift (FTVAStateAction N S) ω t i) 0
        using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      exact WithTop.coe_le_coe.trans
        ((show k + 2 ≤ 1 + m ↔ k + 1 ≤ m by omega).trans WithTop.coe_le_coe.symm)

/-- Under `markovChainLaw (Measure.dirac z) (hetFTVAStateActionKernel hP hπ armType sel)`, the
probability of `((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0` equals
`ENNReal.ofReal (hetArmDisagreeSurv P π armType sel i k z)`. -/
theorem hetMarkovChainLaw_coe_succ_le_disagreePeriodEnd_eq {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) :
    markovChainLaw (Measure.dirac z) (hetFTVAStateActionKernel hP hπ armType sel)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} =
      ENNReal.ofReal (hetArmDisagreeSurv P π armType sel i k z) := by
  let κ := hetFTVAStateActionKernel hP hπ armType sel
  induction k generalizing z with
  | zero =>
    have huniv : {ω : ℕ → FTVAStateAction N S |
        ((0 + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, zero_add]; by_contra hnotle
      obtain ⟨j, ⟨hj1, hj0⟩, -⟩ := (MeasureTheory.hittingAfter_le_iff (i := 0)).mp
        (withTop_lt_coe_succ_iff_het.mp (lt_of_not_ge hnotle))
      omega
    rw [huniv, measure_univ, hetArmDisagreeSurv_zero, ENNReal.ofReal_one]
  | succ k ih =>
    let B : Set (ℕ → FTVAStateAction N S) := {w | (w 0) i ∉ disagreeTermSet S ∧
      ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ w t i) 0}
    have hB_meas : MeasurableSet B := ((DiscreteMeasurableSpace.forall_measurableSet
        {x : LFState S | x ∉ disagreeTermSet S}).preimage
        (by fun_prop : Measurable fun w : ℕ → FTVAStateAction N S ↦ (w 0) i)).inter
        ((measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage
          (measurable_disagreePeriodEnd_arm i 0))
    have hpre : {ω : ℕ → FTVAStateAction N S | ((k + 1 + 1 : ℕ) : WithTop ℕ) ≤
        disagreePeriodEnd S (fun t ↦ ω t i) 0} = (shift (FTVAStateAction N S))^[1] ⁻¹' B := by
      ext ω; exact coe_succ_succ_le_disagreePeriodEnd_zero_iff_het i k ω
    rw [hpre, ← Measure.map_apply (measurable_shift_iterate 1) hB_meas,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB_meas κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
    have hst := isStochasticMatrix_hetFTVAStateActionMatrix hP hπ armType sel
    rw [hetArmDisagreeSurv_succ, ENNReal.ofReal_sum_of_nonneg fun z' _ ↦
      mul_nonneg (hst.nonneg z z')
        (by split_ifs; exacts [le_rfl, hetArmDisagreeSurv_nonneg hP hπ armType sel i k z'])]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [ENNReal.ofReal_mul (hst.nonneg z z'),
      show κ z {z'} = ENNReal.ofReal (hetFTVAStateActionMatrix P π armType sel z z') from
        hetFTVAStateActionKernel_apply_singleton hP hπ armType sel z z',
      mul_comm _ (ENNReal.ofReal (hetFTVAStateActionMatrix P π armType sel z z'))]
    congr 1; rw [Kernel.markovChainKernel_apply]
    by_cases hterm : z' i ∈ disagreeTermSet S
    · simp only [hterm, ↓reduceIte, ENNReal.ofReal_zero]; rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self z'] with w hw hmem using (hw ▸ hmem.1) hterm
    · simp only [hterm, ↓reduceIte, ← ih z']
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [κ.ae_eval_zero_eq_self z'] with w hw
      exact ⟨fun hmem ↦ hmem.2, fun hmem ↦ ⟨hw.symm ▸ hterm, hmem⟩⟩

/-- Sample-path `markovChainLaw` meaning of `hetArmDisagreeSurv P π armType sel i k z`. -/
theorem hetArmDisagreeSurv_eq_toReal_markovChainLaw {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) : hetArmDisagreeSurv P π armType sel i k z =
      (markovChainLaw (Measure.dirac z) (hetFTVAStateActionKernel hP hπ armType sel)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0}).toReal := by
  rw [hetMarkovChainLaw_coe_succ_le_disagreePeriodEnd_eq hP hπ armType sel i k z,
    ENNReal.toReal_ofReal (hetArmDisagreeSurv_nonneg hP hπ armType sel i k z)]

end HetSamplePathLaw
end HetStateActionChain

/-! ### Part 2: Heterogeneous Survival Domination and Disagreement Period Length -/

section HetSurvivalDomination
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma sum_hetFTVAStateActionMatrix_lf_proj {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (z : FTVAStateAction N S) (f : LFState S → ℝ) :
    ∑ z' : FTVAStateAction N S, hetFTVAStateActionMatrix P π armType sel z z' *
          f ((z' i).1, (z' i).2.2.2, (z' i).2.2.1, (z' i).2.2.2) =
      ∑ y : LFState S, leaderFollowerMatrix (P (armType i)) (π (armType i)) (z i) y * f y := by
  rw [sum_hetFTVAStateActionMatrix_mul]
  have hact (s' sHat' : Fin N → S) : ∑ aHat' : Fin N → Fin 2,
        hetVirtualActionDist π armType sHat' aHat' * f (s' i, aHat' i, sHat' i, aHat' i) =
      ∑ b : Fin 2, π (armType i) (sHat' i) b * f (s' i, b, sHat' i, b) := by
    let g : Fin N → Fin 2 → ℝ := fun j b ↦
      π (armType j) (sHat' j) b * (if j = i then f (s' i, b, sHat' i, b) else 1)
    have hg (aHat' : Fin N → Fin 2) :
        hetVirtualActionDist π armType sHat' aHat' * f (s' i, aHat' i, sHat' i, aHat' i) =
          ∏ j : Fin N, g j (aHat' j) := by
      dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp [hetVirtualActionDist_apply]
    simp_rw [hg, ← Fintype.prod_sum g]; rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g, hji, (hπ (armType j)).row_sum]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hact]
  let G : Fin N → S → S → ℝ := fun j u v ↦
    coupledArmStep (P (armType j)) (z j).1 (z j).2.1 (z j).2.2.1 (z j).2.2.2 u v *
      (if j = i then ∑ b : Fin 2, π (armType i) v b * f (u, b, v, b) else 1)
  have hG (s' sHat' : Fin N → S) :
      hetFTVACoupledStateStep P armType (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
          (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) s' sHat' *
        (∑ b : Fin 2, π (armType i) (sHat' i) b * f (s' i, b, sHat' i, b)) =
        ∏ j : Fin N, G j (s' j) (sHat' j) := by
    dsimp only [G]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [hetFTVACoupledStateStep_apply]
  simp_rw [hG]
  have h1 (s' : Fin N → S) : ∑ sHat' : Fin N → S, ∏ j : Fin N, G j (s' j) (sHat' j) =
      ∏ j : Fin N, ∑ v : S, G j (s' j) v := (Fintype.prod_sum (fun j v ↦ G j (s' j) v)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u ↦ ∑ v : S, G j u v)]; rw [Finset.prod_eq_single i]
  · simp only [G, ↓reduceIte]; rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, leaderFollowerMatrix_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_eq_single b]
    · simp [mul_assoc]
    · intro a' _ ha'; simp [ha']
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro j _ hji; simp only [G, hji, ↓reduceIte, mul_one]
    simp_rw [sum_virtual_coupledArmStep_eq (hP (armType j)), (hP (armType j)).sum_eq_one]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Heterogeneous survival domination: for every `z` with `z i ∉ syncSet S` and every `k : ℕ`,
`hetArmDisagreeSurv P π armType sel i k z ≤ lfSyncSurv (P (armType i)) (π (armType i)) k (z i)`. -/
theorem hetArmDisagreeSurv_le_lfSyncSurv {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) {z : FTVAStateAction N S} (hz : z i ∉ syncSet S) :
    hetArmDisagreeSurv P π armType sel i k z ≤
      lfSyncSurv (P (armType i)) (π (armType i)) k (z i) := by
  induction k generalizing z with
  | zero => simp [hz]
  | succ k ih =>
    rw [hetArmDisagreeSurv_succ, lfSyncSurv_succ]; simp only [hz, ↓reduceIte]
    rw [← sum_hetFTVAStateActionMatrix_lf_proj hP hπ armType sel i z
      (lfSyncSurv (P (armType i)) (π (armType i)) k)]
    have hst := isStochasticMatrix_hetFTVAStateActionMatrix hP hπ armType sel
    refine Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left ?_ (hst.nonneg z z')
    split_ifs with hterm
    · exact lfSyncSurv_nonneg (hP (armType i)) (hπ (armType i)) k _
    · obtain ⟨hact, hstate⟩ := (notMem_disagreeTermSet_iff (z' i)).mp hterm
      have hz' : z' i ∉ syncSet S := fun hs ↦ hstate hs.1
      have htuple : z' i = ((z' i).1, (z' i).2.2.2, (z' i).2.2.1, (z' i).2.2.2) :=
        Prod.ext rfl (Prod.ext hact (Prod.ext rfl rfl))
      exact htuple ▸ ih hz'

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Worst-case expected synchronization time across all $K$ arm types
$\overline{\tau}^{\mathrm{sync}}_{\max}$ (Theorem 3 `\label{thm:main-alg-het}`). -/
noncomputable def hetMaxMeanSyncTime {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) : ℝ :=
  ⨆ k : Fin K, maxMeanSyncTime (hP k) (hπ k)

lemma hetMaxMeanSyncTime_def {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) :
    hetMaxMeanSyncTime hP hπ = ⨆ k : Fin K, maxMeanSyncTime (hP k) (hπ k) := rfl

/-- `hetMaxMeanSyncTime hP hπ` is always nonnegative. -/
theorem hetMaxMeanSyncTime_nonneg {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) : 0 ≤ hetMaxMeanSyncTime hP hπ := by
  rw [hetMaxMeanSyncTime_def]; exact Real.iSup_nonneg fun k ↦ maxMeanSyncTime_nonneg (hP k) (hπ k)

/-- For every type `k : Fin K`, `maxMeanSyncTime (hP k) (hπ k) ≤ hetMaxMeanSyncTime hP hπ`. -/
theorem maxMeanSyncTime_le_hetMaxMeanSyncTime {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (k : Fin K) :
    maxMeanSyncTime (hP k) (hπ k) ≤ hetMaxMeanSyncTime hP hπ := by
  rw [hetMaxMeanSyncTime_def]
  exact le_ciSup (f := fun k' : Fin K ↦ maxMeanSyncTime (hP k') (hπ k'))
    (Set.toFinite _).bddAbove k

/-- Under `∀ k, HasFiniteSyncTime (hP k) (hπ k)`, `realMeanSyncTime ≤ hetMaxMeanSyncTime`. -/
theorem realMeanSyncTime_le_hetMaxMeanSyncTime {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)}
    {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) (k : Fin K) (x : LFState S) :
    realMeanSyncTime (hP k) (hπ k) x ≤ hetMaxMeanSyncTime hP hπ :=
  (realMeanSyncTime_le_maxMeanSyncTime (hSA k) x).trans
    (maxMeanSyncTime_le_hetMaxMeanSyncTime hP hπ k)

/-- Under `∀ k, HasFiniteSyncTime (hP k) (hπ k)`, `k ↦ hetArmDisagreeSurv P π armType sel i k z`
is summable. -/
theorem summable_hetArmDisagreeSurv {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)}
    {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (z : FTVAStateAction N S) :
    Summable (fun k : ℕ ↦ hetArmDisagreeSurv P π armType sel i k z) := by
  by_cases hz : z i ∈ syncSet S
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rcases k with _ | k
    · exact absurd (Finset.mem_singleton_self 0) hk
    · exact hetArmDisagreeSurv_succ_eq_zero_of_mem_syncSet P π armType sel i k hz
  · exact Summable.of_nonneg_of_le (fun k ↦ hetArmDisagreeSurv_nonneg hP hπ armType sel i k z)
      (fun k ↦ hetArmDisagreeSurv_le_lfSyncSurv hP hπ armType sel i k hz)
      (hasSum_lfSyncSurv (hSA (armType i)) (z i)).summable

/-- Under `∀ k, HasFiniteSyncTime (hP k) (hπ k)` and `z i ∉ syncSet S`,
`∑' k, hetArmDisagreeSurv P π armType sel i k z ≤`
`maxMeanSyncTime (hP (armType i)) (hπ (armType i))`. -/
theorem tsum_hetArmDisagreeSurv_le_maxMeanSyncTime {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)}
    {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) {z : FTVAStateAction N S} (hz : z i ∉ syncSet S) :
    (∑' k : ℕ, hetArmDisagreeSurv P π armType sel i k z) ≤
      maxMeanSyncTime (hP (armType i)) (hπ (armType i)) := by
  calc ∑' k : ℕ, hetArmDisagreeSurv P π armType sel i k z
      ≤ ∑' k : ℕ, lfSyncSurv (P (armType i)) (π (armType i)) k (z i) :=
        Summable.tsum_le_tsum (fun k ↦ hetArmDisagreeSurv_le_lfSyncSurv hP hπ armType sel i k hz)
          (summable_hetArmDisagreeSurv hSA armType sel i z)
          (hasSum_lfSyncSurv (hSA (armType i)) (z i)).summable
    _ = realMeanSyncTime (hP (armType i)) (hπ (armType i)) (z i) :=
        (hasSum_lfSyncSurv (hSA (armType i)) (z i)).tsum_eq
    _ ≤ maxMeanSyncTime (hP (armType i)) (hπ (armType i)) :=
        realMeanSyncTime_le_maxMeanSyncTime (hSA (armType i)) (z i)

/-- Under `∀ k, HasFiniteSyncTime (hP k) (hπ k)` and `z i ∉ syncSet S`,
`∑' k, hetArmDisagreeSurv P π armType sel i k z ≤ hetMaxMeanSyncTime hP hπ`. -/
theorem tsum_hetArmDisagreeSurv_le_hetMaxMeanSyncTime {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)}
    {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) {z : FTVAStateAction N S} (hz : z i ∉ syncSet S) :
    (∑' k : ℕ, hetArmDisagreeSurv P π armType sel i k z) ≤ hetMaxMeanSyncTime hP hπ :=
  (tsum_hetArmDisagreeSurv_le_maxMeanSyncTime hSA armType sel i hz).trans
    (maxMeanSyncTime_le_hetMaxMeanSyncTime hP hπ (armType i))

/-- Under `∀ k, HasFiniteSyncTime (hP k) (hπ k)`, `hetTotalDisagreePeriodWork P π armType sel μ`
equals the sum over `i : Fin N` of the restricted `markovChainLaw` integral of `disagreePeriodEnd`.
-/
theorem hetTotalDisagreePeriodWork_eq_sum_toReal_lintegral {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    hetTotalDisagreePeriodWork P π armType sel μ =
      ∑ i : Fin N, (∫⁻ ω in {ω | (ω 0 i).2.1 ≠ (ω 0 i).2.2.2},
          ENat.toENNReal (disagreePeriodEnd S (fun t ↦ ω t i) 0)
          ∂markovChainLaw (hetFTVAStateActionMeasure π armType sel μ)
            (hetFTVAStateActionKernel hP hπ armType sel)).toReal := by
  rw [hetTotalDisagreePeriodWork_def]
  let κ := hetFTVAStateActionKernel hP hπ armType sel
  let ν_SA := hetFTVAStateActionMeasure π armType sel μ
  have hprob := isProbDist_hetFTVAStateActionDist hπ armType sel hμ
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let D : Set (ℕ → FTVAStateAction N S) := {ω | (ω 0 i).2.1 ≠ (ω 0 i).2.2.2}
  have hD_meas : MeasurableSet D :=
    (DiscreteMeasurableSpace.forall_measurableSet {x : LFState S | x.2.1 ≠ x.2.2.2}).preimage
      (by fun_prop : Measurable fun ω : ℕ → FTVAStateAction N S ↦ ω 0 i)
  rw [lintegral_toENNReal_eq_tsum_measure_ge_succ _ (measurable_disagreePeriodEnd_arm i 0)]
  have hterm (k : ℕ) : ((markovChainLaw ν_SA κ).restrict D)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} =
      ENNReal.ofReal (∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
        (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0)) := by
    let E : Set (ℕ → FTVAStateAction N S) :=
      {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0}
    have hE_meas : MeasurableSet E := (measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage
      (measurable_disagreePeriodEnd_arm i 0)
    rw [Measure.restrict_apply hE_meas, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (hE_meas.inter hD_meas) κ.markovChainKernel.measurable.aemeasurable]
    dsimp only [ν_SA]
    rw [hetFTVAStateActionMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (hprob.nonneg z)
        (by split_ifs; exacts [hetArmDisagreeSurv_nonneg hP hπ armType sel i k z, le_rfl])]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [lintegral_smul_measure,
      lintegral_dirac' z (Kernel.measurable_coe κ.markovChainKernel (hE_meas.inter hD_meas)),
      smul_eq_mul, Kernel.markovChainKernel_apply, ENNReal.ofReal_mul (hprob.nonneg z)]
    congr 1; by_cases hne : (z i).2.1 ≠ (z i).2.2.2
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim,
        ← hetMarkovChainLaw_coe_succ_le_disagreePeriodEnd_eq hP hπ armType sel i k z]
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω
      exact ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, by simpa only [D, Set.mem_ofPred_eq, hω] using hne⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ENNReal.ofReal_zero,
        measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω hED using hne (hω ▸ hED.2)
  change (∑' k : ℕ, ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
      (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0)) =
    (∑' k : ℕ, ((markovChainLaw ν_SA κ).restrict D)
      {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0}).toReal
  simp_rw [hterm]
  have hsumm : Summable fun k : ℕ ↦ ∑ z : FTVAStateAction N S,
      hetFTVAStateActionDist π armType sel μ z *
        (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0) := by
    refine summable_sum fun z _ ↦ ?_; by_cases hne : (z i).2.1 ≠ (z i).2.2.2
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
      exact (summable_hetArmDisagreeSurv hSA armType sel i z).mul_left _
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]; exact summable_zero
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hprob.nonneg z)
        (by split_ifs; exacts [hetArmDisagreeSurv_nonneg hP hπ armType sel i k z, le_rfl])) hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hprob.nonneg z)
        (by split_ifs; exacts [hetArmDisagreeSurv_nonneg hP hπ armType sel i k z, le_rfl]))]

/-- Under `∀ k, HasFiniteSyncTime (hP k) (hπ k)`, `hetTotalDisagreePeriodWork P π armType sel μ`
is at most `hetAvgDisagreeRate ν π armType B * hetMaxMeanSyncTime hP hπ`. -/
theorem hetTotalDisagreePeriodWork_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) {ν : Fin K → S → ℝ}
    {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetTotalDisagreePeriodWork P π armType sel μ ≤
      hetAvgDisagreeRate ν π armType B * hetMaxMeanSyncTime hP hπ := by
  rw [hetTotalDisagreePeriodWork_def,
    ← sum_hetFTVAStateActionDist_disagree_eq_hetAvgDisagreeRate hsel hμ, Finset.sum_mul]
  have hprob := isProbDist_hetFTVAStateActionDist hπ armType sel hμ.isProbDist
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsumm_z (z : FTVAStateAction N S) :
      Summable fun k : ℕ ↦ hetFTVAStateActionDist π armType sel μ z *
        (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0) := by
    by_cases hne : (z i).2.1 ≠ (z i).2.2.2
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
      exact (summable_hetArmDisagreeSurv hSA armType sel i z).mul_left _
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]; exact summable_zero
  rw [Summable.tsum_finsetSum (fun z _ ↦ hsumm_z z), Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ ↦ ?_; by_cases hne : (z i).2.1 ≠ (z i).2.2.2
  · have hz : z i ∉ syncSet S := fun hs ↦ hne hs.2
    simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]; rw [mul_one, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (tsum_hetArmDisagreeSurv_le_hetMaxMeanSyncTime hSA armType sel i hz) (hprob.nonneg z)
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, zero_mul, tsum_zero, le_rfl]

/-- **Heterogeneous disagreement period length bound (Appendix H.2):**
$D_{\mathrm{avg}} \le \overline{\tau}^{\mathrm{sync}}_{\max}$. -/
theorem hetAvgDisagreePeriodLen_le_hetMaxMeanSyncTime {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k))
    {ν : Fin K → S → ℝ} (hν : ∀ k : Fin K, IsProbDist (ν k)) {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetAvgDisagreePeriodLen P π ν armType B sel μ ≤ hetMaxMeanSyncTime hP hπ := by
  rw [hetAvgDisagreePeriodLen_def]; split_ifs with h0
  · exact hetMaxMeanSyncTime_nonneg hP hπ
  · have hpos : 0 < hetAvgDisagreeRate ν π armType B :=
      lt_of_le_of_ne (hetAvgDisagreeRate_nonneg hν hπ armType B) (Ne.symm h0)
    rw [div_le_iff₀' hpos]
    exact hetTotalDisagreePeriodWork_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime hSA hsel hμ

end HetSurvivalDomination

/-! ### Part 3: Stationary Excursion Telescoping and Heterogeneous Little's Law -/

section HetStationaryLittlesLaw
variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
private lemma notMem_syncSet_ite_split_het (x : LFState S) (v : ℝ) :
    (if x ∉ syncSet S then v else 0) =
      (if x.2.1 ≠ x.2.2.2 then v else 0) + (if x ∈ disagreeTermSet S then 0 else v) := by
  by_cases ha : x.2.1 = x.2.2.2
  · by_cases hs : x.1 = x.2.2.1 <;> simp [mem_syncSet_iff, mem_disagreeTermSet_iff, ha, hs]
  · simp [mem_syncSet_iff, mem_disagreeTermSet_iff, ha]

private def hetArmDisagreeEntry {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
    (if (z i).2.1 ≠ (z i).2.2.2 then hetArmDisagreeSurv P π armType sel i k z else 0)

private def hetArmDisagreeCont {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  ∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
    (if z i ∈ disagreeTermSet S then 0 else hetArmDisagreeSurv P π armType sel i k z)

private lemma hetArmDisagreeCont_eq_succ_add_succ {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ} {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ)
    (i : Fin N) (k : ℕ) : hetArmDisagreeCont P π armType sel μ i k =
      hetArmDisagreeEntry P π armType sel μ i (k + 1) +
        hetArmDisagreeCont P π armType sel μ i (k + 1) := by
  have hstat := isStationaryMeasure_hetFTVAStateActionDist hμ
  dsimp only [hetArmDisagreeCont, hetArmDisagreeEntry]; rw [← Finset.sum_add_distrib]
  have hpoint (z : FTVAStateAction N S) :
      hetFTVAStateActionDist π armType sel μ z * (if (z i).2.1 ≠ (z i).2.2.2
            then hetArmDisagreeSurv P π armType sel i (k + 1) z else 0) +
        hetFTVAStateActionDist π armType sel μ z * (if z i ∈ disagreeTermSet S
            then 0 else hetArmDisagreeSurv P π armType sel i (k + 1) z) =
        hetFTVAStateActionDist π armType sel μ z * hetArmDisagreeSurv P π armType sel i (k +
          1) z := by
    rw [← mul_add, ← notMem_syncSet_ite_split_het (z i)]; congr 1
    by_cases hz : z i ∈ syncSet S
    · simp only [hz, not_true_eq_false, ↓reduceIte,
        hetArmDisagreeSurv_succ_eq_zero_of_mem_syncSet P π armType sel i k hz]
    · simp only [hz, not_false_eq_true, ↓reduceIte]
  simp_rw [hpoint, hetArmDisagreeSurv_succ, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_; simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hz' : ∑ z, hetFTVAStateActionDist π armType sel μ z *
        hetFTVAStateActionMatrix P π armType sel z z' =
          hetFTVAStateActionDist π armType sel μ z' := by
    simpa only [Matrix.vecMul, dotProduct] using congrFun hstat z'
  rw [hz']

private lemma sum_hetBadArm_eq_sum_range_entry_add_cont {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ}
    {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ)
    (i : Fin N) (K' : ℕ) : (∑ z : FTVAStateAction N S,
        hetFTVAStateActionDist π armType sel μ z * (if z i ∉ syncSet S then (1 : ℝ) else 0)) =
      (∑ k ∈ Finset.range (K' + 1), hetArmDisagreeEntry P π armType sel μ i k) +
        hetArmDisagreeCont P π armType sel μ i K' := by
  induction K' with
  | zero =>
    rw [Finset.sum_range_one]; dsimp only [hetArmDisagreeEntry, hetArmDisagreeCont]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_add, hetArmDisagreeSurv_zero, notMem_syncSet_ite_split_het (z i) 1]
  | succ K' ih =>
    rw [ih, hetArmDisagreeCont_eq_succ_add_succ hμ i K', Finset.sum_range_succ (n := K' + 1),
      add_assoc]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Stationary excursion identity: under `∀ k, HasFiniteSyncTime (hP k) (hπ k)` and stationary
heterogeneous `FTVA` distribution `μ`,
`hetTotalDisagreePeriodWork P π armType sel μ = hetExpectedBadArms π armType sel μ`. -/
theorem hetTotalDisagreePeriodWork_eq_hetExpectedBadArms {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) {ν : Fin K → S → ℝ}
    {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetTotalDisagreePeriodWork P π armType sel μ = hetExpectedBadArms π armType sel μ := by
  have hprob := isProbDist_hetFTVAStateActionDist hπ armType sel hμ.isProbDist
  have harm (i : Fin N) : (∑' k : ℕ, hetArmDisagreeEntry P π armType sel μ i k) =
      ∑ z : FTVAStateAction N S,
        hetFTVAStateActionDist π armType sel μ z * (if z i ∉ syncSet S then (1 : ℝ) else 0) := by
    have hcont_zero : Tendsto (hetArmDisagreeCont P π armType sel μ i) atTop (𝓝 0) := by
      have hub_zero : Tendsto (fun m : ℕ ↦ ∑ z : FTVAStateAction N S,
          hetFTVAStateActionDist π armType sel μ z *
            lfSyncSurv (P (armType i)) (π (armType i)) m (z i)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun z _ ↦
          ((hasSum_lfSyncSurv (hSA (armType i)) (z i)).summable.tendsto_atTop_zero.const_mul
            (hetFTVAStateActionDist π armType sel μ z))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_zero
        (fun m ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hprob.nonneg z) ?_) fun m ↦ ?_
      · split_ifs; exacts [le_rfl, hetArmDisagreeSurv_nonneg hP hπ armType sel i m z]
      · refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hprob.nonneg z)
        split_ifs with hterm
        · exact lfSyncSurv_nonneg (hP (armType i)) (hπ (armType i)) m (z i)
        · exact hetArmDisagreeSurv_le_lfSyncSurv hP hπ armType sel i m
            (fun hs ↦ ((notMem_disagreeTermSet_iff (z i)).mp hterm).2 hs.1)
    have hsumm : Summable (hetArmDisagreeEntry P π armType sel μ i) := by
      refine summable_sum fun z _ ↦ ?_; by_cases hne : (z i).2.1 ≠ (z i).2.2.2
      · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
        exact (summable_hetArmDisagreeSurv hSA armType sel i z).mul_left _
      · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]; exact summable_zero
    have htend1 : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1),
          hetArmDisagreeEntry P π armType sel μ i k) + hetArmDisagreeCont P π armType sel μ i m)
          atTop (𝓝 (∑' k : ℕ, hetArmDisagreeEntry P π armType sel μ i k)) := by
      simpa only [Function.comp_def, add_zero] using
        (hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add hcont_zero
    have htend2 : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1),
          hetArmDisagreeEntry P π armType sel μ i k) + hetArmDisagreeCont P π armType sel μ i m)
          atTop (𝓝 (∑ z : FTVAStateAction N S, hetFTVAStateActionDist π armType sel μ z *
            (if z i ∉ syncSet S then (1 : ℝ) else 0))) :=
      tendsto_const_nhds.congr fun m ↦ sum_hetBadArm_eq_sum_range_entry_add_cont hμ i m
    exact tendsto_nhds_unique htend1 htend2
  rw [hetTotalDisagreePeriodWork_def]
  change (∑ i : Fin N, ∑' k : ℕ, hetArmDisagreeEntry P π armType sel μ i k) =
    hetExpectedBadArms π armType sel μ
  simp_rw [harm]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [sum_hetFTVAStateActionDist_mul,
    ← Fintype.sum_prod_type (f := fun ssHat : (Fin N → S) × (Fin N → S) ↦
      μ ssHat * ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
        ∑ i : Fin N, if (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i, ssHat.2 i, aHat i) ∉ syncSet S
          then (1 : ℝ) else 0), hetExpectedBadArms_def]
  refine Finset.sum_congr rfl fun ssHat _ ↦ congrArg (μ ssHat * ·) ?_
  refine Finset.sum_congr rfl fun aHat _ ↦
    congrArg (hetVirtualActionDist π armType ssHat.2 aHat * ·) ?_
  rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hbad : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)
  · have hmem : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i, ssHat.2 i, aHat i) ∉ syncSet S :=
      fun h ↦ hbad (Prod.ext h.1 h.2)
    simp [hmem, hbad]
  · have hmem : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i, ssHat.2 i, aHat i) ∈ syncSet S := by
      rw [not_ne_iff] at hbad; exact ⟨congrArg Prod.fst hbad, congrArg Prod.snd hbad⟩
    simp [hmem, hbad]

/-- **Heterogeneous Little's Law (`\eqref{eq:disagree-littles-law-het}`, Appendix H.2):**
$\mathbb{E}[\text{\# bad arms}] = \mathbb{E}[d(\widehat{\mathbf{S}}(\infty))] \cdot
D_{\mathrm{avg}}$. -/
theorem hetExpectedBadArms_eq_hetAvgDisagreeRate_mul_hetAvgDisagreePeriodLen {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) {ν : Fin K → S → ℝ}
    {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetExpectedBadArms π armType sel μ =
      hetAvgDisagreeRate ν π armType B * hetAvgDisagreePeriodLen P π ν armType B sel μ := by
  rw [← hetTotalDisagreePeriodWork_eq_hetExpectedBadArms hSA hμ, hetAvgDisagreePeriodLen_def]
  split_ifs with h0
  · have hle := hetTotalDisagreePeriodWork_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime hSA hsel hμ
    have hnn := hetTotalDisagreePeriodWork_nonneg hP hπ armType sel hμ.isProbDist
    rw [h0, zero_mul] at hle ⊢; linarith
  · exact (mul_div_cancel₀ (hetTotalDisagreePeriodWork P π armType sel μ) h0).symm

end HetStationaryLittlesLaw

end Papers.arxiv_2306_00196
