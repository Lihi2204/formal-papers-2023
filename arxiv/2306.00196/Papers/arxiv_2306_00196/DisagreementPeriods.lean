module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v3), https://arxiv.org/abs/2306.00196v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.JointMarkovChain
public import Papers.arxiv_2306_00196.LeaderFollower

/-!
# Sample-Path Disagreement Periods and Joint State-Action Markov Chain

This module formalizes sample-path disagreement periods, the joint $N$-arm state-action Markov
chain, and Palm/excursion disagreement-period work for `FTVA` from Section 4 and Appendix E of
`arXiv:2306.00196v3`:

1. **Sample-path disagreement periods (Definition 1)**: `disagreeTermSet`, `disagreePeriodEnd`,
   `isStoppingTime_disagreePeriodEnd`, `IsDisagreementPeriod`,
   `isDisagreementPeriod_iff_disagreePeriodEnd`, and `disagreePeriodEnd_zero_le_syncTime`.
2. **Joint state-action Markov chain**: `FTVAStateAction`, `ftvaStateActionDist`,
   `isProbDist_ftvaStateActionDist`, `ftvaStateActionMatrix`,
   `isStochasticMatrix_ftvaStateActionMatrix`, `isStationaryMeasure_ftvaStateActionDist`,
   `ftvaStateActionMeasure`, `ftvaStateActionKernel`, and `isMarkovKernel_ftvaStateActionKernel`.
3. **Disagreement survival, excursion work, and average period length**: `armDisagreeSurv`,
   `armDisagreeSurv_nonneg`, `armDisagreeSurv_succ_eq_zero_of_mem_syncSet`,
   `markovChainLaw_coe_succ_le_disagreePeriodEnd_eq`, `armDisagreeSurv_eq_toReal_markovChainLaw`,
   `totalDisagreePeriodWork`, `avgDisagreePeriodLen`, and
   `sum_ftvaStateActionDist_disagree_eq_avgDisagreeRate`.

## Main declarations

* `Papers.arxiv_2306_00196.disagreeTermSet`, `Papers.arxiv_2306_00196.disagreePeriodEnd`,
  `Papers.arxiv_2306_00196.IsDisagreementPeriod`,
  `Papers.arxiv_2306_00196.isDisagreementPeriod_iff_disagreePeriodEnd`,
  `Papers.arxiv_2306_00196.disagreePeriodEnd_zero_le_syncTime`
* `Papers.arxiv_2306_00196.FTVAStateAction`, `Papers.arxiv_2306_00196.ftvaStateActionDist`,
  `Papers.arxiv_2306_00196.ftvaStateActionMatrix`,
  `Papers.arxiv_2306_00196.ftvaStateActionMeasure`,
  `Papers.arxiv_2306_00196.ftvaStateActionKernel`,
  `Papers.arxiv_2306_00196.armDisagreeSurv`, `Papers.arxiv_2306_00196.totalDisagreePeriodWork`,
  `Papers.arxiv_2306_00196.avgDisagreePeriodLen`

## Source correspondence

* `DT-proof-neurips23f.tex`:
  Definition 1, Lemma 4.

## Formalization notes

See `Papers/arxiv_2306_00196/README.md` (`## Formalization Notes`) and
`DiscreteCounterexample.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Sample-Path Disagreement Periods -/

section DisagreementPeriod
variable {S : Type*}

/-- Single-arm termination set $\{(s, a, \widehat{s}, \widehat{a}) : a \neq \widehat{a} \vee
s = \widehat{s}\}$ at which an ongoing disagreement period ends. -/
@[expose]
def disagreeTermSet (S : Type*) : Set (LFState S) :=
  {x | x.2.1 ≠ x.2.2.2 ∨ x.1 = x.2.2.1}

lemma disagreeTermSet_def (S : Type*) :
    disagreeTermSet S = {x : LFState S | x.2.1 ≠ x.2.2.2 ∨ x.1 = x.2.2.1} := rfl

@[simp, grind =]
lemma mem_disagreeTermSet_iff (x : LFState S) :
    x ∈ disagreeTermSet S ↔ x.2.1 ≠ x.2.2.2 ∨ x.1 = x.2.2.1 := Iff.rfl

lemma notMem_disagreeTermSet_iff (x : LFState S) :
    x ∉ disagreeTermSet S ↔ x.2.1 = x.2.2.2 ∧ x.1 ≠ x.2.2.1 := by
  rw [mem_disagreeTermSet_iff, not_or, not_ne_iff]

/-- Decidability of membership in `disagreeTermSet S` when `S` has decidable equality. -/
instance instDecidableMemDisagreeTermSet [DecidableEq S] (x : LFState S) :
    Decidable (x ∈ disagreeTermSet S) :=
  inferInstanceAs (Decidable (x.2.1 ≠ x.2.2.2 ∨ x.1 = x.2.2.1))

/-- Decidability of membership in `syncSet S` when `S` has decidable equality. -/
instance instDecidableMemSyncSet [DecidableEq S] (x : LFState S) :
    Decidable (x ∈ syncSet S) :=
  inferInstanceAs (Decidable (x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2))

/-- Every state-action-synchronized quadruple belongs to `disagreeTermSet S`. -/
theorem syncSet_subset_disagreeTermSet (S : Type*) :
    syncSet S ⊆ disagreeTermSet S := fun _ hx ↦ Or.inr hx.1

/-- First termination time strictly after `tBegin` at which `ω` enters `disagreeTermSet S`. -/
@[expose]
noncomputable def disagreePeriodEnd (S : Type*) (ω : ℕ → LFState S) (tBegin : ℕ) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n w ↦ w n) (disagreeTermSet S) (tBegin + 1) ω

lemma disagreePeriodEnd_def (S : Type*) : disagreePeriodEnd S =
    fun ω tBegin ↦ MeasureTheory.hittingAfter (fun n w ↦ w n) (disagreeTermSet S) (tBegin + 1) ω :=
  rfl

@[simp, grind =]
lemma disagreePeriodEnd_apply (ω : ℕ → LFState S) (tBegin : ℕ) :
    disagreePeriodEnd S ω tBegin =
      MeasureTheory.hittingAfter (fun n w ↦ w n) (disagreeTermSet S) (tBegin + 1) ω := rfl

/-- `ω ↦ disagreePeriodEnd S ω tBegin` is a stopping time with respect to `Filtration.piLE`. -/
theorem isStoppingTime_disagreePeriodEnd [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (tBegin : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LFState S))
      (fun ω ↦ disagreePeriodEnd S ω tBegin) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := tBegin + 1)
    (DiscreteMeasurableSpace.forall_measurableSet (disagreeTermSet S))

/-- Predicate asserting that `[tBegin, tEnd - 1]` is a disagreement period of `ω`. -/
@[expose]
def IsDisagreementPeriod (ω : ℕ → LFState S) (tBegin tEnd : ℕ) : Prop :=
  (ω tBegin).2.1 ≠ (ω tBegin).2.2.2 ∧ tBegin < tEnd ∧ ω tEnd ∈ disagreeTermSet S ∧
    ∀ t : ℕ, tBegin < t → t < tEnd → ω t ∉ disagreeTermSet S

lemma isDisagreementPeriod_def (ω : ℕ → LFState S) (tBegin tEnd : ℕ) :
    IsDisagreementPeriod ω tBegin tEnd =
      ((ω tBegin).2.1 ≠ (ω tBegin).2.2.2 ∧ tBegin < tEnd ∧ ω tEnd ∈ disagreeTermSet S ∧
        ∀ t : ℕ, tBegin < t → t < tEnd → ω t ∉ disagreeTermSet S) := rfl

@[simp, grind =]
lemma isDisagreementPeriod_iff (ω : ℕ → LFState S) (tBegin tEnd : ℕ) :
    IsDisagreementPeriod ω tBegin tEnd ↔
      (ω tBegin).2.1 ≠ (ω tBegin).2.2.2 ∧ tBegin < tEnd ∧ ω tEnd ∈ disagreeTermSet S ∧
        ∀ t : ℕ, tBegin < t → t < tEnd → ω t ∉ disagreeTermSet S := Iff.rfl

private lemma hittingAfter_zero_eq_one_of_notMem {α : Type*} {A : Set α} {w : ℕ → α}
    (hw : w 0 ∉ A) :
    MeasureTheory.hittingAfter (fun n u ↦ u n) A 0 w =
      MeasureTheory.hittingAfter (fun n u ↦ u n) A 1 w := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [MeasureTheory.hittingAfter_le_iff (i := m), MeasureTheory.hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hj⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hj hw
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hj⟩

private lemma withTop_lt_coe_succ_iff {x : WithTop ℕ} {m : ℕ} :
    x < ((m + 1 : ℕ) : WithTop ℕ) ↔ x ≤ (m : WithTop ℕ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r => exact WithTop.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithTop.coe_le_coe.symm)

/-- `[tBegin, tEnd - 1]` is a disagreement period iff actions disagree at `tBegin` and
`disagreePeriodEnd S ω tBegin = (tEnd : WithTop ℕ)`. -/
theorem isDisagreementPeriod_iff_disagreePeriodEnd (ω : ℕ → LFState S) (tBegin tEnd : ℕ) :
    IsDisagreementPeriod ω tBegin tEnd ↔
      (ω tBegin).2.1 ≠ (ω tBegin).2.2.2 ∧ disagreePeriodEnd S ω tBegin = (tEnd : WithTop ℕ) := by
  rw [isDisagreementPeriod_iff]
  refine ⟨fun ⟨hne, hlt, hmem, navoid⟩ ↦ ⟨hne, le_antisymm ?_ ?_⟩, fun ⟨hne, hend⟩ ↦ ⟨hne, ?_⟩⟩
  · exact MeasureTheory.hittingAfter_le_of_mem (Nat.succ_le_of_lt hlt) hmem
  · cases tEnd with
    | zero => omega
    | succ m =>
      by_contra hnotle
      have hle_m : disagreePeriodEnd S ω tBegin ≤ (m : WithTop ℕ) :=
        withTop_lt_coe_succ_iff.mp (lt_of_not_ge hnotle)
      obtain ⟨j, ⟨hj1, hjm⟩, hjmem⟩ := (MeasureTheory.hittingAfter_le_iff (i := m)).mp hle_m
      exact navoid j hj1 (Nat.lt_succ_of_le hjm) hjmem
  · have hle : disagreePeriodEnd S ω tBegin ≤ (tEnd : WithTop ℕ) := hend.le
    obtain ⟨j, ⟨hj1, hj2⟩, hjmem⟩ := (MeasureTheory.hittingAfter_le_iff (i := tEnd)).mp hle
    have navoid : ∀ t : ℕ, tBegin < t → t < tEnd → ω t ∉ disagreeTermSet S := fun t ht1 ht2 hm ↦ by
      have hle_t : (tEnd : WithTop ℕ) ≤ (t : WithTop ℕ) :=
        hend ▸ MeasureTheory.hittingAfter_le_of_mem (Nat.succ_le_of_lt ht1) hm
      have ht_le : tEnd ≤ t := by exact_mod_cast hle_t
      omega
    rcases eq_or_lt_of_le hj2 with rfl | hjlt
    · exact ⟨by omega, hjmem, navoid⟩
    · exact absurd hjmem (navoid j hj1 hjlt)

/-- Pathwise stopping-time domination at time zero: if `(ω 0).2.1 ≠ (ω 0).2.2.2`, then
`disagreePeriodEnd S ω 0 ≤ syncTime S ω`. -/
theorem disagreePeriodEnd_zero_le_syncTime {ω : ℕ → LFState S} (h0 : (ω 0).2.1 ≠ (ω 0).2.2.2) :
    disagreePeriodEnd S ω 0 ≤ syncTime S ω := by
  rw [disagreePeriodEnd_apply, zero_add, syncTime_apply,
    hittingAfter_zero_eq_one_of_notMem (fun hs : ω 0 ∈ syncSet S ↦ h0 hs.2)]
  exact MeasureTheory.hittingAfter_apply_anti (fun n w ↦ w n) 1 ω (syncSet_subset_disagreeTermSet S)

end DisagreementPeriod

/-! ### Part 2: Joint State-Action Markov Chain and Excursion Survival Work -/

section StateActionChain

/-- Joint $N$-arm state-action space `Fin N → LFState S`. -/
abbrev FTVAStateAction (N : ℕ) (S : Type*) := Fin N → LFState S

private def stateActionEquiv (N : ℕ) (S : Type*) :
    FTVAStateAction N S ≃
      (Fin N → S) × (Fin N → Fin 2) × (Fin N → S) × (Fin N → Fin 2) where
  toFun z := (fun j ↦ (z j).1, fun j ↦ (z j).2.1, fun j ↦ (z j).2.2.1, fun j ↦ (z j).2.2.2)
  invFun w j := (w.1 j, w.2.1 j, w.2.2.1 j, w.2.2.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

section DistDefs
variable {S : Type*}

/-- Stationary joint state-action distribution on `FTVAStateAction N S` under `FTVA`. -/
@[expose]
def ftvaStateActionDist {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (z : FTVAStateAction N S) : ℝ :=
  μ (fun j ↦ (z j).1, fun j ↦ (z j).2.2.1) *
    virtualActionDist π (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) *
    (if (fun j ↦ (z j).2.1) =
        sel (fun j ↦ (z j).1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
      then 1 else 0)

lemma ftvaStateActionDist_def {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ftvaStateActionDist π sel μ = fun z ↦
      μ (fun j ↦ (z j).1, fun j ↦ (z j).2.2.1) *
        virtualActionDist π (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) *
        (if (fun j ↦ (z j).2.1) =
            sel (fun j ↦ (z j).1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          then 1 else 0) := rfl

@[simp, grind =]
lemma ftvaStateActionDist_apply {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (z : FTVAStateAction N S) :
    ftvaStateActionDist π sel μ z =
      μ (fun j ↦ (z j).1, fun j ↦ (z j).2.2.1) *
        virtualActionDist π (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) *
        (if (fun j ↦ (z j).2.1) =
            sel (fun j ↦ (z j).1) (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          then 1 else 0) := rfl

/-- Summation identity integrating against `ftvaStateActionDist π sel μ`. -/
theorem sum_ftvaStateActionDist_mul [Fintype S] {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (G : FTVAStateAction N S → ℝ) :
    ∑ z : FTVAStateAction N S, ftvaStateActionDist π sel μ z * G z =
      ∑ s : Fin N → S, ∑ sHat : Fin N → S,
        μ (s, sHat) * ∑ aHat : Fin N → Fin 2,
          virtualActionDist π sHat aHat * G (fun j ↦ (s j, sel s sHat aHat j, sHat j, aHat j)) := by
  rw [← (stateActionEquiv N S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  rw [Finset.sum_eq_single (sel s sHat aHat)]
  · simp [stateActionEquiv, mul_assoc]
  · intro a _ ha
    have hne : (fun j ↦ a j) ≠ sel s sHat aHat := ha
    simp [stateActionEquiv, hne]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- `ftvaStateActionDist π sel μ` is a probability distribution when `μ` and `π` are valid. -/
theorem isProbDist_ftvaStateActionDist [Fintype S] {N : ℕ} {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (ftvaStateActionDist π sel μ) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ mul_nonneg (mul_nonneg (hμ.nonneg _)
    ((isProbDist_virtualActionDist hπ _).nonneg _)) (by split_ifs <;> norm_num), ?_⟩
  have h1 := sum_ftvaStateActionDist_mul π sel μ (fun _ ↦ 1)
  simp_rw [mul_one, (isProbDist_virtualActionDist hπ _).sum_eq_one, mul_one] at h1
  rw [h1, ← Fintype.sum_prod_type, hμ.sum_eq_one]
end DistDefs

section MatrixAndSurv
variable {S : Type*} [DecidableEq S]

/-- One-step transition matrix of the joint $N$-arm state-action Markov chain under `FTVA`. -/
@[expose]
def ftvaStateActionMatrix {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Matrix (FTVAStateAction N S) (FTVAStateAction N S) ℝ :=
  Matrix.of fun z z' ↦
    ftvaCoupledStateStep P (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
        (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
        (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) *
      virtualActionDist π (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) *
      (if (fun j ↦ (z' j).2.1) =
          sel (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2)
        then 1 else 0)

lemma ftvaStateActionMatrix_def {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ftvaStateActionMatrix P π sel = Matrix.of fun z z' ↦
      ftvaCoupledStateStep P (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
          (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) *
        virtualActionDist π (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) *
        (if (fun j ↦ (z' j).2.1) =
            sel (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2)
          then 1 else 0) := rfl

@[simp, grind =]
lemma ftvaStateActionMatrix_apply {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (z z' : FTVAStateAction N S) : ftvaStateActionMatrix P π sel z z' =
      ftvaCoupledStateStep P (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
          (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
          (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) *
        virtualActionDist π (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2) *
        (if (fun j ↦ (z' j).2.1) =
            sel (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) (fun j ↦ (z' j).2.2.2)
          then 1 else 0) := rfl

section FintypeProps
variable [Fintype S]

/-- Summation identity for `ftvaStateActionMatrix P π sel z`. -/
theorem sum_ftvaStateActionMatrix_mul {N : ℕ} (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (z : FTVAStateAction N S) (G : FTVAStateAction N S → ℝ) :
    ∑ z' : FTVAStateAction N S, ftvaStateActionMatrix P π sel z z' * G z' =
      ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCoupledStateStep P (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
            (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) s' sHat' *
          ∑ aHat' : Fin N → Fin 2, virtualActionDist π sHat' aHat' *
            G (fun j ↦ (s' j, sel s' sHat' aHat' j, sHat' j, aHat' j)) := by
  rw [← (stateActionEquiv N S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sHat' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun aHat' _ ↦ ?_
  rw [Finset.sum_eq_single (sel s' sHat' aHat')]
  · simp [stateActionEquiv, mul_assoc]
  · intro a' _ ha'
    have hne : (fun j ↦ a' j) ≠ sel s' sHat' aHat' := ha'
    simp [stateActionEquiv, hne]
  · intro ha'; exact (ha' (Finset.mem_univ _)).elim

/-- `ftvaStateActionMatrix P π sel` is row-stochastic. -/
theorem isStochasticMatrix_ftvaStateActionMatrix {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsStochasticMatrix (ftvaStateActionMatrix P π sel) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun z z' ↦ mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ coupledArmStep_nonneg hP _ _ _ _ _ _)
    ((isProbDist_virtualActionDist hπ _).nonneg _)) (by split_ifs <;> norm_num), fun z ↦ ?_⟩
  have h1 := sum_ftvaStateActionMatrix_mul P π sel z (fun _ ↦ 1)
  simp_rw [mul_one, (isProbDist_virtualActionDist hπ _).sum_eq_one, mul_one,
    sum_virtual_ftvaCoupledStateStep_eq hP] at h1
  rw [h1, ← Fintype.prod_sum]
  simp_rw [hP.sum_eq_one, Finset.prod_const_one]

/-- Whenever `μ` satisfies `IsFTVAStationaryDist P π ν sel μ`, `ftvaStateActionDist π sel μ` is
stationary for `ftvaStateActionMatrix P π sel`. -/
theorem isStationaryMeasure_ftvaStateActionDist {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    IsStationaryMeasure (ftvaStateActionMatrix P π sel) (ftvaStateActionDist π sel μ) := by
  rw [isStationaryMeasure_iff]; ext z'
  rw [Matrix.vecMul, dotProduct,
    sum_ftvaStateActionDist_mul π sel μ (fun z ↦ ftvaStateActionMatrix P π sel z z')]
  let s' : Fin N → S := fun j ↦ (z' j).1
  let a' : Fin N → Fin 2 := fun j ↦ (z' j).2.1
  let sHat' : Fin N → S := fun j ↦ (z' j).2.2.1
  let aHat' : Fin N → Fin 2 := fun j ↦ (z' j).2.2.2
  let c : ℝ := virtualActionDist π sHat' aHat' * (if a' = sel s' sHat' aHat' then 1 else 0)
  have hstep (s sHat : Fin N → S) (aHat : Fin N → Fin 2) :
      ftvaStateActionMatrix P π sel (fun j ↦ (s j, sel s sHat aHat j, sHat j, aHat j)) z' =
        ftvaCoupledStateStep P s (sel s sHat aHat) sHat aHat s' sHat' * c := by
    rw [ftvaStateActionMatrix_apply]; dsimp only [s', a', sHat', aHat', c]; ring
  simp_rw [hstep, Finset.mul_sum]
  have hjoint :
      ∑ s : Fin N → S, ∑ sHat : Fin N → S, μ (s, sHat) *
          ∑ aHat : Fin N → Fin 2, virtualActionDist π sHat aHat *
            ftvaCoupledStateStep P s (sel s sHat aHat) sHat aHat s' sHat' = μ (s', sHat') := by
    rw [← Fintype.sum_prod_type (f := fun ssHat : (Fin N → S) × (Fin N → S) ↦
      μ ssHat * ∑ aHat : Fin N → Fin 2, virtualActionDist π ssHat.2 aHat *
        ftvaCoupledStateStep P ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat s' sHat')]
    simpa only [Matrix.vecMul, dotProduct, ftvaJointMatrix_apply] using
      congrFun hμ.isStationaryMeasure (s', sHat')
  have hpull :
      ∑ x : Fin N → S, ∑ x_1 : Fin N → S, ∑ i : Fin N → Fin 2,
          μ (x, x_1) * (virtualActionDist π x_1 i *
            (ftvaCoupledStateStep P x (sel x x_1 i) x_1 i s' sHat' * c)) =
        (∑ x : Fin N → S, ∑ x_1 : Fin N → S, μ (x, x_1) *
          ∑ i : Fin N → Fin 2, virtualActionDist π x_1 i *
            ftvaCoupledStateStep P x (sel x x_1 i) x_1 i s' sHat') * c := by
    calc ∑ x : Fin N → S, ∑ x_1 : Fin N → S, ∑ i : Fin N → Fin 2,
            μ (x, x_1) * (virtualActionDist π x_1 i *
              (ftvaCoupledStateStep P x (sel x x_1 i) x_1 i s' sHat' * c))
        = ∑ x : Fin N → S, ∑ x_1 : Fin N → S,
            (μ (x, x_1) * ∑ i : Fin N → Fin 2,
              virtualActionDist π x_1 i *
                ftvaCoupledStateStep P x (sel x x_1 i) x_1 i s' sHat') * c := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by simp_rw [← Finset.sum_mul]
  rw [hpull, hjoint, ftvaStateActionDist_apply]
  dsimp only [s', a', sHat', aHat', c]; ring

/-- Post-start `k`-step disagreement-period survival probability of arm `i` from `z`. -/
@[expose]
def armDisagreeSurv {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) : ℕ → FTVAStateAction N S → ℝ
  | 0, _ => 1
  | k + 1, z => ∑ z' : FTVAStateAction N S, ftvaStateActionMatrix P π sel z z' *
      (if z' i ∈ disagreeTermSet S then 0 else armDisagreeSurv P π sel i k z')

@[simp, grind =]
lemma armDisagreeSurv_zero {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (z : FTVAStateAction N S) : armDisagreeSurv P π sel i 0 z = 1 := rfl

@[simp, grind =]
lemma armDisagreeSurv_succ {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) :
    armDisagreeSurv P π sel i (k + 1) z = ∑ z' : FTVAStateAction N S,
      ftvaStateActionMatrix P π sel z z' *
        (if z' i ∈ disagreeTermSet S then 0 else armDisagreeSurv P π sel i k z') := rfl

/-- `armDisagreeSurv P π sel i k z` is nonnegative. -/
theorem armDisagreeSurv_nonneg {N : ℕ} {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) : 0 ≤ armDisagreeSurv P π sel i k z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [armDisagreeSurv_succ]
    refine Finset.sum_nonneg fun z' _ ↦
      mul_nonneg ((isStochasticMatrix_ftvaStateActionMatrix hP hπ sel).nonneg z z') ?_
    split_ifs; exacts [le_rfl, ih z']

/-- If `z i ∈ syncSet S`, coupled state transitions force `z' i ∈ disagreeTermSet S`, so
`armDisagreeSurv P π sel i (k + 1) z = 0`. -/
theorem armDisagreeSurv_succ_eq_zero_of_mem_syncSet {N : ℕ} (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) {z : FTVAStateAction N S} (hz : z i ∈ syncSet S) :
    armDisagreeSurv P π sel i (k + 1) z = 0 := by
  rw [armDisagreeSurv_succ]
  refine Finset.sum_eq_zero fun z' _ ↦ ?_
  by_cases hterm : z' i ∈ disagreeTermSet S
  · simp [hterm]
  · have hneq : (z' i).1 ≠ (z' i).2.2.1 := ((notMem_disagreeTermSet_iff (z' i)).mp hterm).2
    have hprod0 : ftvaCoupledStateStep P (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
        (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2)
        (fun j ↦ (z' j).1) (fun j ↦ (z' j).2.2.1) = 0 := by
      rw [ftvaCoupledStateStep_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [coupledArmStep_apply]; simp [hz.1, hz.2, hneq]
    rw [ftvaStateActionMatrix_apply, hprod0, zero_mul, zero_mul, zero_mul]

/-- Stationary expected sum of lengths of disagreement periods initiated per step across all `N`
arms. -/
@[expose]
noncomputable def totalDisagreePeriodWork {N : ℕ} (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ i : Fin N, ∑' k : ℕ, ∑ z : FTVAStateAction N S,
    ftvaStateActionDist π sel μ z *
      (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0)

lemma totalDisagreePeriodWork_def {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : totalDisagreePeriodWork P π sel μ =
      ∑ i : Fin N, ∑' k : ℕ, ∑ z : FTVAStateAction N S,
        ftvaStateActionDist π sel μ z *
          (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0) := rfl

/-- `totalDisagreePeriodWork P π sel μ` is nonnegative. -/
theorem totalDisagreePeriodWork_nonneg {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ totalDisagreePeriodWork P π sel μ := by
  rw [totalDisagreePeriodWork_def]
  have hprob := isProbDist_ftvaStateActionDist hπ sel hμ
  refine Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hprob.nonneg z) ?_
  split_ifs; exacts [armDisagreeSurv_nonneg hP hπ sel i k z, le_rfl]

/-- Palm/excursion long-run average length $D_{\mathrm{avg}}$ of disagreement periods under
`FTVA`. -/
@[expose]
noncomputable def avgDisagreePeriodLen {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ) (B : ℕ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  if avgDisagreeRate (N := N) ν π B = 0 then 0
  else totalDisagreePeriodWork P π sel μ / avgDisagreeRate (N := N) ν π B

lemma avgDisagreePeriodLen_def {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ) (B : ℕ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : avgDisagreePeriodLen P π ν B sel μ =
      (if avgDisagreeRate (N := N) ν π B = 0 then 0
      else totalDisagreePeriodWork P π sel μ / avgDisagreeRate (N := N) ν π B) := rfl

/-- Stationary expected number of action-disagreement events per step equals
`avgDisagreeRate ν π B`. -/
theorem sum_ftvaStateActionDist_disagree_eq_avgDisagreeRate {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    (∑ i : Fin N, ∑ z : FTVAStateAction N S,
        ftvaStateActionDist π sel μ z * (if (z i).2.1 ≠ (z i).2.2.2 then (1 : ℝ) else 0)) =
      avgDisagreeRate (N := N) ν π B := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [sum_ftvaStateActionDist_mul]
  have hcard (s sHat : Fin N → S) (aHat : Fin N → Fin 2) :
      (∑ i : Fin N, if sel s sHat aHat i ≠ aHat i then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun i : Fin N ↦ sel s sHat aHat i ≠ aHat i).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hcard, sum_card_disagree_eq_instDisagreeRate π B _ _ (fun aHat ↦ hsel _ _ aHat)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hμ.sum_real_eq_prodStateDist, prodStateDist_apply,
    ← avgDisagreeRate_def]

end FintypeProps
end MatrixAndSurv

section DisagreePeriodEndMeas
variable {S : Type*} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Measurability of `disagreePeriodEnd S` projected to arm `i`. -/
theorem measurable_disagreePeriodEnd_arm {N : ℕ} (i : Fin N) (tBegin : ℕ) :
    Measurable (fun ω : ℕ → FTVAStateAction N S ↦ disagreePeriodEnd S (fun t ↦ ω t i) tBegin) := by
  have hproj : Measurable (fun ω : ℕ → FTVAStateAction N S ↦ fun t ↦ ω t i) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply i).comp (measurable_pi_apply t)
  exact (isStoppingTime_disagreePeriodEnd (S := S) tBegin).measurable'.comp hproj
end DisagreePeriodEndMeas

section SamplePathLaw
variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Discrete measure on `FTVAStateAction N S` associated with `ftvaStateActionDist π sel μ`. -/
@[expose]
noncomputable def ftvaStateActionMeasure {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : Measure (FTVAStateAction N S) :=
  ∑ z : FTVAStateAction N S, ENNReal.ofReal (ftvaStateActionDist π sel μ z) • Measure.dirac z

lemma ftvaStateActionMeasure_def {N : ℕ} (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ftvaStateActionMeasure π sel μ =
      ∑ z : FTVAStateAction N S,
        ENNReal.ofReal (ftvaStateActionDist π sel μ z) • Measure.dirac z := rfl

variable [DecidableEq S] [DiscreteMeasurableSpace S]

/-- Canonical Markov kernel associated with `ftvaStateActionMatrix P π sel`. -/
@[expose]
noncomputable def ftvaStateActionKernel {N : ℕ} {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Kernel (FTVAStateAction N S) (FTVAStateAction N S) :=
  Matrix.rowStochastic.toKernel (isStochasticMatrix_ftvaStateActionMatrix hP hπ sel).toRowStochastic

lemma ftvaStateActionKernel_def {N : ℕ} {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ftvaStateActionKernel hP hπ sel = Matrix.rowStochastic.toKernel
      (isStochasticMatrix_ftvaStateActionMatrix hP hπ sel).toRowStochastic := rfl

/-- `ftvaStateActionKernel hP hπ sel` is a Markov kernel. -/
instance isMarkovKernel_ftvaStateActionKernel {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsMarkovKernel (ftvaStateActionKernel hP hπ sel) := by
  rw [ftvaStateActionKernel_def]; infer_instance

@[simp, grind =]
theorem ftvaStateActionKernel_apply_singleton {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (z z' : FTVAStateAction N S) :
    ftvaStateActionKernel hP hπ sel z {z'} =
      ENNReal.ofReal (ftvaStateActionMatrix P π sel z z') := by
  rw [ftvaStateActionKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]; rfl

omit [Fintype S] [MeasurableSpace S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma coe_succ_succ_le_disagreePeriodEnd_zero_iff {N : ℕ} (i : Fin N) (k : ℕ)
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
    rw [h0, add_zero]
    refine iff_of_false (fun hle ↦ ?_) (fun h ↦ h.1 hmem)
    have : k + 2 ≤ 1 := WithTop.coe_le_coe.mp hle; omega
  · rw [hittingAfter_zero_eq_one_of_notMem hmem, ← disagreePeriodEnd_apply]
    simp only [hmem, not_false_eq_true, true_and]
    induction disagreePeriodEnd S (fun t ↦ shift (FTVAStateAction N S) ω t i) 0
        using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      exact WithTop.coe_le_coe.trans
        ((show k + 2 ≤ 1 + m ↔ k + 1 ≤ m by omega).trans WithTop.coe_le_coe.symm)

/-- Under `markovChainLaw (Measure.dirac z) (ftvaStateActionKernel hP hπ sel)`, the probability of
`((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0` equals
`ENNReal.ofReal (armDisagreeSurv P π sel i k z)`. -/
theorem markovChainLaw_coe_succ_le_disagreePeriodEnd_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) :
    markovChainLaw (Measure.dirac z) (ftvaStateActionKernel hP hπ sel)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} =
      ENNReal.ofReal (armDisagreeSurv P π sel i k z) := by
  let κ := ftvaStateActionKernel hP hπ sel
  induction k generalizing z with
  | zero =>
    have huniv : {ω : ℕ → FTVAStateAction N S |
        ((0 + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, zero_add]
      by_contra hnotle
      have h0 := withTop_lt_coe_succ_iff.mp (lt_of_not_ge hnotle)
      obtain ⟨j, ⟨hj1, hj0⟩, -⟩ := (MeasureTheory.hittingAfter_le_iff (i := 0)).mp h0
      omega
    rw [huniv, measure_univ, armDisagreeSurv_zero, ENNReal.ofReal_one]
  | succ k ih =>
    let B : Set (ℕ → FTVAStateAction N S) :=
      {w | (w 0) i ∉ disagreeTermSet S ∧
        ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ w t i) 0}
    have hB_meas : MeasurableSet B :=
      ((DiscreteMeasurableSpace.forall_measurableSet
        {x : LFState S | x ∉ disagreeTermSet S}).preimage
        (by fun_prop : Measurable fun w : ℕ → FTVAStateAction N S ↦ (w 0) i)).inter
        ((measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage
          (measurable_disagreePeriodEnd_arm i 0))
    have hpre : {ω : ℕ → FTVAStateAction N S |
        ((k + 1 + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} =
        (shift (FTVAStateAction N S))^[1] ⁻¹' B := by
      ext ω; exact coe_succ_succ_le_disagreePeriodEnd_zero_iff i k ω
    rw [hpre, ← Measure.map_apply (measurable_shift_iterate 1) hB_meas,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB_meas κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
    have hst := isStochasticMatrix_ftvaStateActionMatrix hP hπ sel
    rw [armDisagreeSurv_succ, ENNReal.ofReal_sum_of_nonneg fun z' _ ↦
      mul_nonneg (hst.nonneg z z')
        (by split_ifs; exacts [le_rfl, armDisagreeSurv_nonneg hP hπ sel i k z'])]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [ENNReal.ofReal_mul (hst.nonneg z z'),
      show κ z {z'} = ENNReal.ofReal (ftvaStateActionMatrix P π sel z z') from
        ftvaStateActionKernel_apply_singleton hP hπ sel z z',
      mul_comm _ (ENNReal.ofReal (ftvaStateActionMatrix P π sel z z'))]
    congr 1; rw [Kernel.markovChainKernel_apply]
    by_cases hterm : z' i ∈ disagreeTermSet S
    · simp only [hterm, ↓reduceIte, ENNReal.ofReal_zero]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self z'] with w hw hmem
      exact (hw ▸ hmem.1) hterm
    · simp only [hterm, ↓reduceIte, ← ih z']
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [κ.ae_eval_zero_eq_self z'] with w hw
      exact ⟨fun hmem ↦ hmem.2, fun hmem ↦ ⟨hw.symm ▸ hterm, hmem⟩⟩

/-- Sample-path `markovChainLaw` meaning of `armDisagreeSurv P π sel i k z`. -/
theorem armDisagreeSurv_eq_toReal_markovChainLaw {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (z : FTVAStateAction N S) :
    armDisagreeSurv P π sel i k z =
      (markovChainLaw (Measure.dirac z) (ftvaStateActionKernel hP hπ sel)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0}).toReal := by
  rw [markovChainLaw_coe_succ_le_disagreePeriodEnd_eq hP hπ sel i k z,
    ENNReal.toReal_ofReal (armDisagreeSurv_nonneg hP hπ sel i k z)]

end SamplePathLaw
end StateActionChain

end Papers.arxiv_2306_00196
