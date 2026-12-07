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

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Papers.arxiv_2306_00196.SingleArmRelaxation
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# `Follow-the-Virtual-Advice` (`FTVA`), Virtual Independence, and Disagreement Rates

This module formalizes the `Follow-the-Virtual-Advice` (`FTVA`) action selection and coupled
transition mechanism (Algorithm 1), conditional virtual independence and
product-stationarity preservation (Lemma 1), and the
instantaneous and long-run average disagreement rate bounds (Lemma 3) from Section 3.2 and
Appendix E of `arXiv:2306.00196v3`:

1. **Action selection in Algorithm 1**: `IsFTVAActionSelection`,
   `ftvaActionSelect`, `isFTVAActionSelection_ftvaActionSelect`, and the exact action-disagreement
   identity `card_disagree_eq_abs_sub`.
2. **Virtual process distributions and coupled transitions**: `virtualActionDist`, `prodStateDist`,
   `prodStateActionDist`, `coupledArmStep`, `ftvaCoupledStateStep`,
   `sum_real_ftvaCoupledStateStep_eq`, `sum_prodStateDist_ftvaCoupledStateStep_eq`, and
   `sum_prodStateActionDist_ftvaCoupledStateStep_eq`.
3. **Instantaneous and average disagreement rate bounds**:
   `instDisagreeRate`, `sum_card_disagree_eq_instDisagreeRate`, `avgDisagreeRate`,
   `avgDisagreeRate_sq_le`, and `avgDisagreeRate_le_half_sqrt`.

## Main declarations

* `Papers.arxiv_2306_00196.IsFTVAActionSelection`,
  `Papers.arxiv_2306_00196.ftvaActionSelect`,
  `Papers.arxiv_2306_00196.isFTVAActionSelection_ftvaActionSelect`,
  `Papers.arxiv_2306_00196.card_disagree_eq_abs_sub`
* `Papers.arxiv_2306_00196.virtualActionDist`, `Papers.arxiv_2306_00196.prodStateDist`,
  `Papers.arxiv_2306_00196.prodStateActionDist`, `Papers.arxiv_2306_00196.coupledArmStep`,
  `Papers.arxiv_2306_00196.ftvaCoupledStateStep`,
  `Papers.arxiv_2306_00196.sum_real_ftvaCoupledStateStep_eq`,
  `Papers.arxiv_2306_00196.sum_prodStateDist_ftvaCoupledStateStep_eq`,
  `Papers.arxiv_2306_00196.sum_prodStateActionDist_ftvaCoupledStateStep_eq`
* `Papers.arxiv_2306_00196.instDisagreeRate`,
  `Papers.arxiv_2306_00196.sum_card_disagree_eq_instDisagreeRate`,
  `Papers.arxiv_2306_00196.avgDisagreeRate`,
  `Papers.arxiv_2306_00196.avgDisagreeRate_sq_le`,
  `Papers.arxiv_2306_00196.avgDisagreeRate_le_half_sqrt`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`: Algorithm 1.
* `DT-proof-neurips23f.tex`:
  Lemma 1, Eq. (23),
  Eq. (24),
  Eq. (26), Eq. (27),
  Eq. (28).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Budget-Constrained Virtual Action Matching (`FTVA`) -/

section FTVAActionSelection

/-- Action selection rule for `Follow-the-Virtual-Advice`: given virtual actions
`aHat : Fin N → Fin 2` and budget `B`, a real action vector `a : Fin N → Fin 2` activates
exactly `B` arms, choosing a subset of `{i | aHat i = 1}` when `B ≤ ∑ i, (aHat i).val` and a
superset of `{i | aHat i = 1}` otherwise. -/
@[expose]
def IsFTVAActionSelection {N : ℕ} (B : ℕ) (aHat a : Fin N → Fin 2) : Prop :=
  (∑ i : Fin N, (a i).val = B) ∧
    (if B ≤ ∑ i : Fin N, (aHat i).val then
      ∀ i : Fin N, a i = 1 → aHat i = 1 else
      ∀ i : Fin N, aHat i = 1 → a i = 1)

lemma isFTVAActionSelection_def {N : ℕ} (B : ℕ) (aHat a : Fin N → Fin 2) :
    IsFTVAActionSelection B aHat a =
      ((∑ i : Fin N, (a i).val = B) ∧
        (if B ≤ ∑ i : Fin N, (aHat i).val then
          ∀ i : Fin N, a i = 1 → aHat i = 1
        else
          ∀ i : Fin N, aHat i = 1 → a i = 1)) := rfl

@[simp, grind =]
lemma isFTVAActionSelection_iff {N : ℕ} (B : ℕ) (aHat a : Fin N → Fin 2) :
    IsFTVAActionSelection B aHat a ↔
      (∑ i : Fin N, (a i).val = B) ∧
        (if B ≤ ∑ i : Fin N, (aHat i).val then
          ∀ i : Fin N, a i = 1 → aHat i = 1
        else
          ∀ i : Fin N, aHat i = 1 → a i = 1) := Iff.rfl

private lemma fin_two_val_eq_ite (x : Fin 2) : x.val = if x = 1 then 1 else 0 := by
  fin_cases x <;> rfl

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- For any binary action vector `a : Fin N → Fin 2`, the sum of `(a i).val` equals the number of
arms with `a i = 1`. -/
theorem sum_val_eq_card_filter_one {N : ℕ} (a : Fin N → Fin 2) :
    ∑ i : Fin N, (a i).val = (Finset.univ.filter fun i : Fin N ↦ a i = 1).card := by
  simp_rw [fin_two_val_eq_ite, Finset.card_filter]

private lemma card_filter_one_add_card_filter_zero {N : ℕ} (a : Fin N → Fin 2) :
    (Finset.univ.filter fun i : Fin N ↦ a i = 1).card +
      (Finset.univ.filter fun i : Fin N ↦ a i = 0).card = N := by
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_fin N
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (fin_two_cases (a i)).symm
  · refine Finset.disjoint_left.mpr fun i h1 h0 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0; omega

/-- Existence of an active-arm subset of cardinality `B` (whenever `B ≤ N`) respecting the
`Follow-the-Virtual-Advice` subset/superset selection rule. -/
theorem exists_ftvaActiveFinset {N : ℕ} (B : ℕ) (aHat : Fin N → Fin 2) :
    ∃ A : Finset (Fin N),
      (B ≤ N → A.card = B) ∧
        (B ≤ ∑ i : Fin N, (aHat i).val →
          ∀ i ∈ A, aHat i = 1) ∧
        (¬ B ≤ ∑ i : Fin N, (aHat i).val →
          ∀ i : Fin N, aHat i = 1 → i ∈ A) := by
  let S₁ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ aHat i = 1
  let S₀ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ aHat i = 0
  rw [sum_val_eq_card_filter_one]
  by_cases hB : B ≤ S₁.card
  · obtain ⟨A, hAS₁, hAcard⟩ := Finset.exists_subset_card_eq hB
    refine ⟨A, fun _ ↦ hAcard, fun _ i hi ↦ (Finset.mem_filter.mp (hAS₁ hi)).2,
      fun hnot ↦ (hnot hB).elim⟩
  · by_cases hBN : B ≤ N
    · have htot : S₁.card + S₀.card = N := card_filter_one_add_card_filter_zero aHat
      have hsub_le : B - S₁.card ≤ S₀.card := by omega
      obtain ⟨C, hCS₀, hCcard⟩ := Finset.exists_subset_card_eq hsub_le
      have hdisj : Disjoint S₁ C := by
        refine Finset.disjoint_left.mpr fun i hi₁ hiC ↦ ?_
        have hi₀ := hCS₀ hiC
        simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₀
        omega
      refine ⟨S₁ ∪ C, fun _ ↦ ?_, fun hle ↦ (hB hle).elim,
        fun _ i hi ↦ Finset.mem_union_left C (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
      rw [Finset.card_union_of_disjoint hdisj, hCcard]; omega
    · refine ⟨S₁, fun h ↦ (hBN h).elim, fun hle ↦ (hB hle).elim,
        fun _ i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Canonical tie-breaking selector returning a joint action `a : Fin N → Fin 2` that satisfies
`IsFTVAActionSelection B aHat a` whenever `B ≤ N`. -/
@[expose]
noncomputable def ftvaActionSelect {N : ℕ} (B : ℕ) (aHat : Fin N → Fin 2) : Fin N → Fin 2 :=
  fun i ↦ if i ∈ (exists_ftvaActiveFinset B aHat).choose then 1 else 0

lemma ftvaActionSelect_def {N : ℕ} (B : ℕ) (aHat : Fin N → Fin 2) : ftvaActionSelect B aHat =
      fun i ↦ if i ∈ (exists_ftvaActiveFinset B aHat).choose then 1 else 0 := rfl

/-- Whenever `B ≤ N`, `ftvaActionSelect B aHat` satisfies `IsFTVAActionSelection B aHat`. -/
theorem isFTVAActionSelection_ftvaActionSelect {N : ℕ} {B : ℕ} (hBN : B ≤ N)
    (aHat : Fin N → Fin 2) : IsFTVAActionSelection B aHat (ftvaActionSelect B aHat) := by
  have hcard := (exists_ftvaActiveFinset B aHat).choose_spec.1
  have hle_spec := (exists_ftvaActiveFinset B aHat).choose_spec.2.1
  have hgt_spec := (exists_ftvaActiveFinset B aHat).choose_spec.2.2
  have hmem (i : Fin N) :
      ftvaActionSelect B aHat i = 1 ↔ i ∈ (exists_ftvaActiveFinset B aHat).choose := by
    simp [ftvaActionSelect_def]
  have hfilter :
      (Finset.univ.filter fun i : Fin N ↦ ftvaActionSelect B aHat i = 1) =
        (exists_ftvaActiveFinset B aHat).choose := by
    ext i; simp [hmem]
  rw [isFTVAActionSelection_iff, sum_val_eq_card_filter_one (ftvaActionSelect B aHat), hfilter]
  refine ⟨hcard hBN, ?_⟩
  split_ifs with hB
  · exact fun i hi ↦ hle_spec hB i ((hmem i).mp hi)
  · exact fun i hi ↦ (hmem i).mpr (hgt_spec hB i hi)

/-- For any real action vector `a` satisfying `IsFTVAActionSelection B aHat a`, the number of arms
on which `a` and `aHat` disagree equals `|∑ i, (aHat i).val - B|`. -/
theorem card_disagree_eq_abs_sub {N : ℕ} {B : ℕ} {aHat a : Fin N → Fin 2}
    (h : IsFTVAActionSelection B aHat a) :
    (((Finset.univ.filter fun i : Fin N ↦ a i ≠ aHat i).card : ℕ) : ℝ) =
      |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)| := by
  obtain ⟨ha_sum, hdir⟩ := h
  let Sa : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ a i = 1
  let SaHat : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ aHat i = 1
  have hSa_card : Sa.card = B := by rwa [← sum_val_eq_card_filter_one]
  have hSaHat_card : SaHat.card = ∑ i : Fin N, (aHat i).val :=
    (sum_val_eq_card_filter_one aHat).symm
  by_cases hB : B ≤ ∑ i : Fin N, (aHat i).val
  · simp only [hB, ↓reduceIte] at hdir
    have hsub : Sa ⊆ SaHat := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdir i (Finset.mem_filter.mp hi).2⟩
    have hfilter_eq : (Finset.univ.filter fun i : Fin N ↦ a i ≠ aHat i) = SaHat \ Sa := by
      ext i
      simp only [Sa, SaHat, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hdir i
      rcases fin_two_cases (a i) with ha | ha <;>
        rcases fin_two_cases (aHat i) with haHat | haHat <;> simp_all
    rw [hfilter_eq, Finset.card_sdiff_of_subset hsub, hSaHat_card, hSa_card,
      Nat.cast_sub hB, Nat.cast_sum, abs_of_nonneg]; exact sub_nonneg.mpr (by exact_mod_cast hB)
  · simp only [hB, ↓reduceIte] at hdir
    have hle : ∑ i : Fin N, (aHat i).val ≤ B := Nat.le_of_not_le hB
    have hsub : SaHat ⊆ Sa := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdir i (Finset.mem_filter.mp hi).2⟩
    have hfilter_eq : (Finset.univ.filter fun i : Fin N ↦ a i ≠ aHat i) = Sa \ SaHat := by
      ext i
      simp only [Sa, SaHat, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hdir i
      rcases fin_two_cases (a i) with ha | ha <;>
        rcases fin_two_cases (aHat i) with haHat | haHat <;> simp_all
    rw [hfilter_eq, Finset.card_sdiff_of_subset hsub, hSa_card, hSaHat_card,
      Nat.cast_sub hle, Nat.cast_sum, ← abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hle)
end FTVAActionSelection

/-! ### Part 2: Virtual Action Sampling and Coupled State Transitions -/

section VirtualActionAndProductDist
variable {S : Type*}

/-- Conditional distribution $\prod_{i=1}^N \bar{\pi}(\widehat{a}_i \mid \widehat{s}_i)$ of the
virtual action vector `aHat` given virtual states `sHat` under single-armed policy `π`. -/
@[expose]
def virtualActionDist {N : ℕ} (π : Matrix S (Fin 2) ℝ) (sHat : Fin N → S)
    (aHat : Fin N → Fin 2) : ℝ :=
  ∏ i : Fin N, π (sHat i) (aHat i)

lemma virtualActionDist_def {N : ℕ} (π : Matrix S (Fin 2) ℝ) (sHat : Fin N → S) :
    virtualActionDist π sHat = fun aHat ↦ ∏ i : Fin N, π (sHat i) (aHat i) := rfl

@[simp, grind =]
lemma virtualActionDist_apply {N : ℕ} (π : Matrix S (Fin 2) ℝ) (sHat : Fin N → S)
    (aHat : Fin N → Fin 2) : virtualActionDist π sHat aHat = ∏ i : Fin N, π (sHat i) (aHat i) := rfl

/-- For any stochastic policy `π` and virtual state vector `sHat`, `virtualActionDist π sHat` is
a probability distribution on `Fin N → Fin 2`. -/
theorem isProbDist_virtualActionDist {N : ℕ} {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sHat : Fin N → S) : IsProbDist (virtualActionDist π sHat) := by
  rw [isProbDist_iff]
  refine ⟨fun aHat ↦ Finset.prod_nonneg fun i _ ↦ hπ.nonneg (sHat i) (aHat i), ?_⟩
  simp_rw [virtualActionDist_apply]
  rw [← Fintype.prod_sum (fun i a ↦ π (sHat i) a)]
  simp_rw [hπ.row_sum, Finset.prod_const_one]

/-- $N$-fold product state distribution $\prod_{i=1}^N \nu(\widehat{s}_i)$ on `Fin N → S`. -/
@[expose]
def prodStateDist (N : ℕ) (ν : S → ℝ) (sHat : Fin N → S) : ℝ :=
  ∏ i : Fin N, ν (sHat i)

lemma prodStateDist_def (N : ℕ) (ν : S → ℝ) :
    prodStateDist N ν = fun sHat ↦ ∏ i : Fin N, ν (sHat i) := rfl

@[simp, grind =]
lemma prodStateDist_apply (N : ℕ) (ν : S → ℝ) (sHat : Fin N → S) :
    prodStateDist N ν sHat = ∏ i : Fin N, ν (sHat i) := rfl

/-- $N$-fold product state-action distribution $\prod_{i=1}^N \nu(\widehat{s}_i)
\bar{\pi}(\widehat{a}_i \mid \widehat{s}_i)$ on `(Fin N → S) × (Fin N → Fin 2)`. -/
@[expose]
def prodStateActionDist (N : ℕ) (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (saHat : (Fin N → S) × (Fin N → Fin 2)) : ℝ :=
  ∏ i : Fin N, (ν (saHat.1 i) * π (saHat.1 i) (saHat.2 i))

lemma prodStateActionDist_def (N : ℕ) (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    prodStateActionDist N ν π =
      fun saHat ↦ ∏ i : Fin N, (ν (saHat.1 i) * π (saHat.1 i) (saHat.2 i)) := rfl

@[simp, grind =]
lemma prodStateActionDist_apply (N : ℕ) (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (saHat : (Fin N → S) × (Fin N → Fin 2)) : prodStateActionDist N ν π saHat =
      ∏ i : Fin N, (ν (saHat.1 i) * π (saHat.1 i) (saHat.2 i)) := rfl

/-- Factorization of `prodStateActionDist` into `prodStateDist` and `virtualActionDist`. -/
theorem prodStateActionDist_eq_mul (N : ℕ) (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) : prodStateActionDist N ν π (sHat, aHat) =
      prodStateDist N ν sHat * virtualActionDist π sHat aHat := by
  rw [prodStateActionDist_apply, prodStateDist_apply, virtualActionDist_apply,
    Finset.prod_mul_distrib]

/-- Instantaneous disagreement rate $d(\widehat{\mathbf{s}}) = \mathbb{E}[|\sum_{i=1}^N
\widehat{A}_i(t) - B| \mid \widehat{\mathbf{S}}(t) = \widehat{\mathbf{s}}]$ given virtual states
`sHat`. -/
@[expose]
def instDisagreeRate {N : ℕ} (π : Matrix S (Fin 2) ℝ) (B : ℕ) (sHat : Fin N → S) : ℝ :=
  ∑ aHat : Fin N → Fin 2,
    virtualActionDist π sHat aHat * |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)|

lemma instDisagreeRate_def {N : ℕ} (π : Matrix S (Fin 2) ℝ) (B : ℕ) : instDisagreeRate π B =
      fun sHat ↦
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π sHat aHat * |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)| := rfl

@[simp, grind =]
lemma instDisagreeRate_apply {N : ℕ} (π : Matrix S (Fin 2) ℝ) (B : ℕ) (sHat : Fin N → S) :
    instDisagreeRate π B sHat =
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π sHat aHat * |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)| := rfl

/-- **Lemma 3 (Eq. (26)):**
for any action selection rule `sel` satisfying `IsFTVAActionSelection B aHat (sel aHat)`, the
expected number of arms with `sel aHat i ≠ aHat i` given virtual states `sHat` equals
`instDisagreeRate π B sHat`. -/
theorem sum_card_disagree_eq_instDisagreeRate {N : ℕ} (π : Matrix S (Fin 2) ℝ) (B : ℕ)
    (sHat : Fin N → S) (sel : (Fin N → Fin 2) → (Fin N → Fin 2))
    (hsel : ∀ aHat : Fin N → Fin 2, IsFTVAActionSelection B aHat (sel aHat)) :
    ∑ aHat : Fin N → Fin 2,
        virtualActionDist π sHat aHat *
          (((Finset.univ.filter fun i : Fin N ↦ sel aHat i ≠ aHat i).card : ℕ) : ℝ) =
      instDisagreeRate π B sHat := by
  rw [instDisagreeRate_apply]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  rw [card_disagree_eq_abs_sub (hsel aHat)]
end VirtualActionAndProductDist

section CoupledStepDefs
variable {S : Type*} [DecidableEq S]

/-- Single-arm coupled real-and-virtual state transition kernel: when $(s, a) = (\widehat{s},
\widehat{a})$, the virtual next state $\widehat{s}'$ equals the real next state $s' \sim P(s, a,
\cdot)$; otherwise $s'$ and $\widehat{s}'$ are sampled independently. -/
@[expose]
def coupledArmStep (P : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2)
    (s' sHat' : S) : ℝ :=
  if s = sHat ∧ a = aHat then
    if s' = sHat' then P s a s' else 0
  else
    P s a s' * P sHat aHat sHat'

lemma coupledArmStep_def (P : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    coupledArmStep P s a sHat aHat =
      fun s' sHat' ↦
        if s = sHat ∧ a = aHat then
          if s' = sHat' then P s a s' else 0
        else
          P s a s' * P sHat aHat sHat' := rfl

@[simp, grind =]
lemma coupledArmStep_apply (P : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) (sHat : S)
    (aHat : Fin 2) (s' sHat' : S) : coupledArmStep P s a sHat aHat s' sHat' =
      if s = sHat ∧ a = aHat then
        if s' = sHat' then P s a s' else 0
      else
        P s a s' * P sHat aHat sHat' := rfl

/-- $N$-arm product coupled real-and-virtual state transition kernel. -/
@[expose]
def ftvaCoupledStateStep {N : ℕ} (P : S → Fin 2 → S → ℝ) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (s' sHat' : Fin N → S) : ℝ :=
  ∏ i : Fin N, coupledArmStep P (s i) (a i) (sHat i) (aHat i) (s' i) (sHat' i)

lemma ftvaCoupledStateStep_def {N : ℕ} (P : S → Fin 2 → S → ℝ) (s : Fin N → S)
    (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ftvaCoupledStateStep P s a sHat aHat =
      fun s' sHat' ↦
        ∏ i : Fin N, coupledArmStep P (s i) (a i) (sHat i) (aHat i) (s' i) (sHat' i) := rfl

@[simp, grind =]
lemma ftvaCoupledStateStep_apply {N : ℕ} (P : S → Fin 2 → S → ℝ) (s : Fin N → S)
    (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) (s' sHat' : Fin N → S) :
    ftvaCoupledStateStep P s a sHat aHat s' sHat' =
      ∏ i : Fin N, coupledArmStep P (s i) (a i) (sHat i) (aHat i) (s' i) (sHat' i) := rfl
end CoupledStepDefs

section CoupledStepMarginals
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `coupledArmStep` is entrywise nonnegative whenever `P` is an MDP transition kernel. -/
theorem coupledArmStep_nonneg {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    0 ≤ coupledArmStep P s a sHat aHat s' sHat' := by
  rw [coupledArmStep_apply]
  split_ifs
  · exact hP.nonneg s a s'
  · exact le_rfl
  · exact mul_nonneg (hP.nonneg s a s') (hP.nonneg sHat aHat sHat')

/-- Marginalizing `coupledArmStep` over the real next state `s'` recovers the virtual transition
probability `P sHat aHat sHat'`. -/
theorem sum_real_coupledArmStep_eq {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (sHat' : S) :
    ∑ s' : S, coupledArmStep P s a sHat aHat s' sHat' = P sHat aHat sHat' := by
  simp_rw [coupledArmStep_apply]
  split_ifs with h
  · simp [h.1, h.2]
  · rw [← Finset.sum_mul, hP.sum_eq_one s a, one_mul]

/-- Marginalizing `coupledArmStep` over the virtual next state `sHat'` recovers the real
transition probability `P s a s'`. -/
theorem sum_virtual_coupledArmStep_eq {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' : S) :
    ∑ sHat' : S, coupledArmStep P s a sHat aHat s' sHat' = P s a s' := by
  simp_rw [coupledArmStep_apply]
  split_ifs with h
  · simp
  · rw [← Finset.mul_sum, hP.sum_eq_one sHat aHat, mul_one]

/-- Marginalizing `ftvaCoupledStateStep` over the real next state vector `s'` yields the $N$-fold
product virtual transition probability $\prod_{i=1}^N P(\widehat{s}_i, \widehat{a}_i,
\widehat{s}'_i)$. -/
theorem sum_real_ftvaCoupledStateStep_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S)
    (aHat : Fin N → Fin 2) (sHat' : Fin N → S) :
    ∑ s' : Fin N → S, ftvaCoupledStateStep P s a sHat aHat s' sHat' =
      ∏ i : Fin N, P (sHat i) (aHat i) (sHat' i) := by
  simp_rw [ftvaCoupledStateStep_apply]
  rw [← Fintype.prod_sum (fun i u ↦ coupledArmStep P (s i) (a i) (sHat i) (aHat i) u (sHat' i))]
  simp_rw [sum_real_coupledArmStep_eq hP]

/-- Marginalizing `ftvaCoupledStateStep` over the virtual next state vector `sHat'` yields the
$N$-fold product real transition probability $\prod_{i=1}^N P(s_i, a_i, s'_i)$. -/
theorem sum_virtual_ftvaCoupledStateStep_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S)
    (aHat : Fin N → Fin 2) (s' : Fin N → S) :
    ∑ sHat' : Fin N → S, ftvaCoupledStateStep P s a sHat aHat s' sHat' =
      ∏ i : Fin N, P (s i) (a i) (s' i) := by
  simp_rw [ftvaCoupledStateStep_apply]
  rw [← Fintype.prod_sum (fun i u ↦ coupledArmStep P (s i) (a i) (sHat i) (aHat i) (s' i) u)]
  simp_rw [sum_virtual_coupledArmStep_eq hP]

/-- If `ν` is stationary for `mdpPolicyTransitionMatrix P π`, then the product virtual state
distribution `prodStateDist N ν` is preserved after one coupled step of `FTVA(π)`. -/
theorem sum_prodStateDist_ftvaCoupledStateStep_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν) (s : Fin N → S)
    (sel : (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) (sHat' : Fin N → S) :
    ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        prodStateDist N ν sHat * virtualActionDist π sHat aHat *
          ∑ s' : Fin N → S, ftvaCoupledStateStep P s (sel sHat aHat) sHat aHat s' sHat' =
      prodStateDist N ν sHat' := by
  simp_rw [sum_real_ftvaCoupledStateStep_eq hP]
  have hinner (sHat : Fin N → S) :
      ∑ aHat : Fin N → Fin 2,
          prodStateDist N ν sHat * virtualActionDist π sHat aHat *
            (∏ i : Fin N, P (sHat i) (aHat i) (sHat' i)) =
        ∏ i : Fin N, (ν (sHat i) * mdpPolicyTransitionMatrix P π (sHat i) (sHat' i)) := by
    simp_rw [prodStateDist_apply, virtualActionDist_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a ↦ ν (sHat i) * π (sHat i) a * P (sHat i) a (sHat' i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun i u ↦ ν u * mdpPolicyTransitionMatrix P π u (sHat' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := congrFun hstat (sHat' i)
  simpa only [Matrix.vecMul, dotProduct] using hi

/-- If `ν` is stationary for `mdpPolicyTransitionMatrix P π`, then the product virtual
state-action distribution `prodStateActionDist N ν π` is preserved after one coupled step of
`FTVA(π)`. -/
theorem sum_prodStateActionDist_ftvaCoupledStateStep_eq {N : ℕ} {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν) (s : Fin N → S)
    (sel : (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) (sHat' : Fin N → S)
    (aHat' : Fin N → Fin 2) : (∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        prodStateActionDist N ν π (sHat, aHat) *
          ∑ s' : Fin N → S, ftvaCoupledStateStep P s (sel sHat aHat) sHat aHat s' sHat') *
      virtualActionDist π sHat' aHat' =
      prodStateActionDist N ν π (sHat', aHat') := by
  simp_rw [prodStateActionDist_eq_mul]
  rw [sum_prodStateDist_ftvaCoupledStateStep_eq hP hstat s sel sHat']
end CoupledStepMarginals

/-! ### Part 3: Variance and $O(\sqrt{N})$ Bounds on Average Disagreement Rate -/

section DisagreementRateBound
variable {S : Type*} [Fintype S]

/-- If `ν` is a probability distribution on `S`, then `prodStateDist N ν` is a probability
distribution on `Fin N → S`. -/
theorem isProbDist_prodStateDist {N : ℕ} {ν : S → ℝ} (hν : IsProbDist ν) :
    IsProbDist (prodStateDist N ν) := by
  rw [isProbDist_iff]
  refine ⟨fun sHat ↦ Finset.prod_nonneg fun i _ ↦ hν.nonneg (sHat i), ?_⟩
  simp_rw [prodStateDist_apply, ← Fintype.prod_sum, hν.sum_eq_one, Finset.prod_const_one]

/-- Long-run average disagreement rate $\mathbb{E}[d(\widehat{\mathbf{S}}(\infty))]$ under product
stationary virtual state distribution `ν`. -/
@[expose]
def avgDisagreeRate {N : ℕ} (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ) (B : ℕ) : ℝ :=
  ∑ sHat : Fin N → S, (∏ i : Fin N, ν (sHat i)) * instDisagreeRate π B sHat

lemma avgDisagreeRate_def {N : ℕ} (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ) (B : ℕ) :
    avgDisagreeRate (N := N) ν π B =
      ∑ sHat : Fin N → S, (∏ i : Fin N, ν (sHat i)) * instDisagreeRate π B sHat := rfl

/-- `avgDisagreeRate ν π B` is nonnegative whenever `ν` is a probability distribution and `π` is
a stochastic matrix. -/
theorem avgDisagreeRate_nonneg {N : ℕ} {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (B : ℕ) :
    0 ≤ avgDisagreeRate (N := N) ν π B := by
  rw [avgDisagreeRate_def]
  refine Finset.sum_nonneg fun sHat _ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ hν.nonneg (sHat i)) ?_
  rw [instDisagreeRate_apply]
  exact Finset.sum_nonneg fun aHat _ ↦
    mul_nonneg ((isProbDist_virtualActionDist hπ sHat).nonneg aHat) (abs_nonneg _)

/-- Representation of `avgDisagreeRate ν π B` as an expectation under `prodStateActionDist N ν
π`. -/
theorem avgDisagreeRate_eq_sum_prodStateActionDist {N : ℕ} (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (B : ℕ) : avgDisagreeRate (N := N) ν π B =
      ∑ saHat : (Fin N → S) × (Fin N → Fin 2),
        prodStateActionDist N ν π saHat *
          |∑ i : Fin N, ((saHat.2 i).val : ℝ) - (B : ℝ)| := by
  rw [avgDisagreeRate_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  rw [instDisagreeRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  rw [prodStateActionDist_eq_mul, prodStateDist_apply, mul_assoc]

private lemma sq_sum_mul_abs_le_sum_mul_sq {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1) (f : Ω → ℝ) :
    (∑ ω : Ω, p ω * |f ω|) ^ 2 ≤ ∑ ω : Ω, p ω * f ω ^ 2 := by
  have hrew : ∑ ω : Ω, p ω * |f ω| =
      ∑ ω : Ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * |f ω|) :=
    Finset.sum_congr rfl fun ω _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hp_nn ω)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω : Ω ↦ Real.sqrt (p ω)) (fun ω : Ω ↦ Real.sqrt (p ω) * |f ω|)
  have h1 : ∑ ω : Ω, Real.sqrt (p ω) ^ 2 = 1 := by simp_rw [Real.sq_sqrt (hp_nn _), hp_sum]
  have h2 : ∑ ω : Ω, (Real.sqrt (p ω) * |f ω|) ^ 2 = ∑ ω : Ω, p ω * f ω ^ 2 :=
    Finset.sum_congr rfl fun ω _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn ω), sq_abs]
  rw [← hrew, h1, h2, one_mul] at hcs
  exact hcs

private lemma single_arm_centered_first_moment {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ} (hα : ∑ s : S, ν s * π s 1 = α) :
    ∑ s : S, ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - α) = 0 := by
  have hinner (s : S) :
      ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - α) = ν s * π s 1 - α * ν s := by
    rw [Fin.sum_univ_two]
    have hrow : π s 0 + π s 1 = 1 := by simpa only [Fin.sum_univ_two] using hπ.row_sum s
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    linear_combination -α * ν s * hrow
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, hα, hν.sum_eq_one, mul_one, sub_self]

private lemma single_arm_centered_second_moment {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ} (hα : ∑ s : S, ν s * π s 1 = α) :
    ∑ s : S, ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - α) ^ 2 = α * (1 - α) := by
  have hinner (s : S) :
      ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - α) ^ 2 =
        (1 - 2 * α) * (ν s * π s 1) + α ^ 2 * ν s := by
    rw [Fin.sum_univ_two]
    have hrow : π s 0 + π s 1 = 1 := by simpa only [Fin.sum_univ_two] using hπ.row_sum s
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    linear_combination α ^ 2 * ν s * hrow
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, hα, hν.sum_eq_one, mul_one]; ring

private lemma sum_prod_single_factor {N : ℕ} (ν : S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (g : Fin N → S → Fin 2 → ℝ) : ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        (∏ k : Fin N, (ν (sHat k) * π (sHat k) (aHat k))) *
          (∏ k : Fin N, g k (sHat k) (aHat k)) =
      ∏ k : Fin N, ∑ s : S, ∑ a : Fin 2, (ν s * π s a) * g k s a := by
  simp_rw [← Finset.prod_mul_distrib]
  have h1 (sHat : Fin N → S) :
      ∑ aHat : Fin N → Fin 2, ∏ k : Fin N,
          (ν (sHat k) * π (sHat k) (aHat k) * g k (sHat k) (aHat k)) =
        ∏ k : Fin N, ∑ a : Fin 2, (ν (sHat k) * π (sHat k) a * g k (sHat k) a) :=
    (Fintype.prod_sum (fun k a ↦ ν (sHat k) * π (sHat k) a * g k (sHat k) a)).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun k s ↦ ∑ a : Fin 2, ν s * π s a * g k s a)).symm

private lemma sum_single_arm_mass_eq_one {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    ∑ s : S, ∑ a : Fin 2, ν s * π s a = 1 := by
  simp_rw [← Finset.mul_sum, hπ.row_sum, mul_one, hν.sum_eq_one]

private lemma pair_centered_action_expectation {N : ℕ} {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ}
    (hα : ∑ s : S, ν s * π s 1 = α) (i j : Fin N) : ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        (∏ k : Fin N, (ν (sHat k) * π (sHat k) (aHat k))) *
          ((((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α)) =
      if i = j then α * (1 - α) else 0 := by
  let g : Fin N → S → Fin 2 → ℝ := fun k _ a ↦
    (if k = i then ((a.val : ℝ) - α) else 1) * (if k = j then ((a.val : ℝ) - α) else 1)
  have hprod_g (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
      ∏ k : Fin N, g k (sHat k) (aHat k) =
        (((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α) := by
    dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hrew :
      ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
          (∏ k : Fin N, (ν (sHat k) * π (sHat k) (aHat k))) *
            ((((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α)) =
        ∏ k : Fin N, ∑ s : S, ∑ a : Fin 2, (ν s * π s a) * g k s a := by
    rw [← sum_prod_single_factor ν π g]
    refine Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_congr rfl fun aHat _ ↦ ?_
    rw [hprod_g sHat aHat]
  rw [hrew]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]; rw [Finset.prod_eq_single i]
    · simp only [g, ↓reduceIte, ← sq]; exact single_arm_centered_second_moment hν hπ hα
    · intro k _ hki; simp only [g, hki, ↓reduceIte, mul_one]
      exact sum_single_arm_mass_eq_one hν hπ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; simp only [g, ↓reduceIte, hij, mul_one]
    exact single_arm_centered_first_moment hν hπ hα

/-- Under a probability distribution `ν` on `S`, a stochastic policy `π` with active rate
$\sum_s \nu(s) \bar{\pi}(1 \mid s) = \alpha$, and budget $B = \alpha N$, the squared average
disagreement rate is at most $N \alpha (1 - \alpha)$. -/
theorem avgDisagreeRate_sq_le {N B : ℕ} {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ}
    (hα : ∑ s : S, ν s * π s 1 = α) (hB : (B : ℝ) = α * (N : ℝ)) :
    avgDisagreeRate (N := N) ν π B ^ 2 ≤ (N : ℝ) * α * (1 - α) := by
  have hprob : IsProbDist (prodStateActionDist N ν π) := by
    rw [isProbDist_iff]; refine ⟨fun saHat ↦ Finset.prod_nonneg fun i _ ↦
        mul_nonneg (hν.nonneg (saHat.1 i)) (hπ.nonneg (saHat.1 i) (saHat.2 i)), ?_⟩
    rw [Fintype.sum_prod_type]; simp_rw [prodStateActionDist_eq_mul, ← Finset.mul_sum,
      (isProbDist_virtualActionDist hπ _).sum_eq_one, mul_one,
      (isProbDist_prodStateDist hν).sum_eq_one]
  rw [avgDisagreeRate_eq_sum_prodStateActionDist]
  refine (sq_sum_mul_abs_le_sum_mul_sq hprob.nonneg hprob.sum_eq_one _).trans_eq ?_
  have hdev (aHat : Fin N → Fin 2) :
      ∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ) = ∑ i : Fin N, (((aHat i).val : ℝ) - α) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hB, mul_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum]
  have hswap :
      ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
          ∑ i : Fin N, ∑ j : Fin N,
            prodStateActionDist N ν π (sHat, aHat) *
              ((((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α)) =
        ∑ i : Fin N, ∑ j : Fin N,
          ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
            (∏ k : Fin N, (ν (sHat k) * π (sHat k) (aHat k))) *
              ((((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α)) := by
    have h1 :
        ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
            ∑ i : Fin N, ∑ j : Fin N,
              prodStateActionDist N ν π (sHat, aHat) *
                ((((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α)) =
          ∑ i : Fin N, ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2, ∑ j : Fin N,
            prodStateActionDist N ν π (sHat, aHat) *
              ((((aHat i).val : ℝ) - α) * (((aHat j).val : ℝ) - α)) := by
      refine (Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  simp_rw [pair_centered_action_expectation hν hπ hα]
  simp [Finset.sum_ite_eq, mul_assoc]

/-- **Lemma 3 (Eq. (27)):**
under a probability distribution `ν` on `S`, a stochastic policy `π` with active rate
$\sum_s \nu(s) \bar{\pi}(1 \mid s) = \alpha$, and budget $B = \alpha N$, the long-run average
disagreement rate satisfies $\mathbb{E}[d(\widehat{\mathbf{S}}(\infty))] \le \sqrt{N} / 2$. -/
theorem avgDisagreeRate_le_half_sqrt {N B : ℕ} {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ}
    (hα : ∑ s : S, ν s * π s 1 = α) (hB : (B : ℝ) = α * (N : ℝ)) :
    avgDisagreeRate (N := N) ν π B ≤ Real.sqrt (N : ℝ) / 2 := by
  have hsq := avgDisagreeRate_sq_le hν hπ hα hB
  have hα_quad : α * (1 - α) ≤ 1 / 4 := by
    have : 0 ≤ (α - 1 / 2) ^ 2 := sq_nonneg (α - 1 / 2)
    linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq_quarter : avgDisagreeRate (N := N) ν π B ^ 2 ≤ (Real.sqrt (N : ℝ) / 2) ^ 2 := by
    calc avgDisagreeRate (N := N) ν π B ^ 2
        ≤ (N : ℝ) * (α * (1 - α)) := by linarith
      _ ≤ (N : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hα_quad hN_nn
      _ = (Real.sqrt (N : ℝ) / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt hN_nn]; ring
  exact (abs_le_of_sq_le_sq' hsq_quarter (by positivity)).2
end DisagreementRateBound

end Papers.arxiv_2306_00196
