module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananthan Nambiar, Chao Pan, Vishal Rana,
   Mahdi Cheraghchi, João Ribeiro, Sergei Maslov, Olgica Milenkovic, "Semi-Quantitative Group
   Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads",
   arXiv:2307.16352 (v1), https://arxiv.org/abs/2307.16352v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for Semi-Quantitative Group Testing

Foundational definitions and equational API for adaptive and nonadaptive semi-quantitative group
testing (SQGT) in qPCR screening (`arXiv:2307.16352v1`).

## Main declarations

- **Three-bin $Ct$ quantization**: `quantizeCt`, `quantizeCt_def`, `quantizeCt_of_ge`,
  `quantizeCt_of_lt_of_le`, `quantizeCt_of_lt_of_lt`, `quantizeCt_eq_zero_iff`,
  `quantizeCt_eq_two_iff`, `quantizeCt_eq_one_iff`.
- **Permuted group partitions**: `permGroup`, `permGroupIndex`, `permGroup_def`,
  `permGroupIndex_def`, `card_permGroup`, `mem_permGroup_iff`, `permGroupIndex_eq_iff`,
  `mem_permGroup_self`, `permGroup_pairwiseDisjoint`, `biUnion_permGroup`.
- **Two-stage SQGT, Dorfman, and double-pooling protocols**: `isHighRiskPair`,
  `relaxedSqgtIndividualTest`, `sqgtIndividualTest`, `relaxedSqgtTotalTests`, `sqgtTotalTests`,
  `dorfmanIndividualTest`, `dorfmanTotalTests`, `dorfmanTestCount`, `doublePoolIndividualTest`,
  `doublePoolTotalTests`, `doublePoolTestCount`, `IsOrthogonalPartitionPair`.
- **Dilution, calibration curves, and sigmoid FNR**: `hwangTPR`, `hwangTPR1`,
  `hwangTPR1Dilute`, `hwangTPR2`, `hwangTPR2Dilute`, `hwangCondInfectionsGeTwo`,
  `hwangSQGTExpectedCost`, `individualCt`, `groupCt`, `sigmoidFNR`.
- **Variable viral load model**: `ViralLoadStatus`, `viralLoadWeight`, `viralLoadConfigWeight`,
  `variableLoadPoolScore`, `variableLoadExpectedTestsPerIndiv`.
- **Saturated nonadaptive SQGT**: `NonadaptiveSQGTScheme`, `saturatedOutcome`, `schemeOutcome`,
  `schemeErrorProb`.

## Source correspondence

- Main text (Algorithms and Results): two-threshold $Ct$ quantization, two-permutation SQGT
  stratification, Hwang dilution sensitivity, linear-log viral-load $Ct$ calibration curves, and
  logistic FNR model.
- Supplementary Information: binary single- and double-pooling test counts, variable viral-load
  single-pooling expectations, saturated $m$-ary nonadaptive SQGT lower-bound model, and
  Hwang-type SQGT expected cost.

## Formalization Notes

- In Supplementary Information (`Probabilistic SQGT with variable viral load`), the displayed
  formulas for $\mathbb{E}[T/n]$ omit the $1/g$ normalization on the second-stage score-$1$
  pool test term $\lceil \log_2 g \rceil$. Here `variableLoadExpectedTestsPerIndiv` defines the
  exact per-individual expectation from `viralLoadConfigWeight` and `variableLoadPoolScore`,
  and `variableLoadExpectedTestsPerIndiv_eq` records its closed form.
-/

@[expose] public section

namespace Papers.arxiv_2307_16352

/-! ### Three-Bin $Ct$ Quantization -/

section Quantization

/-- Quantize a cycle threshold value `ct` into `{0, 1, 2}` using thresholds `τ₁` and `τ₂`:
score `0` if `τ₂ ≤ ct`, score `2` if `ct ≤ τ₁` (and `ct < τ₂`), and score `1` if
`τ₁ < ct < τ₂`. -/
noncomputable def quantizeCt (τ₁ τ₂ ct : ℝ) : Fin 3 :=
  if τ₂ ≤ ct then 0 else if ct ≤ τ₁ then 2 else 1

/-- Definitional unfolding of `quantizeCt`. -/
lemma quantizeCt_def (τ₁ τ₂ ct : ℝ) :
    quantizeCt τ₁ τ₂ ct = if τ₂ ≤ ct then 0 else if ct ≤ τ₁ then 2 else 1 := rfl

/-- When `τ₂ ≤ ct`, `quantizeCt` assigns score `0`. -/
@[simp] lemma quantizeCt_of_ge {τ₁ τ₂ ct : ℝ} (h : τ₂ ≤ ct) :
    quantizeCt τ₁ τ₂ ct = 0 := by
  simp [quantizeCt_def, h]

/-- When `ct < τ₂` and `ct ≤ τ₁`, `quantizeCt` assigns score `2`. -/
@[simp] lemma quantizeCt_of_lt_of_le {τ₁ τ₂ ct : ℝ} (h₂ : ct < τ₂) (h₁ : ct ≤ τ₁) :
    quantizeCt τ₁ τ₂ ct = 2 := by
  simp [quantizeCt_def, not_le.mpr h₂, h₁]

/-- When `τ₁ < ct` and `ct < τ₂`, `quantizeCt` assigns score `1`. -/
@[simp] lemma quantizeCt_of_lt_of_lt {τ₁ τ₂ ct : ℝ} (h₁ : τ₁ < ct) (h₂ : ct < τ₂) :
    quantizeCt τ₁ τ₂ ct = 1 := by
  simp [quantizeCt_def, not_le.mpr h₂, not_le.mpr h₁]

/-- Characterization of `quantizeCt τ₁ τ₂ ct = 0`. -/
lemma quantizeCt_eq_zero_iff (τ₁ τ₂ ct : ℝ) :
    quantizeCt τ₁ τ₂ ct = 0 ↔ τ₂ ≤ ct := by
  rw [quantizeCt_def]
  split_ifs with h₂ h₁
  · exact iff_of_true rfl h₂
  · exact iff_of_false (by decide) h₂
  · exact iff_of_false (by decide) h₂

/-- Characterization of `quantizeCt τ₁ τ₂ ct = 2`. -/
lemma quantizeCt_eq_two_iff (τ₁ τ₂ ct : ℝ) :
    quantizeCt τ₁ τ₂ ct = 2 ↔ ct < τ₂ ∧ ct ≤ τ₁ := by
  rw [quantizeCt_def]
  split_ifs with h₂ h₁
  · exact iff_of_false (by decide) fun h ↦ (not_le.mpr h.1) h₂
  · exact iff_of_true rfl ⟨lt_of_not_ge h₂, h₁⟩
  · exact iff_of_false (by decide) fun h ↦ h₁ h.2

/-- Characterization of `quantizeCt τ₁ τ₂ ct = 1`. -/
lemma quantizeCt_eq_one_iff (τ₁ τ₂ ct : ℝ) :
    quantizeCt τ₁ τ₂ ct = 1 ↔ τ₁ < ct ∧ ct < τ₂ := by
  rw [quantizeCt_def]
  split_ifs with h₂ h₁
  · exact iff_of_false (by decide) fun h ↦ (not_le.mpr h.2) h₂
  · exact iff_of_false (by decide) fun h ↦ (not_le.mpr h.1) h₁
  · exact iff_of_true rfl ⟨lt_of_not_ge h₁, lt_of_not_ge h₂⟩

end Quantization

/-! ### Permuted Group Partitions -/

section PermGroup

private lemma permGroup_mul_add_lt {m g : ℕ} (i : Fin m) (j : Fin g) :
    i.val * g + j.val < m * g :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * g))
    ((Nat.succ_mul i.val g).symm ▸ Nat.mul_le_mul_right g i.isLt)

/-- The `i`-th group of size `g` induced by a permutation `π` of `m * g` individuals. -/
def permGroup (m g : ℕ) (π : Equiv.Perm (Fin (m * g))) (i : Fin m) :
    Finset (Fin (m * g)) :=
  (Finset.univ : Finset (Fin g)).image fun j ↦
    π ⟨i.val * g + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * g))
      ((Nat.succ_mul i.val g).symm ▸ Nat.mul_le_mul_right g i.isLt)⟩

/-- Definitional unfolding of `permGroup`. -/
lemma permGroup_def (m g : ℕ) (π : Equiv.Perm (Fin (m * g))) (i : Fin m) :
    permGroup m g π i = (Finset.univ : Finset (Fin g)).image fun j ↦
      π ⟨i.val * g + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * g))
        ((Nat.succ_mul i.val g).symm ▸ Nat.mul_le_mul_right g i.isLt)⟩ := rfl

/-- The group index in `Fin m` to which individual `u` belongs under permutation `π`. -/
def permGroupIndex (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) : Fin m :=
  ⟨(π.symm u).val / g, (Nat.div_lt_iff_lt_mul hg).mpr (π.symm u).isLt⟩

/-- Definitional unfolding of `permGroupIndex`. -/
lemma permGroupIndex_def (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) :
    permGroupIndex m g hg π u =
      ⟨(π.symm u).val / g, (Nat.div_lt_iff_lt_mul hg).mpr (π.symm u).isLt⟩ := rfl

/-- Value of `permGroupIndex` in `ℕ`. -/
@[simp] lemma val_permGroupIndex (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) :
    (permGroupIndex m g hg π u).val = (π.symm u).val / g := rfl

/-- Every permuted group has cardinality `g`. -/
@[simp] lemma card_permGroup (m g : ℕ) (π : Equiv.Perm (Fin (m * g))) (i : Fin m) :
    (permGroup m g π i).card = g := by
  rw [permGroup_def, Finset.card_image_of_injective]
  · exact Finset.card_fin g
  · intro j₁ j₂ hEq
    have h1 := congrArg Fin.val (π.injective hEq)
    exact Fin.ext (Nat.add_left_cancel h1)

/-- Membership characterization for `permGroup`. -/
lemma mem_permGroup_iff {m g : ℕ} {π : Equiv.Perm (Fin (m * g))} {i : Fin m}
    {u : Fin (m * g)} :
    u ∈ permGroup m g π i ↔ ∃ j : Fin g, (π.symm u).val = i.val * g + j.val := by
  rw [permGroup_def, Finset.mem_image]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    have h1 : π.symm u = ⟨i.val * g + j.val, permGroup_mul_add_lt i j⟩ :=
      (Equiv.symm_apply_eq π).mpr hj.symm
    exact congrArg Fin.val h1
  · rintro ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    calc π ⟨i.val * g + j.val, permGroup_mul_add_lt i j⟩
        = π (π.symm u) := congrArg π (Fin.ext hj.symm)
      _ = u := π.apply_symm_apply u

/-- `permGroupIndex` identifies the unique permuted group containing `u`. -/
@[simp] lemma permGroupIndex_eq_iff {m g : ℕ} (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) (i : Fin m) :
    permGroupIndex m g hg π u = i ↔ u ∈ permGroup m g π i := by
  rw [mem_permGroup_iff, Fin.ext_iff, val_permGroupIndex]
  constructor
  · intro hDiv
    refine ⟨⟨(π.symm u).val % g, Nat.mod_lt _ hg⟩, ?_⟩
    rw [← hDiv, Nat.div_add_mod']
  · rintro ⟨j, hj⟩
    rw [hj, Nat.mul_comm i.val g, Nat.mul_add_div hg, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Every individual belongs to its own `permGroupIndex` group. -/
@[simp] lemma mem_permGroup_self {m g : ℕ} (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) :
    u ∈ permGroup m g π (permGroupIndex m g hg π u) :=
  (permGroupIndex_eq_iff hg π u _).mp rfl

/-- Distinct indices yield disjoint permuted groups. -/
lemma permGroup_pairwiseDisjoint (m g : ℕ) (π : Equiv.Perm (Fin (m * g))) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (permGroup m g π) := by
  intro i₁ _ i₂ _ hNe
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  have hg : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 u
  have h1 := (permGroupIndex_eq_iff hg π u i₁).mpr hu₁
  have h2 := (permGroupIndex_eq_iff hg π u i₂).mpr hu₂
  exact hNe (h1.symm.trans h2)

/-- The permuted groups partition `Finset.univ`. -/
@[simp] lemma biUnion_permGroup (m g : ℕ) (π : Equiv.Perm (Fin (m * g))) :
    Finset.univ.biUnion (permGroup m g π) = Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have hg : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 u
  exact ⟨permGroupIndex m g hg π u, mem_permGroup_self hg π u⟩

end PermGroup

/-! ### Two-Stage SQGT, Dorfman, and Double-Pooling Protocols -/

section TestingProtocols

/-- Predicate testing whether a pair of quantized group scores `(a, b)` lies in the high-risk
set `{(1, 2), (2, 1), (2, 2)}`. -/
def isHighRiskPair (a b : Fin 3) : Bool :=
  (a == 1 && b == 2) || (a == 2 && b == 1) || (a == 2 && b == 2)

/-- Definitional unfolding of `isHighRiskPair`. -/
lemma isHighRiskPair_def (a b : Fin 3) :
    isHighRiskPair a b = ((a == 1 && b == 2) || (a == 2 && b == 1) || (a == 2 && b == 2)) := rfl

/-- Characterization of `isHighRiskPair`. -/
@[simp] lemma isHighRiskPair_iff (a b : Fin 3) :
    isHighRiskPair a b = true ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
  revert a b
  decide

/-- Any pair `(0, b)` is not high-risk. -/
@[simp] lemma isHighRiskPair_zero_left (b : Fin 3) : isHighRiskPair 0 b = false := by
  revert b
  decide

/-- Any pair `(a, 0)` is not high-risk. -/
@[simp] lemma isHighRiskPair_zero_right (a : Fin 3) : isHighRiskPair a 0 = false := by
  revert a
  decide

/-- Pair `(1, 1)` is not high-risk. -/
@[simp] lemma isHighRiskPair_one_one : isHighRiskPair 1 1 = false := rfl

/-- Pair `(1, 2)` is high-risk. -/
@[simp] lemma isHighRiskPair_one_two : isHighRiskPair 1 2 = true := rfl

/-- Pair `(2, 1)` is high-risk. -/
@[simp] lemma isHighRiskPair_two_one : isHighRiskPair 2 1 = true := rfl

/-- Pair `(2, 2)` is high-risk. -/
@[simp] lemma isHighRiskPair_two_two : isHighRiskPair 2 2 = true := rfl

/-- Stage-2 individual retesting decision under the relaxed SQGT protocol: retest `u`
individually iff both of its Stage-1 group scores are nonzero (`∈ {1, 2}`). -/
def relaxedSqgtIndividualTest (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g)) : Bool :=
  s₁ (permGroupIndex m g hg π₁ u) != 0 && s₂ (permGroupIndex m g hg π₂ u) != 0

/-- Definitional unfolding of `relaxedSqgtIndividualTest`. -/
lemma relaxedSqgtIndividualTest_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g)) :
    relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u =
      (s₁ (permGroupIndex m g hg π₁ u) != 0 && s₂ (permGroupIndex m g hg π₂ u) != 0) := rfl

/-- Characterization of `relaxedSqgtIndividualTest`. -/
@[simp] lemma relaxedSqgtIndividualTest_iff (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g)) :
    relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true ↔
      s₁ (permGroupIndex m g hg π₁ u) ≠ 0 ∧ s₂ (permGroupIndex m g hg π₂ u) ≠ 0 := by
  simp [relaxedSqgtIndividualTest_def]

/-- Stage-2 individual retesting decision under the standard two-stage SQGT protocol:
retest `u` if both group scores are nonzero, or if `u` has score pair `(2, 0)` (resp. `(0, 2)`)
and no member of its score-`2` group has a high-risk pair in `{(1, 2), (2, 1), (2, 2)}`. -/
def sqgtIndividualTest (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g)) : Bool :=
  let i := permGroupIndex m g hg π₁ u
  let j := permGroupIndex m g hg π₂ u
  if s₁ i != 0 && s₂ j != 0 then true
  else if s₁ i == 2 && s₂ j == 0 then
    decide (∀ v ∈ permGroup m g π₁ i,
      ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v)) (s₂ (permGroupIndex m g hg π₂ v)))
  else if s₁ i == 0 && s₂ j == 2 then
    decide (∀ v ∈ permGroup m g π₂ j,
      ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v)) (s₂ (permGroupIndex m g hg π₂ v)))
  else false

/-- Definitional unfolding of `sqgtIndividualTest`. -/
lemma sqgtIndividualTest_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g)) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u =
      (let i := permGroupIndex m g hg π₁ u
       let j := permGroupIndex m g hg π₂ u
       if s₁ i != 0 && s₂ j != 0 then true
       else if s₁ i == 2 && s₂ j == 0 then
         decide (∀ v ∈ permGroup m g π₁ i,
           ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v)) (s₂ (permGroupIndex m g hg π₂ v)))
       else if s₁ i == 0 && s₂ j == 2 then
         decide (∀ v ∈ permGroup m g π₂ j,
           ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v)) (s₂ (permGroupIndex m g hg π₂ v)))
       else false) := rfl

/-- Characterization of `sqgtIndividualTest`. -/
@[simp] lemma sqgtIndividualTest_iff (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g)) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true ↔
      (s₁ (permGroupIndex m g hg π₁ u) ≠ 0 ∧ s₂ (permGroupIndex m g hg π₂ u) ≠ 0) ∨
      (s₁ (permGroupIndex m g hg π₁ u) = 2 ∧ s₂ (permGroupIndex m g hg π₂ u) = 0 ∧
        ∀ v ∈ permGroup m g π₁ (permGroupIndex m g hg π₁ u),
          ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v))
            (s₂ (permGroupIndex m g hg π₂ v))) ∨
      (s₁ (permGroupIndex m g hg π₁ u) = 0 ∧ s₂ (permGroupIndex m g hg π₂ u) = 2 ∧
        ∀ v ∈ permGroup m g π₂ (permGroupIndex m g hg π₂ u),
          ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v))
            (s₂ (permGroupIndex m g hg π₂ v))) := by
  rw [sqgtIndividualTest_def]
  dsimp only
  split_ifs with h1 h2 h3
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    exact iff_of_true rfl (Or.inl h1)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    simp [h2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    simp [h3]
  · simp only [false_iff, not_or, not_and]
    refine ⟨fun ha hb ↦ h1 (by simp [ha, hb]),
      fun ha hb _ ↦ h2 (by simp [ha, hb]),
      fun ha hb _ ↦ h3 (by simp [ha, hb])⟩

/-- When both group scores are nonzero, `sqgtIndividualTest` returns `true`. -/
@[simp] lemma sqgtIndividualTest_of_ne_zero (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h₁ : s₁ (permGroupIndex m g hg π₁ u) ≠ 0)
    (h₂ : s₂ (permGroupIndex m g hg π₂ u) ≠ 0) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true :=
  (sqgtIndividualTest_iff m g hg π₁ π₂ s₁ s₂ u).mpr (Or.inl ⟨h₁, h₂⟩)

/-- When `u` has score pair `(0, 0)`, `sqgtIndividualTest` returns `false`. -/
@[simp] lemma sqgtIndividualTest_of_zero_zero (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h₁ : s₁ (permGroupIndex m g hg π₁ u) = 0)
    (h₂ : s₂ (permGroupIndex m g hg π₂ u) = 0) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = false := by
  rw [sqgtIndividualTest_def]
  simp [h₁, h₂]

/-- When `u` has score pair `(0, 1)`, `sqgtIndividualTest` returns `false`. -/
@[simp] lemma sqgtIndividualTest_of_zero_one (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h₁ : s₁ (permGroupIndex m g hg π₁ u) = 0)
    (h₂ : s₂ (permGroupIndex m g hg π₂ u) = 1) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = false := by
  rw [sqgtIndividualTest_def]
  simp [h₁, h₂]

/-- When `u` has score pair `(1, 0)`, `sqgtIndividualTest` returns `false`. -/
@[simp] lemma sqgtIndividualTest_of_one_zero (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h₁ : s₁ (permGroupIndex m g hg π₁ u) = 1)
    (h₂ : s₂ (permGroupIndex m g hg π₂ u) = 0) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = false := by
  rw [sqgtIndividualTest_def]
  simp [h₁, h₂]

/-- When `u` has score pair `(2, 0)`, `sqgtIndividualTest` checks whether any member of its
`π₁`-group has a high-risk pair. -/
@[simp] lemma sqgtIndividualTest_of_two_zero (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h₁ : s₁ (permGroupIndex m g hg π₁ u) = 2)
    (h₂ : s₂ (permGroupIndex m g hg π₂ u) = 0) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u =
      decide (∀ v ∈ permGroup m g π₁ (permGroupIndex m g hg π₁ u),
        ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v))
          (s₂ (permGroupIndex m g hg π₂ v))) := by
  rw [sqgtIndividualTest_def]
  simp [h₁, h₂]

/-- When `u` has score pair `(0, 2)`, `sqgtIndividualTest` checks whether any member of its
`π₂`-group has a high-risk pair. -/
@[simp] lemma sqgtIndividualTest_of_zero_two (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h₁ : s₁ (permGroupIndex m g hg π₁ u) = 0)
    (h₂ : s₂ (permGroupIndex m g hg π₂ u) = 2) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u =
      decide (∀ v ∈ permGroup m g π₂ (permGroupIndex m g hg π₂ u),
        ¬ isHighRiskPair (s₁ (permGroupIndex m g hg π₁ v))
          (s₂ (permGroupIndex m g hg π₂ v))) := by
  rw [sqgtIndividualTest_def]
  simp [h₁, h₂]

/-- Every individual retested under relaxed SQGT is also retested under standard SQGT. -/
lemma relaxedSqgtIndividualTest_imp_sqgtIndividualTest (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (u : Fin (m * g))
    (h : relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true) :
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u = true :=
  (sqgtIndividualTest_iff m g hg π₁ π₂ s₁ s₂ u).mpr
    (Or.inl ((relaxedSqgtIndividualTest_iff m g hg π₁ π₂ s₁ s₂ u).mp h))

/-- Total number of tests performed by relaxed SQGT (`2 * m` pooled tests plus Stage-2
individual retests). -/
def relaxedSqgtTotalTests (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) : ℕ :=
  2 * m + (Finset.univ.filter fun u : Fin (m * g) ↦
    relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u).card

/-- Definitional unfolding of `relaxedSqgtTotalTests`. -/
lemma relaxedSqgtTotalTests_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) :
    relaxedSqgtTotalTests m g hg π₁ π₂ s₁ s₂ =
      2 * m + (Finset.univ.filter fun u : Fin (m * g) ↦
        relaxedSqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u).card := rfl

/-- When all group scores are `0`, relaxed SQGT performs only the `2 * m` Stage-1 tests. -/
@[simp] lemma relaxedSqgtTotalTests_zero_scores (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) :
    relaxedSqgtTotalTests m g hg π₁ π₂ (fun _ ↦ 0) (fun _ ↦ 0) = 2 * m := by
  simp [relaxedSqgtTotalTests_def]

/-- Total number of tests performed by two-stage SQGT (`2 * m` pooled tests plus Stage-2
individual retests). -/
def sqgtTotalTests (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) : ℕ :=
  2 * m + (Finset.univ.filter fun u : Fin (m * g) ↦
    sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u).card

/-- Definitional unfolding of `sqgtTotalTests`. -/
lemma sqgtTotalTests_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Fin 3) :
    sqgtTotalTests m g hg π₁ π₂ s₁ s₂ =
      2 * m + (Finset.univ.filter fun u : Fin (m * g) ↦
        sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u).card := rfl

/-- When all group scores are `0`, two-stage SQGT performs only the `2 * m` Stage-1 tests. -/
@[simp] lemma sqgtTotalTests_zero_scores (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) :
    sqgtTotalTests m g hg π₁ π₂ (fun _ ↦ 0) (fun _ ↦ 0) = 2 * m := by
  simp [sqgtTotalTests_def]

/-- Relaxed SQGT uses at most as many tests as standard two-stage SQGT. -/
lemma relaxedSqgtTotalTests_le_sqgtTotalTests (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) :
    relaxedSqgtTotalTests m g hg π₁ π₂ s₁ s₂ ≤ sqgtTotalTests m g hg π₁ π₂ s₁ s₂ := by
  rw [relaxedSqgtTotalTests_def, sqgtTotalTests_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun u hu ↦ ?_) (2 * m)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact relaxedSqgtIndividualTest_imp_sqgtIndividualTest m g hg π₁ π₂ s₁ s₂ u hu

/-- Stage-2 individual retesting decision under Dorfman's single-pooling protocol. -/
def dorfmanIndividualTest (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (s : Fin m → Bool) (u : Fin (m * g)) : Bool :=
  s (permGroupIndex m g hg π u)

/-- Definitional unfolding of `dorfmanIndividualTest`. -/
lemma dorfmanIndividualTest_def (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (s : Fin m → Bool) (u : Fin (m * g)) :
    dorfmanIndividualTest m g hg π s u = s (permGroupIndex m g hg π u) := rfl

/-- Characterization of `dorfmanIndividualTest`. -/
@[simp] lemma dorfmanIndividualTest_iff (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (s : Fin m → Bool) (u : Fin (m * g)) :
    dorfmanIndividualTest m g hg π s u = true ↔ s (permGroupIndex m g hg π u) = true := Iff.rfl

/-- Total number of tests performed by Dorfman's single-pooling protocol given binary group
outcomes `s`. -/
def dorfmanTotalTests (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (s : Fin m → Bool) : ℕ :=
  m + (Finset.univ.filter fun u : Fin (m * g) ↦ dorfmanIndividualTest m g hg π s u).card

/-- Definitional unfolding of `dorfmanTotalTests`. -/
lemma dorfmanTotalTests_def (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (s : Fin m → Bool) :
    dorfmanTotalTests m g hg π s =
      m + (Finset.univ.filter fun u : Fin (m * g) ↦ dorfmanIndividualTest m g hg π s u).card :=
  rfl

/-- When all groups test negative, Dorfman's protocol performs `m` tests. -/
@[simp] lemma dorfmanTotalTests_false (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g))) :
    dorfmanTotalTests m g hg π (fun _ ↦ false) = m := by
  simp [dorfmanTotalTests_def]

/-- Exact formula `m + g * #{i | s i}` for Dorfman's total test count. -/
lemma dorfmanTotalTests_eq (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (s : Fin m → Bool) :
    dorfmanTotalTests m g hg π s =
      m + g * (Finset.univ.filter fun i : Fin m ↦ s i).card := by
  rw [dorfmanTotalTests_def]
  congr 1
  have hFilt : (Finset.univ.filter fun u : Fin (m * g) ↦ dorfmanIndividualTest m g hg π s u) =
      (Finset.univ.filter fun i : Fin m ↦ s i).biUnion (permGroup m g π) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      dorfmanIndividualTest_iff, ← permGroupIndex_eq_iff hg π u]
    exact ⟨fun h ↦ ⟨permGroupIndex m g hg π u, h, rfl⟩, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
  rw [hFilt, Finset.card_biUnion (s := Finset.univ.filter fun i : Fin m ↦ s i)
    (t := permGroup m g π) (fun i₁ _ i₂ _ hNe ↦
      permGroup_pairwiseDisjoint m g π
        (Finset.mem_coe.mpr (Finset.mem_univ i₁))
        (Finset.mem_coe.mpr (Finset.mem_univ i₂)) hNe)]
  simp [card_permGroup, mul_comm]

/-- Total number of tests performed by noiseless Dorfman single-pooling on an infected subset
`infected`. -/
def dorfmanTestCount (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (infected : Finset (Fin (m * g))) : ℕ :=
  dorfmanTotalTests m g hg π fun i ↦ decide (permGroup m g π i ∩ infected).Nonempty

/-- Definitional unfolding of `dorfmanTestCount`. -/
lemma dorfmanTestCount_def (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (infected : Finset (Fin (m * g))) :
    dorfmanTestCount m g hg π infected =
      dorfmanTotalTests m g hg π fun i ↦ decide (permGroup m g π i ∩ infected).Nonempty := rfl

/-- When no individual is infected, noiseless Dorfman pooling performs `m` tests. -/
@[simp] lemma dorfmanTestCount_empty (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g))) :
    dorfmanTestCount m g hg π ∅ = m := by
  simp [dorfmanTestCount_def]

/-- Exact formula for noiseless Dorfman pooling in terms of infected groups. -/
lemma dorfmanTestCount_eq (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (infected : Finset (Fin (m * g))) :
    dorfmanTestCount m g hg π infected =
      m + g * (Finset.univ.filter fun i : Fin m ↦
        (permGroup m g π i ∩ infected).Nonempty).card := by
  rw [dorfmanTestCount_def, dorfmanTotalTests_eq]
  simp

private lemma inter_singleton_nonempty_iff {α : Type*} [DecidableEq α]
    (s : Finset α) (u : α) :
    (s ∩ {u}).Nonempty ↔ u ∈ s := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hu ↦ ⟨u, Finset.mem_inter.mpr ⟨hu, Finset.mem_singleton_self u⟩⟩⟩
  rw [Finset.mem_inter, Finset.mem_singleton] at hx
  exact hx.2 ▸ hx.1

/-- On a single infected individual, noiseless Dorfman pooling performs `m + g` tests. -/
@[simp] lemma dorfmanTestCount_singleton (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) :
    dorfmanTestCount m g hg π {u} = m + g := by
  rw [dorfmanTestCount_eq]
  have hFilt : (Finset.univ.filter fun i : Fin m ↦ (permGroup m g π i ∩ {u}).Nonempty) =
      {permGroupIndex m g hg π u} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inter_singleton_nonempty_iff,
      ← permGroupIndex_eq_iff hg π u i, Finset.mem_singleton, eq_comm]
  rw [hFilt, Finset.card_singleton, mul_one]

/-- Stage-2 individual retesting decision under binary double-pooling. -/
def doublePoolIndividualTest (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Bool) (u : Fin (m * g)) : Bool :=
  s₁ (permGroupIndex m g hg π₁ u) && s₂ (permGroupIndex m g hg π₂ u)

/-- Definitional unfolding of `doublePoolIndividualTest`. -/
lemma doublePoolIndividualTest_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Bool) (u : Fin (m * g)) :
    doublePoolIndividualTest m g hg π₁ π₂ s₁ s₂ u =
      (s₁ (permGroupIndex m g hg π₁ u) && s₂ (permGroupIndex m g hg π₂ u)) := rfl

/-- Characterization of `doublePoolIndividualTest`. -/
@[simp] lemma doublePoolIndividualTest_iff (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Bool) (u : Fin (m * g)) :
    doublePoolIndividualTest m g hg π₁ π₂ s₁ s₂ u = true ↔
      s₁ (permGroupIndex m g hg π₁ u) = true ∧ s₂ (permGroupIndex m g hg π₂ u) = true := by
  simp [doublePoolIndividualTest_def]

/-- Total number of tests performed by binary double-pooling given binary group outcomes `s₁`
and `s₂`. -/
def doublePoolTotalTests (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Bool) : ℕ :=
  2 * m + (Finset.univ.filter fun u : Fin (m * g) ↦
    doublePoolIndividualTest m g hg π₁ π₂ s₁ s₂ u).card

/-- Definitional unfolding of `doublePoolTotalTests`. -/
lemma doublePoolTotalTests_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (s₁ s₂ : Fin m → Bool) :
    doublePoolTotalTests m g hg π₁ π₂ s₁ s₂ =
      2 * m + (Finset.univ.filter fun u : Fin (m * g) ↦
        doublePoolIndividualTest m g hg π₁ π₂ s₁ s₂ u).card := rfl

/-- When all groups test negative, binary double-pooling performs `2 * m` tests. -/
@[simp] lemma doublePoolTotalTests_false (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) :
    doublePoolTotalTests m g hg π₁ π₂ (fun _ ↦ false) (fun _ ↦ false) = 2 * m := by
  simp [doublePoolTotalTests_def]

/-- Total number of tests performed by noiseless binary double-pooling on an infected subset
`infected`. -/
def doublePoolTestCount (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (infected : Finset (Fin (m * g))) : ℕ :=
  doublePoolTotalTests m g hg π₁ π₂
    (fun i ↦ decide (permGroup m g π₁ i ∩ infected).Nonempty)
    (fun j ↦ decide (permGroup m g π₂ j ∩ infected).Nonempty)

/-- Definitional unfolding of `doublePoolTestCount`. -/
lemma doublePoolTestCount_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (infected : Finset (Fin (m * g))) :
    doublePoolTestCount m g hg π₁ π₂ infected =
      doublePoolTotalTests m g hg π₁ π₂
        (fun i ↦ decide (permGroup m g π₁ i ∩ infected).Nonempty)
        (fun j ↦ decide (permGroup m g π₂ j ∩ infected).Nonempty) := rfl

/-- When no individual is infected, noiseless binary double-pooling performs `2 * m` tests. -/
@[simp] lemma doublePoolTestCount_empty (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) :
    doublePoolTestCount m g hg π₁ π₂ ∅ = 2 * m := by
  simp [doublePoolTestCount_def]

/-- Equivalence between relaxed SQGT total tests and double-pooling total tests whenever binary
outcomes indicate nonzero SQGT group scores. -/
lemma relaxedSqgtTotalTests_eq_doublePoolTotalTests (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (s₁ s₂ : Fin m → Fin 3) (b₁ b₂ : Fin m → Bool)
    (h₁ : ∀ i : Fin m, s₁ i ≠ 0 ↔ b₁ i = true)
    (h₂ : ∀ j : Fin m, s₂ j ≠ 0 ↔ b₂ j = true) :
    relaxedSqgtTotalTests m g hg π₁ π₂ s₁ s₂ = doublePoolTotalTests m g hg π₁ π₂ b₁ b₂ := by
  rw [relaxedSqgtTotalTests_def, doublePoolTotalTests_def]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr fun u _ ↦ ?_)
  simp [h₁, h₂]

/-- Two permutations `(π₁, π₂)` form an orthogonal partition pair if every group of `π₁`
intersects every group of `π₂` in at most one individual. -/
def IsOrthogonalPartitionPair {m g : ℕ} (π₁ π₂ : Equiv.Perm (Fin (m * g))) : Prop :=
  ∀ i j : Fin m, (permGroup m g π₁ i ∩ permGroup m g π₂ j).card ≤ 1

/-- Definitional characterization of `IsOrthogonalPartitionPair`. -/
lemma isOrthogonalPartitionPair_def {m g : ℕ} (π₁ π₂ : Equiv.Perm (Fin (m * g))) :
    IsOrthogonalPartitionPair π₁ π₂ ↔
      ∀ i j : Fin m, (permGroup m g π₁ i ∩ permGroup m g π₂ j).card ≤ 1 := Iff.rfl

/-- Simp characterization of `IsOrthogonalPartitionPair`. -/
@[simp] lemma isOrthogonalPartitionPair_iff {m g : ℕ} (π₁ π₂ : Equiv.Perm (Fin (m * g))) :
    IsOrthogonalPartitionPair π₁ π₂ ↔
      ∀ i j : Fin m, (permGroup m g π₁ i ∩ permGroup m g π₂ j).card ≤ 1 := Iff.rfl

/-- Under an orthogonal partition pair, any two elements sharing both a `π₁`-group and a
`π₂`-group are identical. -/
lemma IsOrthogonalPartitionPair.eq_of_mem {m g : ℕ} {π₁ π₂ : Equiv.Perm (Fin (m * g))}
    (hOrth : IsOrthogonalPartitionPair π₁ π₂) {i j : Fin m} {u v : Fin (m * g)}
    (hu₁ : u ∈ permGroup m g π₁ i) (hu₂ : u ∈ permGroup m g π₂ j)
    (hv₁ : v ∈ permGroup m g π₁ i) (hv₂ : v ∈ permGroup m g π₂ j) : u = v :=
  Finset.card_le_one.mp (hOrth i j) u (Finset.mem_inter.mpr ⟨hu₁, hu₂⟩)
    v (Finset.mem_inter.mpr ⟨hv₁, hv₂⟩)

/-- On a single infected individual, noiseless double-pooling with an orthogonal partition pair
uses `2 * m + 1` tests. -/
lemma doublePoolTestCount_singleton_of_orthogonal {m g : ℕ} (hg : 0 < g)
    {π₁ π₂ : Equiv.Perm (Fin (m * g))} (hOrth : IsOrthogonalPartitionPair π₁ π₂)
    (u : Fin (m * g)) :
    doublePoolTestCount m g hg π₁ π₂ {u} = 2 * m + 1 := by
  rw [doublePoolTestCount_def, doublePoolTotalTests_def]
  have hFilt : (Finset.univ.filter fun v : Fin (m * g) ↦
      doublePoolIndividualTest m g hg π₁ π₂
        (fun i ↦ decide (permGroup m g π₁ i ∩ {u}).Nonempty)
        (fun j ↦ decide (permGroup m g π₂ j ∩ {u}).Nonempty) v) = {u} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, doublePoolIndividualTest_iff,
      decide_eq_true_eq, inter_singleton_nonempty_iff, ← permGroupIndex_eq_iff hg,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hOrth.eq_of_mem
        ((permGroupIndex_eq_iff hg π₁ v _).mp rfl)
        ((permGroupIndex_eq_iff hg π₂ v _).mp rfl)
        ((permGroupIndex_eq_iff hg π₁ u _).mp h1)
        ((permGroupIndex_eq_iff hg π₂ u _).mp h2)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [hFilt, Finset.card_singleton]

end TestingProtocols

/-! ### Hwang Dilution Sensitivity, Calibration Curves, and Sigmoid FNR -/

section DilutionAndCtModels

/-- Hwang's group-testing true positive rate `TPR(p, g, d) = p * (1 - (1 - p) ^ (g ^ d))⁻¹`. -/
noncomputable def hwangTPR (p : ℝ) (g : ℕ) (d : ℝ) : ℝ :=
  p * (1 - (1 - p) ^ ((g : ℝ) ^ d))⁻¹

/-- Definitional unfolding of `hwangTPR`. -/
lemma hwangTPR_def (p : ℝ) (g : ℕ) (d : ℝ) :
    hwangTPR p g d = p * (1 - (1 - p) ^ ((g : ℝ) ^ d))⁻¹ := rfl

/-- Without dilution (`d = 0`), `hwangTPR p g 0 = 1` for `p ≠ 0`. -/
@[simp] lemma hwangTPR_zero_dilute {p : ℝ} (hp : p ≠ 0) (g : ℕ) :
    hwangTPR p g 0 = 1 := by
  rw [hwangTPR_def, Real.rpow_zero, Real.rpow_one, sub_sub_cancel, mul_inv_cancel₀ hp]

/-- Undiluted Hwang-type true positive rate for score `1` given a single positive subject in a
group of size `g`. -/
noncomputable def hwangTPR1 (p : ℝ) (g : ℕ) : ℝ :=
  p ^ g / (g * p * (1 - p) ^ (g - 1))

/-- Definitional unfolding of `hwangTPR1`. -/
lemma hwangTPR1_def (p : ℝ) (g : ℕ) :
    hwangTPR1 p g = p ^ g / (g * p * (1 - p) ^ (g - 1)) := rfl

/-- For `g = 1` and `p ≠ 0`, `hwangTPR1 p 1 = 1`. -/
@[simp] lemma hwangTPR1_one {p : ℝ} (hp : p ≠ 0) : hwangTPR1 p 1 = 1 := by
  simp [hwangTPR1_def, div_self hp]

/-- Diluted Hwang-type true positive rate for score `1` with dilution exponent `d`. -/
noncomputable def hwangTPR1Dilute (p : ℝ) (g : ℕ) (d : ℝ) : ℝ :=
  p ^ ((g : ℝ) ^ d) / ((g : ℝ) ^ d * p * (1 - p) ^ ((g : ℝ) ^ d - 1))

/-- Definitional unfolding of `hwangTPR1Dilute`. -/
lemma hwangTPR1Dilute_def (p : ℝ) (g : ℕ) (d : ℝ) :
    hwangTPR1Dilute p g d =
      p ^ ((g : ℝ) ^ d) / ((g : ℝ) ^ d * p * (1 - p) ^ ((g : ℝ) ^ d - 1)) := rfl

/-- Without dilution (`d = 0`), `hwangTPR1Dilute p g 0 = 1` for `p ≠ 0`. -/
@[simp] lemma hwangTPR1Dilute_zero_dilute {p : ℝ} (hp : p ≠ 0) (g : ℕ) :
    hwangTPR1Dilute p g 0 = 1 := by
  rw [hwangTPR1Dilute_def, Real.rpow_zero, Real.rpow_one, sub_self, Real.rpow_zero, one_mul,
    mul_one, div_self hp]

/-- At full dilution (`d = 1`), `hwangTPR1Dilute p g 1 = hwangTPR1 p g` for `1 ≤ g`. -/
@[simp] lemma hwangTPR1Dilute_one_dilute (p : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    hwangTPR1Dilute p g 1 = hwangTPR1 p g := by
  rw [hwangTPR1Dilute_def, hwangTPR1_def, Real.rpow_one, Real.rpow_natCast,
    ← Nat.cast_pred hg, Real.rpow_natCast]

/-- Undiluted Hwang-type true positive rate for score `1` or `2` given at least two positive
subjects in a group of size `g`. -/
noncomputable def hwangTPR2 (p : ℝ) (g : ℕ) : ℝ :=
  p ^ (1 + 2 / (g : ℝ)) / (1 - (1 - p) ^ g - g * p * (1 - p) ^ (g - 1))

/-- Definitional unfolding of `hwangTPR2`. -/
lemma hwangTPR2_def (p : ℝ) (g : ℕ) :
    hwangTPR2 p g = p ^ (1 + 2 / (g : ℝ)) / (1 - (1 - p) ^ g - g * p * (1 - p) ^ (g - 1)) :=
  rfl

/-- For `g = 2` and `p ≠ 0`, `hwangTPR2 p 2 = 1`. -/
@[simp] lemma hwangTPR2_two {p : ℝ} (hp : p ≠ 0) : hwangTPR2 p 2 = 1 := by
  rw [hwangTPR2_def]
  have hExp : (1 : ℝ) + 2 / ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hExp, Real.rpow_natCast]
  have hDen : 1 - (1 - p) ^ 2 - ((2 : ℕ) : ℝ) * p * (1 - p) ^ (2 - 1) = p ^ 2 := by
    push_cast
    ring
  rw [hDen, div_self (pow_ne_zero 2 hp)]

/-- Diluted Hwang-type true positive rate for score `1` or `2` with dilution exponent `d`. -/
noncomputable def hwangTPR2Dilute (p : ℝ) (g : ℕ) (d : ℝ) : ℝ :=
  p ^ (1 + ((g : ℝ) / 2) ^ (-d)) /
    (1 - (1 - p) ^ (2 * ((g : ℝ) / 2) ^ d) -
      2 * ((g : ℝ) / 2) ^ d * p * (1 - p) ^ (2 * ((g : ℝ) / 2) ^ d - 1))

/-- Definitional unfolding of `hwangTPR2Dilute`. -/
lemma hwangTPR2Dilute_def (p : ℝ) (g : ℕ) (d : ℝ) :
    hwangTPR2Dilute p g d =
      p ^ (1 + ((g : ℝ) / 2) ^ (-d)) /
        (1 - (1 - p) ^ (2 * ((g : ℝ) / 2) ^ d) -
          2 * ((g : ℝ) / 2) ^ d * p * (1 - p) ^ (2 * ((g : ℝ) / 2) ^ d - 1)) := rfl

/-- At full dilution (`d = 1`), `hwangTPR2Dilute p g 1 = hwangTPR2 p g` for `1 ≤ g`. -/
@[simp] lemma hwangTPR2Dilute_one_dilute (p : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    hwangTPR2Dilute p g 1 = hwangTPR2 p g := by
  rw [hwangTPR2Dilute_def, hwangTPR2_def, Real.rpow_one, Real.rpow_neg_one, inv_div]
  have h2 : 2 * ((g : ℝ) / 2) = (g : ℝ) := by ring
  rw [h2, Real.rpow_natCast, ← Nat.cast_pred hg, Real.rpow_natCast]

/-- Expected number of infected individuals in a group of size `g` conditioned on having at
least two infected individuals under i.i.d. infection probability `p`. -/
noncomputable def hwangCondInfectionsGeTwo (p : ℝ) (g : ℕ) : ℝ :=
  (p * g * (1 - (1 - p) ^ (g - 1))) / (1 - (1 - p) ^ g - p * g * (1 - p) ^ (g - 1))

/-- Definitional unfolding of `hwangCondInfectionsGeTwo`. -/
lemma hwangCondInfectionsGeTwo_def (p : ℝ) (g : ℕ) :
    hwangCondInfectionsGeTwo p g =
      (p * g * (1 - (1 - p) ^ (g - 1))) / (1 - (1 - p) ^ g - p * g * (1 - p) ^ (g - 1)) :=
  rfl

/-- In a group of size `2`, conditioning on at least two infections yields `2`. -/
@[simp] lemma hwangCondInfectionsGeTwo_two {p : ℝ} (hp : p ≠ 0) :
    hwangCondInfectionsGeTwo p 2 = 2 := by
  rw [hwangCondInfectionsGeTwo_def]
  have hNum : p * ((2 : ℕ) : ℝ) * (1 - (1 - p) ^ (2 - 1)) = 2 * p ^ 2 := by
    push_cast
    ring
  have hDen : 1 - (1 - p) ^ 2 - p * ((2 : ℕ) : ℝ) * (1 - p) ^ (2 - 1) = p ^ 2 := by
    push_cast
    ring
  rw [hNum, hDen, mul_div_cancel_right₀ _ (pow_ne_zero 2 hp)]

/-- Expected cost of one round of Hwang-diluted SQGT on `n` individuals with group size `g`,
infection rate `p`, dilution exponent `d`, and missed-positive penalty `c`. -/
noncomputable def hwangSQGTExpectedCost (n g : ℕ) (p d c : ℝ) : ℝ :=
  (n : ℝ) / (g : ℝ) * (1 +
    p * (g : ℝ) * (1 - p) ^ (g - 1) *
      (hwangTPR1Dilute p g d * (g : ℝ) + (1 - hwangTPR1Dilute p g d) * c) +
    (1 - (1 - p) ^ g - p * (g : ℝ) * (1 - p) ^ (g - 1)) *
      (hwangTPR2Dilute p g d * (g : ℝ) +
        (1 - hwangTPR2Dilute p g d) * c * hwangCondInfectionsGeTwo p g))

/-- Definitional unfolding of `hwangSQGTExpectedCost`. -/
lemma hwangSQGTExpectedCost_def (n g : ℕ) (p d c : ℝ) :
    hwangSQGTExpectedCost n g p d c =
      (n : ℝ) / (g : ℝ) * (1 +
        p * (g : ℝ) * (1 - p) ^ (g - 1) *
          (hwangTPR1Dilute p g d * (g : ℝ) + (1 - hwangTPR1Dilute p g d) * c) +
        (1 - (1 - p) ^ g - p * (g : ℝ) * (1 - p) ^ (g - 1)) *
          (hwangTPR2Dilute p g d * (g : ℝ) +
            (1 - hwangTPR2Dilute p g d) * c * hwangCondInfectionsGeTwo p g)) := rfl

/-- Linear-logarithmic qPCR calibration curve `Ct(v) = -M * log₁₀(v) + B` for an individual
viral load `v`. -/
noncomputable def individualCt (M B v : ℝ) : ℝ :=
  -M * Real.logb 10 v + B

/-- Definitional unfolding of `individualCt`. -/
lemma individualCt_def (M B v : ℝ) :
    individualCt M B v = -M * Real.logb 10 v + B := rfl

/-- Linear-logarithmic qPCR calibration curve `Ct = -M * log₁₀((∑ i, v i) / g) + B` for a pooled
group of size `g`. -/
noncomputable def groupCt (M B : ℝ) {g : ℕ} (v : Fin g → ℝ) : ℝ :=
  -M * Real.logb 10 ((∑ i, v i) / g) + B

/-- Definitional unfolding of `groupCt`. -/
lemma groupCt_def (M B : ℝ) {g : ℕ} (v : Fin g → ℝ) :
    groupCt M B v = -M * Real.logb 10 ((∑ i, v i) / g) + B := rfl

/-- A uniform group of `g ≠ 0` individuals with viral load `v₀` has the same $Ct$ value as an
individual with viral load `v₀`. -/
lemma groupCt_const {M B : ℝ} {g : ℕ} (hg : g ≠ 0) (v₀ : ℝ) :
    groupCt M B (fun _ : Fin g ↦ v₀) = individualCt M B v₀ := by
  rw [groupCt_def, individualCt_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hg)]

/-- When a group of size `g > 0` contains a single positive individual with load `v₀ > 0`, the
group $Ct$ value increases by `M * log₁₀(g)` relative to `individualCt M B v₀`. -/
lemma groupCt_single {M B : ℝ} {g : ℕ} (hg : 0 < g) (i₀ : Fin g) {v₀ : ℝ} (hv : 0 < v₀) :
    groupCt M B (fun i : Fin g ↦ if i = i₀ then v₀ else 0) =
      individualCt M B v₀ + M * Real.logb 10 g := by
  rw [groupCt_def, individualCt_def, Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ v₀)]
  simp only [Finset.mem_univ, ↓reduceIte, Real.logb_div hv.ne' (Nat.cast_ne_zero.mpr hg.ne')]
  ring

/-- Logistic false-negative rate `FNR(Ct) = (1 + exp((a - Ct) / b))⁻¹`. -/
noncomputable def sigmoidFNR (a b ct : ℝ) : ℝ :=
  (1 + Real.exp ((a - ct) / b))⁻¹

/-- Definitional unfolding of `sigmoidFNR`. -/
lemma sigmoidFNR_def (a b ct : ℝ) :
    sigmoidFNR a b ct = (1 + Real.exp ((a - ct) / b))⁻¹ := rfl

/-- At `ct = a`, `sigmoidFNR a b a = 1 / 2`. -/
@[simp] lemma sigmoidFNR_self (a b : ℝ) :
    sigmoidFNR a b a = 1 / 2 := by
  rw [sigmoidFNR_def, sub_self, zero_div, Real.exp_zero]
  norm_num

/-- `sigmoidFNR` is strictly positive for all real parameters. -/
lemma sigmoidFNR_pos (a b ct : ℝ) : 0 < sigmoidFNR a b ct := by
  rw [sigmoidFNR_def]
  exact inv_pos.mpr (by linarith [Real.exp_pos ((a - ct) / b)])

/-- `sigmoidFNR` is strictly less than `1` for all real parameters. -/
lemma sigmoidFNR_lt_one (a b ct : ℝ) : sigmoidFNR a b ct < 1 := by
  rw [sigmoidFNR_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos ((a - ct) / b)])

end DilutionAndCtModels

/-! ### Variable Viral Load Single-Pooling Model -/

section VariableViralLoad

/-- Discrete viral-load status of an individual in the two-tier viral-load model. -/
inductive ViralLoadStatus
  | uninfected
  | lowLoad
  | highLoad
  deriving DecidableEq

instance : Fintype ViralLoadStatus where
  elems := {.uninfected, .lowLoad, .highLoad}
  complete s := by cases s <;> decide

/-- Universal finset of `ViralLoadStatus`. -/
lemma univ_viralLoadStatus :
    (Finset.univ : Finset ViralLoadStatus) = {.uninfected, .lowLoad, .highLoad} := rfl

/-- Cardinality of `ViralLoadStatus`. -/
@[simp] lemma card_viralLoadStatus : Fintype.card ViralLoadStatus = 3 := rfl

/-- Probability weight assigned to a single individual's `ViralLoadStatus` when low-load
prevalence is `p₁` and high-load prevalence is `p₂`. -/
def viralLoadWeight (p₁ p₂ : ℝ) : ViralLoadStatus → ℝ
  | .uninfected => 1 - p₁ - p₂
  | .lowLoad => p₁
  | .highLoad => p₂

/-- Definitional unfolding of `viralLoadWeight`. -/
lemma viralLoadWeight_def (p₁ p₂ : ℝ) (s : ViralLoadStatus) :
    viralLoadWeight p₁ p₂ s = match s with
      | .uninfected => 1 - p₁ - p₂
      | .lowLoad => p₁
      | .highLoad => p₂ := rfl

/-- Weight of `ViralLoadStatus.uninfected`. -/
@[simp] lemma viralLoadWeight_uninfected (p₁ p₂ : ℝ) :
    viralLoadWeight p₁ p₂ .uninfected = 1 - p₁ - p₂ := rfl

/-- Weight of `ViralLoadStatus.lowLoad`. -/
@[simp] lemma viralLoadWeight_lowLoad (p₁ p₂ : ℝ) :
    viralLoadWeight p₁ p₂ .lowLoad = p₁ := rfl

/-- Weight of `ViralLoadStatus.highLoad`. -/
@[simp] lemma viralLoadWeight_highLoad (p₁ p₂ : ℝ) :
    viralLoadWeight p₁ p₂ .highLoad = p₂ := rfl

/-- The three `ViralLoadStatus` weights sum to `1`. -/
@[simp] lemma sum_viralLoadWeight (p₁ p₂ : ℝ) :
    ∑ s : ViralLoadStatus, viralLoadWeight p₁ p₂ s = 1 := by
  rw [univ_viralLoadStatus, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [viralLoadWeight_uninfected, viralLoadWeight_lowLoad, viralLoadWeight_highLoad]
  ring

/-- Product probability weight of a group viral-load configuration `ω : Fin g → ViralLoadStatus`. -/
def viralLoadConfigWeight {g : ℕ} (p₁ p₂ : ℝ) (ω : Fin g → ViralLoadStatus) : ℝ :=
  ∏ i : Fin g, viralLoadWeight p₁ p₂ (ω i)

/-- Definitional unfolding of `viralLoadConfigWeight`. -/
lemma viralLoadConfigWeight_def {g : ℕ} (p₁ p₂ : ℝ) (ω : Fin g → ViralLoadStatus) :
    viralLoadConfigWeight p₁ p₂ ω = ∏ i : Fin g, viralLoadWeight p₁ p₂ (ω i) := rfl

/-- Empty group configurations have weight `1`. -/
@[simp] lemma viralLoadConfigWeight_zero (p₁ p₂ : ℝ) (ω : Fin 0 → ViralLoadStatus) :
    viralLoadConfigWeight p₁ p₂ ω = 1 := by
  simp [viralLoadConfigWeight_def]

/-- Product weights over all configurations of size `g` sum to `1`. -/
@[simp] lemma sum_viralLoadConfigWeight (g : ℕ) (p₁ p₂ : ℝ) :
    ∑ ω : Fin g → ViralLoadStatus, viralLoadConfigWeight p₁ p₂ ω = 1 := by
  simp only [viralLoadConfigWeight_def, ← Fintype.prod_sum, sum_viralLoadWeight,
    Finset.prod_const_one]

/-- Semi-quantitative pool score in the variable viral-load model:
`0` if all members are uninfected, `1` if there is a unique low-load member and no high-load
member, and `2` if there are at least two low-load members or at least one high-load member. -/
def variableLoadPoolScore {g : ℕ} (ω : Fin g → ViralLoadStatus) : Fin 3 :=
  if ∀ i, ω i = .uninfected then 0
  else if (Finset.univ.filter fun i ↦ ω i = .lowLoad).card = 1 ∧
      ∀ i, ω i ≠ .highLoad then 1
  else 2

/-- Definitional unfolding of `variableLoadPoolScore`. -/
lemma variableLoadPoolScore_def {g : ℕ} (ω : Fin g → ViralLoadStatus) :
    variableLoadPoolScore ω =
      if ∀ i, ω i = .uninfected then 0
      else if (Finset.univ.filter fun i ↦ ω i = .lowLoad).card = 1 ∧
          ∀ i, ω i ≠ .highLoad then 1
      else 2 := rfl

/-- An empty pool configuration has score `0`. -/
@[simp] lemma variableLoadPoolScore_zero (ω : Fin 0 → ViralLoadStatus) :
    variableLoadPoolScore ω = 0 := by
  simp [variableLoadPoolScore_def]

/-- Characterization of `variableLoadPoolScore ω = 0`. -/
@[simp] lemma variableLoadPoolScore_eq_zero_iff {g : ℕ} (ω : Fin g → ViralLoadStatus) :
    variableLoadPoolScore ω = 0 ↔ ∀ i, ω i = .uninfected := by
  rw [variableLoadPoolScore_def]
  split_ifs with h0 h1
  · exact iff_of_true rfl h0
  · exact iff_of_false (by decide) h0
  · exact iff_of_false (by decide) h0

/-- Characterization of `variableLoadPoolScore ω = 1`. -/
@[simp] lemma variableLoadPoolScore_eq_one_iff {g : ℕ} (ω : Fin g → ViralLoadStatus) :
    variableLoadPoolScore ω = 1 ↔
      (Finset.univ.filter fun i ↦ ω i = .lowLoad).card = 1 ∧ ∀ i, ω i ≠ .highLoad := by
  rw [variableLoadPoolScore_def]
  split_ifs with h0 h1
  · refine iff_of_false (by decide) fun ⟨hCard, _⟩ ↦ ?_
    have hEmpty : (Finset.univ.filter fun i ↦ ω i = .lowLoad) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by simp [h0 i] at hi
    rw [hEmpty, Finset.card_empty] at hCard
    exact one_ne_zero hCard.symm
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1

/-- Characterization of `variableLoadPoolScore ω = 2`. -/
@[simp] lemma variableLoadPoolScore_eq_two_iff {g : ℕ} (ω : Fin g → ViralLoadStatus) :
    variableLoadPoolScore ω = 2 ↔
      2 ≤ (Finset.univ.filter fun i ↦ ω i = .lowLoad).card ∨ ∃ i, ω i = .highLoad := by
  rw [variableLoadPoolScore_def]
  split_ifs with h0 h1
  · refine iff_of_false (by decide) ?_
    rintro (hCard | ⟨i, hi⟩)
    · have hEmpty : (Finset.univ.filter fun i ↦ ω i = .lowLoad) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by simp [h0 i] at hi
      rw [hEmpty, Finset.card_empty] at hCard
      omega
    · simp [h0 i] at hi
  · refine iff_of_false (by decide) ?_
    rintro (hCard | ⟨i, hi⟩)
    · omega
    · exact h1.2 i hi
  · refine iff_of_true rfl ?_
    by_cases hHigh : ∃ i, ω i = .highLoad
    · exact Or.inr hHigh
    · push Not at hHigh
      refine Or.inl ?_
      have hNonempty : (Finset.univ.filter fun i ↦ ω i = .lowLoad).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        apply h0
        intro i
        have hNotMem : i ∉ Finset.univ.filter fun j ↦ ω j = .lowLoad := by
          rw [hEmp]
          exact Finset.notMem_empty i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hNotMem
        cases hWi : ω i
        · rfl
        · exact absurd hWi hNotMem
        · exact absurd hWi (hHigh i)
      have hNe1 : (Finset.univ.filter fun i ↦ ω i = .lowLoad).card ≠ 1 :=
        fun hCard ↦ h1 ⟨hCard, hHigh⟩
      have hPos := Finset.card_pos.mpr hNonempty
      omega

/-- Total probability weight of configurations with score `0`. -/
lemma sum_viralLoadConfigWeight_score_zero (g : ℕ) (p₁ p₂ : ℝ) :
    (∑ ω : Fin g → ViralLoadStatus,
      if variableLoadPoolScore ω = 0 then viralLoadConfigWeight p₁ p₂ ω else 0) =
      (1 - p₁ - p₂) ^ g := by
  rw [Finset.sum_eq_single (fun _ ↦ .uninfected)]
  · simp [viralLoadConfigWeight_def]
  · intro ω _ hNe
    have hNot : variableLoadPoolScore ω ≠ 0 :=
      mt (variableLoadPoolScore_eq_zero_iff ω).mp fun h ↦ hNe (funext h)
    simp [hNot]
  · exact fun hAbs ↦ absurd (Finset.mem_univ _) hAbs

/-- Total probability weight of configurations with score `1`. -/
lemma sum_viralLoadConfigWeight_score_one (g : ℕ) (p₁ p₂ : ℝ) :
    (∑ ω : Fin g → ViralLoadStatus,
      if variableLoadPoolScore ω = 1 then viralLoadConfigWeight p₁ p₂ ω else 0) =
      (g : ℝ) * p₁ * (1 - p₁ - p₂) ^ (g - 1) := by
  cases g with
  | zero =>
    simp
  | succ k =>
    let f : Fin (k + 1) → (Fin (k + 1) → ViralLoadStatus) :=
      fun i₀ i ↦ if i = i₀ then .lowLoad else .uninfected
    have hfScore : ∀ i₀ : Fin (k + 1), variableLoadPoolScore (f i₀) = 1 := by
      intro i₀
      rw [variableLoadPoolScore_eq_one_iff]
      refine ⟨?_, fun i ↦ by dsimp [f]; split_ifs <;> decide⟩
      have hFilt : (Finset.univ.filter fun i ↦ f i₀ i = .lowLoad) = {i₀} := by
        ext i
        dsimp [f]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        split_ifs with hi
        · simp [hi]
        · simp [hi]
      rw [hFilt, Finset.card_singleton]
    have hfWeight : ∀ i₀ : Fin (k + 1),
        viralLoadConfigWeight p₁ p₂ (f i₀) = p₁ * (1 - p₁ - p₂) ^ k := by
      intro i₀
      rw [viralLoadConfigWeight_def]
      have hProd : (∏ i : Fin (k + 1), viralLoadWeight p₁ p₂ (f i₀ i)) =
          viralLoadWeight p₁ p₂ .lowLoad *
            ∏ i ∈ Finset.univ.erase i₀, viralLoadWeight p₁ p₂ .uninfected := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [f]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [f, (Finset.mem_erase.mp hi).1]
      rw [hProd, viralLoadWeight_lowLoad, viralLoadWeight_uninfected, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Nat.add_sub_cancel]
    have hfInj : Function.Injective f := by
      intro i₁ i₂ hEq
      by_contra h12
      have h := congrFun hEq i₁
      simp [f, h12] at h
    rw [← Finset.sum_filter]
    have hFilterEq : (Finset.univ.filter fun ω : Fin (k + 1) → ViralLoadStatus ↦
        variableLoadPoolScore ω = 1) = Finset.univ.image f := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        variableLoadPoolScore_eq_one_iff]
      constructor
      · rintro ⟨hCard, hNoHigh⟩
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hCard
        refine ⟨i₀, funext fun i ↦ ?_⟩
        by_cases hii₀ : i = i₀
        · subst hii₀
          have hMem : i ∈ ({i} : Finset (Fin (k + 1))) := Finset.mem_singleton_self i
          rw [← hi₀, Finset.mem_filter] at hMem
          simpa [f] using hMem.2.symm
        · have hNotLow : ω i ≠ .lowLoad := by
            intro hLow
            have hMem : i ∈ (Finset.univ.filter fun j ↦ ω j = .lowLoad) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hLow⟩
            rw [hi₀, Finset.mem_singleton] at hMem
            exact hii₀ hMem
          dsimp [f]
          simp only [hii₀, ↓reduceIte]
          cases hWi : ω i
          · rfl
          · exact absurd hWi hNotLow
          · exact absurd hWi (hNoHigh i)
      · rintro ⟨i₀, rfl⟩
        exact (variableLoadPoolScore_eq_one_iff (f i₀)).mp (hfScore i₀)
    rw [hFilterEq, Finset.sum_image (fun i₁ _ i₂ _ h ↦ hfInj h)]
    simp only [hfWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.add_sub_cancel]
    ring

/-- Total probability weight of configurations with score `2`. -/
lemma sum_viralLoadConfigWeight_score_two (g : ℕ) (p₁ p₂ : ℝ) :
    (∑ ω : Fin g → ViralLoadStatus,
      if variableLoadPoolScore ω = 2 then viralLoadConfigWeight p₁ p₂ ω else 0) =
      1 - (g : ℝ) * p₁ * (1 - p₁ - p₂) ^ (g - 1) - (1 - p₁ - p₂) ^ g := by
  have hPart : ∀ ω : Fin g → ViralLoadStatus,
      (if variableLoadPoolScore ω = 0 then viralLoadConfigWeight p₁ p₂ ω else 0) +
      (if variableLoadPoolScore ω = 1 then viralLoadConfigWeight p₁ p₂ ω else 0) +
      (if variableLoadPoolScore ω = 2 then viralLoadConfigWeight p₁ p₂ ω else 0) =
      viralLoadConfigWeight p₁ p₂ ω := by
    intro ω
    have hCases : variableLoadPoolScore ω = 0 ∨ variableLoadPoolScore ω = 1 ∨
        variableLoadPoolScore ω = 2 := by omega
    rcases hCases with h | h | h <;> simp [h]
  have hSum : (∑ ω : Fin g → ViralLoadStatus,
      ((if variableLoadPoolScore ω = 0 then viralLoadConfigWeight p₁ p₂ ω else 0) +
       (if variableLoadPoolScore ω = 1 then viralLoadConfigWeight p₁ p₂ ω else 0) +
       (if variableLoadPoolScore ω = 2 then viralLoadConfigWeight p₁ p₂ ω else 0))) =
      ∑ ω : Fin g → ViralLoadStatus, viralLoadConfigWeight p₁ p₂ ω :=
    Finset.sum_congr rfl fun ω _ ↦ hPart ω
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_viralLoadConfigWeight_score_zero,
    sum_viralLoadConfigWeight_score_one, sum_viralLoadConfigWeight] at hSum
  linarith

/-- Expected number of tests per individual in the variable viral-load single-pooling scheme
with pool size `g`, low-load prevalence `p₁`, and high-load prevalence `p₂`: each pool uses `1`
Stage-1 test plus `0`, `⌈log₂ g⌉`, or `g` Stage-2 tests for scores `0`, `1`, or `2`,
normalized by the pool size `g`. -/
noncomputable def variableLoadExpectedTestsPerIndiv (g : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  (∑ ω : Fin g → ViralLoadStatus,
    viralLoadConfigWeight p₁ p₂ ω *
      (1 + if variableLoadPoolScore ω = 0 then (0 : ℝ)
        else if variableLoadPoolScore ω = 1 then (Nat.clog 2 g : ℝ)
        else (g : ℝ))) / (g : ℝ)

/-- Definitional unfolding of `variableLoadExpectedTestsPerIndiv`. -/
lemma variableLoadExpectedTestsPerIndiv_def (g : ℕ) (p₁ p₂ : ℝ) :
    variableLoadExpectedTestsPerIndiv g p₁ p₂ =
      (∑ ω : Fin g → ViralLoadStatus,
        viralLoadConfigWeight p₁ p₂ ω *
          (1 + if variableLoadPoolScore ω = 0 then (0 : ℝ)
            else if variableLoadPoolScore ω = 1 then (Nat.clog 2 g : ℝ)
            else (g : ℝ))) / (g : ℝ) := rfl

/-- Closed-form formula for `variableLoadExpectedTestsPerIndiv`. -/
lemma variableLoadExpectedTestsPerIndiv_eq (g : ℕ) (p₁ p₂ : ℝ) :
    variableLoadExpectedTestsPerIndiv g p₁ p₂ =
      1 / (g : ℝ) + p₁ * (1 - p₁ - p₂) ^ (g - 1) * (Nat.clog 2 g : ℝ) +
        1 - (g : ℝ) * p₁ * (1 - p₁ - p₂) ^ (g - 1) - (1 - p₁ - p₂) ^ g := by
  cases g with
  | zero =>
    simp [variableLoadExpectedTestsPerIndiv_def]
  | succ k =>
    rw [variableLoadExpectedTestsPerIndiv_def]
    have hTerm : ∀ ω : Fin (k + 1) → ViralLoadStatus,
        viralLoadConfigWeight p₁ p₂ ω *
          (1 + if variableLoadPoolScore ω = 0 then (0 : ℝ)
            else if variableLoadPoolScore ω = 1 then (Nat.clog 2 (k + 1) : ℝ)
            else ((k + 1 : ℕ) : ℝ)) =
        viralLoadConfigWeight p₁ p₂ ω +
          (if variableLoadPoolScore ω = 1 then viralLoadConfigWeight p₁ p₂ ω else 0) *
            (Nat.clog 2 (k + 1) : ℝ) +
          (if variableLoadPoolScore ω = 2 then viralLoadConfigWeight p₁ p₂ ω else 0) *
            ((k + 1 : ℕ) : ℝ) := by
      intro ω
      have hCases : variableLoadPoolScore ω = 0 ∨ variableLoadPoolScore ω = 1 ∨
          variableLoadPoolScore ω = 2 := by omega
      rcases hCases with h | h | h <;> simp [h] <;> ring
    rw [Finset.sum_congr rfl (fun ω _ ↦ hTerm ω), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, sum_viralLoadConfigWeight,
      sum_viralLoadConfigWeight_score_one, sum_viralLoadConfigWeight_score_two]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp
    ring

/-- For `g = 0`, `variableLoadExpectedTestsPerIndiv 0 p₁ p₂ = 0`. -/
@[simp] lemma variableLoadExpectedTestsPerIndiv_zero (p₁ p₂ : ℝ) :
    variableLoadExpectedTestsPerIndiv 0 p₁ p₂ = 0 := by
  simp [variableLoadExpectedTestsPerIndiv_def]

/-- For `g = 1`, `variableLoadExpectedTestsPerIndiv 1 p₁ p₂ = 1 + p₂`. -/
@[simp] lemma variableLoadExpectedTestsPerIndiv_one (p₁ p₂ : ℝ) :
    variableLoadExpectedTestsPerIndiv 1 p₁ p₂ = 1 + p₂ := by
  rw [variableLoadExpectedTestsPerIndiv_eq]
  simp
  ring

end VariableViralLoad

/-! ### Saturated Nonadaptive SQGT Schemes -/

section NonadaptiveSQGT

/-- A nonadaptive saturated `m`-ary SQGT scheme on `n` individuals using `T` pooled tests. -/
@[ext] structure NonadaptiveSQGTScheme (n m T : ℕ) where
  /-- Test pools `S.pools t ⊆ Fin n` for `t : Fin T`. -/
  pools : Fin T → Finset (Fin n)
  /-- Decoder mapping `T` saturated test outcomes in `Fin (m + 1)` to Boolean infection
  decisions on `Fin n`. -/
  decode : (Fin T → Fin (m + 1)) → (Fin n → Bool)

/-- Saturated `m`-ary test outcome `min m |pool ∩ infected|` in `Fin (m + 1)`. -/
def saturatedOutcome {n : ℕ} (m : ℕ) (pool infected : Finset (Fin n)) : Fin (m + 1) :=
  ⟨min m (pool ∩ infected).card, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Definitional unfolding of `saturatedOutcome`. -/
lemma saturatedOutcome_def {n : ℕ} (m : ℕ) (pool infected : Finset (Fin n)) :
    saturatedOutcome m pool infected =
      ⟨min m (pool ∩ infected).card, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

/-- Natural-number value of `saturatedOutcome`. -/
@[simp] lemma val_saturatedOutcome {n : ℕ} (m : ℕ) (pool infected : Finset (Fin n)) :
    (saturatedOutcome m pool infected).val = min m (pool ∩ infected).card := rfl

/-- An empty pool always yields saturated outcome `0`. -/
@[simp] lemma saturatedOutcome_empty_left {n : ℕ} (m : ℕ) (infected : Finset (Fin n)) :
    saturatedOutcome m ∅ infected = 0 := by
  ext
  simp

/-- When no individuals are infected, every pool yields saturated outcome `0`. -/
@[simp] lemma saturatedOutcome_empty_right {n : ℕ} (m : ℕ) (pool : Finset (Fin n)) :
    saturatedOutcome m pool ∅ = 0 := by
  ext
  simp

/-- When `(pool ∩ infected).card ≤ m`, `saturatedOutcome` reports the exact count. -/
lemma saturatedOutcome_of_le {n : ℕ} {m : ℕ} {pool infected : Finset (Fin n)}
    (h : (pool ∩ infected).card ≤ m) :
    saturatedOutcome m pool infected =
      ⟨(pool ∩ infected).card, Nat.lt_succ_of_le h⟩ := by
  ext
  simp [min_eq_right h]

/-- When `m ≤ (pool ∩ infected).card`, `saturatedOutcome` saturates at `m`. -/
lemma saturatedOutcome_of_ge {n : ℕ} {m : ℕ} {pool infected : Finset (Fin n)}
    (h : m ≤ (pool ∩ infected).card) :
    saturatedOutcome m pool infected = ⟨m, Nat.lt_succ_self m⟩ := by
  ext
  simp [min_eq_left h]

/-- If `i` either lies outside `pool` or `pool.erase i` already contains at least `m` infected
individuals, toggling `i`'s infection status does not change `saturatedOutcome`. -/
lemma saturatedOutcome_insert_eq_erase {n : ℕ} (m : ℕ) (pool infected : Finset (Fin n))
    (i : Fin n) (h : i ∉ pool ∨ m ≤ ((pool.erase i) ∩ infected).card) :
    saturatedOutcome m pool (insert i infected) =
      saturatedOutcome m pool (infected.erase i) := by
  ext
  simp only [val_saturatedOutcome]
  rcases h with hi | hm
  · have hEq : pool ∩ insert i infected = pool ∩ infected.erase i := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, rfl | hxI⟩
        · exact absurd hxP hi
        · exact ⟨hxP, fun hxi ↦ hi (hxi ▸ hxP), hxI⟩
      · rintro ⟨hxP, _, hxI⟩
        exact ⟨hxP, Or.inr hxI⟩
    rw [hEq]
  · have hSub1 : (pool.erase i) ∩ infected ⊆ pool ∩ insert i infected := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert] at hx ⊢
      exact ⟨hx.1.2, Or.inr hx.2⟩
    have hSub2 : (pool.erase i) ∩ infected ⊆ pool ∩ infected.erase i := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢
      exact ⟨hx.1.2, hx.1.1, hx.2⟩
    have h1 : m ≤ (pool ∩ insert i infected).card := hm.trans (Finset.card_le_card hSub1)
    have h2 : m ≤ (pool ∩ infected.erase i).card := hm.trans (Finset.card_le_card hSub2)
    rw [min_eq_left h1, min_eq_left h2]

/-- Vector of saturated outcomes produced by scheme `S` on an infected subset `infected`. -/
def schemeOutcome {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (infected : Finset (Fin n)) : Fin T → Fin (m + 1) :=
  fun t ↦ saturatedOutcome m (S.pools t) infected

/-- Definitional unfolding of `schemeOutcome`. -/
lemma schemeOutcome_def {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (infected : Finset (Fin n)) :
    schemeOutcome S infected = fun t ↦ saturatedOutcome m (S.pools t) infected := rfl

/-- Evaluation of `schemeOutcome` at a single test `t`. -/
@[simp] lemma schemeOutcome_apply {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (infected : Finset (Fin n)) (t : Fin T) :
    schemeOutcome S infected t = saturatedOutcome m (S.pools t) infected := rfl

/-- If every test containing `i` already contains at least `m` other infected individuals,
toggling `i`'s infection status leaves the full scheme outcome vector unchanged. -/
lemma schemeOutcome_insert_eq_erase {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (infected : Finset (Fin n)) (i : Fin n)
    (hDisg : ∀ t : Fin T, i ∈ S.pools t → m ≤ (((S.pools t).erase i) ∩ infected).card) :
    schemeOutcome S (insert i infected) = schemeOutcome S (infected.erase i) := by
  funext t
  simp only [schemeOutcome_apply]
  by_cases hi : i ∈ S.pools t
  · exact saturatedOutcome_insert_eq_erase m (S.pools t) infected i (Or.inr (hDisg t hi))
  · exact saturatedOutcome_insert_eq_erase m (S.pools t) infected i (Or.inl hi)

/-- Error probability of a nonadaptive SQGT scheme `S` under i.i.d. `Bernoulli(p)` infection:
the `p`-biased measure of infected subsets `infected` for which
`S.decode (schemeOutcome S infected)` disagrees with the true indicator vector
`fun i ↦ decide (i ∈ infected)`. -/
noncomputable def schemeErrorProb {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T) (p : ℝ) : ℝ :=
  BooleanFunction.pBiasedMeasure p
    {infected : Finset (Fin n) | (fun i ↦ decide (i ∈ infected)) ≠
      S.decode (schemeOutcome S infected)}

/-- Definitional unfolding of `schemeErrorProb`. -/
lemma schemeErrorProb_def {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T) (p : ℝ) :
    schemeErrorProb S p = BooleanFunction.pBiasedMeasure p
      {infected : Finset (Fin n) | (fun i ↦ decide (i ∈ infected)) ≠
        S.decode (schemeOutcome S infected)} := rfl

/-- `schemeErrorProb` is nonnegative for `p ∈ [0, 1]`. -/
lemma schemeErrorProb_nonneg {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ schemeErrorProb S p := by
  rw [schemeErrorProb_def]
  exact BooleanFunction.pBiasedMeasure_nonneg hp _

/-- `schemeErrorProb` is at most `1` for `p ∈ [0, 1]`. -/
lemma schemeErrorProb_le_one {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    schemeErrorProb S p ≤ 1 := by
  rw [schemeErrorProb_def]
  exact BooleanFunction.pBiasedMeasure_le_one hp _

end NonadaptiveSQGT

end Papers.arxiv_2307_16352
