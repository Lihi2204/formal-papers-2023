module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v4), https://arxiv.org/abs/2307.02245v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Odd-k-Out (OKO) Set Sampling and Objectives

Formalizes Section 3 of Muttenthaler et al., *Set Learning for Accurate and Calibrated Models*
(`arXiv:2307.02245v4`): finite-dataset OKO set sampling, population OKO sampling over
class-conditional feature distributions, set-logit summation, and the soft and hard OKO
cross-entropy losses together with their expected empirical risks.

## Main declarations

- `Papers.arxiv_2307_02245.classIndices`: indices of training samples having a given class label.
- `Papers.arxiv_2307_02245.OddClassTuple`: injective tuple of `k` odd classes distinct from a
  pair class `y'`.
- `Papers.arxiv_2307_02245.okoDatasetSamplePMF`: finite-dataset OKO set distribution (`Alg. 1`),
  enforcing distinct indices `i₁ ≠ i₂` for the pair class and uniform sampling without replacement
  for the `k` odd classes.
- `Papers.arxiv_2307_02245.okoPopSamplePMF`: population OKO set distribution from
  class-conditional distributions `px : Fin C → PMF X`.
- `Papers.arxiv_2307_02245.okoSetLogits`, `Papers.arxiv_2307_02245.okoSoftTarget`,
  `Papers.arxiv_2307_02245.okoSoftLoss`, `Papers.arxiv_2307_02245.okoHardLoss`,
  `Papers.arxiv_2307_02245.okoExpectedSoftRisk`, `Papers.arxiv_2307_02245.okoExpectedHardRisk`.

## Source correspondence

- Section 3, Algorithm 1, and Equations
  `(1)` and `(2)` in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset PaperLib

namespace Papers.arxiv_2307_02245

section Sampling

/-- Indices in a finite indexed training set `y : ι → Fin C` belonging to class `c : Fin C`. -/
def classIndices {ι : Type*} [Fintype ι] {C : ℕ} (y : ι → Fin C) (c : Fin C) : Finset ι :=
  Finset.univ.filter (fun i ↦ y i = c)

/-- Definitional unfolding of `classIndices`. -/
lemma classIndices_def {ι : Type*} [Fintype ι] {C : ℕ} (y : ι → Fin C) (c : Fin C) :
    classIndices y c = Finset.univ.filter (fun i ↦ y i = c) := rfl

@[simp, grind =]
lemma mem_classIndices_iff {ι : Type*} [Fintype ι] {C : ℕ} (y : ι → Fin C) (c : Fin C) (i : ι) :
    i ∈ classIndices y c ↔ y i = c := by
  simp [classIndices_def]

/-- When every class appears at least twice in `y`, the off-diagonal pair set of indices
`(classIndices y c).offDiag` is nonempty for every `c`. -/
lemma offDiag_classIndices_nonempty {ι : Type*} [Fintype ι] {C : ℕ}
    {y : ι → Fin C} (hy : ∀ c : Fin C, 2 ≤ (classIndices y c).card) (c : Fin C) :
    (classIndices y c).offDiag.Nonempty := by
  classical
  have h1 : 1 < (classIndices y c).card := Nat.lt_of_lt_of_le (by norm_num) (hy c)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩

/-- When every class appears at least twice in `y`, `classIndices y c` is nonempty. -/
lemma classIndices_nonempty_of_two_le {ι : Type*} [Fintype ι] {C : ℕ} {y : ι → Fin C}
    (hy : ∀ c : Fin C, 2 ≤ (classIndices y c).card) (c : Fin C) :
    (classIndices y c).Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le (by norm_num) (hy c))

/-- An ordered tuple of `k` pairwise distinct odd classes in `Fin C \ {y'}`. -/
def OddClassTuple (C k : ℕ) (y' : Fin C) : Type :=
  {g : Fin k → Fin C // Function.Injective g ∧ ∀ j : Fin k, g j ≠ y'}

@[ext]
lemma OddClassTuple.ext {C k : ℕ} {y' : Fin C} {g₁ g₂ : OddClassTuple C k y'}
    (h : g₁.1 = g₂.1) : g₁ = g₂ :=
  Subtype.ext h

instance instFintypeOddClassTuple (C k : ℕ) (y' : Fin C) : Fintype (OddClassTuple C k y') :=
  Subtype.fintype (fun g : Fin k → Fin C ↦ Function.Injective g ∧ ∀ j : Fin k, g j ≠ y')

lemma oddClassTuple_nonempty {C k : ℕ} (hkC : k + 1 ≤ C) (y' : Fin C) :
    Nonempty (OddClassTuple C k y') := by
  classical
  let S : Finset (Fin C) := Finset.univ.erase y'
  have hS : k ≤ S.card := by
    have : S.card = C - 1 := by simp [S, Finset.card_erase_of_mem]
    omega
  obtain ⟨t, htS, htk⟩ := Finset.exists_subset_card_eq hS
  let e := t.equivFinOfCardEq htk
  refine ⟨⟨fun j ↦ (e.symm j).1, ?_, ?_⟩⟩
  · intro a b hab
    exact e.symm.injective (Subtype.ext hab)
  · intro j hj
    have hmem : (e.symm j).1 ∈ S := htS (e.symm j).2
    exact (Finset.mem_erase.mp hmem).1 hj

/-- Combine pair class `y'` and `k` odd classes `g` into the label tuple
`(y', y', g 0, ..., g (k - 1)) : Fin (k + 2) → Fin C`. -/
def assembleOkoTuple {α : Type*} {k : ℕ} (a₁ a₂ : α) (rest : Fin k → α) : Fin (k + 2) → α :=
  Fin.cons a₁ (Fin.cons a₂ rest)

/-- Definitional expansion of `assembleOkoTuple`. -/
lemma assembleOkoTuple_def {α : Type*} {k : ℕ} (a₁ a₂ : α) (rest : Fin k → α) :
    assembleOkoTuple a₁ a₂ rest = Fin.cons a₁ (Fin.cons a₂ rest) := rfl

@[simp, grind =]
lemma assembleOkoTuple_zero {α : Type*} {k : ℕ} (a₁ a₂ : α) (rest : Fin k → α) :
    assembleOkoTuple a₁ a₂ rest 0 = a₁ := rfl

@[simp, grind =]
lemma assembleOkoTuple_one {α : Type*} {k : ℕ} (a₁ a₂ : α) (rest : Fin k → α) :
    assembleOkoTuple a₁ a₂ rest 1 = a₂ := rfl

@[simp, grind =]
lemma assembleOkoTuple_succ_succ {α : Type*} {k : ℕ} (a₁ a₂ : α) (rest : Fin k → α)
    (j : Fin k) :
    assembleOkoTuple a₁ a₂ rest j.succ.succ = rest j := rfl

/-- Finite-dataset OKO sampling distribution `𝒜` (Algorithm 1):
1. sample a pair class `y' ~ Uniform(Fin C)`;
2. sample `k` distinct odd classes `g : OddClassTuple C k y'` uniformly without replacement;
3. sample distinct pair indices `(i₁, i₂)` uniformly from `(classIndices y y').offDiag`, and
   independent odd-class indices `i_odd j ~ Uniform(classIndices y (g.1 j))`;
4. emit `((x' : Fin (k + 2) → X), (y' : Fin (k + 2) → Fin C), y')`. -/
def okoDatasetSamplePMF {ι X : Type*} [Fintype ι] {C k : ℕ}
    (hkC : k + 1 ≤ C) (x : ι → X) (y : ι → Fin C)
    (hy : ∀ c : Fin C, 2 ≤ (classIndices y c).card) :
    PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) :=
  let _ : NeZero C := ⟨by omega⟩
  (PMF.uniformFintype (Fin C)).bind fun y' ↦
    let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
    (PMF.uniformFintype (OddClassTuple C k y')).bind fun odd ↦
      (PMF.uniformOfFinset _ (offDiag_classIndices_nonempty hy y')).bind fun pairIdx ↦
        (PMF.pi fun j : Fin k ↦
          PMF.uniformOfFinset _ (classIndices_nonempty_of_two_le hy (odd.1 j))).map
          fun oddIdx ↦
            (assembleOkoTuple (x pairIdx.1) (x pairIdx.2) (fun j ↦ x (oddIdx j)),
             assembleOkoTuple y' y' odd.1,
             y')

/-- Definitional unfolding of `okoDatasetSamplePMF`. -/
lemma okoDatasetSamplePMF_def {ι X : Type*} [Fintype ι] {C k : ℕ}
    (hkC : k + 1 ≤ C) (x : ι → X) (y : ι → Fin C)
    (hy : ∀ c : Fin C, 2 ≤ (classIndices y c).card) :
    okoDatasetSamplePMF hkC x y hy =
      let _ : NeZero C := ⟨by omega⟩
      (PMF.uniformFintype (Fin C)).bind fun y' ↦
        let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
        (PMF.uniformFintype (OddClassTuple C k y')).bind fun odd ↦
          (PMF.uniformOfFinset _ (offDiag_classIndices_nonempty hy y')).bind fun pairIdx ↦
            (PMF.pi fun j : Fin k ↦
              PMF.uniformOfFinset _ (classIndices_nonempty_of_two_le hy (odd.1 j))).map
              fun oddIdx ↦
                (assembleOkoTuple (x pairIdx.1) (x pairIdx.2) (fun j ↦ x (oddIdx j)),
                 assembleOkoTuple y' y' odd.1,
                 y') := rfl

/-- Population OKO sampling distribution `𝒜` from class-conditional feature distributions
`px : Fin C → PMF X`: sample `y' ~ Uniform(Fin C)`, `k` odd classes without replacement, and
independent inputs `x'_m ~ px (y'_m)` for `m : Fin (k + 2)`. -/
def okoPopSamplePMF {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C) (px : Fin C → PMF X) :
    PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) :=
  let _ : NeZero C := ⟨by omega⟩
  (PMF.uniformFintype (Fin C)).bind fun y' ↦
    let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
    (PMF.uniformFintype (OddClassTuple C k y')).bind fun odd ↦
      let sy := assembleOkoTuple y' y' odd.1
      (PMF.pi fun m : Fin (k + 2) ↦ px (sy m)).map fun sx ↦ (sx, sy, y')

/-- Definitional unfolding of `okoPopSamplePMF`. -/
lemma okoPopSamplePMF_def {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C) (px : Fin C → PMF X) :
    okoPopSamplePMF hkC px =
      let _ : NeZero C := ⟨by omega⟩
      (PMF.uniformFintype (Fin C)).bind fun y' ↦
        let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
        (PMF.uniformFintype (OddClassTuple C k y')).bind fun odd ↦
          let sy := assembleOkoTuple y' y' odd.1
          (PMF.pi fun m : Fin (k + 2) ↦ px (sy m)).map fun sx ↦ (sx, sy, y') := rfl

end Sampling

section Objectives

/-- Set-level aggregated logits `f(S_x) := ∑ i, f (sx i)` from Section 3. -/
def okoSetLogits {X : Type*} {C m : ℕ} (f : X → Fin C → ℝ) (sx : Fin m → X) : Fin C → ℝ :=
  fun c ↦ ∑ i : Fin m, f (sx i) c

/-- Definitional unfolding of `okoSetLogits`. -/
lemma okoSetLogits_def {X : Type*} {C m : ℕ} (f : X → Fin C → ℝ) (sx : Fin m → X) :
    okoSetLogits f sx = fun c ↦ ∑ i : Fin m, f (sx i) c := rfl

@[simp, grind =]
lemma okoSetLogits_apply {X : Type*} {C m : ℕ} (f : X → Fin C → ℝ) (sx : Fin m → X) (c : Fin C) :
    okoSetLogits f sx c = ∑ i : Fin m, f (sx i) c := rfl

/-- Empirical label distribution `(k + 2)⁻¹ ∑ i, e_{y'_i}` for a set label tuple `sy`. -/
def okoSoftTarget {C m : ℕ} (hm : 0 < m) (sy : Fin m → Fin C) : PMF (Fin C) :=
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  (PMF.uniformFintype (Fin m)).map sy

/-- Definitional unfolding of `okoSoftTarget`. -/
lemma okoSoftTarget_def {C m : ℕ} (hm : 0 < m) (sy : Fin m → Fin C) :
    okoSoftTarget hm sy =
      let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      (PMF.uniformFintype (Fin m)).map sy := rfl

/-- Real probability mass of `okoSoftTarget` at class `c` equals the empirical fraction
`(m : ℝ)⁻¹ * ∑ i, if sy i = c then 1 else 0`. -/
theorem toReal_okoSoftTarget_apply {C m : ℕ} (hm : 0 < m) (sy : Fin m → Fin C)
    (c : Fin C) :
    (okoSoftTarget hm sy c).toReal =
      (m : ℝ)⁻¹ * ∑ i : Fin m, if sy i = c then (1 : ℝ) else 0 := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [okoSoftTarget_def, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  have hterm : (∑ a : Fin m, if c = sy a then (m : ℝ≥0∞)⁻¹ else 0) =
      ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, if sy i = c then (1 : ℝ) else 0) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg m)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h1 h2 h2
    · simp [ENNReal.ofReal_natCast]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hres := congrArg ENNReal.toReal hterm
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))] at hres
  exact Eq.trans (by
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl) hres

/-- Soft OKO loss `ℓ_oko^soft(S_y, f(S_x))` (Equation `(1)`):
`-((k + 2)⁻¹ ∑ i, e_{y'_i})ᵀ log(softmax(f(S_x)))`. -/
def okoSoftLoss {X : Type*} {C k : ℕ} (f : X → Fin C → ℝ)
    (sx : Fin (k + 2) → X) (sy : Fin (k + 2) → Fin C) : ℝ :=
  -(k + 2 : ℝ)⁻¹ * ∑ i : Fin (k + 2), Real.log (Finset.univ.softmax (okoSetLogits f sx) (sy i))

/-- Definitional unfolding of `okoSoftLoss`. -/
lemma okoSoftLoss_def {X : Type*} {C k : ℕ} (f : X → Fin C → ℝ)
    (sx : Fin (k + 2) → X) (sy : Fin (k + 2) → Fin C) :
    okoSoftLoss f sx sy =
      -(k + 2 : ℝ)⁻¹ * ∑ i : Fin (k + 2),
        Real.log (Finset.univ.softmax (okoSetLogits f sx) (sy i)) := rfl

/-- `okoSoftLoss` agrees with `InformationTheory.pmfCrossEntropy` between the soft label
distribution `okoSoftTarget` and `PMF.ofSoftmax (okoSetLogits f sx)`. -/
theorem okoSoftLoss_eq_toReal_pmfCrossEntropy {X : Type*} {C k : ℕ} [NeZero C]
    (f : X → Fin C → ℝ) (sx : Fin (k + 2) → X) (sy : Fin (k + 2) → Fin C) :
    okoSoftLoss f sx sy =
      (InformationTheory.pmfCrossEntropy (okoSoftTarget (Nat.succ_pos _) sy)
        (PMF.ofSoftmax (okoSetLogits f sx))).toReal := by
  have hsub : (okoSoftTarget (Nat.succ_pos (k + 1)) sy).support ⊆
      (PMF.ofSoftmax (okoSetLogits f sx)).support := by
    intro c _
    exact (PMF.mem_support_iff _ c).mpr (PMF.ofSoftmax_ne_zero _ c)
  rw [InformationTheory.pmfCrossEntropy_fintype hsub]
  have hnn : 0 ≤ ∑ c : Fin C,
      -(okoSoftTarget (Nat.succ_pos _) sy c).toReal *
        Real.log (PMF.ofSoftmax (okoSetLogits f sx) c).toReal := by
    refine Finset.sum_nonneg fun c _ ↦ ?_
    have hp : 0 ≤ (okoSoftTarget (Nat.succ_pos (k + 1)) sy c).toReal := ENNReal.toReal_nonneg
    have hq_pos : 0 < (PMF.ofSoftmax (okoSetLogits f sx) c).toReal := by
      rw [PMF.toReal_ofSoftmax_apply]
      exact Finset.softmax_pos Finset.univ_nonempty _ c
    have hq_le : (PMF.ofSoftmax (okoSetLogits f sx) c).toReal ≤ 1 := by
      rw [PMF.toReal_ofSoftmax_apply]
      exact Finset.softmax_le_one _ (Finset.mem_univ c)
    nlinarith [Real.log_nonpos hq_pos.le hq_le]
  rw [ENNReal.toReal_ofReal hnn]
  simp_rw [PMF.toReal_ofSoftmax_apply, toReal_okoSoftTarget_apply]
  have h1 : ∀ c : Fin C,
      -(((k + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 2), if sy i = c then (1 : ℝ) else 0) *
        Real.log (Finset.univ.softmax (okoSetLogits f sx) c) =
      -((k + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 2),
        if sy i = c then Real.log (Finset.univ.softmax (okoSetLogits f sx) (sy i)) else 0 := by
    intro c
    have hmul :
        (∑ i : Fin (k + 2), if sy i = c then (1 : ℝ) else 0) *
          Real.log (Finset.univ.softmax (okoSetLogits f sx) c) =
        ∑ i : Fin (k + 2),
          if sy i = c then Real.log (Finset.univ.softmax (okoSetLogits f sx) (sy i)) else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h <;> simp [h]
    rw [neg_mul, mul_assoc, hmul, ← neg_mul]
  have hswap :
      (∑ c : Fin C, -(((k + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 2), if sy i = c then (1 : ℝ) else 0) *
        Real.log (Finset.univ.softmax (okoSetLogits f sx) c)) =
      -(k + 2 : ℝ)⁻¹ * ∑ i : Fin (k + 2),
        Real.log (Finset.univ.softmax (okoSetLogits f sx) (sy i)) := by
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcast : ((k + 2 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hswap, okoSoftLoss_def]

/-- Hard OKO loss `ℓ_oko^hard(S_y, f(S_x))` (Equation `(2)`):
`-e_{y'}ᵀ log(softmax(f(S_x))) = -log(softmax(f(S_x))_{y'})`. -/
def okoHardLoss {X : Type*} {C k : ℕ} (f : X → Fin C → ℝ)
    (y' : Fin C) (sx : Fin (k + 2) → X) : ℝ :=
  -Real.log (Finset.univ.softmax (okoSetLogits f sx) y')

/-- Definitional unfolding of `okoHardLoss`. -/
lemma okoHardLoss_def {X : Type*} {C k : ℕ} (f : X → Fin C → ℝ)
    (y' : Fin C) (sx : Fin (k + 2) → X) :
    okoHardLoss f y' sx = -Real.log (Finset.univ.softmax (okoSetLogits f sx) y') := rfl

lemma okoHardLoss_nonneg {X : Type*} {C k : ℕ} (f : X → Fin C → ℝ)
    (y' : Fin C) (sx : Fin (k + 2) → X) :
    0 ≤ okoHardLoss f y' sx := by
  rw [okoHardLoss_def, neg_nonneg]
  exact Real.log_nonpos
    (Finset.softmax_nonneg Finset.univ _ y')
    (Finset.softmax_le_one _ (Finset.mem_univ y'))

/-- `okoHardLoss` agrees with `InformationTheory.pmfCrossEntropy` between the hard point-mass
label `PMF.pure y'` and `PMF.ofSoftmax (okoSetLogits f sx)`. -/
theorem okoHardLoss_eq_toReal_pmfCrossEntropy {X : Type*} {C k : ℕ} [NeZero C]
    (f : X → Fin C → ℝ) (y' : Fin C) (sx : Fin (k + 2) → X) :
    okoHardLoss f y' sx =
      (InformationTheory.pmfCrossEntropy (PMF.pure y')
        (PMF.ofSoftmax (okoSetLogits f sx))).toReal := by
  rw [InformationTheory.pmfCrossEntropy_pure_left, PMF.ofSoftmax_apply]
  have hpos : 0 < Finset.univ.softmax (okoSetLogits f sx) y' :=
    Finset.softmax_pos Finset.univ_nonempty _ y'
  have hle : Finset.univ.softmax (okoSetLogits f sx) y' ≤ 1 :=
    Finset.softmax_le_one _ (Finset.mem_univ y')
  rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hpos.le hle)), okoHardLoss_def]

/-- Expected soft OKO risk `𝔼_{S ~ p}[ℓ_oko^soft(S_y, f(S_x))]` for a set-sampling
distribution `p`. -/
def okoExpectedSoftRisk {X : Type*} {C k : ℕ}
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C))
    (f : X → Fin C → ℝ) : ℝ :=
  let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
  ∫ s, okoSoftLoss f s.1 s.2.1 ∂p.toMeasure

/-- Definitional unfolding of `okoExpectedSoftRisk`. -/
lemma okoExpectedSoftRisk_def {X : Type*} {C k : ℕ}
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C))
    (f : X → Fin C → ℝ) :
    okoExpectedSoftRisk p f =
      let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
      ∫ s, okoSoftLoss f s.1 s.2.1 ∂p.toMeasure := rfl

/-- Expected hard OKO risk `𝔼_{S ~ p}[ℓ_oko^hard(S_y, f(S_x))]` for a set-sampling
distribution `p`. -/
def okoExpectedHardRisk {X : Type*} {C k : ℕ}
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C))
    (f : X → Fin C → ℝ) : ℝ :=
  let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
  ∫ s, okoHardLoss f s.2.2 s.1 ∂p.toMeasure

/-- Definitional unfolding of `okoExpectedHardRisk`. -/
lemma okoExpectedHardRisk_def {X : Type*} {C k : ℕ}
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C))
    (f : X → Fin C → ℝ) :
    okoExpectedHardRisk p f =
      let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
      ∫ s, okoHardLoss f s.2.2 s.1 ∂p.toMeasure := rfl

/-- On finite input types `X`, `okoExpectedSoftRisk` evaluates as the finite sum over all
sets `s`. -/
theorem okoExpectedSoftRisk_eq_sum {X : Type*} [Fintype X] {C k : ℕ}
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C))
    (f : X → Fin C → ℝ) :
    okoExpectedSoftRisk p f = ∑ s, (p s).toReal * okoSoftLoss f s.1 s.2.1 := by
  let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
  let _ : MeasurableSingletonClass ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) :=
    ⟨fun _ ↦ trivial⟩
  rw [okoExpectedSoftRisk_def, PMF.integral_eq_sum]
  simp [smul_eq_mul]

/-- On finite input types `X`, `okoExpectedHardRisk` evaluates as the finite sum over all
sets `s`. -/
theorem okoExpectedHardRisk_eq_sum {X : Type*} [Fintype X] {C k : ℕ}
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C))
    (f : X → Fin C → ℝ) :
    okoExpectedHardRisk p f = ∑ s, (p s).toReal * okoHardLoss f s.2.2 s.1 := by
  let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
  let _ : MeasurableSingletonClass ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) :=
    ⟨fun _ ↦ trivial⟩
  rw [okoExpectedHardRisk_def, PMF.integral_eq_sum]
  simp [smul_eq_mul]

end Objectives

end Papers.arxiv_2307_02245
