module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.TransductiveVCTail

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Localized Mistake Shells, Partition-Function Bounds, and Tail Events for Proposition 4

This module proves the combinatorial mistake-shell partition-function bound and the four
high-probability tail inequalities supporting Proposition 4
of *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under standard Lean
axioms without requiring $\mathcal{F}$ to be countable:

1. **Localized sample-projection mistake shells and log-partition bound**: `totalLossSq`,
   `boolTotalLossSq`, `localizedProjBin`, `binaryEvent`, `ae_mem_binaryEvent`, and
   `sum_exp_neg_localized_le` (geometric shell summation combined with the Hanneke–Yang
   localized Sauer–Shelah bound on `projBin`).
2. **Coordinate-swap and Bernstein tail events**: `hanneke_log_absorb`, `compl_bernstein_vc_le`,
   `compl_swap_min_le`, and `compl_swap_pair_tails_le`.

## Main declarations

- `Papers.arxiv_2306_17151.totalLossSq`,
  `Papers.arxiv_2306_17151.boolTotalLossSq`,
  `Papers.arxiv_2306_17151.localizedProjBin`,
  `Papers.arxiv_2306_17151.binaryEvent`,
  `Papers.arxiv_2306_17151.sum_exp_neg_localized_le`.
- `Papers.arxiv_2306_17151.hanneke_log_absorb`,
  `Papers.arxiv_2306_17151.compl_bernstein_vc_le`,
  `Papers.arxiv_2306_17151.compl_swap_min_le`,
  `Papers.arxiv_2306_17151.compl_swap_pair_tails_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1050–1067) and Appendix A.7 (lines 2902–2952).

## Formalization Notes

None for the shell summation and tail bounds in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Localized Projection Shells and Exponential Partition-Function Bound -/

section MistakeShellPartition

private def splitFinEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n + i.1, by omega⟩)
  invFun j := if h : j.1 < n then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - n, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have hnot : ¬ n + i.1 < n := by omega
      simp [hnot]
  right_inv j := by
    by_cases hj : j.1 < n
    · simp [hj]
    · simp only [hj, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (show n + (j.1 - n) = j.1 by omega)

/-- Total unnormalized squared loss $\sum_{i=1}^n (f(X_i)-Y_i)^2 + \sum_{i=1}^n (f(X'_i)-Y'_i)^2$
over both halves of a split $2n$-sample. -/
def totalLossSq {𝒳 : Type*} {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    (f : 𝒳 → ℝ) : ℝ :=
  ∑ i : Fin n, (f (p.1 i).1 - (p.1 i).2) ^ 2 + ∑ i : Fin n, (f (p.2 i).1 - (p.2 i).2) ^ 2

/-- Defining formula for `totalLossSq`. -/
theorem totalLossSq_def {𝒳 : Type*} {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    (f : 𝒳 → ℝ) :
    totalLossSq p f =
      ∑ i : Fin n, (f (p.1 i).1 - (p.1 i).2) ^ 2 + ∑ i : Fin n, (f (p.2 i).1 - (p.2 i).2) ^ 2 :=
  by rfl

/-- Relating `totalLossSq p f` to $n (R_1(f) + R_2(f))$. -/
theorem totalLossSq_eq_mul_add_empiricalRisk {𝒳 : Type*} {n : ℕ} (hn : 0 < n)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (f : 𝒳 → ℝ) :
    totalLossSq p f =
      (n : ℝ) * (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) f +
        empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [totalLossSq_def, empiricalRisk_def, mul_add]
  congr 1 <;> field_simp [hn_pos.ne']

private lemma sum_fin_two_mul_eq_totalLossSq {Ω 𝒳 : Type*} {n : ℕ}
    (Z : Fin (2 * n) → Ω → 𝒳 × ℝ) (ω : Ω) (f : 𝒳 → ℝ) :
    (∑ j : Fin (2 * n), (f (Z j ω).1 - (Z j ω).2) ^ 2) = totalLossSq (splitSampleZ Z ω) f := by
  let e := splitFinEquiv n
  rw [← Fintype.sum_equiv e (fun x ↦ (f (Z (e x) ω).1 - (Z (e x) ω).2) ^ 2)
    (fun j ↦ (f (Z j ω).1 - (Z j ω).2) ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type, totalLossSq_def]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [e, splitFinEquiv, splitSampleZ_fst]
  · simp [e, splitFinEquiv, splitSampleZ_snd]

/-- Total unnormalized squared loss of `boolVecToReal v` against split label vectors `Y₁, Y₂`. -/
noncomputable def boolTotalLossSq {n : ℕ} (v : Fin (2 * n) → Bool) (Y₁ Y₂ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (boolVecToReal v ⟨i.1, by omega⟩ - Y₁ i) ^ 2 +
    ∑ i : Fin n, (boolVecToReal v ⟨n + i.1, by omega⟩ - Y₂ i) ^ 2

/-- Defining formula for `boolTotalLossSq`. -/
theorem boolTotalLossSq_def {n : ℕ} (v : Fin (2 * n) → Bool) (Y₁ Y₂ : Fin n → ℝ) :
    boolTotalLossSq v Y₁ Y₂ =
      ∑ i : Fin n, (boolVecToReal v ⟨i.1, by omega⟩ - Y₁ i) ^ 2 +
        ∑ i : Fin n, (boolVecToReal v ⟨n + i.1, by omega⟩ - Y₂ i) ^ 2 :=
  by rfl

/-- Relating `boolTotalLossSq v Y₁ Y₂` to $n(\mathrm{boolRisk}_1(v) + \mathrm{boolRisk}_2(v))$. -/
theorem boolTotalLossSq_eq_mul_add_boolRisk {n : ℕ} (hn : 0 < n) (v : Fin (2 * n) → Bool)
    (Y₁ Y₂ : Fin n → ℝ) :
    boolTotalLossSq v Y₁ Y₂ = (n : ℝ) * (boolRisk₁ v Y₁ + boolRisk₂ v Y₂) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [boolTotalLossSq_def, boolRisk₁_def, boolRisk₂_def, mul_add]
  congr 1 <;> field_simp [hn_pos.ne']

/-- On any `v ∈ projBin ℱ (splitCovariates p)`,
`totalLossSq p (projPredictor (splitCovariates p) v)` equals `boolTotalLossSq v`. -/
theorem totalLossSq_projPredictor_eq {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) :
    totalLossSq p (projPredictor (splitCovariates p) v) =
      boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) := by
  simp only [totalLossSq_def, boolTotalLossSq_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [projPredictor_fst_apply hv i]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [projPredictor_snd_apply hv i]

private lemma boolVecToReal_swapVec_castAdd_eq {n : ℕ} (ε : Fin n → Bool)
    (v : Fin (2 * n) → Bool) (i : Fin n) :
    boolVecToReal (swapVec ε v) ⟨i.1, by omega⟩ =
      if ε i then boolVecToReal v ⟨i.1, by omega⟩ else boolVecToReal v ⟨n + i.1, by omega⟩ := by
  let pTest : (Fin n → Fin (2 * n) × ℝ) × (Fin n → Fin (2 * n) × ℝ) :=
    (fun k ↦ (⟨k.1, by omega⟩, 0), fun k ↦ (⟨n + k.1, by omega⟩, 0))
  have hpTest (j : Fin (2 * n)) : splitCovariates pTest j = j := by
    rw [splitCovariates_def]; dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp only [pTest]; omega)
  have hcoord : coordSwapEquiv ε ⟨i.1, by omega⟩ =
      if ε i then ⟨i.1, by omega⟩ else ⟨n + i.1, by omega⟩ := by
    calc coordSwapEquiv ε ⟨i.1, by omega⟩
        = splitCovariates pTest (coordSwapEquiv ε ⟨i.1, by omega⟩) := (hpTest _).symm
      _ = splitCovariates (coordSwap ε pTest) ⟨i.1, by omega⟩ :=
          (splitCovariates_coordSwap ε pTest ⟨i.1, by omega⟩).symm
      _ = ((coordSwap ε pTest).1 i).1 := splitCovariates_castAdd (coordSwap ε pTest) i
      _ = if ε i then ⟨i.1, by omega⟩ else ⟨n + i.1, by omega⟩ := by
          by_cases hε : ε i <;> simp [coordSwap_def, pTest, hε]
  rw [boolVecToReal_swapVec_apply, hcoord]
  split_ifs <;> rfl

private lemma boolVecToReal_swapVec_natAdd_eq {n : ℕ} (ε : Fin n → Bool)
    (v : Fin (2 * n) → Bool) (i : Fin n) :
    boolVecToReal (swapVec ε v) ⟨n + i.1, by omega⟩ =
      if ε i then boolVecToReal v ⟨n + i.1, by omega⟩ else boolVecToReal v ⟨i.1, by omega⟩ := by
  let pTest : (Fin n → Fin (2 * n) × ℝ) × (Fin n → Fin (2 * n) × ℝ) :=
    (fun k ↦ (⟨k.1, by omega⟩, 0), fun k ↦ (⟨n + k.1, by omega⟩, 0))
  have hpTest (j : Fin (2 * n)) : splitCovariates pTest j = j := by
    rw [splitCovariates_def]; dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp only [pTest]; omega)
  have hcoord : coordSwapEquiv ε ⟨n + i.1, by omega⟩ =
      if ε i then ⟨n + i.1, by omega⟩ else ⟨i.1, by omega⟩ := by
    calc coordSwapEquiv ε ⟨n + i.1, by omega⟩
        = splitCovariates pTest (coordSwapEquiv ε ⟨n + i.1, by omega⟩) := (hpTest _).symm
      _ = splitCovariates (coordSwap ε pTest) ⟨n + i.1, by omega⟩ :=
          (splitCovariates_coordSwap ε pTest ⟨n + i.1, by omega⟩).symm
      _ = ((coordSwap ε pTest).2 i).1 := splitCovariates_natAdd (coordSwap ε pTest) i
      _ = if ε i then ⟨n + i.1, by omega⟩ else ⟨i.1, by omega⟩ := by
          by_cases hε : ε i <;> simp [coordSwap_def, pTest, hε]
  rw [boolVecToReal_swapVec_apply, hcoord]
  split_ifs <;> rfl

private lemma boolTotalLossSq_coordSwap {𝒳 : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (v : Fin (2 * n) → Bool) :
    boolTotalLossSq (swapVec ε v) (fun i ↦ ((coordSwap ε p).1 i).2)
        (fun i ↦ ((coordSwap ε p).2 i).2) =
      boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) := by
  simp only [boolTotalLossSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boolVecToReal_swapVec_castAdd_eq, boolVecToReal_swapVec_natAdd_eq]
  cases hc : ε i <;> simp [coordSwap_def, hc, add_comm]

private lemma measurable_boolTotalLossSq {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (v : Fin (2 * n) → Bool) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2)) := by
  simp only [boolTotalLossSq_def]
  refine Measurable.add ?_ ?_
  · exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.sub
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).pow_const 2
  · exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.sub
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).pow_const 2

/-- Binary projection vectors $v \in \mathrm{projBin}(\mathcal{F}, X_{2n})$ whose total
$2n$-sample squared loss is at most $m$. -/
noncomputable def localizedProjBin {𝒳 : Type*} {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (m : ℕ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : Finset (Fin (2 * n) → Bool) :=
  let _ := Classical.propDecidable
  (projBin ℱ (splitCovariates p)).filter fun v ↦
    boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) ≤ (m : ℝ)

/-- Membership characterization for `localizedProjBin`. -/
theorem mem_localizedProjBin_iff {𝒳 : Type*} {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (m : ℕ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (v : Fin (2 * n) → Bool) :
    v ∈ localizedProjBin ℱ m p ↔
      v ∈ projBin ℱ (splitCovariates p) ∧
        boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) ≤ (m : ℝ) := by
  classical
  dsimp only [localizedProjBin]
  simp

private lemma mem_localizedProjBin_coordSwap {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (m : ℕ) (ε : Fin n → Bool)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (v : Fin (2 * n) → Bool) :
    v ∈ localizedProjBin ℱ m (coordSwap ε p) ↔ swapVec ε v ∈ localizedProjBin ℱ m p := by
  have hloss : boolTotalLossSq v (fun i ↦ ((coordSwap ε p).1 i).2)
      (fun i ↦ ((coordSwap ε p).2 i).2) =
      boolTotalLossSq (swapVec ε v) (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) := by
    have h := boolTotalLossSq_coordSwap ε p (swapVec ε v)
    rwa [swapVec_involutive] at h
  rw [mem_localizedProjBin_iff, mem_localizedProjBin_iff, mem_projBin_coordSwap hℱ ε p v, hloss]

private lemma measurableSet_mem_localizedProjBin {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {ℱ : Set (𝒳 → ℝ)}
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (m : ℕ) (v : Fin (2 * n) → Bool) :
    MeasurableSet {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) |
      v ∈ localizedProjBin ℱ m p} := by
  rw [show {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | v ∈ localizedProjBin ℱ m p} =
      {p | v ∈ projBin ℱ (splitCovariates p)} ∩
        {p | boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) ≤ (m : ℝ)} by
    ext p; exact mem_localizedProjBin_iff ℱ m p v]
  exact (measurableSet_mem_projBin hf_proj_meas v).inter
    (measurableSet_le (measurable_boolTotalLossSq v) measurable_const)

/-- Event of split $2n$-samples whose labels all take values in $\{0, 1\}$. -/
def binaryEvent {𝒳 : Type*} (n : ℕ) : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :=
  {p | (∀ i, (p.1 i).2 = 0 ∨ (p.1 i).2 = 1) ∧ (∀ i, (p.2 i).2 = 0 ∨ (p.2 i).2 = 1)}

private lemma binaryEvent_coordSwap {𝒳 : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    coordSwap ε p ∈ binaryEvent n ↔ p ∈ binaryEvent n := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> cases hc : ε i
  · have := h2 i; rwa [coordSwap_snd, hc] at this
  · have := h1 i; rwa [coordSwap_fst, hc] at this
  · have := h1 i; rwa [coordSwap_fst, hc] at this
  · have := h2 i; rwa [coordSwap_snd, hc] at this
  · simp [coordSwap_def, hc, h2 i]
  · simp [coordSwap_def, hc, h1 i]
  · simp [coordSwap_def, hc, h1 i]
  · simp [coordSwap_def, hc, h2 i]

private lemma measurableSet_binaryEvent {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ) :
    MeasurableSet (binaryEvent (𝒳 := 𝒳) n) := by
  have hS : MeasurableSet ({0, 1} : Set ℝ) :=
    (Set.finite_singleton (1 : ℝ) |>.insert 0).measurableSet
  have h_eq : binaryEvent (𝒳 := 𝒳) n =
      (⋂ i : Fin n, {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | (p.1 i).2 ∈ ({0, 1} : Set ℝ)}) ∩
        ⋂ i : Fin n, {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | (p.2 i).2 ∈ ({0, 1} : Set ℝ)} := by
    ext p; simp [binaryEvent]
  rw [h_eq]
  exact (MeasurableSet.iInter fun i ↦ hS.preimage
    (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).inter
    (MeasurableSet.iInter fun i ↦ hS.preimage
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))

/-- Under binary labels almost surely under $P$, `splitSampleZ Z ω` lies in `binaryEvent n`
almost surely under $\mu$. -/
theorem ae_mem_binaryEvent {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n : ℕ} {P : Measure (𝒳 × ℝ)} {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    ∀ᵐ ω ∂μ, splitSampleZ Z ω ∈ binaryEvent n := by
  have hS : MeasurableSet ({0, 1} : Set ℝ) :=
    (Set.finite_singleton (1 : ℝ) |>.insert 0).measurableSet
  have hP_mem : ∀ᵐ z ∂P, z.2 ∈ ({0, 1} : Set ℝ) := by
    filter_upwards [hP_Y] with z hz; simpa using hz
  have h_each (j : Fin (2 * n)) : ∀ᵐ ω ∂μ, (Z j ω).2 = 0 ∨ (Z j ω).2 = 1 := by
    rw [ae_iff]
    change μ {ω | Z j ω ∉ Prod.snd ⁻¹' ({0, 1} : Set ℝ)} = 0
    rw [(hZ_law j).measure_eq (hS.preimage measurable_snd).compl]
    exact ae_iff.mp hP_mem
  have h_all : ∀ᵐ ω ∂μ, ∀ j : Fin (2 * n), (Z j ω).2 = 0 ∨ (Z j ω).2 = 1 :=
    ae_all_iff.mpr h_each
  filter_upwards [h_all] with ω hω
  exact ⟨fun i ↦ by simpa using hω ⟨i.1, by omega⟩,
    fun i ↦ by simpa using hω ⟨n + i.1, by omega⟩⟩

private lemma splitLabels_boolTotalLossSq {𝒳 : Type*} {n : ℕ}
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (v : Fin (2 * n) → Bool) :
    let Y₂ₙ : Fin (2 * n) → ℝ :=
      fun j ↦ if h : j.1 < n then (p.1 ⟨j.1, h⟩).2 else (p.2 ⟨j.1 - n, by omega⟩).2
    (∑ j : Fin (2 * n), (boolVecToReal v j - Y₂ₙ j) ^ 2) =
      boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) := by
  dsimp only
  let e := splitFinEquiv n
  let Y₂ₙ : Fin (2 * n) → ℝ :=
    fun j ↦ if h : j.1 < n then (p.1 ⟨j.1, h⟩).2 else (p.2 ⟨j.1 - n, by omega⟩).2
  rw [← Fintype.sum_equiv e (fun x ↦ (boolVecToReal v (e x) - Y₂ₙ (e x)) ^ 2)
    (fun j ↦ (boolVecToReal v j - Y₂ₙ j) ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type,
    boolTotalLossSq_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, splitFinEquiv, Y₂ₙ, i.isLt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ n + i.1 < n := by omega
    simp [e, splitFinEquiv, Y₂ₙ, hnot]

private lemma card_finset_subset_projBin_le_pow {𝒳 : Type*} {n d s : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    (hd : 1 ≤ d) {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp : p ∈ binaryEvent n)
    {S : Finset (Fin (2 * n) → Bool)} (hS_sub : S ⊆ projBin ℱ (splitCovariates p)) {m : ℕ}
    (hS_m : ∀ v ∈ S, boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) ≤ (m : ℝ)) :
    (S.card : ℝ) ≤ (Real.exp 1 * (s + 1 : ℝ) * (max m d : ℝ) / (d : ℝ)) ^ d := by
  classical
  let X₂ₙ := splitCovariates p
  let Y₂ₙ : Fin (2 * n) → ℝ :=
    fun j ↦ if h : j.1 < n then (p.1 ⟨j.1, h⟩).2 else (p.2 ⟨j.1 - n, by omega⟩).2
  have hY₂ₙ : ∀ j : Fin (2 * n), Y₂ₙ j = 0 ∨ Y₂ₙ j = 1 := fun j ↦ by
    dsimp only [Y₂ₙ]
    by_cases hj : j.1 < n
    · simp only [hj, ↓reduceDIte]; exact hp.1 ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]; exact hp.2 ⟨j.1 - n, by omega⟩
  have h_img_sub : S.image boolVecToReal ⊆ sampleProjection ℱ X₂ₙ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact mem_projBin_iff.mp (hS_sub hv)
  have h_img_m : ∀ w ∈ S.image boolVecToReal, ∑ j : Fin (2 * n), (w j - Y₂ₙ j) ^ 2 ≤ (m : ℝ) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [show (∑ j : Fin (2 * n), (boolVecToReal v j - Y₂ₙ j) ^ 2) =
        boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) from
      splitLabels_boolTotalLossSq p v]
    exact hS_m v hv
  have hcard : S.card = (S.image boolVecToReal).card :=
    (Finset.card_image_of_injective S boolVecToReal_injective).symm
  rw [hcard]
  exact card_mistakeShell_le_pow_of_sum_sq_le hℱ hvc hs hd hY₂ₙ h_img_sub h_img_m

private lemma card_projBin_le_exp_mul {𝒳 : Type*} {n d : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hd : 1 ≤ d) (hdn : d ≤ n)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    ((projBin ℱ (splitCovariates p)).card : ℝ) ≤
      (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  rw [card_projBin hℱ]
  refine (hℱ.card_sampleProjection_le_exp_mul_div_pow hvc hd (by omega)
    (splitCovariates p)).trans_eq ?_
  push_cast
  ring_nf

private lemma boolTotalLossSq_eq_nat_of_binary {𝒳 : Type*} {n : ℕ}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp : p ∈ binaryEvent n)
    (v : Fin (2 * n) → Bool) :
    ∃ k : ℕ, boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) = (k : ℝ) ∧ k ≤ 2 * n := by
  classical
  let K₁ : ℕ := ∑ i : Fin n, if boolVecToReal v ⟨i.1, by omega⟩ = (p.1 i).2 then 0 else 1
  let K₂ : ℕ := ∑ i : Fin n, if boolVecToReal v ⟨n + i.1, by omega⟩ = (p.2 i).2 then 0 else 1
  refine ⟨K₁ + K₂, ?_, ?_⟩
  · have h1 (i : Fin n) : (boolVecToReal v ⟨i.1, by omega⟩ - (p.1 i).2) ^ 2 =
        ((if boolVecToReal v ⟨i.1, by omega⟩ = (p.1 i).2 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
      cases hv : v ⟨i.1, by omega⟩ <;> rcases hp.1 i with hy | hy <;>
        simp [boolVecToReal_apply, hv, hy]
    have h2 (i : Fin n) : (boolVecToReal v ⟨n + i.1, by omega⟩ - (p.2 i).2) ^ 2 =
        ((if boolVecToReal v ⟨n + i.1, by omega⟩ = (p.2 i).2 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
      cases hv : v ⟨n + i.1, by omega⟩ <;> rcases hp.2 i with hy | hy <;>
        simp [boolVecToReal_apply, hv, hy]
    rw [boolTotalLossSq_def]; dsimp only [K₁, K₂]; rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ h1 i
    · exact Finset.sum_congr rfl fun i _ ↦ h2 i
  · have hb1 : K₁ ≤ n := by
      dsimp only [K₁]
      exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ by
        split_ifs <;> omega).trans_eq (by simp)
    have hb2 : K₂ ≤ n := by
      dsimp only [K₂]
      exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ by
        split_ifs <;> omega).trans_eq (by simp)
    omega

private lemma geom_sum_Icc_exp_neg_le {N : ℕ} :
    (∑ j ∈ Finset.Icc 1 N, (Real.exp (-1 / 6912 : ℝ)) ^ j) ≤ 6912 := by
  set r : ℝ := Real.exp (-1 / 6912 : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_add : (6913 / 6912 : ℝ) ≤ Real.exp (1 / 6912 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 6912 : ℝ)]
  have hr_le : r ≤ 6912 / 6913 := by
    rw [show r = (Real.exp (1 / 6912 : ℝ))⁻¹ by
      dsimp only [r]; rw [← Real.exp_neg]; congr 1; ring]
    exact (inv_anti₀ (by norm_num) h_add).trans_eq (by norm_num)
  have h_one_sub : (1 / 6913 : ℝ) ≤ 1 - r := by linarith
  have h_geom := geom_sum_mul_of_le_one hr_lt.le (N + 1)
  have h_sum_all : ∑ j ∈ Finset.range (N + 1), r ^ j ≤ 6913 := by
    have hmul : (∑ j ∈ Finset.range (N + 1), r ^ j) * (1 - r) ≤ 1 := by
      rw [h_geom]; linarith [pow_nonneg hr_pos.le (N + 1)]
    have hmul2 : (∑ j ∈ Finset.range (N + 1), r ^ j) * (1 / 6913 : ℝ) ≤
        (∑ j ∈ Finset.range (N + 1), r ^ j) * (1 - r) :=
      mul_le_mul_of_nonneg_left h_one_sub
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _)
    linarith
  have h_split : ∑ j ∈ Finset.range (N + 1), r ^ j =
      1 + ∑ j ∈ Finset.Icc 1 N, r ^ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos N)), pow_zero]
    congr 1
    refine Finset.sum_congr (by ext k; simp; omega) fun _ _ ↦ rfl
  linarith

/-- **Localized partition-function log bound**: summing $\exp(-\frac{n}{3456}(R_1 + R_2 -
R_1(v_1) - R_2(v_1)))$ over all $v \in \mathrm{projBin}(p)$ grouped into
mistake shells above $m^\star$ gives logarithm at most $21 d \log(e s \frac{m^\star + d}{d})$. -/
theorem sum_exp_neg_localized_le {𝒳 : Type*} {n d s mStar : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    (hd : 1 ≤ d) (hs_pos : 1 ≤ s) (hdn : d ≤ n) (hm_ge : d ≤ mStar)
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp : p ∈ binaryEvent n)
    {v₁ : Fin (2 * n) → Bool} (hv₁ : v₁ ∈ projBin ℱ (splitCovariates p))
    (hv₁_m : boolTotalLossSq v₁ (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) ≤ (mStar : ℝ))
    (hv₁_min : ∀ v ∈ projBin ℱ (splitCovariates p),
      boolTotalLossSq v₁ (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2) ≤
        boolTotalLossSq v (fun i ↦ (p.1 i).2) (fun i ↦ (p.2 i).2)) :
    let Y₁ := fun i ↦ (p.1 i).2; let Y₂ := fun i ↦ (p.2 i).2
    let M₀ : ℝ := ((mStar : ℝ) + (d : ℝ)) / (d : ℝ)
    Real.log (∑ v ∈ projBin ℱ (splitCovariates p),
      Real.exp (-((n : ℝ) / 3456) *
        (boolRisk₁ v Y₁ + boolRisk₂ v Y₂ - boolRisk₁ v₁ Y₁ - boolRisk₂ v₁ Y₂))) ≤
      21 * (d : ℝ) * Real.log (Real.exp 1 * (s : ℝ) * M₀) := by
  classical
  dsimp only
  have hn : 0 < n := Nat.lt_of_lt_of_le hd hdn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_real : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs_pos
  set Y₁ := fun i ↦ (p.1 i).2; set Y₂ := fun i ↦ (p.2 i).2
  set M₀ : ℝ := ((mStar : ℝ) + (d : ℝ)) / (d : ℝ)
  have hM₀_ge : 1 ≤ M₀ := by
    rw [le_div_iff₀ hd_pos]; linarith [show (0 : ℝ) ≤ mStar by positivity]
  let B_fin := projBin ℱ (splitCovariates p)
  choose K hK_eq using fun v : Fin (2 * n) → Bool ↦ boolTotalLossSq_eq_nat_of_binary hp v
  let w : (Fin (2 * n) → Bool) → ℝ := fun v ↦
    Real.exp (-((n : ℝ) / 3456) *
      (boolRisk₁ v Y₁ + boolRisk₂ v Y₂ - boolRisk₁ v₁ Y₁ - boolRisk₂ v₁ Y₂))
  have hw_eq (v : Fin (2 * n) → Bool) :
      w v = Real.exp (-(boolTotalLossSq v Y₁ Y₂ - boolTotalLossSq v₁ Y₁ Y₂) / 3456) := by
    dsimp only [w]
    rw [boolTotalLossSq_eq_mul_add_boolRisk hn v Y₁ Y₂,
      boolTotalLossSq_eq_mul_add_boolRisk hn v₁ Y₁ Y₂]
    congr 1; ring
  have hw_pos (v : Fin (2 * n) → Bool) : 0 < w v := Real.exp_pos _
  let H₀ : Finset (Fin (2 * n) → Bool) := B_fin.filter fun v ↦ K v ≤ mStar
  let Shell : ℕ → Finset (Fin (2 * n) → Bool) := fun j ↦ B_fin.filter fun v ↦ K v = mStar + j
  have hB_sub : B_fin ⊆ H₀ ∪ (Finset.Icc 1 (2 * n)).biUnion Shell := by
    intro v hv
    by_cases hle : K v ≤ mStar
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K v - mStar, ?_, ?_⟩)
      · have hle2 := (hK_eq v).2
        rw [Finset.mem_Icc]; omega
      · refine Finset.mem_filter.mpr ⟨hv, ?_⟩; omega
  have h_union_le (A B : Finset (Fin (2 * n) → Bool)) :
      ∑ v ∈ A ∪ B, w v ≤ ∑ v ∈ A, w v + ∑ v ∈ B, w v := by
    rw [← Finset.sum_filter_add_sum_filter_not (A ∪ B) (· ∈ A) w]
    have h1 : (A ∪ B).filter (· ∈ A) = A := by ext x; simp
    have h2 : (A ∪ B).filter (· ∉ A) ⊆ B := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_union] at hx; tauto
    rw [h1]
    exact add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg h2 fun v _ _ ↦ (hw_pos v).le)
  have h_biUnion_le (t : Finset ℕ) :
      ∑ v ∈ t.biUnion Shell, w v ≤ ∑ j ∈ t, ∑ v ∈ Shell j, w v := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (h_union_le _ _).trans (add_le_add le_rfl ih)
  have h_sum_le : ∑ v ∈ B_fin, w v ≤
      ∑ v ∈ H₀, w v + ∑ j ∈ Finset.Icc 1 (2 * n), ∑ v ∈ Shell j, w v := by
    calc ∑ v ∈ B_fin, w v
        ≤ ∑ v ∈ H₀ ∪ (Finset.Icc 1 (2 * n)).biUnion Shell, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun v _ _ ↦ (hw_pos v).le
      _ ≤ ∑ v ∈ H₀, w v + ∑ v ∈ (Finset.Icc 1 (2 * n)).biUnion Shell, w v :=
          h_union_le _ _
      _ ≤ ∑ v ∈ H₀, w v + ∑ j ∈ Finset.Icc 1 (2 * n), ∑ v ∈ Shell j, w v :=
          add_le_add le_rfl (h_biUnion_le _)
  let B₀ : ℝ := (Real.exp 1 * (s + 1 : ℝ) * M₀) ^ d
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hH₀_le : ∑ v ∈ H₀, w v ≤ B₀ := by
    have hw1 : ∀ v ∈ H₀, w v ≤ 1 := fun v hv ↦ by
      rw [hw_eq v, Real.exp_le_one_iff]
      have hm := hv₁_min v (Finset.mem_filter.mp hv).1
      linarith
    have hH₀_sub : H₀ ⊆ B_fin := Finset.filter_subset _ _
    have hH₀_m : ∀ v ∈ H₀, boolTotalLossSq v Y₁ Y₂ ≤ (mStar : ℝ) := fun v hv ↦ by
      rw [(hK_eq v).1]
      exact_mod_cast (Finset.mem_filter.mp hv).2
    have hcard := card_finset_subset_projBin_le_pow hℱ hvc hs hd hp hH₀_sub hH₀_m
    have hmax : max (mStar : ℝ) (d : ℝ) / (d : ℝ) ≤ M₀ := by
      rw [max_eq_left (Nat.cast_le.mpr hm_ge : (d : ℝ) ≤ mStar)]
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    calc ∑ v ∈ H₀, w v ≤ ∑ _v ∈ H₀, (1 : ℝ) := Finset.sum_le_sum hw1
      _ = (H₀.card : ℝ) := by simp
      _ ≤ (Real.exp 1 * (s + 1 : ℝ) * max (mStar : ℝ) (d : ℝ) / (d : ℝ)) ^ d := hcard
      _ = (Real.exp 1 * (s + 1 : ℝ) * (max (mStar : ℝ) (d : ℝ) / (d : ℝ))) ^ d := by ring
      _ ≤ B₀ := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hmax (by positivity)) d
  have hShell_le (j : ℕ) (_ : j ∈ Finset.Icc 1 (2 * n)) :
      ∑ v ∈ Shell j, w v ≤ B₀ * 6912 ^ d * (Real.exp (-1 / 6912 : ℝ)) ^ j := by
    have hS_sub : Shell j ⊆ B_fin := Finset.filter_subset _ _
    have hS_m : ∀ v ∈ Shell j, boolTotalLossSq v Y₁ Y₂ ≤ ((mStar + j : ℕ) : ℝ) := fun v hv ↦ by
      rw [(hK_eq v).1, (Finset.mem_filter.mp hv).2]
    have hcard := card_finset_subset_projBin_le_pow hℱ hvc hs hd hp hS_sub hS_m
    have hw_j : ∀ v ∈ Shell j, w v ≤ Real.exp (-(j : ℝ) / 3456) := fun v hv ↦ by
      rw [hw_eq v, Real.exp_le_exp]
      have hKt : boolTotalLossSq v Y₁ Y₂ = (mStar : ℝ) + (j : ℝ) := by
        rw [(hK_eq v).1, (Finset.mem_filter.mp hv).2]; push_cast; ring
      linarith
    have hm_le : max ((mStar + j : ℕ) : ℝ) (d : ℝ) = (mStar : ℝ) + (j : ℝ) := by
      rw [max_eq_left (Nat.cast_le.mpr (by omega : d ≤ mStar + j))]
      push_cast; ring
    let u : ℝ := (j : ℝ) / ((mStar : ℝ) + (d : ℝ))
    have hdiv_le : ((mStar : ℝ) + (j : ℝ)) / (d : ℝ) ≤ M₀ * (1 + u) := by
      have hmd_pos : (0 : ℝ) < (mStar : ℝ) + (d : ℝ) := by positivity
      dsimp only [M₀, u]
      have h_eq : ((mStar : ℝ) + (d : ℝ)) / (d : ℝ) * (1 + (j : ℝ) / ((mStar : ℝ) + (d : ℝ))) =
          ((mStar : ℝ) + (d : ℝ) + (j : ℝ)) / (d : ℝ) := by
        field_simp [hd_pos.ne', hmd_pos.ne']
      rw [h_eq]
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have h_u_exp : 1 + u ≤ 6912 * Real.exp (u / 6912) := by
      calc 1 + u ≤ 6912 * (1 + u / 6912) := by linarith
        _ ≤ 6912 * Real.exp (u / 6912) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u / 6912)]) (by norm_num)
    have h_du : (d : ℝ) * u ≤ (j : ℝ) := by
      dsimp only [u]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (mStar : ℝ) + (d : ℝ))]
      nlinarith [show (0 : ℝ) ≤ mStar by positivity, show (0 : ℝ) ≤ j by positivity]
    have h_pow_u : (1 + u) ^ d ≤ 6912 ^ d * Real.exp ((j : ℝ) / 6912) := by
      calc (1 + u) ^ d ≤ (6912 * Real.exp (u / 6912)) ^ d :=
            pow_le_pow_left₀ (by positivity) h_u_exp d
        _ = 6912 ^ d * (Real.exp (u / 6912)) ^ d := mul_pow _ _ _
        _ = 6912 ^ d * Real.exp ((d : ℝ) * (u / 6912)) := by rw [← Real.exp_nat_mul]
        _ ≤ 6912 ^ d * Real.exp ((j : ℝ) / 6912) := by gcongr; linarith
    have h_card_j : ((Shell j).card : ℝ) ≤ B₀ * 6912 ^ d * Real.exp ((j : ℝ) / 6912) := by
      calc ((Shell j).card : ℝ)
          ≤ (Real.exp 1 * (s + 1 : ℝ) * (((mStar : ℝ) + (j : ℝ)) / (d : ℝ))) ^ d := by
            refine hcard.trans_eq ?_; rw [hm_le]; ring_nf
        _ ≤ (Real.exp 1 * (s + 1 : ℝ) * (M₀ * (1 + u))) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) d
        _ = B₀ * (1 + u) ^ d := by dsimp only [B₀]; rw [← mul_pow]; ring_nf
        _ ≤ B₀ * (6912 ^ d * Real.exp ((j : ℝ) / 6912)) :=
            mul_le_mul_of_nonneg_left h_pow_u hB₀_nn
        _ = B₀ * 6912 ^ d * Real.exp ((j : ℝ) / 6912) := by ring
    have h_exp_prod : Real.exp ((j : ℝ) / 6912) * Real.exp (-(j : ℝ) / 3456) =
        (Real.exp (-1 / 6912 : ℝ)) ^ j := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; ring
    calc ∑ v ∈ Shell j, w v
        ≤ ∑ _v ∈ Shell j, Real.exp (-(j : ℝ) / 3456) := Finset.sum_le_sum hw_j
      _ = ((Shell j).card : ℝ) * Real.exp (-(j : ℝ) / 3456) := by simp
      _ ≤ (B₀ * 6912 ^ d * Real.exp ((j : ℝ) / 6912)) * Real.exp (-(j : ℝ) / 3456) :=
          mul_le_mul_of_nonneg_right h_card_j (Real.exp_pos _).le
      _ = B₀ * 6912 ^ d * (Real.exp (-1 / 6912 : ℝ)) ^ j := by rw [mul_assoc, h_exp_prod]
  have h_tail_sum :
      ∑ j ∈ Finset.Icc 1 (2 * n), ∑ v ∈ Shell j, w v ≤ B₀ * 6912 ^ d * 6912 := by
    calc ∑ j ∈ Finset.Icc 1 (2 * n), ∑ v ∈ Shell j, w v
        ≤ ∑ j ∈ Finset.Icc 1 (2 * n), B₀ * 6912 ^ d * (Real.exp (-1 / 6912 : ℝ)) ^ j :=
          Finset.sum_le_sum hShell_le
      _ = (B₀ * 6912 ^ d) * ∑ j ∈ Finset.Icc 1 (2 * n), (Real.exp (-1 / 6912 : ℝ)) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (B₀ * 6912 ^ d) * 6912 :=
          mul_le_mul_of_nonneg_left geom_sum_Icc_exp_neg_le (by positivity)
  have h_6912_le : (1 : ℝ) + 6912 ^ d * 6912 ≤ (2 * 6912 ^ 2 : ℝ) ^ d := by
    have h2_le_pow : (2 : ℝ) ≤ 2 ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    have hpow2 : (6912 : ℝ) ^ d * 6912 ^ d = (6912 ^ 2 : ℝ) ^ d := by
      rw [← mul_pow]; ring_nf
    calc (1 : ℝ) + 6912 ^ d * 6912 ≤ 6912 ^ d * 6912 ^ d + 6912 ^ d * 6912 ^ d := by
          gcongr
          · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
              (one_le_pow₀ (by norm_num))
          · simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6912) hd
      _ = 2 * (6912 ^ 2 : ℝ) ^ d := by rw [hpow2]; ring
      _ ≤ 2 ^ d * (6912 ^ 2 : ℝ) ^ d := by gcongr
      _ = (2 * 6912 ^ 2 : ℝ) ^ d := by rw [← mul_pow]
  have h_exp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h_const_le : (4 * 6912 ^ 2 : ℝ) ≤ (Real.exp 1) ^ 20 := by
    have hpow20 : (2.718 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) h_exp_gt.le 20
    linarith [show (4 * 6912 ^ 2 : ℝ) ≤ (2.718 : ℝ) ^ 20 by norm_num]
  have h_e_le : Real.exp 1 ≤ Real.exp 1 * (s : ℝ) * M₀ := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) * M₀ := one_le_mul_of_one_le_of_one_le hs_real hM₀_ge
    calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ Real.exp 1 * ((s : ℝ) * M₀) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp 1 * (s : ℝ) * M₀ := by ring
  have h_base_le : (2 * 6912 ^ 2 : ℝ) * (Real.exp 1 * (s + 1 : ℝ) * M₀) ≤
      (Real.exp 1 * (s : ℝ) * M₀) ^ 21 := by
    have hs1 : (s + 1 : ℝ) ≤ 2 * (s : ℝ) := by linarith
    have hpow20 : (Real.exp 1) ^ 20 ≤ (Real.exp 1 * (s : ℝ) * M₀) ^ 20 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h_e_le 20
    calc (2 * 6912 ^ 2 : ℝ) * (Real.exp 1 * (s + 1 : ℝ) * M₀)
        ≤ (2 * 6912 ^ 2 : ℝ) * (Real.exp 1 * (2 * (s : ℝ)) * M₀) := by gcongr
      _ = (4 * 6912 ^ 2 : ℝ) * (Real.exp 1 * (s : ℝ) * M₀) := by ring
      _ ≤ (Real.exp 1 * (s : ℝ) * M₀) ^ 20 * (Real.exp 1 * (s : ℝ) * M₀) := by
          gcongr; exact h_const_le.trans hpow20
      _ = (Real.exp 1 * (s : ℝ) * M₀) ^ 21 := by ring
  have h_sum_pos : 0 < ∑ v ∈ B_fin, w v :=
    Finset.sum_pos (fun v _ ↦ hw_pos v) ⟨v₁, hv₁⟩
  have h_total_le : ∑ v ∈ B_fin, w v ≤ (Real.exp 1 * (s : ℝ) * M₀) ^ (21 * d) := by
    calc ∑ v ∈ B_fin, w v
        ≤ B₀ + B₀ * 6912 ^ d * 6912 := by linarith
      _ = B₀ * (1 + 6912 ^ d * 6912) := by ring
      _ ≤ B₀ * (2 * 6912 ^ 2 : ℝ) ^ d := mul_le_mul_of_nonneg_left h_6912_le hB₀_nn
      _ = ((2 * 6912 ^ 2 : ℝ) * (Real.exp 1 * (s + 1 : ℝ) * M₀)) ^ d := by
          dsimp only [B₀]; rw [← mul_pow]; ring_nf
      _ ≤ ((Real.exp 1 * (s : ℝ) * M₀) ^ 21) ^ d :=
          pow_le_pow_left₀ (by positivity) h_base_le d
      _ = (Real.exp 1 * (s : ℝ) * M₀) ^ (21 * d) := by rw [← pow_mul]
  calc Real.log (∑ v ∈ B_fin, w v)
      ≤ Real.log ((Real.exp 1 * (s : ℝ) * M₀) ^ (21 * d)) :=
        Real.log_le_log h_sum_pos h_total_le
    _ = (21 * d : ℕ) * Real.log (Real.exp 1 * (s : ℝ) * M₀) := Real.log_pow _ _
    _ = 21 * (d : ℝ) * Real.log (Real.exp 1 * (s : ℝ) * M₀) := by push_cast; ring

end MistakeShellPartition

/-! ### 2. Five-Event Tail Bounds and Algebraic Absorption -/

section TailEvents

/-- Hanneke–Yang logarithmic absorption inequality:
$\log(e s \cdot 18 (A + B)) \le 4 \log(e s A) + B$ for $s \ge 1$, $A \ge 1$, $B \ge 0$. -/
theorem hanneke_log_absorb {s : ℕ} (hs_pos : 1 ≤ s) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) :
    Real.log (Real.exp 1 * (s : ℝ) * (18 * (A + B))) ≤
      4 * Real.log (Real.exp 1 * (s : ℝ) * A) + B := by
  have hs_real : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs_pos
  have hAB : A + B ≤ A * Real.exp B := by
    calc A + B ≤ A + A * B := by nlinarith
      _ = A * (1 + B) := by ring
      _ ≤ A * Real.exp B := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp B])
          (by linarith)
  have h_prod_pos : 0 < Real.exp 1 * (s : ℝ) * (18 * (A + B)) := by positivity
  have h_le : Real.exp 1 * (s : ℝ) * (18 * (A + B)) ≤
      (18 * (Real.exp 1 * (s : ℝ) * A)) * Real.exp B := by
    calc Real.exp 1 * (s : ℝ) * (18 * (A + B))
        ≤ Real.exp 1 * (s : ℝ) * (18 * (A * Real.exp B)) := by gcongr
      _ = (18 * (Real.exp 1 * (s : ℝ) * A)) * Real.exp B := by ring
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 * (s : ℝ) * A) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 * (s : ℝ) * A := by
      nlinarith [Real.exp_pos 1,
        show (1 : ℝ) ≤ (s : ℝ) * A from one_le_mul_of_one_le_of_one_le hs_real hA]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (s : ℝ) * A) := Real.log_le_log (Real.exp_pos 1) h1
  have h_exp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h18_lt : (18 : ℝ) ≤ (Real.exp 1) ^ 3 := by
    have hpow3 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h_exp_gt.le 3
    linarith [show (18 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
  have hlog18 : Real.log 18 ≤ 3 := by
    calc Real.log 18 ≤ Real.log ((Real.exp 1) ^ 3) := Real.log_le_log (by norm_num) h18_lt
      _ = (3 : ℕ) * Real.log (Real.exp 1) := Real.log_pow _ 3
      _ = 3 := by simp
  calc Real.log (Real.exp 1 * (s : ℝ) * (18 * (A + B)))
      ≤ Real.log ((18 * (Real.exp 1 * (s : ℝ) * A)) * Real.exp B) :=
        Real.log_le_log h_prod_pos h_le
    _ = Real.log (18 * (Real.exp 1 * (s : ℝ) * A)) + Real.log (Real.exp B) :=
        Real.log_mul (by positivity) (Real.exp_pos B).ne'
    _ = (Real.log 18 + Real.log (Real.exp 1 * (s : ℝ) * A)) + B := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
    _ ≤ (3 * Real.log (Real.exp 1 * (s : ℝ) * A) + Real.log (Real.exp 1 * (s : ℝ) * A)) + B := by
        linarith
    _ = 4 * Real.log (Real.exp 1 * (s : ℝ) * A) + B := by ring

private lemma measurable_boolRisk₁' {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (v : Fin (2 * n) → Bool) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      boolRisk₁ v (fun i ↦ (p.1 i).2)) := by
  simp only [boolRisk₁_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.sub
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).pow_const 2).div
    measurable_const

private lemma measurable_boolRisk₂' {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (v : Fin (2 * n) → Bool) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      boolRisk₂ v (fun i ↦ (p.2 i).2)) := by
  simp only [boolRisk₂_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.sub
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).pow_const 2).div
    measurable_const

/-- Bernstein upper tail for a near-optimal binary classifier $\theta_0 \in \mathcal{F}$
satisfying $R(\theta_0) < R(f^\star) + d / n$. -/
theorem compl_bernstein_vc_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_meas : ∀ f ∈ ℱ, Measurable f) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let RStar := ⨅ θ : ↥ℱ, populationRisk P θ.1
    ∃ θ₀ : ↥ℱ, populationRisk P θ₀.1 < RStar + (d : ℝ) / (n : ℝ) ∧
      μ {ω | totalLossSq (splitSampleZ Z ω) θ₀.1 <
        3 * (n : ℝ) * RStar + 3 * (d : ℝ) + (5 / 3 : ℝ) * Real.log (4 / δ)}ᶜ ≤
        ENNReal.ofReal (δ / 4) := by
  have : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let RStar : ℝ := ⨅ θ : ↥ℱ, populationRisk P θ.1
  have : Nonempty ↥ℱ := ⟨⟨hℱ_ne.some, hℱ_ne.some_mem⟩⟩
  have hθ₀_ex : ∃ θ₀ : ↥ℱ, populationRisk P θ₀.1 < RStar + (d : ℝ) / (n : ℝ) := by
    by_contra h
    push Not at h
    have hle : RStar + (d : ℝ) / (n : ℝ) ≤ RStar := le_ciInf h
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith [show (0 : ℝ) < (d : ℝ) / (n : ℝ) by positivity]
  obtain ⟨θ₀, hθ₀_lt⟩ := hθ₀_ex
  refine ⟨θ₀, hθ₀_lt, ?_⟩
  let g : 𝒳 × ℝ → ℝ := fun z ↦ (θ₀.1 z.1 - z.2) ^ 2
  have hg_meas : Measurable g :=
    (((hf_meas θ₀.1 θ₀.2).comp measurable_fst).sub measurable_snd).pow_const 2
  have hg_nn : ∀ᵐ z ∂P, 0 ≤ g z := ae_of_all _ fun _ ↦ sq_nonneg _
  have hg_le : ∀ᵐ z ∂P, g z ≤ 1 := by
    filter_upwards [hP_Y] with z hz
    rcases hℱ θ₀.1 θ₀.2 z.1 with hz_θ | hz_θ <;> rcases hz with hy | hy <;> simp [g, hz_θ, hy]
  have hbern := bernstein_nonneg_upper_tail (hn := show 0 < 2 * n by omega) hZ_indep hZ_law
    hg_meas one_pos hg_nn hg_le (η := δ / 4) (by positivity) (by linarith)
  have hL : Real.log (1 / (δ / 4)) = Real.log (4 / δ) := by congr 1; ring
  rw [hL] at hbern
  let m₀ : ℝ := ∫ z, g z ∂P
  have hm₀_eq : m₀ = populationRisk P θ₀.1 := rfl
  have hm₀_nn : 0 ≤ m₀ := populationRisk_nonneg P θ₀.1
  have hL_nn : 0 ≤ Real.log (4 / δ) :=
    (Real.log_pos (by rw [one_lt_div hδ0]; linarith)).le
  let BSet : Set Ω := {ω |
    Real.sqrt ((2 * 1 * m₀ * Real.log (4 / δ)) / ((2 * n : ℕ) : ℝ)) +
      (2 * 1 * Real.log (4 / δ)) / (3 * ((2 * n : ℕ) : ℝ)) ≤
    (∑ i : Fin (2 * n), g (Z i ω)) / ((2 * n : ℕ) : ℝ) - m₀}
  have hsub : {ω | totalLossSq (splitSampleZ Z ω) θ₀.1 <
      3 * (n : ℝ) * RStar + 3 * (d : ℝ) + (5 / 3 : ℝ) * Real.log (4 / δ)}ᶜ ⊆ BSet := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_ofPred, not_lt] at hω
    rw [Set.mem_ofPred]
    by_contra hlt
    rw [not_le] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < (2 * n : ℕ) by positivity)
    have h2n_ne : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
    have h_sum_eq : ∑ i : Fin (2 * n), g (Z i ω) = totalLossSq (splitSampleZ Z ω) θ₀.1 :=
      sum_fin_two_mul_eq_totalLossSq Z ω θ₀.1
    have h_lhs_mul : ((2 * n : ℕ) : ℝ) *
        ((∑ i : Fin (2 * n), g (Z i ω)) / ((2 * n : ℕ) : ℝ) - m₀) =
        totalLossSq (splitSampleZ Z ω) θ₀.1 - 2 * (n : ℝ) * m₀ := by
      rw [h_sum_eq, mul_sub, mul_div_cancel₀ _ h2n_ne]
      push_cast; ring
    have h_sqrt_mul : ((2 * n : ℕ) : ℝ) *
        Real.sqrt ((2 * 1 * m₀ * Real.log (4 / δ)) / ((2 * n : ℕ) : ℝ)) =
        Real.sqrt (4 * (n : ℝ) * m₀ * Real.log (4 / δ)) := by
      have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      calc ((2 * n : ℕ) : ℝ) *
            Real.sqrt ((2 * 1 * m₀ * Real.log (4 / δ)) / ((2 * n : ℕ) : ℝ))
          = Real.sqrt (((2 * n : ℕ) : ℝ) ^ 2) *
              Real.sqrt ((2 * 1 * m₀ * Real.log (4 / δ)) / ((2 * n : ℕ) : ℝ)) := by
            rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (((2 * n : ℕ) : ℝ) ^ 2 *
              ((2 * 1 * m₀ * Real.log (4 / δ)) / ((2 * n : ℕ) : ℝ))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (4 * (n : ℝ) * m₀ * Real.log (4 / δ)) := by
            congr 1; rw [h2n_cast]; field_simp [hn_pos.ne']; ring
    have h_amgm : Real.sqrt (4 * (n : ℝ) * m₀ * Real.log (4 / δ)) ≤
        (n : ℝ) * m₀ + Real.log (4 / δ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg ((n : ℝ) * m₀ - Real.log (4 / δ))]
    have h_rem : ((2 * n : ℕ) : ℝ) * ((2 * 1 * Real.log (4 / δ)) / (3 * ((2 * n : ℕ) : ℝ))) =
        (2 / 3 : ℝ) * Real.log (4 / δ) := by
      field_simp [h2n_ne]
    rw [mul_add, h_sqrt_mul, h_rem, h_lhs_mul] at hmul
    have hm₀_lt : 3 * (n : ℝ) * m₀ < 3 * (n : ℝ) * RStar + 3 * (d : ℝ) := by
      have h1 : 3 * (n : ℝ) * m₀ < 3 * (n : ℝ) * (RStar + (d : ℝ) / (n : ℝ)) := by
        nlinarith [hm₀_eq]
      have h2 : 3 * (n : ℝ) * (RStar + (d : ℝ) / (n : ℝ)) =
          3 * (n : ℝ) * RStar + 3 * (d : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hbern)

/-- Uniform coordinate-swap tail bound comparing training and evaluation empirical risks across
`projBin` without countability of $\mathcal{F}$, used to localize the ERM $v_2$ to mistake level
$m^\star$. -/
theorem compl_swap_min_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (hvc : HasBinaryVCDimLe ℱ d) {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | ∀ v ∈ projBin ℱ (splitCovariates (splitSampleZ Z ω)),
      let p := splitSampleZ Z ω
      let f_bool := projPredictor (splitCovariates p)
      let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
      let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
      (n : ℝ) * (empiricalRisk X₁ Y₁ (f_bool v) - 3 * empiricalRisk X₂ Y₂ (f_bool v)) ≤
        2 * (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) + 2 * Real.log (4 / δ)}ᶜ ≤
      ENNReal.ofReal (δ / 4) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hd hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let N₀ : ℝ := (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d
  have hN₀ : 0 < N₀ := by positivity
  let W : (Fin (2 * n) → Bool) → ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun v p ↦
    ((n : ℝ) / 2) * (boolRisk₁ v (fun i ↦ (p.1 i).2) - 3 * boolRisk₂ v (fun i ↦ (p.2 i).2))
  have hW_meas (v : Fin (2 * n) → Bool) : Measurable (W v) :=
    ((measurable_boolRisk₁' v).sub ((measurable_boolRisk₂' v).const_mul 3)).const_mul _
  have hW_mgf : ∀ p ∈ binaryEvent n, ∀ v ∈ projBin ℱ (splitCovariates p),
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, Real.exp (W (swapVec ε v) (coordSwap ε p)) ≤ 1 := by
    intro p hp v _
    let q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
      (fun i ↦ (boolVecToReal v ⟨i.1, by omega⟩, (p.1 i).2),
       fun i ↦ (boolVecToReal v ⟨n + i.1, by omega⟩, (p.2 i).2))
    let ℓ : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) ^ 2
    have hdom (i : Fin n) : (1 / 2 : ℝ) * (-1 : ℝ) ^ 2 * (ℓ (q.2 i) - ℓ (q.1 i)) ^ 2 ≤
        (1 / 2 : ℝ) * (ℓ (q.1 i) + ℓ (q.2 i)) := by
      have h01_1 : ℓ (q.1 i) = 0 ∨ ℓ (q.1 i) = 1 := by
        dsimp only [ℓ, q]
        cases hv : v ⟨i.1, by omega⟩ <;> rcases hp.1 i with hy | hy <;>
          simp [boolVecToReal_apply, hv, hy]
      have h01_2 : ℓ (q.2 i) = 0 ∨ ℓ (q.2 i) = 1 := by
        dsimp only [ℓ, q]
        cases hv : v ⟨n + i.1, by omega⟩ <;> rcases hp.2 i with hy | hy <;>
          simp [boolVecToReal_apply, hv, hy]
      rcases h01_1 with h1 | h1 <;> rcases h01_2 with h2 | h2 <;> simp [h1, h2]
    have hq_fst (ε : Fin n → Bool) (i : Fin n) :
        (coordSwap ε q).1 i =
          (boolVecToReal (swapVec ε v) ⟨i.1, by omega⟩, ((coordSwap ε p).1 i).2) := by
      rw [boolVecToReal_swapVec_castAdd_eq]
      cases hc : ε i <;> simp [coordSwap_def, q, hc]
    have hq_snd (ε : Fin n → Bool) (i : Fin n) :
        (coordSwap ε q).2 i =
          (boolVecToReal (swapVec ε v) ⟨n + i.1, by omega⟩, ((coordSwap ε p).2 i).2) := by
      rw [boolVecToReal_swapVec_natAdd_eq]
      cases hc : ε i <;> simp [coordSwap_def, q, hc]
    have h_eq (ε : Fin n → Bool) :
        W (swapVec ε v) (coordSwap ε p) = ∑ i : Fin n,
          ((-1 : ℝ) * (ℓ ((coordSwap ε q).2 i) - ℓ ((coordSwap ε q).1 i)) -
            (1 / 2 : ℝ) * (ℓ ((coordSwap ε q).1 i) + ℓ ((coordSwap ε q).2 i))) := by
      have hr1 : (n : ℝ) * boolRisk₁ (swapVec ε v) (fun i ↦ ((coordSwap ε p).1 i).2) =
          ∑ i : Fin n, ℓ ((coordSwap ε q).1 i) := by
        rw [boolRisk₁_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hq_fst ε i]
      have hr2 : (n : ℝ) * boolRisk₂ (swapVec ε v) (fun i ↦ ((coordSwap ε p).2 i).2) =
          ∑ i : Fin n, ℓ ((coordSwap ε q).2 i) := by
        rw [boolRisk₂_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hq_snd ε i]
      calc W (swapVec ε v) (coordSwap ε p)
          = (1 / 2 : ℝ) * ((n : ℝ) *
              boolRisk₁ (swapVec ε v) (fun i ↦ ((coordSwap ε p).1 i).2)) -
            (3 / 2 : ℝ) * ((n : ℝ) *
              boolRisk₂ (swapVec ε v) (fun i ↦ ((coordSwap ε p).2 i).2)) := by
              dsimp only [W]; ring
        _ = (1 / 2 : ℝ) * (∑ i : Fin n, ℓ ((coordSwap ε q).1 i)) -
            (3 / 2 : ℝ) * (∑ i : Fin n, ℓ ((coordSwap ε q).2 i)) := by rw [hr1, hr2]
        _ = ∑ i : Fin n,
              ((-1 : ℝ) * (ℓ ((coordSwap ε q).2 i) - ℓ ((coordSwap ε q).1 i)) -
                (1 / 2 : ℝ) * (ℓ ((coordSwap ε q).1 i) + ℓ ((coordSwap ε q).2 i))) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    simp_rw [h_eq]
    exact swap_mgf_le_one_of_sq_le q hdom
  have htail := prob_exists_mem_swap_equivariant_gt_le hZ_indep hZ_law (measurableSet_binaryEvent n)
    binaryEvent_coordSwap (ae_mem_binaryEvent hP_Y hZ_law)
    (fun p ↦ projBin ℱ (splitCovariates p)) (act := fun ε v ↦ swapVec ε v)
    (hact_invol := fun ε v ↦ swapVec_involutive ε v)
    (mem_projBin_coordSwap hℱ) (measurableSet_mem_projBin hf_proj_meas)
    hN₀ (fun p _ ↦ card_projBin_le_exp_mul hℱ hvc hd hdn p)
    hW_meas hW_mgf (η := δ / 4) (by positivity)
  have hlog_eq : Real.log (N₀ / (δ / 4)) =
      (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (4 / δ) := by
    dsimp only [N₀]
    rw [show ((2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d) / (δ / 4) =
        (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d * (4 / δ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  refine (measure_mono fun ω hω ↦ ?_).trans htail
  rw [Set.mem_compl_iff, Set.mem_ofPred] at hω ⊢
  intro hall
  apply hω
  intro v hv
  have hle := hall v hv
  rw [hlog_eq] at hle
  dsimp only [W] at hle
  rw [← empiricalRisk_projPredictor_fst_eq hv, ← empiricalRisk_projPredictor_snd_eq hv] at hle
  linarith

/-- Pairwise coordinate-swap union tails over `localizedProjBin` up to mistake level
$m^\star$ for excess-risk differences and squared-difference empirical norms, without requiring
$\mathcal{F}$ to be countable. -/
theorem compl_swap_pair_tails_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n d s : ℕ} (hd : 1 ≤ d) (hs_pos : 1 ≤ s) (hdn : d ≤ n)
    (mStar : ℕ) (hm_ge : d ≤ mStar) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, z.2 = 0 ∨ z.2 = 1) {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let M₀ : ℝ := ((mStar : ℝ) + (d : ℝ)) / (d : ℝ)
    let N_m : ℝ := (Real.exp 1 * (s + 1 : ℝ) * M₀) ^ d
    (μ {ω | ∀ v₁ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
        ∀ v₂ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
        let p := splitSampleZ Z ω
        let f_bool := projPredictor (splitCovariates p)
        let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
        let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
        let Δ₁ := empiricalNormSq X₁ (fun x ↦ f_bool v₁ x - f_bool v₂ x)
        let Δ₂ := empiricalNormSq X₂ (fun x ↦ f_bool v₁ x - f_bool v₂ x)
        (empiricalRisk X₂ Y₂ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₂)) -
          (empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₁ Y₁ (f_bool v₂)) ≤
          (1 / 12 : ℝ) * (Δ₁ + Δ₂) + (12 / (n : ℝ)) * Real.log (N_m ^ 2 / (δ / 8))}ᶜ ≤
      ENNReal.ofReal (δ / 8)) ∧
    (μ {ω | ∀ v₁ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
        ∀ v₂ ∈ localizedProjBin ℱ mStar (splitSampleZ Z ω),
        let p := splitSampleZ Z ω
        let f_bool := projPredictor (splitCovariates p)
        let X₁ := fun i ↦ (p.1 i).1; let X₂ := fun i ↦ (p.2 i).1
        let Δ₁ := empiricalNormSq X₁ (fun x ↦ f_bool v₁ x - f_bool v₂ x)
        let Δ₂ := empiricalNormSq X₂ (fun x ↦ f_bool v₁ x - f_bool v₂ x)
        Δ₁ ≤ (5 / 3 : ℝ) * Δ₂ + (8 / (3 * (n : ℝ))) * Real.log (N_m ^ 2 / (δ / 8))}ᶜ ≤
      ENNReal.ofReal (δ / 8)) := by
  dsimp only
  have hn : 0 < n := Nat.lt_of_lt_of_le hd hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let M₀ : ℝ := ((mStar : ℝ) + (d : ℝ)) / (d : ℝ)
  let N_m : ℝ := (Real.exp 1 * (s + 1 : ℝ) * M₀) ^ d
  have hN₀ : 0 < N_m ^ 2 := by positivity
  let H : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) →
      Finset ((Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) := fun p ↦
    localizedProjBin ℱ mStar p ×ˢ localizedProjBin ℱ mStar p
  let act : (Fin n → Bool) → ((Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) →
      ((Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) := fun ε u ↦
    (swapVec ε u.1, swapVec ε u.2)
  have hact_invol (ε : Fin n → Bool) (u : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) :
      act ε (act ε u) = u := by
    dsimp only [act]
    exact Prod.ext (swapVec_involutive ε u.1) (swapVec_involutive ε u.2)
  have hH_swap (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
      (u : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) :
      u ∈ H (coordSwap ε p) ↔ act ε u ∈ H p := by
    simp [H, act, Finset.mem_product, mem_localizedProjBin_coordSwap hℱ mStar ε p]
  have hH_meas (u : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) :
      MeasurableSet {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | u ∈ H p} := by
    rw [show {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | u ∈ H p} =
        {p | u.1 ∈ localizedProjBin ℱ mStar p} ∩ {p | u.2 ∈ localizedProjBin ℱ mStar p} by
      ext p; simp [H, Finset.mem_product]]
    exact (measurableSet_mem_localizedProjBin hf_proj_meas mStar u.1).inter
      (measurableSet_mem_localizedProjBin hf_proj_meas mStar u.2)
  have hH_card : ∀ p ∈ binaryEvent n, ((H p).card : ℝ) ≤ N_m ^ 2 := by
    intro p hp
    have hcard1 := card_finset_subset_projBin_le_pow hℱ hvc hs hd hp
      (S := localizedProjBin ℱ mStar p)
      (by intro v hv; exact ((mem_localizedProjBin_iff ℱ mStar p v).mp hv).1)
      (by intro v hv; exact ((mem_localizedProjBin_iff ℱ mStar p v).mp hv).2)
    have hmax : max (mStar : ℝ) (d : ℝ) / (d : ℝ) ≤ M₀ := by
      rw [max_eq_left (Nat.cast_le.mpr hm_ge : (d : ℝ) ≤ mStar)]
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hle1 : ((localizedProjBin ℱ mStar p).card : ℝ) ≤ N_m := by
      refine hcard1.trans ?_
      rw [show (Real.exp 1 * (s + 1 : ℝ) * max (mStar : ℝ) (d : ℝ) / (d : ℝ)) ^ d =
          (Real.exp 1 * (s + 1 : ℝ) * (max (mStar : ℝ) (d : ℝ) / (d : ℝ))) ^ d by ring]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity)) d
    rw [show (H p).card = (localizedProjBin ℱ mStar p).card * (localizedProjBin ℱ mStar p).card
        from Finset.card_product _ _, Nat.cast_mul, sq]
    exact mul_le_mul hle1 hle1 (Nat.cast_nonneg _) (by positivity)
  let Wₐ : ((Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) →
      ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun u p ↦
    ((n : ℝ) / 12) *
      ((boolRisk₂ u.1 (fun i ↦ (p.2 i).2) - boolRisk₂ u.2 (fun i ↦ (p.2 i).2)) -
        (boolRisk₁ u.1 (fun i ↦ (p.1 i).2) - boolRisk₁ u.2 (fun i ↦ (p.1 i).2)) -
        (1 / 12 : ℝ) * (boolNormSq₁ u.1 u.2 + boolNormSq₂ u.1 u.2))
  have hWₐ_meas (u : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) : Measurable (Wₐ u) :=
    (((measurable_boolRisk₂' u.1).sub (measurable_boolRisk₂' u.2)).sub
      ((measurable_boolRisk₁' u.1).sub (measurable_boolRisk₁' u.2))).sub
      measurable_const |>.const_mul _
  have hWₐ_mgf : ∀ p ∈ binaryEvent n, ∀ u ∈ H p,
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (Wₐ (act ε u) (coordSwap ε p)) ≤ 1 := by
    intro p hp u _
    let q : (Fin n → (ℝ × ℝ) × ℝ) × (Fin n → (ℝ × ℝ) × ℝ) :=
      (fun i ↦ ((boolVecToReal u.1 ⟨i.1, by omega⟩, boolVecToReal u.2 ⟨i.1, by omega⟩),
          (p.1 i).2),
       fun i ↦ ((boolVecToReal u.1 ⟨n + i.1, by omega⟩, boolVecToReal u.2 ⟨n + i.1, by omega⟩),
          (p.2 i).2))
    let h : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ (z.1.1 - z.2) ^ 2 - (z.1.2 - z.2) ^ 2
    let φ : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ (z.1.1 - z.1.2) ^ 2
    have hdom (i : Fin n) : (1 / 2 : ℝ) * (1 / 12 : ℝ) ^ 2 * (h (q.2 i) - h (q.1 i)) ^ 2 ≤
        (1 / 144 : ℝ) * (φ (q.1 i) + φ (q.2 i)) := by
      have hsq1 : h (q.1 i) ^ 2 = φ (q.1 i) := by
        dsimp only [h, φ, q]
        cases ha : u.1 ⟨i.1, by omega⟩ <;> cases hb : u.2 ⟨i.1, by omega⟩ <;>
          rcases hp.1 i with hy | hy <;> simp [boolVecToReal_apply, ha, hb, hy]
      have hsq2 : h (q.2 i) ^ 2 = φ (q.2 i) := by
        dsimp only [h, φ, q]
        cases ha : u.1 ⟨n + i.1, by omega⟩ <;> cases hb : u.2 ⟨n + i.1, by omega⟩ <;>
          rcases hp.2 i with hy | hy <;> simp [boolVecToReal_apply, ha, hb, hy]
      nlinarith [sq_nonneg (h (q.2 i) + h (q.1 i))]
    have hq_fst (ε : Fin n → Bool) (i : Fin n) :
        (coordSwap ε q).1 i =
          ((boolVecToReal (swapVec ε u.1) ⟨i.1, by omega⟩,
            boolVecToReal (swapVec ε u.2) ⟨i.1, by omega⟩), ((coordSwap ε p).1 i).2) := by
      rw [boolVecToReal_swapVec_castAdd_eq, boolVecToReal_swapVec_castAdd_eq]
      cases hc : ε i <;> simp [coordSwap_def, q, hc]
    have hq_snd (ε : Fin n → Bool) (i : Fin n) :
        (coordSwap ε q).2 i =
          ((boolVecToReal (swapVec ε u.1) ⟨n + i.1, by omega⟩,
            boolVecToReal (swapVec ε u.2) ⟨n + i.1, by omega⟩), ((coordSwap ε p).2 i).2) := by
      rw [boolVecToReal_swapVec_natAdd_eq, boolVecToReal_swapVec_natAdd_eq]
      cases hc : ε i <;> simp [coordSwap_def, q, hc]
    have h_eq (ε : Fin n → Bool) :
        Wₐ (act ε u) (coordSwap ε p) = ∑ i : Fin n,
          ((1 / 12 : ℝ) * (h ((coordSwap ε q).2 i) - h ((coordSwap ε q).1 i)) -
            (1 / 144 : ℝ) * (φ ((coordSwap ε q).1 i) + φ ((coordSwap ε q).2 i))) := by
      have hr1_1 : (n : ℝ) * boolRisk₁ (swapVec ε u.1) (fun i ↦ ((coordSwap ε p).1 i).2) =
          ∑ i : Fin n, (((coordSwap ε q).1 i).1.1 - ((coordSwap ε q).1 i).2) ^ 2 := by
        rw [boolRisk₁_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hq_fst ε i]
      have hr1_2 : (n : ℝ) * boolRisk₁ (swapVec ε u.2) (fun i ↦ ((coordSwap ε p).1 i).2) =
          ∑ i : Fin n, (((coordSwap ε q).1 i).1.2 - ((coordSwap ε q).1 i).2) ^ 2 := by
        rw [boolRisk₁_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hq_fst ε i]
      have hr2_1 : (n : ℝ) * boolRisk₂ (swapVec ε u.1) (fun i ↦ ((coordSwap ε p).2 i).2) =
          ∑ i : Fin n, (((coordSwap ε q).2 i).1.1 - ((coordSwap ε q).2 i).2) ^ 2 := by
        rw [boolRisk₂_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hq_snd ε i]
      have hr2_2 : (n : ℝ) * boolRisk₂ (swapVec ε u.2) (fun i ↦ ((coordSwap ε p).2 i).2) =
          ∑ i : Fin n, (((coordSwap ε q).2 i).1.2 - ((coordSwap ε q).2 i).2) ^ 2 := by
        rw [boolRisk₂_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hq_snd ε i]
      have hn1 : (n : ℝ) * boolNormSq₁ (swapVec ε u.1) (swapVec ε u.2) =
          ∑ i : Fin n, φ ((coordSwap ε q).1 i) := by
        rw [boolNormSq₁_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [φ]; rw [hq_fst ε i]
      have hn2 : (n : ℝ) * boolNormSq₂ (swapVec ε u.1) (swapVec ε u.2) =
          ∑ i : Fin n, φ ((coordSwap ε q).2 i) := by
        rw [boolNormSq₂_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [φ]; rw [hq_snd ε i]
      calc Wₐ (act ε u) (coordSwap ε p)
          = (1 / 12 : ℝ) *
              (((n : ℝ) * boolRisk₂ (swapVec ε u.1) (fun i ↦ ((coordSwap ε p).2 i).2) -
                  (n : ℝ) * boolRisk₂ (swapVec ε u.2) (fun i ↦ ((coordSwap ε p).2 i).2)) -
                ((n : ℝ) * boolRisk₁ (swapVec ε u.1) (fun i ↦ ((coordSwap ε p).1 i).2) -
                  (n : ℝ) * boolRisk₁ (swapVec ε u.2) (fun i ↦ ((coordSwap ε p).1 i).2))) -
              (1 / 144 : ℝ) * ((n : ℝ) * boolNormSq₁ (swapVec ε u.1) (swapVec ε u.2) +
                (n : ℝ) * boolNormSq₂ (swapVec ε u.1) (swapVec ε u.2)) := by
              dsimp only [Wₐ, act]; ring
        _ = (1 / 12 : ℝ) *
              ((∑ i : Fin n, (((coordSwap ε q).2 i).1.1 - ((coordSwap ε q).2 i).2) ^ 2 -
                  ∑ i : Fin n, (((coordSwap ε q).2 i).1.2 - ((coordSwap ε q).2 i).2) ^ 2) -
                (∑ i : Fin n, (((coordSwap ε q).1 i).1.1 - ((coordSwap ε q).1 i).2) ^ 2 -
                  ∑ i : Fin n, (((coordSwap ε q).1 i).1.2 - ((coordSwap ε q).1 i).2) ^ 2)) -
              (1 / 144 : ℝ) * (∑ i : Fin n, φ ((coordSwap ε q).1 i) +
                ∑ i : Fin n, φ ((coordSwap ε q).2 i)) := by
              rw [hr1_1, hr1_2, hr2_1, hr2_2, hn1, hn2]
        _ = ∑ i : Fin n,
              ((1 / 12 : ℝ) * (h ((coordSwap ε q).2 i) - h ((coordSwap ε q).1 i)) -
                (1 / 144 : ℝ) * (φ ((coordSwap ε q).1 i) + φ ((coordSwap ε q).2 i))) := by
              simp only [mul_sub, mul_add, Finset.mul_sum,
                ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [h]; ring
    simp_rw [h_eq]
    exact swap_mgf_le_one_of_sq_le q hdom
  let Wᵦ : ((Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) →
      ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun u _ ↦
    ((n : ℝ) / 2) * (boolNormSq₁ u.1 u.2 - boolNormSq₂ u.1 u.2 -
      (1 / 4 : ℝ) * (boolNormSq₁ u.1 u.2 + boolNormSq₂ u.1 u.2))
  have hWᵦ_meas (u : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool)) : Measurable (Wᵦ u) :=
    measurable_const
  have hWᵦ_mgf : ∀ p ∈ binaryEvent n, ∀ u ∈ H p,
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (Wᵦ (act ε u) (coordSwap ε p)) ≤ 1 := by
    intro p _ u _
    let q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
      (fun i ↦ (boolVecToReal u.1 ⟨i.1, by omega⟩, boolVecToReal u.2 ⟨i.1, by omega⟩),
       fun i ↦ (boolVecToReal u.1 ⟨n + i.1, by omega⟩, boolVecToReal u.2 ⟨n + i.1, by omega⟩))
    let φ : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) ^ 2
    have hdom (i : Fin n) : (1 / 2 : ℝ) * (-1 / 2 : ℝ) ^ 2 * (φ (q.2 i) - φ (q.1 i)) ^ 2 ≤
        (1 / 8 : ℝ) * (φ (q.1 i) + φ (q.2 i)) := by
      have h01_1 : φ (q.1 i) = 0 ∨ φ (q.1 i) = 1 := by
        dsimp only [φ, q]
        cases ha : u.1 ⟨i.1, by omega⟩ <;> cases hb : u.2 ⟨i.1, by omega⟩ <;>
          simp [boolVecToReal_apply, ha, hb]
      have h01_2 : φ (q.2 i) = 0 ∨ φ (q.2 i) = 1 := by
        dsimp only [φ, q]
        cases ha : u.1 ⟨n + i.1, by omega⟩ <;> cases hb : u.2 ⟨n + i.1, by omega⟩ <;>
          simp [boolVecToReal_apply, ha, hb]
      rcases h01_1 with h1 | h1 <;> rcases h01_2 with h2 | h2 <;> simp [h1, h2] <;> norm_num
    have hq_fst (ε : Fin n → Bool) (i : Fin n) :
        (coordSwap ε q).1 i =
          (boolVecToReal (swapVec ε u.1) ⟨i.1, by omega⟩,
            boolVecToReal (swapVec ε u.2) ⟨i.1, by omega⟩) := by
      rw [boolVecToReal_swapVec_castAdd_eq, boolVecToReal_swapVec_castAdd_eq]
      cases hc : ε i <;> simp [coordSwap_def, q, hc]
    have hq_snd (ε : Fin n → Bool) (i : Fin n) :
        (coordSwap ε q).2 i =
          (boolVecToReal (swapVec ε u.1) ⟨n + i.1, by omega⟩,
            boolVecToReal (swapVec ε u.2) ⟨n + i.1, by omega⟩) := by
      rw [boolVecToReal_swapVec_natAdd_eq, boolVecToReal_swapVec_natAdd_eq]
      cases hc : ε i <;> simp [coordSwap_def, q, hc]
    have h_eq (ε : Fin n → Bool) :
        Wᵦ (act ε u) (coordSwap ε p) = ∑ i : Fin n,
          ((-1 / 2 : ℝ) * (φ ((coordSwap ε q).2 i) - φ ((coordSwap ε q).1 i)) -
            (1 / 8 : ℝ) * (φ ((coordSwap ε q).1 i) + φ ((coordSwap ε q).2 i))) := by
      have hn1 : (n : ℝ) * boolNormSq₁ (swapVec ε u.1) (swapVec ε u.2) =
          ∑ i : Fin n, φ ((coordSwap ε q).1 i) := by
        rw [boolNormSq₁_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [φ]; rw [hq_fst ε i]
      have hn2 : (n : ℝ) * boolNormSq₂ (swapVec ε u.1) (swapVec ε u.2) =
          ∑ i : Fin n, φ ((coordSwap ε q).2 i) := by
        rw [boolNormSq₂_def, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [φ]; rw [hq_snd ε i]
      calc Wᵦ (act ε u) (coordSwap ε p)
          = (1 / 2 : ℝ) * ((n : ℝ) * boolNormSq₁ (swapVec ε u.1) (swapVec ε u.2) -
                (n : ℝ) * boolNormSq₂ (swapVec ε u.1) (swapVec ε u.2)) -
              (1 / 8 : ℝ) * ((n : ℝ) * boolNormSq₁ (swapVec ε u.1) (swapVec ε u.2) +
                (n : ℝ) * boolNormSq₂ (swapVec ε u.1) (swapVec ε u.2)) := by
              dsimp only [Wᵦ, act]; ring
        _ = (1 / 2 : ℝ) * (∑ i : Fin n, φ ((coordSwap ε q).1 i) -
                ∑ i : Fin n, φ ((coordSwap ε q).2 i)) -
              (1 / 8 : ℝ) * (∑ i : Fin n, φ ((coordSwap ε q).1 i) +
                ∑ i : Fin n, φ ((coordSwap ε q).2 i)) := by rw [hn1, hn2]
        _ = ∑ i : Fin n,
              ((-1 / 2 : ℝ) * (φ ((coordSwap ε q).2 i) - φ ((coordSwap ε q).1 i)) -
                (1 / 8 : ℝ) * (φ ((coordSwap ε q).1 i) + φ ((coordSwap ε q).2 i))) := by
              simp only [mul_sub, mul_add, Finset.mul_sum,
                ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [φ]; ring
    simp_rw [h_eq]
    exact swap_mgf_le_one_of_sq_le q hdom
  have htailₐ := prob_exists_mem_swap_equivariant_gt_le hZ_indep hZ_law
    (measurableSet_binaryEvent n) binaryEvent_coordSwap (ae_mem_binaryEvent hP_Y hZ_law)
    H act hact_invol hH_swap hH_meas hN₀ hH_card hWₐ_meas hWₐ_mgf (η := δ / 8) (by positivity)
  have htailᵦ := prob_exists_mem_swap_equivariant_gt_le hZ_indep hZ_law
    (measurableSet_binaryEvent n) binaryEvent_coordSwap (ae_mem_binaryEvent hP_Y hZ_law)
    H act hact_invol hH_swap hH_meas hN₀ hH_card hWᵦ_meas hWᵦ_mgf (η := δ / 8) (by positivity)
  refine ⟨(measure_mono fun ω hω ↦ ?_).trans htailₐ,
      (measure_mono fun ω hω ↦ ?_).trans htailᵦ⟩
  · rw [Set.mem_compl_iff, Set.mem_ofPred] at hω ⊢
    intro hall
    apply hω
    intro v₁ hv₁ v₂ hv₂
    have hv₁' := ((mem_localizedProjBin_iff ℱ mStar (splitSampleZ Z ω) v₁).mp hv₁).1
    have hv₂' := ((mem_localizedProjBin_iff ℱ mStar (splitSampleZ Z ω) v₂).mp hv₂).1
    have hle := hall (v₁, v₂) (by simp [H, Finset.mem_product, hv₁, hv₂])
    dsimp only [Wₐ] at hle
    rw [← empiricalRisk_projPredictor_fst_eq hv₁', ← empiricalRisk_projPredictor_snd_eq hv₁',
      ← empiricalRisk_projPredictor_fst_eq hv₂', ← empiricalRisk_projPredictor_snd_eq hv₂',
      ← empiricalNormSq_projPredictor_fst_eq hv₁' hv₂',
      ← empiricalNormSq_projPredictor_snd_eq hv₁' hv₂'] at hle
    have hm := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 12 / (n : ℝ) by positivity)
    rw [← mul_assoc (12 / (n : ℝ)) ((n : ℝ) / 12) _,
      show (12 / (n : ℝ)) * ((n : ℝ) / 12) = 1 by field_simp [hn_pos.ne'], one_mul] at hm
    linarith
  · rw [Set.mem_compl_iff, Set.mem_ofPred] at hω ⊢
    intro hall
    apply hω
    intro v₁ hv₁ v₂ hv₂
    have hv₁' := ((mem_localizedProjBin_iff ℱ mStar (splitSampleZ Z ω) v₁).mp hv₁).1
    have hv₂' := ((mem_localizedProjBin_iff ℱ mStar (splitSampleZ Z ω) v₂).mp hv₂).1
    have hle := hall (v₁, v₂) (by simp [H, Finset.mem_product, hv₁, hv₂])
    dsimp only [Wᵦ] at hle
    rw [← empiricalNormSq_projPredictor_fst_eq hv₁' hv₂',
      ← empiricalNormSq_projPredictor_snd_eq hv₁' hv₂'] at hle
    have hm : ((n : ℝ) * (3 / 8 : ℝ)) * empiricalNormSq (fun i ↦ ((splitSampleZ Z ω).1 i).1)
        (fun x ↦ projPredictor (splitCovariates (splitSampleZ Z ω)) v₁ x -
          projPredictor (splitCovariates (splitSampleZ Z ω)) v₂ x) ≤
        ((n : ℝ) * (5 / 8 : ℝ)) * empiricalNormSq (fun i ↦ ((splitSampleZ Z ω).2 i).1)
          (fun x ↦ projPredictor (splitCovariates (splitSampleZ Z ω)) v₁ x -
            projPredictor (splitCovariates (splitSampleZ Z ω)) v₂ x) +
          Real.log (N_m ^ 2 / (δ / 8)) := by
      linarith
    have hm2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 8 / (3 * (n : ℝ)) by positivity)
    have h_l : (8 / (3 * (n : ℝ))) * (((n : ℝ) * (3 / 8 : ℝ)) *
        empiricalNormSq (fun i ↦ ((splitSampleZ Z ω).1 i).1)
          (fun x ↦ projPredictor (splitCovariates (splitSampleZ Z ω)) v₁ x -
            projPredictor (splitCovariates (splitSampleZ Z ω)) v₂ x)) =
        empiricalNormSq (fun i ↦ ((splitSampleZ Z ω).1 i).1)
          (fun x ↦ projPredictor (splitCovariates (splitSampleZ Z ω)) v₁ x -
            projPredictor (splitCovariates (splitSampleZ Z ω)) v₂ x) := by
      field_simp [hn_pos.ne']
    have h_r : (8 / (3 * (n : ℝ))) * (((n : ℝ) * (5 / 8 : ℝ)) *
        empiricalNormSq (fun i ↦ ((splitSampleZ Z ω).2 i).1)
          (fun x ↦ projPredictor (splitCovariates (splitSampleZ Z ω)) v₁ x -
            projPredictor (splitCovariates (splitSampleZ Z ω)) v₂ x) +
          Real.log (N_m ^ 2 / (δ / 8))) =
        (5 / 3 : ℝ) * empiricalNormSq (fun i ↦ ((splitSampleZ Z ω).2 i).1)
          (fun x ↦ projPredictor (splitCovariates (splitSampleZ Z ω)) v₁ x -
            projPredictor (splitCovariates (splitSampleZ Z ω)) v₂ x) +
        (8 / (3 * (n : ℝ))) * Real.log (N_m ^ 2 / (δ / 8)) := by
      field_simp [hn_pos.ne']
    linarith

end TailEvents

end Papers.arxiv_2306_17151
