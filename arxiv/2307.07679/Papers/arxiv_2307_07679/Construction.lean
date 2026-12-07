module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HilbertDictionary
public import Papers.arxiv_2307_07679.ParamAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Inductive Worst-Case Dictionary Construction in `ℓ²(ℕ)`

Formalizes the inductive `ℓ²(ℕ)` residual and dictionary construction of Klusowski and Siegel for
lower-bounding matching pursuit (`arXiv:2307.07679v3`, Sections 2.1, 3.1, and 3.3):
1. Ambient Hilbert space `SeqL2`, basis `stdBasis`, perturbation `hVec`, inductive sequences `rSeq`,
   `alphaSeq`, `xiSeq`, `dSeq`, perturbed atom `dTilde`, step invariant `stepConditions`, and
   symmetric unit dictionary `worstCaseDict`.
2. Exact inner-product identities `inner_rSeq_dSeq_of_lt`, `inner_rSeq_dTilde_base`,
   `inner_rSeq_dTilde`, and `inner_rSeq_dSeq_inductive_gt`.
3. Coordinate formulas `components_of_r_gt`, `components_of_r_large`, `components_of_r_small`,
   `inner_rSeq_hVec_formula`, and large-`K` existence `exists_large_K`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `SeqL2`, `stdBasis`, `stdBasis_def`, `norm_stdBasis`, `inner_stdBasis_right`,
  `inner_stdBasis_left`, `inner_stdBasis_self`, `inner_stdBasis_of_ne`
* `hVec`, `hVec_def`, `hVec_smul`, `inner_hVec_stdBasis`, `rSeq`, `alphaSeq`, `alphaSeq_def`,
  `xiSeq`, `xiSeq_def`, `dSeq`, `dSeq_def`, `rSeq_base`, `rSeq_step`, `rSeq_step_qRatio`,
  `stepConditions`, `stepConditions_def`, `stepConditions_iff`, `dTilde`, `dTilde_def`,
  `worstCaseDict`, `worstCaseDict_def`, `mem_worstCaseDict`, `inner_rSeq_dSeq_self`, `norm_dTilde`,
  `isSymmetricUnitDictionary_worstCaseDict`, `memVariationSpace_rSeq_worstCaseDict`
* `inner_rSeq_dSeq_of_lt`, `inner_rSeq_dTilde_base`, `inner_rSeq_dTilde`,
  `inner_rSeq_dSeq_inductive_gt`
* `components_of_r_gt`, `components_of_r_large`, `components_of_r_small`,
  `inner_rSeq_hVec_formula`, `exists_large_K`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `basic-construction` (lines 280–341), `condition-on-h` (line 394), `condition-on-xi` (line 398),
  `inner-product-rel-ngk` (line 449), `initial-inner-product` (line 455),
  `inner-product-rel-ntildeN` (line 463), `inductive-relation-kgn` (line 488),
  `components-of-r-formula`–`small-components-of-r` (lines 546–556), `residual-h-inner-formula`
  (line 591), `large-K-lemma` (line 577).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Topology
open Asymptotics Filter Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Ambient Space and Inductive Construction -/

/-- The real sequence Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Standard unit basis vector `e_i` in `ℓ²(ℕ)`. -/
def stdBasis (i : ℕ) : SeqL2 := lp.single 2 i 1

/-- Definitional equation for `stdBasis`. -/
theorem stdBasis_def (i : ℕ) : stdBasis i = lp.single 2 i 1 := by simp only [stdBasis]

/-- Every standard basis vector `stdBasis i` has unit norm. -/
@[simp]
theorem norm_stdBasis (i : ℕ) : ‖stdBasis i‖ = 1 := by
  rw [stdBasis_def, lp.norm_single (by norm_num)]
  norm_num

/-- Right inner product with `stdBasis i` extracts the `i`-th coordinate. -/
@[simp]
theorem inner_stdBasis_right (x : SeqL2) (i : ℕ) : ⟪x, stdBasis i⟫_ℝ = x i := by
  rw [stdBasis_def, lp.inner_single_right]
  simp

/-- Left inner product with `stdBasis i` extracts the `i`-th coordinate. -/
@[simp]
theorem inner_stdBasis_left (i : ℕ) (x : SeqL2) : ⟪stdBasis i, x⟫_ℝ = x i := by
  rw [real_inner_comm, inner_stdBasis_right]

/-- Self inner product of `stdBasis i` is `1`. -/
theorem inner_stdBasis_self (i : ℕ) : ⟪stdBasis i, stdBasis i⟫_ℝ = 1 := by
  rw [inner_stdBasis_right, stdBasis_def, lp.single_apply_self]

/-- Distinct standard basis vectors are orthogonal. -/
theorem inner_stdBasis_of_ne {i j : ℕ} (h : i ≠ j) : ⟪stdBasis i, stdBasis j⟫_ℝ = 0 := by
  rw [inner_stdBasis_right, stdBasis_def, lp.single_apply_ne 2 i 1 h.symm]

private lemma norm_sum_smul_stdBasis_sq (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ s, c i • stdBasis i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
    have horth : ⟪c a • stdBasis a, ∑ i ∈ s, c i • stdBasis i⟫_ℝ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [inner_smul_left, inner_smul_right,
        inner_stdBasis_of_ne (fun h ↦ ha (by simpa [h] using hi))]
      simp
    rw [horth, norm_smul, norm_stdBasis, Real.norm_eq_abs, mul_one, sq_abs]
    ring

/-- Auxiliary vector `h_n = ∑_{i=1}^{n-1} (α / n) φ(i / n) e_i` supported on `1, ..., n - 1`. -/
def hVec (φ : ℝ → ℝ) (α : ℝ) (n : ℕ) : SeqL2 :=
  ∑ i ∈ Finset.Icc 1 (n - 1), ((α / (n : ℝ)) * φ ((i : ℝ) / (n : ℝ))) • stdBasis i

/-- Definitional equation for `hVec`. -/
theorem hVec_def (φ : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    hVec φ α n =
      ∑ i ∈ Finset.Icc 1 (n - 1), ((α / (n : ℝ)) * φ ((i : ℝ) / (n : ℝ))) • stdBasis i := by
  simp only [hVec]

/-- Linearity of `hVec` in the scalar parameter `α`: `hVec φ α n = α • hVec φ 1 n`. -/
theorem hVec_smul (φ : ℝ → ℝ) (α : ℝ) (n : ℕ) : hVec φ α n = α • hVec φ 1 n := by
  rw [hVec_def, hVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

/-- Inner product of `hVec φ α n` with `stdBasis k`. -/
theorem inner_hVec_stdBasis (φ : ℝ → ℝ) (α : ℝ) (n k : ℕ) :
    ⟪hVec φ α n, stdBasis k⟫_ℝ =
      if k ∈ Finset.Icc 1 (n - 1) then (α / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ)) else 0 := by
  rw [hVec_def, sum_inner]
  classical
  by_cases hk : k ∈ Finset.Icc 1 (n - 1)
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_left, RCLike.conj_to_real, inner_stdBasis_self, mul_one]
    · intro i _ hik
      rw [inner_smul_left, inner_stdBasis_of_ne hik, mul_zero]
    · intro hnot
      exact absurd hk hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_left, inner_stdBasis_of_ne (fun h ↦ hk (by simpa [h] using hi)), mul_zero]

private lemma inner_hVec_stdBasis_of_ge (φ : ℝ → ℝ) (α : ℝ) {n k : ℕ} (hk : n ≤ k) :
    ⟪hVec φ α n, stdBasis k⟫_ℝ = 0 := by
  rw [inner_hVec_stdBasis]
  refine ite_eq_right_iff.mpr fun hmem ↦ ?_
  rw [Finset.mem_Icc] at hmem
  omega

private def rInit (β : ℝ) (K : ℕ) : SeqL2 :=
  -((K : ℝ) ^ (-1 / 2 + β) / Real.sqrt ((K - 1 : ℕ) : ℝ)) •
    ∑ i ∈ Finset.Icc 1 (K - 1), stdBasis i

private def alphaStep (β : ℝ) (φ : ℝ → ℝ) (rPrev : SeqL2) (n : ℕ) : ℝ :=
  (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) / ⟪rPrev, hVec φ 1 n⟫_ℝ

private def xiStep (β : ℝ) (φ : ℝ → ℝ) (rPrev : SeqL2) (n : ℕ) : ℝ :=
  Real.sqrt (1 - ‖gammaParam β n • rPrev + hVec φ (alphaStep β φ rPrev n) n‖ ^ 2)

private def dStep (β : ℝ) (φ : ℝ → ℝ) (rPrev : SeqL2) (n : ℕ) : SeqL2 :=
  gammaParam β n • rPrev + hVec φ (alphaStep β φ rPrev n) n + xiStep β φ rPrev n • stdBasis n

/-- Inductive sequence of matching-pursuit residuals `{r_n}_{n ≥ K - 1}` in `ℓ²(ℕ)`. -/
def rSeq (β : ℝ) (φ : ℝ → ℝ) (K : ℕ) : ℕ → SeqL2
  | 0 => rInit β K
  | n + 1 =>
    if n + 1 < K then rInit β K
    else let rPrev := rSeq β φ K n; rPrev - qParam β (n + 1) • dStep β φ rPrev (n + 1)

/-- Scaling parameter `α_n` solving `<r_{n-1}, h_n> = q_n - γ_n n^{-1 + 2β}` at step `n`. -/
def alphaSeq (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) : ℝ :=
  (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) / ⟪rSeq β φ K (n - 1), hVec φ 1 n⟫_ℝ

/-- Definitional equation for `alphaSeq`. -/
theorem alphaSeq_def (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) :
    alphaSeq β φ K n =
      (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) /
        ⟪rSeq β φ K (n - 1), hVec φ 1 n⟫_ℝ := by simp only [alphaSeq]

/-- Positive root `ξ_n = √(1 - ‖γ_n r_{n-1} + h_n‖²)` on the new coordinate `e_n`. -/
def xiSeq (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) : ℝ :=
  Real.sqrt (1 - ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ^ 2)

/-- Definitional equation for `xiSeq`. -/
theorem xiSeq_def (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) :
    xiSeq β φ K n =
      Real.sqrt
        (1 - ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ^ 2) := by
  simp only [xiSeq]

/-- Dictionary atom `d_n = γ_n r_{n-1} + h_n + ξ_n e_n` constructed at step `n`. -/
def dSeq (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) : SeqL2 :=
  gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n + xiSeq β φ K n • stdBasis n

/-- Definitional equation for `dSeq`. -/
theorem dSeq_def (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) :
    dSeq β φ K n =
      gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n +
        xiSeq β φ K n • stdBasis n := by simp only [dSeq]

/-- Initial value `r_{K-1} = -(K^{-1/2 + β} / √(K - 1)) ∑_{i=1}^{K-1} e_i` for `K ≥ 1`. -/
theorem rSeq_base (β : ℝ) (φ : ℝ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    rSeq β φ K (K - 1) =
      -((K : ℝ) ^ (-1 / 2 + β) / Real.sqrt ((K - 1 : ℕ) : ℝ)) •
        ∑ i ∈ Finset.Icc 1 (K - 1), stdBasis i := by
  rcases K with _ | _ | K
  · omega
  · simp only [Nat.add_sub_cancel, rSeq, rInit]
  · simp only [Nat.add_sub_cancel, rSeq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self (K + 1)) h]
    simp only [rInit, Nat.add_sub_cancel]

/-- Inductive residual update `r_n = r_{n-1} - q_n • d_n` for `n ≥ K ≥ 1`. -/
theorem rSeq_step (β : ℝ) (φ : ℝ → ℝ) {K n : ℕ} (hK : 1 ≤ K) (hn : K ≤ n) :
    rSeq β φ K n = rSeq β φ K (n - 1) - qParam β n • dSeq β φ K n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnot : ¬ (m + 1 < K) := by omega
  simp only [rSeq, Nat.add_sub_cancel]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  simp only [dStep, xiStep, alphaStep, dSeq, xiSeq, alphaSeq, Nat.add_sub_cancel]

/-- Ratio form of the residual update: `r_m = (q_m / q_{m-1}) r_{m-1} - q_m h_m - q_m ξ_m e_m`. -/
theorem rSeq_step_qRatio {β : ℝ} (hβ : β < 1 / 2) (φ : ℝ → ℝ) {K m : ℕ}
    (hK : 2 ≤ K) (hm : K ≤ m) :
    rSeq β φ K m =
      (qParam β m / qParam β (m - 1)) • rSeq β φ K (m - 1) -
        qParam β m • hVec φ (alphaSeq β φ K m) m -
        (qParam β m * xiSeq β φ K m) • stdBasis m := by
  have hqm : qParam β m ≠ 0 := qParam_ne_zero hβ (by omega)
  have hfactor : 1 - qParam β m * gammaParam β m = qParam β m / qParam β (m - 1) := by
    rw [gammaParam_def, mul_sub, mul_inv_cancel₀ hqm, div_eq_mul_inv]; ring
  rw [rSeq_step β φ (by omega) hm, dSeq_def, smul_add, smul_add, smul_smul, smul_smul,
    ← sub_sub, ← sub_sub, ← hfactor, sub_smul, one_smul]

/-- The three step conditions at index `n`:
`‖r_n‖ = (n + 1)^{-1/2 + β}`, `<r_{n-1}, d_n> = q_n`, and `‖d_n‖ = 1`. -/
def stepConditions (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) : Prop :=
  ‖rSeq β φ K n‖ = ((n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) ∧
    ⟪rSeq β φ K (n - 1), dSeq β φ K n⟫_ℝ = qParam β n ∧
    ‖dSeq β φ K n‖ = 1

/-- Definitional equation for `stepConditions`. -/
theorem stepConditions_def (β : ℝ) (φ : ℝ → ℝ) (K n : ℕ) :
    stepConditions β φ K n =
      (‖rSeq β φ K n‖ = ((n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) ∧
        ⟪rSeq β φ K (n - 1), dSeq β φ K n⟫_ℝ = qParam β n ∧
        ‖dSeq β φ K n‖ = 1) := by simp only [stepConditions]

/-- Characterization of `stepConditions`. -/
@[simp, grind =]
theorem stepConditions_iff {β : ℝ} {φ : ℝ → ℝ} {K n : ℕ} :
    stepConditions β φ K n ↔
      ‖rSeq β φ K n‖ = ((n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) ∧
        ⟪rSeq β φ K (n - 1), dSeq β φ K n⟫_ℝ = qParam β n ∧
        ‖dSeq β φ K n‖ = 1 := by simp only [stepConditions]

/-- Perturbed initial dictionary atom `d̃_N = (ε / ‖r_N‖) r_N + √(1 - ε²) d_N`. -/
def dTilde (β : ℝ) (φ : ℝ → ℝ) (K N : ℕ) (ε : ℝ) : SeqL2 :=
  (ε / ‖rSeq β φ K N‖) • rSeq β φ K N + Real.sqrt (1 - ε ^ 2) • dSeq β φ K N

/-- Definitional equation for `dTilde`. -/
theorem dTilde_def (β : ℝ) (φ : ℝ → ℝ) (K N : ℕ) (ε : ℝ) :
    dTilde β φ K N ε =
      (ε / ‖rSeq β φ K N‖) • rSeq β φ K N + Real.sqrt (1 - ε ^ 2) • dSeq β φ K N := by
  simp only [dTilde]

/-- Symmetric worst-case dictionary `D = {-d̃_N, d̃_N} ∪ ⋃_{n ≥ N} {-d_n, d_n}`. -/
def worstCaseDict (β : ℝ) (φ : ℝ → ℝ) (K N : ℕ) (ε : ℝ) : Set SeqL2 :=
  InnerProductSpace.IsSymmetricUnitDictionary.symmUnion
    (insert (dTilde β φ K N ε) (dSeq β φ K '' Ici N))

/-- Definitional equation for `worstCaseDict`. -/
theorem worstCaseDict_def (β : ℝ) (φ : ℝ → ℝ) (K N : ℕ) (ε : ℝ) :
    worstCaseDict β φ K N ε =
      InnerProductSpace.IsSymmetricUnitDictionary.symmUnion
        (insert (dTilde β φ K N ε) (dSeq β φ K '' Ici N)) := by simp only [worstCaseDict]

/-- Membership characterization for `worstCaseDict`. -/
@[simp, grind =]
theorem mem_worstCaseDict {β : ℝ} {φ : ℝ → ℝ} {K N : ℕ} {ε : ℝ} {x : SeqL2} :
    x ∈ worstCaseDict β φ K N ε ↔
      x = dTilde β φ K N ε ∨ x = -dTilde β φ K N ε ∨
        ∃ n ≥ N, x = dSeq β φ K n ∨ x = -dSeq β φ K n := by
  rw [worstCaseDict_def, InnerProductSpace.IsSymmetricUnitDictionary.mem_symmUnion]
  simp only [mem_insert_iff, mem_image, mem_Ici]
  constructor
  · rintro ((rfl | ⟨n, hn, rfl⟩) | (h | ⟨n, hn, h⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨n, hn, Or.inl rfl⟩)
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
    · exact Or.inr (Or.inr ⟨n, hn, Or.inr (neg_eq_iff_eq_neg.mp h.symm)⟩)
  · rintro (rfl | rfl | ⟨n, hn, rfl | rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (neg_neg _))
    · exact Or.inl (Or.inr ⟨n, hn, rfl⟩)
    · exact Or.inr (Or.inr ⟨n, hn, (neg_neg _).symm⟩)

/-- Orthogonality `<r_n, d_n> = 0` under `stepConditions` at step `n ≥ K ≥ 1`. -/
theorem inner_rSeq_dSeq_self {β : ℝ} {φ : ℝ → ℝ} {K n : ℕ} (hK : 1 ≤ K) (hn : K ≤ n)
    (hcond : stepConditions β φ K n) :
    ⟪rSeq β φ K n, dSeq β φ K n⟫_ℝ = 0 := by
  obtain ⟨_, hinner, hnorm⟩ := hcond
  rw [rSeq_step β φ hK hn, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner,
    real_inner_self_eq_norm_sq, hnorm]
  ring

/-- Unit norm of `dTilde` when `stepConditions` holds at `N` and `|ε| ≤ 1`. -/
theorem norm_dTilde {β : ℝ} {φ : ℝ → ℝ} {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hcond : stepConditions β φ K N) {ε : ℝ} (hε : |ε| ≤ 1) :
    ‖dTilde β φ K N ε‖ = 1 := by
  have horth := inner_rSeq_dSeq_self hK hKN hcond
  obtain ⟨hrnorm, _, hdnorm⟩ := hcond
  have hrpos : 0 < ‖rSeq β φ K N‖ := by rw [hrnorm]; exact Real.rpow_pos_of_pos (by positivity) _
  have hε2 : 0 ≤ 1 - ε ^ 2 := by
    have : ε ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hε)
    linarith
  have hsq : ‖dTilde β φ K N ε‖ ^ 2 = 1 := by
    rw [dTilde_def, norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      horth, norm_smul, norm_smul, hdnorm, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_one,
      sq_abs, sq_abs, Real.sq_sqrt hε2, div_pow]
    field_simp [hrpos.ne']
    ring
  nlinarith [norm_nonneg (dTilde β φ K N ε)]

/-- `worstCaseDict` is a symmetric unit-vector dictionary when `stepConditions` holds for `n ≥ N`
and `|ε| ≤ 1`. -/
theorem isSymmetricUnitDictionary_worstCaseDict {β : ℝ} {φ : ℝ → ℝ} {K N : ℕ}
    (hK : 1 ≤ K) (hKN : K ≤ N) (hcond : ∀ n ≥ N, stepConditions β φ K n)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    InnerProductSpace.IsSymmetricUnitDictionary (worstCaseDict β φ K N ε) := by
  rw [worstCaseDict_def]
  refine InnerProductSpace.isSymmetricUnitDictionary_symmUnion ?_
  rintro x (rfl | ⟨n, hn, rfl⟩)
  · exact norm_dTilde hK hKN (hcond N le_rfl) hε
  · exact (hcond n hn).2.2

/-- The initial target `f = r_N` lies in `span(D)` and hence in the variation space `K₁(D)`
whenever `ε ≠ 0` and `stepConditions` holds for `n ≥ N`. -/
theorem memVariationSpace_rSeq_worstCaseDict {β : ℝ} {φ : ℝ → ℝ} {K N : ℕ}
    (hK : 1 ≤ K) (hKN : K ≤ N) (hcond : ∀ n ≥ N, stepConditions β φ K n)
    {ε : ℝ} (hε₀ : ε ≠ 0) (hε₁ : |ε| ≤ 1) :
    InnerProductSpace.MemVariationSpace (worstCaseDict β φ K N ε) (rSeq β φ K N) := by
  have hD := isSymmetricUnitDictionary_worstCaseDict hK hKN hcond hε₁
  have hrnorm : 0 < ‖rSeq β φ K N‖ := by
    rw [(hcond N le_rfl).1]; exact Real.rpow_pos_of_pos (by positivity) _
  have hlin :
      rSeq β φ K N =
        (‖rSeq β φ K N‖ / ε) • dTilde β φ K N ε -
          ((‖rSeq β φ K N‖ / ε) * Real.sqrt (1 - ε ^ 2)) • dSeq β φ K N := by
    have hc : (‖rSeq β φ K N‖ / ε) * (ε / ‖rSeq β φ K N‖) = 1 := by
      field_simp [hε₀, hrnorm.ne']
    rw [dTilde_def, smul_add, smul_smul, hc, one_smul, smul_smul, add_sub_cancel_right]
  apply InnerProductSpace.memVariationSpace_of_mem_span hD
    ⟨dTilde β φ K N ε, mem_worstCaseDict.mpr (Or.inl rfl)⟩
  rw [hlin]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (mem_worstCaseDict.mpr (Or.inl rfl))))
    (Submodule.smul_mem _ _
      (Submodule.subset_span (mem_worstCaseDict.mpr (Or.inr (Or.inr ⟨N, le_rfl, Or.inl rfl⟩)))))

/-! ### 2. Coordinate Support and Inner Product Formulas -/

/-- Vanishing of coordinates `<r_n, e_k> = 0` for `k > n ≥ K - 1` (and for `k = 0`). -/
theorem components_of_r_gt (β : ℝ) (φ : ℝ → ℝ) {K k n : ℕ} (hK : 1 ≤ K) (hn : K - 1 ≤ n)
    (hkn : n < k) :
    ⟪rSeq β φ K n, stdBasis k⟫_ℝ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    rw [Nat.add_zero, rSeq_base β φ hK, inner_smul_left, sum_inner,
      Finset.sum_eq_zero fun i hi ↦ inner_stdBasis_of_ne (by rw [Finset.mem_Icc] at hi; omega),
      mul_zero]
  | succ m ih =>
    rw [rSeq_step β φ hK (by omega), show K - 1 + (m + 1) - 1 = K - 1 + m by omega,
      dSeq_def, show K - 1 + (m + 1) - 1 = K - 1 + m by omega,
      inner_sub_left, inner_smul_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, ih (by omega) (by omega),
      inner_hVec_stdBasis_of_ge φ _ (by omega), inner_stdBasis_of_ne (by omega)]
    simp

private lemma inner_dSeq_stdBasis_of_gt (β : ℝ) (φ : ℝ → ℝ) {K k m : ℕ}
    (hK : 1 ≤ K) (hk : K ≤ k) (hkm : k < m) :
    ⟪stdBasis m, dSeq β φ K k⟫_ℝ = 0 := by
  rw [real_inner_comm, dSeq_def, inner_add_left, inner_add_left, inner_smul_left,
    inner_smul_left, components_of_r_gt β φ hK (by omega) (by omega),
    inner_hVec_stdBasis_of_ge φ _ hkm.le, inner_stdBasis_of_ne hkm.ne]
  simp

private lemma inner_rSeq_qRatio_step {β : ℝ} (hβ : β < 1 / 2) (φ : ℝ → ℝ) {K m : ℕ}
    (hK : 2 ≤ K) (hm : K ≤ m) (v : SeqL2) (hv : ⟪stdBasis m, v⟫_ℝ = 0) :
    ⟪rSeq β φ K m, v⟫_ℝ =
      (qParam β m / qParam β (m - 1)) *
        (⟪rSeq β φ K (m - 1), v⟫_ℝ -
          qParam β (m - 1) * ⟪hVec φ (alphaSeq β φ K m) m, v⟫_ℝ) := by
  have hqm1 : qParam β (m - 1) ≠ 0 := qParam_ne_zero hβ (by omega)
  rw [rSeq_step_qRatio hβ φ hK hm, inner_sub_left, inner_sub_left, inner_smul_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    RCLike.conj_to_real, hv, mul_zero, sub_zero]
  field_simp [hqm1]

/-- Exact inner-product formula `<r_{n-1}, d_k> = -q_{n-1} ∑_{i=k+1}^{n-1} <h_i, d_k>`
for `K ≤ k < n`. -/
theorem inner_rSeq_dSeq_of_lt {β : ℝ} (hβ : β < 1 / 2) {φ : ℝ → ℝ} {K k n : ℕ}
    (hK : 2 ≤ K) (hk : K ≤ k) (hkn : k < n) (hcond : stepConditions β φ K k) :
    ⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ =
      -qParam β (n - 1) *
        ∑ i ∈ Finset.Icc (k + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ n - 1)
  rw [hd]
  clear hd
  induction d with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, mul_zero]
    exact inner_rSeq_dSeq_self (by omega) hk hcond
  | succ d ih =>
    have hqkd : qParam β (k + d) ≠ 0 := qParam_ne_zero hβ (by omega)
    rw [inner_rSeq_qRatio_step hβ φ hK (by omega) _
        (inner_dSeq_stdBasis_of_gt β φ (by omega) hk (by omega)),
      show k + (d + 1) - 1 = k + d by omega, ih,
      show k + (d + 1) = (k + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    field_simp [hqkd]
    ring

/-- Initial inner product `<r_N, d̃_N> = ε ‖r_N‖` when `stepConditions` holds at `N`. -/
theorem inner_rSeq_dTilde_base {β : ℝ} {φ : ℝ → ℝ} {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hcond : stepConditions β φ K N) (ε : ℝ) :
    ⟪rSeq β φ K N, dTilde β φ K N ε⟫_ℝ = ε * ‖rSeq β φ K N‖ := by
  have hrpos : 0 < ‖rSeq β φ K N‖ := by rw [hcond.1]; exact Real.rpow_pos_of_pos (by positivity) _
  rw [dTilde_def, inner_add_right, inner_smul_right, inner_smul_right,
    inner_rSeq_dSeq_self hK hKN hcond, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  field_simp [hrpos.ne']

/-- Exact inner-product formula
`<r_{n-1}, d̃_N> = -q_{n-1} (∑_{i=N+1}^{n-1} <h_i, d̃_N> - ε ‖r_N‖ / q_N)` for `N < n`. -/
theorem inner_rSeq_dTilde {β : ℝ} (hβ : β < 1 / 2) {φ : ℝ → ℝ} {K N n : ℕ}
    (hK : 2 ≤ K) (hKN : K ≤ N) (hNn : N < n) (hcond : stepConditions β φ K N) (ε : ℝ) :
    ⟪rSeq β φ K (n - 1), dTilde β φ K N ε⟫_ℝ =
      -qParam β (n - 1) *
        ((∑ i ∈ Finset.Icc (N + 1) (n - 1),
          ⟪hVec φ (alphaSeq β φ K i) i, dTilde β φ K N ε⟫_ℝ) -
          ε * ‖rSeq β φ K N‖ / qParam β N) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ n - 1)
  rw [hd]
  clear hd
  induction d with
  | zero =>
    rw [Nat.add_zero, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, zero_sub,
      inner_rSeq_dTilde_base (by omega) hKN hcond ε]
    field_simp [qParam_ne_zero hβ (by omega : 1 ≤ N)]
  | succ d ih =>
    have hqNd : qParam β (N + d) ≠ 0 := qParam_ne_zero hβ (by omega)
    have hqN : qParam β N ≠ 0 := qParam_ne_zero hβ (by omega)
    have horth_tilde : ⟪stdBasis (N + (d + 1)), dTilde β φ K N ε⟫_ℝ = 0 := by
      rw [dTilde_def, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (rSeq β φ K N), components_of_r_gt β φ (by omega) (by omega) (by omega),
        inner_dSeq_stdBasis_of_gt β φ (by omega) hKN (by omega)]
      simp
    rw [inner_rSeq_qRatio_step hβ φ hK (by omega) _ horth_tilde,
      show N + (d + 1) - 1 = N + d by omega, ih,
      show N + (d + 1) = (N + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    field_simp [hqNd, hqN]
    ring

/-- Inductive relation for `<r_{n-1}, d_k>` when `k > n ≥ K ≥ 2`:
`<r_{n-1}, d_k> = (γ_{k-1}⁻¹ - q_{k-1}) γ_k <r_{n-1}, d_{k-1}>
  + <r_{n-1}, h_k - (γ_k / γ_{k-1}) h_{k-1}>`. -/
theorem inner_rSeq_dSeq_inductive_gt {β : ℝ} (hβ : β < 1 / 2) (φ : ℝ → ℝ) {K n k : ℕ}
    (hK : 2 ≤ K) (hn : K ≤ n) (hkn : n < k) :
    ⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ =
      ((gammaParam β (k - 1))⁻¹ - qParam β (k - 1)) * gammaParam β k *
        ⟪rSeq β φ K (n - 1), dSeq β φ K (k - 1)⟫_ℝ +
      ⟪rSeq β φ K (n - 1),
        hVec φ (alphaSeq β φ K k) k -
          (gammaParam β k / gammaParam β (k - 1)) •
            hVec φ (alphaSeq β φ K (k - 1)) (k - 1)⟫_ℝ := by
  have hγ_ne : gammaParam β (k - 1) ≠ 0 := gammaParam_ne_zero hβ (by omega)
  have hdk : ⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ =
      gammaParam β k * ⟪rSeq β φ K (n - 1), rSeq β φ K (k - 1)⟫_ℝ +
        ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K k) k⟫_ℝ := by
    rw [dSeq_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      components_of_r_gt β φ (by omega) (by omega) (by omega), mul_zero, add_zero]
  have hdkm1 : ⟪rSeq β φ K (n - 1), dSeq β φ K (k - 1)⟫_ℝ =
      gammaParam β (k - 1) * ⟪rSeq β φ K (n - 1), rSeq β φ K (k - 2)⟫_ℝ +
        ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K (k - 1)) (k - 1)⟫_ℝ := by
    rw [dSeq_def, show k - 1 - 1 = k - 2 by omega, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right,
      components_of_r_gt β φ (by omega) (by omega) (by omega), mul_zero, add_zero]
  have hrkm1 : ⟪rSeq β φ K (n - 1), rSeq β φ K (k - 1)⟫_ℝ =
      ⟪rSeq β φ K (n - 1), rSeq β φ K (k - 2)⟫_ℝ -
        qParam β (k - 1) * ⟪rSeq β φ K (n - 1), dSeq β φ K (k - 1)⟫_ℝ := by
    rw [rSeq_step β φ (n := k - 1) (by omega) (by omega), show k - 1 - 1 = k - 2 by omega,
      inner_sub_right, inner_smul_right]
  have hrkm2 : ⟪rSeq β φ K (n - 1), rSeq β φ K (k - 2)⟫_ℝ =
      (gammaParam β (k - 1))⁻¹ *
        (⟪rSeq β φ K (n - 1), dSeq β φ K (k - 1)⟫_ℝ -
          ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K (k - 1)) (k - 1)⟫_ℝ) := by
    field_simp [hγ_ne]
    linarith [hdkm1]
  rw [hdk, hrkm1, hrkm2, inner_sub_right, inner_smul_right]
  field_simp [hγ_ne]
  ring

/-! ### 3. Residual Coordinate Formulas and Large-`K` Existence -/

private lemma lt_of_ceil_add_two_le {x : ℝ} {n : ℕ} (h : Nat.ceil x + 2 ≤ n) : x < (n : ℝ) :=
  (Nat.le_ceil x).trans_lt (by exact_mod_cast (by omega : Nat.ceil x < n))

private lemma cast_sub_one_real {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma div_mem_Icc_of_mem_Icc {k m : ℕ} (hk : k ∈ Finset.Icc 1 (m - 1)) (hm : 2 ≤ m) :
    (k : ℝ) / (m : ℝ) ∈ Icc 0 1 := by
  rw [Finset.mem_Icc] at hk
  have hm_pos : (0 : ℝ) < m := by positivity
  refine ⟨by positivity, (div_le_one hm_pos).mpr ?_⟩
  have h1 : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk.2
  rw [cast_sub_one_real (by omega)] at h1
  linarith

/-- Coordinate formula `\eqref{large-components-of-r}` for `K ≤ k ≤ n`:
`<r_n, e_k> = -q_n (ξ_k + ∑_{j=k+1}^n <h_j, e_k>)`. -/
theorem components_of_r_large {β : ℝ} (hβ : β < 1 / 2) (φ : ℝ → ℝ) {K k n : ℕ}
    (hK : 2 ≤ K) (hk : K ≤ k) (hkn : k ≤ n) :
    ⟪rSeq β φ K n, stdBasis k⟫_ℝ =
      -qParam β n *
        (xiSeq β φ K k +
          ∑ j ∈ Finset.Icc (k + 1) n, ⟪hVec φ (alphaSeq β φ K j) j, stdBasis k⟫_ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, add_zero,
      rSeq_step β φ (by omega) hk, dSeq_def, inner_sub_left, inner_smul_left, inner_add_left,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, RCLike.conj_to_real,
      components_of_r_gt β φ (by omega) (by omega) (by omega),
      inner_hVec_stdBasis_of_ge φ _ le_rfl, inner_stdBasis_self]
    ring
  | succ d ih =>
    have hqkd : qParam β (k + d) ≠ 0 := qParam_ne_zero hβ (by omega)
    rw [inner_rSeq_qRatio_step hβ φ hK (by omega) _
        (inner_stdBasis_of_ne (by omega : k + (d + 1) ≠ k)),
      show k + (d + 1) - 1 = k + d by omega, ih (by omega),
      show k + (d + 1) = (k + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    field_simp [hqkd]
    ring

/-- Coordinate formula `\eqref{small-components-of-r}` for `1 ≤ k ≤ K - 1 ≤ n`:
`<r_n, e_k> = -q_n (K^{-1/2 + β} / (q_{K-1} √(K - 1)) + ∑_{j=K}^n <h_j, e_k>)`. -/
theorem components_of_r_small {β : ℝ} (hβ : β < 1 / 2) (φ : ℝ → ℝ) {K k n : ℕ}
    (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K - 1) (hn : K - 1 ≤ n) :
    ⟪rSeq β φ K n, stdBasis k⟫_ℝ =
      -qParam β n *
        ((K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Icc K n, ⟪hVec φ (alphaSeq β φ K j) j, stdBasis k⟫_ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, add_zero,
      rSeq_base β φ (by omega), inner_smul_left, RCLike.conj_to_real, sum_inner,
      Finset.sum_eq_single k]
    · rw [inner_stdBasis_self]
      field_simp [qParam_ne_zero hβ (by omega : 1 ≤ K - 1)]
      ring
    · intro i _ hik
      exact inner_stdBasis_of_ne hik
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkK⟩) hnot
  | succ d ih =>
    have hqd : qParam β (K - 1 + d) ≠ 0 := qParam_ne_zero hβ (by omega)
    rw [inner_rSeq_qRatio_step hβ φ hK (by omega) _
        (inner_stdBasis_of_ne (by omega : K - 1 + (d + 1) ≠ k)),
      show K - 1 + (d + 1) - 1 = K - 1 + d by omega, ih (by omega),
      show K - 1 + (d + 1) = (K - 1 + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    field_simp [hqd]
    ring

/-- Bilinear expansion `\eqref{residual-h-inner-formula}` of `<r_{n-1}, h_n>` for `n ≥ K ≥ 2`. -/
theorem inner_rSeq_hVec_formula {β : ℝ} (hβ : β < 1 / 2) (φ : ℝ → ℝ) (α : ℝ) {K n : ℕ}
    (hK : 2 ≤ K) (hn : K ≤ n) :
    ⟪rSeq β φ K (n - 1), hVec φ α n⟫_ℝ =
      -(qParam β (n - 1) * α / (n : ℝ)) *
        ((∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
              (alphaSeq β φ K j / (j : ℝ)) *
                φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
          ((K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (n : ℝ)) +
          ∑ k ∈ Finset.Icc K (n - 1), xiSeq β φ K k * φ ((k : ℝ) / (n : ℝ))) := by
  have hIcc_union : Finset.Icc 1 (n - 1) = Finset.Icc 1 (K - 1) ∪ Finset.Icc K (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (n - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  set C₀ : ℝ := (K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ))
  have hsmall :
      ∑ k ∈ Finset.Icc 1 (K - 1),
        ((α / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ))) * ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ =
      -(qParam β (n - 1) * α / (n : ℝ)) *
        ((∑ k ∈ Finset.Icc 1 (K - 1),
            ∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
              (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
          C₀ * ∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (n : ℝ))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [components_of_r_small hβ φ hK hk.1 hk.2 (by omega), max_eq_right (by omega),
      show ∑ j ∈ Finset.Icc K (n - 1), ⟪hVec φ (alphaSeq β φ K j) j, stdBasis k⟫_ℝ =
        ∑ j ∈ Finset.Icc K (n - 1), (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [inner_hVec_stdBasis,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩) h]]
    rw [show ∑ j ∈ Finset.Icc K (n - 1),
          (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ)) =
        φ ((k : ℝ) / (n : ℝ)) *
          ∑ j ∈ Finset.Icc K (n - 1), (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    dsimp [C₀]
    ring
  have hlarge :
      ∑ k ∈ Finset.Icc K (n - 1),
        ((α / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ))) * ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ =
      -(qParam β (n - 1) * α / (n : ℝ)) *
        ((∑ k ∈ Finset.Icc K (n - 1),
            ∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
              (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
          ∑ k ∈ Finset.Icc K (n - 1), xiSeq β φ K k * φ ((k : ℝ) / (n : ℝ))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [components_of_r_large hβ φ hK hk.1 hk.2, max_eq_left (by omega),
      show ∑ j ∈ Finset.Icc (k + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K j) j, stdBasis k⟫_ℝ =
        ∑ j ∈ Finset.Icc (k + 1) (n - 1), (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [inner_hVec_stdBasis,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h]]
    rw [show ∑ j ∈ Finset.Icc (k + 1) (n - 1),
          (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ)) =
        φ ((k : ℝ) / (n : ℝ)) *
          ∑ j ∈ Finset.Icc (k + 1) (n - 1),
            (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    ring
  rw [hVec_def, inner_sum,
    show ∑ i ∈ Finset.Icc 1 (n - 1),
        ⟪rSeq β φ K (n - 1), ((α / (n : ℝ)) * φ ((i : ℝ) / (n : ℝ))) • stdBasis i⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((α / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ))) * ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ from
      Finset.sum_congr rfl fun k _ ↦ inner_smul_right _ _ _,
    hIcc_union, Finset.sum_union hIcc_disj, hsmall, hlarge, Finset.sum_union hIcc_disj]
  dsimp [C₀]
  ring

private lemma riemann_sum_lower_bound {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_pos : ∃ x ∈ Icc 0 1, φ x ≠ 0) :
    ∃ cφ > 0, ∃ N₁ : ℕ, N₁ ≥ 2 ∧ ∀ n ≥ N₁,
      cφ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), φ ((k : ℝ) / (n : ℝ)) := by
  obtain ⟨x₀, hx₀, hne⟩ := hφ_pos
  have hpos₀ : 0 < φ x₀ := lt_of_le_of_ne (hφ_nonneg x₀ hx₀) hne.symm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hφ_cont x₀ hx₀ (φ x₀ / 2) (by positivity)
  set a : ℝ := max 0 (x₀ - δ / 2)
  set b : ℝ := min 1 (x₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith [hx₀.1]⟩, ⟨by linarith [hx₀.2], by linarith⟩⟩
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set cφ : ℝ := ((b - a) * φ x₀) / 4
  refine ⟨cφ, by positivity, max 2 (Nat.ceil (4 / (b - a)) + 2), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hba_n : 4 ≤ b * (n : ℝ) - a * (n : ℝ) := by
    have h1 := (div_lt_iff₀ hba_pos).mp (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn))
    linarith [sub_mul b a (n : ℝ)]
  let k₁ : ℕ := max 1 (Nat.ceil (a * (n : ℝ)))
  let k₂ : ℕ := min (n - 1) (Nat.floor (b * (n : ℝ)))
  have hk₁_le : (k₁ : ℝ) ≤ a * (n : ℝ) + 1 := by
    dsimp [k₁]
    rcases le_total 1 (Nat.ceil (a * (n : ℝ))) with h | h
    · rw [max_eq_right h]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · rw [max_eq_left h, Nat.cast_one]
      linarith [mul_nonneg ha0 hn_pos.le]
  have hk₂_ge : b * (n : ℝ) - 1 ≤ (k₂ : ℝ) := by
    dsimp [k₂]
    rcases le_total (n - 1) (Nat.floor (b * (n : ℝ))) with h | h
    · rw [min_eq_left h, cast_sub_one_real (by omega)]
      linarith [mul_le_of_le_one_left hn_pos.le hb1]
    · rw [min_eq_right h]
      exact (Nat.sub_one_lt_floor (b * (n : ℝ))).le
  have hk₁₂ : k₁ ≤ k₂ := (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hcard : ((b - a) / 2) * (n : ℝ) ≤ ((Finset.Icc k₁ k₂).card : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, sub_div, sub_mul,
      div_mul_eq_mul_div, div_mul_eq_mul_div]
    linarith
  have hsub : Finset.Icc k₁ k₂ ⊆ Finset.Icc 1 (n - 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢
    exact ⟨le_trans (le_max_left _ _) hk.1, hk.2.trans (min_le_left _ _)⟩
  have hsum_ge :
      ((Finset.Icc k₁ k₂).card : ℝ) * (φ x₀ / 2) ≤
        ∑ k ∈ Finset.Icc 1 (n - 1), φ ((k : ℝ) / (n : ℝ)) := by
    have h1 : ∑ k ∈ Finset.Icc k₁ k₂, (φ x₀ / 2) ≤
        ∑ k ∈ Finset.Icc k₁ k₂, φ ((k : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hkn_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b :=
        ⟨(le_div_iff₀ hn_pos).mpr
            ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk.1))),
          (div_le_iff₀ hn_pos).mpr ((Nat.cast_le.mpr (hk.2.trans (min_le_right _ _))).trans
            (Nat.floor_le (mul_nonneg (ha0.trans hab.le) hn_pos.le)))⟩
      have hdist : dist ((k : ℝ) / (n : ℝ)) x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hkn_mem.1, le_max_right (0 : ℝ) (x₀ - δ / 2)],
          by linarith [hkn_mem.2, min_le_right (1 : ℝ) (x₀ + δ / 2)]⟩
      have hval := hδ ((k : ℝ) / (n : ℝ)) ⟨ha0.trans hkn_mem.1, hkn_mem.2.trans hb1⟩ hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith [hval.1]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
      hφ_nonneg _ (div_mem_Icc_of_mem_Icc hk hn2)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1.trans h2
  calc cφ = (((b - a) / 2) * (n : ℝ) * (φ x₀ / 2)) / (n : ℝ) := by
          dsimp [cφ]; field_simp [hn_pos.ne']; norm_num
    _ ≤ (((Finset.Icc k₁ k₂).card : ℝ) * (φ x₀ / 2)) / (n : ℝ) := by gcongr
    _ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), φ ((k : ℝ) / (n : ℝ)) := by
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hsum_ge hn_pos.le

private lemma init_coeff_ge_half {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {K : ℕ} (hK : 2 ≤ K) :
    1 / 2 ≤ (K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ)) := by
  set p : ℝ := -1 + 2 * β
  have hp_neg : p < 0 := by dsimp [p]; linarith
  have hp_gt : -1 < p := by dsimp [p]; linarith
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
    rw [cast_sub_one_real (by omega)]; linarith
  have hKm1_lt : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by
    rw [cast_sub_one_real (by omega)]; linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Icc ((K - 1 : ℕ) : ℝ) (K : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ p)
      (Ioo ((K - 1 : ℕ) : ℝ) (K : ℝ)) := fun x hx ↦
    (Real.hasDerivAt_rpow_const
      (Or.inl (by linarith [hx.1]))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ p) hKm1_lt hcont hdiff
  have hderiv : deriv (fun x : ℝ ↦ x ^ p) c = p * c ^ (p - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hc.1]))).deriv
  have hq2 : qParam β (K - 1) ^ 2 = (-p) * c ^ (p - 1) := by
    rw [hderiv, show (K : ℝ) - ((K - 1 : ℕ) : ℝ) = 1 by
      rw [cast_sub_one_real (by omega)]; ring, div_one] at hslope
    rw [qParam_sq hβ₁ (by omega), show ((K - 1 + 1 : ℕ) : ℝ) = (K : ℝ) by congr 1; omega]
    dsimp [p] at hslope ⊢
    linarith
  have hc_rpow : c ^ (p - 1) ≤ ((K - 1 : ℕ) : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hKm1_pos hc.1.le (by linarith)
  have hKm1_rpow : ((K - 1 : ℕ) : ℝ) ^ p ≤ 2 * (K : ℝ) ^ p := by
    calc ((K - 1 : ℕ) : ℝ) ^ p ≤ ((1 / 2 : ℝ) * (K : ℝ)) ^ p :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by rw [cast_sub_one_real (by omega)]; linarith) hp_neg.le
      _ = (1 / 2 : ℝ) ^ p * (K : ℝ) ^ p := Real.mul_rpow (by norm_num) hK_pos.le
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) * (K : ℝ) ^ p := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_gt.le)
          (Real.rpow_nonneg hK_pos.le _)
      _ = 2 * (K : ℝ) ^ p := by norm_num
  have hsq_bound :
      (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ)) ^ 2 ≤
        (2 * (K : ℝ) ^ (-1 / 2 + β)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hKm1_pos.le, hq2, mul_pow]
    have hrp1 : ((K - 1 : ℕ) : ℝ) ^ (p - 1) * ((K - 1 : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) ^ p := by
      conv_lhs => arg 2; rw [← Real.rpow_one ((K - 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add hKm1_pos]
      congr 1; ring
    have hrp2 : ((K : ℝ) ^ (-1 / 2 + β)) ^ 2 = (K : ℝ) ^ p := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK_pos.le]; dsimp [p]; ring_nf
    have hnegp_le1 : -p ≤ 1 := by dsimp [p]; linarith
    have hnegp_pos : 0 < -p := by dsimp [p]; linarith
    calc (-p) * c ^ (p - 1) * ((K - 1 : ℕ) : ℝ)
        ≤ (-p) * (((K - 1 : ℕ) : ℝ) ^ (p - 1) * ((K - 1 : ℕ) : ℝ)) := by
          rw [mul_assoc (-p)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hc_rpow hKm1_pos.le) hnegp_pos.le
      _ = (-p) * ((K - 1 : ℕ) : ℝ) ^ p := by rw [hrp1]
      _ ≤ 1 * (2 * (K : ℝ) ^ p) :=
          mul_le_mul hnegp_le1 hKm1_rpow (Real.rpow_nonneg hKm1_pos.le _) zero_le_one
      _ ≤ (2 : ℝ) ^ 2 * ((K : ℝ) ^ (-1 / 2 + β)) ^ 2 := by
          rw [hrp2]; nlinarith [Real.rpow_pos_of_pos hK_pos p]
  have hlin_bound :
      qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) ^ (-1 / 2 + β) := by
    nlinarith [qParam_pos hβ₁ (by omega : 1 ≤ K - 1), Real.sqrt_pos.mpr hKm1_pos,
      Real.rpow_pos_of_pos hK_pos (-1 / 2 + β)]
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (qParam_pos hβ₁ (by omega))
    (Real.sqrt_pos.mpr hKm1_pos))]
  linarith

private lemma eventually_abs_sub_le_of_isBigO {f : ℕ → ℝ} {L p q c : ℝ} (hc : 0 < c)
    (hpq : q = p - 1)
    (hO : (fun n : ℕ ↦ f n - L * (n : ℝ) ^ p) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ q)) :
    ∃ N : ℕ, ∀ n ≥ N, |f n - L * (n : ℝ) ^ p| ≤ c * (n : ℝ) ^ p := by
  subst hpq
  obtain ⟨M, hM⟩ := hO.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hM
  refine ⟨max N₀ (Nat.ceil (max M 0 / c) + 2), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    have : 2 ≤ n := le_trans (by omega) ((le_max_right _ _).trans hn); positivity
  have hb := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hb
  have hgt := lt_of_ceil_add_two_le ((le_max_right _ _).trans hn)
  have h1 : |f n - L * (n : ℝ) ^ p| ≤ max M 0 * (n : ℝ) ^ (p - 1) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
  refine h1.trans ?_
  rw [Real.rpow_sub_one hn_pos.ne' p, div_eq_mul_inv]
  calc max M 0 * ((n : ℝ) ^ p * (n : ℝ)⁻¹) = (max M 0 / (n : ℝ)) * (n : ℝ) ^ p := by ring
    _ ≤ c * (n : ℝ) ^ p := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hn_pos).mpr (by have := (div_lt_iff₀ hc).mp hgt; linarith)) (by positivity)

private lemma eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- Existence of a threshold `K₀ ≥ 2` (`Proposition large-K-lemma`): for `0 < β < 1 / 2` and any
continuous nonnegative `φ : ℝ → ℝ` not identically zero on `[0, 1]`, for every `K ≥ K₀` there
exists `C > 0` such that `0 ≤ α_n ≤ C`, `‖γ_n r_{n-1} + h_n‖ ≤ √3 / 2`, `1 / 2 ≤ ξ_n ≤ 1`,
and `stepConditions` hold for all `n ≥ K`, and `ξ_n → 1` as `n → ∞`. -/
theorem exists_large_K {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_pos : ∃ x ∈ Icc 0 1, φ x ≠ 0) :
    ∃ K₀ ≥ 2, ∀ K ≥ K₀, ∃ C > 0,
      (∀ n ≥ K,
        0 ≤ alphaSeq β φ K n ∧
        alphaSeq β φ K n ≤ C ∧
        ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ≤ Real.sqrt 3 / 2 ∧
        1 / 2 ≤ xiSeq β φ K n ∧
        xiSeq β φ K n ≤ 1 ∧
        stepConditions β φ K n) ∧
      Tendsto (xiSeq β φ K) atTop (𝓝 1) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  have h1b_pos : 0 < 1 - β := by linarith
  obtain ⟨cφ, hcφ, N₁, hN₁, hriem⟩ := riemann_sum_lower_bound hφ_cont hφ_nonneg hφ_pos
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hφ_cont
  set Mφ : ℝ := φ x_max + 1
  have hMφ_pos : 0 < Mφ := by have := hφ_nonneg x_max hx_max_mem; linarith
  set Cq : ℝ := Real.sqrt (1 - 2 * β) / 2
  have hCq_pos : 0 < Cq := by positivity
  obtain ⟨Nq, hNq⟩ := eventually_abs_sub_le_of_isBigO hCq_pos (by ring)
    (qParam_sub_leading_isBigO hβ₁)
  set N₂ : ℕ := max (Nq + 1) 2
  have hq_lb : ∀ n ≥ N₂, Cq * (n : ℝ) ^ (β - 1) ≤ qParam β (n - 1) := fun n hn ↦ by
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [cast_sub_one_real (by omega)]; linarith
    have hb := hNq (n - 1) (by have := (le_max_left _ _).trans hn; omega)
    have hnm1_lb : Cq * ((n - 1 : ℕ) : ℝ) ^ (β - 1) ≤ qParam β (n - 1) := by
      dsimp [Cq] at hb ⊢
      linarith [(abs_le.mp hb).1]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hnm1_pos
      (by rw [cast_sub_one_real (by omega)]; linarith) (by linarith)) hCq_pos.le).trans hnm1_lb
  set Cγ : ℝ := 2 * β / Real.sqrt (1 - 2 * β)
  have hCγ_pos : 0 < Cγ := by positivity
  obtain ⟨Nr, hNr⟩ := eventually_abs_sub_le_of_isBigO
    (show 0 < β / (2 * Real.sqrt (1 - 2 * β)) by positivity) (by ring)
    (rhs_condition_h_asymptotics hβ₁)
  set N₃ : ℕ := max Nr 2
  have hrhs_bounds : ∀ n ≥ N₃,
      0 ≤ gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) - qParam β n ∧
      gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) - qParam β n ≤
        Cγ * (n : ℝ) ^ (β - 1) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by have : 2 ≤ n := (le_max_right _ _).trans hn; positivity
    have hmid := abs_le.mp (hNr n ((le_max_left _ _).trans hn))
    have h1 : (β / (2 * Real.sqrt (1 - 2 * β))) * (n : ℝ) ^ (β - 1) ≤
        gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) - qParam β n := by
      linarith [hmid.2, show (-β / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (β - 1) +
        (β / (2 * Real.sqrt (1 - 2 * β))) * (n : ℝ) ^ (β - 1) =
        -((β / (2 * Real.sqrt (1 - 2 * β))) * (n : ℝ) ^ (β - 1)) by ring]
    have h2 : gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) - qParam β n ≤ Cγ * (n : ℝ) ^ (β - 1) := by
      have h2a : gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) - qParam β n ≤
          (3 * β / (2 * Real.sqrt (1 - 2 * β))) * (n : ℝ) ^ (β - 1) := by
        linarith [hmid.1, show (-β / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (β - 1) -
          (β / (2 * Real.sqrt (1 - 2 * β))) * (n : ℝ) ^ (β - 1) =
          -((3 * β / (2 * Real.sqrt (1 - 2 * β))) * (n : ℝ) ^ (β - 1)) by ring]
      refine h2a.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _))
      dsimp [Cγ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hp_pos]
    exact ⟨le_trans (by positivity) h1, h2⟩
  set C'γ : ℝ := 2 * (1 - β) / Real.sqrt (1 - 2 * β)
  have hC'γ_pos : 0 < C'γ := by positivity
  obtain ⟨Nγ, hNγ⟩ := eventually_abs_sub_le_of_isBigO
    (show 0 < (1 - β) / Real.sqrt (1 - 2 * β) by positivity) (by ring)
    (gammaParam_asymptotics hβ₁)
  set N₄ : ℕ := max Nγ 2
  have hγ_ub : ∀ n ≥ N₄, gammaParam β n ≤ C'γ * (n : ℝ) ^ (-β) := fun n hn ↦ by
    have hup := (abs_le.mp (hNγ n ((le_max_left _ _).trans hn))).2
    have heq : C'γ * (n : ℝ) ^ (-β) = ((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β) +
        ((1 - β) / Real.sqrt (1 - 2 * β)) * (n : ℝ) ^ (-β) := by dsimp [C'γ]; ring
    linarith
  set Cα : ℝ := 4 * Cγ / (cφ * Cq)
  have hCα_pos : 0 < Cα := by positivity
  set B : ℝ := C'γ + Cα * Mφ
  have hB_pos : 0 < B := by positivity
  set N₅ : ℕ := max 2 (Nat.ceil ((2 * B / Real.sqrt 3) ^ 2) + 2)
  set K₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) N₅)
  refine ⟨K₀, le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun K hK ↦ ?_⟩
  have hK2 : 2 ≤ K := le_trans hN₁ (le_trans (le_max_left _ _) ((le_max_left _ _).trans hK))
  have hstep_bound : ∀ n ≥ N₅, B / Real.sqrt (n : ℝ) ≤ Real.sqrt 3 / 2 := fun n hn ↦ by
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq : 2 * B / Real.sqrt 3 ≤ Real.sqrt (n : ℝ) := by
      have h1 := Real.sqrt_le_sqrt (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn)).le
      rwa [Real.sqrt_sq (by positivity)] at h1
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).le
    have hcancel : Real.sqrt 3 * (2 * B / Real.sqrt 3) = 2 * B := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    linarith
  have hbase_norm : ‖rSeq β φ K (K - 1)‖ = (K : ℝ) ^ (-1 / 2 + β) := by
    rw [rSeq_base β φ (by omega)]
    have hK_pos : (0 : ℝ) < K := by positivity
    have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
      rw [cast_sub_one_real (by omega)]; linarith
    have hsum_norm : ‖∑ i ∈ Finset.Icc 1 (K - 1), stdBasis i‖ = Real.sqrt ((K - 1 : ℕ) : ℝ) := by
      have hsq : ‖∑ i ∈ Finset.Icc 1 (K - 1), (1 : ℝ) • stdBasis i‖ ^ 2 = ((K - 1 : ℕ) : ℝ) := by
        rw [norm_sum_smul_stdBasis_sq]; simp [Nat.card_Icc]
      simp only [one_smul] at hsq
      exact eq_of_sq_eq_sq (norm_nonneg _) (Real.sqrt_nonneg _)
        (by rw [hsq, Real.sq_sqrt hKm1_pos.le])
    rw [neg_smul, norm_neg, norm_smul, hsum_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [(Real.sqrt_pos.mpr hKm1_pos).ne']
  have hind : ∀ n ≥ K,
      0 ≤ alphaSeq β φ K n ∧ alphaSeq β φ K n ≤ Cα ∧
      ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ≤ B / Real.sqrt (n : ℝ) ∧
      ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ≤ Real.sqrt 3 / 2 ∧
      1 / 2 ≤ xiSeq β φ K n ∧ xiSeq β φ K n ≤ 1 ∧ stepConditions β φ K n := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      set m : ℕ := K + d
      have hm_ge_K : K ≤ m := Nat.le_add_right K d
      have hm_ge_K0 : K₀ ≤ m := hK.trans hm_ge_K
      have hm2 : 2 ≤ m := hK2.trans hm_ge_K
      have hm_pos : (0 : ℝ) < m := by positivity
      have hrprev_norm : ‖rSeq β φ K (m - 1)‖ = (m : ℝ) ^ (-1 / 2 + β) := by
        rcases d with _ | d'
        · simpa [m] using hbase_norm
        · rw [show m = K + (d' + 1) from rfl, show K + (d' + 1) - 1 = K + d' by omega,
            (ih d' (Nat.lt_succ_self d')).2.2.2.2.2.2.1]
          congr 2
      have hinner1_lb :
          (cφ * Cq / 4) * (m : ℝ) ^ (β - 1) ≤ -⟪rSeq β φ K (m - 1), hVec φ 1 m⟫_ℝ := by
        rw [inner_rSeq_hVec_formula hβ₁ φ 1 hK2 hm_ge_K, neg_mul, neg_neg, mul_one]
        have hdouble_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 (m - 1),
            ∑ j ∈ Finset.Icc (max (k + 1) K) (m - 1),
              (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (m : ℝ)) * φ ((k : ℝ) / (j : ℝ)) := by
          refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun j hj ↦ ?_
          have hk' := Finset.mem_Icc.mp hk
          rw [Finset.mem_Icc] at hj
          have hαj : 0 ≤ alphaSeq β φ K j := by
            have := (ih (j - K) (by omega)).1
            rwa [Nat.add_sub_of_le (le_trans (le_max_right _ _) hj.1)] at this
          have hj1 : 1 ≤ j := le_trans (by omega) hj.1
          have hj_pos : (0 : ℝ) < j := by positivity
          exact mul_nonneg (mul_nonneg (div_nonneg hαj hj_pos.le)
            (hφ_nonneg _ (div_mem_Icc_of_mem_Icc hk hm2)))
            (hφ_nonneg _ (div_mem_Icc_of_mem_Icc
              (Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩) (by omega)))
        have hsum_split : ∑ k ∈ Finset.Icc 1 (m - 1), φ ((k : ℝ) / (m : ℝ)) =
            (∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (m : ℝ))) +
              ∑ k ∈ Finset.Icc K (m - 1), φ ((k : ℝ) / (m : ℝ)) := by
          have hu : Finset.Icc 1 (m - 1) = Finset.Icc 1 (K - 1) ∪ Finset.Icc K (m - 1) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hd : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (m - 1)) := by
            rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
          rw [hu, Finset.sum_union hd]
        have htail_ge : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (m - 1), φ ((k : ℝ) / (m : ℝ)) ≤
            ((K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ))) *
              ∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (m : ℝ)) +
            ∑ k ∈ Finset.Icc K (m - 1), xiSeq β φ K k * φ ((k : ℝ) / (m : ℝ)) := by
          rw [hsum_split, mul_add]
          refine add_le_add (mul_le_mul_of_nonneg_right (init_coeff_ge_half hβ₀ hβ₁ hK2)
            (Finset.sum_nonneg fun k hk ↦ hφ_nonneg _ (div_mem_Icc_of_mem_Icc
              (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
                by have := (Finset.mem_Icc.mp hk).2; omega⟩) hm2))) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hξk : 1 / 2 ≤ xiSeq β φ K k := by
            have := (ih (k - K) (by omega)).2.2.2.2.1
            rwa [Nat.add_sub_of_le hk.1] at this
          exact mul_le_mul_of_nonneg_right hξk
            (hφ_nonneg _ (div_mem_Icc_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩) hm2))
        have hbracket : (cφ / 2) * (m : ℝ) ≤
            ((∑ k ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc (max (k + 1) K) (m - 1),
                (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (m : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
              ((K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ))) *
                ∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (m : ℝ)) +
              ∑ k ∈ Finset.Icc K (m - 1), xiSeq β φ K k * φ ((k : ℝ) / (m : ℝ))) := by
          have hr := hriem m (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hm_ge_K0)
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos] at hr
          linarith
        have hq_m1_pos : 0 ≤ qParam β (m - 1) / (m : ℝ) :=
          div_nonneg (qParam_pos hβ₁ (by omega : 1 ≤ m - 1)).le hm_pos.le
        calc (cφ * Cq / 4) * (m : ℝ) ^ (β - 1)
            ≤ (cφ * Cq / 2) * (m : ℝ) ^ (β - 1) :=
                mul_le_mul_of_nonneg_right (by linarith [mul_pos hcφ hCq_pos]) (by positivity)
          _ = (Cq * (m : ℝ) ^ (β - 1) / (m : ℝ)) * ((cφ / 2) * (m : ℝ)) := by
                field_simp [hm_pos.ne']
          _ ≤ (qParam β (m - 1) / (m : ℝ)) * _ := mul_le_mul (div_le_div_of_nonneg_right
              (hq_lb m (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hm_ge_K0))
              hm_pos.le) hbracket (by positivity) hq_m1_pos
      have hinner1_neg : ⟪rSeq β φ K (m - 1), hVec φ 1 m⟫_ℝ < 0 := by
        have hpos : 0 < (cφ * Cq / 4) * (m : ℝ) ^ (β - 1) := by positivity
        linarith
      have hNr_m := hrhs_bounds m
        (le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hm_ge_K0)
      have hα_nonneg : 0 ≤ alphaSeq β φ K m := by
        rw [alphaSeq_def, ← neg_div_neg_eq]
        exact div_nonneg (by linarith [hNr_m.1]) (by linarith)
      have hα_le : alphaSeq β φ K m ≤ Cα := by
        rw [alphaSeq_def, ← neg_div_neg_eq, div_le_iff₀ (by linarith)]
        calc -(qParam β m - gammaParam β m * (m : ℝ) ^ (-1 + 2 * β))
            = gammaParam β m * (m : ℝ) ^ (-1 + 2 * β) - qParam β m := by ring
          _ ≤ Cγ * (m : ℝ) ^ (β - 1) := hNr_m.2
          _ = Cα * ((cφ * Cq / 4) * (m : ℝ) ^ (β - 1)) := by
              dsimp [Cα]; field_simp [hcφ.ne', hCq_pos.ne']
          _ ≤ Cα * (-⟪rSeq β φ K (m - 1), hVec φ 1 m⟫_ℝ) :=
              mul_le_mul_of_nonneg_left hinner1_lb hCα_pos.le
      have hh_norm : ‖hVec φ (alphaSeq β φ K m) m‖ ≤ (Cα * Mφ) / Real.sqrt (m : ℝ) := by
        have hsq : ‖hVec φ (alphaSeq β φ K m) m‖ ^ 2 ≤ ((Cα * Mφ) / Real.sqrt (m : ℝ)) ^ 2 := by
          rw [hVec_def, norm_sum_smul_stdBasis_sq, div_pow, Real.sq_sqrt hm_pos.le]
          calc ∑ k ∈ Finset.Icc 1 (m - 1),
                  ((alphaSeq β φ K m / (m : ℝ)) * φ ((k : ℝ) / (m : ℝ))) ^ 2
              ≤ ∑ _k ∈ Finset.Icc 1 (m - 1), (Cα * Mφ / (m : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk_mem := div_mem_Icc_of_mem_Icc hk hm2
                have hφ_le : φ ((k : ℝ) / (m : ℝ)) ≤ Mφ := by
                  have hmax : φ ((k : ℝ) / (m : ℝ)) ≤ φ x_max := isMaxOn_iff.mp hx_max _ hk_mem
                  dsimp [Mφ]; linarith
                refine pow_le_pow_left₀
                  (mul_nonneg (div_nonneg hα_nonneg hm_pos.le) (hφ_nonneg _ hk_mem)) ?_ 2
                calc (alphaSeq β φ K m / (m : ℝ)) * φ ((k : ℝ) / (m : ℝ))
                    ≤ (Cα / (m : ℝ)) * Mφ := mul_le_mul
                      (div_le_div_of_nonneg_right hα_le hm_pos.le)
                      hφ_le (hφ_nonneg _ hk_mem) (by positivity)
                  _ = Cα * Mφ / (m : ℝ) := by ring
            _ = ((m - 1 : ℕ) : ℝ) * (Cα * Mφ / (m : ℝ)) ^ 2 := by simp [Nat.card_Icc]
            _ ≤ (m : ℝ) * (Cα * Mφ / (m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right
                (by rw [cast_sub_one_real (by omega)]; linarith) (by positivity)
            _ = (Cα * Mφ) ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
        exact le_of_sq_le_sq (by positivity) hsq
      have hγr_norm : ‖gammaParam β m • rSeq β φ K (m - 1)‖ ≤ C'γ / Real.sqrt (m : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gammaParam_pos hβ₁ hm2), hrprev_norm]
        have hrp : (m : ℝ) ^ (-β) * (m : ℝ) ^ (-1 / 2 + β) = (Real.sqrt (m : ℝ))⁻¹ := by
          rw [← Real.rpow_add hm_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]
          congr 1; ring
        have hγm := hγ_ub m (le_trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hm_ge_K0)
        calc gammaParam β m * (m : ℝ) ^ (-1 / 2 + β)
            ≤ (C'γ * (m : ℝ) ^ (-β)) * (m : ℝ) ^ (-1 / 2 + β) := by gcongr
          _ = C'γ / Real.sqrt (m : ℝ) := by rw [mul_assoc, hrp, div_eq_mul_inv]
      have hsum_norm : ‖gammaParam β m • rSeq β φ K (m - 1) + hVec φ (alphaSeq β φ K m) m‖ ≤
          B / Real.sqrt (m : ℝ) := by
        calc _ ≤ ‖gammaParam β m • rSeq β φ K (m - 1)‖ + ‖hVec φ (alphaSeq β φ K m) m‖ :=
              norm_add_le _ _
          _ ≤ C'γ / Real.sqrt (m : ℝ) + (Cα * Mφ) / Real.sqrt (m : ℝ) :=
              add_le_add hγr_norm hh_norm
          _ = B / Real.sqrt (m : ℝ) := by dsimp [B]; ring
      have hsum_le_sqrt3 := hsum_norm.trans
        (hstep_bound m (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm_ge_K0))
      have hnorm_sq_le :
          ‖gammaParam β m • rSeq β φ K (m - 1) + hVec φ (alphaSeq β φ K m) m‖ ^ 2 ≤ 3 / 4 := by
        calc _ ≤ (Real.sqrt 3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le_sqrt3 2
          _ = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hξ_ge : 1 / 2 ≤ xiSeq β φ K m := by
        rw [xiSeq_def, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hξ_le : xiSeq β φ K m ≤ 1 := by
        have hsq0 : 0 ≤ ‖gammaParam β m • rSeq β φ K (m - 1) +
            hVec φ (alphaSeq β φ K m) m‖ ^ 2 := sq_nonneg _
        rw [xiSeq_def]
        exact Real.sqrt_le_one.mpr (by linarith)
      have hd_inner : ⟪rSeq β φ K (m - 1), dSeq β φ K m⟫_ℝ = qParam β m := by
        rw [dSeq_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hrprev_norm, hVec_smul, inner_smul_right, alphaSeq_def,
          div_mul_cancel₀ _ hinner1_neg.ne,
          components_of_r_gt β φ (by omega) (by omega) (by omega), mul_zero, add_zero,
          show ((m : ℝ) ^ (-1 / 2 + β)) ^ 2 = (m : ℝ) ^ (-1 + 2 * β) by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; ring_nf]
        ring
      have hd_norm : ‖dSeq β φ K m‖ = 1 := by
        have horth : ⟪gammaParam β m • rSeq β φ K (m - 1) + hVec φ (alphaSeq β φ K m) m,
            xiSeq β φ K m • stdBasis m⟫_ℝ = 0 := by
          rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_right,
            components_of_r_gt β φ (by omega) (by omega) (by omega),
            inner_hVec_stdBasis_of_ge φ _ le_rfl]
          simp
        have hsq : ‖dSeq β φ K m‖ ^ 2 = 1 ^ 2 := by
          rw [dSeq_def, norm_add_sq_real, horth, norm_smul, norm_stdBasis, Real.norm_eq_abs,
            mul_one, sq_abs, xiSeq_def, Real.sq_sqrt (by linarith)]
          ring
        exact eq_of_sq_eq_sq (norm_nonneg _) zero_le_one hsq
      have hr_norm : ‖rSeq β φ K m‖ = ((m + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) := by
        have hsq : ‖rSeq β φ K m‖ ^ 2 = (((m + 1 : ℕ) : ℝ) ^ (-1 / 2 + β)) ^ 2 := by
          rw [rSeq_step β φ (by omega) hm_ge_K, norm_sub_sq_real, inner_smul_right, norm_smul,
            Real.norm_eq_abs, hd_norm, mul_one, sq_abs, hrprev_norm, hd_inner,
            show ((m : ℝ) ^ (-1 / 2 + β)) ^ 2 = (m : ℝ) ^ (-1 + 2 * β) by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring,
            show (((m + 1 : ℕ) : ℝ) ^ (-1 / 2 + β)) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ (-1 + 2 * β) by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring,
            show (m : ℝ) ^ (-1 + 2 * β) - 2 * (qParam β m * qParam β m) + qParam β m ^ 2 =
              (m : ℝ) ^ (-1 + 2 * β) - qParam β m ^ 2 by ring,
            qParam_sq hβ₁ (by omega), sub_sub_cancel]
        exact eq_of_sq_eq_sq (norm_nonneg _)
          (Real.rpow_pos_of_pos (show (0 : ℝ) < (m + 1 : ℕ) by positivity) (-1 / 2 + β)).le hsq
      exact ⟨hα_nonneg, hα_le, hsum_norm, hsum_le_sqrt3, hξ_ge, hξ_le, hr_norm, hd_inner, hd_norm⟩
  refine ⟨Cα, hCα_pos, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, _, h3, h4, h5, h6⟩ := hind n hn
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨max K (Nat.ceil ((B / δ) ^ 2) + 2), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by
      have : 2 ≤ n := hK2.trans ((le_max_left _ _).trans hn); positivity
    have hB_le : B / Real.sqrt (n : ℝ) ≤ δ := by
      have h1 := Real.sqrt_le_sqrt (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn)).le
      rw [Real.sqrt_sq (by positivity)] at h1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have := (div_le_iff₀ hδ_pos).mp h1
      linarith
    obtain ⟨_, _, hsum_norm, _, hξ_ge, hξ_le, _⟩ := hind n ((le_max_left _ _).trans hn)
    have hsq_le : ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ^ 2 ≤ δ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hsum_norm.trans hB_le) 2
      have h2 : δ ^ 2 ≤ δ := by nlinarith [min_le_right (ε / 2) (1 / 2)]
      linarith
    have h1_sub : 1 - xiSeq β φ K n ≤ δ := by
      have hsq_xi : xiSeq β φ K n ^ 2 =
          1 - ‖gammaParam β n • rSeq β φ K (n - 1) + hVec φ (alphaSeq β φ K n) n‖ ^ 2 := by
        rw [xiSeq_def, Real.sq_sqrt (by linarith [min_le_right (ε / 2) (1 / 2)])]
      have hxi_prod : (1 - xiSeq β φ K n) * (1 + xiSeq β φ K n) = 1 - xiSeq β φ K n ^ 2 := by ring
      have hxi_ge1 : 1 ≤ 1 + xiSeq β φ K n := by linarith
      have hprod_le : 1 - xiSeq β φ K n ^ 2 ≤ δ := by linarith
      nlinarith [sub_nonneg.mpr hξ_le]
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith [min_le_left (ε / 2) (1 / 2)]

end Papers.arxiv_2307_07679

end
