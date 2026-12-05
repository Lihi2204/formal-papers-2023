module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.DiscreteTorus.HeatKernelBounds
public import Papers.arxiv_2311_14176.DifferenceDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Renewal Equation and Kernel Estimates for the Difference Process

Establishes the Duhamel integration-by-parts identity and half-line renewal equation relating the
perturbed difference-walk transition kernel $S_t$ to the defect-free double-rate walk kernel
$S_t^0$, derives one-dimensional cosine-kernel tensorization formulas for the renewal functions
$f$ and $g$, proves positivity, temporal antitonicity, and linear majorization
$f \le (d + 1/2) g$, and obtains the uniform exponential lower bound and multi-scale subcritical
resolvent upper bound for the renewal unknown $u(t) = S_t(0, 0) - S_t(e_0, 0)$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».diffKernel_neighbor_zero_eq`,
  `Papers.«arxiv-2311.14176».diffKernel_sub_diffFreeKernel_eq_intervalIntegral`,
  `Papers.«arxiv-2311.14176».isHalfLineRenewalSolution_renewalUnknownU`,
  `Papers.«arxiv-2311.14176».renewalUnknownU_eq_halfLineRenewalSeries`.
* `Papers.«arxiv-2311.14176».diffFreeKernel_zero_right_eq_prod`,
  `Papers.«arxiv-2311.14176».renewalSourceG_eq_torusDoubleSrw1D`,
  `Papers.«arxiv-2311.14176».renewalKernelF_one_eq`,
  `Papers.«arxiv-2311.14176».renewalKernelF_of_two_le_eq`,
  `Papers.«arxiv-2311.14176».renewalKernelF_eq_closed_form`.
* `Papers.«arxiv-2311.14176».exp_le_renewalSourceG`,
  `Papers.«arxiv-2311.14176».exp_le_renewalKernelF`,
  `Papers.«arxiv-2311.14176».antitoneOn_renewalSourceG`,
  `Papers.«arxiv-2311.14176».antitoneOn_renewalKernelF`,
  `Papers.«arxiv-2311.14176».renewalKernelF_le_mul_renewalSourceG`,
  `Papers.«arxiv-2311.14176».renewalKernelF_le_renewalMajorantG`.
* `Papers.«arxiv-2311.14176».exists_exp_min_mul_le_renewalUnknownU`,
  `Papers.«arxiv-2311.14176».renewalUnknownU_le_renewalMajorantU`,
  `Papers.«arxiv-2311.14176».integral_Ioi_renewalMajorantG_le`,
  `Papers.«arxiv-2311.14176».exists_integral_exp_mul_renewalMajorantG_le`,
  `Papers.«arxiv-2311.14176».exists_renewalMajorantU_le`.

## Source correspondence

* `main.tex` (`arXiv:2311.14176`), Sections 4.1–4.3:
  * Section 4.1 (`eq:ibp-final`, `eq:f`, `eq:renewal-equation`, `eq:infinite-series-repr-u`,
    `eq:tensorization`, `eq:g-decomposition`, `eq:f-decomposition-1D`, `eq:f-decomposition-2D`,
    Lemma 4.1 `lemma:f-g-positive`).
  * Section 4.2 (Lemma 4.2 `lemma:local-conv-lb`, `eq:u-g-lb`, `eq:claim-u-g-lb`).
  * Section 4.3 (Lemma 4.3 `lemma:final-local-conv`, `eq:final-lemma-ub`, `eq:integral-tilde-g`,
    `eq:integral-tilde-g2`, and Section 4.4 `eq:u-small-times`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators Matrix Topology

/-! ### 1. Symmetries, Duhamel Integration by Parts, and Half-Line Renewal Equation -/

private lemma diffFreeKernel_eq_heatKernelMatrix_two_mul (d N : ℕ) [NeZero N] (t : ℝ) :
    diffFreeKernel d N t = heatKernelMatrix (torusSrwRate d N) (2 * t) := by
  ext x y
  rw [diffFreeKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup,
    heatKernelMatrix_apply_eq_jumpSemigroup,
    show diffFreeRate d N = (2 : ℝ) • torusSrwRate d N by ext u v; simp [diffFreeRate_apply],
    jumpSemigroup_def, jumpSemigroup_def, jumpGeneratorCLM_smul, smul_smul, mul_comm]

private lemma diffFreeKernel_symm (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffFreeKernel d N t x y = diffFreeKernel d N t y x := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_symm]

private lemma diffKernel_symm (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffKernel d N t x y = diffKernel d N t y x := by
  rw [diffKernel_def]
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (heatKernelMatrix_isSymm (diffRate_symm d N) t) y) x

private lemma diffKernel_nonneg (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ZMod N) :
    0 ≤ diffKernel d N t x y := by
  rw [diffKernel_def]
  exact heatKernelMatrix_nonneg (hasNonnegOffDiag_diffRate d N) ht x y

private lemma diffKernel_le_one (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ZMod N) :
    diffKernel d N t x y ≤ 1 := by
  rw [diffKernel_def, ← sum_heatKernelMatrix_row (diffRate d N) t x]
  exact Finset.single_le_sum
    (fun z _ ↦ heatKernelMatrix_nonneg (hasNonnegOffDiag_diffRate d N) ht x z)
    (Finset.mem_univ y)

private lemma diffRate_neg (d N : ℕ) (z w : Fin d → ZMod N) :
    diffRate d N (-z) (-w) = diffRate d N z w := by
  rw [diffRate_def, diffRate_def]
  have hadj : (discreteTorusGraph d N).Adj 0 (-z) ↔ (discreteTorusGraph d N).Adj 0 z := by
    simpa using discreteTorusGraph_adj_neg d N 0 z
  have hneg : -w = - -z ↔ w = -z :=
    ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩
  have hsrw0 : torusSrwRate d N 0 (-w) = torusSrwRate d N 0 w := by
    simpa using torusSrwRate_neg d N 0 w
  simp only [neg_inj, neg_eq_zero, hadj, hneg, hsrw0, torusSrwRate_neg]

private lemma diffRate_comp_perm (d N : ℕ) (σ : Fin d ≃ Fin d) (z w : Fin d → ZMod N) :
    diffRate d N (z ∘ σ) (w ∘ σ) = diffRate d N z w := by
  let e : (Fin d → ZMod N) ≃ (Fin d → ZMod N) := (discreteTorusPermIso d N σ).toEquiv
  have heq : ∀ u v : Fin d → ZMod N, u ∘ σ = v ∘ σ ↔ u = v := fun u v ↦ e.injective.eq_iff
  have hz0 : z ∘ σ = 0 ↔ z = 0 := heq z 0
  have hw0 : w ∘ σ = 0 ↔ w = 0 := heq w 0
  have hadj : (discreteTorusGraph d N).Adj 0 (z ∘ σ) ↔ (discreteTorusGraph d N).Adj 0 z :=
    discreteTorusGraph_adj_comp_equiv σ 0 z
  have hneg : w ∘ σ = -(z ∘ σ) ↔ w = -z := heq w (-z)
  have h0comp : (0 : Fin d → ZMod N) ∘ σ = 0 := rfl
  have hsrw : ∀ u v : Fin d → ZMod N,
      torusSrwRate d N (u ∘ σ) (v ∘ σ) = torusSrwRate d N u v := fun u v ↦ by
    simp only [torusSrwRate_apply, discreteTorusGraph_adj_comp_equiv]
  have hsrw0 : torusSrwRate d N 0 (w ∘ σ) = torusSrwRate d N 0 w := by
    simpa [h0comp] using hsrw 0 w
  rw [diffRate_def, diffRate_def]
  simp only [heq z w, hz0, hw0, hadj, hneg, hsrw0, hsrw z w]

private lemma diffKernel_neg (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffKernel d N t (-x) (-y) = diffKernel d N t x y := by
  rw [diffKernel_def]
  exact heatKernelMatrix_equiv (diffRate d N) (discreteTorusNegIso d N).toEquiv
    (diffRate_neg d N) t x y

/-- Coordinate-permutation invariance of `diffKernel d N t`. -/
theorem diffKernel_comp_perm (d N : ℕ) [NeZero N] (σ : Fin d ≃ Fin d) (t : ℝ)
    (x y : Fin d → ZMod N) :
    diffKernel d N t (x ∘ σ) (y ∘ σ) = diffKernel d N t x y := by
  rw [diffKernel_def]
  exact heatKernelMatrix_equiv (diffRate d N) (discreteTorusPermIso d N σ).toEquiv
    (diffRate_comp_perm d N σ) t x y

/-- Lattice isotropy of `diffKernel` on origin neighbors: for `1 ≤ d` and `3 ≤ N`, every unit
neighbor `y` of `0` satisfies `diffKernel d N s y 0 = diffKernel d N s (torusUnitVec d N) 0`. -/
theorem diffKernel_neighbor_zero_eq {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) (s : ℝ)
    {y : Fin d → ZMod N} (hy : y ∈ (discreteTorusGraph d N).neighborFinset 0) :
    diffKernel d N s y 0 = diffKernel d N s (torusUnitVec d N) 0 := by
  have hd0 : 0 < d := by omega
  have hadj : (discreteTorusGraph d N).Adj y 0 := ((mem_neighborFinset _ 0 y).mp hy).symm
  obtain ⟨i, ε, hε, rfl⟩ :=
    (discreteTorusGraph_adj_zero_iff_of_two_le (by omega) y).mp hadj
  let σ : Fin d ≃ Fin d := Equiv.swap i ⟨0, hd0⟩
  have hcomp : (Pi.single ⟨0, hd0⟩ (1 : ZMod N) : Fin d → ZMod N) ∘ σ = Pi.single i 1 := by
    ext j
    simp only [Function.comp_apply, σ]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : Equiv.swap i ⟨0, hd0⟩ j ≠ ⟨0, hd0⟩ := fun h ↦
        hji ((Equiv.swap i ⟨0, hd0⟩).injective (h.trans (Equiv.swap_apply_left i ⟨0, hd0⟩).symm))
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji]
  have hunit : torusUnitVec d N = Pi.single ⟨0, hd0⟩ 1 := by
    rw [torusUnitVec_def, dite_eq_left hd0]
  rw [hunit]
  have h1 : diffKernel d N s (Pi.single i 1) 0 = diffKernel d N s (Pi.single ⟨0, hd0⟩ 1) 0 := by
    simpa [hcomp] using diffKernel_comp_perm d N σ s (Pi.single ⟨0, hd0⟩ 1) 0
  rcases hε with rfl | rfl
  · exact h1
  · have hneg0 : diffKernel d N s (-Pi.single i 1) 0 = diffKernel d N s (Pi.single i 1) 0 := by
      simpa using diffKernel_neg d N s (Pi.single i 1) 0
    rw [Pi.single_neg, hneg0, h1]

private lemma jumpGenerator_diffRate_eq (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    jumpGenerator (diffRate d N) ψ = diffGenerator d N ψ := by
  ext z
  rw [jumpGenerator_apply, diffGenerator_def, diffDefectOp_def]
  by_cases hz0 : z = 0
  · subst hz0
    rw [ite_eq_left rfl, diffFreeGenerator_apply]
    have hsum : ∑ w : Fin d → ZMod N, diffRate d N 0 w * (ψ w - ψ 0) =
        ∑ w : Fin d → ZMod N, torusSrwRate d N 0 w * (ψ w - ψ 0) :=
      Finset.sum_congr rfl fun w _ ↦ by
        by_cases hw : (0 : Fin d → ZMod N) = w
        · subst hw; simp
        · rw [diffRate_def, ite_eq_right hw, ite_eq_left rfl]
    rw [hsum, ← jumpGenerator_apply]; ring
  · rw [ite_eq_right hz0]
    by_cases hadj : (discreteTorusGraph d N).Adj 0 z
    · rw [ite_eq_left hadj]
      have hterm : ∀ w : Fin d → ZMod N,
          diffRate d N z w * (ψ w - ψ z) =
            diffFreeRate d N z w * (ψ w - ψ z) +
              (if w = 0 then -(1 / 2 : ℝ) * (ψ 0 - ψ z) else 0) +
              (if w = -z then (1 / 4 : ℝ) * (ψ (-z) - ψ z) else 0) := fun w ↦ by
        by_cases hzw : z = w
        · subst hzw
          simp only [diffRate_self, sub_self, mul_zero, ite_eq_right hz0, zero_add]
          by_cases hneg : z = -z
          · rw [ite_eq_left hneg, ← hneg, sub_self, mul_zero]
          · rw [ite_eq_right hneg]
        · rw [diffRate_def, ite_eq_right hzw, ite_eq_right hz0, ite_eq_left hadj,
            diffFreeRate_apply]
          by_cases hw0 : w = 0
          · subst hw0
            have hsrw : torusSrwRate d N z 0 = 1 / 2 := by
              rw [torusSrwRate_apply, ite_eq_left hadj.symm]
            by_cases hneg : (0 : Fin d → ZMod N) = -z
            · rw [hsrw, ← hneg]; split_ifs <;> ring
            · rw [hsrw]; split_ifs <;> ring
          · by_cases hneg : w = -z
            · rw [← hneg]; split_ifs <;> ring
            · split_ifs; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h0 := (jumpGenerator_apply (diffFreeRate d N) ψ z).symm.trans
        (congrFun (jumpGenerator_diffFreeRate d N ψ) z)
      rw [h0, Finset.sum_ite_eq' Finset.univ 0, Finset.sum_ite_eq' Finset.univ (-z)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · rw [ite_eq_right hadj, add_zero]
      have hsum : ∑ w : Fin d → ZMod N, diffRate d N z w * (ψ w - ψ z) =
          ∑ w : Fin d → ZMod N, diffFreeRate d N z w * (ψ w - ψ z) :=
        Finset.sum_congr rfl fun w _ ↦ by
          by_cases hzw : z = w
          · subst hzw; simp
          · rw [diffRate_def, ite_eq_right hzw, ite_eq_right hz0, ite_eq_right hadj,
              diffFreeRate_apply]
      rw [hsum, ← jumpGenerator_apply, jumpGenerator_diffFreeRate]

private lemma sum_mul_diffFreeGenerator_comm (d N : ℕ) [NeZero N]
    (ψ φ : (Fin d → ZMod N) → ℝ) :
    ∑ y : Fin d → ZMod N, ψ y * diffFreeGenerator d N φ y =
      ∑ y : Fin d → ZMod N, diffFreeGenerator d N ψ y * φ y := by
  have hNd : ((N : ℝ) ^ d)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have h1 := sum_mul_neg_jumpGenerator_torusSrwRate d N ψ φ
  have h2 := sum_mul_neg_jumpGenerator_torusSrwRate d N φ ψ
  have hrhs : (∑ x : Fin d → ZMod N,
        ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (ψ x - ψ y) * (φ x - φ y)) =
      ∑ x : Fin d → ZMod N,
        ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (φ x - φ y) * (ψ x - ψ y) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have heq : ∑ y : Fin d → ZMod N, ψ y * (-jumpGenerator (torusSrwRate d N) φ y) =
      ∑ y : Fin d → ZMod N, φ y * (-jumpGenerator (torusSrwRate d N) ψ y) :=
    mul_left_cancel₀ hNd (h1.trans (hrhs ▸ h2.symm))
  have hl : ∑ y : Fin d → ZMod N, ψ y * diffFreeGenerator d N φ y =
      -2 * ∑ y : Fin d → ZMod N, ψ y * (-jumpGenerator (torusSrwRate d N) φ y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [diffFreeGenerator_apply]; ring
  have hr : ∑ y : Fin d → ZMod N, diffFreeGenerator d N ψ y * φ y =
      -2 * ∑ y : Fin d → ZMod N, φ y * (-jumpGenerator (torusSrwRate d N) ψ y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [diffFreeGenerator_apply]; ring
  rw [hl, hr, heq]

private lemma sum_mul_diffDefectOp_eq (d N : ℕ) [NeZero N] (ψ φ : (Fin d → ZMod N) → ℝ)
    (hφ_even : ∀ y, φ (-y) = φ y) :
    ∑ y : Fin d → ZMod N, ψ y * diffDefectOp d N φ y =
      ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
        (1 / 2 : ℝ) * (φ 0 - φ y) * (ψ 0 - ψ y) := by
  let S := (discreteTorusGraph d N).neighborFinset 0
  have h0_notMem : (0 : Fin d → ZMod N) ∉ S := fun h ↦
    (discreteTorusGraph d N).loopless.irrefl 0 ((mem_neighborFinset _ 0 0).mp h)
  have hsub : insert (0 : Fin d → ZMod N) S ⊆ Finset.univ := Finset.subset_univ _
  have hzero_outside : ∀ y ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      y ∉ insert (0 : Fin d → ZMod N) S → ψ y * diffDefectOp d N φ y = 0 := fun y _ hy ↦ by
    simp only [Finset.mem_insert, S, mem_neighborFinset, not_or] at hy
    rw [diffDefectOp_def, ite_eq_right hy.1, ite_eq_right hy.2, mul_zero]
  rw [← Finset.sum_subset hsub hzero_outside, Finset.sum_insert h0_notMem]
  have h0_term : ψ 0 * diffDefectOp d N φ 0 =
      ∑ y ∈ S, (1 / 2 : ℝ) * (φ 0 - φ y) * ψ 0 := by
    rw [diffDefectOp_def, ite_eq_left rfl, diffFreeGenerator_apply,
      jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
    change ψ 0 * (-(1 / 2 : ℝ) * (2 * ((1 / 2 : ℝ) * ∑ y ∈ S, (φ y - φ 0)))) = _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hS_term : ∑ y ∈ S, ψ y * diffDefectOp d N φ y =
      ∑ y ∈ S, -(1 / 2 : ℝ) * (φ 0 - φ y) * ψ y :=
    Finset.sum_congr rfl fun y hy ↦ by
      have hy0 : y ≠ 0 := fun h ↦ h0_notMem (h ▸ hy)
      have hadj : (discreteTorusGraph d N).Adj 0 y := (mem_neighborFinset _ 0 y).mp hy
      rw [diffDefectOp_def, ite_eq_right hy0, ite_eq_left hadj, hφ_even y, sub_self, mul_zero,
        add_zero]
      ring
  rw [h0_term, hS_term, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma continuous_diffFreeKernel_entry (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) :
    Continuous (fun t : ℝ ↦ diffFreeKernel d N t x y) := by
  have heq : (fun t : ℝ ↦ diffFreeKernel d N t x y) =
      fun t ↦ jumpSemigroup (diffFreeRate d N) t (fun k ↦ if k = y then 1 else 0) x :=
    funext fun t ↦ by rw [diffFreeKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup]
  rw [heq]
  exact continuous_jumpSemigroup_eval _ _ x

private lemma continuous_diffKernel_entry (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) :
    Continuous (fun t : ℝ ↦ diffKernel d N t x y) := by
  have heq : (fun t : ℝ ↦ diffKernel d N t x y) =
      fun t ↦ jumpSemigroup (diffRate d N) t (fun k ↦ if k = y then 1 else 0) x :=
    funext fun t ↦ by rw [diffKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup]
  rw [heq]
  exact continuous_jumpSemigroup_eval _ _ x

private lemma continuous_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Duhamel integration-by-parts identity expressing
`diffKernel d N t x 0 - diffFreeKernel d N t x 0` as a convolution integral of
`diffKernel d N s 0 0 - diffKernel d N s (torusUnitVec d N) 0` against origin neighbor
differences of `diffFreeKernel`. -/
theorem diffKernel_sub_diffFreeKernel_eq_intervalIntegral {d N : ℕ} [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) {t : ℝ} (_ht : 0 ≤ t) (x : Fin d → ZMod N) :
    diffKernel d N t x 0 - diffFreeKernel d N t x 0 =
      ∫ s in (0 : ℝ)..t,
        (diffKernel d N s 0 0 - diffKernel d N s (torusUnitVec d N) 0) *
          ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
            (1 / 2 : ℝ) * (diffFreeKernel d N (t - s) x 0 - diffFreeKernel d N (t - s) x y) := by
  let Φ : ℝ → ℝ := fun s ↦
    ∑ y : Fin d → ZMod N, diffFreeKernel d N (t - s) x y * diffKernel d N s y 0
  let F : ℝ → ℝ := fun s ↦
    (diffKernel d N s 0 0 - diffKernel d N s (torusUnitVec d N) 0) *
      ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
        (1 / 2 : ℝ) * (diffFreeKernel d N (t - s) x 0 - diffFreeKernel d N (t - s) x y)
  have hΦ_t : Φ t = diffKernel d N t x 0 := by
    simp [Φ, diffFreeKernel_def, Matrix.one_apply]
  have hΦ_0 : Φ 0 = diffFreeKernel d N t x 0 := by
    simp [Φ, diffKernel_def, Matrix.one_apply]
  have hderiv : ∀ s : ℝ, HasDerivAt Φ (F s) s := fun s ↦ by
    let δ₀ : (Fin d → ZMod N) → ℝ := fun k ↦ if k = 0 then 1 else 0
    let δx : (Fin d → ZMod N) → ℝ := fun k ↦ if k = x then 1 else 0
    let ψ : (Fin d → ZMod N) → ℝ := fun w ↦ diffFreeKernel d N (t - s) x w
    let φ : (Fin d → ZMod N) → ℝ := fun w ↦ diffKernel d N s w 0
    have hd_sum : HasDerivAt Φ
        (∑ y : Fin d → ZMod N,
          (-diffFreeGenerator d N ψ y * φ y + ψ y * diffGenerator d N φ y)) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ ?_
      have hd1 : HasDerivAt (fun r ↦ diffFreeKernel d N (t - r) x y)
          (-diffFreeGenerator d N ψ y) s := by
        have hfn : (fun r ↦ diffFreeKernel d N (t - r) x y) =
            (fun u ↦ jumpSemigroup (diffFreeRate d N) u δx y) ∘ (fun r ↦ t - r) :=
          funext fun r ↦ by
            rw [Function.comp_apply, diffFreeKernel_symm, diffFreeKernel_def,
              heatKernelMatrix_apply_eq_jumpSemigroup]
        have harg : jumpSemigroup (diffFreeRate d N) (t - s) δx = ψ := funext fun w ↦ by
          rw [← heatKernelMatrix_apply_eq_jumpSemigroup, ← diffFreeKernel_def,
            diffFreeKernel_symm]
        have hc := HasDerivAt.comp s
          (hasDerivAt_jumpSemigroup (diffFreeRate d N) δx y (t - s))
          ((hasDerivAt_id' s).const_sub t)
        rw [hfn]
        refine hc.congr_deriv ?_
        rw [harg, jumpGenerator_diffFreeRate]; ring
      have hd2 : HasDerivAt (fun r ↦ diffKernel d N r y 0) (diffGenerator d N φ y) s := by
        have hfn : (fun r ↦ diffKernel d N r y 0) =
            fun r ↦ jumpSemigroup (diffRate d N) r δ₀ y :=
          funext fun r ↦ by rw [diffKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup]
        have harg : jumpSemigroup (diffRate d N) s δ₀ = φ := funext fun w ↦ by
          rw [← heatKernelMatrix_apply_eq_jumpSemigroup, ← diffKernel_def]
        rw [hfn]
        refine (hasDerivAt_jumpSemigroup (diffRate d N) δ₀ y s).congr_deriv ?_
        rw [harg, jumpGenerator_diffRate_eq]
      exact hd1.mul hd2
    refine hd_sum.congr_deriv ?_
    have hsplit : (∑ y : Fin d → ZMod N,
          (-diffFreeGenerator d N ψ y * φ y + ψ y * diffGenerator d N φ y)) =
        ∑ y : Fin d → ZMod N, ψ y * diffDefectOp d N φ y := by
      simp_rw [diffGenerator_def, mul_add, Finset.sum_add_distrib, neg_mul,
        Finset.sum_neg_distrib, ← sum_mul_diffFreeGenerator_comm d N ψ φ]
      ring
    have hφ_even : ∀ y : Fin d → ZMod N, φ (-y) = φ y := fun y ↦ by
      simpa [φ] using diffKernel_neg d N s y 0
    rw [hsplit, sum_mul_diffDefectOp_eq d N ψ φ hφ_even]
    dsimp only [F, ψ, φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [diffKernel_neighbor_zero_eq hd hN s hy]
    ring
  have hF_cont : Continuous F := by
    refine ((continuous_diffKernel_entry d N 0 0).sub
      (continuous_diffKernel_entry d N (torusUnitVec d N) 0)).mul ?_
    refine continuous_finset_sum _ _ fun y _ ↦ continuous_const.mul ?_
    exact ((continuous_diffFreeKernel_entry d N x 0).comp
        (continuous_const.sub continuous_id)).sub
      ((continuous_diffFreeKernel_entry d N x y).comp (continuous_const.sub continuous_id))
  rw [← hΦ_t, ← hΦ_0]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hF_cont.intervalIntegrable 0 t)).symm

/-- For `1 ≤ d` and `3 ≤ N`, `renewalUnknownU d N` solves the half-line renewal equation with
source `renewalSourceG d N` and kernel `renewalKernelF d N`. -/
theorem isHalfLineRenewalSolution_renewalUnknownU {d N : ℕ} [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) :
    IsHalfLineRenewalSolution (renewalSourceG d N) (renewalKernelF d N)
      (renewalUnknownU d N) := by
  rw [isHalfLineRenewalSolution_iff]
  intro t ht
  have hibp0 := diffKernel_sub_diffFreeKernel_eq_intervalIntegral hd hN ht 0
  have hibp_e := diffKernel_sub_diffFreeKernel_eq_intervalIntegral hd hN ht (torusUnitVec d N)
  let e₀ := torusUnitVec d N
  let h0 : ℝ → ℝ := fun s ↦ (diffKernel d N s 0 0 - diffKernel d N s e₀ 0) *
    ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
      (1 / 2 : ℝ) * (diffFreeKernel d N (t - s) 0 0 - diffFreeKernel d N (t - s) 0 y)
  let he : ℝ → ℝ := fun s ↦ (diffKernel d N s 0 0 - diffKernel d N s e₀ 0) *
    ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
      (1 / 2 : ℝ) * (diffFreeKernel d N (t - s) e₀ 0 - diffFreeKernel d N (t - s) e₀ y)
  have hh0_cont : Continuous h0 :=
    ((continuous_diffKernel_entry d N 0 0).sub (continuous_diffKernel_entry d N e₀ 0)).mul
      (continuous_finset_sum _ _ fun y _ ↦ continuous_const.mul
        (((continuous_diffFreeKernel_entry d N 0 0).comp (continuous_const.sub continuous_id)).sub
          ((continuous_diffFreeKernel_entry d N 0 y).comp (continuous_const.sub continuous_id))))
  have hhe_cont : Continuous he :=
    ((continuous_diffKernel_entry d N 0 0).sub (continuous_diffKernel_entry d N e₀ 0)).mul
      (continuous_finset_sum _ _ fun y _ ↦ continuous_const.mul
        (((continuous_diffFreeKernel_entry d N e₀ 0).comp
            (continuous_const.sub continuous_id)).sub
          ((continuous_diffFreeKernel_entry d N e₀ y).comp
            (continuous_const.sub continuous_id))))
  have hsub_int := intervalIntegral.integral_sub (μ := (volume : Measure ℝ))
    (hh0_cont.intervalIntegrable 0 t) (hhe_cont.intervalIntegrable 0 t)
  rw [← hibp0, ← hibp_e] at hsub_int
  have hnot_neg : ¬ t < 0 := not_lt.mpr ht
  rw [renewalUnknownU_def, renewalSourceG_def, ite_eq_right hnot_neg, ite_eq_right hnot_neg,
    halfLineConv_eq_intervalIntegral _ _ ht]
  have hcongr : (∫ s in (0 : ℝ)..t, renewalUnknownU d N s * renewalKernelF d N (t - s)) =
      ∫ s in (0 : ℝ)..t, (h0 s - he s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    have hs0 : ¬ s < 0 := not_lt.mpr hs.1
    have hts0 : ¬ t - s < 0 := not_lt.mpr (sub_nonneg.mpr hs.2)
    rw [renewalUnknownU_def, renewalKernelF_def, ite_eq_right hs0, ite_eq_right hts0]
    dsimp only [h0, he, e₀]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr]
  change diffKernel d N t 0 0 - diffKernel d N t e₀ 0 =
    diffFreeKernel d N t 0 0 - diffFreeKernel d N t e₀ 0 + ∫ s in (0 : ℝ)..t, (h0 s - he s)
  linarith [hsub_int]

/-- Uniform upper bound `renewalUnknownU d N t ≤ 1` for every `t : ℝ`. -/
theorem renewalUnknownU_le_one (d N : ℕ) [NeZero N] (t : ℝ) :
    renewalUnknownU d N t ≤ 1 := by
  rw [renewalUnknownU_def]
  split_ifs with ht
  · exact zero_le_one
  · have ht0 : 0 ≤ t := not_lt.mp ht
    linarith [diffKernel_le_one d N ht0 0 0, diffKernel_nonneg d N ht0 (torusUnitVec d N) 0]

/-- Uniform absolute bound `|renewalUnknownU d N t| ≤ 1` for every `t : ℝ`. -/
theorem abs_renewalUnknownU_le_one (d N : ℕ) [NeZero N] (t : ℝ) :
    |renewalUnknownU d N t| ≤ 1 := by
  rw [renewalUnknownU_def]
  split_ifs with ht
  · simp
  · have ht0 : 0 ≤ t := not_lt.mp ht
    rw [abs_le]
    exact ⟨by linarith [diffKernel_nonneg d N ht0 0 0,
        diffKernel_le_one d N ht0 (torusUnitVec d N) 0],
      by linarith [diffKernel_le_one d N ht0 0 0,
        diffKernel_nonneg d N ht0 (torusUnitVec d N) 0]⟩

private lemma measurable_renewalSourceG (d N : ℕ) [NeZero N] :
    Measurable (renewalSourceG d N) := by
  have heq : renewalSourceG d N = (Set.Ici (0 : ℝ)).indicator
      (fun t ↦ diffFreeKernel d N t 0 0 - diffFreeKernel d N t (torusUnitVec d N) 0) := by
    ext t; rw [renewalSourceG_def]
    by_cases ht : t < 0
    · rw [ite_eq_left ht, Set.indicator_of_notMem (not_le.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_mem (not_lt.mp ht)]
  rw [heq]
  exact ((continuous_diffFreeKernel_entry d N 0 0).sub
    (continuous_diffFreeKernel_entry d N (torusUnitVec d N) 0)).measurable.indicator
    measurableSet_Ici

private lemma measurable_renewalKernelF (d N : ℕ) [NeZero N] :
    Measurable (renewalKernelF d N) := by
  let e₀ := torusUnitVec d N
  have heq : renewalKernelF d N = (Set.Ici (0 : ℝ)).indicator
      (fun t ↦ ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
        (1 / 2 : ℝ) * (diffFreeKernel d N t 0 0 - diffFreeKernel d N t 0 y -
          diffFreeKernel d N t e₀ 0 + diffFreeKernel d N t e₀ y)) := by
    ext t; rw [renewalKernelF_def]
    by_cases ht : t < 0
    · rw [ite_eq_left ht, Set.indicator_of_notMem (not_le.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_mem (not_lt.mp ht)]
  rw [heq]
  refine (Continuous.measurable ?_).indicator measurableSet_Ici
  exact continuous_finset_sum _ _ fun y _ ↦ continuous_const.mul
    ((((continuous_diffFreeKernel_entry d N 0 0).sub
      (continuous_diffFreeKernel_entry d N 0 y)).sub
      (continuous_diffFreeKernel_entry d N e₀ 0)).add
      (continuous_diffFreeKernel_entry d N e₀ y))

private lemma measurable_renewalUnknownU (d N : ℕ) [NeZero N] :
    Measurable (renewalUnknownU d N) := by
  have heq : renewalUnknownU d N = (Set.Ici (0 : ℝ)).indicator
      (fun t ↦ diffKernel d N t 0 0 - diffKernel d N t (torusUnitVec d N) 0) := by
    ext t; rw [renewalUnknownU_def]
    by_cases ht : t < 0
    · rw [ite_eq_left ht, Set.indicator_of_notMem (not_le.mpr ht)]
    · rw [ite_eq_right ht, Set.indicator_of_mem (not_lt.mp ht)]
  rw [heq]
  exact ((continuous_diffKernel_entry d N 0 0).sub
    (continuous_diffKernel_entry d N (torusUnitVec d N) 0)).measurable.indicator measurableSet_Ici

private lemma measurable_renewalMajorantG (d N : ℕ) [NeZero N] :
    Measurable (renewalMajorantG d N) := by
  rw [funext (renewalMajorantG_def d N)]
  exact measurable_const.mul (measurable_renewalSourceG d N)

/-! ### 2. One-Dimensional Tensorization and Closed-Form Kernel Decompositions -/

/-- Coordinate tensorization of `diffFreeKernel d N t x 0` into the product of `torusDoubleSrw1D`
factors for `3 ≤ N`. -/
theorem diffFreeKernel_zero_right_eq_prod {d N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ)
    (x : Fin d → ZMod N) :
    diffFreeKernel d N t x 0 = ∏ i : Fin d, torusDoubleSrw1D N t (x i) := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul,
    heatKernelMatrix_torusSrwRate_two_mul_eq_prod hN]

private lemma diffFreeKernel_zero_zero_eq_pow {d N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ) :
    diffFreeKernel d N t 0 0 = torusDoubleSrw1D N t 0 ^ d := by
  rw [diffFreeKernel_zero_right_eq_prod hN]; simp [Finset.prod_const]

private lemma diffFreeKernel_single_zero_eq {d N : ℕ} [NeZero N] (_hd : 1 ≤ d) (hN : 3 ≤ N)
    (t : ℝ) (i : Fin d) (a : ZMod N) :
    diffFreeKernel d N t (Pi.single i a) 0 =
      torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t a := by
  rw [diffFreeKernel_zero_right_eq_prod hN,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Pi.single_eq_same, mul_comm]
  congr 1
  have hzero : ∀ j ∈ Finset.univ.erase i,
      torusDoubleSrw1D N t ((Pi.single i a : Fin d → ZMod N) j) = torusDoubleSrw1D N t 0 :=
    fun j hj ↦ by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl hzero, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma diffFreeKernel_add_single_zero_eq {d N : ℕ} [NeZero N] (_hd : 2 ≤ d) (hN : 3 ≤ N)
    (t : ℝ) {i j : Fin d} (hij : i ≠ j) (a b : ZMod N) :
    diffFreeKernel d N t (Pi.single i a + Pi.single j b) 0 =
      torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t a * torusDoubleSrw1D N t b := by
  rw [diffFreeKernel_zero_right_eq_prod hN,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    add_zero, zero_add]
  have hzero : ∀ k ∈ (Finset.univ.erase i).erase j,
      torusDoubleSrw1D N t ((Pi.single i a : Fin d → ZMod N) k +
        (Pi.single j b : Fin d → ZMod N) k) = torusDoubleSrw1D N t 0 :=
    fun k hk ↦ by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
        torusDoubleSrw1D N t ((Pi.single i a : Fin d → ZMod N) k +
          (Pi.single j b : Fin d → ZMod N) k)) =
      torusDoubleSrw1D N t 0 ^ (d - 2) := by
    rw [Finset.prod_congr rfl hzero, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      show d - 1 - 1 = d - 2 by omega]
  rw [hrest]; ring

/-- Factorization of `renewalSourceG d N t` into one-dimensional `torusDoubleSrw1D` factors for
`1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem renewalSourceG_eq_torusDoubleSrw1D {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    renewalSourceG d N t =
      torusDoubleSrw1D N t 0 ^ (d - 1) *
        (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) := by
  have hd0 : 0 < d := by omega
  rw [renewalSourceG_def, ite_eq_right (not_lt.mpr ht), torusUnitVec_def, dite_eq_left hd0,
    diffFreeKernel_zero_zero_eq_pow hN, diffFreeKernel_single_zero_eq hd hN]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hd, pow_succ]
  ring

/-- Exact proportionality between the torus random-walk Dirichlet dissipation along the relative
heat-kernel density and `renewalSourceG d N t` for `1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem torusDirichletForm_heatKernelMatrix_eq_mul_renewalSourceG {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      (d : ℝ) * (N : ℝ) ^ d * renewalSourceG d N t := by
  rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub hN,
    renewalSourceG_eq_torusDoubleSrw1D hd hN ht]
  ring

private lemma renewalKernelF_eq_sum_coord_bool {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    renewalKernelF d N t =
      ((3 / 2 : ℝ) * torusDoubleSrw1D N t 0 ^ d -
          2 * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 +
          (1 / 2 : ℝ) * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 2) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
          (torusDoubleSrw1D N t 0 ^ d -
            2 * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 +
            diffFreeKernel d N t
              (Pi.single ⟨0, by omega⟩ 1 - Pi.single i (1 : ZMod N)) 0) := by
  have hd0 : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hd0⟩
  let e₀ : Fin d → ZMod N := Pi.single i₀ 1
  have he₀ : torusUnitVec d N = e₀ := by rw [torusUnitVec_def, dite_eq_left hd0]
  rw [renewalKernelF_def, ite_eq_right (not_lt.mpr ht), he₀]
  let eqv : Fin d × Bool ≃ (discreteTorusGraph d N).neighborFinset 0 :=
    (discreteTorusNeighborEquiv hN 0).trans
      (Equiv.subtypeEquivRight fun _ ↦
        (mem_neighborSet _ _ _).trans (mem_neighborFinset _ _ _).symm)
  let term : (Fin d → ZMod N) → ℝ := fun y ↦
    (1 / 2 : ℝ) * (diffFreeKernel d N t 0 0 - diffFreeKernel d N t 0 y -
      diffFreeKernel d N t e₀ 0 + diffFreeKernel d N t e₀ y)
  have hbij : ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0, term y =
      ∑ i : Fin d, ∑ b : Bool,
        term (Pi.single i (if b then (1 : ZMod N) else -1)) := by
    have hattach : ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0, term y =
        ∑ y : (discreteTorusGraph d N).neighborFinset 0, term y.1 := by
      rw [← Finset.sum_coe_sort ((discreteTorusGraph d N).neighborFinset 0)]
    rw [hattach, ← Fintype.sum_equiv eqv
      (fun p ↦ term (Pi.single p.1 (if p.2 then (1 : ZMod N) else -1)))
      (fun y ↦ term y.1) fun ⟨i, b⟩ ↦ by
        have hupd : Function.update (0 : Fin d → ZMod N) i
            ((0 : Fin d → ZMod N) i + if b then 1 else -1) =
            Pi.single i (if b then (1 : ZMod N) else -1) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        have hcoe : ((eqv ⟨i, b⟩ : (discreteTorusGraph d N).neighborFinset 0) :
              Fin d → ZMod N) =
            Pi.single i (if b then (1 : ZMod N) else -1) := by
          change ((discreteTorusNeighborEquiv hN 0 (i, b) :
              (discreteTorusGraph d N).neighborSet 0) : Fin d → ZMod N) = _
          rw [discreteTorusNeighborEquiv_apply, hupd]
        rw [hcoe]]
    exact Fintype.sum_prod_type _
  change ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0, term y = _
  rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsub_tr : ∀ x y : Fin d → ZMod N,
      diffFreeKernel d N t x y = diffFreeKernel d N t (x - y) 0 := fun x y ↦ by
    rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_eq_sub_zero]
  have hi₀ : (∑ b : Bool, term (Pi.single i₀ (if b then (1 : ZMod N) else -1))) =
      (3 / 2 : ℝ) * torusDoubleSrw1D N t 0 ^ d -
        2 * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 2 := by
    rw [Fintype.sum_bool]
    simp only [term, ↓reduceIte, Bool.false_eq_true]
    have h0_pos : diffFreeKernel d N t 0 e₀ =
        torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 := by
      rw [diffFreeKernel_symm, diffFreeKernel_single_zero_eq hd hN]
    have h0_neg : diffFreeKernel d N t 0 (Pi.single i₀ (-1)) =
        torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 := by
      rw [diffFreeKernel_symm, diffFreeKernel_single_zero_eq hd hN, torusDoubleSrw1D_neg]
    have he_pos : diffFreeKernel d N t e₀ e₀ = torusDoubleSrw1D N t 0 ^ d := by
      rw [hsub_tr, sub_self, diffFreeKernel_zero_zero_eq_pow hN]
    have he_neg : diffFreeKernel d N t e₀ (Pi.single i₀ (-1)) =
        torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 2 := by
      have h2 : e₀ - Pi.single i₀ (-1 : ZMod N) = Pi.single i₀ 2 := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [e₀, sub_neg_eq_add, one_add_one_eq_two]
        · simp [e₀, hj]
      rw [hsub_tr, h2, diffFreeKernel_single_zero_eq hd hN]
    rw [diffFreeKernel_zero_zero_eq_pow hN, h0_pos, h0_neg, he_pos, he_neg,
      diffFreeKernel_single_zero_eq hd hN]
    ring
  rw [hi₀]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hii₀ : i ≠ i₀ := Finset.ne_of_mem_erase hi
  rw [Fintype.sum_bool]
  simp only [term, ↓reduceIte, Bool.false_eq_true]
  have h0_pos : diffFreeKernel d N t 0 (Pi.single i 1) =
      torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 := by
    rw [diffFreeKernel_symm, diffFreeKernel_single_zero_eq hd hN]
  have h0_neg : diffFreeKernel d N t 0 (Pi.single i (-1)) =
      torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 := by
    rw [diffFreeKernel_symm, diffFreeKernel_single_zero_eq hd hN, torusDoubleSrw1D_neg]
  have he_eq : diffFreeKernel d N t e₀ (Pi.single i (-1)) =
      diffFreeKernel d N t (e₀ - Pi.single i 1) 0 := by
    have hpos : e₀ - Pi.single i (1 : ZMod N) = e₀ + Pi.single i (-1) := by
      rw [sub_eq_add_neg, Pi.single_neg]
    have hneg : e₀ - Pi.single i (-1 : ZMod N) = e₀ + Pi.single i 1 := by
      rw [sub_eq_add_neg, Pi.single_neg, neg_neg]
    have hd2 : 2 ≤ d := by omega
    rw [hsub_tr, hpos, hneg, diffFreeKernel_add_single_zero_eq hd2 hN t hii₀.symm,
      diffFreeKernel_add_single_zero_eq hd2 hN t hii₀.symm, torusDoubleSrw1D_neg]
  rw [diffFreeKernel_zero_zero_eq_pow hN, h0_pos, h0_neg, hsub_tr e₀ (Pi.single i 1), he_eq,
    diffFreeKernel_single_zero_eq hd hN]
  ring

/-- One-dimensional closed form of `renewalKernelF 1 N t` in terms of `torusDoubleSrw1D` for
`3 ≤ N` and `0 ≤ t`. -/
theorem renewalKernelF_one_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    renewalKernelF 1 N t =
      (3 / 2 : ℝ) * torusDoubleSrw1D N t 0 - 2 * torusDoubleSrw1D N t 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N t 2 := by
  have h := renewalKernelF_eq_sum_coord_bool (d := 1) le_rfl hN ht
  have hemp : (Finset.univ : Finset (Fin 1)).erase ⟨0, zero_lt_one⟩ = ∅ := by
    ext i; fin_cases i; simp
  rw [h, hemp, Finset.sum_empty, add_zero, pow_one, Nat.sub_self, pow_zero]
  ring

/-- Higher-dimensional decomposition of `renewalKernelF d N t` (`2 ≤ d`, `3 ≤ N`, `0 ≤ t`) into
one-dimensional `torusDoubleSrw1D` factors. -/
theorem renewalKernelF_of_two_le_eq {d N : ℕ} [NeZero N] (hd : 2 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    renewalKernelF d N t =
      torusDoubleSrw1D N t 0 ^ (d - 2) *
        ((d : ℝ) * (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) ^ 2 +
          (1 / 2 : ℝ) * (torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
            torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2)) := by
  have hd1 : 1 ≤ d := by omega
  let i₀ : Fin d := ⟨0, by omega⟩
  rw [renewalKernelF_eq_sum_coord_bool hd1 hN ht]
  have herase : ∀ i ∈ Finset.univ.erase i₀,
      diffFreeKernel d N t (Pi.single i₀ 1 - Pi.single i (1 : ZMod N)) 0 =
        torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 1 ^ 2 := fun i hi ↦ by
    have hii₀ : i₀ ≠ i := (Finset.ne_of_mem_erase hi).symm
    rw [sub_eq_add_neg, ← Pi.single_neg, diffFreeKernel_add_single_zero_eq hd hN t hii₀,
      torusDoubleSrw1D_neg]
    ring
  have hsum : (∑ i ∈ Finset.univ.erase i₀,
        (torusDoubleSrw1D N t 0 ^ d -
          2 * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 +
          diffFreeKernel d N t (Pi.single i₀ 1 - Pi.single i (1 : ZMod N)) 0)) =
      ((d : ℝ) - 1) * (torusDoubleSrw1D N t 0 ^ d -
        2 * torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 +
        torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 1 ^ 2) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [herase i hi], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
  have hp_d : torusDoubleSrw1D N t 0 ^ d =
      torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 0 ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hp_d1 : torusDoubleSrw1D N t 0 ^ (d - 1) =
      torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 0 := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  rw [hsum, hp_d, hp_d1]
  ring

/-- Four-point `diffFreeKernel` closed form of `renewalKernelF d N t` for `2 ≤ d`, `3 ≤ N`, and
`0 ≤ t` using the orthogonal coordinate unit vectors `e_0` and `e_1`. -/
theorem renewalKernelF_eq_closed_form {d N : ℕ} [NeZero N] (hd : 2 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    renewalKernelF d N t =
      ((d : ℝ) + 1 / 2) * diffFreeKernel d N t 0 0 -
        2 * (d : ℝ) * diffFreeKernel d N t (Pi.single ⟨0, by omega⟩ 1) 0 +
        ((d : ℝ) - 1) *
          diffFreeKernel d N t (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, hd⟩ 1) 0 +
        (1 / 2 : ℝ) * diffFreeKernel d N t (2 * Pi.single ⟨0, by omega⟩ 1) 0 := by
  have hd1 : 1 ≤ d := by omega
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, hd⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h2single : (2 : Fin d → ZMod N) * Pi.single i₀ 1 = Pi.single i₀ 2 := by
    ext j; by_cases hj : j = i₀ <;> simp [hj]
  have hp_d : torusDoubleSrw1D N t 0 ^ d =
      torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 0 ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hp_d1 : torusDoubleSrw1D N t 0 ^ (d - 1) =
      torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 0 := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  rw [renewalKernelF_of_two_le_eq hd hN ht, diffFreeKernel_zero_zero_eq_pow hN,
    diffFreeKernel_single_zero_eq hd1 hN t i₀ 1,
    diffFreeKernel_add_single_zero_eq hd hN t hi₀₁ 1 1, h2single,
    diffFreeKernel_single_zero_eq hd1 hN t i₀ 2, hp_d, hp_d1]
  ring

/-! ### 3. Positivity, Temporal Antitonicity, Majorization, and Renewal Series -/

/-- Uniform-in-`N` exponential lower bound `exp(-4 * d * t) ≤ renewalSourceG d N t` for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ t`. -/
theorem exp_le_renewalSourceG {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * (d : ℝ) * t) ≤ renewalSourceG d N t := by
  rw [renewalSourceG_eq_torusDoubleSrw1D hd hN ht]
  have h1 := pow_le_pow_left₀ (Real.exp_nonneg _)
    (exp_neg_four_mul_le_torusDoubleSrw1D_zero (N := N) ht) (d - 1)
  have h2 := exp_neg_four_mul_le_torusDoubleSrw1D_zero_sub_one (N := N) (by omega) ht
  calc
    Real.exp (-4 * (d : ℝ) * t)
      = Real.exp (-4 * t) ^ (d - 1) * Real.exp (-4 * t) := by
          rw [← pow_succ, Nat.sub_add_cancel hd, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ torusDoubleSrw1D N t 0 ^ (d - 1) *
          (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) :=
          mul_le_mul h1 h2 (Real.exp_nonneg _) (pow_nonneg (torusDoubleSrw1D_zero_pos t).le _)

/-- Strict positivity of `renewalSourceG d N t` for `1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem renewalSourceG_pos {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) : 0 < renewalSourceG d N t :=
  (Real.exp_pos _).trans_le (exp_le_renewalSourceG hd hN ht)

/-- Pointwise nonnegativity of `renewalSourceG d N t` for `1 ≤ d`, `3 ≤ N`, and all `t : ℝ`. -/
theorem renewalSourceG_nonneg {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) (t : ℝ) :
    0 ≤ renewalSourceG d N t := by
  by_cases ht : t < 0
  · rw [renewalSourceG_def, ite_eq_left ht]
  · exact (renewalSourceG_pos hd hN (not_lt.mp ht)).le

/-- Uniform-in-`N` exponential lower bound `(1 / 2) * exp(-4 * d * t) ≤ renewalKernelF d N t` for
`1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem exp_le_renewalKernelF {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ) * t) ≤ renewalKernelF d N t := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [renewalKernelF_one_eq hN ht, Nat.cast_one, mul_one]
    linarith [le_torusDoubleSrw1D_second_diff hN ht, Real.exp_pos (-4 * t)]
  · have hd2' : 2 ≤ d := hd2
    rw [renewalKernelF_of_two_le_eq hd2' hN ht]
    have hp := pow_le_pow_left₀ (Real.exp_nonneg _)
      (exp_neg_four_mul_le_torusDoubleSrw1D_zero (N := N) ht) (d - 2)
    have hq := exp_neg_eight_mul_le_torusDoubleSrw1D_quad_diff hN ht
    have hinner : (1 / 2 : ℝ) * Real.exp (-8 * t) ≤
        (d : ℝ) * (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) ^ 2 +
          (1 / 2 : ℝ) * (torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
            torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2) := by
      have hsq : 0 ≤ (d : ℝ) * (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) ^ 2 := by
        positivity
      linarith
    calc
      (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ) * t)
        = Real.exp (-4 * t) ^ (d - 2) * ((1 / 2 : ℝ) * Real.exp (-8 * t)) := by
            rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, Nat.cast_sub hd2']
            congr 2; ring
      _ ≤ _ := mul_le_mul hp hinner (by positivity)
          (pow_nonneg (torusDoubleSrw1D_zero_pos t).le _)

/-- Strict positivity of `renewalKernelF d N t` for `1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem renewalKernelF_pos {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) : 0 < renewalKernelF d N t :=
  (mul_pos (by norm_num) (Real.exp_pos _)).trans_le (exp_le_renewalKernelF hd hN ht)

/-- Pointwise nonnegativity of `renewalKernelF d N t` for `1 ≤ d`, `3 ≤ N`, and all `t : ℝ`. -/
theorem renewalKernelF_nonneg {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) (t : ℝ) :
    0 ≤ renewalKernelF d N t := by
  by_cases ht : t < 0
  · rw [renewalKernelF_def, ite_eq_left ht]
  · exact (renewalKernelF_pos hd hN (not_lt.mp ht)).le

/-- `renewalSourceG d N` is antitone on `Set.Ici 0` for `1 ≤ d` and `3 ≤ N`. -/
theorem antitoneOn_renewalSourceG {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) :
    AntitoneOn (renewalSourceG d N) (Set.Ici 0) := by
  intro s hs t ht hst
  rw [renewalSourceG_eq_torusDoubleSrw1D hd hN hs, renewalSourceG_eq_torusDoubleSrw1D hd hN ht]
  exact mul_le_mul
    (pow_le_pow_left₀ (torusDoubleSrw1D_zero_pos t).le (antitone_torusDoubleSrw1D_zero N hst) _)
    (antitone_torusDoubleSrw1D_zero_sub_one (N := N) (by omega) hst)
    (sub_nonneg.mpr (torusDoubleSrw1D_one_lt_zero (N := N) (by omega) t).le)
    (pow_nonneg (torusDoubleSrw1D_zero_pos s).le _)

/-- `renewalKernelF d N` is antitone on `Set.Ici 0` for `1 ≤ d` and `3 ≤ N`. -/
theorem antitoneOn_renewalKernelF {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) :
    AntitoneOn (renewalKernelF d N) (Set.Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [renewalKernelF_one_eq hN hs, renewalKernelF_one_eq hN ht]
    exact antitone_torusDoubleSrw1D_second_diff hN hst
  · have hd2' : 2 ≤ d := hd2
    rw [renewalKernelF_of_two_le_eq hd2' hN hs, renewalKernelF_of_two_le_eq hd2' hN ht]
    have hpow := pow_le_pow_left₀ (torusDoubleSrw1D_zero_pos t).le
      (antitone_torusDoubleSrw1D_zero N hst) (d - 2)
    have hsq := pow_le_pow_left₀
      (sub_nonneg.mpr (torusDoubleSrw1D_one_lt_zero (N := N) (by omega) t).le)
      (antitone_torusDoubleSrw1D_zero_sub_one (N := N) (by omega) hst) 2
    have hquad := antitone_torusDoubleSrw1D_quad_diff hN hst
    have hquad_nn : 0 ≤ torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
        torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2 :=
      (Real.exp_nonneg _).trans (exp_neg_eight_mul_le_torusDoubleSrw1D_quad_diff hN ht)
    have hsq_nn : 0 ≤ (d : ℝ) * (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) ^ 2 := by
      positivity
    refine mul_le_mul hpow ?_ (by linarith) (pow_nonneg (torusDoubleSrw1D_zero_pos s).le _)
    linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) d)]

/-- Pointwise linear majorization `renewalKernelF d N t ≤ (d + 1 / 2) * renewalSourceG d N t` for
`1 ≤ d`, `3 ≤ N`, and every `t : ℝ`. -/
theorem renewalKernelF_le_mul_renewalSourceG {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (t : ℝ) :
    renewalKernelF d N t ≤ ((d : ℝ) + 1 / 2) * renewalSourceG d N t := by
  by_cases ht : t < 0
  · rw [renewalKernelF_def, renewalSourceG_def, ite_eq_left ht, ite_eq_left ht, mul_zero]
  · replace ht : 0 ≤ t := not_lt.mp ht
    have hp0 : 0 ≤ torusDoubleSrw1D N t 0 := (torusDoubleSrw1D_zero_pos t).le
    have hp1 : 0 ≤ torusDoubleSrw1D N t 1 := torusDoubleSrw1D_nonneg hN ht 1
    have hp10 : torusDoubleSrw1D N t 1 ≤ torusDoubleSrw1D N t 0 :=
      (torusDoubleSrw1D_one_lt_zero (N := N) (by omega) t).le
    have hp21 : torusDoubleSrw1D N t 2 ≤ torusDoubleSrw1D N t 1 :=
      torusDoubleSrw1D_two_le_one hN ht
    rcases eq_or_lt_of_le hd with rfl | hd2
    · rw [renewalKernelF_one_eq hN ht, renewalSourceG_eq_torusDoubleSrw1D le_rfl hN ht]
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      linarith
    · have hd2' : 2 ≤ d := hd2
      have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd2'
      rw [renewalKernelF_of_two_le_eq hd2' hN ht, renewalSourceG_eq_torusDoubleSrw1D hd hN ht]
      have hp_d1 : torusDoubleSrw1D N t 0 ^ (d - 1) =
          torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 0 := by
        rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
      rw [hp_d1, show ((d : ℝ) + 1 / 2) *
          (torusDoubleSrw1D N t 0 ^ (d - 2) * torusDoubleSrw1D N t 0 *
            (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1)) =
          torusDoubleSrw1D N t 0 ^ (d - 2) *
            (((d : ℝ) + 1 / 2) * torusDoubleSrw1D N t 0 *
              (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
      let p0 := torusDoubleSrw1D N t 0
      let p1 := torusDoubleSrw1D N t 1
      let p2 := torusDoubleSrw1D N t 2
      have hid : ((d : ℝ) + 1 / 2) * p0 * (p0 - p1) -
          ((d : ℝ) * (p0 - p1) ^ 2 + (1 / 2 : ℝ) * (p0 ^ 2 - 2 * p1 ^ 2 + p0 * p2)) =
          ((d : ℝ) - 1) * p1 * (p0 - p1) + (1 / 2 : ℝ) * p0 * (p1 - p2) := by ring
      have hterm1 : 0 ≤ ((d : ℝ) - 1) * p1 * (p0 - p1) :=
        mul_nonneg (mul_nonneg (by linarith) hp1) (sub_nonneg.mpr hp10)
      have hterm2 : 0 ≤ (1 / 2 : ℝ) * p0 * (p1 - p2) :=
        mul_nonneg (mul_nonneg (by norm_num) hp0) (sub_nonneg.mpr hp21)
      linarith

/-- Pointwise bound `renewalKernelF d N t ≤ renewalMajorantG d N t` for `1 ≤ d` and `3 ≤ N`. -/
theorem renewalKernelF_le_renewalMajorantG {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (t : ℝ) :
    renewalKernelF d N t ≤ renewalMajorantG d N t := by
  rw [renewalMajorantG_def]
  exact renewalKernelF_le_mul_renewalSourceG hd hN t

/-- Exact Neumann renewal-series representation of `renewalUnknownU d N t` for `1 ≤ d`, `3 ≤ N`,
and `0 ≤ t`. -/
theorem renewalUnknownU_eq_halfLineRenewalSeries {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    renewalUnknownU d N t =
      halfLineRenewalSeries (renewalSourceG d N) (renewalKernelF d N) t := by
  refine (isHalfLineRenewalSolution_renewalUnknownU hd hN).eq_halfLineRenewalSeries
    (measurable_renewalSourceG d N) (measurable_renewalKernelF d N)
    (fun x _ ↦ renewalSourceG_nonneg hd hN x) (fun x _ ↦ renewalKernelF_nonneg hd hN x)
    (fun _ _ ↦ ⟨renewalSourceG d N 0, fun x hx ↦
      antitoneOn_renewalSourceG hd hN (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.1 hx.1⟩)
    (fun _ _ ↦ ⟨renewalKernelF d N 0, fun x hx ↦
      antitoneOn_renewalKernelF hd hN (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.1 hx.1⟩)
    (measurable_renewalUnknownU d N)
    (fun _ _ ↦ ⟨1, fun x _ ↦ abs_renewalUnknownU_le_one d N x⟩) t ht

/-! ### 4. Uniform Exponential Renewal Lower Bound -/

/-- Pointwise exponential lower bound
`exp(s * renewalKernelF d N s) * renewalSourceG d N t ≤ renewalUnknownU d N t` for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ s ≤ t`. -/
theorem exp_mul_le_renewalUnknownU {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (s * renewalKernelF d N s) * renewalSourceG d N t ≤ renewalUnknownU d N t := by
  rw [renewalUnknownU_eq_halfLineRenewalSeries hd hN (hs.trans hst)]
  exact exp_mul_le_halfLineRenewalSeries (measurable_renewalSourceG d N)
    (measurable_renewalKernelF d N) (fun x _ ↦ renewalSourceG_nonneg hd hN x)
    (fun x _ ↦ renewalKernelF_nonneg hd hN x) (antitoneOn_renewalSourceG hd hN)
    (antitoneOn_renewalKernelF hd hN) hs hst

/-- Uniform-in-`N` strict exponential improvement `exp(c * min 1 t) * g(t) ≤ u(t)` for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ t`, with `c ∈ (0, 1)` depending only on `d`. -/
theorem exists_exp_min_mul_le_renewalUnknownU {d : ℕ} (hd : 1 ≤ d) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      Real.exp (c * min 1 t) * renewalSourceG d N t ≤ renewalUnknownU d N t := by
  let c : ℝ := (1 / 2 : ℝ) * Real.exp (-4 * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp (-4 * (d : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [c]; positivity, by dsimp [c]; linarith⟩
  refine ⟨c, hc_mem, fun {N} _ hN {t} ht ↦ ?_⟩
  let s : ℝ := min 1 t
  have hs0 : 0 ≤ s := le_min zero_le_one ht
  have hst : s ≤ t := min_le_right 1 t
  have hs1 : s ≤ 1 := min_le_left 1 t
  have hc_le_f1 : c ≤ renewalKernelF d N 1 := by
    simpa [c] using exp_le_renewalKernelF hd hN (t := 1) zero_le_one
  have hf1_le_fs : renewalKernelF d N 1 ≤ renewalKernelF d N s :=
    antitoneOn_renewalKernelF hd hN hs0 zero_le_one hs1
  have hcs : c * s ≤ s * renewalKernelF d N s := by
    rw [mul_comm c s]
    exact mul_le_mul_of_nonneg_left (hc_le_f1.trans hf1_le_fs) hs0
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcs)
    (renewalSourceG_nonneg hd hN t)).trans (exp_mul_le_renewalUnknownU hd hN hs0 hst)

/-! ### 5. Resolvent Comparison and Multi-Scale Subcritical Upper Bound -/

/-- Monotone comparison `renewalUnknownU d N t ≤ renewalMajorantU d N t` for `1 ≤ d`, `3 ≤ N`,
and `0 ≤ t`. -/
theorem renewalUnknownU_le_renewalMajorantU {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    renewalUnknownU d N t ≤ renewalMajorantU d N t := by
  rw [renewalUnknownU_eq_halfLineRenewalSeries hd hN ht, renewalMajorantU_def]
  have hd1 : 1 ≤ (d : ℝ) + 1 / 2 := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  refine halfLineRenewalSeries_le_halfLineResolvent
    (measurable_renewalSourceG d N) (measurable_renewalKernelF d N)
    (measurable_renewalMajorantG d N)
    (fun x _ ↦ renewalSourceG_nonneg hd hN x)
    (fun x _ ↦ renewalKernelF_nonneg hd hN x)
    (fun x _ ↦ by
      rw [renewalMajorantG_def]
      nlinarith [renewalSourceG_nonneg hd hN x])
    (fun x _ ↦ renewalKernelF_le_renewalMajorantG hd hN x)
    (fun _ _ ↦ ⟨renewalMajorantG d N 0, fun x hx ↦ by
      rw [renewalMajorantG_def, renewalMajorantG_def]
      exact mul_le_mul_of_nonneg_left
        (antitoneOn_renewalSourceG hd hN (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.1 hx.1)
        (by positivity)⟩) ht

private lemma renewalMajorantG_nonneg {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) (t : ℝ) :
    0 ≤ renewalMajorantG d N t := by
  rw [renewalMajorantG_def]
  exact mul_nonneg (by positivity) (renewalSourceG_nonneg hd hN t)

private lemma renewalMajorantG_eq_mul_dirichletForm {d N : ℕ} [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    renewalMajorantG d N t =
      (((d : ℝ) + 1 / 2) / (2 * (d : ℝ) * (N : ℝ) ^ d)) *
        (2 * torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNd_ne : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [torusDirichletForm_heatKernelMatrix_eq_mul_renewalSourceG hd hN ht, renewalMajorantG_def]
  field_simp [hd_ne, hNd_ne]

private lemma integrableOn_renewalMajorantG_Ioi {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) :
    IntegrableOn (renewalMajorantG d N) (Set.Ioi 0) :=
  MeasureTheory.IntegrableOn.congr_fun
    ((integrableOn_two_mul_torusDirichletForm_heatKernelMatrix d N).const_mul
      (((d : ℝ) + 1 / 2) / (2 * (d : ℝ) * (N : ℝ) ^ d)))
    (fun _ ht ↦ (renewalMajorantG_eq_mul_dirichletForm hd hN (le_of_lt ht)).symm)
    measurableSet_Ioi

/-- Subcritical mass bound `∫_{0}^{∞} renewalMajorantG d N t dt ≤ (d + 1 / 2) / (2 * d)` for
`1 ≤ d` and `3 ≤ N`. -/
theorem integral_Ioi_renewalMajorantG_le {d N : ℕ} [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N) :
    ∫ t in Set.Ioi (0 : ℝ), renewalMajorantG d N t ≤
      ((d : ℝ) + 1 / 2) / (2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  have heq : (∫ t in Set.Ioi (0 : ℝ), renewalMajorantG d N t) =
      (((d : ℝ) + 1 / 2) / (2 * (d : ℝ) * (N : ℝ) ^ d)) *
        ∫ t in Set.Ioi (0 : ℝ), 2 * torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      renewalMajorantG_eq_mul_dirichletForm hd hN (le_of_lt ht)
  rw [heq, integral_Ioi_two_mul_torusDirichletForm_heatKernelMatrix]
  have hratio : ((N : ℝ) ^ d - 1) / (N : ℝ) ^ d ≤ 1 :=
    (div_le_one hNd_pos).mpr (by linarith)
  calc
    (((d : ℝ) + 1 / 2) / (2 * (d : ℝ) * (N : ℝ) ^ d)) * ((N : ℝ) ^ d - 1)
      = (((d : ℝ) + 1 / 2) / (2 * (d : ℝ))) * (((N : ℝ) ^ d - 1) / (N : ℝ) ^ d) := by
          field_simp [hd_pos.ne', hNd_pos.ne']
    _ ≤ (((d : ℝ) + 1 / 2) / (2 * (d : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ((d : ℝ) + 1 / 2) / (2 * (d : ℝ)) := mul_one _

private lemma exists_renewalMajorantG_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C' > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      renewalMajorantG d N t ≤
        C' * Real.exp (-2 * t / torusRelaxationTime N) /
          max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := by
  obtain ⟨_, _, C₂, hC₂, hbd⟩ := exists_torusDirichletForm_heatKernelMatrix_bounds hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let C' : ℝ := (((d : ℝ) + 1 / 2) / (d : ℝ)) * C₂
  refine ⟨C', by positivity, fun {N} _ hN {t} ht ↦ ?_⟩
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  have hdir := (hbd hN ht).2
  rw [torusDirichletForm_heatKernelMatrix_eq_mul_renewalSourceG hd hN ht,
    torusDirichletScale_def] at hdir
  have hmul := mul_le_mul_of_nonneg_left hdir
    (by positivity : 0 ≤ ((d : ℝ) + 1 / 2) / ((d : ℝ) * (N : ℝ) ^ d))
  have hlhs : (((d : ℝ) + 1 / 2) / ((d : ℝ) * (N : ℝ) ^ d)) *
      ((d : ℝ) * (N : ℝ) ^ d * renewalSourceG d N t) = renewalMajorantG d N t := by
    rw [renewalMajorantG_def]; field_simp [hd_pos.ne', hNd_pos.ne']
  have hrhs : (((d : ℝ) + 1 / 2) / ((d : ℝ) * (N : ℝ) ^ d)) *
      (C₂ * ((N : ℝ) ^ d * Real.exp (-2 * t / torusRelaxationTime N) /
        max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1)) =
      C' * Real.exp (-2 * t / torusRelaxationTime N) /
        max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := by
    dsimp only [C']; field_simp [hd_pos.ne', hNd_pos.ne']
  rwa [hlhs, hrhs] at hmul

private lemma integrableOn_and_integral_Ioi_exp_neg_mul {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-β * t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-β * t)) = β⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ -β⁻¹ * Real.exp (-β * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-β * t)) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id' t).const_mul (-β)).exp).const_mul (-β⁻¹)
    exact hd.congr_deriv (by field_simp [hβ.ne'])
  have hnn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ Real.exp (-β * t) := fun _ _ ↦ Real.exp_nonneg _
  have htend : Tendsto g atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ β * t) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b / β, fun t ht ↦ by
          have := mul_le_mul_of_nonneg_left ht hβ.le
          rwa [mul_div_cancel₀ _ hβ.ne'] at this⟩
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).congr
        fun t ↦ by simp [neg_mul]
    dsimp only [g]
    simpa [mul_comm] using hexp.const_mul (-β⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t ht ↦ hnn t (le_of_lt ht)) htend, ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht ↦ hnn t (le_of_lt ht)) htend
  simpa [g] using hint

private lemma rpow_half_add_one_eq_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2 + 1) = √t ^ (d + 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; push_cast; ring

private lemma exists_tilted_renewalMajorantG_data {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C' > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        let h : ℝ → ℝ := fun t ↦
          Real.exp (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)) *
            renewalMajorantG d N t
        IntegrableOn h (Set.Ici 0) ∧
        (∫ t in Set.Ici (0 : ℝ), h t) ≤ θ ∧
        (∀ t ≥ 0, h t ≤ C') ∧
        (∀ t > 0, h t ≤ C' / min (t ^ ((d : ℝ) / 2 + 1)) ((N : ℝ) ^ (d + 2))) := by
  obtain ⟨C', hC'_pos, hG_bd⟩ := exists_renewalMajorantG_le hd
  let ε : ℝ := 1 / 448
  have hε_pos : 0 < ε := by norm_num
  have hsqrt_eps_pos : 0 < √ε := Real.sqrt_pos.mpr hε_pos
  let K_mid : ℝ := C' / √ε ^ (d + 2)
  let B : ℝ := 32 * C' + 1
  have hB_pos : 0 < B := by positivity
  let θ : ℝ := 15 / 16
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let N₀ : ℕ := max 22 (⌈32 * K_mid⌉₊ + 1)
  have hN₀_ge3 : 3 ≤ N₀ := le_trans (by norm_num : 3 ≤ 22) (le_max_left _ _)
  refine ⟨B, hB_pos, C', hC'_pos, θ, hθ_mem, N₀, hN₀_ge3, fun {N} _ hN ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀_ge3.trans hN
  have hN22 : 22 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNd2_pos : (0 : ℝ) < (N : ℝ) ^ (d + 2) := pow_pos hN_pos (d + 2)
  let h : ℝ → ℝ := fun t ↦
    Real.exp (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)) * renewalMajorantG d N t
  let β : ℝ := B / (N : ℝ) ^ (d + 2)
  have hβ_pos : 0 < β := div_pos hB_pos hNd2_pos
  have hh_meas : Measurable h :=
    (Continuous.measurable (by fun_prop)).mul (measurable_renewalMajorantG d N)
  have hh_nn : ∀ t, 0 ≤ h t := fun t ↦
    mul_nonneg (Real.exp_nonneg _) (renewalMajorantG_nonneg hd hN3 t)
  have hh_pointwise : ∀ {t : ℝ}, 0 ≤ t →
      h t ≤ C' * Real.exp (-β * t) /
        max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := fun {t} ht ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hG_bd hN3 ht)
      (Real.exp_nonneg (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)))
    refine h1.trans_eq ?_
    calc
      Real.exp (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)) *
          (C' * Real.exp (-2 * t / torusRelaxationTime N) /
            max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1)
        = C' * (Real.exp (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)) *
            Real.exp (-2 * t / torusRelaxationTime N)) /
            max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := by ring
      _ = C' * Real.exp (-β * t) /
            max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := by
          rw [← Real.exp_add]
          congr 3; dsimp [β]; ring
  have hh_le_exp : ∀ {t : ℝ}, 0 ≤ t → h t ≤ C' * Real.exp (-β * t) := fun {t} ht ↦
    (hh_pointwise ht).trans (div_le_self (by positivity) (le_max_right _ _))
  obtain ⟨hint_exp, hval_exp⟩ := integrableOn_and_integral_Ioi_exp_neg_mul hβ_pos
  have hh_int_Ioi : IntegrableOn h (Set.Ioi 0) :=
    (hint_exp.const_mul C').mono' hh_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_of_nonneg (hh_nn t)]
        exact hh_le_exp (le_of_lt ht))
  have hh_int_Ici : IntegrableOn h (Set.Ici 0) :=
    hh_int_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hh_le_C' : ∀ t ≥ 0, h t ≤ C' := fun t ht ↦
    (hh_le_exp ht).trans (mul_le_of_le_one_right hC'_pos.le
      (Real.exp_le_one_iff.mpr (by nlinarith [hβ_pos])))
  have hh_le_min : ∀ t > 0, h t ≤ C' / min (t ^ ((d : ℝ) / 2 + 1)) ((N : ℝ) ^ (d + 2)) :=
    fun t ht ↦ by
      have hexp1 : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hβ_pos])
      have hmin_pos : 0 < min (t ^ ((d : ℝ) / 2 + 1)) ((N : ℝ) ^ (d + 2)) :=
        lt_min (Real.rpow_pos_of_pos ht _) hNd2_pos
      calc
        h t ≤ (C' * 1) / max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 :=
          (hh_pointwise ht.le).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp1 hC'_pos.le)
            (zero_le_one.trans (le_max_right _ _)))
        _ ≤ C' / min (t ^ ((d : ℝ) / 2 + 1)) ((N : ℝ) ^ (d + 2)) := by
          rw [mul_one, min_comm]
          exact div_le_div_of_nonneg_left hC'_pos.le hmin_pos (le_max_left _ _)
  refine ⟨hh_int_Ici, ?_, hh_le_C', hh_le_min⟩
  -- Split `(0, ∞)` at `a = ε * N^2` and `b = N^2`.
  let a : ℝ := ε * (N : ℝ) ^ 2
  let b : ℝ := (N : ℝ) ^ 2
  have ha_ge1 : 1 ≤ a := by
    have hN_cast : (22 : ℝ) ≤ N := by exact_mod_cast hN22
    dsimp [a, ε]; nlinarith
  have hab : a < b := by dsimp [a, b, ε]; nlinarith [pow_pos hN_pos 2]
  let I₁ := Set.Ioc 0 a
  let I₂ := Set.Ioc a b
  let I₃ := Set.Ioi b
  have hI_union12 : I₁ ∪ I₂ = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc (by linarith) hab.le
  have hI_union : (I₁ ∪ I₂) ∪ I₃ = Set.Ioi 0 := by
    rw [hI_union12]; ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi, I₃]
    exact ⟨fun h ↦ by
        rcases h with ⟨ht0, _⟩ | htb
        · exact ht0
        · exact lt_trans (by positivity) htb,
      fun ht0 ↦ by
        rcases le_or_gt t b with hle | hgt
        · exact Or.inl ⟨ht0, hle⟩
        · exact Or.inr hgt⟩
  have hdisj12 : Disjoint I₁ I₂ :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
  have hdisj12_3 : Disjoint (I₁ ∪ I₂) I₃ := by
    rw [hI_union12]
    exact Set.disjoint_left.mpr fun t ht1 ht3 ↦ by linarith [ht1.2, (Set.mem_Ioi.mp ht3)]
  have hint_split : (∫ t in Set.Ici (0 : ℝ), h t) =
      (∫ t in I₁, h t) + (∫ t in I₂, h t) + (∫ t in I₃, h t) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← hI_union,
      setIntegral_union hdisj12_3 measurableSet_Ioi
        (hh_int_Ioi.mono_set (by rw [← hI_union]; exact Set.subset_union_left))
        (hh_int_Ioi.mono_set (by rw [← hI_union]; exact Set.subset_union_right)),
      setIntegral_union hdisj12 measurableSet_Ioc
        (hh_int_Ioi.mono_set fun t ht ↦ ht.1)
        (hh_int_Ioi.mono_set fun t ht ↦ lt_trans (by linarith) ht.1)]
  -- Piece 1: `∫_{I₁} h ≤ 7 / 8`.
  have hexp_1_7 : Real.exp (1 / 7 : ℝ) ≤ 7 / 6 := by
    have h1 := Real.add_one_le_exp (-(1 / 7 : ℝ))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1 / 7 : ℝ))
    rw [← Real.exp_add] at h2
    norm_num at h2
    linarith
  have hJ₁ : (∫ t in I₁, h t) ≤ 7 / 8 := by
    have hle_on : ∀ t ∈ I₁, h t ≤ (7 / 6 : ℝ) * renewalMajorantG d N t := fun t ht ↦ by
      have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
      have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have hdiv : 2 * t / torusRelaxationTime N ≤ 1 / 7 := by
        rw [div_le_iff₀ hτ_pos]
        calc
          2 * t ≤ 2 * (ε * (N : ℝ) ^ 2) := by linarith [ht.2]
          _ = (4 * Real.pi ^ 2 * ε) * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) := by
              field_simp [Real.pi_ne_zero]; ring
          _ ≤ (1 / 7 : ℝ) * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp [ε]; linarith
          _ ≤ (1 / 7 : ℝ) * torusRelaxationTime N :=
              mul_le_mul_of_nonneg_left hτ_ge (by norm_num)
      have hexp_le : Real.exp (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)) ≤
          7 / 6 :=
        (Real.exp_le_exp.mpr
          (by linarith [div_nonneg (mul_nonneg hB_pos.le ht.1.le) hNd2_pos.le])).trans hexp_1_7
      exact mul_le_mul_of_nonneg_right hexp_le (renewalMajorantG_nonneg hd hN3 t)
    have hmaj_int : IntegrableOn (fun t ↦ (7 / 6 : ℝ) * renewalMajorantG d N t) (Set.Ioi 0) :=
      (integrableOn_renewalMajorantG_Ioi hd hN3).const_mul (7 / 6)
    have hκ_le : ((d : ℝ) + 1 / 2) / (2 * (d : ℝ)) ≤ 3 / 4 := by
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc
      (∫ t in I₁, h t)
        ≤ ∫ t in I₁, (7 / 6 : ℝ) * renewalMajorantG d N t :=
            setIntegral_mono_on (hh_int_Ioi.mono_set fun _ ht ↦ ht.1)
              (hmaj_int.mono_set fun _ ht ↦ ht.1) measurableSet_Ioc hle_on
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (7 / 6 : ℝ) * renewalMajorantG d N t :=
            setIntegral_mono_set hmaj_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
                mul_nonneg (by norm_num) (renewalMajorantG_nonneg hd hN3 t))
              (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
      _ = (7 / 6 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), renewalMajorantG d N t := integral_const_mul _ _
      _ ≤ (7 / 6 : ℝ) * (((d : ℝ) + 1 / 2) / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (integral_Ioi_renewalMajorantG_le hd hN3) (by norm_num)
      _ ≤ (7 / 6 : ℝ) * (3 / 4) := mul_le_mul_of_nonneg_left hκ_le (by norm_num)
      _ = 7 / 8 := by norm_num
  -- Piece 2: `∫_{I₂} h ≤ 1 / 32`.
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hJ₂ : (∫ t in I₂, h t) ≤ 1 / 32 := by
    let M₂ : ℝ := K_mid / (N : ℝ) ^ (d + 2)
    have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂, K_mid]; positivity
    have hle_I₂ : ∀ t ∈ I₂, h t ≤ M₂ := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha_ge1.trans ht.1.le)
      have hsqrt_a : √ε * (N : ℝ) ≤ √t := by
        rw [← Real.sqrt_sq hN_pos.le, ← Real.sqrt_mul hε_pos.le]
        exact Real.sqrt_le_sqrt ht.1.le
      have hsqrt_b : √t ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hN_pos.le, ht.2⟩
      have hrpow_ge :
          (√ε * (N : ℝ)) ^ (d + 2) ≤ min (t ^ ((d : ℝ) / 2 + 1)) ((N : ℝ) ^ (d + 2)) := by
        rw [rpow_half_add_one_eq_sqrt_pow ht_pos.le d,
          min_eq_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_b _)]
        exact pow_le_pow_left₀ (by positivity) hsqrt_a _
      calc
        h t ≤ C' / min (t ^ ((d : ℝ) / 2 + 1)) ((N : ℝ) ^ (d + 2)) := hh_le_min t ht_pos
        _ ≤ C' / (√ε * (N : ℝ)) ^ (d + 2) :=
            div_le_div_of_nonneg_left hC'_pos.le
              (pow_pos (mul_pos hsqrt_eps_pos hN_pos) _) hrpow_ge
        _ = M₂ := by dsimp [M₂, K_mid]; rw [mul_pow, div_div]
    have hN_ge_K : 32 * K_mid ≤ (N : ℝ) := by
      have h1 : ⌈32 * K_mid⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
      have h2 : (⌈32 * K_mid⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈32 * K_mid⌉₊ ≤ N)
      exact (Nat.le_ceil _).trans h2
    have hNd_ge_N : (N : ℝ) ≤ (N : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ hN_ge1 hd
    calc
      (∫ t in I₂, h t)
        ≤ ∫ _t in I₂, M₂ :=
            setIntegral_mono_on (hh_int_Ioi.mono_set fun _ ht ↦ lt_trans (by linarith) ht.1)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle_I₂
      _ = (b - a) * M₂ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      _ ≤ b * M₂ := mul_le_mul_of_nonneg_right (by dsimp [a, b]; linarith) hM₂_nn
      _ = K_mid / (N : ℝ) ^ d := by
            dsimp [b, M₂]; rw [pow_add]; field_simp [hN_pos.ne']
      _ ≤ K_mid / (N : ℝ) :=
            div_le_div_of_nonneg_left (by dsimp [K_mid]; positivity) hN_pos hNd_ge_N
      _ ≤ 1 / 32 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  -- Piece 3: `∫_{I₃} h ≤ 1 / 32`.
  have hJ₃ : (∫ t in I₃, h t) ≤ 1 / 32 := by
    let M₃ : ℝ := C' / (N : ℝ) ^ (d + 2)
    have hle_I₃ : ∀ t ∈ I₃, h t ≤ M₃ * Real.exp (-β * t) := fun t ht ↦ by
      have htb : (N : ℝ) ^ 2 ≤ t := le_of_lt ht
      have ht0 : 0 ≤ t := (sq_nonneg _).trans htb
      have hmax :
          max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 = (N : ℝ) ^ (d + 2) := by
        rw [rpow_half_add_one_eq_sqrt_pow ht0 d,
          min_eq_left (pow_le_pow_left₀ hN_pos.le (Real.le_sqrt_of_sq_le htb) _),
          max_eq_left (one_le_pow₀ hN_ge1)]
      exact (hh_pointwise ht0).trans_eq (by rw [hmax]; dsimp [M₃]; ring)
    have hmaj3_int : IntegrableOn (fun t ↦ M₃ * Real.exp (-β * t)) (Set.Ioi 0) :=
      hint_exp.const_mul M₃
    have hsub3 : I₃ ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_le_of_lt (sq_nonneg _) ht
    calc
      (∫ t in I₃, h t)
        ≤ ∫ t in I₃, M₃ * Real.exp (-β * t) :=
            setIntegral_mono_on (hh_int_Ioi.mono_set hsub3) (hmaj3_int.mono_set hsub3)
              measurableSet_Ioi hle_I₃
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), M₃ * Real.exp (-β * t) :=
            setIntegral_mono_set hmaj3_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by dsimp [M₃]; positivity)
              (Filter.Eventually.of_forall hsub3)
      _ = M₃ * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-β * t)) := integral_const_mul _ _
      _ = C' / B := by
            rw [hval_exp]; dsimp [M₃, β]; field_simp [hNd2_pos.ne', hB_pos.ne']
      _ ≤ 1 / 32 := by
            rw [div_le_div_iff₀ hB_pos (by norm_num)]; dsimp [B]; linarith
  rw [hint_split]
  dsimp [θ]
  linarith

/-- Uniform subcriticality of the exponentially tilted majorant `renewalMajorantG d N` on
`Set.Ici 0` for all `1 ≤ d` and sufficiently large `N`. -/
theorem exists_integral_exp_mul_renewalMajorantG_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        (∫ t in Set.Ici (0 : ℝ),
          Real.exp (2 * t / torusRelaxationTime N - B * t / (N : ℝ) ^ (d + 2)) *
            renewalMajorantG d N t) ≤ θ := by
  obtain ⟨B, hB, _, _, θ, hθ, N₀, hN₀, hdata⟩ := exists_tilted_renewalMajorantG_data hd
  exact ⟨B, hB, θ, hθ, N₀, hN₀, fun hN ↦ (hdata hN).2.1⟩

/-- Multi-scale subcritical resolvent upper bound on `renewalMajorantU d N t` for `1 ≤ d`,
sufficiently large `N`, and every `0 < t`. -/
theorem exists_renewalMajorantU_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ B > 0, ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, 0 < t →
        renewalMajorantU d N t ≤
          C / min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) *
            Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) := by
  obtain ⟨B, hB, C', hC', θ, hθ, N₀, hN₀, hdata⟩ := exists_tilted_renewalMajorantG_data hd
  let α : ℝ := (d : ℝ) / 2 + 1
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨K, hK, hres_bd⟩ := exists_halfLineResolvent_le_div_min_rpow hθ.1.le hθ.2 hα
  refine ⟨B, hB, K * C', mul_pos hK hC', N₀, hN₀, fun {N} _ hN {t} ht ↦ ?_⟩
  obtain ⟨hh_int, hh_le_θ, hh_le_C', hh_le_min⟩ := hdata hN
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hNd2_pos : (0 : ℝ) < (N : ℝ) ^ (d + 2) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
  let κ : ℝ := 2 / torusRelaxationTime N - B / (N : ℝ) ^ (d + 2)
  let h : ℝ → ℝ := fun y ↦ Real.exp (κ * y) * renewalMajorantG d N y
  have hh_eq : h = fun y ↦
      Real.exp (2 * y / torusRelaxationTime N - B * y / (N : ℝ) ^ (d + 2)) *
        renewalMajorantG d N y := by
    ext y
    dsimp only [h]
    rw [show κ * y = 2 * y / torusRelaxationTime N - B * y / (N : ℝ) ^ (d + 2) by
      dsimp only [κ]; ring]
  have hh_meas : Measurable h :=
    (Continuous.measurable (by fun_prop)).mul (measurable_renewalMajorantG d N)
  have hh_nn : ∀ x ≥ 0, 0 ≤ h x := fun x _ ↦
    mul_nonneg (Real.exp_nonneg _) (renewalMajorantG_nonneg hd hN3 x)
  have hh_bdd : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, h x ≤ M := fun _ _ ↦
    ⟨C', fun x hx ↦ by rw [hh_eq]; exact hh_le_C' x hx.1⟩
  have hres := hres_bd hNd2_pos hC'.le hh_meas hh_nn hh_bdd
    (hh_eq ▸ hh_int) (hh_eq ▸ hh_le_θ) (fun s hs ↦ by rw [hh_eq]; exact hh_le_min s hs) t ht
  rw [halfLineResolvent_exp_mul κ (renewalMajorantG d N) t, ← renewalMajorantU_def] at hres
  have hmul := mul_le_mul_of_nonneg_right hres (Real.exp_nonneg (-κ * t))
  have hlhs : Real.exp (κ * t) * renewalMajorantU d N t * Real.exp (-κ * t) =
      renewalMajorantU d N t := by
    rw [mul_right_comm, ← Real.exp_add, show κ * t + -κ * t = 0 by ring, Real.exp_zero, one_mul]
  have hexp_eq : -κ * t = -2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2) := by
    dsimp [κ]; ring
  rwa [hlhs, hexp_eq, min_comm] at hmul

end Papers.arxiv_2311_14176
end
