module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyu Lei, Jiayu Zhang, and Yinyu Ye,
   "Blessing of High-Order Dimensionality: from Non-Convex to Convex Optimization for Sensor
   Network Localization", arXiv:2308.02278v1 (v1), https://arxiv.org/abs/2308.02278v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2308_02278.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth High-Dimensional Solution Paths for SNL and Max-Cut Second-Order SDP Augmentation

This module formalizes Sections 5 and 6 of Mingyu Lei, Jiayu Zhang, and Yinyu Ye,
*Blessing of High-Order Dimensionality: from Non-Convex to Convex Optimization for Sensor Network
Localization* (`arXiv:2308.02278v1`):

1. **Bezdek–Connelly Kneser–Poulsen smooth paths in `2 * d` dimensions (§5)**:
   Given any two solutions `p` and `q` of a `d`-dimensional SNL problem `P`, the explicit smooth
   (`C^∞`) curve `snlSolutionPath p q` in `Fin n → EuclideanSpace ℝ (Fin (2 * d))` joins their
   zero-padded embeddings, is injective on `[0, 1]` whenever `p ≠ q`, and keeps every active
   sensor-sensor and anchor-sensor distance constant so that the entire path lies in the augmented
   solution set `(P.augmentDim (Nat.le_mul_of_pos_left d two_pos)).snlSolutionSet`. Consequently,
   any `d'`-dimensional SDR solution (`d ≤ d'`) and true `d`-dimensional solution are connected by
   a simple smooth path in the `2 * d'`-dimensional solution set.
2. **Max-Cut second-order SDP augmentation and Goemans–Williamson rounding (§6.1–6.2)**:
   Formalizes the binary Max-Cut problem (`IsMaxCutSign`, `maxCutObj`), its positive semidefinite
   matrix relaxation (`IsMaxCutSdpFeasible`, `maxCutSdpObj`), convexity of the relaxed feasible
   region and concavity of the linear objective, exactness of the rank-one lifting `maxCutLift` on
   sign vectors (yielding the SDP upper bound on all binary cuts), Cholesky/Gram factorization
   `B = Fᵀ * F` of SDP-feasible matrices, and feasibility of Goemans–Williamson hyperplane
   rounding `gwHyperplaneRound`.

## Main declarations

* **Iterated dimension embedding and orthogonal block pairs**:
  `Papers.arxiv_2308_02278.embedDim_embedDim`,
  `Papers.arxiv_2308_02278.SnlProblem.augmentDim_augmentDim`,
  `Papers.arxiv_2308_02278.pairDim`, `Papers.arxiv_2308_02278.pairDim_zero_right`,
  `Papers.arxiv_2308_02278.pairDim_add`, `Papers.arxiv_2308_02278.pairDim_sub`,
  `Papers.arxiv_2308_02278.pairDim_smul`, `Papers.arxiv_2308_02278.norm_pairDim_sq`.
* **Bezdek–Connelly smooth path in `2 * d` dimensions**:
  `Papers.arxiv_2308_02278.snlSolutionPath`, `Papers.arxiv_2308_02278.snlSolutionPath_zero`,
  `Papers.arxiv_2308_02278.snlSolutionPath_one`,
  `Papers.arxiv_2308_02278.contDiff_snlSolutionPath`,
  `Papers.arxiv_2308_02278.continuous_snlSolutionPath`,
  `Papers.arxiv_2308_02278.injOn_snlSolutionPath`,
  `Papers.arxiv_2308_02278.norm_snlSolutionPath_sub_sq`,
  `Papers.arxiv_2308_02278.norm_embedDim_sub_snlSolutionPath_sq`,
  `Papers.arxiv_2308_02278.snlSolutionPath_mem_snlSolutionSet`,
  `Papers.arxiv_2308_02278.snlSolutionPath_joins_in_snlSolutionSet`,
  `Papers.arxiv_2308_02278.exists_smooth_path_joining_highDim_and_true_solution`,
  `Papers.arxiv_2308_02278.twoAnchorOneSensorFramework`,
  `Papers.arxiv_2308_02278.snlSolutionPath_twoAnchorOneSensor_example`.
* **Max-Cut second-order SDP relaxation and hyperplane rounding**:
  `Papers.arxiv_2308_02278.IsMaxCutSign`, `Papers.arxiv_2308_02278.maxCutObj`,
  `Papers.arxiv_2308_02278.IsMaxCutSdpFeasible`, `Papers.arxiv_2308_02278.maxCutSdpObj`,
  `Papers.arxiv_2308_02278.convex_maxCutSdpFeasibleSet`,
  `Papers.arxiv_2308_02278.concaveOn_maxCutSdpObj`,
  `Papers.arxiv_2308_02278.convexOn_neg_maxCutSdpObj`, `Papers.arxiv_2308_02278.maxCutLift`,
  `Papers.arxiv_2308_02278.isMaxCutSdpFeasible_maxCutLift`,
  `Papers.arxiv_2308_02278.maxCutSdpObj_maxCutLift`,
  `Papers.arxiv_2308_02278.abs_entry_le_one_of_isMaxCutSdpFeasible`,
  `Papers.arxiv_2308_02278.bddAbove_image_maxCutSdpObj`,
  `Papers.arxiv_2308_02278.maxCutObj_le_sSup_maxCutSdpObj`,
  `Papers.arxiv_2308_02278.exists_transpose_mul_self_of_isMaxCutSdpFeasible`,
  `Papers.arxiv_2308_02278.gwHyperplaneRound`,
  `Papers.arxiv_2308_02278.isMaxCutSign_gwHyperplaneRound`,
  `Papers.arxiv_2308_02278.exists_factorization_and_gwHyperplaneRound_feasible`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02278v1`):

* Section 5
  (`\label{High-dimensional Solution as a Warm-Start of the Low-dimensional Optimization}`,
  lines 908–930): `pairDim`, `norm_pairDim_sq`, `snlSolutionPath`, `snlSolutionPath_zero`,
  `snlSolutionPath_one`, `contDiff_snlSolutionPath`, `continuous_snlSolutionPath`,
  `injOn_snlSolutionPath`, `norm_snlSolutionPath_sub_sq`, `norm_embedDim_sub_snlSolutionPath_sq`,
  `snlSolutionPath_mem_snlSolutionSet`, `snlSolutionPath_joins_in_snlSolutionSet`,
  `exists_smooth_path_joining_highDim_and_true_solution`,
  `snlSolutionPath_twoAnchorOneSensor_example`.
* Section 6.1 (`\label{Comparison to the Neural Network}`, `\label{maxcut origin}`,
  `\label{maxcut relaxed}`, lines 1048–1070): `IsMaxCutSign`, `maxCutObj`, `IsMaxCutSdpFeasible`,
  `maxCutSdpObj`, `convex_maxCutSdpFeasibleSet`, `concaveOn_maxCutSdpObj`,
  `convexOn_neg_maxCutSdpObj`, `maxCutLift`, `isMaxCutSdpFeasible_maxCutLift`,
  `maxCutSdpObj_maxCutLift`, `maxCutObj_le_sSup_maxCutSdpObj`.
* Section 6.2 (lines 1084–1091): `exists_transpose_mul_self_of_isMaxCutSdpFeasible`,
  `gwHyperplaneRound`, `isMaxCutSign_gwHyperplaneRound`,
  `exists_factorization_and_gwHyperplaneRound_feasible`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02278

open scoped Matrix

/-! ### Iterated dimension augmentation and orthogonal block-pair vectors -/

/-- Composing two zero-padding Euclidean embeddings `embedDim hd` and `embedDim hd'` agrees with
`embedDim (hd.trans hd')`. -/
@[simp]
theorem embedDim_embedDim {d d' d'' : ℕ} (hd : d ≤ d') (hd' : d' ≤ d'')
    (x : EuclideanSpace ℝ (Fin d)) :
    embedDim hd' (embedDim hd x) = embedDim (hd.trans hd') x := by
  ext k
  by_cases hk : (k : ℕ) < d
  · have hk' : (k : ℕ) < d' := lt_of_lt_of_le hk hd
    calc
      embedDim hd' (embedDim hd x) k =
          embedDim hd' (embedDim hd x) (Fin.castLE hd' ⟨k, hk'⟩) := rfl
      _ = embedDim hd x ⟨k, hk'⟩ := embedDim_apply_castLE hd' _ _
      _ = embedDim hd x (Fin.castLE hd ⟨k, hk⟩) := rfl
      _ = x ⟨k, hk⟩ := embedDim_apply_castLE hd x ⟨k, hk⟩
      _ = embedDim (hd.trans hd') x (Fin.castLE (hd.trans hd') ⟨k, hk⟩) :=
        (embedDim_apply_castLE (hd.trans hd') x ⟨k, hk⟩).symm
      _ = embedDim (hd.trans hd') x k := rfl
  · have hdk : d ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [embedDim_apply_of_le (hd.trans hd') x hdk]
    by_cases hk' : (k : ℕ) < d'
    · calc
        embedDim hd' (embedDim hd x) k =
            embedDim hd' (embedDim hd x) (Fin.castLE hd' ⟨k, hk'⟩) := rfl
        _ = embedDim hd x ⟨k, hk'⟩ := embedDim_apply_castLE hd' _ _
        _ = 0 := embedDim_apply_of_le hd x hdk
    · exact embedDim_apply_of_le hd' (embedDim hd x) (Nat.le_of_not_lt hk')

/-- Iterated dimension augmentation of an SNL problem agrees with single-step augmentation along
the composed dimension inequality. -/
@[simp]
theorem SnlProblem.augmentDim_augmentDim {n m d d' d'' : ℕ} (P : SnlProblem n m d)
    (hd : d ≤ d') (hd' : d' ≤ d'') :
    (P.augmentDim hd).augmentDim hd' = P.augmentDim (hd.trans hd') := by
  ext <;> simp

/-- Orthogonal block-pair constructor placing `u` in coordinates `0 ≤ k < d` and `v` in
coordinates `d ≤ k < 2 * d` of `EuclideanSpace ℝ (Fin (2 * d))`. -/
def pairDim {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun k : Fin (2 * d) ↦
    if hk : (k : ℕ) < d then u ⟨k, hk⟩
    else v ⟨(k : ℕ) - d, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2308_02278.pairDim`. -/
theorem pairDim_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (k : Fin (2 * d)) :
    pairDim u v k =
      if hk : (k : ℕ) < d then u ⟨k, hk⟩
      else v ⟨(k : ℕ) - d, by omega⟩ :=
  rfl

@[simp, grind =]
theorem pairDim_apply_castLE {d : ℕ} (hd : d ≤ 2 * d) (u v : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : pairDim u v (Fin.castLE hd k) = u k := by
  change (if hk : (k : ℕ) < d then u ⟨k, hk⟩ else v ⟨(k : ℕ) - d, by omega⟩) = u k
  simp [k.isLt]

theorem pairDim_apply_of_lt {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {k : Fin (2 * d)}
    (hk : (k : ℕ) < d) : pairDim u v k = u ⟨k, hk⟩ := by
  simp [pairDim_def, hk]

theorem pairDim_apply_of_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {k : Fin (2 * d)}
    (hk : d ≤ (k : ℕ)) : pairDim u v k = v ⟨(k : ℕ) - d, by omega⟩ := by
  have hnot : ¬ (k : ℕ) < d := Nat.not_lt.mpr hk
  simp [pairDim_def, hnot]

/-- Zero-padding the second `d`-coordinate block of `pairDim` recovers `embedDim`. -/
@[simp]
theorem pairDim_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    pairDim u 0 = embedDim (Nat.le_mul_of_pos_left d two_pos) u := by
  let hd₂ : d ≤ 2 * d := Nat.le_mul_of_pos_left d two_pos
  ext k
  by_cases hk : (k : ℕ) < d
  · have hcast : k = Fin.castLE hd₂ ⟨k, hk⟩ := rfl
    rw [hcast, pairDim_apply_castLE, embedDim_apply_castLE]
  · have hle : d ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [pairDim_apply_of_le u 0 hle, embedDim_apply_of_le hd₂ u hle]
    simp

/-- Componentwise addition identity for `pairDim`. -/
theorem pairDim_add {d : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    pairDim (u₁ + u₂) (v₁ + v₂) = pairDim u₁ v₁ + pairDim u₂ v₂ := by
  ext k
  by_cases hk : (k : ℕ) < d
  · simp [pairDim_apply_of_lt _ _ hk]
  · have hle : d ≤ (k : ℕ) := Nat.le_of_not_lt hk
    simp [pairDim_apply_of_le _ _ hle]

/-- Componentwise subtraction identity for `pairDim`. -/
theorem pairDim_sub {d : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    pairDim (u₁ - u₂) (v₁ - v₂) = pairDim u₁ v₁ - pairDim u₂ v₂ := by
  ext k
  by_cases hk : (k : ℕ) < d
  · simp [pairDim_apply_of_lt _ _ hk]
  · have hle : d ≤ (k : ℕ) := Nat.le_of_not_lt hk
    simp [pairDim_apply_of_le _ _ hle]

/-- Scalar multiplication identity for `pairDim`. -/
theorem pairDim_smul {d : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    pairDim (c • u) (c • v) = c • pairDim u v := by
  ext k
  by_cases hk : (k : ℕ) < d
  · simp [pairDim_apply_of_lt _ _ hk]
  · have hle : d ≤ (k : ℕ) := Nat.le_of_not_lt hk
    simp [pairDim_apply_of_le _ _ hle]

private def finSumTwoMulEquiv (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2 * d) where
  toFun
    | Sum.inl k => ⟨k, by omega⟩
    | Sum.inr k => ⟨d + k, by omega⟩
  invFun k :=
    if hk : (k : ℕ) < d then Sum.inl ⟨k, hk⟩
    else Sum.inr ⟨(k : ℕ) - d, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp [k.isLt]
    · have hnot : ¬ d + (k : ℕ) < d := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : (k : ℕ) < d
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      ext
      dsimp
      omega

/-- Pythagorean norm identity for `pairDim` across its two orthogonal `d`-dimensional blocks. -/
theorem norm_pairDim_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖pairDim u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp (finSumTwoMulEquiv d)]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((finSumTwoMulEquiv d (Sum.inl k) : Fin (2 * d)) : ℕ) < d := k.isLt
    rw [pairDim_apply_of_lt u v hk]
    rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : d ≤ ((finSumTwoMulEquiv d (Sum.inr k) : Fin (2 * d)) : ℕ) := by
      change d ≤ d + (k : ℕ)
      omega
    rw [pairDim_apply_of_le u v hk]
    have hidx : (⟨((finSumTwoMulEquiv d (Sum.inr k) : Fin (2 * d)) : ℕ) - d, by omega⟩ : Fin d) =
        k := by
      ext
      dsimp [finSumTwoMulEquiv]
      omega
    rw [hidx]

/-! ### Bezdek–Connelly Kneser–Poulsen smooth path in `2 * d` dimensions -/

/-- Bezdek–Connelly smooth path in `Fin n → EuclideanSpace ℝ (Fin (2 * d))` joining the embedded
sensor configurations of `p` (at `t = 0`) and `q` (at `t = 1`). -/
noncomputable def snlSolutionPath {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin (2 * d)) :=
  pairDim ((1 / 2 : ℝ) • (p i + q i) + (Real.cos (Real.pi * t) / 2) • (p i - q i))
    ((Real.sin (Real.pi * t) / 2) • (p i - q i))

/-- Definitional unfolding of `Papers.arxiv_2308_02278.snlSolutionPath`. -/
theorem snlSolutionPath_def {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin n) :
    snlSolutionPath p q t i =
      pairDim ((1 / 2 : ℝ) • (p i + q i) + (Real.cos (Real.pi * t) / 2) • (p i - q i))
        ((Real.sin (Real.pi * t) / 2) • (p i - q i)) :=
  rfl

/-- At `t = 0`, `snlSolutionPath p q` starts at the zero-padded embedding of `p`. -/
@[simp]
theorem snlSolutionPath_zero {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d)) :
    snlSolutionPath p q 0 = fun i ↦ embedDim (Nat.le_mul_of_pos_left d two_pos) (p i) := by
  ext i k
  simp only [snlSolutionPath_def, mul_zero, Real.sin_zero, zero_div, zero_smul, pairDim_zero_right,
    Real.cos_zero, map_add, map_smul, map_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

/-- At `t = 1`, `snlSolutionPath p q` ends at the zero-padded embedding of `q`. -/
@[simp]
theorem snlSolutionPath_one {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d)) :
    snlSolutionPath p q 1 = fun i ↦ embedDim (Nat.le_mul_of_pos_left d two_pos) (q i) := by
  ext i k
  simp only [snlSolutionPath_def, mul_one, Real.sin_pi, zero_div, zero_smul, pairDim_zero_right,
    Real.cos_pi, map_add, map_smul, map_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

/-- The Bezdek–Connelly path `snlSolutionPath p q` is infinitely differentiable (`C^∞`). -/
theorem contDiff_snlSolutionPath {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (snlSolutionPath p q) := by
  refine contDiff_pi.mpr fun i ↦ (contDiff_piLp 2).mpr fun k ↦ ?_
  have hangle : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.pi * t) :=
    contDiff_const.mul contDiff_id
  by_cases hk : (k : ℕ) < d
  · have hcoord : (fun t : ℝ ↦ snlSolutionPath p q t i k) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (p i ⟨k, hk⟩ + q i ⟨k, hk⟩) +
          (Real.cos (Real.pi * t) / 2) * (p i ⟨k, hk⟩ - q i ⟨k, hk⟩) := by
      ext t
      rw [snlSolutionPath_def, pairDim_apply_of_lt _ _ hk]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hcoord]
    exact contDiff_const.add ((hangle.cos.div_const 2).mul contDiff_const)
  · have hle : d ≤ (k : ℕ) := Nat.le_of_not_lt hk
    have hcoord : (fun t : ℝ ↦ snlSolutionPath p q t i k) =
        fun t : ℝ ↦
          (Real.sin (Real.pi * t) / 2) * (p i ⟨(k : ℕ) - d, by omega⟩ -
            q i ⟨(k : ℕ) - d, by omega⟩) := by
      ext t
      rw [snlSolutionPath_def, pairDim_apply_of_le _ _ hle]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hcoord]
    exact (hangle.sin.div_const 2).mul contDiff_const

/-- Continuity of `snlSolutionPath p q`. -/
theorem continuous_snlSolutionPath {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (snlSolutionPath p q) :=
  (contDiff_snlSolutionPath p q).continuous

/-- When `p ≠ q`, `snlSolutionPath p q` is injective on `[0, 1]` (a simple curve). -/
theorem injOn_snlSolutionPath {n d : ℕ} {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hpq : p ≠ q) : Set.InjOn (snlSolutionPath p q) (Set.Icc 0 1) := by
  have hex : ∃ (i : Fin n) (k : Fin d), p i k ≠ q i k := by
    by_contra! hall
    apply hpq
    ext i k
    exact hall i k
  rcases hex with ⟨i, k, hik⟩
  have hsub : p i k - q i k ≠ 0 := sub_ne_zero.mpr hik
  let hd₂ : d ≤ 2 * d := Nat.le_mul_of_pos_left d two_pos
  intro t₁ ht₁ t₂ ht₂ heq
  have hcoord := congrArg (fun f : Fin n → EuclideanSpace ℝ (Fin (2 * d)) ↦
    f i (Fin.castLE hd₂ k)) heq
  simp only [snlSolutionPath_def, pairDim_apply_castLE, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hcoord
  have hmul : Real.cos (Real.pi * t₁) * (p i k - q i k) =
      Real.cos (Real.pi * t₂) * (p i k - q i k) := by
    linarith
  have hcos : Real.cos (Real.pi * t₁) = Real.cos (Real.pi * t₂) :=
    mul_right_cancel₀ hsub hmul
  have hpi_t₁ : Real.pi * t₁ ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₁.1, mul_le_of_le_one_right Real.pi_pos.le ht₁.2⟩
  have hpi_t₂ : Real.pi * t₂ ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₂.1, mul_le_of_le_one_right Real.pi_pos.le ht₂.2⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos hpi_t₁ hpi_t₂ hcos)

private theorem norm_trig_pairDim_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    ‖pairDim ((1 / 2 : ℝ) • (u + v) + (Real.cos θ / 2) • (u - v))
      ((Real.sin θ / 2) • (u - v))‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + Real.cos θ * (‖u‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
  rw [norm_pairDim_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin d,
      ((1 / 2 : ℝ) • (u + v) + (Real.cos θ / 2) • (u - v)) k ^ 2 +
        ((Real.sin θ / 2) • (u - v)) k ^ 2 =
      (1 / 2 : ℝ) * u k ^ 2 + (1 / 2 : ℝ) * v k ^ 2 +
        (Real.cos θ / 2) * u k ^ 2 - (Real.cos θ / 2) * v k ^ 2 := by
    intro k
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      (1 / 2 * (u k + v k) + Real.cos θ / 2 * (u k - v k)) ^ 2 +
          (Real.sin θ / 2 * (u k - v k)) ^ 2 =
        (u k + v k) ^ 2 / 4 + Real.cos θ * (u k ^ 2 - v k ^ 2) / 2 +
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u k - v k) ^ 2 / 4 := by ring
      _ = (u k + v k) ^ 2 / 4 + Real.cos θ * (u k ^ 2 - v k ^ 2) / 2 +
          1 * (u k - v k) ^ 2 / 4 := by rw [hcs]
      _ = 1 / 2 * u k ^ 2 + 1 / 2 * v k ^ 2 +
          Real.cos θ / 2 * u k ^ 2 - Real.cos θ / 2 * v k ^ 2 := by ring
  calc
    ∑ k : Fin d, (((1 / 2 : ℝ) • (u + v) + (Real.cos θ / 2) • (u - v)) k ^ 2 +
        ((Real.sin θ / 2) • (u - v)) k ^ 2) =
      ∑ k : Fin d, ((1 / 2 : ℝ) * u k ^ 2 + (1 / 2 : ℝ) * v k ^ 2 +
        (Real.cos θ / 2) * u k ^ 2 - (Real.cos θ / 2) * v k ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = (∑ k : Fin d, u k ^ 2 + ∑ k : Fin d, v k ^ 2) / 2 +
        Real.cos θ * (∑ k : Fin d, u k ^ 2 - ∑ k : Fin d, v k ^ 2) / 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- Exact squared sensor-sensor distance formula along `snlSolutionPath p q`. -/
theorem norm_snlSolutionPath_sub_sq {n d : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i j : Fin n) :
    ‖snlSolutionPath p q t i - snlSolutionPath p q t j‖ ^ 2 =
      (‖p i - p j‖ ^ 2 + ‖q i - q j‖ ^ 2) / 2 +
        Real.cos (Real.pi * t) * (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2) / 2 := by
  have hsub : snlSolutionPath p q t i - snlSolutionPath p q t j =
      pairDim ((1 / 2 : ℝ) • ((p i - p j) + (q i - q j)) +
        (Real.cos (Real.pi * t) / 2) • ((p i - p j) - (q i - q j)))
        ((Real.sin (Real.pi * t) / 2) • ((p i - p j) - (q i - q j))) := by
    rw [snlSolutionPath_def, snlSolutionPath_def, ← pairDim_sub]
    congr 1
    · ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · ext k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [hsub, norm_trig_pairDim_sq]

/-- Exact squared anchor-sensor distance formula between an embedded anchor `a₀` and
`snlSolutionPath p q t j`. -/
theorem norm_embedDim_sub_snlSolutionPath_sq {n d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (p q : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin n) :
    ‖embedDim (Nat.le_mul_of_pos_left d two_pos) a₀ - snlSolutionPath p q t j‖ ^ 2 =
      (‖a₀ - p j‖ ^ 2 + ‖a₀ - q j‖ ^ 2) / 2 +
        Real.cos (Real.pi * t) * (‖a₀ - p j‖ ^ 2 - ‖a₀ - q j‖ ^ 2) / 2 := by
  have hsub : embedDim (Nat.le_mul_of_pos_left d two_pos) a₀ - snlSolutionPath p q t j =
      pairDim ((1 / 2 : ℝ) • ((a₀ - p j) + (a₀ - q j)) +
        (Real.cos (Real.pi * t) / 2) • ((a₀ - p j) - (a₀ - q j)))
        ((Real.sin (Real.pi * t) / 2) • ((a₀ - p j) - (a₀ - q j))) := by
    rw [← pairDim_zero_right, snlSolutionPath_def, ← pairDim_sub]
    congr 1
    · ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · ext k
      simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [hsub, norm_trig_pairDim_sq]

/-- If `p` and `q` realize the same distance between sensors `i` and `j`, then `snlSolutionPath p q`
preserves that exact distance for every `t : ℝ`. -/
theorem norm_snlSolutionPath_sub_eq {n d : ℕ} {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    {i j : Fin n} (h : ‖p i - p j‖ = ‖q i - q j‖) (t : ℝ) :
    ‖snlSolutionPath p q t i - snlSolutionPath p q t j‖ = ‖p i - p j‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_snlSolutionPath_sub_sq, h]
  ring

/-- If `p` and `q` realize the same distance from `a₀` to sensor `j`, then `snlSolutionPath p q`
preserves that exact distance from `embedDim _ a₀` for every `t : ℝ`. -/
theorem norm_embedDim_sub_snlSolutionPath_eq {n d : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {p q : Fin n → EuclideanSpace ℝ (Fin d)} {j : Fin n}
    (h : ‖a₀ - p j‖ = ‖a₀ - q j‖) (t : ℝ) :
    ‖embedDim (Nat.le_mul_of_pos_left d two_pos) a₀ - snlSolutionPath p q t j‖ = ‖a₀ - p j‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_embedDim_sub_snlSolutionPath_sq, h]
  ring

/-- Every point along `snlSolutionPath p q` solves the `2 * d`-dimensional augmented SNL problem
whenever `p` and `q` solve `P`. -/
theorem snlSolutionPath_isSnlSolution {n m d : ℕ} {P : SnlProblem n m d}
    {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : P.IsSnlSolution p) (hq : P.IsSnlSolution q) (t : ℝ) :
    (P.augmentDim (Nat.le_mul_of_pos_left d two_pos)).IsSnlSolution (snlSolutionPath p q t) := by
  rw [SnlProblem.isSnlSolution_def] at hp hq ⊢
  simp only [SnlProblem.augmentDim_graph, SnlProblem.augmentDim_anchorPos,
    SnlProblem.augmentDim_anchorDist, SnlProblem.augmentDim_sensorDist]
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have hp_e := hp.1 e he
    have hq_e := hq.1 e he
    rw [norm_embedDim_sub_snlSolutionPath_eq (hp_e.trans hq_e.symm) t, hp_e]
  · induction e using Sym2.ind with
    | _ i j =>
      have hp_e : ‖p i - p j‖ = P.sensorDist s(i, j) := by simpa using hp.2 s(i, j) he
      have hq_e : ‖q i - q j‖ = P.sensorDist s(i, j) := by simpa using hq.2 s(i, j) he
      rw [sym2Dist_mk, norm_snlSolutionPath_sub_eq (hp_e.trans hq_e.symm) t, hp_e]

/-- Membership form of `snlSolutionPath_isSnlSolution`: every point of `snlSolutionPath p q`
belongs to the `2 * d`-dimensional solution set `(P.augmentDim _).snlSolutionSet`. -/
theorem snlSolutionPath_mem_snlSolutionSet {n m d : ℕ} {P : SnlProblem n m d}
    {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : P.IsSnlSolution p) (hq : P.IsSnlSolution q) (t : ℝ) :
    snlSolutionPath p q t ∈
      (P.augmentDim (Nat.le_mul_of_pos_left d two_pos)).snlSolutionSet :=
  (SnlProblem.mem_snlSolutionSet_iff _ _).mpr (snlSolutionPath_isSnlSolution hp hq t)

/-- Given two solutions `p` and `q` of a `d`-dimensional SNL problem `P`, `snlSolutionPath p q` is
a smooth (`C^∞`) curve in `2 * d` dimensions (injective on `[0, 1]` when `p ≠ q`) that joins their
embeddings and lies entirely inside `(P.augmentDim _).snlSolutionSet` with constant active edge
lengths. -/
theorem snlSolutionPath_joins_in_snlSolutionSet {n m d : ℕ} {P : SnlProblem n m d}
    {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : P.IsSnlSolution p) (hq : P.IsSnlSolution q) :
    snlSolutionPath p q 0 = (fun i ↦ embedDim (Nat.le_mul_of_pos_left d two_pos) (p i)) ∧
      snlSolutionPath p q 1 = (fun i ↦ embedDim (Nat.le_mul_of_pos_left d two_pos) (q i)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (snlSolutionPath p q) ∧
      (p ≠ q → Set.InjOn (snlSolutionPath p q) (Set.Icc 0 1)) ∧
      (∀ t : ℝ, snlSolutionPath p q t ∈
        (P.augmentDim (Nat.le_mul_of_pos_left d two_pos)).snlSolutionSet) ∧
      snlSolutionPath p q '' Set.Icc 0 1 ⊆
        (P.augmentDim (Nat.le_mul_of_pos_left d two_pos)).snlSolutionSet := by
  refine ⟨snlSolutionPath_zero p q, snlSolutionPath_one p q, contDiff_snlSolutionPath p q,
    injOn_snlSolutionPath, snlSolutionPath_mem_snlSolutionSet hp hq, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact snlSolutionPath_mem_snlSolutionSet hp hq t

/-- If `p₀` is a `d`-dimensional solution of `P` and `p` is a `d'`-dimensional solution of
`P.augmentDim hd'` (`d ≤ d'`), then there exists a smooth (`C^∞`) path in the `2 * d'`-dimensional
solution set joining the embeddings of `p` and `p₀`, which is injective on `[0, 1]` whenever `p` is
distinct from the `d'`-dimensional embedding of `p₀`. -/
theorem exists_smooth_path_joining_highDim_and_true_solution {n m d d' : ℕ}
    {P : SnlProblem n m d} {p₀ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp₀ : P.IsSnlSolution p₀) (hd' : d ≤ d')
    {p : Fin n → EuclideanSpace ℝ (Fin d')}
    (hp : (P.augmentDim hd').IsSnlSolution p) :
    ∃ γ : ℝ → Fin n → EuclideanSpace ℝ (Fin (2 * d')),
      γ 0 = (fun i ↦ embedDim (Nat.le_mul_of_pos_left d' two_pos) (p i)) ∧
      γ 1 = (fun i ↦ embedDim (hd'.trans (Nat.le_mul_of_pos_left d' two_pos)) (p₀ i)) ∧
      ContDiff ℝ (⊤ : ℕ∞) γ ∧
      (p ≠ (fun i ↦ embedDim hd' (p₀ i)) → Set.InjOn γ (Set.Icc 0 1)) ∧
      (∀ t : ℝ, γ t ∈
        (P.augmentDim (hd'.trans (Nat.le_mul_of_pos_left d' two_pos))).snlSolutionSet) ∧
      γ '' Set.Icc 0 1 ⊆
        (P.augmentDim (hd'.trans (Nat.le_mul_of_pos_left d' two_pos))).snlSolutionSet := by
  have hp₀' : (P.augmentDim hd').IsSnlSolution (fun i ↦ embedDim hd' (p₀ i)) :=
    (P.isSnlSolution_augmentDim_embedDim_iff hd' p₀).mpr hp₀
  have hmain := snlSolutionPath_joins_in_snlSolutionSet hp hp₀'
  rw [P.augmentDim_augmentDim hd' (Nat.le_mul_of_pos_left d' two_pos)] at hmain
  refine ⟨snlSolutionPath p (fun i ↦ embedDim hd' (p₀ i)), hmain.1, ?_, hmain.2.2.1,
    hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩
  ext i k
  simp

/-! ### Concrete non-vacuity check: 2-anchor, 1-sensor planar reflection path in `ℝ⁴` -/

/-- The 2-anchor, 1-sensor planar framework with anchors `(-1, 0)` and `(1, 0)`, sensor `(0, 1)`,
and complete sensor-anchor graph. -/
noncomputable def twoAnchorOneSensorFramework : SnlFramework 1 2 2 where
  graph := completeBipartiteGraph (Fin 1) (Fin 2)
  no_anchor_adj := by simp [isSensorAnchorGraph_iff]
  sensorPos := fun _ ↦ vec2 0 1
  anchorPos := ![vec2 (-1) 0, vec2 1 0]

/-- Non-vacuity benchmark witnessing two distinct planar solutions `p = (0, 1)` and `q = (0, -1)`
of `twoAnchorOneSensorFramework.toSnlProblem` connected by an injective smooth path inside the
4-dimensional solution set `(P.augmentDim _).snlSolutionSet`. -/
theorem snlSolutionPath_twoAnchorOneSensor_example :
    let P := twoAnchorOneSensorFramework.toSnlProblem
    let p : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 0 1
    let q : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 0 (-1)
    P.IsSnlSolution p ∧ P.IsSnlSolution q ∧ p ≠ q ∧
      Set.InjOn (snlSolutionPath p q) (Set.Icc 0 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (snlSolutionPath p q) ∧
      (∀ t : ℝ, snlSolutionPath p q t ∈
        (P.augmentDim (Nat.le_mul_of_pos_left 2 two_pos)).snlSolutionSet) := by
  intro P p q
  have hp : P.IsSnlSolution p := twoAnchorOneSensorFramework.isSnlSolution_toSnlProblem_sensorPos
  have hq : P.IsSnlSolution q := by
    rw [SnlProblem.isSnlSolution_iff_adj]
    refine ⟨fun i j _ ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · change ‖vec2 (-1) 0 - vec2 0 (-1)‖ = ‖vec2 (-1) 0 - vec2 0 1‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sub_sq, norm_vec2_sub_sq]
        norm_num
      · change ‖vec2 1 0 - vec2 0 (-1)‖ = ‖vec2 1 0 - vec2 0 1‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec2_sub_sq, norm_vec2_sub_sq]
        norm_num
    · simp [P, twoAnchorOneSensorFramework] at hij
  have hpq : p ≠ q := by
    intro heq
    have h1 := congrArg (fun f : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦ f 0 1) heq
    simp only [p, q, vec2_one] at h1
    norm_num at h1
  have hjoin := snlSolutionPath_joins_in_snlSolutionSet hp hq
  exact ⟨hp, hq, hpq, hjoin.2.2.2.1 hpq, hjoin.2.2.1, hjoin.2.2.2.2.1⟩

/-! ### Max-Cut second-order SDP augmentation and Goemans–Williamson hyperplane rounding -/

/-- Binary Max-Cut feasibility condition requiring every vertex spin `b i` to have unit magnitude
`|b i| = 1`. -/
def IsMaxCutSign {M : ℕ} (b : Fin M → ℝ) : Prop :=
  ∀ i, |b i| = 1

/-- Definitional unfolding of `Papers.arxiv_2308_02278.IsMaxCutSign`. -/
theorem isMaxCutSign_def {M : ℕ} (b : Fin M → ℝ) :
    IsMaxCutSign b = ∀ i, |b i| = 1 :=
  rfl

@[simp, grind =]
theorem isMaxCutSign_iff {M : ℕ} {b : Fin M → ℝ} :
    IsMaxCutSign b ↔ ∀ i, |b i| = 1 :=
  Iff.rfl

/-- Every coordinate of a Max-Cut sign vector satisfies `b i * b i = 1`. -/
theorem IsMaxCutSign.mul_self {M : ℕ} {b : Fin M → ℝ} (hb : IsMaxCutSign b) (i : Fin M) :
    b i * b i = 1 := by
  rw [← sq, ← sq_abs, hb i, one_pow]

/-- Objective function `(1 / 2) * ∑_{i < j} r i j * (1 - b i * b j)` of the binary Max-Cut
problem. -/
noncomputable def maxCutObj {M : ℕ} (r : Fin M → Fin M → ℝ) (b : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), r i j * (1 - b i * b j)

/-- Definitional unfolding of `Papers.arxiv_2308_02278.maxCutObj`. -/
theorem maxCutObj_def {M : ℕ} (r : Fin M → Fin M → ℝ) (b : Fin M → ℝ) :
    maxCutObj r b =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), r i j * (1 - b i * b j) :=
  rfl

/-- Feasibility predicate for the second-order positive semidefinite relaxation of Max-Cut: unit
diagonal entries `B i i = 1` and positive semidefiniteness `B.PosSemidef`. -/
def IsMaxCutSdpFeasible {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  (∀ i, B i i = 1) ∧ B.PosSemidef

/-- Definitional unfolding of `Papers.arxiv_2308_02278.IsMaxCutSdpFeasible`. -/
theorem isMaxCutSdpFeasible_def {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    IsMaxCutSdpFeasible B = ((∀ i, B i i = 1) ∧ B.PosSemidef) :=
  rfl

@[simp, grind =]
theorem isMaxCutSdpFeasible_iff {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} :
    IsMaxCutSdpFeasible B ↔ (∀ i, B i i = 1) ∧ B.PosSemidef :=
  Iff.rfl

/-- Objective function `(1 / 2) * ∑_{i < j} r i j * (1 - B i j)` of the second-order SDP
relaxation of Max-Cut. -/
noncomputable def maxCutSdpObj {M : ℕ} (r : Fin M → Fin M → ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), r i j * (1 - B i j)

/-- Definitional unfolding of `Papers.arxiv_2308_02278.maxCutSdpObj`. -/
theorem maxCutSdpObj_def {M : ℕ} (r : Fin M → Fin M → ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) :
    maxCutSdpObj r B =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), r i j * (1 - B i j) :=
  rfl

/-- The feasible set `{B | IsMaxCutSdpFeasible B}` of the Max-Cut SDP relaxation is convex. -/
theorem convex_maxCutSdpFeasibleSet {M : ℕ} :
    Convex ℝ {B : Matrix (Fin M) (Fin M) ℝ | IsMaxCutSdpFeasible B} := by
  rintro B₁ ⟨hdiag₁, hpsd₁⟩ B₂ ⟨hdiag₂, hpsd₂⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, (hpsd₁.smul ha).add (hpsd₂.smul hb)⟩
  simp [hdiag₁ i, hdiag₂ i, hab]

private theorem maxCutSdpObj_affine_combo {M : ℕ} (r : Fin M → Fin M → ℝ)
    (B₁ B₂ : Matrix (Fin M) (Fin M) ℝ) {a b : ℝ} (hab : a + b = 1) :
    maxCutSdpObj r (a • B₁ + b • B₂) = a * maxCutSdpObj r B₁ + b * maxCutSdpObj r B₂ := by
  rw [maxCutSdpObj_def, maxCutSdpObj_def, maxCutSdpObj_def]
  have hpoint : ∀ i j : Fin M,
      r i j * (1 - (a • B₁ + b • B₂) i j) =
        a * (r i j * (1 - B₁ i j)) + b * (r i j * (1 - B₂ i j)) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      r i j * (1 - (a * B₁ i j + b * B₂ i j)) =
          r i j * ((a + b) - (a * B₁ i j + b * B₂ i j)) := by rw [hab]
      _ = a * (r i j * (1 - B₁ i j)) + b * (r i j * (1 - B₂ i j)) := by ring
  calc
    (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·),
        r i j * (1 - (a • B₁ + b • B₂) i j) =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·),
        (a * (r i j * (1 - B₁ i j)) + b * (r i j * (1 - B₂ i j))) := by
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpoint i j
    _ = a * ((1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·),
          r i j * (1 - B₁ i j)) +
        b * ((1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·),
          r i j * (1 - B₂ i j)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- The Max-Cut SDP objective `maxCutSdpObj r` is concave on `Set.univ` (hence maximizing it over
the convex SDP feasible set is a convex optimization problem). -/
theorem concaveOn_maxCutSdpObj {M : ℕ} (r : Fin M → Fin M → ℝ) :
    ConcaveOn ℝ Set.univ (maxCutSdpObj r) := by
  refine ⟨convex_univ, fun B₁ _ B₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, maxCutSdpObj_affine_combo r B₁ B₂ hab, le_refl]

/-- Equivalently, the negated Max-Cut SDP objective `fun B ↦ -maxCutSdpObj r B` is convex on
`Set.univ`. -/
theorem convexOn_neg_maxCutSdpObj {M : ℕ} (r : Fin M → Fin M → ℝ) :
    ConvexOn ℝ Set.univ (fun B ↦ -maxCutSdpObj r B) :=
  (concaveOn_maxCutSdpObj r).neg

/-- Rank-one second-order lifting `b ↦ b bᵀ` (`Matrix.vecMulVec b b`) from vectors in `Fin M → ℝ`
to `M × M` matrices. -/
def maxCutLift {M : ℕ} (b : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.vecMulVec b b

/-- Definitional unfolding of `Papers.arxiv_2308_02278.maxCutLift`. -/
theorem maxCutLift_def {M : ℕ} (b : Fin M → ℝ) :
    maxCutLift b = Matrix.vecMulVec b b :=
  rfl

@[simp, grind =]
theorem maxCutLift_apply {M : ℕ} (b : Fin M → ℝ) (i j : Fin M) :
    maxCutLift b i j = b i * b j :=
  Matrix.vecMulVec_apply b b i j

/-- Every binary Max-Cut sign vector `b` lifts via `maxCutLift` to an SDP-feasible matrix. -/
theorem isMaxCutSdpFeasible_maxCutLift {M : ℕ} {b : Fin M → ℝ} (hb : IsMaxCutSign b) :
    IsMaxCutSdpFeasible (maxCutLift b) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp [hb.mul_self i]
  · rw [maxCutLift_def]
    simpa using Matrix.posSemidef_vecMulVec_self_star b

/-- Evaluating the SDP objective on the rank-one lift `maxCutLift b` recovers the original Max-Cut
objective `maxCutObj r b`. -/
@[simp]
theorem maxCutSdpObj_maxCutLift {M : ℕ} (r : Fin M → Fin M → ℝ) (b : Fin M → ℝ) :
    maxCutSdpObj r (maxCutLift b) = maxCutObj r b := by
  simp [maxCutSdpObj_def, maxCutObj_def]

/-- Cholesky/Gram factorization of a Max-Cut SDP-feasible matrix: if `IsMaxCutSdpFeasible B`, there
exists `F : Matrix (Fin M) (Fin M) ℝ` with `B = Fᵀ * F` whose columns have unit Euclidean dot
product. -/
theorem exists_transpose_mul_self_of_isMaxCutSdpFeasible {M : ℕ}
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : IsMaxCutSdpFeasible B) :
    ∃ F : Matrix (Fin M) (Fin M) ℝ,
      B = Fᵀ * F ∧ ∀ j : Fin M, dotProduct (F.col j) (F.col j) = 1 := by
  open scoped MatrixOrder in
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.2.nonneg
  have hBF : B = Fᵀ * F := by
    simpa [Matrix.star_eq_conjTranspose] using hF
  refine ⟨F, hBF, fun j ↦ ?_⟩
  have hdiag := hB.1 j
  rw [hBF, Matrix.mul_apply] at hdiag
  simpa [dotProduct, Matrix.col] using hdiag

/-- Every entry of a Max-Cut SDP-feasible matrix satisfies `|B i j| ≤ 1`. -/
theorem abs_entry_le_one_of_isMaxCutSdpFeasible {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : IsMaxCutSdpFeasible B) (i j : Fin M) : |B i j| ≤ 1 := by
  obtain ⟨F, rfl, _⟩ := exists_transpose_mul_self_of_isMaxCutSdpFeasible hB
  have hii : ∑ k : Fin M, F k i * F k i = 1 := by
    simpa [Matrix.mul_apply] using hB.1 i
  have hjj : ∑ k : Fin M, F k j * F k j = 1 := by
    simpa [Matrix.mul_apply] using hB.1 j
  have hij : (Fᵀ * F) i j = ∑ k : Fin M, F k i * F k j := by
    simp [Matrix.mul_apply]
  have hsub_nn : 0 ≤ ∑ k : Fin M, (F k i - F k j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hadd_nn : 0 ≤ ∑ k : Fin M, (F k i + F k j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsub_eq : ∑ k : Fin M, (F k i - F k j) ^ 2 = 2 - 2 * (Fᵀ * F) i j := by
    calc
      ∑ k : Fin M, (F k i - F k j) ^ 2 =
          ∑ k : Fin M, (F k i * F k i + F k j * F k j - 2 * (F k i * F k j)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k : Fin M, F k i * F k i) + (∑ k : Fin M, F k j * F k j) -
          2 * (∑ k : Fin M, F k i * F k j) := by
        simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 - 2 * (Fᵀ * F) i j := by
        rw [hii, hjj, hij]
        ring
  have hadd_eq : ∑ k : Fin M, (F k i + F k j) ^ 2 = 2 + 2 * (Fᵀ * F) i j := by
    calc
      ∑ k : Fin M, (F k i + F k j) ^ 2 =
          ∑ k : Fin M, (F k i * F k i + F k j * F k j + 2 * (F k i * F k j)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k : Fin M, F k i * F k i) + (∑ k : Fin M, F k j * F k j) +
          2 * (∑ k : Fin M, F k i * F k j) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 + 2 * (Fᵀ * F) i j := by
        rw [hii, hjj, hij]
        ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The image of the Max-Cut SDP feasible set under `maxCutSdpObj r` is bounded above. -/
theorem bddAbove_image_maxCutSdpObj {M : ℕ} (r : Fin M → Fin M → ℝ) :
    BddAbove (maxCutSdpObj r '' {B : Matrix (Fin M) (Fin M) ℝ | IsMaxCutSdpFeasible B}) := by
  refine ⟨∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), |r i j|, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [maxCutSdpObj_def]
  have hterm : ∀ i j : Fin M, r i j * (1 - B i j) ≤ 2 * |r i j| := by
    intro i j
    have habs : |1 - B i j| ≤ 2 := by
      have h1 : |1 - B i j| ≤ |(1 : ℝ)| + |B i j| := abs_sub 1 (B i j)
      have h2 := abs_entry_le_one_of_isMaxCutSdpFeasible hB i j
      norm_num at h1
      linarith
    calc
      r i j * (1 - B i j) ≤ |r i j * (1 - B i j)| := le_abs_self _
      _ = |r i j| * |1 - B i j| := abs_mul _ _
      _ ≤ |r i j| * 2 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = 2 * |r i j| := by ring
  have hsum : ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), r i j * (1 - B i j) ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), 2 * |r i j| :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have htwo : (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), 2 * |r i j| =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), |r i j| := by
    simp only [← Finset.mul_sum]
    ring
  linarith

/-- The optimal value of the second-order Max-Cut SDP relaxation upper-bounds the cut value of
every feasible binary sign vector `b`. -/
theorem maxCutObj_le_sSup_maxCutSdpObj {M : ℕ} (r : Fin M → Fin M → ℝ) {b : Fin M → ℝ}
    (hb : IsMaxCutSign b) :
    maxCutObj r b ≤
      sSup (maxCutSdpObj r '' {B : Matrix (Fin M) (Fin M) ℝ | IsMaxCutSdpFeasible B}) := by
  rw [← maxCutSdpObj_maxCutLift r b]
  exact le_csSup (bddAbove_image_maxCutSdpObj r)
    ⟨maxCutLift b, isMaxCutSdpFeasible_maxCutLift hb, rfl⟩

/-- Goemans–Williamson hyperplane rounding map sending a matrix factor `F` and hyperplane normal
`v : Fin M → ℝ` to the binary sign vector `j ↦ 1` if `0 ≤ dotProduct (F.col j) v` and `-1`
otherwise. -/
noncomputable def gwHyperplaneRound {M : ℕ} (F : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ)
    (j : Fin M) : ℝ :=
  if 0 ≤ dotProduct (F.col j) v then 1 else -1

/-- Definitional unfolding of `Papers.arxiv_2308_02278.gwHyperplaneRound`. -/
theorem gwHyperplaneRound_def {M : ℕ} (F : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ)
    (j : Fin M) :
    gwHyperplaneRound F v j = if 0 ≤ dotProduct (F.col j) v then 1 else -1 :=
  rfl

/-- Goemans–Williamson hyperplane rounding always produces a feasible binary Max-Cut sign vector
for any factor `F` and normal vector `v`. -/
theorem isMaxCutSign_gwHyperplaneRound {M : ℕ} (F : Matrix (Fin M) (Fin M) ℝ)
    (v : Fin M → ℝ) : IsMaxCutSign (gwHyperplaneRound F v) := by
  intro j
  rw [gwHyperplaneRound_def]
  split_ifs <;> norm_num

/-- Complete Goemans–Williamson warm-start/rounding translation from the second-order SDP
relaxation back to the binary Max-Cut feasible set: every SDP-feasible matrix `B` admits a
factorization `B = Fᵀ * F` with unit-norm columns such that for every hyperplane normal `v`,
`gwHyperplaneRound F v` is a feasible binary cut upper-bounded by the SDP optimum. -/
theorem exists_factorization_and_gwHyperplaneRound_feasible {M : ℕ}
    (r : Fin M → Fin M → ℝ) {B : Matrix (Fin M) (Fin M) ℝ} (hB : IsMaxCutSdpFeasible B) :
    ∃ F : Matrix (Fin M) (Fin M) ℝ,
      B = Fᵀ * F ∧
      (∀ j : Fin M, dotProduct (F.col j) (F.col j) = 1) ∧
      ∀ v : Fin M → ℝ,
        IsMaxCutSign (gwHyperplaneRound F v) ∧
        maxCutObj r (gwHyperplaneRound F v) ≤
          sSup (maxCutSdpObj r '' {B' : Matrix (Fin M) (Fin M) ℝ | IsMaxCutSdpFeasible B'}) := by
  obtain ⟨F, hBF, hunit⟩ := exists_transpose_mul_self_of_isMaxCutSdpFeasible hB
  refine ⟨F, hBF, hunit, fun v ↦ ⟨isMaxCutSign_gwHyperplaneRound F v,
    maxCutObj_le_sSup_maxCutSdpObj r (isMaxCutSign_gwHyperplaneRound F v)⟩⟩

end Papers.arxiv_2308_02278
