module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.MultilinearKernel
public import Papers.arxiv_2304_08755.SteinWeissKernel

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Horizontally Invariant Kernels and Auxiliary Bounds on $\mathbb{H}^n$

Definitions, symmetry/homogeneity properties, and `H^\infty_1` boundedness lemmas supporting
`Papers/arxiv_2304_08755/KernelCounterexamples.lean`:

1. `horizIsomMap`: horizontal linear isometry action `(η.x, η.y, η.τ) ↦ (U₁ η.x, U₂ η.y, η.τ)`
   on `HeisenbergGroupN n`, subsuming diagonal `SO(n)` invariance (`U₁ = U₂ = soEquiv R`).
2. `soInvariantVerticalKernel`: continuous away from the origin, nonnegative, Carnot
   `-mQ`-homogeneous, and `O(n) × O(n)` horizontally invariant with `H_m = 0`, together with its
   `H^\infty_1 → H^\infty_1` boundedness `soInvariantVerticalKernel_bounded_one`.
3. `soInvariantUnboundedKernel`: nonnegative, Carnot `-mQ`-homogeneous, and `O(n) × O(n)`
   horizontally invariant kernel with `H_m = 0`.
4. Helper bounds `volume_open_pos_heisenberg`, `le_heisenbergWeightedNorm_of_forall_mem_open`, and
   `koranyiRadial_sharpConst_pos`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

/-! ### 1. Horizontal `O(n) × O(n)` Isometries and Diagonal `SO(n)` Action -/

/-- Horizontal linear isometry action `(η.x, η.y, η.τ) ↦ (U₁ η.x, U₂ η.y, η.τ)` on
`HeisenbergGroupN n`, preserving the Korányi norm `|·|_h` and Carnot dilations while subsuming
the diagonal `SO(n)` action (`U₁ = U₂ = soEquiv R`). -/
@[expose] noncomputable def horizIsomMap {n : ℕ}
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (η : HeisenbergGroupN n) : HeisenbergGroupN n :=
  ⟨U₁ η.x, U₂ η.y, η.τ⟩

/-- Definitional unfolding of `horizIsomMap`. -/
theorem horizIsomMap_def {n : ℕ}
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (η : HeisenbergGroupN n) :
    horizIsomMap U₁ U₂ η = ⟨U₁ η.x, U₂ η.y, η.τ⟩ :=
  rfl

/-- `horizIsomMap` preserves the central coordinate `τ`. -/
@[simp]
theorem horizIsomMap_τ {n : ℕ}
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (η : HeisenbergGroupN n) :
    (horizIsomMap U₁ U₂ η).τ = η.τ :=
  rfl

/-- `horizIsomMap` preserves the Korányi norm. -/
@[simp]
theorem koranyiNorm_horizIsomMap {n : ℕ}
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (η : HeisenbergGroupN n) :
    HeisenbergGroupN.koranyiNorm (horizIsomMap U₁ U₂ η) =
      HeisenbergGroupN.koranyiNorm η := by
  simp [HeisenbergGroupN.koranyiNorm_def, horizIsomMap]

/-- `horizIsomMap` fixes the group identity `1`. -/
@[simp]
theorem horizIsomMap_eq_one_iff {n : ℕ}
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (η : HeisenbergGroupN n) :
    horizIsomMap U₁ U₂ η = 1 ↔ η = 1 := by
  rw [← HeisenbergGroupN.koranyiNorm_eq_zero_iff, ← HeisenbergGroupN.koranyiNorm_eq_zero_iff,
    koranyiNorm_horizIsomMap]

/-! ### 2. Smooth-Away-From-Origin Vertical-Weighted Kernel -/

/-- Continuous vertical-weighted kernel
`K(x, y) = x.τ^2 * (|x|_h^4 + ∑ i, |y_i|_h^4)^{-m Q / 4 - 1}` away from `(1, fun _ ↦ 1)`:
nonnegative, continuous away from the origin, Carnot `-m Q`-homogeneous, and `O(n) × O(n)`
horizontally invariant with `H_m = 0 < ∞`. -/
@[expose] noncomputable def soInvariantVerticalKernel {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) : ℝ := by
  classical
  exact if x = 1 ∧ ∀ i : Fin m, y i = 1 then 0
    else x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
      ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4 - 1)

/-- Definitional unfolding of `soInvariantVerticalKernel`. -/
theorem soInvariantVerticalKernel_def {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantVerticalKernel m x y = by
      classical
      exact if x = 1 ∧ ∀ i : Fin m, y i = 1 then 0
        else x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4 - 1) :=
  rfl

/-- Evaluation of `soInvariantVerticalKernel` away from `(1, fun _ ↦ 1)`. -/
theorem soInvariantVerticalKernel_of_ne {n : ℕ} (m : ℕ)
    {x : HeisenbergGroupN n} {y : Fin m → HeisenbergGroupN n}
    (h : ¬(x = 1 ∧ ∀ i : Fin m, y i = 1)) :
    soInvariantVerticalKernel m x y =
      x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4 - 1) := by
  classical
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

/-- Nonnegativity of `soInvariantVerticalKernel`. -/
theorem soInvariantVerticalKernel_nonneg {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    0 ≤ soInvariantVerticalKernel m x y := by
  classical
  dsimp only [soInvariantVerticalKernel]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)

/-- Continuity of `soInvariantVerticalKernel` away from `(1, fun _ ↦ 1)`. -/
theorem soInvariantVerticalKernel_continuousOn {n m : ℕ} :
    ContinuousOn
      (fun p : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) ↦
        soInvariantVerticalKernel m p.1 p.2)
      {p | ¬(p.1 = 1 ∧ ∀ i : Fin m, p.2 i = 1)} := by
  classical
  have hcont_norm : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
    have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
      ext η; rw [HeisenbergGroupN.dist_one_right]
    rw [heq]; exact continuous_id.dist continuous_const
  have hcont_τ : Continuous (fun η : HeisenbergGroupN n ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hcont_base : Continuous (fun p : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) ↦
      HeisenbergGroupN.koranyiNorm p.1 ^ 4 +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4) := by
    refine ((hcont_norm.comp continuous_fst).pow 4).add ?_
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hcont_norm.comp ((continuous_apply a).comp continuous_snd)).pow 4).add ih
  intro p hp
  have hpos : 0 < HeisenbergGroupN.koranyiNorm p.1 ^ 4 +
      ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4 := by
    by_contra hle; push Not at hle
    have hnn2 : ∀ i : Fin m, 0 ≤ HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4 := fun i ↦
      pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) 4
    have hsum_nn : 0 ≤ ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4 :=
      Finset.sum_nonneg fun i _ ↦ hnn2 i
    have hx0 : HeisenbergGroupN.koranyiNorm p.1 ^ 4 = 0 := by
      linarith [pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg p.1) 4]
    have hy0 : ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4 = 0 := by
      linarith [pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg p.1) 4]
    have hx1 : p.1 = 1 := HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp
      ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hx0)
    have hy1 : ∀ i : Fin m, p.2 i = 1 := fun i ↦
      HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn2 j)).mp hy0 i (Finset.mem_univ i)))
    exact hp ⟨hx1, hy1⟩
  have hcont_at : ContinuousAt (fun q : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) ↦
      q.1.τ ^ 2 * (HeisenbergGroupN.koranyiNorm q.1 ^ 4 +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (q.2 i) ^ 4) ^ (-(m : ℝ) * homDim n / 4 - 1))
      p :=
    ((hcont_τ.comp continuous_fst).pow 2).continuousAt.mul
      (ContinuousAt.rpow_const hcont_base.continuousAt (Or.inl hpos.ne'))
  have hopen : IsOpen {q : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) |
      ¬(q.1 = 1 ∧ ∀ i : Fin m, q.2 i = 1)} := by
    have heq : {q : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) |
        ¬(q.1 = 1 ∧ ∀ i : Fin m, q.2 i = 1)} = {(1, fun _ ↦ 1)}ᶜ := by
      ext q; simp [Prod.ext_iff, funext_iff]
    rw [heq]; exact isClosed_singleton.isOpen_compl
  refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hp)] with q hq
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hq
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Carnot dilation homogeneity of degree `-m * homDim n` for `soInvariantVerticalKernel`. -/
theorem soInvariantVerticalKernel_homog_dilation {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantVerticalKernel m (HeisenbergGroupN.dilation r x)
        (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
      r ^ (-(m : ℝ) * homDim n) * soInvariantVerticalKernel m x y := by
  classical
  have hdil_eq_one : ∀ η : HeisenbergGroupN n, HeisenbergGroupN.dilation r η = 1 ↔ η = 1 := by
    intro η
    rw [← HeisenbergGroupN.koranyiNorm_eq_zero_iff, ← HeisenbergGroupN.koranyiNorm_eq_zero_iff,
      HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hr.ne', fun h ↦ Or.inr h⟩
  have hcond : (HeisenbergGroupN.dilation r x = 1 ∧
      ∀ i : Fin m, HeisenbergGroupN.dilation r (y i) = 1) ↔
      (x = 1 ∧ ∀ i : Fin m, y i = 1) := by simp only [hdil_eq_one]
  dsimp only [soInvariantVerticalKernel]
  by_cases h0 : x = 1 ∧ ∀ i : Fin m, y i = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr h0) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) h0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    have hsum : HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r x) ^ 4 +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (y i)) ^ 4 =
        r ^ 4 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) := by
      simp only [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_pow, ← Finset.mul_sum]
      ring
    rw [HeisenbergGroupN.dilation_τ, hsum, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast r 4, ← Real.rpow_mul hr.le]
    have hpow4 : (r ^ 2 * x.τ) ^ 2 = r ^ (4 : ℝ) * x.τ ^ 2 := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast r 4]; norm_num
    have hexp : r ^ (4 : ℝ) * r ^ (((4 : ℕ) : ℝ) * (-(m : ℝ) * homDim n / 4 - 1)) =
        r ^ (-(m : ℝ) * homDim n) := by
      rw [← Real.rpow_add hr]; congr 1; push_cast; ring
    rw [hpow4]
    calc r ^ (4 : ℝ) * x.τ ^ 2 * (r ^ (((4 : ℕ) : ℝ) * (-(m : ℝ) * homDim n / 4 - 1)) *
          (HeisenbergGroupN.koranyiNorm x ^ 4 +
            ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ (-(m : ℝ) * homDim n / 4 - 1))
        = (r ^ (4 : ℝ) * r ^ (((4 : ℕ) : ℝ) * (-(m : ℝ) * homDim n / 4 - 1))) *
            (x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
              ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^
                (-(m : ℝ) * homDim n / 4 - 1)) := by ring
      _ = _ := by rw [hexp]

/-- Horizontal `O(n) × O(n)` invariance of `soInvariantVerticalKernel`. -/
theorem soInvariantVerticalKernel_horizIsom {n : ℕ} (m : ℕ)
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantVerticalKernel m (horizIsomMap U₁ U₂ x)
        (fun i ↦ horizIsomMap U₁ U₂ (y i)) =
      soInvariantVerticalKernel m x y := by
  classical
  simp only [soInvariantVerticalKernel, horizIsomMap_eq_one_iff, horizIsomMap_τ,
    koranyiNorm_horizIsomMap]

/-- Diagonal `SO(n)` invariance of `soInvariantVerticalKernel` (`main.tex:136`). -/
theorem soInvariantVerticalKernel_so {n : ℕ} (m : ℕ)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantVerticalKernel m (horizIsomMap (soEquiv R) (soEquiv R) x)
        (fun i ↦ horizIsomMap (soEquiv R) (soEquiv R) (y i)) =
      soInvariantVerticalKernel m x y :=
  soInvariantVerticalKernel_horizIsom m (soEquiv R) (soEquiv R) x y

/-- `soInvariantVerticalKernel m` vanishes identically at `e₁ = koranyiUnitE1 hn`, so its formal
sharp constant `H_m` is `0`. -/
@[simp]
theorem soInvariantVerticalKernel_koranyiUnitE1 {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (y : Fin m → HeisenbergGroupN n) :
    soInvariantVerticalKernel m (koranyiUnitE1 hn) y = 0 := by
  classical
  dsimp only [soInvariantVerticalKernel]
  rw [koranyiUnitE1_τ]
  simp

/-! ### 3. Unbounded `O(n) × O(n)`-Invariant Kernel at `α = 1 < Q` -/

/-- A nonnegative, Carnot `-m Q`-homogeneous, `O(n) × O(n)` horizontally invariant kernel with
`H_m = 0 < ∞` for which `multilinearIntegralOp 1` maps `extremalPowerFun 1 1 ∈ H^\infty_1`
outside `H^\infty_1`. -/
@[expose] noncomputable def soInvariantUnboundedKernel {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) : ℝ := by
  classical
  exact if ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 = 0 then 0
    else (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
      Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) * koranyiRadialKernel m x y

/-- Definitional unfolding of `soInvariantUnboundedKernel`. -/
theorem soInvariantUnboundedKernel_def {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantUnboundedKernel m x y = by
      classical
      exact if ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 = 0 then 0
        else (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
          Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) * koranyiRadialKernel m x y :=
  rfl

/-- Evaluation of `soInvariantUnboundedKernel` when `‖x.x‖^2 + ‖x.y‖^2 ≠ 0`. -/
theorem soInvariantUnboundedKernel_of_ne {n : ℕ} (m : ℕ)
    {x : HeisenbergGroupN n} (hx : ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 ≠ 0)
    (y : Fin m → HeisenbergGroupN n) :
    soInvariantUnboundedKernel m x y =
      (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
        Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) * koranyiRadialKernel m x y := by
  classical
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx

/-- Nonnegativity of `soInvariantUnboundedKernel`. -/
theorem soInvariantUnboundedKernel_nonneg {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    0 ≤ soInvariantUnboundedKernel m x y := by
  classical
  dsimp only [soInvariantUnboundedKernel]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (div_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) 3)
        (Real.sqrt_nonneg _))) ?_
    rw [koranyiRadialKernel_def]
    split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (by positivity) _]

/-- Carnot dilation homogeneity of degree `-m * homDim n` for `soInvariantUnboundedKernel`. -/
theorem soInvariantUnboundedKernel_homog_dilation {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantUnboundedKernel m (HeisenbergGroupN.dilation r x)
        (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
      r ^ (-(m : ℝ) * homDim n) * soInvariantUnboundedKernel m x y := by
  classical
  have hrad_hom : koranyiRadialKernel m (HeisenbergGroupN.dilation r x)
      (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
      r ^ (-(m : ℝ) * homDim n) * koranyiRadialKernel m x y := by
    have hdil_eq_one : ∀ η : HeisenbergGroupN n, HeisenbergGroupN.dilation r η = 1 ↔ η = 1 := by
      intro η
      rw [← HeisenbergGroupN.koranyiNorm_eq_zero_iff, ← HeisenbergGroupN.koranyiNorm_eq_zero_iff,
        HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left hr.ne', fun h ↦ Or.inr h⟩
    have hcond : (HeisenbergGroupN.dilation r x = 1 ∧
        ∀ i : Fin m, HeisenbergGroupN.dilation r (y i) = 1) ↔
        (x = 1 ∧ ∀ i : Fin m, y i = 1) := by simp only [hdil_eq_one]
    rw [koranyiRadialKernel_def, koranyiRadialKernel_def]
    by_cases h0 : x = 1 ∧ ∀ i : Fin m, y i = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr h0) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      have hsum : HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r x) ^ 4 +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (y i)) ^ 4 =
          r ^ 4 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
            ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 4) := by
        simp only [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_pow,
          ← Finset.mul_sum]
        ring
      rw [hsum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 4,
        ← Real.rpow_mul hr.le]
      congr 2; norm_num; ring
  have hxy : ‖(HeisenbergGroupN.dilation r x).x‖ ^ 2 +
      ‖(HeisenbergGroupN.dilation r x).y‖ ^ 2 =
      r ^ 2 * (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2) := by
    simp only [HeisenbergGroupN.dilation_x, HeisenbergGroupN.dilation_y, norm_smul,
      Real.norm_of_nonneg hr.le, mul_pow]
    ring
  have hcond : (‖(HeisenbergGroupN.dilation r x).x‖ ^ 2 +
      ‖(HeisenbergGroupN.dilation r x).y‖ ^ 2 = 0) ↔
      (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 = 0) := by
    rw [hxy, mul_eq_zero, or_iff_right (pow_ne_zero 2 hr.ne')]
  dsimp only [soInvariantUnboundedKernel]
  by_cases hx0 : ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hx0) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h), mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hx0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), hrad_hom, hxy,
      HeisenbergGroupN.dilation_τ, HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have hpow : (r ^ 2 * x.τ) ^ 2 / ((r * HeisenbergGroupN.koranyiNorm x) ^ 3 *
        (r * Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) =
        x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
          Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2)) := by
      have hr4 : (r ^ 2 * x.τ) ^ 2 = r ^ 4 * x.τ ^ 2 := by ring
      have hden : (r * HeisenbergGroupN.koranyiNorm x) ^ 3 *
          (r * Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2)) =
          r ^ 4 * (HeisenbergGroupN.koranyiNorm x ^ 3 *
            Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2)) := by ring
      rw [hr4, hden]
      by_cases hxn : HeisenbergGroupN.koranyiNorm x = 0
      · simp [hxn]
      · have hsq_pos : 0 < ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hx0)
        have hrt : Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
        field_simp [hr.ne', hxn, hrt]
    rw [hpow, mul_left_comm]

/-- Horizontal `O(n) × O(n)` invariance of `soInvariantUnboundedKernel`. -/
theorem soInvariantUnboundedKernel_horizIsom {n : ℕ} (m : ℕ)
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantUnboundedKernel m (horizIsomMap U₁ U₂ x)
        (fun i ↦ horizIsomMap U₁ U₂ (y i)) =
      soInvariantUnboundedKernel m x y := by
  classical
  have hrad : koranyiRadialKernel m (horizIsomMap U₁ U₂ x) (fun i ↦ horizIsomMap U₁ U₂ (y i)) =
      koranyiRadialKernel m x y := by
    simp only [koranyiRadialKernel_def, horizIsomMap_eq_one_iff, koranyiNorm_horizIsomMap]
  dsimp only [soInvariantUnboundedKernel]
  have hxy : ‖(horizIsomMap U₁ U₂ x).x‖ ^ 2 + ‖(horizIsomMap U₁ U₂ x).y‖ ^ 2 =
      ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 := by
    change ‖U₁ x.x‖ ^ 2 + ‖U₂ x.y‖ ^ 2 = ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2
    rw [U₁.norm_map, U₂.norm_map]
  simp only [hxy, horizIsomMap_τ, koranyiNorm_horizIsomMap, hrad]

/-- Diagonal `SO(n)` invariance of `soInvariantUnboundedKernel`. -/
theorem soInvariantUnboundedKernel_so {n : ℕ} (m : ℕ)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    soInvariantUnboundedKernel m (horizIsomMap (soEquiv R) (soEquiv R) x)
        (fun i ↦ horizIsomMap (soEquiv R) (soEquiv R) (y i)) =
      soInvariantUnboundedKernel m x y :=
  soInvariantUnboundedKernel_horizIsom m (soEquiv R) (soEquiv R) x y

/-- `soInvariantUnboundedKernel m` vanishes identically at `e₁ = koranyiUnitE1 hn`, so its
formal sharp constant `H_m` is `0`. -/
@[simp]
theorem soInvariantUnboundedKernel_koranyiUnitE1 {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (y : Fin m → HeisenbergGroupN n) :
    soInvariantUnboundedKernel m (koranyiUnitE1 hn) y = 0 := by
  classical
  dsimp only [soInvariantUnboundedKernel]
  rw [koranyiUnitE1_τ]
  simp

/-! ### 4. Shared Measure, Integrability, and `H^\infty_1` Helpers -/

section Helpers

private instance instSigmaFiniteVolumeHeisenbergHK (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private lemma continuous_koranyiNorm_hk {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η; rw [HeisenbergGroupN.dist_one_right]
  rw [heq]; exact continuous_id.dist continuous_const

private lemma continuous_τ_hk {n : ℕ} : Continuous (fun η : HeisenbergGroupN n ↦ η.τ) :=
  continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)

private lemma ae_koranyiNorm_ne_one_hk {n : ℕ} :
    ∀ᵐ η : HeisenbergGroupN n ∂volume, η ≠ 1 := by
  rw [ae_iff, show {a : HeisenbergGroupN n | ¬a ≠ 1} = {1} by ext η; simp, measure_singleton]

private lemma ae_pi_coord_ne_one_hk {n m : ℕ} :
    ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume, ∀ i : Fin m, y i ≠ 1 := by
  rw [ae_all_iff]; intro i
  rcases m with _ | m
  · exact Fin.elim0 i
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) i
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) i
    have hpre : {y : Fin (m + 1) → HeisenbergGroupN n | ¬y i ≠ 1} = e ⁻¹' ({1} ×ˢ Set.univ) := by
      ext y; simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    rw [ae_iff, hpre, he.measure_preimage
        ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

end Helpers

/-- Any nonempty open subset of `HeisenbergGroupN n` has strictly positive Haar measure. -/
theorem volume_open_pos_heisenberg {n : ℕ} {U : Set (HeisenbergGroupN n)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < volume U := by
  rw [HeisenbergGroupN.volume_def,
    Measure.map_apply HeisenbergGroupN.measurableEquivProd.symm.measurable hU.measurableSet]
  have hpre : IsOpen (HeisenbergGroupN.measurableEquivProd.symm ⁻¹' U) :=
    hU.preimage HeisenbergGroupN.homeomorphProd.symm.continuous
  obtain ⟨x, hx⟩ := hne
  exact hpre.measure_pos volume ⟨HeisenbergGroupN.measurableEquivProd x, by simpa using hx⟩

/-- Lower bound on `heisenbergWeightedNorm n α g` from a uniform lower bound on a nonempty open
subset `U`. -/
theorem le_heisenbergWeightedNorm_of_forall_mem_open {n : ℕ} {α : ℝ}
    {g : HeisenbergGroupN n → ℝ} (hg : MemHeisenbergWeightedInfty n α g)
    {U : Set (HeisenbergGroupN n)} (hU : IsOpen U) (hne : U.Nonempty)
    {c₀ : ℝ} (hpt : ∀ x ∈ U, c₀ ≤ HeisenbergGroupN.koranyiNorm x ^ α * |g x|) :
    c₀ ≤ heisenbergWeightedNorm n α g := by
  have hU_pos : 0 < volume U := volume_open_pos_heisenberg hU hne
  have hne_zero : (volume.restrict U) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact hU_pos.ne'
  have : (ae (volume.restrict U)).NeBot := ae_neBot.mpr hne_zero
  have hae : ∀ᵐ x : HeisenbergGroupN n ∂(volume.restrict U),
      HeisenbergGroupN.koranyiNorm x ^ α * |g x| ≤ heisenbergWeightedNorm n α g :=
    ae_restrict_of_ae (ae_mul_abs_le_heisenbergWeightedNorm hg)
  obtain ⟨x, hx_le, hxU⟩ := (hae.and (ae_restrict_mem hU.measurableSet)).exists
  exact (hpt x hxU).trans hx_le

private lemma integrable_koranyiRadial_ext {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : HeisenbergGroupN 1 ↦
      (r ^ 4 + HeisenbergGroupN.koranyiNorm y ^ 4) ^ (-1 : ℝ) *
        extremalPowerFun 1 1 y) volume := by
  let g : ℝ → ℝ := fun s ↦ (r ^ 4 + s ^ 4) ^ (-1 : ℝ) * s ^ (-1 : ℝ)
  have hg_meas : Measurable g :=
    ((measurable_const.add (measurable_id.pow_const 4)).pow_const (-1)).mul
      (measurable_id.pow_const (-1))
  have hrad_int : IntegrableOn
      (fun s : ℝ ↦ (sphereMeasureFormula 1 * s ^ (2 * 1 + 1)) * g s) (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hbd : IntegrableOn (fun _ : ℝ ↦ sphereMeasureFormula 1 * r ^ (-4 : ℝ))
          (Set.Ioc 0 1) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      refine hbd.mono' ?_ ?_
      · exact ((measurable_const.mul (measurable_id.pow_const 3)).mul hg_meas).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : 0 < s := hs.1
        have hω : 0 < sphereMeasureFormula 1 := sphereMeasureFormula_pos le_rfl
        have hden : r ^ (4 : ℝ) ≤ r ^ 4 + s ^ 4 := by
          norm_cast; linarith [pow_nonneg hs0.le 4]
        have hrpow_le : (r ^ 4 + s ^ 4) ^ (-1 : ℝ) ≤ r ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = (4 : ℝ) * (-1 : ℝ) by ring, Real.rpow_mul hr.le]
          exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr 4) hden (by norm_num)
        have hs2 : s ^ (2 * 1 + 1) * s ^ (-1 : ℝ) ≤ 1 := by
          rw [← Real.rpow_natCast s (2 * 1 + 1), ← Real.rpow_add hs0,
            show ((2 * 1 + 1 : ℕ) : ℝ) + (-1 : ℝ) = 2 by norm_num]
          exact Real.rpow_le_one hs0.le hs.2 (by norm_num)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hω.le (pow_nonneg hs0.le _))
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hs0.le _)))]
        calc sphereMeasureFormula 1 * s ^ (2 * 1 + 1) *
              ((r ^ 4 + s ^ 4) ^ (-1 : ℝ) * s ^ (-1 : ℝ))
            = sphereMeasureFormula 1 *
                ((r ^ 4 + s ^ 4) ^ (-1 : ℝ) * (s ^ (2 * 1 + 1) * s ^ (-1 : ℝ))) := by ring
          _ ≤ sphereMeasureFormula 1 * (r ^ (-4 : ℝ) * 1) := by gcongr
          _ = sphereMeasureFormula 1 * r ^ (-4 : ℝ) := by ring
    · have hdom : IntegrableOn (fun s : ℝ ↦ sphereMeasureFormula 1 * s ^ (-2 : ℝ))
          (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
      refine hdom.mono' ?_ ?_
      · exact ((measurable_const.mul (measurable_id.pow_const 3)).mul hg_meas).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 < s := zero_lt_one.trans hs
        have hω : 0 < sphereMeasureFormula 1 := sphereMeasureFormula_pos le_rfl
        have hden : s ^ (4 : ℝ) ≤ r ^ 4 + s ^ 4 := by
          norm_cast; linarith [pow_nonneg hr.le 4]
        have hrpow_le : (r ^ 4 + s ^ 4) ^ (-1 : ℝ) ≤ s ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = (4 : ℝ) * (-1 : ℝ) by ring, Real.rpow_mul hs0.le]
          exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs0 4) hden (by norm_num)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hω.le (pow_nonneg hs0.le _))
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hs0.le _)))]
        calc sphereMeasureFormula 1 * s ^ (2 * 1 + 1) *
              ((r ^ 4 + s ^ 4) ^ (-1 : ℝ) * s ^ (-1 : ℝ))
            ≤ sphereMeasureFormula 1 * s ^ (2 * 1 + 1) * (s ^ (-4 : ℝ) * s ^ (-1 : ℝ)) := by
              gcongr
          _ = sphereMeasureFormula 1 * s ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast s (2 * 1 + 1), mul_assoc, ← Real.rpow_add hs0,
                ← Real.rpow_add hs0]
              congr 2; norm_num
  have hcomp := (integrable_comp_koranyiNorm_iff le_rfl hg_meas).mpr hrad_int
  refine hcomp.congr ?_
  filter_upwards [ae_koranyiNorm_ne_one_hk] with y hy
  simp only [g, extremalPowerFun_of_ne_one hy]

/-- Integrability of `koranyiRadialKernel 1 x y * extremalPowerFun 1 1 (y 0)` when
`0 < r` and `|x|_h = r`. -/
theorem integrable_koranyiRadial_pi_ext {r : ℝ} (hr : 0 < r)
    {x : HeisenbergGroupN 1} (hx : HeisenbergGroupN.koranyiNorm x = r) :
    Integrable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
      koranyiRadialKernel 1 x y * extremalPowerFun 1 1 (y 0)) volume := by
  classical
  let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
  have hx_ne : x ≠ 1 := by
    intro h1; rw [h1, HeisenbergGroupN.koranyiNorm_one] at hx; linarith
  have hcomp : Integrable (fun z : HeisenbergGroupN 1 ↦
      koranyiRadialKernel 1 x (e.symm z) * extremalPowerFun 1 1 ((e.symm z) 0)) volume := by
    refine (integrable_koranyiRadial_ext hr).congr (Eventually.of_forall fun z ↦ ?_)
    have hne : ¬(x = 1 ∧ ∀ i : Fin 1, e.symm z i = 1) := fun h ↦ hx_ne h.1
    dsimp only
    rw [koranyiRadialKernel_of_ne 1 hne]
    simp only [Fin.sum_univ_one, homDim_def, Nat.cast_one, neg_mul, one_mul, mul_one]
    have hexp : -(2 + 2 : ℝ) / 4 = (-1 : ℝ) := by norm_num
    have h0 : e.symm z 0 = z := rfl
    rw [h0, hx, hexp]
  have he_id : ∀ y : Fin 1 → HeisenbergGroupN 1, e.symm (e y) = y := fun y ↦
    funext fun i ↦ by fin_cases i; rfl
  refine ((he.integrable_comp_emb e.measurableEmbedding).mpr hcomp).congr ?_
  exact Eventually.of_forall fun y ↦ by dsimp only [Function.comp_def]; rw [he_id y]

/-- Pointwise dominance `soInvariantVerticalKernel 1 x y ≤ koranyiRadialKernel 1 x y` for
`x ≠ 1`. -/
theorem soInvariantVerticalKernel_le_koranyiRadialKernel {x : HeisenbergGroupN 1} (hx : x ≠ 1)
    (y : Fin 1 → HeisenbergGroupN 1) :
    soInvariantVerticalKernel 1 x y ≤ koranyiRadialKernel 1 x y := by
  classical
  have hrx : 0 < HeisenbergGroupN.koranyiNorm x :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
  have hne : ¬(x = 1 ∧ ∀ i : Fin 1, y i = 1) := fun h ↦ hx h.1
  dsimp only [soInvariantVerticalKernel]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), koranyiRadialKernel_of_ne 1 hne]
  have hτ : x.τ ^ 2 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 := by
    calc x.τ ^ 2 = |x.τ| ^ 2 := (sq_abs x.τ).symm
      _ ≤ (HeisenbergGroupN.koranyiNorm x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (HeisenbergGroupN.abs_τ_le_koranyiNorm_sq x) 2
      _ = HeisenbergGroupN.koranyiNorm x ^ 4 := by ring
  have hS : 0 < HeisenbergGroupN.koranyiNorm x ^ 4 +
      ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 := by
    have := pow_pos hrx 4
    have : 0 ≤ ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) 4
    linarith
  have hτ_le_S : x.τ ^ 2 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 +
      ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 := by
    have : 0 ≤ ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) 4
    linarith
  have he1 : -((1 : ℕ) : ℝ) * homDim 1 / 4 - 1 = (-2 : ℝ) := by rw [homDim_def]; norm_num
  have he2 : -((1 : ℕ) : ℝ) * homDim 1 / 4 = (-1 : ℝ) := by rw [homDim_def]; norm_num
  rw [he1, he2, Real.rpow_neg hS.le, Real.rpow_neg hS.le, Real.rpow_two, Real.rpow_one,
    ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hS)]
  calc x.τ ^ 2 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 +
        ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 := hτ_le_S
    _ = (HeisenbergGroupN.koranyiNorm x ^ 4 +
          ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4)⁻¹ *
          (HeisenbergGroupN.koranyiNorm x ^ 4 +
            ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2 := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

/-- Strict positivity of the radial sharp constant `H_1` for `koranyiRadialKernel 1` at `α = 1`. -/
theorem koranyiRadial_sharpConst_pos :
    0 < multilinearSharpConst (n := 1) 1 (koranyiRadialKernel 1)
      (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 1) := by
  classical
  let S : Set (Fin 1 → HeisenbergGroupN 1) :=
    {y | 1 < HeisenbergGroupN.koranyiNorm (y 0) ∧ HeisenbergGroupN.koranyiNorm (y 0) < 2}
  let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
  let U : Set (HeisenbergGroupN 1) :=
    {η | 1 < HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_koranyiNorm_hk).inter
      (isOpen_lt continuous_koranyiNorm_hk continuous_const)
  have hU_ne : U.Nonempty := ⟨HeisenbergGroupN.dilation (3 / 2) (koranyiUnitE1 le_rfl), by
    simp [U, HeisenbergGroupN.koranyiNorm_dilation]; norm_num⟩
  have hU_pos : 0 < volume U := volume_open_pos_heisenberg hU_open hU_ne
  have hS_meas : MeasurableSet S := by
    have heq : S = e ⁻¹' U := rfl
    rw [heq]; exact e.measurable hU_open.measurableSet
  have hS_pos : 0 < volume S := by
    have heq : S = e ⁻¹' U := rfl
    rw [heq, he.measure_preimage hU_open.measurableSet.nullMeasurableSet]; exact hU_pos
  have hint :=
    integrable_koranyiRadial_pi_ext zero_lt_one (koranyiNorm_koranyiUnitE1 (n := 1) le_rfl)
  have hint_eq : Integrable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
      koranyiRadialKernel 1 (koranyiUnitE1 le_rfl) y *
        HeisenbergGroupN.koranyiNorm (y 0) ^ (-(1 : ℝ))) volume := by
    refine hint.congr ?_
    filter_upwards [ae_pi_coord_ne_one_hk] with y hy
    simp [extremalPowerFun_of_ne_one (hy 0)]
  have hS_fin : volume S < ⊤ := by
    let Box : Set (HeisenbergGroupN 1) := Metric.closedBall 1 2
    have hU_sub : U ⊆ Box := fun η hη ↦ by
      simp only [Box, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right]; exact hη.2.le
    have hU_fin : volume U < ⊤ := (measure_mono hU_sub).trans_lt (by
      rw [HeisenbergGroupN.volume_closedBall_eq 1 zero_le_two]
      exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top 1)
        ENNReal.ofReal_lt_top)
    have heq : S = e ⁻¹' U := rfl
    rwa [heq, he.measure_preimage hU_open.measurableSet.nullMeasurableSet]
  have hlo : ∀ y ∈ S, (1 / 34 : ℝ) ≤
      koranyiRadialKernel 1 (koranyiUnitE1 le_rfl) y *
        HeisenbergGroupN.koranyiNorm (y 0) ^ (-(1 : ℝ)) := by
    intro y hy
    have hne : koranyiUnitE1 (le_rfl : 1 ≤ 1) ≠ 1 := by
      intro h1
      have h0 : HeisenbergGroupN.koranyiNorm (koranyiUnitE1 (le_rfl : 1 ≤ 1)) = 0 :=
        h1 ▸ HeisenbergGroupN.koranyiNorm_one
      rw [koranyiNorm_koranyiUnitE1] at h0; norm_num at h0
    have hne_pair : ¬(koranyiUnitE1 (le_rfl : 1 ≤ 1) = 1 ∧ ∀ i : Fin 1, y i = 1) :=
      fun h ↦ hne h.1
    rw [koranyiRadialKernel_of_ne 1 hne_pair, koranyiNorm_koranyiUnitE1,
      Fin.sum_univ_one, homDim_def]
    simp only [Nat.cast_one, neg_mul, one_mul, mul_one, one_pow]
    rw [show -(2 + 2 : ℝ) / 4 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    have hden1 : 1 + HeisenbergGroupN.koranyiNorm (y 0) ^ 4 ≤ 17 := by
      have := pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg _) hy.2.le 4
      linarith
    have h1 : (1 / 17 : ℝ) ≤ (1 + HeisenbergGroupN.koranyiNorm (y 0) ^ 4)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; exact hden1
    have h2 : (1 / 2 : ℝ) ≤ (HeisenbergGroupN.koranyiNorm (y 0))⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (zero_lt_one.trans hy.1)]; exact hy.2.le
    calc (1 / 34 : ℝ) = (1 / 17 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 + HeisenbergGroupN.koranyiNorm (y 0) ^ 4)⁻¹ *
            (HeisenbergGroupN.koranyiNorm (y 0))⁻¹ :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hnn : ∀ y : Fin 1 → HeisenbergGroupN 1,
      0 ≤ koranyiRadialKernel 1 (koranyiUnitE1 le_rfl) y *
        HeisenbergGroupN.koranyiNorm (y 0) ^ (-(1 : ℝ)) := fun y ↦
    mul_nonneg ((isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y)
      (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
  have hS_real : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
  rw [multilinearSharpConst_def]; simp only [Fin.prod_univ_one]
  calc (0 : ℝ) < (1 / 34 : ℝ) * volume.real S := by positivity
    _ = ∫ _ in S, (1 / 34 : ℝ) := by simp [Measure.real, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in S, koranyiRadialKernel 1 (koranyiUnitE1 le_rfl) y *
          HeisenbergGroupN.koranyiNorm (y 0) ^ (-(1 : ℝ)) :=
        setIntegral_mono_on (integrableOn_const hS_fin.ne) hint_eq.integrableOn hS_meas hlo
    _ ≤ ∫ y : Fin 1 → HeisenbergGroupN 1,
          koranyiRadialKernel 1 (koranyiUnitE1 le_rfl) y *
            HeisenbergGroupN.koranyiNorm (y 0) ^ (-(1 : ℝ)) :=
        setIntegral_le_integral hint_eq (Eventually.of_forall hnn)

/-- `multilinearIntegralOp 1 (soInvariantVerticalKernel 1)` is bounded on `H^\infty_1`
(`α = fun _ ↦ 1`). -/
theorem soInvariantVerticalKernel_bounded_one :
    ∀ f : Fin 1 → HeisenbergGroupN 1 → ℝ,
      (∀ i : Fin 1, MemHeisenbergWeightedInfty 1 (1 : ℝ) (f i)) →
        MemHeisenbergWeightedInfty 1 (∑ _i : Fin 1, (1 : ℝ))
            (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f) ∧
          heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ))
              (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f) ≤
            multilinearSharpConst (n := 1) 1 (koranyiRadialKernel 1)
                (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 1) *
              ∏ i : Fin 1, heisenbergWeightedNorm 1 (1 : ℝ) (f i) := by
  classical
  intro f hf
  let K := soInvariantVerticalKernel (n := 1) 1
  let e₁ := koranyiUnitE1 (le_rfl : 1 ≤ 1)
  let H_rad := multilinearSharpConst (n := 1) 1 (koranyiRadialKernel 1) e₁ (fun _ ↦ 1)
  have hH_rad_nn : 0 ≤ H_rad :=
    multilinearSharpConst_nonneg
      (fun y ↦ (isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y)
      (fun _ ↦ 1)
  have hK_meas : Measurable (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦
      K p.1 p.2) := by
    let origin : Set (HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1)) :=
      {((1 : HeisenbergGroupN 1), (fun _ : Fin 1 ↦ (1 : HeisenbergGroupN 1)))}
    have hsing : MeasurableSet origin := isClosed_singleton.measurableSet
    have hcont_sum : Continuous (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦
        ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4) := by
      simp_rw [Fin.sum_univ_one]
      have h0 : Continuous fun y : Fin 1 → HeisenbergGroupN 1 ↦ y 0 := continuous_apply 0
      exact (continuous_koranyiNorm_hk.comp (h0.comp continuous_snd)).pow 4
    have hcont_base : Continuous (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦
        HeisenbergGroupN.koranyiNorm p.1 ^ 4 +
          ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4) :=
      ((continuous_koranyiNorm_hk.comp continuous_fst).pow 4).add hcont_sum
    have hval : Measurable (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦
        p.1.τ ^ 2 * (HeisenbergGroupN.koranyiNorm p.1 ^ 4 +
          ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4) ^
            (-((1 : ℕ) : ℝ) * homDim 1 / 4 - 1)) :=
      ((continuous_τ_hk.comp continuous_fst).pow 2).measurable.mul
        (hcont_base.measurable.pow_const _)
    have heq : (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦ K p.1 p.2) =
        fun p ↦ if p ∈ origin then 0
          else p.1.τ ^ 2 * (HeisenbergGroupN.koranyiNorm p.1 ^ 4 +
            ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (p.2 i) ^ 4) ^
              (-((1 : ℕ) : ℝ) * homDim 1 / 4 - 1) := by
      ext p; dsimp only [K, soInvariantVerticalKernel, origin]
      have hiff : p ∈ ({((1 : HeisenbergGroupN 1), (fun _ : Fin 1 ↦ (1 : HeisenbergGroupN 1)))} :
          Set (HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1))) ↔
          (p.1 = 1 ∧ ∀ i : Fin 1, p.2 i = 1) := by simp [Prod.ext_iff, funext_iff]
      by_cases hp : p ∈ ({((1 : HeisenbergGroupN 1), (fun _ : Fin 1 ↦ (1 : HeisenbergGroupN 1)))} :
          Set (HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1)))
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hp) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hp)]
    rw [heq]; exact Measurable.ite hsing measurable_const hval
  have hmeas_op : AEStronglyMeasurable (multilinearIntegralOp 1 K f) volume := by
    let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
    have hqmp : QuasiMeasurePreserving
        (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦ p.2 0)
        (volume.prod volume) volume := by
      change QuasiMeasurePreserving (e ∘ Prod.snd) (volume.prod volume) volume
      exact he.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd
    have hf0_meas : AEStronglyMeasurable
        (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦ ∏ i : Fin 1, f i (p.2 i))
        (volume.prod volume) := by
      simp_rw [Fin.prod_univ_one]
      exact ((memHeisenbergWeightedInfty_iff 1 1 (f 0)).mp (hf 0)).1.comp_quasiMeasurePreserving
        hqmp
    exact (hK_meas.aemeasurable.aestronglyMeasurable.mul hf0_meas).integral_prod_right'
  let N : ℝ := heisenbergWeightedNorm 1 1 (f 0)
  have hN_nn : 0 ≤ N := heisenbergWeightedNorm_nonneg 1 1 (f 0)
  have hpt : ∀ x : HeisenbergGroupN 1, x ≠ 1 →
      HeisenbergGroupN.koranyiNorm x ^ (∑ _i : Fin 1, (1 : ℝ)) *
        |multilinearIntegralOp 1 K f x| ≤ H_rad * N := by
    intro x hx
    have hrx : 0 < HeisenbergGroupN.koranyiNorm x :=
      lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
        (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
    have hint_rad : Integrable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        koranyiRadialKernel 1 x y * extremalPowerFun 1 1 (y 0)) volume :=
      integrable_koranyiRadial_pi_ext hrx rfl
    let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
    have hae_f0 : ∀ᵐ y : Fin 1 → HeisenbergGroupN 1 ∂volume,
        |f 0 (y 0)| ≤ N * extremalPowerFun 1 1 (y 0) := by
      have hae_base := (ae_abs_le_heisenbergWeightedNorm_mul_rpow (hf 0)).and
        ae_koranyiNorm_ne_one_hk
      have hae_pull : ∀ᵐ y : Fin 1 → HeisenbergGroupN 1 ∂volume,
          |f 0 (e y)| ≤ N * HeisenbergGroupN.koranyiNorm (e y) ^ (-1 : ℝ) ∧ e y ≠ 1 :=
        he.quasiMeasurePreserving.ae hae_base
      filter_upwards [hae_pull] with y ⟨hy1, hy2⟩
      have he0 : e y = y 0 := rfl
      rw [he0] at hy1 hy2
      simpa [extremalPowerFun_of_ne_one hy2] using hy1
    have hae_bd : ∀ᵐ y : Fin 1 → HeisenbergGroupN 1 ∂volume,
        ‖K x y * ∏ i : Fin 1, f i (y i)‖ ≤
          N * (koranyiRadialKernel 1 x y * extremalPowerFun 1 1 (y 0)) := by
      filter_upwards [hae_f0] with y hy
      rw [Fin.prod_univ_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (soInvariantVerticalKernel_nonneg 1 x y)]
      calc K x y * |f 0 (y 0)|
          ≤ koranyiRadialKernel 1 x y * (N * extremalPowerFun 1 1 (y 0)) :=
            mul_le_mul (soInvariantVerticalKernel_le_koranyiRadialKernel hx y) hy (abs_nonneg _)
              ((isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y)
        _ = N * (koranyiRadialKernel 1 x y * extremalPowerFun 1 1 (y 0)) := by ring
    have hint_le : |multilinearIntegralOp 1 K f x| ≤
        N * multilinearIntegralOp 1 (koranyiRadialKernel 1) (fun _ ↦ extremalPowerFun 1 1) x := by
      have h1 := norm_integral_le_of_norm_le (hint_rad.const_mul N) hae_bd
      rw [Real.norm_eq_abs, integral_const_mul] at h1
      simpa [multilinearIntegralOp_apply, Fin.prod_univ_one] using h1
    have hrad_pt := multilinearIntegralOp_extremal_pointwise (n := 1) (m := 1) (α := fun _ ↦ 1)
      (fun y ↦ (isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y)
      ((isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).hasDilationReduction
        (fun _ ↦ extremalPowerFun 1 1)) hx
    have hrad_nn : 0 ≤
        multilinearIntegralOp 1 (koranyiRadialKernel 1) (fun _ ↦ extremalPowerFun 1 1) x := by
      rw [multilinearIntegralOp_apply]
      refine integral_nonneg fun y ↦ mul_nonneg
        ((isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y) ?_
      rw [Fin.prod_univ_one]
      by_cases hy0 : y 0 = 1
      · rw [hy0, extremalPowerFun_one]
      · rw [extremalPowerFun_of_ne_one hy0]
        exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
    simp only [Fin.sum_univ_one, Real.rpow_one] at hrad_pt ⊢
    rw [abs_of_nonneg hrad_nn] at hrad_pt
    calc HeisenbergGroupN.koranyiNorm x * |multilinearIntegralOp 1 K f x|
        ≤ HeisenbergGroupN.koranyiNorm x *
            (N * multilinearIntegralOp 1 (koranyiRadialKernel 1)
              (fun _ ↦ extremalPowerFun 1 1) x) :=
          mul_le_mul_of_nonneg_left hint_le (HeisenbergGroupN.koranyiNorm_nonneg x)
      _ = (HeisenbergGroupN.koranyiNorm x *
            multilinearIntegralOp 1 (koranyiRadialKernel 1) (fun _ ↦ extremalPowerFun 1 1) x) *
            N := by ring
      _ = H_rad * N := by rw [hrad_pt]
  have hae_pt : ∀ᵐ x : HeisenbergGroupN 1 ∂volume,
      HeisenbergGroupN.koranyiNorm x ^ (∑ _i : Fin 1, (1 : ℝ)) *
        |multilinearIntegralOp 1 K f x| ≤ H_rad * N := by
    filter_upwards [ae_koranyiNorm_ne_one_hk] with x hx; exact hpt x hx
  have hnorm_le : heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ))
      (multilinearIntegralOp 1 K f) ≤ H_rad * N :=
    heisenbergWeightedNorm_le_of_ae (mul_nonneg hH_rad_nn hN_nn) hae_pt
  refine ⟨?_, ?_⟩
  · rw [memHeisenbergWeightedInfty_iff]
    refine ⟨hmeas_op, ?_⟩
    have hess : essSup (fun x : HeisenbergGroupN 1 ↦
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm x ^ (∑ _i : Fin 1, (1 : ℝ)) *
          |multilinearIntegralOp 1 K f x|)) volume ≤ ENNReal.ofReal (H_rad * N) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hae_pt] with x hx; exact ENNReal.ofReal_le_ofReal hx
    exact hess.trans_lt ENNReal.ofReal_lt_top
  · simpa only [Fin.prod_univ_one] using hnorm_le

end

end Papers.arxiv_2304_08755
