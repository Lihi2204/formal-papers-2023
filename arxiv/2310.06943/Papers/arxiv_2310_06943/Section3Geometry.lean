module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06943.Defs
public import PaperLib.NumberTheory.GeometryOfNumbers.LipschitzLatticeCount

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 3 Geometry, Skew-Line Separation, and Planar Lattice Distribution (`arXiv:2310.06943`)

This module formalizes the geometric separation estimates and planar lattice distribution lemmas
from Section 3 of Ofek Eliyahu, *On non-parallel cylinder packings* (`arXiv:2310.06943`):

* The recursive sequences `seqA` (`a_k`) and `seqT` (`T_k`), annuli `omegaSet` (`Ω_k`), skew axes
  `sec3Line` (`ℓ_x`), and angular separation condition `AngleCond`.
* Lemma 3.1 (`not_parallel_axes`): distinct points in `⋃_{k ≥ 1} Ω_k` define non-parallel axes.
* Theorem 3.2 (`distance_between_axes`): lower bound `(1 - ε) * ‖A₁‖` on the distance between axes
  from distinct annuli satisfying `AngleCond`.
* Lemma 3.7 (`ismailescu_lemma`, Ismailescu–Laskawiec 2019): lower bound `2r(1 - 1/T)` on the
  distance between same-slope twisted lines.
* Theorem 3.6 (`distance_between_axes_outside_ball`): uniform `1 - ε` separation outside a large
  ball for both same-annulus and cross-annulus pairs.
* Planar lattice density (`latticeDensity_tendsto`, `latticeDensity_eq_inv_covolume`,
  `latticeDensity_pos`), Lemma 3.4 (`widmer_lattice_count_R2`), and Lemma 3.5
  (`uniform_distribution_of_lattice`).
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real
open scoped Topology

/-! ### Section 3 Sequences, Annuli, Lines, and Angular Condition (`paper.tex:432-439`) -/

/-- The recursive exponent sequence `a_1 = 1`, `a_{k+1} = 100 a_k` (`a_k = 100^{k-1}` for `k ≥ 1`,
with `a_0 = 1`). -/
def seqA (k : ℕ) : ℕ :=
  100 ^ (k - 1)

lemma seqA_def (k : ℕ) : seqA k = 100 ^ (k - 1) := by rfl

@[simp]
lemma seqA_zero : seqA 0 = 1 := by simp [seqA]

@[simp]
lemma seqA_one : seqA 1 = 1 := by simp [seqA]

lemma seqA_succ {k : ℕ} (hk : 1 ≤ k) : seqA (k + 1) = 100 * seqA k := by
  unfold seqA
  have hsub : k = (k - 1) + 1 := by omega
  simp only [Nat.add_sub_cancel]
  nth_rw 1 [hsub]
  rw [pow_succ']

lemma seqA_pos (k : ℕ) : 0 < seqA k :=
  Nat.pos_of_ne_zero (by unfold seqA; positivity)

lemma one_le_seqA (k : ℕ) : 1 ≤ seqA k :=
  seqA_pos k

lemma seqA_mono : Monotone seqA := by
  intro a b hab
  unfold seqA
  exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hab 1)

lemma mul_seqA_le_of_lt {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (h : k₁ < k₂) :
    100 * seqA k₁ ≤ seqA k₂ := by
  rw [← seqA_succ hk₁]
  exact seqA_mono h

lemma le_seqA {k : ℕ} (hk : 1 ≤ k) : k ≤ seqA k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have h1 : 1 ≤ n := hn
      rw [seqA_succ h1]
      have := ih h1
      omega

/-- The recursive slope sequence `T_1 = 1`, `T_{k+1} = 2^{10 a_{k+1}} T_k` (with `T_0 = 1`). -/
def seqT : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 ^ (10 * seqA (k + 2)) * seqT (k + 1)

@[simp]
lemma seqT_zero : seqT 0 = 1 := by simp [seqT]

@[simp]
lemma seqT_one : seqT 1 = 1 := by simp [seqT]

lemma seqT_succ {k : ℕ} (hk : 1 ≤ k) : seqT (k + 1) = 2 ^ (10 * seqA (k + 1)) * seqT k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

lemma seqT_pos (k : ℕ) : 0 < seqT k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · rw [seqT_succ hn]
      exact Nat.mul_pos (by positivity) ih

lemma one_le_seqT (k : ℕ) : 1 ≤ seqT k :=
  seqT_pos k

lemma seqT_mono : Monotone seqT := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · rw [seqT_succ hk]
    exact Nat.le_mul_of_pos_left _ (by positivity)

lemma two_pow_mul_seqT_le {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (h : k₁ < k₂) :
    2 ^ (10 * seqA k₂) * seqT k₁ ≤ seqT k₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
  have hm : 1 ≤ m := by omega
  rw [seqT_succ hm]
  exact Nat.mul_le_mul_left _ (seqT_mono (by omega))

lemma two_pow_le_seqT {k : ℕ} (hk : 2 ≤ k) : 2 ^ (10 * seqA k) ≤ seqT k := by
  have h := two_pow_mul_seqT_le (k₁ := 1) (k₂ := k) le_rfl (by omega)
  simpa using h

/-- The `k`-th concentric annulus `Ω_k = {x ∈ ℝ² | 2^{a_k} < ‖x‖ ≤ 2^{2 a_k}}`. -/
def omegaSet (k : ℕ) : Set R2 :=
  {x : R2 | (2 : ℝ) ^ seqA k < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (2 * seqA k)}

lemma mem_omegaSet_iff {k : ℕ} {x : R2} :
    x ∈ omegaSet k ↔ (2 : ℝ) ^ seqA k < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (2 * seqA k) := by rfl

lemma omegaSet_disjoint {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    Disjoint (omegaSet k₁) (omegaSet k₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hk₂ hk₁ hne.symm hx₂ hx₁ (by omega)
  have ha : 2 * seqA k₁ ≤ seqA k₂ := by
    have := mul_seqA_le_of_lt hk₁ hlt
    omega
  have hpow : (2 : ℝ) ^ (2 * seqA k₁) ≤ (2 : ℝ) ^ seqA k₂ :=
    pow_le_pow_right₀ (by norm_num) ha
  linarith [hx₁.2, hx₂.1]

/-- A vector `mkR3 x y T` with strictly positive third coordinate `T > 0` is nonzero. -/
lemma mkR3_ne_zero_of_third_pos {x y T : ℝ} (hT : 0 < T) : mkR3 x y T ≠ 0 := by
  intro h
  have h2 : mkR3 x y T 2 = (0 : R3) 2 := by rw [h]
  simp only [mkR3_apply_two, PiLp.zero_apply] at h2
  exact hT.ne' h2

/-- The skew axis line `ℓ_x` associated to `x ∈ Ω_k`, passing through `(x₀, x₁, 0)` with direction
`(x₁, -x₀, T_k)`. -/
noncomputable def sec3Line (k : ℕ) (x : R2) : Line3 where
  base := embedXY x
  dir := mkR3 (x 1) (-x 0) (seqT k : ℝ)
  dir_ne_zero := mkR3_ne_zero_of_third_pos (Nat.cast_pos.mpr (seqT_pos k))

@[simp]
lemma sec3Line_base (k : ℕ) (x : R2) : (sec3Line k x).base = embedXY x := by rfl

@[simp]
lemma sec3Line_dir (k : ℕ) (x : R2) :
    (sec3Line k x).dir = mkR3 (x 1) (-x 0) (seqT k : ℝ) := by rfl

lemma sec3Line_axisPerpOA (k : ℕ) (x : R2) : AxisPerpOA (sec3Line k x) x := by
  rw [axisPerpOA_iff, axisIntersectsXYAt_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [sec3Line_base] using (sec3Line k x).base_mem_carrier
  · simp only [sec3Line_dir, mkR3_apply_two]
    exact (Nat.cast_pos.mpr (seqT_pos k)).ne'
  · rw [inner_R3]
    simp only [sec3Line_dir, embedXY_apply_zero, embedXY_apply_one, embedXY_apply_two,
      mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    ring

/-- Condition (1) of Theorem 3.2 (`paper.tex:468`): `|cos ∠(OA₁, OA₂)| ≥ ‖A₂‖^{-0.975}`. -/
def AngleCond (A₁ A₂ : R2) : Prop :=
  (‖A₂‖ : ℝ) ^ (-(0.975 : ℝ)) ≤ |Real.cos (InnerProductGeometry.angle A₁ A₂)|

lemma angleCond_iff (A₁ A₂ : R2) :
    AngleCond A₁ A₂ ↔
      (‖A₂‖ : ℝ) ^ (-(0.975 : ℝ)) ≤ |Real.cos (InnerProductGeometry.angle A₁ A₂)| := by rfl

/-! ### Lemma 3.1: Non-Parallelism of Section 3 Axes (`paper.tex:440-463`) -/

/-- **Lemma 3.1** (`\label{not parallel axises}`, `paper.tex:440-463`):
For any two distinct points `p₁ ∈ Ω_{k₁}` and `p₂ ∈ Ω_{k₂}` (`k₁, k₂ ≥ 1`), the axes
`sec3Line k₁ p₁` and `sec3Line k₂ p₂` are not parallel. -/
theorem not_parallel_axes {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {p₁ p₂ : R2} (hp₁ : p₁ ∈ omegaSet k₁) (hp₂ : p₂ ∈ omegaSet k₂) (hne : p₁ ≠ p₂) :
    ¬ (sec3Line k₁ p₁).IsParallel (sec3Line k₂ p₂) := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ p₁ p₂
  · intro hpar
    exact this hk₂ hk₁ hp₂ hp₁ hne.symm (by omega) (Line3.isParallel_symm hpar)
  rw [Line3.isParallel_iff]
  rintro ⟨c, hc0, hdir⟩
  have h0 : p₂ 1 = c * p₁ 1 := by
    have := congrFun (congrArg WithLp.ofLp hdir) 0
    simpa [sec3Line_dir] using this
  have h1 : p₂ 0 = c * p₁ 0 := by
    have := congrFun (congrArg WithLp.ofLp hdir) 1
    simp only [sec3Line_dir, PiLp.smul_apply, smul_eq_mul, mkR3_apply_one] at this
    linarith
  have h2 : (seqT k₂ : ℝ) = c * (seqT k₁ : ℝ) := by
    have := congrFun (congrArg WithLp.ofLp hdir) 2
    simpa [sec3Line_dir] using this
  have hp2_eq : p₂ = c • p₁ := by
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hTpos : (0 : ℝ) < seqT k₁ := Nat.cast_pos.mpr (seqT_pos k₁)
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul] at hp2_eq
    exact hne hp2_eq.symm
  · have hTpos1 : (0 : ℝ) < seqT k₁ := Nat.cast_pos.mpr (seqT_pos k₁)
    have hTpos2 : (0 : ℝ) < seqT k₂ := Nat.cast_pos.mpr (seqT_pos k₂)
    have hc_pos : 0 < c := by nlinarith
    have hT_ineq : (2 : ℝ) ^ (10 * seqA k₂) * (seqT k₁ : ℝ) ≤ (seqT k₂ : ℝ) := by
      exact_mod_cast two_pow_mul_seqT_le hk₁ hlt
    have hc_ge : (2 : ℝ) ^ (10 * seqA k₂) ≤ c := by nlinarith
    have hnorm_eq : ‖p₂‖ = c * ‖p₁‖ := by
      rw [hp2_eq, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hp1_gt_one : 1 < ‖p₁‖ := by
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ seqA k₁ := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (one_le_seqA k₁)
      linarith [hp₁.1]
    have hpow_lt : (2 : ℝ) ^ (2 * seqA k₂) < (2 : ℝ) ^ (10 * seqA k₂) :=
      pow_lt_pow_right₀ (by norm_num) (by have := seqA_pos k₂; omega)
    nlinarith [hp₂.2]

/-! ### Theorem 3.2: Cross-Annulus Distance Estimate (`paper.tex:465-583`) -/

private lemma sec3Line_num_denom (k₁ k₂ : ℕ) (A₁ A₂ : R2) :
    let ℓ₁ := sec3Line k₁ A₁
    let ℓ₂ := sec3Line k₂ A₂
    inner ℝ (ℓ₂.base - ℓ₁.base) (cross3 ℓ₁.dir ℓ₂.dir) =
      (seqT k₁ : ℝ) * ‖A₂‖ ^ 2 + (seqT k₂ : ℝ) * ‖A₁‖ ^ 2 -
        ((seqT k₁ : ℝ) + (seqT k₂ : ℝ)) * inner ℝ A₁ A₂ ∧
    ‖cross3 ℓ₁.dir ℓ₂.dir‖ ^ 2 =
      (‖A₁‖ ^ 2 + (seqT k₁ : ℝ) ^ 2) * (‖A₂‖ ^ 2 + (seqT k₂ : ℝ) ^ 2) -
        (inner ℝ A₁ A₂ + (seqT k₁ : ℝ) * (seqT k₂ : ℝ)) ^ 2 := by
  dsimp only
  constructor
  · rw [inner_R3, norm_sq_R2, norm_sq_R2, inner_R2]
    simp only [sec3Line_base, sec3Line_dir, PiLp.sub_apply, embedXY_apply_zero, embedXY_apply_one,
      embedXY_apply_two, cross3_apply_zero, cross3_apply_one, cross3_apply_two, mkR3_apply_zero,
      mkR3_apply_one, mkR3_apply_two]
    ring
  · rw [norm_sq_cross3, norm_sq_R3, norm_sq_R3, inner_R3, norm_sq_R2, norm_sq_R2, inner_R2]
    simp only [sec3Line_dir, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    ring

private lemma sec3Line_num_lower {d₁ d₂ T₁ T₂ c u N : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd12 : d₁ < d₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hc : |c| ≤ 1) (h2d1 : 2 * d₁ ≤ |c| * d₂) (hT1d2sq : T₁ * d₂ ^ 2 ≤ u * (T₂ * d₁ ^ 2))
    (hN_eq : N = T₁ * d₂ ^ 2 + T₂ * d₁ ^ 2 - (T₁ + T₂) * (c * d₁ * d₂)) :
    (1 - 2 * u) * (T₂ * d₁ ^ 2) ≤ |N| := by
  have hN_rew : N = T₂ * (d₁ ^ 2 - c * d₁ * d₂) + T₁ * (d₂ ^ 2 - c * d₁ * d₂) := by
    rw [hN_eq]; ring
  have hmain : d₁ ^ 2 ≤ |d₁ ^ 2 - c * d₁ * d₂| := by
    have hfac : |d₁ ^ 2 - c * d₁ * d₂| = d₁ * |d₁ - c * d₂| := by
      rw [show d₁ ^ 2 - c * d₁ * d₂ = d₁ * (d₁ - c * d₂) by ring, abs_mul, abs_of_pos hd₁]
    have htri : |c| * d₂ - d₁ ≤ |d₁ - c * d₂| := by
      have h1 := abs_sub_abs_le_abs_sub (c * d₂) d₁
      rwa [abs_sub_comm, abs_mul, abs_of_pos hd₂, abs_of_pos hd₁] at h1
    rw [hfac]; nlinarith [h2d1, htri, hd₁]
  have hrem : |T₁ * (d₂ ^ 2 - c * d₁ * d₂)| ≤ 2 * u * (T₂ * d₁ ^ 2) := by
    have hsub : |d₂ ^ 2 - c * d₁ * d₂| ≤ 2 * d₂ ^ 2 := by
      have h1 := abs_sub (d₂ ^ 2) (c * d₁ * d₂)
      rw [abs_of_pos (sq_pos_of_pos hd₂), abs_mul, abs_mul, abs_of_pos hd₁, abs_of_pos hd₂] at h1
      have h3 : |c| * d₁ ≤ 1 * d₂ := mul_le_mul hc hd12.le hd₁.le zero_le_one
      nlinarith [h1, h3, hd₂]
    rw [abs_mul, abs_of_pos hT₁]; nlinarith [hsub, hT1d2sq, hT₁]
  have hrev := abs_sub_abs_le_abs_sub (T₂ * (d₁ ^ 2 - c * d₁ * d₂))
    (-(T₁ * (d₂ ^ 2 - c * d₁ * d₂)))
  rw [sub_neg_eq_add, abs_neg, ← hN_rew, abs_mul, abs_of_pos hT₂] at hrev
  nlinarith [hmain, hrem, hrev, hT₂]

private lemma sec3Line_den_upper {d₁ d₂ T₁ T₂ c u D : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hc : |c| ≤ 1) (hu0 : 0 < u) (hu_lt : u < 1 / 9)
    (hT1d2 : T₁ * d₂ ≤ u * (T₂ * d₁)) (hd2sq : d₂ ^ 2 ≤ u * T₂ ^ 2)
    (hD_eq : D = (d₁ ^ 2 + T₁ ^ 2) * (d₂ ^ 2 + T₂ ^ 2) - (c * d₁ * d₂ + T₁ * T₂) ^ 2) :
    D ≤ (1 + 5 * u) * (T₂ * d₁) ^ 2 := by
  have hD_rew : D = (1 - c ^ 2) * d₂ ^ 2 * (d₁ ^ 2 + T₁ ^ 2) + (d₁ * T₂ - c * T₁ * d₂) ^ 2 := by
    rw [hD_eq]; ring
  have hterm1 : (1 - c ^ 2) * d₂ ^ 2 * (d₁ ^ 2 + T₁ ^ 2) ≤ 2 * u * (T₂ * d₁) ^ 2 := by
    have h1 : d₂ ^ 2 * d₁ ^ 2 ≤ u * (T₂ * d₁) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hd2sq (sq_nonneg d₁)
      linarith [show (u * T₂ ^ 2) * d₁ ^ 2 = u * (T₂ * d₁) ^ 2 by ring]
    have h2 : d₂ ^ 2 * T₁ ^ 2 ≤ u * (T₂ * d₁) ^ 2 := by
      have hsq : (T₁ * d₂) ^ 2 ≤ (u * (T₂ * d₁)) ^ 2 := pow_le_pow_left₀ (by positivity) hT1d2 2
      have husq : u ^ 2 ≤ u := by nlinarith [hu0, hu_lt]
      have hmul := mul_le_mul_of_nonneg_right husq (sq_nonneg (T₂ * d₁))
      nlinarith [hsq, hmul, mul_pow u (T₂ * d₁) 2]
    have h1mc : (1 - c ^ 2) * (d₂ ^ 2 * (d₁ ^ 2 + T₁ ^ 2)) ≤ 1 * (d₂ ^ 2 * (d₁ ^ 2 + T₁ ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c]) (by positivity)
    linarith
  have hterm2 : (d₁ * T₂ - c * T₁ * d₂) ^ 2 ≤ (1 + 3 * u) * (T₂ * d₁) ^ 2 := by
    have habs : |d₁ * T₂ - c * T₁ * d₂| ≤ (1 + u) * (T₂ * d₁) := by
      have h1 := abs_sub (d₁ * T₂) (c * T₁ * d₂)
      rw [abs_of_pos (mul_pos hd₁ hT₂), abs_mul, abs_mul, abs_of_pos hT₁, abs_of_pos hd₂] at h1
      have h3 : |c| * (T₁ * d₂) ≤ 1 * (T₁ * d₂) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      linarith [h1, h3, hT1d2]
    have hsq : (d₁ * T₂ - c * T₁ * d₂) ^ 2 ≤ ((1 + u) * (T₂ * d₁)) ^ 2 := by
      rw [← sq_abs (d₁ * T₂ - c * T₁ * d₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hmul := mul_le_mul_of_nonneg_right (by nlinarith [hu0, hu_lt] : (1 + u) ^ 2 ≤ 1 + 3 * u)
      (sq_nonneg (T₂ * d₁))
    linarith [hsq, hmul, mul_pow (1 + u) (T₂ * d₁) 2]
  rw [hD_rew]; linarith [hterm1, hterm2]

private lemma sec3Line_ratio_lower {d₁ d₂ T₁ T₂ c u ε N D : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd12 : d₁ < d₂)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hc : |c| ≤ 1) (hu0 : 0 < u) (h9u : 9 * u ≤ ε)
    (h2d1 : 2 * d₁ ≤ |c| * d₂) (hT1d2 : T₁ * d₂ ≤ u * (T₂ * d₁))
    (hT1d2sq : T₁ * d₂ ^ 2 ≤ u * (T₂ * d₁ ^ 2)) (hd2sq : d₂ ^ 2 ≤ u * T₂ ^ 2)
    (hD_pos : 0 < D)
    (hN_eq : N = T₁ * d₂ ^ 2 + T₂ * d₁ ^ 2 - (T₁ + T₂) * (c * d₁ * d₂))
    (hD_eq : D = (d₁ ^ 2 + T₁ ^ 2) * (d₂ ^ 2 + T₂ ^ 2) - (c * d₁ * d₂ + T₁ * T₂) ^ 2) :
    ((1 - ε) * d₁) ^ 2 ≤ N ^ 2 / D := by
  have hu_lt : u < 1 / 9 := by linarith
  have hN_lower := sec3Line_num_lower hd₁ hd₂ hd12 hT₁ hT₂ hc h2d1 hT1d2sq hN_eq
  have hD_upper := sec3Line_den_upper hd₁ hd₂ hT₁ hT₂ hc hu0 hu_lt hT1d2 hd2sq hD_eq
  rw [le_div_iff₀ hD_pos]
  have hNsq : ((1 - 2 * u) * (T₂ * d₁ ^ 2)) ^ 2 ≤ N ^ 2 := by
    rw [← sq_abs N]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith [hu_lt]) (by positivity)) hN_lower 2
  have hcoeff : (1 - ε) ^ 2 * (1 + 5 * u) ≤ (1 - 2 * u) ^ 2 := by
    have h1 : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith [hε0, hε1]
    have h2 : (1 - ε) ^ 2 * (1 + 5 * u) ≤ (1 - ε) * (1 + 5 * u) :=
      mul_le_mul_of_nonneg_right h1 (by linarith [hu0])
    have h3 : (1 - ε) * (1 + 5 * u) ≤ 1 - 4 * u := by nlinarith [h9u, hε0, hu0]
    have h4 : 1 - 4 * u ≤ (1 - 2 * u) ^ 2 := by nlinarith [sq_nonneg u]
    exact h2.trans (h3.trans h4)
  have hstep1 : ((1 - ε) * d₁) ^ 2 * D ≤ ((1 - ε) * d₁) ^ 2 * ((1 + 5 * u) * (T₂ * d₁) ^ 2) :=
    mul_le_mul_of_nonneg_left hD_upper (sq_nonneg _)
  have hstep2 : ((1 - ε) * d₁) ^ 2 * ((1 + 5 * u) * (T₂ * d₁) ^ 2) =
      ((1 - ε) ^ 2 * (1 + 5 * u)) * (T₂ * d₁ ^ 2) ^ 2 := by ring
  have hstep3 : ((1 - ε) ^ 2 * (1 + 5 * u)) * (T₂ * d₁ ^ 2) ^ 2 ≤
      (1 - 2 * u) ^ 2 * (T₂ * d₁ ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hstep4 : (1 - 2 * u) ^ 2 * (T₂ * d₁ ^ 2) ^ 2 = ((1 - 2 * u) * (T₂ * d₁ ^ 2)) ^ 2 := by ring
  exact hstep1.trans (hstep2.le.trans (hstep3.trans (hstep4.le.trans hNsq)))

/-- **Theorem 3.2** (`\label{distance between axises}`, `paper.tex:465-583`):
There exists `k₀ ≥ 1` such that for every `ε > 0` there exists `m₀` such that whenever
`k₀ < k₁`, `m₀ < k₂`, `k₁ < k₂`, `A₁ ∈ Ω_{k₁}`, `A₂ ∈ Ω_{k₂}`, and `AngleCond A₁ A₂`, we have
`(1 - ε) * ‖A₁‖ ≤ lineDist (sec3Line k₁ A₁) (sec3Line k₂ A₂)`. -/
theorem distance_between_axes :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ ε > 0, ∃ m₀ : ℕ, ∀ {k₁ k₂ : ℕ},
      k₀ < k₁ → m₀ < k₂ → k₁ < k₂ →
      ∀ {A₁ A₂ : R2}, A₁ ∈ omegaSet k₁ → A₂ ∈ omegaSet k₂ → AngleCond A₁ A₂ →
        (1 - ε) * ‖A₁‖ ≤ lineDist (sec3Line k₁ A₁) (sec3Line k₂ A₂) := by
  refine ⟨1, le_rfl, fun ε hε => ⟨Nat.ceil (9 / ε) + 1, ?_⟩⟩
  intro k₁ k₂ hk₁ hk₂ hlt A₁ A₂ hA₁ hA₂ hang
  by_cases hε1 : 1 ≤ ε
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
      (lineDist_nonneg _ _)
  push Not at hε1
  have hk₁_ge1 : 1 ≤ k₁ := by omega
  have hk₂_ge1 : 1 ≤ k₂ := by omega
  set d₁ : ℝ := ‖A₁‖
  set d₂ : ℝ := ‖A₂‖
  set T₁ : ℝ := (seqT k₁ : ℝ)
  set T₂ : ℝ := (seqT k₂ : ℝ)
  have hd₁_gt_one : 1 < d₁ := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ seqA k₁ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (one_le_seqA k₁)
    linarith [hA₁.1]
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_gt_one : 1 < d₂ := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ seqA k₂ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (one_le_seqA k₂)
    linarith [hA₂.1]
  have hd₂_pos : 0 < d₂ := by linarith
  have hA_ne : A₁ ≠ A₂ := by
    intro heq
    rw [heq] at hA₁
    exact Set.disjoint_left.mp (omegaSet_disjoint hk₁_ge1 hk₂_ge1 (by omega)) hA₁ hA₂
  have hnp : ¬ (sec3Line k₁ A₁).IsParallel (sec3Line k₂ A₂) :=
    not_parallel_axes hk₁_ge1 hk₂_ge1 hA₁ hA₂ hA_ne
  set c : ℝ := Real.cos (InnerProductGeometry.angle A₁ A₂)
  have hc_abs_le : |c| ≤ 1 := Real.abs_cos_le_one _
  have hinner : inner ℝ A₁ A₂ = c * d₁ * d₂ := by
    have hcos : c = inner ℝ A₁ A₂ / (d₁ * d₂) := by
      simp only [c, d₁, d₂, InnerProductGeometry.cos_angle]
    rw [hcos, div_mul_eq_mul_div, mul_div_assoc]
    field_simp [hd₁_pos.ne', hd₂_pos.ne']
  have hT₁_ge1 : 1 ≤ T₁ := by dsimp only [T₁]; exact_mod_cast one_le_seqT k₁
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₂_ge : (2 : ℝ) ^ (10 * seqA k₂) * T₁ ≤ T₂ := by
    dsimp only [T₁, T₂]; exact_mod_cast two_pow_mul_seqT_le hk₁_ge1 hlt
  have hT₂_pos : 0 < T₂ := by
    have : (0 : ℝ) < (2 : ℝ) ^ (10 * seqA k₂) * T₁ := by positivity
    linarith
  have hT₂_ge_pow : (2 : ℝ) ^ (10 * seqA k₂) ≤ T₂ := by nlinarith [hT₁_ge1, hT₂_ge]
  have hd₁_lt_d₂ : d₁ < d₂ := by
    have ha : 2 * seqA k₁ ≤ seqA k₂ := by
      have := mul_seqA_le_of_lt hk₁_ge1 hlt; omega
    have hpow : (2 : ℝ) ^ (2 * seqA k₁) ≤ (2 : ℝ) ^ seqA k₂ :=
      pow_le_pow_right₀ (by norm_num) ha
    linarith [hA₁.2, hA₂.1]
  have h2d1_le_cd2 : 2 * d₁ ≤ |c| * d₂ := by
    have hseqA1 : 100 ≤ seqA k₁ := by
      have h2 : seqA 2 = 100 := by simp [seqA]
      rw [← h2]; exact seqA_mono hk₁
    have h2d1_pow : (2 * d₁) ^ (40 : ℕ) ≤ d₂ := by
      have h1 : 2 * d₁ ≤ (2 : ℝ) ^ (2 * seqA k₁ + 1) := by
        rw [pow_succ']
        linarith [hA₁.2]
      have h2 : (2 * d₁) ^ (40 : ℕ) ≤ ((2 : ℝ) ^ (2 * seqA k₁ + 1)) ^ (40 : ℕ) :=
        pow_le_pow_left₀ (by positivity) h1 40
      have h3 : ((2 : ℝ) ^ (2 * seqA k₁ + 1)) ^ (40 : ℕ) = (2 : ℝ) ^ (80 * seqA k₁ + 40) := by
        rw [← pow_mul]; congr 1; ring
      have hexp : 80 * seqA k₁ + 40 ≤ seqA k₂ := by
        have := mul_seqA_le_of_lt hk₁_ge1 hlt; omega
      have h4 : (2 : ℝ) ^ (80 * seqA k₁ + 40) ≤ (2 : ℝ) ^ seqA k₂ :=
        pow_le_pow_right₀ (by norm_num) hexp
      linarith [h2, h3, h4, hA₂.1]
    have hrpow1 : 2 * d₁ ≤ d₂ ^ ((1 : ℝ) / 40) := by
      have hrew : 2 * d₁ = ((2 * d₁) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
        rw [← Real.rpow_natCast (2 * d₁) 40, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hrew]
      exact Real.rpow_le_rpow (by positivity) h2d1_pow (by norm_num)
    have hrpow2 : d₂ ^ ((1 : ℝ) / 40) = d₂ ^ (-(0.975 : ℝ)) * d₂ := by
      rw [show (1 : ℝ) / 40 = -(0.975 : ℝ) + 1 by norm_num, Real.rpow_add_one hd₂_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hang hd₂_pos.le
    linarith [hrpow1, hrpow2, hmul]
  set u : ℝ := 1 / (2 : ℝ) ^ (6 * seqA k₂)
  have hu_pos : 0 < u := by positivity
  have h9u_le : 9 * u ≤ ε := by
    have hk2_le_seqA : k₂ ≤ seqA k₂ := le_seqA hk₂_ge1
    have hceil : 9 / ε < (k₂ : ℝ) := by
      have h1 : 9 / ε ≤ (Nat.ceil (9 / ε) : ℝ) := Nat.le_ceil (9 / ε)
      have h2 : (Nat.ceil (9 / ε) + 1 : ℕ) < k₂ := hk₂
      have h3 : (Nat.ceil (9 / ε) : ℝ) + 1 < (k₂ : ℝ) := by exact_mod_cast h2
      linarith
    have hk2_lt_pow : (k₂ : ℝ) < (2 : ℝ) ^ k₂ := by exact_mod_cast Nat.lt_two_pow_self
    have hpow_le : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ (6 * seqA k₂) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h9div : 9 / ε ≤ (2 : ℝ) ^ (6 * seqA k₂) := by linarith
    have h9 : 9 ≤ (2 : ℝ) ^ (6 * seqA k₂) * ε := (div_le_iff₀ hε).mp h9div
    rw [show 9 * u = 9 / (2 : ℝ) ^ (6 * seqA k₂) by simp only [u]; ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hT1d2_le : T₁ * d₂ ≤ u * (T₂ * d₁) := by
    have hpow : (2 : ℝ) ^ (2 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂) ≤ (2 : ℝ) ^ (10 * seqA k₂) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : T₁ * d₂ * (2 : ℝ) ^ (6 * seqA k₂) ≤ T₂ := by
      calc T₁ * d₂ * (2 : ℝ) ^ (6 * seqA k₂)
          ≤ T₁ * (2 : ℝ) ^ (2 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂) := by gcongr; exact hA₂.2
        _ = ((2 : ℝ) ^ (2 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂)) * T₁ := by ring
        _ ≤ (2 : ℝ) ^ (10 * seqA k₂) * T₁ := by gcongr
        _ ≤ T₂ := hT₂_ge
    have h2 : T₁ * d₂ ≤ u * T₂ := by
      rw [show u * T₂ = T₂ / (2 : ℝ) ^ (6 * seqA k₂) by simp only [u]; ring,
        le_div_iff₀ (by positivity)]
      exact h1
    nlinarith [h2, hd₁_gt_one, mul_nonneg hu_pos.le hT₂_pos.le]
  have hT1d2sq_le : T₁ * d₂ ^ 2 ≤ u * (T₂ * d₁ ^ 2) := by
    have hpow : (2 : ℝ) ^ (4 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂) = (2 : ℝ) ^ (10 * seqA k₂) := by
      rw [← pow_add]; congr 1; ring
    have hd2sq : d₂ ^ 2 ≤ (2 : ℝ) ^ (4 * seqA k₂) := by
      calc d₂ ^ 2 ≤ ((2 : ℝ) ^ (2 * seqA k₂)) ^ 2 := pow_le_pow_left₀ hd₂_pos.le hA₂.2 2
        _ = (2 : ℝ) ^ (4 * seqA k₂) := by rw [← pow_mul]; congr 1; ring
    have h1 : T₁ * d₂ ^ 2 * (2 : ℝ) ^ (6 * seqA k₂) ≤ T₂ := by
      calc T₁ * d₂ ^ 2 * (2 : ℝ) ^ (6 * seqA k₂)
          ≤ T₁ * (2 : ℝ) ^ (4 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂) := by gcongr
        _ = ((2 : ℝ) ^ (4 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂)) * T₁ := by ring
        _ = (2 : ℝ) ^ (10 * seqA k₂) * T₁ := by rw [hpow]
        _ ≤ T₂ := hT₂_ge
    have h2 : T₁ * d₂ ^ 2 ≤ u * T₂ := by
      rw [show u * T₂ = T₂ / (2 : ℝ) ^ (6 * seqA k₂) by simp only [u]; ring,
        le_div_iff₀ (by positivity)]
      exact h1
    have hd1sq_ge1 : 1 ≤ d₁ ^ 2 := by nlinarith [hd₁_gt_one]
    nlinarith [h2, hd1sq_ge1, mul_nonneg hu_pos.le hT₂_pos.le]
  have hd2sq_le_uT2sq : d₂ ^ 2 ≤ u * T₂ ^ 2 := by
    have hd2sq : d₂ ^ 2 ≤ (2 : ℝ) ^ (4 * seqA k₂) := by
      calc d₂ ^ 2 ≤ ((2 : ℝ) ^ (2 * seqA k₂)) ^ 2 := pow_le_pow_left₀ hd₂_pos.le hA₂.2 2
        _ = (2 : ℝ) ^ (4 * seqA k₂) := by rw [← pow_mul]; congr 1; ring
    have hT2sq : (2 : ℝ) ^ (20 * seqA k₂) ≤ T₂ ^ 2 := by
      calc (2 : ℝ) ^ (20 * seqA k₂) = ((2 : ℝ) ^ (10 * seqA k₂)) ^ 2 := by
            rw [← pow_mul]; congr 1; ring
        _ ≤ T₂ ^ 2 := pow_le_pow_left₀ (by positivity) hT₂_ge_pow 2
    have hpow : (2 : ℝ) ^ (4 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂) ≤ (2 : ℝ) ^ (20 * seqA k₂) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show u * T₂ ^ 2 = T₂ ^ 2 / (2 : ℝ) ^ (6 * seqA k₂) by simp only [u]; ring,
      le_div_iff₀ (by positivity)]
    calc d₂ ^ 2 * (2 : ℝ) ^ (6 * seqA k₂)
        ≤ (2 : ℝ) ^ (4 * seqA k₂) * (2 : ℝ) ^ (6 * seqA k₂) := by gcongr
      _ ≤ (2 : ℝ) ^ (20 * seqA k₂) := hpow
      _ ≤ T₂ ^ 2 := hT2sq
  obtain ⟨hnum_eq, hden_eq⟩ := sec3Line_num_denom k₁ k₂ A₁ A₂
  have hD_pos : 0 < ‖cross3 (sec3Line k₁ A₁).dir (sec3Line k₂ A₂).dir‖ ^ 2 := by
    have hcr_ne : cross3 (sec3Line k₁ A₁).dir (sec3Line k₂ A₂).dir ≠ 0 := by
      intro h0; exact hnp ((Line3.isParallel_iff_cross3_eq_zero _ _).mpr h0)
    exact sq_pos_of_pos (norm_pos_iff.mpr hcr_ne)
  have hdist_sq : ((1 - ε) * d₁) ^ 2 ≤ lineDist (sec3Line k₁ A₁) (sec3Line k₂ A₂) ^ 2 := by
    rw [lineDist_sq_eq_of_not_parallel hnp]
    exact sec3Line_ratio_lower hε hε1 hd₁_pos hd₂_pos hd₁_lt_d₂ hT₁_pos hT₂_pos hc_abs_le
      hu_pos h9u_le h2d1_le_cd2 hT1d2_le hT1d2sq_le hd2sq_le_uT2sq hD_pos
      (by rw [hnum_eq, hinner]) (by rw [hden_eq, hinner])
  have hlhs_nonneg : 0 ≤ (1 - ε) * d₁ := mul_nonneg (by linarith) hd₁_pos.le
  nlinarith [hdist_sq, hlhs_nonneg, lineDist_nonneg (sec3Line k₁ A₁) (sec3Line k₂ A₂)]

/-- Corollary of Theorem 3.2 (`paper.tex:472`): in particular, `1 - ε ≤ lineDist ...`. -/
theorem distance_between_axes_ge :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ ε > 0, ∃ m₀ : ℕ, ∀ {k₁ k₂ : ℕ},
      k₀ < k₁ → m₀ < k₂ → k₁ < k₂ →
      ∀ {A₁ A₂ : R2}, A₁ ∈ omegaSet k₁ → A₂ ∈ omegaSet k₂ → AngleCond A₁ A₂ →
        1 - ε ≤ lineDist (sec3Line k₁ A₁) (sec3Line k₂ A₂) := by
  obtain ⟨k₀, hk₀, hmain⟩ := distance_between_axes
  refine ⟨k₀, hk₀, fun ε hε => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hmain ε hε
  refine ⟨m₀, ?_⟩
  intro k₁ k₂ hk₁ hk₂ hlt A₁ A₂ hA₁ hA₂ hang
  have h := hm₀ hk₁ hk₂ hlt hA₁ hA₂ hang
  by_cases hε1 : 1 ≤ ε
  · exact le_trans (by linarith) (lineDist_nonneg _ _)
  · have hnorm_ge : 1 ≤ ‖A₁‖ := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ seqA k₁ := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (one_le_seqA k₁)
      linarith [hA₁.1]
    have hmul : 1 - ε ≤ (1 - ε) * ‖A₁‖ := by nlinarith
    exact hmul.trans h

/-! ### Lemma 3.7: Ismailescu–Laskawiec Same-Slope Separation (`paper.tex:632-638`) -/

/-- **Lemma 3.7** (`\label{Ismailescu lemma}`, `paper.tex:632-638`, Ismailescu & Laskawiec 2019
Lemma 2.1): two same-slope twisted lines through `A₁, A₂` with `2r ≤ dist A₁ A₂`, `‖Aᵢ‖ ≤ R`,
and `8 r² T ≥ R⁴` are separated by at least `2r (1 - 1 / T)`. -/
theorem ismailescu_lemma {r R T : ℝ} (hr : 0 < r) (hR : 0 < R) (hT : 8 * r ^ 2 * T ≥ R ^ 4)
    {A₁ A₂ : R2} (hdist : 2 * r ≤ dist A₁ A₂) (h1 : ‖A₁‖ ≤ R) (h2 : ‖A₂‖ ≤ R) :
    2 * r * (1 - 1 / T) ≤
      lineDist
        ⟨embedXY A₁, mkR3 (A₁ 1) (-A₁ 0) T,
          mkR3_ne_zero_of_third_pos (by nlinarith [pow_pos hR 4, sq_pos_of_pos hr])⟩
        ⟨embedXY A₂, mkR3 (A₂ 1) (-A₂ 0) T,
          mkR3_ne_zero_of_third_pos (by nlinarith [pow_pos hR 4, sq_pos_of_pos hr])⟩ := by
  have hT_pos : 0 < T := by nlinarith [pow_pos hR 4, sq_pos_of_pos hr]
  set ℓ₁ : Line3 := ⟨embedXY A₁, mkR3 (A₁ 1) (-A₁ 0) T, mkR3_ne_zero_of_third_pos hT_pos⟩
  set ℓ₂ : Line3 := ⟨embedXY A₂, mkR3 (A₂ 1) (-A₂ 0) T, mkR3_ne_zero_of_third_pos hT_pos⟩
  by_cases hT1 : T ≤ 1
  · have hdiv : 1 ≤ 1 / T := (le_div_iff₀ hT_pos).mpr (by linarith)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      (lineDist_nonneg ℓ₁ ℓ₂)
  push Not at hT1
  have hA_ne : A₁ ≠ A₂ := by
    intro heq
    rw [heq, dist_self] at hdist
    linarith
  have hnp : ¬ ℓ₁.IsParallel ℓ₂ := by
    rw [Line3.isParallel_iff]
    rintro ⟨c, _, hdir⟩
    have hc2 : T = c * T := by
      have := congrFun (congrArg WithLp.ofLp hdir) 2
      simpa [ℓ₁, ℓ₂] using this
    have hc1 : c = 1 := by nlinarith
    have h0 : A₂ 1 = A₁ 1 := by
      have := congrFun (congrArg WithLp.ofLp hdir) 0
      simpa [ℓ₁, ℓ₂, hc1] using this
    have h1' : A₂ 0 = A₁ 0 := by
      have := congrFun (congrArg WithLp.ofLp hdir) 1
      simp only [ℓ₁, ℓ₂, hc1, one_smul, mkR3_apply_one] at this
      linarith
    apply hA_ne
    ext i
    fin_cases i
    · exact h1'.symm
    · exact h0.symm
  set d : ℝ := dist A₁ A₂
  have hd_pos : 0 < d := by linarith
  set Δ : ℝ := A₁ 0 * A₂ 1 - A₁ 1 * A₂ 0
  have hnum : inner ℝ (ℓ₂.base - ℓ₁.base) (cross3 ℓ₁.dir ℓ₂.dir) = T * d ^ 2 := by
    rw [inner_R3, dist_sq_R2]
    simp only [ℓ₁, ℓ₂, PiLp.sub_apply, embedXY_apply_zero, embedXY_apply_one, embedXY_apply_two,
      cross3_apply_zero, cross3_apply_one, cross3_apply_two, mkR3_apply_zero, mkR3_apply_one,
      mkR3_apply_two]
    ring
  have hden : ‖cross3 ℓ₁.dir ℓ₂.dir‖ ^ 2 = T ^ 2 * d ^ 2 + Δ ^ 2 := by
    rw [norm_sq_R3, dist_sq_R2]
    simp only [ℓ₁, ℓ₂, Δ, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    ring
  have hΔsq : Δ ^ 2 ≤ R ^ 4 := by
    have hlag : Δ ^ 2 ≤ ‖A₁‖ ^ 2 * ‖A₂‖ ^ 2 := by
      rw [norm_sq_R2, norm_sq_R2]
      dsimp only [Δ]
      nlinarith [sq_nonneg (A₁ 0 * A₂ 0 + A₁ 1 * A₂ 1)]
    have h1sq : ‖A₁‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq : ‖A₂‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc Δ ^ 2 ≤ ‖A₁‖ ^ 2 * ‖A₂‖ ^ 2 := hlag
      _ ≤ R ^ 2 * R ^ 2 := mul_le_mul h1sq h2sq (sq_nonneg _) (sq_nonneg _)
      _ = R ^ 4 := by ring
  have hΔ_le : Δ ^ 2 ≤ 2 * d ^ 2 * T := by
    have hdsq : (2 * r) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
    nlinarith [hΔsq, hT, hdsq, hT_pos]
  have hden_pos : 0 < T ^ 2 * d ^ 2 + Δ ^ 2 := by positivity
  have hden_le : T ^ 2 * d ^ 2 + Δ ^ 2 ≤ d ^ 2 * T * (T + 2) := by nlinarith [hΔ_le]
  have hsq : (2 * r * (1 - 1 / T)) ^ 2 ≤ lineDist ℓ₁ ℓ₂ ^ 2 := by
    rw [lineDist_sq_eq_of_not_parallel hnp, hnum, hden, le_div_iff₀ hden_pos]
    have h1' : (2 * r * (1 - 1 / T)) ^ 2 * (T ^ 2 * d ^ 2 + Δ ^ 2) ≤
        (2 * r * (1 - 1 / T)) ^ 2 * (d ^ 2 * T * (T + 2)) := by gcongr
    have hT_ineq : (1 - 1 / T) ^ 2 * (T + 2) ≤ T := by
      have hrew : (1 - 1 / T) ^ 2 * (T + 2) = (T - 1) ^ 2 * (T + 2) / T ^ 2 := by
        field_simp [hT_pos.ne']
      rw [hrew, div_le_iff₀ (sq_pos_of_pos hT_pos)]
      nlinarith [hT1]
    have h2' : (2 * r) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
    calc (2 * r * (1 - 1 / T)) ^ 2 * (T ^ 2 * d ^ 2 + Δ ^ 2)
        ≤ (2 * r * (1 - 1 / T)) ^ 2 * (d ^ 2 * T * (T + 2)) := h1'
      _ = (2 * r) ^ 2 * (d ^ 2 * T) * ((1 - 1 / T) ^ 2 * (T + 2)) := by ring
      _ ≤ (2 * r) ^ 2 * (d ^ 2 * T) * T := by gcongr
      _ ≤ d ^ 2 * (d ^ 2 * T) * T := by gcongr
      _ = (T * d ^ 2) ^ 2 := by ring
  have hlhs_nonneg : 0 ≤ 2 * r * (1 - 1 / T) := by
    have : 1 / T ≤ 1 := (div_le_one hT_pos).mpr hT1.le
    exact mul_nonneg (by positivity) (by linarith)
  nlinarith [hsq, hlhs_nonneg, lineDist_nonneg ℓ₁ ℓ₂]

/-! ### Theorem 3.6: Uniform Separation Outside a Large Ball (`paper.tex:625-645`) -/

/-- **Theorem 3.6** (`\label{distance between axises outside a ball}`, `paper.tex:625-645`):
For every `ε > 0`, there exists `M ≥ 1` such that for all `k₁, k₂ > M` and `x₁ ∈ Ω_{k₁}`,
`x₂ ∈ Ω_{k₂}`, if either (`k₁ = k₂` and `dist x₁ x₂ ≥ 1`) or the pair satisfies `AngleCond`
(ordered from smaller to larger annulus), then `1 - ε ≤ lineDist (sec3Line k₁ x₁) (sec3Line k₂ x₂)`.
-/
theorem distance_between_axes_outside_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {k₁ k₂ : ℕ}, M < k₁ → M < k₂ →
      ∀ {x₁ x₂ : R2}, x₁ ∈ omegaSet k₁ → x₂ ∈ omegaSet k₂ →
      ((k₁ = k₂ ∧ 1 ≤ dist x₁ x₂) ∨ (k₁ < k₂ ∧ AngleCond x₁ x₂) ∨ (k₂ < k₁ ∧ AngleCond x₂ x₁)) →
        1 - ε ≤ lineDist (sec3Line k₁ x₁) (sec3Line k₂ x₂) := by
  obtain ⟨k₀, hk₀, hcross⟩ := distance_between_axes_ge
  obtain ⟨m₀, hm₀⟩ := hcross ε hε
  refine ⟨max (max k₀ m₀) (max 1 (Nat.ceil (1 / ε))), le_trans (le_max_left 1 _) (le_max_right _ _),
    ?_⟩
  intro k₁ k₂ hk₁ hk₂ x₁ x₂ hx₁ hx₂ hcase
  rcases hcase with ⟨rfl, hdist⟩ | ⟨hlt, hang⟩ | ⟨hlt, hang⟩
  · have hk_ge2 : 2 ≤ k₁ := by
      have : 1 ≤ max (max k₀ m₀) (max 1 (Nat.ceil (1 / ε))) :=
        le_trans (le_max_left 1 _) (le_max_right _ _)
      omega
    have hT_ge : (2 : ℝ) ^ (10 * seqA k₁) ≤ (seqT k₁ : ℝ) := by
      exact_mod_cast two_pow_le_seqT hk_ge2
    have hR_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * seqA k₁) := by positivity
    have hT_cond : 8 * (1 / 2 : ℝ) ^ 2 * (seqT k₁ : ℝ) ≥ ((2 : ℝ) ^ (2 * seqA k₁)) ^ 4 := by
      have hpow : ((2 : ℝ) ^ (2 * seqA k₁)) ^ 4 = (2 : ℝ) ^ (8 * seqA k₁) := by
        rw [← pow_mul]; congr 1; ring
      have hle : (2 : ℝ) ^ (8 * seqA k₁) ≤ (2 : ℝ) ^ (10 * seqA k₁) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hism := ismailescu_lemma (r := 1 / 2) (R := (2 : ℝ) ^ (2 * seqA k₁)) (T := (seqT k₁ : ℝ))
      (by norm_num) hR_pos hT_cond (by linarith) hx₁.2 hx₂.2
    have hceil : 1 / ε < (k₁ : ℝ) := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
      have h2 : Nat.ceil (1 / ε) < k₁ :=
        lt_of_le_of_lt (le_trans (le_max_right 1 _) (le_max_right _ _)) hk₁
      have h3 : (Nat.ceil (1 / ε) : ℝ) < (k₁ : ℝ) := by exact_mod_cast h2
      linarith
    have hk_le_T : (k₁ : ℝ) ≤ (seqT k₁ : ℝ) := by
      have h1 : k₁ ≤ seqA k₁ := le_seqA (by omega)
      have h2 : k₁ ≤ 2 ^ k₁ := Nat.le_of_lt Nat.lt_two_pow_self
      have h3 : 2 ^ k₁ ≤ 2 ^ (10 * seqA k₁) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (10 * seqA k₁) ≤ seqT k₁ := two_pow_le_seqT hk_ge2
      exact_mod_cast le_trans h2 (le_trans h3 h4)
    have hT_pos : (0 : ℝ) < (seqT k₁ : ℝ) := Nat.cast_pos.mpr (seqT_pos k₁)
    have hinv_le : 1 / (seqT k₁ : ℝ) ≤ ε := by
      rw [div_le_iff₀ hT_pos]
      have h1 : 1 ≤ (k₁ : ℝ) * ε := (div_le_iff₀ hε).mp hceil.le
      nlinarith [h1, hk_le_T, hε]
    have hrew : 2 * (1 / 2 : ℝ) * (1 - 1 / (seqT k₁ : ℝ)) = 1 - 1 / (seqT k₁ : ℝ) := by ring
    rw [hrew] at hism
    exact le_trans (by linarith) hism
  · have hk₀' : k₀ < k₁ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁
    have hm₀' : m₀ < k₂ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk₂
    exact hm₀ hk₀' hm₀' hlt hx₁ hx₂ hang
  · have hk₀' : k₀ < k₂ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk₂
    have hm₀' : m₀ < k₁ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk₁
    rw [lineDist_comm]
    exact hm₀ hk₀' hm₀' hlt hx₂ hx₁ hang

/-! ### Polar Angle, Circular Sectors, and Lipschitz Frontier Estimates -/

/-- Polar angle of a point `x ∈ ℝ²` in `[0, 2π)`, defined by shifting `Complex.arg ⟨x 0, x 1⟩`
from `(-π, π]` into `[0, 2π)`. -/
noncomputable def polarAngle (x : R2) : ℝ :=
  let a := Complex.arg ⟨x 0, x 1⟩
  if a < 0 then a + 2 * Real.pi else a

lemma polarAngle_def (x : R2) :
    polarAngle x =
      if Complex.arg ⟨x 0, x 1⟩ < 0 then Complex.arg ⟨x 0, x 1⟩ + 2 * Real.pi
      else Complex.arg ⟨x 0, x 1⟩ := by rfl

lemma polarAngle_nonneg (x : R2) : 0 ≤ polarAngle x := by
  unfold polarAngle
  dsimp only
  split_ifs with h
  · linarith [Complex.neg_pi_lt_arg ⟨x 0, x 1⟩]
  · linarith

lemma polarAngle_lt_two_pi (x : R2) : polarAngle x < 2 * Real.pi := by
  unfold polarAngle
  dsimp only
  split_ifs with h
  · linarith
  · linarith [Complex.arg_le_pi ⟨x 0, x 1⟩, Real.pi_pos]

lemma polarAngle_mem_Ico (x : R2) : polarAngle x ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨polarAngle_nonneg x, polarAngle_lt_two_pi x⟩

private lemma norm_complex_mk_R2 (x : R2) : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := by
  have hsq : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_R2]
    ring
  nlinarith [norm_nonneg (⟨x 0, x 1⟩ : ℂ), norm_nonneg x]

lemma norm_mul_cos_polarAngle (x : R2) : ‖x‖ * Real.cos (polarAngle x) = x 0 := by
  unfold polarAngle
  dsimp only
  rw [← norm_complex_mk_R2 x]
  split_ifs
  · rw [Real.cos_add_two_pi]; exact Complex.norm_mul_cos_arg ⟨x 0, x 1⟩
  · exact Complex.norm_mul_cos_arg ⟨x 0, x 1⟩

lemma norm_mul_sin_polarAngle (x : R2) : ‖x‖ * Real.sin (polarAngle x) = x 1 := by
  unfold polarAngle
  dsimp only
  rw [← norm_complex_mk_R2 x]
  split_ifs
  · rw [Real.sin_add_two_pi]; exact Complex.norm_mul_sin_arg ⟨x 0, x 1⟩
  · exact Complex.norm_mul_sin_arg ⟨x 0, x 1⟩

lemma mkR2_polar (x : R2) :
    mkR2 (‖x‖ * Real.cos (polarAngle x)) (‖x‖ * Real.sin (polarAngle x)) = x := by
  rw [norm_mul_cos_polarAngle, norm_mul_sin_polarAngle, mkR2_eta]

private lemma continuous_toComplex_R2 : Continuous (fun y : R2 => (⟨y 0, y 1⟩ : ℂ)) := by
  have h0 : Continuous (fun y : R2 => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun y : R2 => y 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hsum : Continuous (fun y : R2 => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  refine hsum.congr fun y => ?_
  apply Complex.ext <;> simp

private lemma polarAngle_eq_arg_neg_add_pi {x : R2} (hx : x 0 < 0 ∨ x 1 ≠ 0) :
    polarAngle x = Complex.arg (-(⟨x 0, x 1⟩ : ℂ)) + Real.pi := by
  set z : ℂ := ⟨x 0, x 1⟩
  change (if Complex.arg z < 0 then Complex.arg z + 2 * Real.pi else Complex.arg z) =
    Complex.arg (-z) + Real.pi
  rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
  · have harg_neg : Complex.arg z < 0 := Complex.arg_neg_iff.mpr hneg
    have hneg_eq : Complex.arg (-z) = Complex.arg z + Real.pi :=
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg
    simp only [harg_neg, ↓reduceIte, hneg_eq]; ring
  · have hx0 : x 0 < 0 := by
      rcases hx with h | h
      · exact h
      · exact absurd hzero h
    have harg_pi : Complex.arg z = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      exact ⟨hx0, hzero⟩
    have hneg_zero : Complex.arg (-z) = 0 := by
      rw [Complex.arg_eq_zero_iff]
      simp [z, hzero, hx0.le]
    simp only [harg_pi, not_lt.mpr Real.pi_pos.le, ↓reduceIte, hneg_zero, zero_add]
  · have harg_nneg : ¬ Complex.arg z < 0 := fun h => not_lt.mpr hpos.le (Complex.arg_neg_iff.mp h)
    have hneg_eq : Complex.arg (-z) = Complex.arg z - Real.pi :=
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hpos
    simp only [harg_nneg, ↓reduceIte, hneg_eq]; ring

private lemma continuousAt_polarAngle {x : R2} (hx : x 0 < 0 ∨ x 1 ≠ 0) :
    ContinuousAt polarAngle x := by
  let f : R2 → ℂ := fun y => -(⟨y 0, y 1⟩ : ℂ)
  have hf_cont : Continuous f := continuous_toComplex_R2.neg
  have hf_slit : f x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases hx with h | h
    · left; simp [f, h]
    · right; simp [f, h]
  have hcont_g : ContinuousAt (fun y : R2 => Complex.arg (f y) + Real.pi) x :=
    ((Complex.continuousAt_arg hf_slit).comp hf_cont.continuousAt).add continuousAt_const
  have hev : (fun y : R2 => Complex.arg (f y) + Real.pi) =ᶠ[𝓝 x] polarAngle := by
    have h0 : Continuous (fun y : R2 => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    have h1 : Continuous (fun y : R2 => y 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    have hopen : IsOpen {y : R2 | y 0 < 0 ∨ y 1 ≠ 0} :=
      (isOpen_lt h0 continuous_const).union (isOpen_ne_fun h1 continuous_const)
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (polarAngle_eq_arg_neg_add_pi hy).symm
  exact hcont_g.congr hev

private lemma norm_mkR2_cos_sin_sub_le (r a b : ℝ) (hr : 0 ≤ r) :
    ‖mkR2 (r * Real.cos a) (r * Real.sin a) - mkR2 (r * Real.cos b) (r * Real.sin b)‖ ≤
      r * |a - b| := by
  have hsq :
      ‖mkR2 (r * Real.cos a) (r * Real.sin a) - mkR2 (r * Real.cos b) (r * Real.sin b)‖ ^ 2 ≤
        (r * |a - b|) ^ 2 := by
    rw [norm_sq_R2]
    simp only [PiLp.sub_apply, mkR2_apply_zero, mkR2_apply_one]
    have htrig :
        (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
          4 * Real.sin ((a - b) / 2) ^ 2 := by
      have h1 : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
      have h2 : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
      have h3 : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
        Real.cos_sub a b
      have h4 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
        have := Real.cos_two_mul' ((a - b) / 2)
        have hsq' : Real.cos ((a - b) / 2) ^ 2 = 1 - Real.sin ((a - b) / 2) ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq ((a - b) / 2)]
        rw [show 2 * ((a - b) / 2) = a - b by ring] at this
        linarith
      nlinarith
    have hsin : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((a - b) / 2)), ← sq_abs ((a - b) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hfac :
        (r * Real.cos a - r * Real.cos b) ^ 2 + (r * Real.sin a - r * Real.sin b) ^ 2 =
          r ^ 2 * ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) := by ring
    rw [hfac, htrig, mul_pow, sq_abs]
    nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (mkR2 (r * Real.cos a) (r * Real.sin a) -
    mkR2 (r * Real.cos b) (r * Real.sin b)), mul_nonneg hr (abs_nonneg (a - b))]

private lemma norm_fin1_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg u, abs_nonneg (u 0)]

private lemma sphere_isLipschitzClass {r : ℝ} (hr : 0 < r) :
    ZLattice.IsLipschitzClass 2 1 (2 * Real.pi * r) (Metric.sphere (0 : R2) r) := by
  rw [ZLattice.isLipschitzClass_iff]
  refine ⟨Nat.one_pos, by positivity,
    fun _ u => mkR2 (r * Real.cos (2 * Real.pi * u 0)) (r * Real.sin (2 * Real.pi * u 0)),
    ?_, ?_⟩
  · intro _ u _ v _
    have h := norm_mkR2_cos_sin_sub_le r (2 * Real.pi * u 0) (2 * Real.pi * v 0) hr.le
    have habs : |2 * Real.pi * u 0 - 2 * Real.pi * v 0| = 2 * Real.pi * ‖u - v‖ := by
      rw [show 2 * Real.pi * u 0 - 2 * Real.pi * v 0 = 2 * Real.pi * (u - v) 0 by
        simp [PiLp.sub_apply]; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        norm_fin1_eq_abs]
    rw [habs] at h
    linarith
  · intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    let u : EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ![polarAngle x / (2 * Real.pi)]
    have hu0 : u 0 = polarAngle x / (2 * Real.pi) := by simp [u]
    refine Set.mem_iUnion.mpr ⟨0, u, ZLattice.mem_unitCube_iff.mpr fun j => ?_, ?_⟩
    · fin_cases j
      dsimp only
      rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, hu0]
      exact ⟨div_nonneg (polarAngle_nonneg x) (by positivity),
        (div_le_one (by positivity)).mpr (polarAngle_lt_two_pi x).le⟩
    · dsimp only
      rw [hu0, mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ← hx, mkR2_polar]

private lemma frontier_ball_isLipschitzClass {r : ℝ} (hr : 0 < r) :
    ZLattice.IsLipschitzClass 2 1 (2 * Real.pi * r) (frontier (Metric.ball (0 : R2) r)) :=
  (sphere_isLipschitzClass hr).mono_subset frontier_ball_subset_sphere

/-! ### Lattice Density and Lemma 3.4 (Widmer in `ℝ²`, `paper.tex:585-607`) -/

/-- The normalized lattice-point count `|B²_r(0) ∩ L| / (π r²)` converges to
`1 / ZLattice.covolume L volume` as `r → ∞`. -/
theorem latticeDensity_tendsto (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L] :
    Filter.Tendsto
      (fun r : ℝ => ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r ^ 2))
      Filter.atTop (nhds (1 / ZLattice.covolume L volume)) := by
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  set C₀ : ℝ := (2 : ℝ) ^ ((3 * (2 : ℝ) ^ 2) / 2)
  set lam : ℝ := ZLattice.shortestVectorNorm (by omega) L
  have hlam_pos : 0 < lam := ZLattice.shortestVectorNorm_pos (by omega) L
  let bound : ℝ → ℝ := fun r => C₀ * (2 * Real.pi * r / lam + 1) / (Real.pi * r ^ 2)
  have hbound_zero : Filter.Tendsto bound Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ => (C₀ * 2 / lam) * r⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (C₀ * 2 / lam))
    have h2 : Filter.Tendsto (fun r : ℝ => (C₀ / Real.pi) * (r ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have hr2 : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop (by norm_num)
      simpa using ((tendsto_inv_atTop_zero.comp hr2).const_mul (C₀ / Real.pi))
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [bound]
    field_simp [hr.ne', Real.pi_pos.ne', hlam_pos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hbound_zero) ε hε
  refine ⟨max R 1, fun r hr => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R 1) hr)
  have hR_le : R ≤ r := le_trans (le_max_left R 1) hr
  have hwid := ZLattice.abs_ncard_inter_sub_volume_div_covolume_le_add_one
    (D := 2) (by omega) L Metric.isBounded_ball (frontier_ball_isLipschitzClass hr_pos)
  rw [volume_real_ball_R2 0 hr_pos.le] at hwid
  simp only [Nat.cast_one, mul_one, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hwid
  have hpi_r2_pos : 0 < Real.pi * r ^ 2 := by positivity
  have hdiff :
      |((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r ^ 2) -
          1 / ZLattice.covolume L volume| ≤ bound r := by
    have hrew :
        ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r ^ 2) -
            1 / ZLattice.covolume L volume =
          (((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) -
              Real.pi * r ^ 2 / ZLattice.covolume L volume) / (Real.pi * r ^ 2) := by
      field_simp [hpi_r2_pos.ne', hcov_pos.ne']
    rw [hrew, abs_div, abs_of_pos hpi_r2_pos]
    exact div_le_div_of_nonneg_right hwid hpi_r2_pos.le
  have hb_lt : bound r < ε := by
    have hb := hR r hR_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    exact hb
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hdiff hb_lt

/-- The asymptotic density `latticeDensity L` equals `1 / ZLattice.covolume L volume`. -/
theorem latticeDensity_eq_inv_covolume (L : Submodule ℤ R2) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    latticeDensity L = 1 / ZLattice.covolume L volume := by
  rw [latticeDensity_def]
  exact (latticeDensity_tendsto L).limUnder_eq

/-- Every full discrete lattice in `ℝ²` has strictly positive asymptotic density. -/
theorem latticeDensity_pos (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < latticeDensity L := by
  rw [latticeDensity_eq_inv_covolume L]
  exact one_div_pos.mpr (ZLattice.covolume_pos L volume)

/-- Bounded Lipschitz-boundary lattice counting in `ℝ²` (without convexity). -/
theorem widmer_lattice_count_R2_of_isBounded (L : Submodule ℤ R2) [DiscreteTopology L]
    [IsZLattice ℝ L] (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ (M : ℕ) (S : Set R2), Bornology.IsBounded S →
      ZLattice.IsLipschitzClass 2 M K (frontier S) →
      |(((S ∩ (L : Set R2)).ncard : ℝ) - latticeDensity L * volume.real S)| ≤ C * (M : ℝ) := by
  set C₀ : ℝ := (2 : ℝ) ^ ((3 * (2 : ℝ) ^ 2) / 2)
  set lam : ℝ := ZLattice.shortestVectorNorm (by omega) L
  have hlam_pos : 0 < lam := ZLattice.shortestVectorNorm_pos (by omega) L
  refine ⟨C₀ * (K / lam + 1), by positivity, fun M S hSb hLip => ?_⟩
  have hwid := ZLattice.abs_ncard_inter_sub_volume_div_covolume_le_add_one
    (D := 2) (by omega) L hSb hLip
  simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hwid
  rw [latticeDensity_eq_inv_covolume L, one_div_mul_eq_div]
  linarith

/-- **Lemma 3.4** (Widmer 2011 Theorem 2.4 in `ℝ²`, `paper.tex:602-607`):
For every planar lattice `L` and Lipschitz constant `K ≥ 0`, there is a constant `C > 0`
(depending only on `L` and `K`) such that every convex bounded `S ⊆ ℝ²` with
`frontier S ∈ Lip(2, M, K)` satisfies
`|#(S ∩ L) - latticeDensity L * volume.real S| ≤ C * M`. -/
theorem widmer_lattice_count_R2 (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ (M : ℕ) (S : Set R2), Convex ℝ S → Bornology.IsBounded S →
      ZLattice.IsLipschitzClass 2 M K (frontier S) →
      |(((S ∩ (L : Set R2)).ncard : ℝ) - latticeDensity L * volume.real S)| ≤ C * (M : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := widmer_lattice_count_R2_of_isBounded L K hK
  exact ⟨C, hCpos, fun M S _ hSb hLip => hC M S hSb hLip⟩

/-! ### Lemma 3.5: Uniform Angular Distribution of Lattice Points (`paper.tex:608-624`) -/

/-- The circular sector of radius `r` and angular range `[θ₁, θ₂]` (excluding the origin). -/
def sectorSet (r θ₁ θ₂ : ℝ) : Set R2 :=
  {x : R2 | x ≠ 0 ∧ ‖x‖ < r ∧ θ₁ ≤ polarAngle x ∧ polarAngle x ≤ θ₂}

lemma mem_sectorSet_iff {r θ₁ θ₂ : ℝ} {x : R2} :
    x ∈ sectorSet r θ₁ θ₂ ↔ x ≠ 0 ∧ ‖x‖ < r ∧ θ₁ ≤ polarAngle x ∧ polarAngle x ≤ θ₂ := by rfl

private lemma radialSegment_isLipschitzClass {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ZLattice.IsLipschitzClass 2 1 (2 * Real.pi * r)
      ((fun t : ℝ => mkR2 (t * r * Real.cos θ) (t * r * Real.sin θ)) '' Set.Icc 0 1) := by
  rw [ZLattice.isLipschitzClass_iff]
  refine ⟨Nat.one_pos, by positivity,
    fun _ u => mkR2 (u 0 * r * Real.cos θ) (u 0 * r * Real.sin θ), ?_, ?_⟩
  · intro _ u _ v _
    have hsq :
        ‖mkR2 (u 0 * r * Real.cos θ) (u 0 * r * Real.sin θ) -
            mkR2 (v 0 * r * Real.cos θ) (v 0 * r * Real.sin θ)‖ ^ 2 =
          (r * ‖u - v‖) ^ 2 := by
      rw [norm_sq_R2, norm_fin1_eq_abs, mul_pow, sq_abs]
      simp only [PiLp.sub_apply, mkR2_apply_zero, mkR2_apply_one]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hnorm :
        ‖mkR2 (u 0 * r * Real.cos θ) (u 0 * r * Real.sin θ) -
            mkR2 (v 0 * r * Real.cos θ) (v 0 * r * Real.sin θ)‖ = r * ‖u - v‖ := by
      nlinarith [norm_nonneg (mkR2 (u 0 * r * Real.cos θ) (u 0 * r * Real.sin θ) -
        mkR2 (v 0 * r * Real.cos θ) (v 0 * r * Real.sin θ)),
        mul_nonneg hr.le (norm_nonneg (u - v))]
    rw [hnorm]
    have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg hr.le (norm_nonneg (u - v))]
  · rintro _ ⟨t, ht, rfl⟩
    let u : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![t]
    refine Set.mem_iUnion.mpr ⟨0, u, ZLattice.mem_unitCube_iff.mpr fun j => ?_, ?_⟩
    · fin_cases j; simpa [u] using ht
    · simp [u]

private lemma circularArc_isLipschitzClass {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ ≤ 2 * Real.pi) :
    ZLattice.IsLipschitzClass 2 1 (2 * Real.pi * r)
      ((fun t : ℝ => mkR2 (r * Real.cos (θ₁ + t * (θ₂ - θ₁)))
        (r * Real.sin (θ₁ + t * (θ₂ - θ₁)))) '' Set.Icc 0 1) := by
  rw [ZLattice.isLipschitzClass_iff]
  refine ⟨Nat.one_pos, by positivity,
    fun _ u => mkR2 (r * Real.cos (θ₁ + u 0 * (θ₂ - θ₁)))
      (r * Real.sin (θ₁ + u 0 * (θ₂ - θ₁))), ?_, ?_⟩
  · intro _ u _ v _
    have h := norm_mkR2_cos_sin_sub_le r (θ₁ + u 0 * (θ₂ - θ₁)) (θ₁ + v 0 * (θ₂ - θ₁)) hr.le
    have habs : |(θ₁ + u 0 * (θ₂ - θ₁)) - (θ₁ + v 0 * (θ₂ - θ₁))| =
        (θ₂ - θ₁) * ‖u - v‖ := by
      rw [show (θ₁ + u 0 * (θ₂ - θ₁)) - (θ₁ + v 0 * (θ₂ - θ₁)) =
        (θ₂ - θ₁) * (u - v) 0 by simp [PiLp.sub_apply]; ring,
        abs_mul, abs_of_pos (by linarith), norm_fin1_eq_abs]
    rw [habs] at h
    have hdiff_le : θ₂ - θ₁ ≤ 2 * Real.pi := by linarith
    calc _ ≤ r * ((θ₂ - θ₁) * ‖u - v‖) := h
      _ = (θ₂ - θ₁) * r * ‖u - v‖ := by ring
      _ ≤ 2 * Real.pi * r * ‖u - v‖ := by gcongr
  · rintro _ ⟨t, ht, rfl⟩
    let u : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![t]
    refine Set.mem_iUnion.mpr ⟨0, u, ZLattice.mem_unitCube_iff.mpr fun j => ?_, ?_⟩
    · fin_cases j; simpa [u] using ht
    · simp [u]

/-- The frontier of `sectorSet r θ₁ θ₂` belongs to `ZLattice.IsLipschitzClass 2 3 (2 * π * r)`. -/
lemma frontier_sectorSet_isLipschitzClass {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ ≤ 2 * Real.pi) :
    ZLattice.IsLipschitzClass 2 3 (2 * Real.pi * r) (frontier (sectorSet r θ₁ θ₂)) := by
  let seg1 : Set R2 :=
    (fun t : ℝ => mkR2 (t * r * Real.cos θ₁) (t * r * Real.sin θ₁)) '' Set.Icc 0 1
  let seg2 : Set R2 :=
    (fun t : ℝ => mkR2 (t * r * Real.cos θ₂) (t * r * Real.sin θ₂)) '' Set.Icc 0 1
  let arc : Set R2 :=
    (fun t : ℝ => mkR2 (r * Real.cos (θ₁ + t * (θ₂ - θ₁)))
      (r * Real.sin (θ₁ + t * (θ₂ - θ₁)))) '' Set.Icc 0 1
  have hunion : ZLattice.IsLipschitzClass 2 3 (2 * Real.pi * r) ((seg1 ∪ seg2) ∪ arc) := by
    have h12' := (radialSegment_isLipschitzClass hr θ₁).union (radialSegment_isLipschitzClass hr θ₂)
    have h123 := h12'.union (circularArc_isLipschitzClass hr h0 h12 h2)
    simpa [max_self] using h123
  refine hunion.mono_subset ?_
  intro x ⟨hx_cl, hx_nint⟩
  have hnorm_le : ‖x‖ ≤ r := by
    have hsub : sectorSet r θ₁ θ₂ ⊆ Metric.closedBall (0 : R2) r := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy.2.1.le
    have hx_cb := closure_minimal hsub Metric.isClosed_closedBall hx_cl
    rwa [Metric.mem_closedBall, dist_zero_right] at hx_cb
  by_cases hx0 : x = 0
  · left; left
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [hx0]
  by_cases hray : 0 ≤ x 0 ∧ x 1 = 0
  · have hx0_pos : 0 < x 0 := by
      rcases eq_or_lt_of_le hray.1 with heq | hlt
      · exfalso; apply hx0; ext i; fin_cases i <;> simp [heq.symm, hray.2]
      · exact hlt
    have hnorm_x : ‖x‖ = x 0 := by
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 := by rw [norm_sq_R2, hray.2]; ring
      nlinarith [norm_nonneg x]
    by_cases hθ1 : θ₁ = 0
    · left; left
      refine ⟨x 0 / r, ⟨div_nonneg hx0_pos.le hr.le, (div_le_one hr).mpr (by linarith)⟩, ?_⟩
      dsimp only
      rw [hθ1, Real.cos_zero, Real.sin_zero, div_mul_cancel₀ _ hr.ne']
      ext i; fin_cases i <;> simp [hray.2]
    by_cases hθ2 : θ₂ = 2 * Real.pi
    · left; right
      refine ⟨x 0 / r, ⟨div_nonneg hx0_pos.le hr.le, (div_le_one hr).mpr (by linarith)⟩, ?_⟩
      dsimp only
      rw [hθ2, Real.cos_two_pi, Real.sin_two_pi, div_mul_cancel₀ _ hr.ne']
      ext i; fin_cases i <;> simp [hray.2]
    exfalso
    have hθ1_pos : 0 < θ₁ := lt_of_le_of_ne h0 (Ne.symm hθ1)
    have hθ2_lt : θ₂ < 2 * Real.pi := lt_of_le_of_ne h2 hθ2
    set δ : ℝ := min θ₁ (2 * Real.pi - θ₂)
    have hδ_pos : 0 < δ := lt_min hθ1_pos (by linarith)
    let g : R2 → ℂ := fun y => ⟨y 0, y 1⟩
    have hg_slit : g x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; simp [g, hx0_pos]
    have harg_cont : ContinuousAt (fun y : R2 => Complex.arg (g y)) x :=
      (Complex.continuousAt_arg hg_slit).comp continuous_toComplex_R2.continuousAt
    have harg_x : Complex.arg (g x) = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨hx0_pos.le, hray.2⟩
    have hnhds : ∀ᶠ y in 𝓝 x, |Complex.arg (g y)| < δ := by
      have h := harg_cont.eventually (Metric.ball_mem_nhds (Complex.arg (g x)) hδ_pos)
      filter_upwards [h] with y hy
      simpa [harg_x, Real.dist_eq] using hy
    obtain ⟨U, hUsub, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hnhds
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hx_cl U hUopen hxU
    have hy_abs : |Complex.arg (g y)| < δ := hUsub hyU
    have hy_lo : θ₁ ≤ polarAngle y := hyS.2.2.1
    have hy_hi : polarAngle y ≤ θ₂ := hyS.2.2.2
    unfold polarAngle at hy_lo hy_hi
    dsimp only at hy_lo hy_hi
    have hδ1 : δ ≤ θ₁ := min_le_left _ _
    have hδ2 : δ ≤ 2 * Real.pi - θ₂ := min_le_right _ _
    split_ifs at hy_lo hy_hi with hneg
    · have : -δ < Complex.arg (g y) := (abs_lt.mp hy_abs).1
      linarith
    · have : Complex.arg (g y) < δ := (abs_lt.mp hy_abs).2
      linarith
  · have hslit : x 0 < 0 ∨ x 1 ≠ 0 := by
      by_cases hx1 : x 1 = 0
      · left
        have : ¬ (0 ≤ x 0) := fun h => hray ⟨h, hx1⟩
        linarith
      · exact Or.inr hx1
    have hcont : ContinuousAt polarAngle x := continuousAt_polarAngle hslit
    have hθ_mem : polarAngle x ∈ Set.Icc θ₁ θ₂ := by
      have hsub : sectorSet r θ₁ θ₂ ⊆ polarAngle ⁻¹' Set.Icc θ₁ θ₂ := fun y hy => hy.2.2
      have hx_cl' : x ∈ closure (polarAngle ⁻¹' Set.Icc θ₁ θ₂) := closure_mono hsub hx_cl
      have hmem_cl : polarAngle x ∈ closure (Set.Icc θ₁ θ₂) := by
        rw [mem_closure_iff_nhds]
        intro V hV
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx_cl' (polarAngle ⁻¹' V)
          (hcont.preimage_mem_nhds hV)
        exact ⟨polarAngle y, hy1, hy2⟩
      rwa [isClosed_Icc.closure_eq] at hmem_cl
    rcases eq_or_lt_of_le hnorm_le with hnorm_eq | hnorm_lt
    · right
      refine ⟨(polarAngle x - θ₁) / (θ₂ - θ₁),
        ⟨div_nonneg (by linarith [hθ_mem.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [hθ_mem.2])⟩, ?_⟩
      dsimp only
      rw [div_mul_cancel₀ _ (by linarith : θ₂ - θ₁ ≠ 0), add_sub_cancel, ← hnorm_eq, mkR2_polar]
    · by_cases hθ1_eq : polarAngle x = θ₁
      · left; left
        refine ⟨‖x‖ / r, ⟨div_nonneg (norm_nonneg x) hr.le, (div_le_one hr).mpr hnorm_le⟩, ?_⟩
        dsimp only
        rw [div_mul_cancel₀ _ hr.ne', ← hθ1_eq, mkR2_polar]
      by_cases hθ2_eq : polarAngle x = θ₂
      · left; right
        refine ⟨‖x‖ / r, ⟨div_nonneg (norm_nonneg x) hr.le, (div_le_one hr).mpr hnorm_le⟩, ?_⟩
        dsimp only
        rw [div_mul_cancel₀ _ hr.ne', ← hθ2_eq, mkR2_polar]
      exfalso
      apply hx_nint
      rw [mem_interior_iff_mem_nhds]
      have h1 : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx0
      have h2' : ∀ᶠ y in 𝓝 x, ‖y‖ < r :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hnorm_lt
      have h3 : ∀ᶠ y in 𝓝 x, polarAngle y ∈ Set.Ioo θ₁ θ₂ :=
        hcont.eventually (isOpen_Ioo.mem_nhds
          ⟨lt_of_le_of_ne hθ_mem.1 (Ne.symm hθ1_eq), lt_of_le_of_ne hθ_mem.2 hθ2_eq⟩)
      filter_upwards [h1, h2', h3] with y hy1 hy2 hy3
      exact ⟨hy1, hy2, hy3.1.le, hy3.2.le⟩

private lemma volume_Ioo_angle_slice {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h2 : θ₂ ≤ 2 * Real.pi) :
    volume {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧
        (if φ < 0 then φ + 2 * Real.pi else φ) ∈ Set.Icc θ₁ θ₂} =
      ENNReal.ofReal (θ₂ - θ₁) := by
  let S := {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧
    (if φ < 0 then φ + 2 * Real.pi else φ) ∈ Set.Icc θ₁ θ₂}
  let S₁ := Set.Ioo (-Real.pi) 0 ∩ Set.Icc (θ₁ - 2 * Real.pi) (θ₂ - 2 * Real.pi)
  let S₂ := Set.Ico 0 Real.pi ∩ Set.Icc θ₁ θ₂
  have hS_eq : S = S₁ ∪ S₂ := by
    ext φ
    simp only [S, S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hmem⟩
      by_cases hneg : φ < 0
      · simp only [hneg, ↓reduceIte] at hmem
        left; exact ⟨⟨hlo, hneg⟩, by linarith, by linarith⟩
      · simp only [hneg, ↓reduceIte] at hmem
        right; exact ⟨⟨not_lt.mp hneg, hhi⟩, hmem⟩
    · rintro (⟨⟨hlo, hneg⟩, h1, h2'⟩ | ⟨⟨hnn, hhi⟩, h1, h2'⟩)
      · refine ⟨⟨hlo, lt_trans hneg Real.pi_pos⟩, ?_⟩
        simp only [hneg, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) hnn, hhi⟩, ?_⟩
        simp only [not_lt.mpr hnn, ↓reduceIte]; exact ⟨h1, h2'⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro φ h1 h2'
    linarith [h1.1.2, h2'.1.1]
  have hmeas2 : MeasurableSet S₂ := measurableSet_Ico.inter measurableSet_Icc
  change volume S = ENNReal.ofReal (θ₂ - θ₁)
  rw [hS_eq, measure_union hdisj hmeas2]
  rcases le_total θ₂ Real.pi with hle_pi | hpi_le
  · have hS1_empty : S₁ = ∅ := by
      ext φ
      simp only [S₁, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      intro h; linarith [h.1.1, h.2.2]
    have hS2_vol : volume S₂ = ENNReal.ofReal (θ₂ - θ₁) := by
      have hsub1 : Set.Ioo θ₁ θ₂ ⊆ S₂ := fun φ hφ =>
        ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, hφ.1.le, hφ.2.le⟩
      have hsub2 : S₂ ⊆ Set.Icc θ₁ θ₂ := Set.inter_subset_right
      exact le_antisymm
        ((measure_mono hsub2).trans_eq Real.volume_Icc)
        (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
    rw [hS1_empty, measure_empty, zero_add, hS2_vol]
  · rcases le_total Real.pi θ₁ with hpi_le1 | h1_lt_pi
    · have hS2_empty : S₂ = ∅ := by
        ext φ
        simp only [S₂, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false]
        intro h; linarith [h.1.2, h.2.1]
      have hS1_vol : volume S₁ = ENNReal.ofReal (θ₂ - θ₁) := by
        have hsub1 : Set.Ioo (θ₁ - 2 * Real.pi) (θ₂ - 2 * Real.pi) ⊆ S₁ := fun φ hφ =>
          ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, hφ.1.le, hφ.2.le⟩
        have hsub2 : S₁ ⊆ Set.Icc (θ₁ - 2 * Real.pi) (θ₂ - 2 * Real.pi) := Set.inter_subset_right
        have heq : (θ₂ - 2 * Real.pi) - (θ₁ - 2 * Real.pi) = θ₂ - θ₁ := by ring
        exact le_antisymm
          ((measure_mono hsub2).trans_eq (by rw [Real.volume_Icc, heq]))
          ((Real.volume_Ioo.trans (congrArg ENNReal.ofReal heq)).symm.trans_le (measure_mono hsub1))
      rw [hS2_empty, measure_empty, add_zero, hS1_vol]
    · have hS1_vol : volume S₁ = ENNReal.ofReal (θ₂ - Real.pi) := by
        have hsub1 : Set.Ioo (-Real.pi) (θ₂ - 2 * Real.pi) ⊆ S₁ := fun φ hφ =>
          ⟨⟨hφ.1, by linarith [hφ.2]⟩, by linarith [hφ.1], hφ.2.le⟩
        have hsub2 : S₁ ⊆ Set.Icc (-Real.pi) (θ₂ - 2 * Real.pi) := fun φ hφ =>
          ⟨hφ.1.1.le, hφ.2.2⟩
        have heq : (θ₂ - 2 * Real.pi) - (-Real.pi) = θ₂ - Real.pi := by ring
        exact le_antisymm
          ((measure_mono hsub2).trans_eq (by rw [Real.volume_Icc, heq]))
          ((Real.volume_Ioo.trans (congrArg ENNReal.ofReal heq)).symm.trans_le (measure_mono hsub1))
      have hS2_vol : volume S₂ = ENNReal.ofReal (Real.pi - θ₁) := by
        have hsub1 : Set.Ioo θ₁ Real.pi ⊆ S₂ := fun φ hφ =>
          ⟨⟨by linarith [hφ.1], hφ.2⟩, hφ.1.le, by linarith [hφ.2]⟩
        have hsub2 : S₂ ⊆ Set.Icc θ₁ Real.pi := fun φ hφ => ⟨hφ.2.1, hφ.1.2.le⟩
        exact le_antisymm
          ((measure_mono hsub2).trans_eq Real.volume_Icc)
          (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
      rw [hS1_vol, hS2_vol, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring

/-- The planar Lebesgue measure of `sectorSet r θ₁ θ₂` is `(1 / 2) * r ^ 2 * (θ₂ - θ₁)`. -/
lemma volume_real_sectorSet {r θ₁ θ₂ : ℝ} (hr : 0 < r) (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂)
    (h2 : θ₂ ≤ 2 * Real.pi) :
    volume.real (sectorSet r θ₁ θ₂) = (1 / 2) * r ^ 2 * (θ₂ - θ₁) := by
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hmeas_pa : Measurable polarAngle := by
    have harg : Measurable (fun x : R2 => Complex.arg ⟨x 0, x 1⟩) :=
      Complex.measurable_arg.comp continuous_toComplex_R2.measurable
    exact Measurable.ite (measurableSet_lt harg measurable_const) (harg.add measurable_const) harg
  have hmeas_S : MeasurableSet (sectorSet r θ₁ θ₂) :=
    (isOpen_ne.measurableSet).inter <|
      (isOpen_lt continuous_norm continuous_const).measurableSet.inter <|
      (measurableSet_le measurable_const hmeas_pa).inter
        (measurableSet_le hmeas_pa measurable_const)
  let S' : Set (ℝ × ℝ) := e.symm ⁻¹' sectorSet r θ₁ θ₂
  have hmeas_S' : MeasurableSet S' := e.symm.measurable hmeas_S
  have hvol_eq : volume (sectorSet r θ₁ θ₂) = volume S' :=
    (he.symm.measure_preimage hmeas_S.nullMeasurableSet).symm
  have hS'_lintegral : volume S' = ∫⁻ p : ℝ × ℝ, S'.indicator (1 : ℝ × ℝ → ENNReal) p := by
    rw [lintegral_indicator_one hmeas_S']
  rw [Measure.real, hvol_eq, hS'_lintegral, ← lintegral_comp_polarCoord_symm]
  let A : Set ℝ := {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧
    (if φ < 0 then φ + 2 * Real.pi else φ) ∈ Set.Icc θ₁ θ₂}
  have hmeas_A : MeasurableSet A :=
    measurableSet_Ioo.inter <|
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_id.add measurable_const) measurable_id) measurableSet_Icc
  have hchar : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S'.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm q) =
        (Set.Ioo (0 : ℝ) r ×ˢ A).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) q := by
    intro q hq
    rw [polarCoord_target] at hq
    rcases hq with ⟨hq1, hq2⟩
    have hq1_pos : 0 < q.1 := hq1
    have harg_eq : Complex.arg ⟨q.1 * Real.cos q.2, q.1 * Real.sin q.2⟩ = q.2 := by
      have hz : (⟨q.1 * Real.cos q.2, q.1 * Real.sin q.2⟩ : ℂ) =
          (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I]
        apply Complex.ext
        · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [hz, Complex.arg_real_mul _ hq1_pos, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
    have h0' : (e.symm (polarCoord.symm q)) 0 = q.1 * Real.cos q.2 := by
      simp [e, polarCoord_symm_apply]
    have h1' : (e.symm (polarCoord.symm q)) 1 = q.1 * Real.sin q.2 := by
      simp [e, polarCoord_symm_apply]
    have hnorm_eq : ‖e.symm (polarCoord.symm q)‖ = q.1 := by
      have hsq : ‖e.symm (polarCoord.symm q)‖ ^ 2 = q.1 ^ 2 := by
        rw [norm_sq_R2, h0', h1']
        have := Real.cos_sq_add_sin_sq q.2
        nlinarith
      nlinarith [norm_nonneg (e.symm (polarCoord.symm q))]
    have hpa_eq : polarAngle (e.symm (polarCoord.symm q)) =
        if q.2 < 0 then q.2 + 2 * Real.pi else q.2 := by
      unfold polarAngle
      dsimp only
      rw [h0', h1', harg_eq]
    have hiff : polarCoord.symm q ∈ S' ↔ q ∈ Set.Ioo (0 : ℝ) r ×ˢ A := by
      simp only [S', Set.mem_preimage, sectorSet, Set.mem_ofPred_eq, Set.mem_prod,
        Set.mem_Ioo, A, Set.mem_Icc, hnorm_eq, hpa_eq]
      constructor
      · rintro ⟨_, hlt, hlo, hhi⟩
        exact ⟨⟨hq1_pos, hlt⟩, ⟨hq2, hlo, hhi⟩⟩
      · rintro ⟨⟨_, hlt⟩, ⟨_, hlo, hhi⟩⟩
        refine ⟨?_, hlt, hlo, hhi⟩
        intro h0''
        rw [h0'', norm_zero] at hnorm_eq
        linarith
    by_cases hmem : polarCoord.symm q ∈ S'
    · have hmem' : q ∈ Set.Ioo (0 : ℝ) r ×ˢ A := hiff.mp hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      simp
    · have hmem' : q ∉ Set.Ioo (0 : ℝ) r ×ˢ A := mt hiff.mpr hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hchar]
  have hsub : Set.Ioo (0 : ℝ) r ×ˢ A ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioo_subset_Ioi_self fun _ h => h.1
  rw [setLIntegral_indicator (measurableSet_Ioo.prod hmeas_A), Set.inter_eq_left.mpr hsub]
  have hprod :
      ∫⁻ q : ℝ × ℝ in Set.Ioo (0 : ℝ) r ×ˢ A, ENNReal.ofReal q.1 =
        (∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ρ) * volume A := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmul := MeasureTheory.lintegral_prod_mul
      (μ := volume.restrict (Set.Ioo (0 : ℝ) r)) (ν := volume.restrict A)
      (f := fun ρ : ℝ => ENNReal.ofReal ρ) (g := fun _ : ℝ => (1 : ENNReal))
      ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
    simpa [lintegral_const, Measure.restrict_apply_univ] using hmul
  rw [hprod, volume_Ioo_angle_slice h0 h2]
  have hradial :
      ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ρ = ENNReal.ofReal ((1 / 2) * r ^ 2) := by
    have hint : IntegrableOn (fun ρ : ℝ => ρ) (Set.Ioo 0 r) volume :=
      (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ h => h.1.le)]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    have hftc : (∫ ρ in (0 : ℝ)..r, ρ) = (1 / 2) * r ^ 2 - (1 / 2) * (0 : ℝ) ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => (1 / 2) * x ^ 2) (fun x _ => ?_)
        (continuous_id.intervalIntegrable 0 r)
      have hd := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
      convert hd using 1; ring
    rw [hftc]; congr 1; ring
  rw [hradial, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr h12.le))]

/-- **Lemma 3.5** (`\label{LEM:UniformDistributionOfLattice}`, `paper.tex:608-624`):
For every full discrete planar lattice `L`, there exists `g : ℝ → ℝ` with `g(r) → 0` as `r → ∞`
(depending only on `L`) such that for every `r > 0` and every angular interval `[θ₁, θ₂] ⊆ [0, 2π]`
of length at least `1 / (2 √r)`, the number of points of `L` in `sectorSet r θ₁ θ₂` satisfies the
uniform relative-error bound with error factor `g r`. -/
theorem uniform_distribution_of_lattice (L : Submodule ℤ R2)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ g : ℝ → ℝ, Filter.Tendsto g Filter.atTop (nhds 0) ∧
      ∀ r > 0, ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 2 * Real.pi →
        1 / (2 * Real.sqrt r) ≤ θ₂ - θ₁ →
        |(((sectorSet r θ₁ θ₂ ∩ (L : Set R2)).ncard : ℝ) -
            latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)))| ≤
          latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)) * g r := by
  set C₀ : ℝ := (2 : ℝ) ^ ((3 * (2 : ℝ) ^ 2) / 2)
  set lam : ℝ := ZLattice.shortestVectorNorm (by omega) L
  have hlam_pos : 0 < lam := ZLattice.shortestVectorNorm_pos (by omega) L
  have hd_pos : 0 < latticeDensity L := latticeDensity_pos L
  let g : ℝ → ℝ := fun r =>
    (C₀ * 3 * (2 * Real.pi * r / lam + 1)) / ((latticeDensity L / 4) * r * Real.sqrt r)
  refine ⟨g, ?_, ?_⟩
  · have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
        have h1 : Real.sqrt (max b 0 ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
        rw [Real.sqrt_sq (le_max_right b 0)] at h1
        exact le_trans (le_max_left b 0) h1⟩
    have hr_sqrt : Filter.Tendsto (fun r : ℝ => r * Real.sqrt r) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_id hsqrt
    have h1 : Filter.Tendsto
        (fun r : ℝ => (4 * C₀ * 3 * (2 * Real.pi / lam) / latticeDensity L) * (Real.sqrt r)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul _
    have h2 : Filter.Tendsto
        (fun r : ℝ => (4 * C₀ * 3 / latticeDensity L) * (r * Real.sqrt r)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hr_sqrt).const_mul _
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    simp only [g]
    field_simp [hr.ne', hsq_pos.ne', hd_pos.ne', hlam_pos.ne']
  · intro r hr θ₁ θ₂ h0 h12 h2 hlen
    have hSb : Bornology.IsBounded (sectorSet r θ₁ θ₂) :=
      Metric.isBounded_ball.subset fun x hx => by
        rw [Metric.mem_ball, dist_zero_right]; exact hx.2.1
    have hLip := frontier_sectorSet_isLipschitzClass hr h0 h12 h2
    have hwid := ZLattice.abs_ncard_inter_sub_volume_div_covolume_le_add_one
      (D := 2) (by omega) L hSb hLip
    simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat] at hwid
    rw [volume_real_sectorSet hr h0 h12 h2] at hwid
    have hmain_eq :
        (1 / 2) * r ^ 2 * (θ₂ - θ₁) / ZLattice.covolume L volume =
          latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)) := by
      rw [latticeDensity_eq_inv_covolume L]
      field_simp [Real.pi_pos.ne', (ZLattice.covolume_pos L volume).ne']
    rw [hmain_eq] at hwid
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hmain_ge :
        (latticeDensity L / 4) * r * Real.sqrt r ≤
          latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)) := by
      have hrew : latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)) =
          (latticeDensity L / 2) * r ^ 2 * (θ₂ - θ₁) := by
        field_simp [Real.pi_pos.ne']
      rw [hrew]
      have h1 : (latticeDensity L / 2) * r ^ 2 * (1 / (2 * Real.sqrt r)) ≤
          (latticeDensity L / 2) * r ^ 2 * (θ₂ - θ₁) := by gcongr
      have h2' : (latticeDensity L / 2) * r ^ 2 * (1 / (2 * Real.sqrt r)) =
          (latticeDensity L / 4) * r * Real.sqrt r := by
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
        field_simp [hsq_pos.ne']
        nlinarith
      linarith
    have hg_nonneg : 0 ≤ g r := by
      simp only [g]; positivity
    have hden_pos : 0 < (latticeDensity L / 4) * r * Real.sqrt r := by positivity
    calc _ ≤ C₀ * 3 * (2 * Real.pi * r / lam + 1) := hwid
      _ = ((latticeDensity L / 4) * r * Real.sqrt r) * g r := by
          simp only [g]; field_simp [hden_pos.ne']
      _ ≤ (latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi))) * g r :=
          mul_le_mul_of_nonneg_right hmain_ge hg_nonneg

end Papers.arxiv_2310_06943
