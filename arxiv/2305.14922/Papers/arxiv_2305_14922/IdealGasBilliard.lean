module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Colangeli, Antonio Di Francesco,
   Lamberto Rondoni, "Finite reservoirs and irreversibility corrections to Hamiltonian systems
   statistics", arXiv:2305.14922 (v1), https://arxiv.org/abs/2305.14922v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GaussianTiltedIntegrals
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Specular 1D Billiard Dynamics and Right-Half Fraction Series

Formalizes the first half of Section 4 of
Colangeli–Di Francesco–Rondoni (`arXiv:2305.14922v1`), deriving the exact velocity arrival intervals
and the closed-form error-function series for the right-half particle fraction `N_R(τ) / N`:

1. **1D specular billiard dynamics on `[-L, L]`**: `boxBilliardPos` folds free-flight motion
   `x₀ + v₀ * τ` elastically off `x = ±L`. We prove exact arrival characterizations
   Equations (4.1)–(4.2) for `v₀ > 0` and `v₀ < 0` together with
   pairwise disjointness of the arrival velocity intervals across `n : ℕ`.
2. **Right-half particle fraction `N_R(τ) / N` (Eqs. 4.3–4.4)**: `rightFractionIntegral` is
   defined on the product of the uniform position law `boxLeftPosMeasure L` on `Ioo (-L) 0` and
   `ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))`. We prove equivalence to the
   double-integral form Equation (4.3) and derive the exact series
   Equation (4.4) via dominated convergence and `Real.integral_erf`.

## Source correspondence (`main_arxiv.tex`)

* `\label{vr}`, `\label{vl}`: `boxBilliardPos`, `rightArrivalInterval`, `leftArrivalInterval`,
  `boxBilliardPos_pos_vel_iff_Ioc`, `boxBilliardPos_neg_vel_iff_Ioc`,
  `pairwise_disjoint_rightArrivalInterval`, `pairwise_disjoint_leftArrivalInterval`.
* `\label{eq:N_R_1}`: `boxLeftPosMeasure`, `rightFractionIntegral`,
  `rightFractionIntegral_eq_double_integral`.
* `\label{eq:N_R_2}`: `rightFractionIntegral_eq_tsum`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability TauCeti.Real
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2305_14922

/-! ### 1. Specular 1D Billiard Dynamics on `[-L, L]` (Eqs. 4.1–4.2) -/

/-- Position at time `τ` of a particle starting at `x₀` with velocity `v₀` in the 1D box
`[-L, L]` under elastic specular reflections at `x = ±L` (`0 < L`; totalized to `0` if `L ≤ 0`).
The unfolded coordinate `x₀ + v₀ * τ` is folded periodically of period `4 * L` via a triangle
wave. -/
def boxBilliardPos (L x₀ v₀ τ : ℝ) : ℝ :=
  if 0 < L then L * (1 - |4 * Int.fract ((x₀ + v₀ * τ + L) / (4 * L)) - 2|) else 0

/-- Defining formula for `boxBilliardPos`. -/
theorem boxBilliardPos_def (L x₀ v₀ τ : ℝ) :
    boxBilliardPos L x₀ v₀ τ =
      if 0 < L then L * (1 - |4 * Int.fract ((x₀ + v₀ * τ + L) / (4 * L)) - 2|) else 0 := by rfl

private lemma boxBilliardPos_of_pos {L : ℝ} (hL : 0 < L) (x₀ v₀ τ : ℝ) :
    boxBilliardPos L x₀ v₀ τ = L * (1 - |4 * Int.fract ((x₀ + v₀ * τ + L) / (4 * L)) - 2|) := by
  rw [boxBilliardPos_def, ite_eq_left_iff.mpr fun h ↦ absurd hL h]

/-- For `0 < L`, the billiard trajectory remains inside `[-L, L]` at all times. -/
theorem boxBilliardPos_mem_Icc {L : ℝ} (hL : 0 < L) (x₀ v₀ τ : ℝ) :
    boxBilliardPos L x₀ v₀ τ ∈ Icc (-L) L := by
  rw [boxBilliardPos_of_pos hL]
  have hf0 := Int.fract_nonneg ((x₀ + v₀ * τ + L) / (4 * L))
  have hf1 := Int.fract_lt_one ((x₀ + v₀ * τ + L) / (4 * L))
  have habs : |4 * Int.fract ((x₀ + v₀ * τ + L) / (4 * L)) - 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : 0 ≤ |4 * Int.fract ((x₀ + v₀ * τ + L) / (4 * L)) - 2| := abs_nonneg _
  constructor <;> nlinarith

/-- At `τ = 0`, any particle initially in `[-L, L]` sits at `x₀`. -/
theorem boxBilliardPos_zero {L x₀ : ℝ} (hL : 0 < L) (hx₀ : x₀ ∈ Icc (-L) L) (v₀ : ℝ) :
    boxBilliardPos L x₀ v₀ 0 = x₀ := by
  rw [boxBilliardPos_of_pos hL]
  have hu0 : 0 ≤ (x₀ + v₀ * 0 + L) / (4 * L) := div_nonneg (by linarith [hx₀.1]) (by positivity)
  have hu1 : (x₀ + v₀ * 0 + L) / (4 * L) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [hx₀.2]
  rw [Int.fract_eq_self.mpr ⟨hu0, hu1⟩]
  have harg : 4 * ((x₀ + v₀ * 0 + L) / (4 * L)) - 2 = (x₀ - L) / L := by field_simp [hL.ne']; ring
  have hle : (x₀ - L) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx₀.2]) hL.le
  rw [harg, abs_of_nonpos hle]; field_simp [hL.ne']; ring

/-- Specular reflection symmetry across the right wall `x = L` (`y ↦ 2 * L - y`). -/
theorem boxBilliardPos_reflect_right {L : ℝ} (hL : 0 < L) (x₀ v₀ τ : ℝ) :
    boxBilliardPos L (2 * L - x₀) (-v₀) τ = boxBilliardPos L x₀ v₀ τ := by
  rw [boxBilliardPos_of_pos hL, boxBilliardPos_of_pos hL]
  set u : ℝ := (x₀ + v₀ * τ + L) / (4 * L)
  have hu : (2 * L - x₀ + -v₀ * τ + L) / (4 * L) = 1 - u := by dsimp [u]; field_simp [hL.ne']; ring
  rw [hu]
  by_cases h0 : Int.fract u = 0
  · obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp h0
    have h1 : Int.fract (1 - u) = 0 := by
      rw [← hk, show (1 : ℝ) - k = ↑(1 - k : ℤ) by push_cast; ring, Int.fract_intCast]
    rw [h0, h1]
  · have h1 : Int.fract (1 - u) = 1 - Int.fract u := by
      rw [show 1 - u = -u + ((1 : ℤ) : ℝ) by ring, Int.fract_add_intCast, Int.fract_neg h0]
    rw [h1]; congr 2
    rw [show 4 * (1 - Int.fract u) - 2 = -(4 * Int.fract u - 2) by ring, abs_neg]

/-- Specular reflection symmetry across the left wall `x = -L` (`y ↦ -2 * L - y`). -/
theorem boxBilliardPos_reflect_left {L : ℝ} (hL : 0 < L) (x₀ v₀ τ : ℝ) :
    boxBilliardPos L (-2 * L - x₀) (-v₀) τ = boxBilliardPos L x₀ v₀ τ := by
  rw [boxBilliardPos_of_pos hL, boxBilliardPos_of_pos hL]
  set u : ℝ := (x₀ + v₀ * τ + L) / (4 * L)
  have hu : (-2 * L - x₀ + -v₀ * τ + L) / (4 * L) = -u := by dsimp [u]; field_simp [hL.ne']; ring
  rw [hu]
  by_cases h0 : Int.fract u = 0
  · rw [h0, Int.fract_neg_eq_zero.mpr h0]
  · rw [Int.fract_neg h0]; congr 2
    rw [show 4 * (1 - Int.fract u) - 2 = -(4 * Int.fract u - 2) by ring, abs_neg]

/-- Right-half arrival velocity interval `((4nL - x₀)/τ, ((4n+2)L - x₀)/τ)` for `v₀ > 0`
(Eq. 4.1 `\label{vr}`). -/
def rightArrivalInterval (L τ x₀ : ℝ) (n : ℕ) : Set ℝ :=
  Ioo ((4 * (n : ℝ) * L - x₀) / τ) (((4 * (n : ℝ) + 2) * L - x₀) / τ)

/-- Defining formula for `rightArrivalInterval`. -/
theorem rightArrivalInterval_def (L τ x₀ : ℝ) (n : ℕ) :
    rightArrivalInterval L τ x₀ n =
      Ioo ((4 * (n : ℝ) * L - x₀) / τ) (((4 * (n : ℝ) + 2) * L - x₀) / τ) := by rfl

/-- Left-moving arrival velocity interval `(-((4n+4)L + x₀)/τ, -((4n+2)L + x₀)/τ)` for `v₀ < 0`
(Eq. 4.2 `\label{vl}`). -/
def leftArrivalInterval (L τ x₀ : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (-(((4 * (n : ℝ) + 4) * L + x₀) / τ)) (-(((4 * (n : ℝ) + 2) * L + x₀) / τ))

/-- Defining formula for `leftArrivalInterval`. -/
theorem leftArrivalInterval_def (L τ x₀ : ℝ) (n : ℕ) :
    leftArrivalInterval L τ x₀ n =
      Ioo (-(((4 * (n : ℝ) + 4) * L + x₀) / τ)) (-(((4 * (n : ℝ) + 2) * L + x₀) / τ)) := by rfl

private lemma fract_mem_Ioo_quarter_three_quarter_iff (u : ℝ) :
    1 / 4 < Int.fract u ∧ Int.fract u < 3 / 4 ↔
      ∃ k : ℤ, (k : ℝ) + 1 / 4 < u ∧ u < (k : ℝ) + 3 / 4 := by
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨⌊u⌋, ?_, ?_⟩ <;> rw [Int.fract] at h1 h2 <;> linarith
  · rintro ⟨k, h1, h2⟩
    have hfl : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [Int.fract, hfl]; exact ⟨by linarith, by linarith⟩

private lemma wall_hit_iff_of_bounds {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (k : ℤ)
    (hk1 : (4 * (k : ℝ) * L - x₀) / τ < v₀) (hk2 : v₀ < ((4 * (k : ℝ) + 2) * L - x₀) / τ) :
    boxBilliardPos L x₀ v₀ τ = L ↔ v₀ = ((4 * (k : ℝ) + 1) * L - x₀) / τ := by
  set u : ℝ := (x₀ + v₀ * τ + L) / (4 * L)
  have h1 := (div_lt_iff₀ hτ).mp hk1
  have h2 := (lt_div_iff₀ hτ).mp hk2
  have hu1 : (k : ℝ) + 1 / 4 < u := (lt_div_iff₀ (by positivity : 0 < 4 * L)).mpr (by linarith)
  have hu2 : u < (k : ℝ) + 3 / 4 := (div_lt_iff₀ (by positivity : 0 < 4 * L)).mpr (by linarith)
  have hfl : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [boxBilliardPos_of_pos hL]
  have heq : L * (1 - |4 * Int.fract u - 2|) = L ↔ Int.fract u = 1 / 2 := by
    constructor <;> intro h
    · have h0 : |4 * Int.fract u - 2| = 0 := by nlinarith
      linarith [abs_eq_zero.mp h0]
    · rw [h]; norm_num
  rw [heq, Int.fract, hfl]
  constructor <;> intro h
  · have hmul := (div_eq_iff (by positivity : (4 * L) ≠ 0)).mp (show u = k + 1 / 2 by linarith)
    exact eq_div_of_mul_eq hτ.ne' (by linarith)
  · dsimp [u]; rw [h]; field_simp [hL.ne', hτ.ne']; ring

/-- Unified integer-index arrival characterization: for `0 < L` and `0 < τ`, the particle lands
in `(0, L]` iff `(x₀ + v₀ * τ + L) / (4 * L)` falls in `(k + 1/4, k + 3/4)` for some `k : ℤ`. -/
theorem mem_Ioc_boxBilliardPos_iff_exists_int {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (x₀ v₀ : ℝ) :
    boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L ↔
      ∃ k : ℤ, (4 * (k : ℝ) * L - x₀) / τ < v₀ ∧ v₀ < ((4 * (k : ℝ) + 2) * L - x₀) / τ := by
  have hle : boxBilliardPos L x₀ v₀ τ ≤ L := (boxBilliardPos_mem_Icc hL x₀ v₀ τ).2
  rw [mem_Ioc, and_iff_left hle, boxBilliardPos_of_pos hL]
  set u : ℝ := (x₀ + v₀ * τ + L) / (4 * L)
  have hpos : 0 < L * (1 - |4 * Int.fract u - 2|) ↔ 1 / 4 < Int.fract u ∧ Int.fract u < 3 / 4 := by
    rw [mul_pos_iff_of_pos_left hL, sub_pos, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpos, fract_mem_Ioo_quarter_three_quarter_iff]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨k, (div_lt_iff₀ hτ).mpr ?_, (lt_div_iff₀ hτ).mpr ?_⟩
    · have := (lt_div_iff₀ (by positivity : 0 < 4 * L)).mp hk1; linarith
    · have := (div_lt_iff₀ (by positivity : 0 < 4 * L)).mp hk2; linarith
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨k, (lt_div_iff₀ (by positivity : 0 < 4 * L)).mpr ?_,
      (div_lt_iff₀ (by positivity : 0 < 4 * L)).mpr ?_⟩
    · have := (div_lt_iff₀ hτ).mp hk1; linarith
    · have := (lt_div_iff₀ hτ).mp hk2; linarith

/-- Exact open-interval `Ioo 0 L` arrival characterization: `boxBilliardPos` avoids the right wall
`x = L` precisely away from the discrete reflection velocities `((4k + 1) L - x₀) / τ`. -/
theorem mem_Ioo_boxBilliardPos_iff_exists_int {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (x₀ v₀ : ℝ) :
    boxBilliardPos L x₀ v₀ τ ∈ Ioo 0 L ↔
      ∃ k : ℤ, (4 * (k : ℝ) * L - x₀) / τ < v₀ ∧ v₀ < ((4 * (k : ℝ) + 2) * L - x₀) / τ ∧
        v₀ ≠ ((4 * (k : ℝ) + 1) * L - x₀) / τ := by
  constructor
  · rintro ⟨h0, hLlt⟩
    obtain ⟨k, hk1, hk2⟩ := (mem_Ioc_boxBilliardPos_iff_exists_int hL hτ x₀ v₀).mp ⟨h0, hLlt.le⟩
    exact ⟨k, hk1, hk2, fun heq ↦ hLlt.ne ((wall_hit_iff_of_bounds hL hτ k hk1 hk2).mpr heq)⟩
  · rintro ⟨k, hk1, hk2, hne⟩
    have hmem := (mem_Ioc_boxBilliardPos_iff_exists_int hL hτ x₀ v₀).mpr ⟨k, hk1, hk2⟩
    refine ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩
    exact fun heq ↦ hne ((wall_hit_iff_of_bounds hL hτ k hk1 hk2).mp heq)

private lemma arrival_int_nonneg {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (hv₀ : 0 < v₀) {k : ℤ}
    (hk2 : v₀ < ((4 * (k : ℝ) + 2) * L - x₀) / τ) : 0 ≤ k := by
  by_contra hneg
  have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hneg)
  linarith [div_neg_of_neg_of_pos (show (4 * (k : ℝ) + 2) * L - x₀ < 0 by nlinarith [hx₀.1]) hτ]

private lemma arrival_int_neg {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (hv₀ : v₀ < 0) {k : ℤ}
    (hk1 : (4 * (k : ℝ) * L - x₀) / τ < v₀) : k < 0 := by
  by_contra hnonneg
  have hge : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hnonneg
  linarith [div_pos (show 0 < 4 * (k : ℝ) * L - x₀ by nlinarith [hx₀.2]) hτ]

/-- **Equation (4.1)**: for `x₀ ∈ (-L, 0)` and `v₀ > 0`, a particle lands in
`(0, L]` at time `τ > 0` iff `v₀ ∈ rightArrivalInterval L τ x₀ n` for some `n : ℕ`. -/
theorem boxBilliardPos_pos_vel_iff_Ioc {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (hv₀ : 0 < v₀) :
    boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L ↔ ∃ n : ℕ, v₀ ∈ rightArrivalInterval L τ x₀ n := by
  rw [mem_Ioc_boxBilliardPos_iff_exists_int hL hτ]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (arrival_int_nonneg hL hτ hx₀ hv₀ hk2)]
    exact ⟨k.toNat, by rw [rightArrivalInterval_def, mem_Ioo, hk_eq]; exact ⟨hk1, hk2⟩⟩
  · rintro ⟨n, hn⟩; rw [rightArrivalInterval_def, mem_Ioo] at hn; exact ⟨(n : ℤ), by simpa using hn⟩

private lemma pairwise_disjoint_Ioo_of_mono {ι : Type*} [LinearOrder ι] {a b : ι → ℝ}
    (h : ∀ {i j}, i < j → b i ≤ a j) :
    Pairwise (fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) := by
  have hlt : ∀ {i j}, i < j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := fun hij ↦ by
    rw [Set.disjoint_left]; intro x hxi hxj; linarith [hxi.2, hxj.1, h hij]
  exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt fun hji ↦ (hlt hji).symm

/-- Open-interval counterpart of Equation (4.1) for `v₀ > 0`. -/
theorem boxBilliardPos_pos_vel_iff_Ioo {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (hv₀ : 0 < v₀) :
    boxBilliardPos L x₀ v₀ τ ∈ Ioo 0 L ↔
      ∃ n : ℕ, v₀ ∈ rightArrivalInterval L τ x₀ n ∧ v₀ ≠ ((4 * (n : ℝ) + 1) * L - x₀) / τ := by
  rw [mem_Ioo_boxBilliardPos_iff_exists_int hL hτ]
  constructor
  · rintro ⟨k, hk1, hk2, hne⟩
    have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (arrival_int_nonneg hL hτ hx₀ hv₀ hk2)]
    exact ⟨k.toNat, by rw [rightArrivalInterval_def, mem_Ioo, hk_eq]; exact ⟨hk1, hk2⟩,
      by rwa [hk_eq]⟩
  · rintro ⟨n, hn, hne⟩; rw [rightArrivalInterval_def, mem_Ioo] at hn
    exact ⟨(n : ℤ), by simpa using hn.1, by simpa using hn.2, by simpa using hne⟩

/-- **Equation (4.2)**: for `x₀ ∈ (-L, 0)` and `v₀ < 0`, a particle lands in
`(0, L]` at time `τ > 0` iff `v₀ ∈ leftArrivalInterval L τ x₀ n` for some `n : ℕ`. -/
theorem boxBilliardPos_neg_vel_iff_Ioc {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (hv₀ : v₀ < 0) :
    boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L ↔ ∃ n : ℕ, v₀ ∈ leftArrivalInterval L τ x₀ n := by
  rw [mem_Ioc_boxBilliardPos_iff_exists_int hL hτ]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hk_neg := arrival_int_neg hL hτ hx₀ hv₀ hk1
    set n : ℕ := (-k - 1).toNat
    have hk_eq : (k : ℝ) = -((n : ℝ) + 1) := by
      have hn' : (n : ℝ) = -(k : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      linarith
    refine ⟨n, ?_⟩; rw [leftArrivalInterval_def, mem_Ioo]
    exact ⟨by convert hk1 using 1; rw [hk_eq]; ring, by convert hk2 using 1; rw [hk_eq]; ring⟩
  · rintro ⟨n, hn⟩; rw [leftArrivalInterval_def, mem_Ioo] at hn
    refine ⟨-((n : ℤ) + 1), ?_, ?_⟩
    · convert hn.1 using 1; push_cast; ring
    · convert hn.2 using 1; push_cast; ring

/-- Open-interval counterpart of Equation (4.2) for `v₀ < 0`. -/
theorem boxBilliardPos_neg_vel_iff_Ioo {L τ x₀ v₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (hv₀ : v₀ < 0) :
    boxBilliardPos L x₀ v₀ τ ∈ Ioo 0 L ↔
      ∃ n : ℕ, v₀ ∈ leftArrivalInterval L τ x₀ n ∧ v₀ ≠ -(((4 * (n : ℝ) + 3) * L + x₀) / τ) := by
  rw [mem_Ioo_boxBilliardPos_iff_exists_int hL hτ]
  constructor
  · rintro ⟨k, hk1, hk2, hne⟩
    have hk_neg := arrival_int_neg hL hτ hx₀ hv₀ hk1
    set n : ℕ := (-k - 1).toNat
    have hk_eq : (k : ℝ) = -((n : ℝ) + 1) := by
      have hn' : (n : ℝ) = -(k : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      linarith
    refine ⟨n, ?_, ?_⟩
    · rw [leftArrivalInterval_def, mem_Ioo]
      exact ⟨by convert hk1 using 1; rw [hk_eq]; ring, by convert hk2 using 1; rw [hk_eq]; ring⟩
    · convert hne using 2; rw [hk_eq]; ring
  · rintro ⟨n, hn, hne⟩; rw [leftArrivalInterval_def, mem_Ioo] at hn
    refine ⟨-((n : ℤ) + 1), ?_, ?_, ?_⟩
    · convert hn.1 using 1; push_cast; ring
    · convert hn.2 using 1; push_cast; ring
    · convert hne using 2; push_cast; ring

/-- Pairwise disjointness of the rightward arrival intervals across `n : ℕ`. -/
theorem pairwise_disjoint_rightArrivalInterval {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (x₀ : ℝ) :
    Pairwise fun m n ↦
      Disjoint (rightArrivalInterval L τ x₀ m) (rightArrivalInterval L τ x₀ n) := by
  simp_rw [rightArrivalInterval_def]
  refine pairwise_disjoint_Ioo_of_mono fun {m n} hmn ↦ ?_
  have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
  exact div_le_div_of_nonneg_right (by nlinarith) hτ.le

/-- Pairwise disjointness of the leftward arrival intervals across `n : ℕ`. -/
theorem pairwise_disjoint_leftArrivalInterval {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (x₀ : ℝ) :
    Pairwise fun m n ↦
      Disjoint (leftArrivalInterval L τ x₀ m) (leftArrivalInterval L τ x₀ n) := by
  simp_rw [leftArrivalInterval_def]
  have hle : ∀ {i j : ℕ}, i < j → Disjoint
      (Ioo (-(((4 * (i : ℝ) + 4) * L + x₀) / τ)) (-(((4 * (i : ℝ) + 2) * L + x₀) / τ)))
      (Ioo (-(((4 * (j : ℝ) + 4) * L + x₀) / τ)) (-(((4 * (j : ℝ) + 2) * L + x₀) / τ))) :=
    fun {i j} hij ↦ by
      rw [Set.disjoint_left]; intro v hvi hvj
      have hi1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
      have hlt : -(((4 * (j : ℝ) + 2) * L + x₀) / τ) ≤ -(((4 * (i : ℝ) + 4) * L + x₀) / τ) := by
        rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right (by nlinarith) hτ.le
      linarith [hvi.1, hvj.2]
  exact fun m n hmn ↦ (lt_or_gt_of_ne hmn).elim hle fun h ↦ (hle h).symm

/-- For `x₀ ∈ (-L, 0)`, every rightward arrival interval lies in `(0, ∞)` and every leftward
arrival interval lies in `(-∞, 0)`, so they are pairwise disjoint. -/
theorem disjoint_rightArrivalInterval_leftArrivalInterval {L τ x₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) (m n : ℕ) :
    Disjoint (rightArrivalInterval L τ x₀ m) (leftArrivalInterval L τ x₀ n) := by
  rw [rightArrivalInterval_def, leftArrivalInterval_def, Set.disjoint_left]
  intro v hvm hvn
  have hpos : 0 < (4 * (m : ℝ) * L - x₀) / τ := div_pos (by nlinarith [hx₀.2]) hτ
  have hneg : -(((4 * (n : ℝ) + 2) * L + x₀) / τ) < 0 :=
    neg_lt_zero.mpr (div_pos (by nlinarith [hx₀.1]) hτ)
  linarith [hvm.1, hvn.2]

/-- Decomposition of the velocity arrival set `{v₀ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L}` into
the union of rightward and leftward arrival intervals across `n : ℕ`. -/
theorem rightArrivalSet_eq_iUnion {L τ x₀ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (-L) 0) :
    {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} =
      (⋃ n : ℕ, rightArrivalInterval L τ x₀ n) ∪ (⋃ n : ℕ, leftArrivalInterval L τ x₀ n) := by
  ext v₀; simp only [mem_ofPred_eq, mem_union, mem_iUnion]
  have hR_pos : ∀ n : ℕ, ∀ v ∈ rightArrivalInterval L τ x₀ n, 0 < v := fun n v hv ↦ by
    rw [rightArrivalInterval_def, mem_Ioo] at hv
    exact lt_trans (div_pos (by nlinarith [hx₀.2]) hτ) hv.1
  have hL_neg : ∀ n : ℕ, ∀ v ∈ leftArrivalInterval L τ x₀ n, v < 0 := fun n v hv ↦ by
    rw [leftArrivalInterval_def, mem_Ioo] at hv
    exact lt_trans hv.2 (neg_lt_zero.mpr (div_pos (by nlinarith [hx₀.1]) hτ))
  rcases lt_trichotomy v₀ 0 with hv | rfl | hv
  · rw [boxBilliardPos_neg_vel_iff_Ioc hL hτ hx₀ hv]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ absurd (hR_pos n v₀ hn) hv.asymm) id⟩
  · constructor
    · intro h
      have h0 : boxBilliardPos L x₀ 0 τ = x₀ := by
        have h' : boxBilliardPos L x₀ 0 τ = boxBilliardPos L x₀ 0 0 := by
          simp only [boxBilliardPos_def, mul_zero, zero_mul]
        rw [h', boxBilliardPos_zero hL ⟨hx₀.1.le, hx₀.2.le.trans hL.le⟩ 0]
      rw [h0] at h; linarith [h.1, hx₀.2]
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
      · exact absurd (hR_pos n 0 hn) (lt_irrefl _)
      · exact absurd (hL_neg n 0 hn) (lt_irrefl _)
  · rw [boxBilliardPos_pos_vel_iff_Ioc hL hτ hx₀ hv]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun ⟨n, hn⟩ ↦ absurd (hL_neg n v₀ hn) hv.asymm)⟩

/-! ### 2. Right-Half Particle Fraction and Exact Error-Function Series (Eqs. 4.3–4.4) -/

/-- Uniform probability measure on the left half `(-L, 0)` of the container (`(L⁻¹ • volume)`
restricted to `Ioo (-L) 0`). -/
def boxLeftPosMeasure (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal L⁻¹ • volume).restrict (Ioo (-L) 0)

/-- Defining formula for `boxLeftPosMeasure`. -/
theorem boxLeftPosMeasure_def (L : ℝ) :
    boxLeftPosMeasure L = (ENNReal.ofReal L⁻¹ • volume).restrict (Ioo (-L) 0) := by rfl

/-- `boxLeftPosMeasure L` is a finite measure for every `L : ℝ`. -/
theorem isFiniteMeasure_boxLeftPosMeasure (L : ℝ) :
    IsFiniteMeasure (boxLeftPosMeasure L) := by
  refine ⟨?_⟩
  rw [boxLeftPosMeasure_def, Measure.restrict_apply_univ, smul_apply, smul_eq_mul, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For `0 < L`, `boxLeftPosMeasure L` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_boxLeftPosMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (boxLeftPosMeasure L) := by
  refine ⟨?_⟩
  rw [boxLeftPosMeasure_def, Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    Real.volume_Ioo, sub_neg_eq_add, zero_add, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
    inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

/-- Fraction `N_R(τ) / N` of particles initially distributed uniformly in `(-L, 0)` with
centered Gaussian velocity `N(0, σ²)` that occupy the right half `(0, L)` at time `τ`
(Eq. 4.3 `\label{eq:N_R_1}`). -/
def rightFractionIntegral (L σ τ : ℝ) : ℝ :=
  ((boxLeftPosMeasure L).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))).real
    {p : ℝ × ℝ | boxBilliardPos L p.1 p.2 τ ∈ Ioo 0 L}

/-- Defining formula for `rightFractionIntegral`. -/
theorem rightFractionIntegral_def (L σ τ : ℝ) :
    rightFractionIntegral L σ τ =
      ((boxLeftPosMeasure L).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))).real
        {p : ℝ × ℝ | boxBilliardPos L p.1 p.2 τ ∈ Ioo 0 L} := by rfl

/-- Joint measurability of `(x₀, v₀) ↦ boxBilliardPos L x₀ v₀ τ`. -/
theorem measurable_boxBilliardPos (L τ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ boxBilliardPos L p.1 p.2 τ) := by
  by_cases hL : 0 < L
  · have hfun : (fun p : ℝ × ℝ ↦ boxBilliardPos L p.1 p.2 τ) = fun p ↦
        L * (1 - |4 * Int.fract ((p.1 + p.2 * τ + L) / (4 * L)) - 2|) := by
      ext p; exact boxBilliardPos_of_pos hL p.1 p.2 τ
    rw [hfun]
    have hu : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2 * τ + L) / (4 * L)) :=
      ((measurable_fst.add (measurable_snd.mul measurable_const)).add measurable_const).div_const _
    exact measurable_const.mul (measurable_const.sub (continuous_abs.measurable.comp
      ((measurable_const.mul (measurable_fract.comp hu)).sub measurable_const)))
  · have hfun : (fun p : ℝ × ℝ ↦ boxBilliardPos L p.1 p.2 τ) = fun _ ↦ 0 := by
      ext p; rw [boxBilliardPos_def, ite_eq_right_iff.mpr fun h ↦ absurd h hL]
    rw [hfun]; exact measurable_const

private lemma gaussianReal_boxBilliardPos_eq_L_zero {L σ τ : ℝ} (hL : 0 < L) (hσ : σ ≠ 0)
    (hτ : 0 < τ) (x₀ : ℝ) :
    gaussianReal 0 (Real.toNNReal (σ ^ 2)) {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ = L} = 0 := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (sq_pos_of_ne_zero hσ)
  have : NullSingletonClass (gaussianReal 0 (Real.toNNReal (σ ^ 2))) :=
    nullSingletonClass_gaussianReal (μ := 0) hv
  have hsub : {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ = L} ⊆
      Set.range (fun k : ℤ ↦ ((4 * (k : ℝ) + 1) * L - x₀) / τ) := by
    intro v₀ hv₀
    rw [mem_ofPred_eq, boxBilliardPos_of_pos hL] at hv₀
    set u : ℝ := (x₀ + v₀ * τ + L) / (4 * L)
    have h1 : 1 - |4 * Int.fract u - 2| = 1 := mul_left_cancel₀ hL.ne' (by simpa using hv₀)
    have hfr : Int.fract u = 1 / 2 := by
      have h0 : |4 * Int.fract u - 2| = 0 := by linarith
      linarith [abs_eq_zero.mp h0]
    have hu : u = (⌊u⌋ : ℝ) + 1 / 2 := by linarith [Int.floor_add_fract u]
    have hmul : x₀ + v₀ * τ + L = ((⌊u⌋ : ℝ) + 1 / 2) * (4 * L) :=
      (div_eq_iff (by positivity : (4 * L) ≠ 0)).mp hu
    exact ⟨⌊u⌋, (eq_div_of_mul_eq hτ.ne'
      (show v₀ * τ = (4 * (⌊u⌋ : ℝ) + 1) * L - x₀ by linarith)).symm⟩
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero _)

/-- Fiberwise Fubini reduction of `rightFractionIntegral L σ τ` to an interval integral over
`x₀ ∈ (-L)..0`. -/
theorem rightFractionIntegral_eq_integral_pos {L σ τ : ℝ} (hL : 0 < L) (hσ : σ ≠ 0)
    (hτ : 0 < τ) :
    rightFractionIntegral L σ τ =
      L⁻¹ * ∫ x₀ in (-L)..0,
        (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
          {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} := by
  have : IsFiniteMeasure (boxLeftPosMeasure L) := isFiniteMeasure_boxLeftPosMeasure L
  set ν : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  set S_Ioo : Set (ℝ × ℝ) := {p : ℝ × ℝ | boxBilliardPos L p.1 p.2 τ ∈ Ioo 0 L}
  set S_Ioc : Set (ℝ × ℝ) := {p : ℝ × ℝ | boxBilliardPos L p.1 p.2 τ ∈ Ioc 0 L}
  have hm_Ioo : MeasurableSet S_Ioo := measurableSet_Ioo.preimage (measurable_boxBilliardPos L τ)
  have hm_Ioc : MeasurableSet S_Ioc := measurableSet_Ioc.preimage (measurable_boxBilliardPos L τ)
  have hfiber : ∀ x₀ : ℝ, ν (Prod.mk x₀ ⁻¹' S_Ioo) = ν (Prod.mk x₀ ⁻¹' S_Ioc) := fun x₀ ↦ by
    have hdiff : Prod.mk x₀ ⁻¹' S_Ioc \ Prod.mk x₀ ⁻¹' S_Ioo ⊆
        {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ = L} := fun v₀ ⟨h1, h2⟩ ↦ by
      simp only [mem_preimage, mem_ofPred_eq, S_Ioo, S_Ioc, mem_Ioc, mem_Ioo] at h1 h2
      by_contra hne
      exact h2 ⟨h1.1, lt_of_le_of_ne h1.2 hne⟩
    exact measure_eq_measure_of_null_sdiff (fun _ hv₀ ↦ ⟨hv₀.1, hv₀.2.le⟩)
      (measure_mono_null hdiff (gaussianReal_boxBilliardPos_eq_L_zero hL hσ hτ x₀))
  rw [rightFractionIntegral_def, measureReal_def]
  change ((boxLeftPosMeasure L).prod ν S_Ioo).toReal = _
  rw [Measure.prod_apply hm_Ioo]
  simp_rw [hfiber]
  have hae_meas : AEMeasurable (fun x₀ ↦ ν (Prod.mk x₀ ⁻¹' S_Ioc)) (boxLeftPosMeasure L) :=
    (measurable_measure_prodMk_left hm_Ioc).aemeasurable
  rw [← integral_toReal hae_meas (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  simp only [S_Ioc, preimage_ofPred_eq, ← measureReal_def, boxLeftPosMeasure_def]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le),
    smul_eq_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← _root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0)]

/-- Gaussian interval probability `(gaussianReal 0 σ²).real (Ioo a b)` expressed as the interval
integral of `gaussianPDFReal`. -/
theorem gaussianReal_Ioo_eq_intervalIntegral {σ : ℝ} (hσ : σ ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (Ioo a b) =
      ∫ v₀ in a..b, gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀ := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (sq_pos_of_ne_zero hσ)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      gaussianPDFReal_nonneg _ _ _),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← _root_.intervalIntegral.integral_of_le hab]

/-- Closed-form error-function evaluation of `(gaussianReal 0 σ²).real (Ioo a b)` for `0 < σ`. -/
theorem gaussianReal_Ioo_erf_eq {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (Ioo a b) =
      (erf (b / (Real.sqrt 2 * σ)) - erf (a / (Real.sqrt 2 * σ))) / 2 := by
  rw [gaussianReal_Ioo_eq_intervalIntegral hσ.ne' hab,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal,
    show Real.sqrt (2 * (Real.toNNReal (σ ^ 2) : ℝ)) = Real.sqrt 2 * σ by
      rw [Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]]
  simp only [sub_zero]

/-- Strict positivity of `(gaussianReal 0 σ²).real (Ioo a b)` for `0 < σ` and `a < b`. -/
theorem gaussianReal_Ioo_pos {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    0 < (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (Ioo a b) :=
  TauCeti.Probability.measureReal_gaussianReal_pos 0
    (by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (sq_pos_of_ne_zero hσ.ne'))
    (l := (a : EReal)) (r := (b : EReal)) (EReal.coe_lt_coe_iff.mpr hab)
    (fun _ hy ↦ by rwa [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hy)

/-- Explicit exponential density formula for `gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))`. -/
theorem gaussianPDFReal_eq_exp_mul {σ : ℝ} (hσ : 0 < σ) (v₀ : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀ =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v₀ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ (sq_nonneg σ), sub_zero,
    show Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]]

private lemma summable_measureReal_of_pairwise {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℕ → Set ℝ}
    (hd : Pairwise (fun m n ↦ Disjoint (f m) (f n))) (hm : ∀ n, MeasurableSet (f n)) :
    Summable (fun n ↦ ν.real (f n)) :=
  ENNReal.summable_toReal (by rw [← measure_iUnion hd hm]; exact measure_ne_top _ _)

private lemma measureReal_iUnion_eq_tsum {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℕ → Set ℝ}
    (hd : Pairwise (fun m n ↦ Disjoint (f m) (f n))) (hm : ∀ n, MeasurableSet (f n)) :
    ν.real (⋃ n : ℕ, f n) = ∑' n : ℕ, ν.real (f n) := by
  rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  rfl

/-- Series expansion of the fiberwise arrival probability over `n : ℕ`. -/
theorem gaussianReal_rightSet_eq_tsum {L σ τ x₀ : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hx₀ : x₀ ∈ Ioo (-L) 0) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
        {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L} =
      ∑' n : ℕ,
        ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (rightArrivalInterval L τ x₀ n) +
          (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (leftArrivalInterval L τ x₀ n)) := by
  set ν : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  rw [rightArrivalSet_eq_iUnion hL hτ hx₀]
  have hdR := pairwise_disjoint_rightArrivalInterval hL hτ x₀
  have hdL := pairwise_disjoint_leftArrivalInterval hL hτ x₀
  have hdisj : Disjoint (⋃ n : ℕ, rightArrivalInterval L τ x₀ n)
      (⋃ n : ℕ, leftArrivalInterval L τ x₀ n) :=
    disjoint_iUnion_left.mpr fun m ↦ disjoint_iUnion_right.mpr fun n ↦
      disjoint_rightArrivalInterval_leftArrivalInterval hL hτ hx₀ m n
  have hm : ∀ n : ℕ, MeasurableSet (rightArrivalInterval L τ x₀ n) := fun _ ↦ measurableSet_Ioo
  have hm' : ∀ n : ℕ, MeasurableSet (leftArrivalInterval L τ x₀ n) := fun _ ↦ measurableSet_Ioo
  rw [measureReal_union hdisj (MeasurableSet.iUnion hm') (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_iUnion_eq_tsum hdR hm, measureReal_iUnion_eq_tsum hdL hm',
    (summable_measureReal_of_pairwise hdR hm).tsum_add (summable_measureReal_of_pairwise hdL hm')]

private lemma gaussianReal_right_add_left_eq {L σ τ x₀ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hτ : 0 < τ) (n : ℕ) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (rightArrivalInterval L τ x₀ n) +
        (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (leftArrivalInterval L τ x₀ n) =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        ((∫ v₀ in ((4 * (n : ℝ) * L - x₀) / τ)..(((4 * (n : ℝ) + 2) * L - x₀) / τ),
            Real.exp (-v₀ ^ 2 / (2 * σ ^ 2))) +
          (∫ v₀ in (((4 * (n : ℝ) + 2) * L + x₀) / τ)..(((4 * (n : ℝ) + 4) * L + x₀) / τ),
            Real.exp (-v₀ ^ 2 / (2 * σ ^ 2)))) := by
  have hab_R : (4 * (n : ℝ) * L - x₀) / τ ≤ ((4 * (n : ℝ) + 2) * L - x₀) / τ :=
    div_le_div_of_nonneg_right (by linarith) hτ.le
  have hab_L : -(((4 * (n : ℝ) + 4) * L + x₀) / τ) ≤ -(((4 * (n : ℝ) + 2) * L + x₀) / τ) := by
    rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right (by linarith) hτ.le
  rw [rightArrivalInterval_def, leftArrivalInterval_def,
    gaussianReal_Ioo_eq_intervalIntegral hσ.ne' hab_R,
    gaussianReal_Ioo_eq_intervalIntegral hσ.ne' hab_L]
  have hcomp : (∫ v₀ in (-(((4 * (n : ℝ) + 4) * L + x₀) / τ))..
      (-(((4 * (n : ℝ) + 2) * L + x₀) / τ)),
      gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀) =
      ∫ v₀ in (((4 * (n : ℝ) + 2) * L + x₀) / τ)..(((4 * (n : ℝ) + 4) * L + x₀) / τ),
        gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀ := by
    have hsym := (_root_.intervalIntegral.integral_comp_neg
      (fun v₀ ↦ gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) v₀)
      (a := (((4 * (n : ℝ) + 2) * L + x₀) / τ))
      (b := (((4 * (n : ℝ) + 4) * L + x₀) / τ))).symm
    simpa only [gaussianPDFReal_zero_neg] using hsym
  rw [hcomp]
  simp_rw [gaussianPDFReal_eq_exp_mul hσ, _root_.intervalIntegral.integral_const_mul, mul_add]

/-- **Equation (4.3)**: explicit double-integral representation of the
right-half particle fraction `N_R(τ) / N` over initial position `x₀ ∈ (-L, 0)` and velocity
intervals from Equations (4.1)–(4.2). -/
theorem rightFractionIntegral_eq_double_integral {L σ τ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ) :
    rightFractionIntegral L σ τ =
      1 / (L * σ * Real.sqrt (2 * Real.pi)) *
        ∫ x₀ in (-L)..0, ∑' n : ℕ,
          ((∫ v₀ in ((4 * (n : ℝ) * L - x₀) / τ)..(((4 * (n : ℝ) + 2) * L - x₀) / τ),
              Real.exp (-v₀ ^ 2 / (2 * σ ^ 2))) +
            (∫ v₀ in (((4 * (n : ℝ) + 2) * L + x₀) / τ)..(((4 * (n : ℝ) + 4) * L + x₀) / τ),
              Real.exp (-v₀ ^ 2 / (2 * σ ^ 2)))) := by
  rw [rightFractionIntegral_eq_integral_pos hL hσ.ne' hτ]
  have hcongr : EqOn (fun x₀ ↦ (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
      {v₀ : ℝ | boxBilliardPos L x₀ v₀ τ ∈ Ioc 0 L})
      (fun x₀ ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ * ∑' n : ℕ,
        ((∫ v₀ in ((4 * (n : ℝ) * L - x₀) / τ)..(((4 * (n : ℝ) + 2) * L - x₀) / τ),
            Real.exp (-v₀ ^ 2 / (2 * σ ^ 2))) +
          (∫ v₀ in (((4 * (n : ℝ) + 2) * L + x₀) / τ)..(((4 * (n : ℝ) + 4) * L + x₀) / τ),
            Real.exp (-v₀ ^ 2 / (2 * σ ^ 2)))))
      (Ioo (-L) 0) := fun x₀ hx₀ ↦ by
    dsimp only; rw [gaussianReal_rightSet_eq_tsum hL hτ hx₀]
    simp_rw [gaussianReal_right_add_left_eq hL hσ hτ, tsum_mul_left]
  rw [_root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← _root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
    _root_.intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hL.ne', hσ.ne', hpi.ne']

private lemma intervalIntegral_erf_sub_div {S : ℝ} (hS : 0 < S) (A L : ℝ) :
    ∫ x₀ in (-L)..0, erf ((A - x₀) / S) =
      S * (Real.erfPrimitive ((A + L) / S) - Real.erfPrimitive (A / S)) := by
  have hsub : (∫ x₀ in (-L)..0, erf ((A - x₀) / S)) = ∫ y in A..(A + L), erf (y / S) := by
    simpa [sub_neg_eq_add] using
      _root_.intervalIntegral.integral_comp_sub_left (fun y ↦ erf (y / S)) A (a := -L) (b := 0)
  rw [hsub, _root_.intervalIntegral.integral_comp_div (f := erf) hS.ne', smul_eq_mul,
    Real.integral_erf]

private lemma intervalIntegral_erf_add_div {S : ℝ} (hS : 0 < S) (A L : ℝ) :
    ∫ x₀ in (-L)..0, erf ((A + x₀) / S) =
      S * (Real.erfPrimitive (A / S) - Real.erfPrimitive ((A - L) / S)) := by
  have hadd : (∫ x₀ in (-L)..0, erf ((A + x₀) / S)) = ∫ y in (A - L)..A, erf (y / S) := by
    simpa [← sub_eq_add_neg, add_zero] using
      _root_.intervalIntegral.integral_comp_add_left (fun y ↦ erf (y / S)) A (a := -L) (b := 0)
  rw [hadd, _root_.intervalIntegral.integral_comp_div (f := erf) hS.ne', smul_eq_mul,
    Real.integral_erf]

private lemma right_add_left_erf_form {L σ τ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ)
    (n : ℕ) (x₀ : ℝ) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (rightArrivalInterval L τ x₀ n) +
        (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (leftArrivalInterval L τ x₀ n) =
      (1 / 2) *
        (erf (((4 * (n : ℝ) + 2) * L - x₀) / (Real.sqrt 2 * σ * τ)) -
          erf ((4 * (n : ℝ) * L - x₀) / (Real.sqrt 2 * σ * τ)) +
          erf (((4 * (n : ℝ) + 4) * L + x₀) / (Real.sqrt 2 * σ * τ)) -
          erf (((4 * (n : ℝ) + 2) * L + x₀) / (Real.sqrt 2 * σ * τ))) := by
  have hleL : -(((4 * (n : ℝ) + 4) * L + x₀) / τ) ≤ -(((4 * (n : ℝ) + 2) * L + x₀) / τ) := by
    rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right (by linarith) hτ.le
  rw [rightArrivalInterval_def, leftArrivalInterval_def,
    gaussianReal_Ioo_erf_eq hσ (div_le_div_of_nonneg_right (by linarith) hτ.le),
    gaussianReal_Ioo_erf_eq hσ hleL]
  have h1 : ((4 * (n : ℝ) + 2) * L - x₀) / τ / (Real.sqrt 2 * σ) =
      ((4 * (n : ℝ) + 2) * L - x₀) / (Real.sqrt 2 * σ * τ) := by field_simp [hσ.ne', hτ.ne']
  have h2 : (4 * (n : ℝ) * L - x₀) / τ / (Real.sqrt 2 * σ) =
      (4 * (n : ℝ) * L - x₀) / (Real.sqrt 2 * σ * τ) := by field_simp [hσ.ne', hτ.ne']
  have h3 : -(((4 * (n : ℝ) + 2) * L + x₀) / τ) / (Real.sqrt 2 * σ) =
      -(((4 * (n : ℝ) + 2) * L + x₀) / (Real.sqrt 2 * σ * τ)) := by field_simp [hσ.ne', hτ.ne']
  have h4 : -(((4 * (n : ℝ) + 4) * L + x₀) / τ) / (Real.sqrt 2 * σ) =
      -(((4 * (n : ℝ) + 4) * L + x₀) / (Real.sqrt 2 * σ * τ)) := by field_simp [hσ.ne', hτ.ne']
  rw [h1, h2, h3, h4, erf_neg, erf_neg]
  ring

private lemma intervalIntegral_right_add_left_eq {L σ τ : ℝ} (hL : 0 < L)
    (hσ : 0 < σ) (hτ : 0 < τ) (n : ℕ) :
    L⁻¹ * ∫ x₀ in (-L)..0,
        ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (rightArrivalInterval L τ x₀ n) +
          (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real (leftArrivalInterval L τ x₀ n)) =
      1 / (2 * L) *
        (Real.sqrt (2 / Real.pi) * σ * τ *
          (Real.exp (-(16 * L ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * σ ^ 2 * τ ^ 2))) +
            Real.exp (-(16 * L ^ 2 * (n : ℝ) ^ 2 / (2 * σ ^ 2 * τ ^ 2))) -
            2 * Real.exp (-(L ^ 2 * (4 * (n : ℝ) + 2) ^ 2 / (2 * σ ^ 2 * τ ^ 2)))) -
          2 * (4 * (n : ℝ) + 2) * L *
            erf ((4 * (n : ℝ) + 2) * L / (Real.sqrt 2 * σ * τ)) +
          4 * (n : ℝ) * L * erf (4 * (n : ℝ) * L / (Real.sqrt 2 * σ * τ)) +
          (4 * (n : ℝ) + 4) * L * erf ((4 * (n : ℝ) + 4) * L / (Real.sqrt 2 * σ * τ))) := by
  set S : ℝ := Real.sqrt 2 * σ * τ
  have hS : 0 < S := by positivity
  simp_rw [right_add_left_erf_form hL hσ hτ n]
  rw [_root_.intervalIntegral.integral_const_mul]
  have hc_sub : ∀ A : ℝ, IntervalIntegrable (fun x₀ ↦ erf ((A - x₀) / S)) volume (-L) 0 :=
    fun _ ↦ (continuous_erf.comp
      ((continuous_const.sub continuous_id).div_const S)).intervalIntegrable _ _
  have hc_add : ∀ A : ℝ, IntervalIntegrable (fun x₀ ↦ erf ((A + x₀) / S)) volume (-L) 0 :=
    fun _ ↦ (continuous_erf.comp
      ((continuous_const.add continuous_id).div_const S)).intervalIntegrable _ _
  rw [_root_.intervalIntegral.integral_sub (((hc_sub _).sub (hc_sub _)).add (hc_add _)) (hc_add _),
    _root_.intervalIntegral.integral_add ((hc_sub _).sub (hc_sub _)) (hc_add _),
    _root_.intervalIntegral.integral_sub (hc_sub _) (hc_sub _),
    intervalIntegral_erf_sub_div hS, intervalIntegral_erf_sub_div hS,
    intervalIntegral_erf_add_div hS, intervalIntegral_erf_add_div hS,
    show (4 * (n : ℝ) + 2) * L + L = (4 * (n : ℝ) + 3) * L by ring,
    show 4 * (n : ℝ) * L + L = (4 * (n : ℝ) + 1) * L by ring,
    show (4 * (n : ℝ) + 4) * L - L = (4 * (n : ℝ) + 3) * L by ring,
    show (4 * (n : ℝ) + 2) * L - L = (4 * (n : ℝ) + 1) * L by ring]
  have hsimp : S * (Real.erfPrimitive (((4 * (n : ℝ) + 3) * L) / S) -
        Real.erfPrimitive (((4 * (n : ℝ) + 2) * L) / S)) -
      S * (Real.erfPrimitive (((4 * (n : ℝ) + 1) * L) / S) -
        Real.erfPrimitive ((4 * (n : ℝ) * L) / S)) +
      S * (Real.erfPrimitive (((4 * (n : ℝ) + 4) * L) / S) -
        Real.erfPrimitive (((4 * (n : ℝ) + 3) * L) / S)) -
      S * (Real.erfPrimitive (((4 * (n : ℝ) + 2) * L) / S) -
        Real.erfPrimitive (((4 * (n : ℝ) + 1) * L) / S)) =
      S * (Real.erfPrimitive (((4 * (n : ℝ) + 4) * L) / S) +
        Real.erfPrimitive ((4 * (n : ℝ) * L) / S) -
        2 * Real.erfPrimitive (((4 * (n : ℝ) + 2) * L) / S)) := by ring
  rw [hsimp, Real.erfPrimitive_def, Real.erfPrimitive_def, Real.erfPrimitive_def]
  have hsqS : S ^ 2 = 2 * σ ^ 2 * τ ^ 2 := by
    dsimp [S]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have hexp4 : (((4 * (n : ℝ) + 4) * L) / S) ^ 2 =
      16 * L ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * σ ^ 2 * τ ^ 2) := by rw [div_pow, hsqS]; ring
  have hexp0 : ((4 * (n : ℝ) * L) / S) ^ 2 =
      16 * L ^ 2 * (n : ℝ) ^ 2 / (2 * σ ^ 2 * τ ^ 2) := by rw [div_pow, hsqS]; ring
  have hexp2 : (((4 * (n : ℝ) + 2) * L) / S) ^ 2 =
      L ^ 2 * (4 * (n : ℝ) + 2) ^ 2 / (2 * σ ^ 2 * τ ^ 2) := by rw [div_pow, hsqS]; ring
  have hcoeff : S * (1 / Real.sqrt Real.pi) = Real.sqrt (2 / Real.pi) * σ * τ := by
    dsimp [S]; rw [Real.sqrt_div zero_le_two]; ring
  rw [hexp4, hexp0, hexp2, ← hcoeff]
  field_simp [hL.ne', hS.ne']
  ring

/-- **Equation (4.4)**: closed-form infinite series for `N_R(τ) / N` in terms
of `Real.exp` and `TauCeti.Real.erf`, obtained by dominated-convergence exchange of the
`x₀`-integral and infinite sum followed by `Real.integral_erf`. -/
theorem rightFractionIntegral_eq_tsum {L σ τ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ) :
    rightFractionIntegral L σ τ =
      1 / (2 * L) * ∑' n : ℕ,
        (Real.sqrt (2 / Real.pi) * σ * τ *
          (Real.exp (-(16 * L ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * σ ^ 2 * τ ^ 2))) +
            Real.exp (-(16 * L ^ 2 * (n : ℝ) ^ 2 / (2 * σ ^ 2 * τ ^ 2))) -
            2 * Real.exp (-(L ^ 2 * (4 * (n : ℝ) + 2) ^ 2 / (2 * σ ^ 2 * τ ^ 2)))) -
          2 * (4 * (n : ℝ) + 2) * L *
            erf ((4 * (n : ℝ) + 2) * L / (Real.sqrt 2 * σ * τ)) +
          4 * (n : ℝ) * L * erf (4 * (n : ℝ) * L / (Real.sqrt 2 * σ * τ)) +
          (4 * (n : ℝ) + 4) * L * erf ((4 * (n : ℝ) + 4) * L / (Real.sqrt 2 * σ * τ))) := by
  set ν : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  set F : ℕ → ℝ → ℝ := fun n x₀ ↦
    ν.real (rightArrivalInterval L τ x₀ n) + ν.real (leftArrivalInterval L τ x₀ n)
  set S : ℕ → ℝ → ℝ := fun N x₀ ↦ ∑ n ∈ Finset.range N, F n x₀
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    have hfun : F n = fun x₀ ↦ (1 / 2) *
        (erf (((4 * (n : ℝ) + 2) * L - x₀) / (Real.sqrt 2 * σ * τ)) -
          erf ((4 * (n : ℝ) * L - x₀) / (Real.sqrt 2 * σ * τ)) +
          erf (((4 * (n : ℝ) + 4) * L + x₀) / (Real.sqrt 2 * σ * τ)) -
          erf (((4 * (n : ℝ) + 2) * L + x₀) / (Real.sqrt 2 * σ * τ))) := by
      ext x₀; exact right_add_left_erf_form hL hσ hτ n x₀
    rw [hfun]; fun_prop
  have hbound : ∀ N : ℕ, ∀ x₀ ∈ Ioo (-L) 0, ‖S N x₀‖ ≤ 1 := fun N x₀ hx₀ ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ add_nonneg measureReal_nonneg
      measureReal_nonneg)]
    have hR : (∑ n ∈ Finset.range N, ν.real (rightArrivalInterval L τ x₀ n)) =
        ν.real (⋃ n ∈ Finset.range N, rightArrivalInterval L τ x₀ n) :=
      (measureReal_biUnion_finset
        (fun m _ n _ hmn ↦ pairwise_disjoint_rightArrivalInterval hL hτ x₀ hmn)
        (fun _ _ ↦ measurableSet_Ioo)).symm
    have hL_sum : (∑ n ∈ Finset.range N, ν.real (leftArrivalInterval L τ x₀ n)) =
        ν.real (⋃ n ∈ Finset.range N, leftArrivalInterval L τ x₀ n) :=
      (measureReal_biUnion_finset
        (fun m _ n _ hmn ↦ pairwise_disjoint_leftArrivalInterval hL hτ x₀ hmn)
        (fun _ _ ↦ measurableSet_Ioo)).symm
    have hdisj : Disjoint (⋃ n ∈ Finset.range N, rightArrivalInterval L τ x₀ n)
        (⋃ n ∈ Finset.range N, leftArrivalInterval L τ x₀ n) :=
      disjoint_iUnion₂_left.mpr fun m _ ↦ disjoint_iUnion₂_right.mpr fun n _ ↦
        disjoint_rightArrivalInterval_leftArrivalInterval hL hτ hx₀ m n
    have hmL : MeasurableSet (⋃ n ∈ Finset.range N, leftArrivalInterval L τ x₀ n) :=
      Finset.measurableSet_biUnion (Finset.range N) fun _ _ ↦ measurableSet_Ioo
    calc S N x₀
        = ν.real (⋃ n ∈ Finset.range N, rightArrivalInterval L τ x₀ n) +
            ν.real (⋃ n ∈ Finset.range N, leftArrivalInterval L τ x₀ n) := by
          simp only [S, F, Finset.sum_add_distrib, hR, hL_sum]
      _ = ν.real ((⋃ n ∈ Finset.range N, rightArrivalInterval L τ x₀ n) ∪
            (⋃ n ∈ Finset.range N, leftArrivalInterval L τ x₀ n)) :=
          (measureReal_union hdisj hmL (measure_ne_top _ _) (measure_ne_top _ _)).symm
      _ ≤ ν.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hsummable : ∀ x₀ ∈ Ioo (-L) 0, Summable (fun n : ℕ ↦ F n x₀) := fun x₀ hx₀ ↦
    summable_of_sum_range_le (c := 1) (fun n ↦ add_nonneg measureReal_nonneg measureReal_nonneg)
      fun N ↦ (le_abs_self _).trans (by simpa [S] using hbound N x₀ hx₀)
  set μ_x : Measure ℝ := volume.restrict (Ioo (-L) 0)
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ x₀, S N x₀ ∂μ_x) atTop
      (𝓝 (∫ x₀, (∑' n : ℕ, F n x₀) ∂μ_x)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by dsimp [S]; fun_prop : Continuous (S N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun x₀ hx₀ ↦ hbound N x₀ hx₀)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x₀ hx₀ ↦
        (hsummable x₀ hx₀).hasSum.tendsto_sum_nat)
  have hLHS : ∀ N : ℕ, (∫ x₀, S N x₀ ∂μ_x) = ∑ n ∈ Finset.range N, ∫ x₀ in (-L)..0, F n x₀ :=
    fun N ↦ by
      have h1 : (∫ x₀, S N x₀ ∂μ_x) = ∫ x₀ in (-L)..0, S N x₀ := by
        dsimp [μ_x]
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← _root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0)]
      rw [h1]
      exact _root_.intervalIntegral.integral_finsetSum (μ := volume) (a := -L) (b := 0)
        fun n _ ↦ (hF_cont n).intervalIntegrable (-L) 0
  have hRHS : (∫ x₀, (∑' n : ℕ, F n x₀) ∂μ_x) = L * rightFractionIntegral L σ τ := by
    rw [rightFractionIntegral_eq_integral_pos hL hσ.ne' hτ, ← mul_assoc, mul_inv_cancel₀ hL.ne',
      one_mul, _root_.intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun x₀ hx₀ ↦
      (gaussianReal_rightSet_eq_tsum hL hτ hx₀).symm
  simp_rw [hLHS] at hlim_int; rw [hRHS] at hlim_int
  have hmul := hlim_int.const_mul L⁻¹
  simp only [Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at hmul
  have hhasSum : HasSum (fun n : ℕ ↦ L⁻¹ * ∫ x₀ in (-L)..0, F n x₀)
      (rightFractionIntegral L σ τ) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (inv_nonneg.mpr hL.le)
      (_root_.intervalIntegral.integral_nonneg (by linarith : -L ≤ 0) fun x₀ _ ↦
        add_nonneg measureReal_nonneg measureReal_nonneg)) _).mpr hmul
  rw [← hhasSum.tsum_eq]; dsimp only [F, ν]
  simp_rw [intervalIntegral_right_add_left_eq hL hσ hτ, tsum_mul_left]

end Papers.arxiv_2305_14922

end
