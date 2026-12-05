module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andie Burazin, Veselin Jungić, Miroslav
   Lovrić, "On a Class of Integrals related to Wallis Integrals", arXiv:2305.08966 (v1),
   https://arxiv.org/abs/2305.08966. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Sawtooth Wave, Sector Areas, and Wallis Integrals

This module formalizes the geometric motivation, integral families, binomial expansion, and Wallis
integral formulas from the introduction of *On a Class of Integrals related to Wallis Integrals*
(`arXiv:2305.08966v1`) by Andie Burazin, Veselin Jungić, and Miroslav Lovrić, in Lean with
standard axioms.

## Main definitions

- `Papers.«arxiv-2305.08966».W`: the Wallis integral $\int_0^{\pi/2} \cos^k x \, dx$.
- `Papers.«arxiv-2305.08966».I`: the weighted cosine integral $\int_0^{\pi/2} x \cos^k x \, dx$.
- `Papers.«arxiv-2305.08966».J`: the double-angle integral $\int_0^{\pi/2} x \cos^k(2x) \, dx$.
- `Papers.«arxiv-2305.08966».sectorArea` and `Papers.«arxiv-2305.08966».avgSectorArea`: the area
  $A_i(x) = \frac{1}{2} x \cos^2 x (1 - \cos x)^{2i}$ of the $i$-th circular sector of the
  modified sawtooth wave and its average value $\tilde{A}_i$ over $(0, \pi/2)$.
- `Papers.«arxiv-2305.08966».sawtoothA0`, `Papers.«arxiv-2305.08966».sawtoothB0`,
  `Papers.«arxiv-2305.08966».sawtoothC`, `Papers.«arxiv-2305.08966».sawtoothA`, and
  `Papers.«arxiv-2305.08966».sawtoothB`: the 2D Euclidean construction of the modified sawtooth
  wave inside a right triangle $\Delta A_0 B_0 C$ of hypotenuse $1$ and acute angle $x$, together
  with the coordinate-free inner-product-space construction
  `Papers.«arxiv-2305.08966».generalSawtoothA` and `Papers.«arxiv-2305.08966».generalSawtoothB`.

## Main results

- `Papers.«arxiv-2305.08966».angle_sawtoothA0_sawtoothB0_sawtoothC`,
  `Papers.«arxiv-2305.08966».sawtoothA_succ_mem_segment`,
  `Papers.«arxiv-2305.08966».sectorArea_eq_half_radius_sq_mul_angle`, and
  `Papers.«arxiv-2305.08966».generalSectorArea_eq_half_radius_sq_mul_angle`: geometric
  properties of $\Delta A_0 B_0 C$ and identification of the $i$-th circular sector area
  $\frac{1}{2} r_i^2 \theta_i$ with `sectorArea i x` in both 2D coordinates and arbitrary real
  inner product spaces.
- `Papers.«arxiv-2305.08966».avgSectorArea_eq_sum`: binomial expansion of `avgSectorArea i` in
  terms of `I (m + 2)`.
- `Papers.«arxiv-2305.08966».W_even`, `Papers.«arxiv-2305.08966».W_odd`, and
  `Papers.«arxiv-2305.08966».W_pos`: closed-form double-factorial formulas and positivity for
  Wallis integrals.
-/

@[expose] public section

open scoped RealInnerProductSpace Nat

namespace Papers.arxiv_2305_08966

/-! ### Primary integral definitions -/

/-- The Wallis integral $\int_0^{\pi/2} \cos^k x \, dx$ for $k \in \mathbb{N}$. -/
noncomputable def W (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos x) ^ k

/-- Unfolding lemma for `W`. -/
theorem W_def (k : ℕ) :
    W k = ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos x) ^ k :=
  rfl

/-- The weighted cosine integral $\int_0^{\pi/2} x \cos^k x \, dx$ for $k \in \mathbb{N}$. -/
noncomputable def I (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos x) ^ k

/-- Unfolding lemma for `I`. -/
theorem I_def (k : ℕ) :
    I k = ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos x) ^ k :=
  rfl

/-- The double-angle weighted cosine integral $\int_0^{\pi/2} x \cos^k(2x) \, dx$ for
$k \in \mathbb{N}$. -/
noncomputable def J (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos (2 * x)) ^ k

/-- Unfolding lemma for `J`. -/
theorem J_def (k : ℕ) :
    J k = ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos (2 * x)) ^ k :=
  rfl

/-- The area $\frac{1}{2} x \cos^2 x (1 - \cos x)^{2i}$ of the $i$-th circular sector of the
modified sawtooth wave at angle $x$. -/
noncomputable def sectorArea (i : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x * (Real.cos x) ^ 2 * (1 - Real.cos x) ^ (2 * i)

/-- Unfolding lemma for `sectorArea`. -/
theorem sectorArea_def (i : ℕ) (x : ℝ) :
    sectorArea i x = (1 / 2 : ℝ) * x * (Real.cos x) ^ 2 * (1 - Real.cos x) ^ (2 * i) :=
  rfl

/-- The average value $\frac{1}{\pi} \int_0^{\pi/2} x \cos^2 x (1 - \cos x)^{2i} \, dx$ of
`sectorArea i x` over the interval $(0, \pi/2)$. -/
noncomputable def avgSectorArea (i : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos x) ^ 2 * (1 - Real.cos x) ^ (2 * i)

/-- Unfolding lemma for `avgSectorArea`. -/
theorem avgSectorArea_def (i : ℕ) :
    avgSectorArea i =
      (1 / Real.pi) *
        ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos x) ^ 2 * (1 - Real.cos x) ^ (2 * i) :=
  rfl

/-- Expresses `avgSectorArea i` explicitly as the integral average of `sectorArea i x` over
$[0, \pi/2]$. -/
theorem avgSectorArea_eq_average (i : ℕ) :
    avgSectorArea i = (1 / (Real.pi / 2)) * ∫ x in (0 : ℝ)..(Real.pi / 2), sectorArea i x := by
  rw [avgSectorArea_def]
  have hintegrand :
      (fun x : ℝ => sectorArea i x) =
        fun x : ℝ => (1 / 2 : ℝ) * (x * (Real.cos x) ^ 2 * (1 - Real.cos x) ^ (2 * i)) := by
    ext x
    rw [sectorArea_def]
    ring
  rw [hintegrand, intervalIntegral.integral_const_mul, ← mul_assoc, one_div_div]
  ring

/-! ### 2D Euclidean geometric construction of the modified sawtooth wave -/

/-- Top vertex $A_0 = (0, \cos x)$ of the right triangle $\Delta A_0 B_0 C$. -/
noncomputable def sawtoothA0 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, Real.cos x]

/-- Unfolding lemma for `sawtoothA0`. -/
theorem sawtoothA0_def (x : ℝ) : sawtoothA0 x = !₂[0, Real.cos x] :=
  rfl

/-- Right-angle vertex $B_0 = (0, 0)$ of the right triangle $\Delta A_0 B_0 C$. -/
noncomputable def sawtoothB0 : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, 0]

/-- Unfolding lemma for `sawtoothB0`. -/
theorem sawtoothB0_def : sawtoothB0 = !₂[0, 0] :=
  rfl

/-- Base vertex $C = (\sin x, 0)$ of the right triangle $\Delta A_0 B_0 C$. -/
noncomputable def sawtoothC (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin x, 0]

/-- Unfolding lemma for `sawtoothC`. -/
theorem sawtoothC_def (x : ℝ) : sawtoothC x = !₂[Real.sin x, 0] :=
  rfl

/-- Recursive sequence of points $A_i$ along the hypotenuse $A_0 C$ of the modified sawtooth
wave, where $A_{i+1}$ lies toward $C$ at distance $\mathrm{dist}(A_i, B_i)$ from $A_i$. -/
noncomputable def sawtoothA (x : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2) :=
  Nat.rec (sawtoothA0 x) fun _ a =>
    let b := (Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
      (a - sawtoothB0) + sawtoothB0
    a + (dist a b / dist (sawtoothA0 x) (sawtoothC x)) • (sawtoothC x - sawtoothA0 x)

/-- Unfolding lemma for `sawtoothA`. -/
theorem sawtoothA_def (x : ℝ) :
    sawtoothA x = Nat.rec (sawtoothA0 x) (fun _ a =>
      let b := (Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
        (a - sawtoothB0) + sawtoothB0
      a + (dist a b / dist (sawtoothA0 x) (sawtoothC x)) • (sawtoothC x - sawtoothA0 x)) :=
  rfl

/-- Base case $A_0$ of the recursive sequence `sawtoothA`. -/
@[simp]
theorem sawtoothA_zero (x : ℝ) : sawtoothA x 0 = sawtoothA0 x :=
  rfl

/-- Sequence of orthogonal projections $B_i$ of the vertices $A_i$ onto the base line $B_0 C$. -/
noncomputable def sawtoothB (x : ℝ) (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
    (sawtoothA x i - sawtoothB0) + sawtoothB0

/-- Unfolding lemma for `sawtoothB`. -/
theorem sawtoothB_def (x : ℝ) (i : ℕ) :
    sawtoothB x i =
      (Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
        (sawtoothA x i - sawtoothB0) + sawtoothB0 :=
  rfl

/-- Recursive step equation relating $A_{i+1}$ to $A_i$ and $B_i$. -/
theorem sawtoothA_succ (x : ℝ) (i : ℕ) :
    sawtoothA x (i + 1) =
      sawtoothA x i +
        (dist (sawtoothA x i) (sawtoothB x i) / dist (sawtoothA0 x) (sawtoothC x)) •
          (sawtoothC x - sawtoothA0 x) :=
  rfl

private lemma sawtoothB0_eq_zero : sawtoothB0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- The hypotenuse $A_0 C$ of the right triangle $\Delta A_0 B_0 C$ has unit length. -/
theorem sawtoothA0_dist_sawtoothC (x : ℝ) : dist (sawtoothA0 x) (sawtoothC x) = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [sawtoothA0_def, sawtoothC_def, Real.dist_eq, Real.sin_sq_add_cos_sq]

/-- The legs $A_0 - B_0$ and $C - B_0$ of $\Delta A_0 B_0 C$ are orthogonal. -/
theorem sawtoothA0_sub_sawtoothB0_orthogonal (x : ℝ) :
    inner ℝ (sawtoothA0 x - sawtoothB0) (sawtoothC x - sawtoothB0) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [sawtoothA0_def, sawtoothB0_def, sawtoothC_def]

private lemma norm_sawtoothA0_sub_sawtoothB0 {x : ℝ} (hcos : 0 < Real.cos x) :
    ‖sawtoothA0 x - sawtoothB0‖ = Real.cos x := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [sawtoothA0_def, sawtoothB0_def, Real.sqrt_sq (le_of_lt hcos)]

private lemma norm_sawtoothC_sub_sawtoothA0 (x : ℝ) :
    ‖sawtoothC x - sawtoothA0 x‖ = 1 := by
  rw [← dist_eq_norm, dist_comm, sawtoothA0_dist_sawtoothC]

/-- For $0 < x < \pi/2$, the unoriented angle $\angle C A_0 B_0$ equals $x$. -/
theorem angle_sawtoothC_sawtoothA0_sawtoothB0 {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    EuclideanGeometry.angle (sawtoothC x) (sawtoothA0 x) sawtoothB0 = x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  have hinner : inner ℝ (sawtoothC x - sawtoothA0 x) (sawtoothB0 - sawtoothA0 x) =
      Real.cos x ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [sawtoothA0_def, sawtoothB0_def, sawtoothC_def]
  have hnorm1 : ‖sawtoothC x - sawtoothA0 x‖ = 1 := norm_sawtoothC_sub_sawtoothA0 x
  have hnorm2 : ‖sawtoothB0 - sawtoothA0 x‖ = Real.cos x := by
    rw [norm_sub_rev]
    exact norm_sawtoothA0_sub_sawtoothB0 hcos
  rw [hinner, hnorm1, hnorm2, one_mul, sq, mul_div_cancel_right₀ _ (ne_of_gt hcos)]
  exact Real.arccos_cos (le_of_lt hx0) (by linarith [Real.pi_pos])

/-- For $0 < x < \pi/2$, the unoriented angle $\angle A_0 B_0 C$ equals $\pi / 2$. -/
theorem angle_sawtoothA0_sawtoothB0_sawtoothC {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    EuclideanGeometry.angle (sawtoothA0 x) sawtoothB0 (sawtoothC x) = Real.pi / 2 := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    sawtoothA0_sub_sawtoothB0_orthogonal x, norm_sawtoothA0_sub_sawtoothB0 hcos]
  have hnormC : ‖sawtoothC x - sawtoothB0‖ = Real.sin x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sawtoothC_def, sawtoothB0_def, Real.sqrt_sq (le_of_lt hsin)]
  rw [hnormC, zero_div, Real.arccos_zero]

private lemma starProjection_comb (x c d : ℝ) :
    (Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
      ((c • sawtoothA0 x + d • sawtoothC x) - sawtoothB0) + sawtoothB0 =
      c • sawtoothB0 + d • sawtoothC x := by
  have hmem : d • (sawtoothC x - sawtoothB0) ∈ Submodule.span ℝ {sawtoothC x - sawtoothB0} :=
    Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_singleton _))
  have horth : ∀ w ∈ Submodule.span ℝ {sawtoothC x - sawtoothB0},
      inner ℝ (((c • sawtoothA0 x + d • sawtoothC x) - sawtoothB0) -
        d • (sawtoothC x - sawtoothB0)) w = 0 := by
    intro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hdiff : ((c • sawtoothA0 x + d • sawtoothC x) - sawtoothB0) -
        d • (sawtoothC x - sawtoothB0) = c • (sawtoothA0 x - sawtoothB0) := by
      rw [sawtoothB0_eq_zero]
      module
    rw [hdiff, real_inner_smul_left, inner_smul_right,
      sawtoothA0_sub_sawtoothB0_orthogonal x, mul_zero, mul_zero]
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth, sawtoothB0_eq_zero]
  module

/-- Closed-form affine combination for $A_i$ in terms of $A_0$, $C$, and $(1 - \cos x)^i$ when
$0 < x < \pi/2$. -/
theorem sawtoothA_eq {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    sawtoothA x i =
      (1 - Real.cos x) ^ i • sawtoothA0 x + (1 - (1 - Real.cos x) ^ i) • sawtoothC x := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hcos_lt : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (le_of_lt hxpi) hx0
  have h1mcos_nonneg : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (le_of_lt hcos_lt)
  induction i with
  | zero =>
    simp
  | succ i ih =>
    have hb : sawtoothB x i =
        (1 - Real.cos x) ^ i • sawtoothB0 + (1 - (1 - Real.cos x) ^ i) • sawtoothC x := by
      rw [sawtoothB_def, ih, starProjection_comb]
    have hsub : sawtoothA x i - sawtoothB x i =
        (1 - Real.cos x) ^ i • (sawtoothA0 x - sawtoothB0) := by
      rw [ih, hb]
      module
    have hdist : dist (sawtoothA x i) (sawtoothB x i) = Real.cos x * (1 - Real.cos x) ^ i := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (pow_nonneg h1mcos_nonneg i),
        norm_sawtoothA0_sub_sawtoothB0 hcos_pos, mul_comm]
    rw [sawtoothA_succ, hdist, sawtoothA0_dist_sawtoothC, div_one, ih]
    have hpow : (1 - Real.cos x) ^ (i + 1) =
        (1 - Real.cos x) ^ i - Real.cos x * (1 - Real.cos x) ^ i := by
      rw [pow_succ']
      ring
    rw [hpow]
    module

/-- Closed-form affine combination for $B_i$ in terms of $B_0$, $C$, and $(1 - \cos x)^i$ when
$0 < x < \pi/2$. -/
theorem sawtoothB_eq {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    sawtoothB x i =
      (1 - Real.cos x) ^ i • sawtoothB0 + (1 - (1 - Real.cos x) ^ i) • sawtoothC x := by
  rw [sawtoothB_def, sawtoothA_eq hx0 hxpi i, starProjection_comb]

private lemma one_sub_cos_pow_mem_Icc {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    1 - (1 - Real.cos x) ^ i ∈ Set.Icc 0 1 := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hcos_lt : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (le_of_lt hxpi) hx0
  have h1mcos_nonneg : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (le_of_lt hcos_lt)
  have h1mcos_le : 1 - Real.cos x ≤ 1 := by linarith
  have hpow_nonneg : 0 ≤ (1 - Real.cos x) ^ i := pow_nonneg h1mcos_nonneg i
  have hpow_le : (1 - Real.cos x) ^ i ≤ 1 := pow_le_one₀ h1mcos_nonneg h1mcos_le
  exact ⟨sub_nonneg.mpr hpow_le, sub_le_self 1 hpow_nonneg⟩

/-- Each vertex $A_i$ lies on the line segment $\overline{A_0 C}$ for $0 < x < \pi/2$. -/
theorem sawtoothA_mem_segment {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    sawtoothA x i ∈ segment ℝ (sawtoothA0 x) (sawtoothC x) := by
  rw [segment_eq_image']
  refine ⟨1 - (1 - Real.cos x) ^ i, one_sub_cos_pow_mem_Icc hx0 hxpi i, ?_⟩
  dsimp only
  rw [sawtoothA_eq hx0 hxpi i]
  module

/-- Each step point $A_{i+1}$ lies on the sub-segment $\overline{A_i C}$ for
$0 < x < \pi/2$. -/
theorem sawtoothA_succ_mem_segment {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    sawtoothA x (i + 1) ∈ segment ℝ (sawtoothA x i) (sawtoothC x) := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  rw [segment_eq_image']
  refine ⟨Real.cos x, ⟨le_of_lt hcos_pos, Real.cos_le_one x⟩, ?_⟩
  dsimp only
  rw [sawtoothA_eq hx0 hxpi i, sawtoothA_eq hx0 hxpi (i + 1), pow_succ']
  module

/-- Each orthogonal projection $B_i$ lies on the base segment $\overline{B_0 C}$ for
$0 < x < \pi/2$. -/
theorem sawtoothB_mem_segment {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    sawtoothB x i ∈ segment ℝ sawtoothB0 (sawtoothC x) := by
  rw [segment_eq_image']
  refine ⟨1 - (1 - Real.cos x) ^ i, one_sub_cos_pow_mem_Icc hx0 hxpi i, ?_⟩
  dsimp only
  rw [sawtoothB_eq hx0 hxpi i]
  module

/-- The step length $\mathrm{dist}(A_i, A_{i+1})$ equals the vertical leg length
$\mathrm{dist}(A_i, B_i)$. -/
theorem dist_sawtoothA_succ (x : ℝ) (i : ℕ) :
    dist (sawtoothA x i) (sawtoothA x (i + 1)) = dist (sawtoothA x i) (sawtoothB x i) := by
  rw [sawtoothA_succ, sawtoothA0_dist_sawtoothC, div_one, dist_eq_norm]
  have hsub : sawtoothA x i -
      (sawtoothA x i + dist (sawtoothA x i) (sawtoothB x i) • (sawtoothC x - sawtoothA0 x)) =
      -(dist (sawtoothA x i) (sawtoothB x i) • (sawtoothC x - sawtoothA0 x)) := by
    module
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg dist_nonneg,
    norm_sawtoothC_sub_sawtoothA0 x, mul_one]

/-- Each segment $\overline{A_i B_i}$ is perpendicular to the base vector $C - B_0$. -/
theorem sawtoothA_sub_sawtoothB_orthogonal (x : ℝ) (i : ℕ) :
    inner ℝ (sawtoothA x i - sawtoothB x i) (sawtoothC x - sawtoothB0) = 0 := by
  rw [sawtoothB_def]
  have hsub : sawtoothA x i -
      ((Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
        (sawtoothA x i - sawtoothB0) + sawtoothB0) =
      (sawtoothA x i - sawtoothB0) -
        (Submodule.span ℝ {sawtoothC x - sawtoothB0}).starProjection
          (sawtoothA x i - sawtoothB0) := by
    module
  rw [hsub]
  exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- For $0 < x < \pi/2$, the radius $\mathrm{dist}(A_i, B_i)$ equals $\cos x (1 - \cos x)^i$. -/
theorem dist_sawtoothA_sawtoothB {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    dist (sawtoothA x i) (sawtoothB x i) = Real.cos x * (1 - Real.cos x) ^ i := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hcos_lt : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (le_of_lt hxpi) hx0
  have h1mcos_nonneg : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (le_of_lt hcos_lt)
  have hsub : sawtoothA x i - sawtoothB x i =
      (1 - Real.cos x) ^ i • (sawtoothA0 x - sawtoothB0) := by
    rw [sawtoothA_eq hx0 hxpi i, sawtoothB_eq hx0 hxpi i]
    module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (pow_nonneg h1mcos_nonneg i),
    norm_sawtoothA0_sub_sawtoothB0 hcos_pos, mul_comm]

/-- For $0 < x < \pi/2$, the central angle $\angle B_i A_i A_{i+1}$ of the $i$-th circular
sector equals $x$. -/
theorem angle_sawtoothB_sawtoothA_sawtoothA_succ
    {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    EuclideanGeometry.angle (sawtoothB x i) (sawtoothA x i) (sawtoothA x (i + 1)) = x := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hcos_lt : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (le_of_lt hxpi) hx0
  have h1mcos_pos : 0 < 1 - Real.cos x := sub_pos.mpr hcos_lt
  have hpow_pos : 0 < (1 - Real.cos x) ^ i := pow_pos h1mcos_pos i
  have hstep_pos : 0 < Real.cos x * (1 - Real.cos x) ^ i := mul_pos hcos_pos hpow_pos
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  have hleft : sawtoothB x i - sawtoothA x i =
      (1 - Real.cos x) ^ i • (sawtoothB0 - sawtoothA0 x) := by
    rw [sawtoothA_eq hx0 hxpi i, sawtoothB_eq hx0 hxpi i]
    module
  have hright : sawtoothA x (i + 1) - sawtoothA x i =
      (Real.cos x * (1 - Real.cos x) ^ i) • (sawtoothC x - sawtoothA0 x) := by
    rw [sawtoothA_succ, dist_sawtoothA_sawtoothB hx0 hxpi i, sawtoothA0_dist_sawtoothC, div_one]
    module
  rw [hleft, hright, InnerProductGeometry.angle_smul_left_of_pos _ _ hpow_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hstep_pos, InnerProductGeometry.angle_comm]
  simpa only [EuclideanGeometry.angle, vsub_eq_sub] using
    angle_sawtoothC_sawtoothA0_sawtoothB0 hx0 hxpi

/-- For $0 < x < \pi/2$, the circular sector area formula $\frac{1}{2} r_i^2 \theta_i$ with
radius $r_i = \mathrm{dist}(A_i, B_i)$ and central angle $\theta_i = \angle B_i A_i A_{i+1}$
equals `sectorArea i x`. -/
theorem sectorArea_eq_half_radius_sq_mul_angle
    {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    (1 / 2 : ℝ) * (dist (sawtoothA x i) (sawtoothB x i)) ^ 2 *
        EuclideanGeometry.angle (sawtoothB x i) (sawtoothA x i) (sawtoothA x (i + 1)) =
      sectorArea i x := by
  rw [dist_sawtoothA_sawtoothB hx0 hxpi i, angle_sawtoothB_sawtoothA_sawtoothA_succ hx0 hxpi i,
    sectorArea_def]
  ring

/-! ### Coordinate-free geometric construction in arbitrary real inner product spaces -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A₀ B₀ C : E)

/-- Recursive sequence of points $A_i$ along the hypotenuse $\overline{A_0 C}$ in an arbitrary
real inner product space, where $A_{i+1}$ steps toward $C$ by distance $\mathrm{dist}(A_i, B_i)$
normalized by $\mathrm{dist}(A_0, C)$. -/
noncomputable def generalSawtoothA : ℕ → E :=
  Nat.rec A₀ fun _ a =>
    let b := (Submodule.span ℝ {C - B₀}).starProjection (a - B₀) + B₀
    a + (dist a b / dist A₀ C) • (C - A₀)

/-- Unfolding lemma for `generalSawtoothA`. -/
theorem generalSawtoothA_def :
    generalSawtoothA A₀ B₀ C = Nat.rec A₀ (fun _ a =>
      let b := (Submodule.span ℝ {C - B₀}).starProjection (a - B₀) + B₀
      a + (dist a b / dist A₀ C) • (C - A₀)) :=
  rfl

/-- Base case $A_0$ of the coordinate-free recursive sequence `generalSawtoothA`. -/
@[simp]
theorem generalSawtoothA_zero : generalSawtoothA A₀ B₀ C 0 = A₀ :=
  rfl

/-- Sequence of orthogonal projections $B_i$ of $A_i$ onto the affine line through $B_0$ and $C$
in an arbitrary real inner product space. -/
noncomputable def generalSawtoothB (i : ℕ) : E :=
  (Submodule.span ℝ {C - B₀}).starProjection (generalSawtoothA A₀ B₀ C i - B₀) + B₀

/-- Unfolding lemma for `generalSawtoothB`. -/
theorem generalSawtoothB_def (i : ℕ) :
    generalSawtoothB A₀ B₀ C i =
      (Submodule.span ℝ {C - B₀}).starProjection (generalSawtoothA A₀ B₀ C i - B₀) + B₀ :=
  rfl

/-- Recursive step equation relating `generalSawtoothA A₀ B₀ C (i + 1)` to
`generalSawtoothA A₀ B₀ C i` and `generalSawtoothB A₀ B₀ C i`. -/
theorem generalSawtoothA_succ (i : ℕ) :
    generalSawtoothA A₀ B₀ C (i + 1) =
      generalSawtoothA A₀ B₀ C i +
        (dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i) / dist A₀ C) •
          (C - A₀) :=
  rfl

private lemma generalNorm_sub {x : ℝ} (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0)
    (hhyp : dist A₀ C = 1) (hangle : EuclideanGeometry.angle C A₀ B₀ = x)
    (hxpi : x < Real.pi / 2) : ‖A₀ - B₀‖ = Real.cos x := by
  have hCA : ‖C - A₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, hhyp]
  have hright' : inner ℝ (C - B₀) (A₀ - B₀) = 0 := by rw [real_inner_comm]; exact hright
  have hdecomp : C - A₀ = (C - B₀) - (A₀ - B₀) := by module
  have hAB_ne : A₀ - B₀ ≠ 0 := by
    intro h0
    have h0' : B₀ - A₀ = 0 := by rw [← neg_sub A₀ B₀, h0, neg_zero]
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, h0'] at hangle
    have hpi2 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (C - A₀) 0).mp
        (inner_zero_right _)
    linarith
  have hinner : inner ℝ (C - A₀) (B₀ - A₀) = ‖A₀ - B₀‖ ^ 2 := by
    have hneg : B₀ - A₀ = -(A₀ - B₀) := by module
    rw [hdecomp, hneg, inner_sub_left, inner_neg_right, inner_neg_right, hright',
      real_inner_self_eq_norm_sq]
    ring
  have hnorm_le : ‖A₀ - B₀‖ ≤ 1 := by
    have hsq : ‖A₀ - B₀‖ ^ 2 ≤ 1 := by
      have hpyth : ‖C - A₀‖ ^ 2 = ‖C - B₀‖ ^ 2 + ‖A₀ - B₀‖ ^ 2 := by
        rw [hdecomp, norm_sub_sq_real, hright']; ring
      rw [hCA, one_pow] at hpyth
      nlinarith [sq_nonneg ‖C - B₀‖]
    nlinarith [norm_nonneg (A₀ - B₀)]
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, hinner, hCA,
    norm_sub_rev B₀ A₀, one_mul, sq,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hAB_ne)] at hangle
  rw [← hangle, Real.cos_arccos (by linarith [norm_nonneg (A₀ - B₀)]) hnorm_le]

private lemma generalStarProjection_comb {A₀ B₀ C : E}
    (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0) (c : ℝ) :
    (Submodule.span ℝ {C - B₀}).starProjection ((c • A₀ + (1 - c) • C) - B₀) + B₀ =
      c • B₀ + (1 - c) • C := by
  have hmem : (1 - c) • (C - B₀) ∈ Submodule.span ℝ {C - B₀} :=
    Submodule.smul_mem _ (1 - c) (Submodule.subset_span (Set.mem_singleton _))
  have horth : ∀ w ∈ Submodule.span ℝ {C - B₀},
      inner ℝ (((c • A₀ + (1 - c) • C) - B₀) - (1 - c) • (C - B₀)) w = 0 := by
    intro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hdiff : ((c • A₀ + (1 - c) • C) - B₀) - (1 - c) • (C - B₀) = c • (A₀ - B₀) := by module
    rw [hdiff, real_inner_smul_left, inner_smul_right, hright, mul_zero, mul_zero]
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth]
  module

private lemma one_sub_cos_pos {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    0 < 1 - Real.cos x :=
  sub_pos.mpr (by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (le_of_lt hxpi) hx0)

/-- Closed-form affine combination for `generalSawtoothA A₀ B₀ C i` in terms of $A_0$, $C$, and
$(1 - \cos x)^i$. -/
theorem generalSawtoothA_eq {x : ℝ} (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0)
    (hhyp : dist A₀ C = 1) (hangle : EuclideanGeometry.angle C A₀ B₀ = x)
    (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    generalSawtoothA A₀ B₀ C i =
      (1 - Real.cos x) ^ i • A₀ + (1 - (1 - Real.cos x) ^ i) • C := by
  have h1mcos_nonneg : 0 ≤ 1 - Real.cos x := le_of_lt (one_sub_cos_pos hx0 hxpi)
  induction i with
  | zero => simp
  | succ i ih =>
    have hb : generalSawtoothB A₀ B₀ C i =
        (1 - Real.cos x) ^ i • B₀ + (1 - (1 - Real.cos x) ^ i) • C := by
      rw [generalSawtoothB_def, ih, generalStarProjection_comb hright]
    have hsub : generalSawtoothA A₀ B₀ C i - generalSawtoothB A₀ B₀ C i =
        (1 - Real.cos x) ^ i • (A₀ - B₀) := by rw [ih, hb]; module
    have hdist : dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i) =
        Real.cos x * (1 - Real.cos x) ^ i := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (pow_nonneg h1mcos_nonneg i),
        generalNorm_sub A₀ B₀ C hright hhyp hangle hxpi, mul_comm]
    rw [generalSawtoothA_succ, hdist, hhyp, div_one, ih,
      show (1 - Real.cos x) ^ (i + 1) =
        (1 - Real.cos x) ^ i - Real.cos x * (1 - Real.cos x) ^ i by rw [pow_succ']; ring]
    module

/-- Closed-form affine combination for `generalSawtoothB A₀ B₀ C i` in terms of $B_0$, $C$, and
$(1 - \cos x)^i$. -/
theorem generalSawtoothB_eq {x : ℝ} (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0)
    (hhyp : dist A₀ C = 1) (hangle : EuclideanGeometry.angle C A₀ B₀ = x)
    (hx0 : 0 < x) (hxpi : x < Real.pi / 2) (i : ℕ) :
    generalSawtoothB A₀ B₀ C i =
      (1 - Real.cos x) ^ i • B₀ + (1 - (1 - Real.cos x) ^ i) • C := by
  rw [generalSawtoothB_def, generalSawtoothA_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i,
    generalStarProjection_comb hright]

/-- In any real inner product space, each vertex `generalSawtoothA A₀ B₀ C i` lies on the
hypotenuse segment $\overline{A_0 C}$. -/
theorem generalSawtoothA_mem_segment {x : ℝ}
    (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0) (hhyp : dist A₀ C = 1)
    (hangle : EuclideanGeometry.angle C A₀ B₀ = x) (hx0 : 0 < x) (hxpi : x < Real.pi / 2)
    (i : ℕ) : generalSawtoothA A₀ B₀ C i ∈ segment ℝ A₀ C := by
  rw [segment_eq_image']
  refine ⟨1 - (1 - Real.cos x) ^ i, one_sub_cos_pow_mem_Icc hx0 hxpi i, ?_⟩
  dsimp only; rw [generalSawtoothA_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i]; module

/-- In any real inner product space, each orthogonal projection `generalSawtoothB A₀ B₀ C i` lies
on the base segment $\overline{B_0 C}$. -/
theorem generalSawtoothB_mem_segment {x : ℝ}
    (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0) (hhyp : dist A₀ C = 1)
    (hangle : EuclideanGeometry.angle C A₀ B₀ = x) (hx0 : 0 < x) (hxpi : x < Real.pi / 2)
    (i : ℕ) : generalSawtoothB A₀ B₀ C i ∈ segment ℝ B₀ C := by
  rw [segment_eq_image']
  refine ⟨1 - (1 - Real.cos x) ^ i, one_sub_cos_pow_mem_Icc hx0 hxpi i, ?_⟩
  dsimp only; rw [generalSawtoothB_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i]; module

/-- In any real inner product space with $\mathrm{dist}(A_0, C) = 1$, the step length
$\mathrm{dist}(A_i, A_{i+1})$ equals $\mathrm{dist}(A_i, B_i)$. -/
theorem dist_generalSawtoothA_succ (hhyp : dist A₀ C = 1) (i : ℕ) :
    dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothA A₀ B₀ C (i + 1)) =
      dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i) := by
  rw [generalSawtoothA_succ, hhyp, div_one, dist_eq_norm]
  have hsub : generalSawtoothA A₀ B₀ C i -
      (generalSawtoothA A₀ B₀ C i +
        dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i) • (C - A₀)) =
      -(dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i) • (C - A₀)) := by module
  have hnormCA : ‖C - A₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, hhyp]
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg dist_nonneg, hnormCA, mul_one]

/-- In any real inner product space, each segment $\overline{A_i B_i}$ is perpendicular to
$C - B_0$. -/
theorem generalSawtoothA_sub_generalSawtoothB_orthogonal (i : ℕ) :
    inner ℝ (generalSawtoothA A₀ B₀ C i - generalSawtoothB A₀ B₀ C i) (C - B₀) = 0 := by
  rw [generalSawtoothB_def]
  have hsub : generalSawtoothA A₀ B₀ C i -
      ((Submodule.span ℝ {C - B₀}).starProjection (generalSawtoothA A₀ B₀ C i - B₀) + B₀) =
      (generalSawtoothA A₀ B₀ C i - B₀) -
        (Submodule.span ℝ {C - B₀}).starProjection (generalSawtoothA A₀ B₀ C i - B₀) := by module
  rw [hsub]
  exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- In any real inner product space, the radius $\mathrm{dist}(A_i, B_i)$ equals
$\cos x (1 - \cos x)^i$. -/
theorem dist_generalSawtoothA_generalSawtoothB {x : ℝ}
    (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0) (hhyp : dist A₀ C = 1)
    (hangle : EuclideanGeometry.angle C A₀ B₀ = x) (hx0 : 0 < x) (hxpi : x < Real.pi / 2)
    (i : ℕ) :
    dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i) =
      Real.cos x * (1 - Real.cos x) ^ i := by
  have h1mcos_nonneg : 0 ≤ 1 - Real.cos x := le_of_lt (one_sub_cos_pos hx0 hxpi)
  have hsub : generalSawtoothA A₀ B₀ C i - generalSawtoothB A₀ B₀ C i =
      (1 - Real.cos x) ^ i • (A₀ - B₀) := by
    rw [generalSawtoothA_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i,
      generalSawtoothB_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i]; module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (pow_nonneg h1mcos_nonneg i),
    generalNorm_sub A₀ B₀ C hright hhyp hangle hxpi, mul_comm]

/-- In any real inner product space, the central angle $\angle B_i A_i A_{i+1}$ of the $i$-th
circular sector equals $x$. -/
theorem angle_generalSawtoothB_generalSawtoothA_generalSawtoothA_succ {x : ℝ}
    (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0) (hhyp : dist A₀ C = 1)
    (hangle : EuclideanGeometry.angle C A₀ B₀ = x) (hx0 : 0 < x) (hxpi : x < Real.pi / 2)
    (i : ℕ) :
    EuclideanGeometry.angle (generalSawtoothB A₀ B₀ C i) (generalSawtoothA A₀ B₀ C i)
      (generalSawtoothA A₀ B₀ C (i + 1)) = x := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hpow_pos : 0 < (1 - Real.cos x) ^ i := pow_pos (one_sub_cos_pos hx0 hxpi) i
  have hstep_pos : 0 < Real.cos x * (1 - Real.cos x) ^ i := mul_pos hcos_pos hpow_pos
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  have hleft : generalSawtoothB A₀ B₀ C i - generalSawtoothA A₀ B₀ C i =
      (1 - Real.cos x) ^ i • (B₀ - A₀) := by
    rw [generalSawtoothA_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i,
      generalSawtoothB_eq A₀ B₀ C hright hhyp hangle hx0 hxpi i]; module
  have hright_vec : generalSawtoothA A₀ B₀ C (i + 1) - generalSawtoothA A₀ B₀ C i =
      (Real.cos x * (1 - Real.cos x) ^ i) • (C - A₀) := by
    rw [generalSawtoothA_succ,
      dist_generalSawtoothA_generalSawtoothB A₀ B₀ C hright hhyp hangle hx0 hxpi i,
      hhyp, div_one]; module
  rw [hleft, hright_vec, InnerProductGeometry.angle_smul_left_of_pos _ _ hpow_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hstep_pos, InnerProductGeometry.angle_comm]
  simpa only [EuclideanGeometry.angle, vsub_eq_sub] using hangle

/-- In any real inner product space, the circular sector area $\frac{1}{2} r_i^2 \theta_i$
with radius $r_i = \mathrm{dist}(A_i, B_i)$ and central angle
$\theta_i = \angle B_i A_i A_{i+1}$ equals `sectorArea i x`. -/
theorem generalSectorArea_eq_half_radius_sq_mul_angle {x : ℝ}
    (hright : inner ℝ (A₀ - B₀) (C - B₀) = 0) (hhyp : dist A₀ C = 1)
    (hangle : EuclideanGeometry.angle C A₀ B₀ = x) (hx0 : 0 < x) (hxpi : x < Real.pi / 2)
    (i : ℕ) :
    (1 / 2 : ℝ) *
        (dist (generalSawtoothA A₀ B₀ C i) (generalSawtoothB A₀ B₀ C i)) ^ 2 *
        EuclideanGeometry.angle (generalSawtoothB A₀ B₀ C i) (generalSawtoothA A₀ B₀ C i)
          (generalSawtoothA A₀ B₀ C (i + 1)) =
      sectorArea i x := by
  rw [dist_generalSawtoothA_generalSawtoothB A₀ B₀ C hright hhyp hangle hx0 hxpi i,
    angle_generalSawtoothB_generalSawtoothA_generalSawtoothA_succ
      A₀ B₀ C hright hhyp hangle hx0 hxpi i,
    sectorArea_def]
  ring

end

/-! ### Binomial expansion of the average sector area -/

/-- Binomial expansion of `avgSectorArea i` as a finite alternating sum of the weighted cosine
integrals `I (m + 2)`. -/
theorem avgSectorArea_eq_sum (i : ℕ) :
    avgSectorArea i =
      (1 / Real.pi) * ∑ m ∈ Finset.range (2 * i + 1),
        (-1 : ℝ) ^ m * (Nat.choose (2 * i) m : ℝ) * I (m + 2) := by
  rw [avgSectorArea_def]
  congr 1
  have hpoint : ∀ x : ℝ,
      x * (Real.cos x) ^ 2 * (1 - Real.cos x) ^ (2 * i) =
        ∑ m ∈ Finset.range (2 * i + 1),
          (-1 : ℝ) ^ m * (Nat.choose (2 * i) m : ℝ) * (x * (Real.cos x) ^ (m + 2)) := by
    intro x
    have hbin : (1 - Real.cos x) ^ (2 * i) =
        ∑ m ∈ Finset.range (2 * i + 1),
          (-1 : ℝ) ^ m * (Nat.choose (2 * i) m : ℝ) * (Real.cos x) ^ m := by
      rw [show (1 - Real.cos x) ^ (2 * i) = (-Real.cos x + 1) ^ (2 * i) by ring, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [neg_pow, one_pow, mul_one]
      ring
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, I_def]
  · intro m _
    exact (by fun_prop : Continuous fun x : ℝ =>
      (-1 : ℝ) ^ m * (Nat.choose (2 * i) m : ℝ) * (x * (Real.cos x) ^ (m + 2))).intervalIntegrable
      0 (Real.pi / 2)

/-! ### Wallis integrals -/

/-- Base case $W_0 = \pi / 2$ of the Wallis integral sequence. -/
@[simp]
theorem W_zero : W 0 = Real.pi / 2 := by
  simp [W_def]

/-- Base case $W_1 = 1$ of the Wallis integral sequence. -/
@[simp]
theorem W_one : W 1 = 1 := by
  simp [W_def]

/-- Step-two recurrence $W_{k+2} = \frac{k+1}{k+2} W_k$ for the Wallis integrals. -/
theorem W_succ_succ (k : ℕ) : W (k + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) * W k := by
  simp only [W_def]
  rw [integral_cos_pow]
  simp

/-- Recurrence $W_k = \frac{k-1}{k} W_{k-2}$ for $k \ge 2$. -/
theorem W_recurrence {k : ℕ} (hk : 2 ≤ k) : W k = ((k : ℝ) - 1) / (k : ℝ) * W (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m, W_succ_succ m]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Double-factorial formula for even-indexed Wallis integrals $W_{2n}$. -/
theorem W_two_mul (n : ℕ) :
    W (2 * n) =
      ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) *
        (Real.pi / 2) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, W_succ_succ (2 * n), ih]
    have hnum : (2 * n + 2 - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      simpa [Nat.add_assoc] using Nat.doubleFactorial_add_one (2 * n)
    have hden : (2 * n + 2)‼ = (2 * n + 2) * (2 * n)‼ :=
      Nat.doubleFactorial_add_two (2 * n)
    rw [hnum, hden]
    push_cast
    field_simp

/-- Closed-form double-factorial formula for $W_k$ when $k \ge 2$ is even. -/
theorem W_even {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    W k = ((Nat.doubleFactorial (k - 1) : ℝ) / (Nat.doubleFactorial k : ℝ)) * (Real.pi / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n, hn⟩ := even_iff_exists_two_mul.mp hk_even
  have hm : 2 + m = 2 * n := hn
  rw [hm]
  exact W_two_mul n

/-- Double-factorial formula for odd-indexed Wallis integrals $W_{2n+1}$. -/
theorem W_two_mul_add_one (n : ℕ) :
    W (2 * n + 1) =
      (Nat.doubleFactorial (2 * n) : ℝ) / (Nat.doubleFactorial (2 * n + 1) : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, W_succ_succ (2 * n + 1), ih,
      show 2 * (n + 1) = 2 * n + 2 by ring]
    have hnum : (2 * n + 2)‼ = (2 * n + 2) * (2 * n)‼ :=
      Nat.doubleFactorial_add_two (2 * n)
    have hden : (2 * n + 2 + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ :=
      Nat.doubleFactorial_add_two (2 * n + 1)
    rw [hnum, hden]
    push_cast
    field_simp
    ring

/-- Closed-form double-factorial formula for $W_k$ when $k \ge 1$ is odd. -/
theorem W_odd {k : ℕ} (hk_odd : Odd k) (hk : 1 ≤ k) :
    W k = (Nat.doubleFactorial (k - 1) : ℝ) / (Nat.doubleFactorial k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n, hn⟩ := hk_odd
  have hm : 1 + m = 2 * n + 1 := hn
  rw [hm]
  simpa using W_two_mul_add_one n

/-- Every Wallis integral $W_k$ is strictly positive. -/
theorem W_pos (k : ℕ) : 0 < W k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [W_zero]
    positivity
  | one =>
    rw [W_one]
    positivity
  | more k ih _ =>
    rw [W_succ_succ k]
    positivity

end Papers.arxiv_2305_08966
