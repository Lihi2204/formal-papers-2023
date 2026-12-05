module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.CubedHypersphereMeasure

import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Cubed Hypersphere Quadrature Accuracy and Weight Erratum

Formalization of the main cubed hypersphere quadrature accuracy theorem and the discrepancy witness
for the literal weights in Section 8 of Sande and Wind, *"Minimal
Convex Environmental Contours"* (`arXiv:2308.01753`):

- **One-dimensional base case ($N = 1$)**: `roundSphereVolume_zero` ($|S^0| = 2$) and
  `integral_uniformSphereMeasure_finOne_eq_cubedSphere` proving exact quadrature on $S^0$.
- **Composite midpoint error analysis**: `norm_sub_gridMidpoint_le`,
  `norm_cubeFaceMap_sub_cubedPoint_le`, `abs_inv_norm_pow_sub_le`,
  `abs_integrand_sub_midpoint_le`, and `abs_setIntegral_cubeSubBox_sub_midpoint_le`.
- **Main accuracy theorem**: `cubedSphereEquiv` indexing the $2 N s^{N - 1}$ quadrature nodes and
  `isEpsilonAccurate_cubedSphere` proving that the cubed hypersphere quadrature with $s \ge 1$
  subdivisions in dimension $N \ge 1$ is
  $\frac{N^2 2^N \sqrt{N - 1}}{|S^{N-1}| s}$-accurate.
- **Source erratum witness**: `exists_cubedHypersphere_literal_erratum` proving that the literal
  weights $w_i = \|V_i\|_2^{-1} (2/s)^{N-1}$ fail the paper's claimed
  $\frac{N 2^N \sqrt{N - 1}}{s}$-accuracy at $N = 2$, $s = 10$.

## Main declarations

- `roundSphereVolume_zero`, `integral_uniformSphereMeasure_finOne_eq_cubedSphere`.
- `norm_sub_gridMidpoint_le`, `norm_cubeFaceMap_sub_cubedPoint_le`, `abs_inv_norm_pow_sub_le`,
  `abs_integrand_sub_midpoint_le`, `abs_setIntegral_cubeSubBox_sub_midpoint_le`.
- `cubedSphereEquiv`, `isEpsilonAccurate_cubedSphere`, `exists_cubedHypersphere_literal_erratum`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 8):

- Proposition 8.1: `cubedSphereEquiv`, `isEpsilonAccurate_cubedSphere`
  (accuracy bound), and `dispersion_cubedSphere_le` in `CubedHypersphereGrid.lean`
  (dispersion bound).

## Formalization notes

In `main.tex` (Proposition 8.1, Section 8),
the cubed hypersphere quadrature is defined with weights $w_i = \|V_i\|_2^{-1} (2/s)^{N-1}$
(`cubedSphereWeightLiteral`) and claimed to be $N 2^N \sqrt{N - 1} / s$-accurate:

1. Because $\sigma$ is normalized spherical probability measure (`uniformSphereMeasure`), the
   surface change of variables carries the factor $|S^{N-1}|^{-1}$.
2. Because radial projection onto $S^{N-1}$ has $(N - 1)$-dimensional Jacobian $\|v\|_2^{-N}$
   (`normDet_cubeFaceProj`), the weight carries $\|V_i\|_2^{-N}$ rather than $\|V_i\|_2^{-1}$,
   and the Lipschitz constant of $v \mapsto \|v\|_2^{-N}$ on $\{ \|v\|_2 \ge 1 \}$ is $N$ rather
   than $1$, giving overall accuracy $\frac{N^2 2^N \sqrt{N - 1}}{|S^{N-1}| s}$
   (`isEpsilonAccurate_cubedSphere`).

For $N = 2$ and $s = 10$, the literal weights sum to $> 16/3$, so the integration error on the
constant function $f \equiv 1$ exceeds $13/3 > 4/5 = \frac{2 \cdot 2^2 \sqrt{1}}{10}$
(`exists_cubedHypersphere_literal_erratum`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Module
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2308_01753

/-! ### 1. Exact One-Dimensional Base Case ($N = 1$) -/

section OneDimensional

/-- The $0$-dimensional unit sphere $S^0 = \{-1, 1\} \subset \mathbb{R}^1$ has volume $2$. -/
theorem roundSphereVolume_zero : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num [Real.Gamma_one_half_eq]
  rw [← Real.sqrt_eq_rpow, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

/-- For $N = 1$, the cubed hypersphere quadrature integrates every continuous function on $S^0$
exactly. -/
theorem integral_uniformSphereMeasure_finOne_eq_cubedSphere (s : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      ∑ idx : Fin 1 × Bool × (Fin (1 - 1) → Fin s),
        f (cubedSpherePt idx) * cubedSphereWeight idx := by
  let g₀ : Fin (1 - 1) → Fin s := fun j ↦ Fin.elim0 j
  let e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := cubedSpherePt (0, true, g₀)
  have hnorm_true : ‖cubedPoint (0 : Fin 1) true g₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [cubedPoint_apply_self]
  have hnorm_false : ‖cubedPoint (0 : Fin 1) false g₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [cubedPoint_apply_self]
  have hneg_e : -e = cubedSpherePt (0, false, g₀) := by
    apply Subtype.ext
    ext k
    fin_cases k
    simp [e, cubedSpherePt_coe, cubedPoint_apply_self, hnorm_true, hnorm_false]
  have hmeas : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac e + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e) :=
    TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one finrank_euclideanSpace_fin e
  have hint1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac e) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hlhs : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, f x
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      f e * (1 / 2) + f (-e) * (1 / 2) := by
    rw [hmeas, integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [smul_eq_mul, mul_comm]
  have hw_true : cubedSphereWeight (0, true, g₀) = 1 / 2 := by
    simp [cubedSphereWeight_def, hnorm_true, roundSphereVolume_zero]
  have hw_false : cubedSphereWeight (0, false, g₀) = 1 / 2 := by
    simp [cubedSphereWeight_def, hnorm_false, roundSphereVolume_zero]
  have hrhs : ∑ idx : Fin 1 × Bool × (Fin (1 - 1) → Fin s),
      f (cubedSpherePt idx) * cubedSphereWeight idx =
      f e * (1 / 2) + f (-e) * (1 / 2) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type, Fintype.sum_bool]
    have huniq : Unique (Fin (1 - 1) → Fin s) :=
      ⟨⟨g₀⟩, fun g ↦ funext fun j ↦ Fin.elim0 j⟩
    simp only [Fintype.sum_unique, huniq.default_eq g₀]
    rw [hw_true, hw_false, ← hneg_e]
  rw [hlhs, hrhs]

end OneDimensional

/-! ### 2. Composite Midpoint Lipschitz Bounds on Subcubes -/

section MidpointBounds

/-- Every point in `cubeSubBox g` lies within Euclidean distance $\sqrt{N - 1} / s$ of the
subcube center. -/
theorem norm_sub_gridMidpoint_le {N s : ℕ} [NeZero N] [NeZero s]
    (g : Fin (N - 1) → Fin s) {y : EuclideanSpace ℝ (Fin (N - 1))}
    (hy : y ∈ cubeSubBox (N := N) g) :
    ‖y - WithLp.toLp 2 (fun j ↦ cubedGridCoord s (g j))‖ ≤ Real.sqrt (N - 1) / s := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin (N - 1),
      ‖(y - WithLp.toLp 2 (fun l ↦ cubedGridCoord s (g l))) j‖ ^ 2 ≤
      ((N - 1 : ℕ) : ℝ) * (1 / s) ^ 2 := by
    calc ∑ j : Fin (N - 1),
          ‖(y - WithLp.toLp 2 (fun l ↦ cubedGridCoord s (g l))) j‖ ^ 2
        ≤ ∑ _ : Fin (N - 1), (1 / (s : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hyj := mem_cubeSubBox.mp hy j
          have habs : |y j - cubedGridCoord s (g j)| ≤ 1 / s := by
            rw [abs_le]
            exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ((N - 1 : ℕ) : ℝ) * (1 / s) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (NeZero.pos N), Nat.cast_one]
  calc Real.sqrt (∑ j : Fin (N - 1),
          ‖(y - WithLp.toLp 2 (fun l ↦ cubedGridCoord s (g l))) j‖ ^ 2)
      ≤ Real.sqrt (((N - 1 : ℕ) : ℝ) * (1 / s) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((N - 1 : ℕ) : ℝ) * (1 / s) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    _ = Real.sqrt (N - 1) / s := by rw [hN_cast]; ring

/-- Embedding a subcube point into the $(i, b)$ hypercube face preserves its distance
$\le \sqrt{N - 1} / s$ to the grid midpoint `cubedPoint i b g`. -/
theorem norm_cubeFaceMap_sub_cubedPoint_le {N s : ℕ} [NeZero N] [NeZero s]
    (i : Fin N) (b : Bool) (g : Fin (N - 1) → Fin s)
    {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ cubeSubBox (N := N) g) :
    ‖cubeFaceMap N i b y - cubedPoint i b g‖ ≤ Real.sqrt (N - 1) / s := by
  rw [cubedPoint_eq_cubeFaceMap, cubeFaceMap_sub_eq, (cubeFaceEmbedCLM N i).norm_map]
  exact norm_sub_gridMidpoint_le g hy

/-- On a subcube, the Jacobian factor $\|F_{i,b}(y)\|^{-N}$ differs from its midpoint value
$\|V_{i,b,g}\|^{-N}$ by at most $N \sqrt{N - 1} / s$. -/
theorem abs_inv_norm_pow_sub_le {N s : ℕ} [NeZero N] [NeZero s]
    (i : Fin N) (b : Bool) (g : Fin (N - 1) → Fin s)
    {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ cubeSubBox (N := N) g) :
    |‖cubeFaceMap N i b y‖⁻¹ ^ N - ‖cubedPoint i b g‖⁻¹ ^ N| ≤
      (N : ℝ) * Real.sqrt (N - 1) / s := by
  set a : ℝ := ‖cubeFaceMap N i b y‖⁻¹
  set c : ℝ := ‖cubedPoint i b g‖⁻¹
  have ha0 : 0 ≤ a := inv_nonneg.mpr (norm_nonneg _)
  have hc0 : 0 ≤ c := inv_nonneg.mpr (norm_nonneg _)
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (cubeFaceMap_norm_ge_one i b y)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (cubedPoint_norm_ge_one i b g)
  have hmax : max |a| |c| ≤ 1 := by
    rw [abs_of_nonneg ha0, abs_of_nonneg hc0]
    exact max_le ha1 hc1
  have hpow : |a ^ N - c ^ N| ≤ (N : ℝ) * |a - c| := by
    calc |a ^ N - c ^ N|
        ≤ |a - c| * (N : ℝ) * max |a| |c| ^ (N - 1) :=
          abs_pow_sub_pow_le (a := a) (b := c) (n := N)
      _ ≤ |a - c| * (N : ℝ) * 1 ^ (N - 1) := by gcongr
      _ = (N : ℝ) * |a - c| := by simp [mul_comm]
  have hinv_diff : |a - c| ≤ ‖cubeFaceMap N i b y - cubedPoint i b g‖ := by
    have hu_pos : 0 < ‖cubeFaceMap N i b y‖ := by linarith [cubeFaceMap_norm_ge_one i b y]
    have hv_pos : 0 < ‖cubedPoint i b g‖ := by linarith [cubedPoint_norm_ge_one i b g]
    have hprod : 1 ≤ ‖cubeFaceMap N i b y‖ * ‖cubedPoint i b g‖ := by
      nlinarith [cubeFaceMap_norm_ge_one i b y, cubedPoint_norm_ge_one i b g]
    have heq : a - c = (‖cubedPoint i b g‖ - ‖cubeFaceMap N i b y‖) /
        (‖cubeFaceMap N i b y‖ * ‖cubedPoint i b g‖) := by
      dsimp only [a, c]
      field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hu_pos hv_pos), abs_sub_comm]
    calc |‖cubeFaceMap N i b y‖ - ‖cubedPoint i b g‖| /
            (‖cubeFaceMap N i b y‖ * ‖cubedPoint i b g‖)
        ≤ |‖cubeFaceMap N i b y‖ - ‖cubedPoint i b g‖| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hprod
      _ = |‖cubeFaceMap N i b y‖ - ‖cubedPoint i b g‖| := div_one _
      _ ≤ ‖cubeFaceMap N i b y - cubedPoint i b g‖ := abs_norm_sub_norm_le _ _
  calc |a ^ N - c ^ N|
      ≤ (N : ℝ) * |a - c| := hpow
    _ ≤ (N : ℝ) * ‖cubeFaceMap N i b y - cubedPoint i b g‖ :=
        mul_le_mul_of_nonneg_left hinv_diff (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (Real.sqrt (N - 1) / s) :=
        mul_le_mul_of_nonneg_left (norm_cubeFaceMap_sub_cubedPoint_le i b g hy) (Nat.cast_nonneg N)
    _ = (N : ℝ) * Real.sqrt (N - 1) / s := by ring

/-- Pointwise composite midpoint integrand error on a subcube for an $L$-Lipschitz function
$f : S^{N-1} \to \mathbb{R}$. -/
theorem abs_integrand_sub_midpoint_le {N s : ℕ} [NeZero N] [NeZero s]
    (i : Fin N) (b : Bool) (g : Fin (N - 1) → Fin s)
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖)
    {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ cubeSubBox (N := N) g) :
    |f (cubeFaceProj N i b y) * ‖cubeFaceMap N i b y‖⁻¹ ^ N -
        f (cubedSpherePt (i, b, g)) * ‖cubedPoint i b g‖⁻¹ ^ N| ≤
      ((N : ℝ) * Real.sqrt (N - 1) / s) * (L + sphereSupNorm f) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsplit : f (cubeFaceProj N i b y) * ‖cubeFaceMap N i b y‖⁻¹ ^ N -
      f (cubedSpherePt (i, b, g)) * ‖cubedPoint i b g‖⁻¹ ^ N =
      (f (cubeFaceProj N i b y) - f (cubedSpherePt (i, b, g))) *
        ‖cubeFaceMap N i b y‖⁻¹ ^ N +
      f (cubedSpherePt (i, b, g)) *
        (‖cubeFaceMap N i b y‖⁻¹ ^ N - ‖cubedPoint i b g‖⁻¹ ^ N) := by ring
  have hjac_le1 : ‖cubeFaceMap N i b y‖⁻¹ ^ N ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _))
      (inv_le_one_of_one_le₀ (cubeFaceMap_norm_ge_one i b y))
  have hproj_dist : ‖(cubeFaceProj N i b y : EuclideanSpace ℝ (Fin N)) -
      (cubedSpherePt (i, b, g) : EuclideanSpace ℝ (Fin N))‖ ≤ Real.sqrt (N - 1) / s := by
    rw [cubeFaceProj_coe, cubedSpherePt_coe]
    exact (norm_inv_smul_sub_inv_smul_le (cubeFaceMap_norm_ge_one i b y)
      (cubedPoint_norm_ge_one i b g)).trans (norm_cubeFaceMap_sub_cubedPoint_le i b g hy)
  have hterm1 : |(f (cubeFaceProj N i b y) - f (cubedSpherePt (i, b, g))) *
      ‖cubeFaceMap N i b y‖⁻¹ ^ N| ≤ ((N : ℝ) * Real.sqrt (N - 1) / s) * L := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) N)]
    calc |f (cubeFaceProj N i b y) - f (cubedSpherePt (i, b, g))| *
            ‖cubeFaceMap N i b y‖⁻¹ ^ N
        ≤ (L * ‖(cubeFaceProj N i b y : EuclideanSpace ℝ (Fin N)) -
            (cubedSpherePt (i, b, g) : EuclideanSpace ℝ (Fin N))‖) * 1 :=
          mul_le_mul (hlip _ _) hjac_le1 (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) N)
            (mul_nonneg hL (norm_nonneg _))
      _ ≤ (L * (Real.sqrt (N - 1) / s)) * 1 := by gcongr
      _ = 1 * (Real.sqrt (N - 1) / s) * L := by ring
      _ ≤ (N : ℝ) * (Real.sqrt (N - 1) / s) * L := by gcongr
      _ = ((N : ℝ) * Real.sqrt (N - 1) / s) * L := by ring
  have hterm2 : |f (cubedSpherePt (i, b, g)) *
      (‖cubeFaceMap N i b y‖⁻¹ ^ N - ‖cubedPoint i b g‖⁻¹ ^ N)| ≤
      ((N : ℝ) * Real.sqrt (N - 1) / s) * sphereSupNorm f := by
    rw [abs_mul]
    have hf_le : |f (cubedSpherePt (i, b, g))| ≤ sphereSupNorm f :=
      abs_apply_le_sphereSupNorm_of_lipschitz hL hlip _
    calc |f (cubedSpherePt (i, b, g))| *
            |‖cubeFaceMap N i b y‖⁻¹ ^ N - ‖cubedPoint i b g‖⁻¹ ^ N|
        ≤ sphereSupNorm f * ((N : ℝ) * Real.sqrt (N - 1) / s) :=
          mul_le_mul hf_le (abs_inv_norm_pow_sub_le i b g hy) (abs_nonneg _)
            (sphereSupNorm_nonneg f)
      _ = ((N : ℝ) * Real.sqrt (N - 1) / s) * sphereSupNorm f := by ring
  calc |f (cubeFaceProj N i b y) * ‖cubeFaceMap N i b y‖⁻¹ ^ N -
          f (cubedSpherePt (i, b, g)) * ‖cubedPoint i b g‖⁻¹ ^ N|
      = |(f (cubeFaceProj N i b y) - f (cubedSpherePt (i, b, g))) *
          ‖cubeFaceMap N i b y‖⁻¹ ^ N +
        f (cubedSpherePt (i, b, g)) *
          (‖cubeFaceMap N i b y‖⁻¹ ^ N - ‖cubedPoint i b g‖⁻¹ ^ N)| := by rw [hsplit]
    _ ≤ |(f (cubeFaceProj N i b y) - f (cubedSpherePt (i, b, g))) *
          ‖cubeFaceMap N i b y‖⁻¹ ^ N| +
        |f (cubedSpherePt (i, b, g)) *
          (‖cubeFaceMap N i b y‖⁻¹ ^ N - ‖cubedPoint i b g‖⁻¹ ^ N)| := abs_add_le _ _
    _ ≤ ((N : ℝ) * Real.sqrt (N - 1) / s) * L +
        ((N : ℝ) * Real.sqrt (N - 1) / s) * sphereSupNorm f := add_le_add hterm1 hterm2
    _ = ((N : ℝ) * Real.sqrt (N - 1) / s) * (L + sphereSupNorm f) := by ring

/-- Subcube composite midpoint integration error bound. -/
theorem abs_setIntegral_cubeSubBox_sub_midpoint_le {N s : ℕ} [NeZero N] [NeZero s]
    (i : Fin N) (b : Bool) (g : Fin (N - 1) → Fin s)
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖) :
    |(∫ y in cubeSubBox (N := N) g,
        f (cubeFaceProj N i b y) * ‖cubeFaceMap N i b y‖⁻¹ ^ N) -
        f (cubedSpherePt (i, b, g)) * ‖cubedPoint i b g‖⁻¹ ^ N * ((2 : ℝ) / s) ^ (N - 1)| ≤
      ((N : ℝ) * Real.sqrt (N - 1) / s) * (L + sphereSupNorm f) * ((2 : ℝ) / s) ^ (N - 1) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hB_meas : MeasurableSet (cubeSubBox (N := N) g) := measurableSet_cubeSubBox g
  have hB_vol : volume.real (cubeSubBox (N := N) g) = ((2 : ℝ) / s) ^ (N - 1) := by
    rw [Measure.real, volume_cubeSubBox, ENNReal.toReal_ofReal (by positivity)]
  let φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ :=
    fun y ↦ f (cubeFaceProj N i b y) * ‖cubeFaceMap N i b y‖⁻¹ ^ N
  let c : ℝ := f (cubedSpherePt (i, b, g)) * ‖cubedPoint i b g‖⁻¹ ^ N
  let M : ℝ := ((N : ℝ) * Real.sqrt (N - 1) / s) * (L + sphereSupNorm f)
  have hM : 0 ≤ M := by
    have hsn := sphereSupNorm_nonneg f
    positivity
  have hφ_cont : Continuous φ := by
    have hf_cont : Continuous f := continuous_of_sphere_lipschitz hL hlip
    have hmap_cont : Continuous (cubeFaceMap N i b) := by
      have heq : cubeFaceMap N i b = fun y ↦
          (if b then (1 : ℝ) else -1) • EuclideanSpace.single i 1 + cubeFaceEmbedCLM N i y :=
        funext (cubeFaceMap_eq N i b)
      rw [heq]
      exact continuous_const.add (cubeFaceEmbedCLM N i).continuous
    exact (hf_cont.comp (cubeFaceProj_continuous N i b)).mul
      ((hmap_cont.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr (cubeFaceMap_ne_zero i b y)).pow N)
  have hB_fin :
      (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))) (cubeSubBox (N := N) g) < ∞ := by
    rw [volume_cubeSubBox]; exact ENNReal.ofReal_lt_top
  have hφ_int : IntegrableOn φ (cubeSubBox (N := N) g) volume := by
    refine IntegrableOn.of_bound hB_fin hφ_cont.aestronglyMeasurable (|c| + M) ?_
    filter_upwards [ae_restrict_mem hB_meas] with y hy
    rw [Real.norm_eq_abs]
    have hdiff : |φ y - c| ≤ M := abs_integrand_sub_midpoint_le i b g hL hlip hy
    have htri : |φ y| ≤ |φ y - c| + |c| := by
      calc |φ y| = |(φ y - c) + c| := by ring_nf
        _ ≤ |φ y - c| + |c| := abs_add_le _ _
    linarith
  have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (N - 1)) ↦ c)
      (cubeSubBox (N := N) g) volume :=
    integrableOn_const hB_fin.ne
  have hconst_eq : ∫ _ in cubeSubBox (N := N) g, c = c * ((2 : ℝ) / s) ^ (N - 1) := by
    rw [setIntegral_const, hB_vol, smul_eq_mul, mul_comm]
  change |(∫ y in cubeSubBox (N := N) g, φ y) - c * ((2 : ℝ) / s) ^ (N - 1)| ≤
    M * ((2 : ℝ) / s) ^ (N - 1)
  rw [← hconst_eq, ← integral_sub hφ_int hc_int, ← Real.norm_eq_abs]
  calc ‖∫ y in cubeSubBox (N := N) g, (φ y - c)‖
      ≤ ∫ y in cubeSubBox (N := N) g, ‖φ y - c‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in cubeSubBox (N := N) g, M := by
        refine setIntegral_mono_on (hφ_int.sub hc_int).norm (integrableOn_const hB_fin.ne)
          hB_meas fun y hy ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_integrand_sub_midpoint_le i b g hL hlip hy
    _ = M * ((2 : ℝ) / s) ^ (N - 1) := by
        rw [setIntegral_const, hB_vol, smul_eq_mul, mul_comm]

end MidpointBounds

/-! ### 3. Main Cubed Hypersphere Accuracy Theorem and Literal-Weight Erratum -/

section MainResults

/-- Bijection between `Fin (2 * N * s ^ (N - 1))` and the cubed hypersphere grid index set
`Fin N × Bool × (Fin (N - 1) → Fin s)`. -/
def cubedSphereEquiv (N s : ℕ) :
    Fin (2 * N * s ^ (N - 1)) ≃ Fin N × Bool × (Fin (N - 1) → Fin s) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    ring)).symm

/-- The cubed hypersphere quadrature with $s \ge 1$ subdivisions in dimension $N \ge 1$ is
$\frac{N^2 2^N \sqrt{N - 1}}{|S^{N-1}| s}$-accurate. -/
theorem isEpsilonAccurate_cubedSphere (N s : ℕ) [NeZero N] [NeZero s] :
    IsEpsilonAccurate
      (fun k : Fin (2 * N * s ^ (N - 1)) ↦ cubedSpherePt (cubedSphereEquiv N s k))
      (fun k : Fin (2 * N * s ^ (N - 1)) ↦ cubedSphereWeight (cubedSphereEquiv N s k))
      ((N : ℝ) ^ 2 * 2 ^ N * Real.sqrt (N - 1) /
        (TauCeti.roundSphereVolume (N - 1) * s)) := by
  refine ⟨fun k ↦ cubedSphereWeight_nonneg (cubedSphereEquiv N s k), fun L f hL hlip ↦ ?_⟩
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hvol_pos : 0 < TauCeti.roundSphereVolume (N - 1) := TauCeti.roundSphereVolume_pos (N - 1)
  have hf_cont : Continuous f := continuous_of_sphere_lipschitz hL hlip
  rw [Equiv.sum_comp (cubedSphereEquiv N s)
    (fun idx ↦ f (cubedSpherePt idx) * cubedSphereWeight idx)]
  rw [integral_uniformSphereMeasure_eq_sum_cubeSubBox (s := s) hf_cont]
  have hsum_eq : ∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
      f (cubedSpherePt idx) * cubedSphereWeight idx =
      (TauCeti.roundSphereVolume (N - 1))⁻¹ *
        ∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
          f (cubedSpherePt idx) * ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N *
            ((2 : ℝ) / s) ^ (N - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [cubedSphereWeight_def]
    ring
  rw [hsum_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos), ← Finset.sum_sub_distrib]
  let M : ℝ := ((N : ℝ) * Real.sqrt (N - 1) / s) * (L + sphereSupNorm f) * ((2 : ℝ) / s) ^ (N - 1)
  have hsum_le : |∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
      ((∫ y in cubeSubBox (N := N) idx.2.2,
          f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N) -
        f (cubedSpherePt idx) * ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N *
          ((2 : ℝ) / s) ^ (N - 1))| ≤
      (Fintype.card (Fin N × Bool × (Fin (N - 1) → Fin s)) : ℝ) * M := by
    calc |∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
            ((∫ y in cubeSubBox (N := N) idx.2.2,
                f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N) -
              f (cubedSpherePt idx) * ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N *
                ((2 : ℝ) / s) ^ (N - 1))|
        ≤ ∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
            |(∫ y in cubeSubBox (N := N) idx.2.2,
                f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N) -
              f (cubedSpherePt idx) * ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N *
                ((2 : ℝ) / s) ^ (N - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N × Bool × (Fin (N - 1) → Fin s), M :=
          Finset.sum_le_sum fun idx _ ↦
            abs_setIntegral_cubeSubBox_sub_midpoint_le idx.1 idx.2.1 idx.2.2 hL hlip
      _ = (Fintype.card (Fin N × Bool × (Fin (N - 1) → Fin s)) : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin N × Bool × (Fin (N - 1) → Fin s)) : ℝ) =
      (N : ℝ) * 2 * (s : ℝ) ^ (N - 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
  have hcancel : (s : ℝ) ^ (N - 1) * ((2 : ℝ) / s) ^ (N - 1) = (2 : ℝ) ^ (N - 1) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ N := by
    rw [← pow_succ', hN]
  calc (TauCeti.roundSphereVolume (N - 1))⁻¹ *
          |∑ idx : Fin N × Bool × (Fin (N - 1) → Fin s),
            ((∫ y in cubeSubBox (N := N) idx.2.2,
                f (cubeFaceProj N idx.1 idx.2.1 y) * ‖cubeFaceMap N idx.1 idx.2.1 y‖⁻¹ ^ N) -
              f (cubedSpherePt idx) * ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N *
                ((2 : ℝ) / s) ^ (N - 1))|
      ≤ (TauCeti.roundSphereVolume (N - 1))⁻¹ *
          ((Fintype.card (Fin N × Bool × (Fin (N - 1) → Fin s)) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hvol_pos.le)
    _ = ((N : ℝ) ^ 2 * 2 ^ N * Real.sqrt (N - 1) /
          (TauCeti.roundSphereVolume (N - 1) * s)) * (L + sphereSupNorm f) := by
        rw [hcard]
        dsimp only [M]
        calc (TauCeti.roundSphereVolume (N - 1))⁻¹ *
              ((N : ℝ) * 2 * (s : ℝ) ^ (N - 1) *
                (((N : ℝ) * Real.sqrt (N - 1) / s) * (L + sphereSupNorm f) *
                  ((2 : ℝ) / s) ^ (N - 1)))
            = (TauCeti.roundSphereVolume (N - 1))⁻¹ *
                ((N : ℝ) * ((N : ℝ) * Real.sqrt (N - 1) / s) *
                  ((2 : ℝ) * ((s : ℝ) ^ (N - 1) * ((2 : ℝ) / s) ^ (N - 1))) *
                  (L + sphereSupNorm f)) := by ring
          _ = (TauCeti.roundSphereVolume (N - 1))⁻¹ *
                ((N : ℝ) * ((N : ℝ) * Real.sqrt (N - 1) / s) *
                  ((2 : ℝ) ^ N) * (L + sphereSupNorm f)) := by rw [hcancel, hpow2]
          _ = ((N : ℝ) ^ 2 * 2 ^ N * Real.sqrt (N - 1) /
                (TauCeti.roundSphereVolume (N - 1) * s)) * (L + sphereSupNorm f) := by
              field_simp

/-- Erratum witness for Proposition 8.1: in dimension $N = 2$ with $s = 10$
subdivisions, the paper's literal weights $w_i = \|V_i\|_2^{-1} (2/s)^{N-1}$ sum to more than
$16/3$, refuting the claimed $\frac{N 2^N \sqrt{N - 1}}{s} = \frac{4}{5}$ accuracy on the
constant function $f \equiv 1$. -/
theorem exists_cubedHypersphere_literal_erratum :
    ¬ IsEpsilonAccurate
      (fun k : Fin (2 * 2 * 10 ^ (2 - 1)) ↦ cubedSpherePt (cubedSphereEquiv 2 10 k))
      (fun k : Fin (2 * 2 * 10 ^ (2 - 1)) ↦ cubedSphereWeightLiteral (cubedSphereEquiv 2 10 k))
      (((2 : ℝ) * 2 ^ 2 * Real.sqrt ((2 : ℕ) - 1)) / 10) := by
  intro hacc
  have hsum_le := hacc.sum_weights_le
  rw [Equiv.sum_comp (cubedSphereEquiv 2 10)
    (fun idx ↦ cubedSphereWeightLiteral (N := 2) (s := 10) idx)] at hsum_le
  have hrhs : 1 + ((2 : ℝ) * 2 ^ 2 * Real.sqrt ((2 : ℕ) - 1)) / 10 = 9 / 5 := by norm_num
  rw [hrhs] at hsum_le
  have hw_gt : ∀ idx : Fin 2 × Bool × (Fin (2 - 1) → Fin 10),
      (2 / 15 : ℝ) < cubedSphereWeightLiteral (N := 2) (s := 10) idx := by
    rintro ⟨i, b, g⟩
    have hnorm_sq : ‖cubedPoint i b g‖ ^ 2 ≤ 2 := by
      rw [cubedPoint_eq_cubeFaceMap, cubeFaceMap_norm_sq, EuclideanSpace.norm_sq_eq]
      have hsum1 : ∑ x : Fin (2 - 1), ‖(WithLp.toLp 2 (fun j ↦ cubedGridCoord 10 (g j))) x‖ ^ 2 ≤
          1 := by
        calc ∑ x : Fin (2 - 1), ‖(WithLp.toLp 2 (fun j ↦ cubedGridCoord 10 (g j))) x‖ ^ 2
            ≤ ∑ _ : Fin (2 - 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hcoord : |cubedGridCoord 10 (g x)| ≤ 1 := abs_cubedGridCoord_le_one (g x)
              rw [Real.norm_eq_abs]
              dsimp only
              exact pow_le_one₀ (abs_nonneg _) hcoord
          _ = 1 := by simp
      linarith
    have hnorm_pos : 0 < ‖cubedPoint i b g‖ := by linarith [cubedPoint_norm_ge_one i b g]
    have hnorm_lt : ‖cubedPoint i b g‖ < 3 / 2 := by nlinarith
    have hinv_gt : (2 / 3 : ℝ) < ‖cubedPoint i b g‖⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hnorm_pos]
      linarith
    rw [cubedSphereWeightLiteral_def]
    simp only [Nat.reduceSub, pow_one]
    linarith
  have hsum_ge : (16 / 3 : ℝ) ≤
      ∑ idx : Fin 2 × Bool × (Fin (2 - 1) → Fin 10),
        cubedSphereWeightLiteral (N := 2) (s := 10) idx := by
    have hle : ∑ _ : Fin 2 × Bool × (Fin (2 - 1) → Fin 10), (2 / 15 : ℝ) ≤
        ∑ idx : Fin 2 × Bool × (Fin (2 - 1) → Fin 10),
          cubedSphereWeightLiteral (N := 2) (s := 10) idx :=
      Finset.sum_le_sum fun idx _ ↦ (hw_gt idx).le
    have hconst : ∑ _ : Fin 2 × Bool × (Fin (2 - 1) → Fin 10), (2 / 15 : ℝ) = 16 / 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_fun, nsmul_eq_mul]
      norm_num
    linarith
  linarith

end MainResults

end Papers.arxiv_2308_01753

end
