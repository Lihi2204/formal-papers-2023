module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, Alvise Sommariva, Marco Vianello,
   "A note on polynomial-free unisolvence of polyharmonic splines at random points",
   arXiv:2312.13710, https://arxiv.org/abs/2312.13710. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2312_13710.Kernel

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Examples, Base-Case Nonsingularity, and Counterexamples for Polyharmonic Splines

This module provides concrete witnesses, base-case invertibility results, and counterexamples
accompanying the polyharmonic spline interpolation analysis:

1. **Sphere counterexample**: For thin-plate splines, placing $n - 1$ distinct centers on the
   unit sphere centered at $x_0 = 0$ produces a null row in the interpolation matrix, yielding
   singularity for every $n \ge 2$ and $d \ge 2$ (`tps_sphere_interpolationMatrix_singular`,
   `tpsSphereCenters`, `tpsSphereCenters_injective`, `tps_sphere_witness_singular`).
2. **Euclidean distance matrix base cases**: For $\nu = 1$, the distance matrix
   $[\|x_i - x_j\|_2]_{i,j}$ is nonsingular for all distinct configurations of $n = 2$ or $n = 3$
   points in any dimension $d$ (`radialPower_one_interpolationMatrix_two_isUnit`,
   `radialPower_one_interpolationMatrix_three_isUnit`).
3. **Intended-domain non-vacuity and base-case observations**:
   * Joint satisfaction of all standing hypotheses on the open unit disk `unitBall2` with uniform
     density `unitBallDensity2` and i.i.d. product law `unitBallSampleMeasure`
     (`unitBallSample_satisfies_hypotheses`).
   * Singularity for $n = 1$ (`interpolationMatrix_one_singular`,
     `not_ae_isUnit_interpolationMatrix_one`), where $V_1 = [0]$.
   * Thin-plate spline vanishing at unit distance (`tps_two_distinct_singular_unit_dist`) and
     strictly negative off-diagonal entries and determinant inside a ball of radius $1 / 2$
     (`tps_three_ball_neg_entries`).
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2312_13710

private theorem det_fin_three_zero_diag (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : A 0 0 = 0) (h1 : A 1 1 = 0) (h2 : A 2 2 = 0) :
    A.det = A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 := by
  rw [Matrix.det_fin_three, h0, h1, h2]
  ring

/-! ### Sphere Counterexample for Thin-Plate Splines -/

/-- If a center $x_0 = 0$ is surrounded by $n - 1$ centers on the unit sphere $\|x_i\|_2 = 1$,
the thin-plate spline interpolation matrix has a zero row and is therefore singular. -/
theorem tps_sphere_interpolationMatrix_singular {k d n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx0 : x ⟨0, by omega⟩ = 0)
    (hxsph : ∀ i : Fin n, i.1 ≠ 0 → ‖x i‖ = 1) :
    ¬ IsUnit (interpolationMatrix (PolyharmonicSpline.tps k hk) x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  let i₀ : Fin n := ⟨0, by omega⟩
  refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
  rw [interpolationMatrix_apply, PolyharmonicSpline.eval_tps, hx0, zero_sub, norm_neg]
  by_cases hj : j.1 = 0
  · have hj_eq : j = i₀ := Fin.ext hj
    rw [hj_eq, hx0, norm_zero, RadialBasis.tpsKernel_zero hk]
  · rw [hxsph j hj, RadialBasis.tpsKernel_one]

/-- Explicit configuration of $n$ pairwise distinct points in $\mathbb{R}^d$ ($d \ge 2$) consisting
of the origin $x_0 = 0$ together with $n - 1$ rational points on the unit circle in the first two
coordinates. -/
noncomputable def tpsSphereCenters (d n : ℕ) (hd : 2 ≤ d) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦
    if i.1 = 0 then 0
    else
      WithLp.toLp 2 fun m : Fin d ↦
        if m = ⟨0, by omega⟩ then (1 - (i.1 : ℝ) ^ 2) / (1 + (i.1 : ℝ) ^ 2)
        else if m = ⟨1, by omega⟩ then (2 * (i.1 : ℝ)) / (1 + (i.1 : ℝ) ^ 2)
        else 0

/-- The first point `tpsSphereCenters d n hd 0` is the origin. -/
theorem tpsSphereCenters_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    tpsSphereCenters d n hd ⟨0, by omega⟩ = 0 := by
  simp [tpsSphereCenters]

/-- Every nonzero-indexed point `tpsSphereCenters d n hd i` ($i \ge 1$) lies on the unit sphere. -/
theorem tpsSphereCenters_norm_eq_one {d n : ℕ} (hd : 2 ≤ d) (i : Fin n) (hi : i.1 ≠ 0) :
    ‖tpsSphereCenters d n hd i‖ = 1 := by
  have hsq : ‖tpsSphereCenters d n hd i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    let m₀ : Fin d := ⟨0, by omega⟩
    let m₁ : Fin d := ⟨1, by omega⟩
    have hm10 : m₁ ≠ m₀ := fun h ↦ absurd (Fin.ext_iff.mp h) (by decide : (1 : ℕ) ≠ 0)
    have hm1_mem : m₁ ∈ Finset.univ.erase m₀ :=
      Finset.mem_erase.mpr ⟨hm10, Finset.mem_univ m₁⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀),
      ← Finset.add_sum_erase (Finset.univ.erase m₀) _ hm1_mem]
    have hrest : ∑ m ∈ (Finset.univ.erase m₀).erase m₁,
        (tpsSphereCenters d n hd i m) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : m ≠ m₁ := (Finset.mem_erase.mp hm).1
      have hm0 : m ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [tpsSphereCenters, hi, hm0, hm1, m₀, m₁]
    rw [hrest, add_zero]
    have h0 : tpsSphereCenters d n hd i m₀ = (1 - (i.1 : ℝ) ^ 2) / (1 + (i.1 : ℝ) ^ 2) := by
      simp [tpsSphereCenters, hi, m₀]
    have h1 : tpsSphereCenters d n hd i m₁ = (2 * (i.1 : ℝ)) / (1 + (i.1 : ℝ) ^ 2) := by
      simp [tpsSphereCenters, hi, hm10, m₀, m₁]
    rw [h0, h1]
    have hden : (1 : ℝ) + (i.1 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  nlinarith [norm_nonneg (tpsSphereCenters d n hd i)]

/-- The centers `tpsSphereCenters d n hd` are pairwise distinct. -/
theorem tpsSphereCenters_injective (d n : ℕ) (hd : 2 ≤ d) :
    Function.Injective (tpsSphereCenters d n hd) := by
  intro i j hij
  let m₀ : Fin d := ⟨0, by omega⟩
  let m₁ : Fin d := ⟨1, by omega⟩
  have hm10 : m₁ ≠ m₀ := fun h ↦ absurd (Fin.ext_iff.mp h) (by decide : (1 : ℕ) ≠ 0)
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · exact Fin.ext (by omega)
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v m₁) hij
    simp only [tpsSphereCenters, hi, ↓reduceIte, PiLp.zero_apply, hj, PiLp.toLp_apply,
      hm10, m₀, m₁] at hcoord
    have hj_pos : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hpos : (0 : ℝ) < (2 * (j.1 : ℝ)) / (1 + (j.1 : ℝ) ^ 2) := by positivity
    linarith
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v m₁) hij
    simp only [tpsSphereCenters, hi, ↓reduceIte, PiLp.toLp_apply, hm10, hj, PiLp.zero_apply,
      m₀, m₁] at hcoord
    have hi_pos : (0 : ℝ) < (i.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    have hpos : (0 : ℝ) < (2 * (i.1 : ℝ)) / (1 + (i.1 : ℝ) ^ 2) := by positivity
    linarith
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v m₀) hij
    simp only [tpsSphereCenters, hi, ↓reduceIte, PiLp.toLp_apply, hj, m₀] at hcoord
    have hdi : (1 : ℝ) + (i.1 : ℝ) ^ 2 ≠ 0 := by positivity
    have hdj : (1 : ℝ) + (j.1 : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hdi hdj] at hcoord
    have hsq : ((i.1 : ℝ)) ^ 2 = ((j.1 : ℝ)) ^ 2 := by linarith
    have hij_real : (i.1 : ℝ) = (j.1 : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) j.1]
    exact Fin.ext (Nat.cast_injective hij_real)

/-- Concrete witness showing that `tpsSphereCenters d n hd` yields a singular thin-plate spline
interpolation matrix for all $k \ge 1$, $d \ge 2$, and $n \ge 2$. -/
theorem tps_sphere_witness_singular {k d n : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ¬ IsUnit (interpolationMatrix (PolyharmonicSpline.tps k hk) (tpsSphereCenters d n hd)) :=
  tps_sphere_interpolationMatrix_singular hk hn (tpsSphereCenters d n hd)
    (tpsSphereCenters_zero hd (by omega)) (tpsSphereCenters_norm_eq_one hd)

/-! ### Base Cases for Radial Power $\nu = 1$ -/

/-- For $\nu = 1$, the $2 \times 2$ Euclidean distance matrix at two distinct points is
invertible. -/
theorem radialPower_one_interpolationMatrix_two_isUnit {d : ℕ}
    (x : Fin 2 → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x) :
    IsUnit (RadialBasis.radialMatrix (RadialBasis.radialPowerKernel 1) x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [RadialBasis.radialMatrix_apply, sub_self, norm_zero,
    RadialBasis.radialPowerKernel_zero one_ne_zero, mul_zero, zero_sub, neg_ne_zero]
  simp only [RadialBasis.radialPowerKernel_def, Real.rpow_one, norm_sub_rev]
  have hne : x 0 ≠ x 1 := hx.ne (by decide)
  have hnorm : ‖x 0 - x 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact mul_ne_zero hnorm hnorm

/-- For $\nu = 1$, the $3 \times 3$ Euclidean distance matrix at three distinct points is
invertible. -/
theorem radialPower_one_interpolationMatrix_three_isUnit {d : ℕ}
    (x : Fin 3 → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x) :
    IsUnit (RadialBasis.radialMatrix (RadialBasis.radialPowerKernel 1) x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  let M := RadialBasis.radialMatrix (RadialBasis.radialPowerKernel 1) x
  have hdiag : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
    dsimp only [M]
    rw [RadialBasis.radialMatrix_diag, RadialBasis.radialPowerKernel_zero one_ne_zero]
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 < M i j := fun i j hij ↦ by
    dsimp only [M]
    rw [RadialBasis.radialMatrix_apply, RadialBasis.radialPowerKernel_def, Real.rpow_one]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))
  have hdet : M.det = M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 :=
    det_fin_three_zero_diag M (hdiag 0) (hdiag 1) (hdiag 2)
  have h01 : 0 < M 0 1 := hoff 0 1 (by decide)
  have h12 : 0 < M 1 2 := hoff 1 2 (by decide)
  have h20 : 0 < M 2 0 := hoff 2 0 (by decide)
  have h02 : 0 < M 0 2 := hoff 0 2 (by decide)
  have h10 : 0 < M 1 0 := hoff 1 0 (by decide)
  have h21 : 0 < M 2 1 := hoff 2 1 (by decide)
  linarith [mul_pos (mul_pos h01 h12) h20, mul_pos (mul_pos h02 h10) h21]

/-! ### Joint Intended-Domain Witness and Base-Case Observations -/

/-- Open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def unitBall2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

/-- Constant probability density $\sigma(x) = \mathrm{vol}(B(0, 1))^{-1}$ on `unitBall2`. -/
noncomputable def unitBallDensity2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ (MeasureTheory.volume.real unitBall2)⁻¹

/-- Infinite product probability measure of i.i.d. uniform draws on `unitBall2`. -/
noncomputable def unitBallSampleMeasure :
    MeasureTheory.Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
  MeasureTheory.Measure.infinitePi
    (fun _ ↦ (MeasureTheory.volume.restrict unitBall2).withDensity
      (fun x ↦ ENNReal.ofReal (unitBallDensity2 x)))

/-- Coordinate projection $X_i(\omega) = \omega_i$ on the sequence space
$(\mathbb{R}^2)^{\mathbb{N}}$. -/
def unitBallSample (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ω i

private theorem unitBall2_volume_real :
    MeasureTheory.volume.real unitBall2 = Real.pi := by
  have hvol : MeasureTheory.volume unitBall2 = ENNReal.ofReal Real.pi := by
    simp [unitBall2]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Joint verification that `unitBall2`, `unitBallDensity2`, `unitBallSampleMeasure`, and
`unitBallSample` satisfy all domain, density, integrability, independence, and identical
distribution hypotheses. -/
theorem unitBallSample_satisfies_hypotheses :
    IsOpen unitBall2 ∧
      IsPreconnected unitBall2 ∧
      (∀ x ∈ unitBall2, 0 ≤ unitBallDensity2 x) ∧
      MeasureTheory.IntegrableOn unitBallDensity2 unitBall2 ∧
      (∫ x in unitBall2, unitBallDensity2 x = 1) ∧
      MeasureTheory.IsProbabilityMeasure unitBallSampleMeasure ∧
      ProbabilityTheory.iIndepFun unitBallSample unitBallSampleMeasure ∧
      (∀ i, ProbabilityTheory.HasLaw (unitBallSample i)
        ((MeasureTheory.volume.restrict unitBall2).withDensity
          (fun x ↦ ENNReal.ofReal (unitBallDensity2 x)))
        unitBallSampleMeasure) := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
    (MeasureTheory.volume.restrict unitBall2).withDensity
      (fun x ↦ ENNReal.ofReal (unitBallDensity2 x))
  have hμ : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.restrict_univ]
    dsimp only [unitBallDensity2]
    rw [MeasureTheory.setLIntegral_const]
    have hvol : MeasureTheory.volume unitBall2 = ENNReal.ofReal Real.pi := by
      simp [unitBall2]
    rw [hvol, unitBall2_volume_real,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le),
      inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected,
    fun _ _ ↦ inv_nonneg.2 ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · exact MeasureTheory.integrableOn_const (hs := ne_of_lt MeasureTheory.measure_ball_lt_top)
  · dsimp only [unitBallDensity2]
    rw [MeasureTheory.setIntegral_const, unitBall2_volume_real, smul_eq_mul,
      mul_inv_cancel₀ Real.pi_ne_zero]
  · change MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.infinitePi (fun _ ↦ μ))
    infer_instance
  · exact ProbabilityTheory.iIndepFun_infinitePi
      (X := fun (_ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x) (fun _ ↦ measurable_id)
  · intro i
    exact {
      aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := MeasureTheory.Measure.infinitePi_map_eval (fun _ ↦ μ) i
    }

/-- For $n = 1$, every $1 \times 1$ polyharmonic spline interpolation matrix is $[0]$, hence
singular. -/
theorem interpolationMatrix_one_singular (φ : PolyharmonicSpline) {d : ℕ}
    (x : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    ¬ IsUnit (interpolationMatrix φ x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_one,
    interpolationMatrix_diag]

/-- Consequently, almost sure nonsingularity fails at $n = 1$ on `unitBallSampleMeasure`. -/
theorem not_ae_isUnit_interpolationMatrix_one (φ : PolyharmonicSpline) :
    ¬ (∀ᵐ ω ∂unitBallSampleMeasure,
      IsUnit (interpolationMatrix φ (fun _ : Fin 1 ↦ unitBallSample 0 ω))) := by
  have hprob : MeasureTheory.IsProbabilityMeasure unitBallSampleMeasure :=
    unitBallSample_satisfies_hypotheses.2.2.2.2.2.1
  intro hae
  obtain ⟨ω, hω⟩ := hae.exists
  exact interpolationMatrix_one_singular φ (fun _ : Fin 1 ↦ unitBallSample 0 ω) hω

/-- Two distinct centers at unit distance in $\mathbb{R}^2$ yield a singular $2 \times 2$
thin-plate spline interpolation matrix because $\phi_1(1) = 0$. -/
theorem tps_two_distinct_singular_unit_dist :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      Function.Injective x ∧
        ¬ IsUnit (interpolationMatrix (PolyharmonicSpline.tps 1 le_rfl) x) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, !₂[1, 0]]
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [x] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [x] at h0
    · rfl
  · refine tps_sphere_interpolationMatrix_singular le_rfl le_rfl x rfl fun i hi ↦ ?_
    fin_cases i
    · contradiction
    · rw [EuclideanSpace.norm_eq]
      norm_num [x]

/-- Three distinct centers inside the ball $B(0, 1/2) \subset \mathbb{R}^2$ have pairwise
distances in $(0, 1)$, so all off-diagonal entries and the determinant of the $3 \times 3$
thin-plate spline interpolation matrix are strictly negative. -/
theorem tps_three_ball_neg_entries :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) ∧
      Function.Injective x ∧
      (∀ i j, i ≠ j → interpolationMatrix (PolyharmonicSpline.tps 1 le_rfl) x i j < 0) ∧
      (interpolationMatrix (PolyharmonicSpline.tps 1 le_rfl) x).det < 0 := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, !₂[1 / 8, 0], !₂[1 / 4, 0]]
  have hball : ∀ i, x i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    intro i
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    fin_cases i <;> (dsimp [x]; rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hinj : Function.Injective x := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [x] at h0)
  let M := interpolationMatrix (PolyharmonicSpline.tps 1 le_rfl) x
  have hoff : ∀ i j, i ≠ j → M i j < 0 := by
    intro i j hij
    dsimp only [M]
    rw [interpolationMatrix_apply, PolyharmonicSpline.eval_tps]
    refine RadialBasis.tpsKernel_neg (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij))) ?_
    have hi : ‖x i‖ < 1 / 2 := mem_ball_zero_iff.mp (hball i)
    have hj : ‖x j‖ < 1 / 2 := mem_ball_zero_iff.mp (hball j)
    linarith [norm_sub_le (x i) (x j)]
  refine ⟨x, hball, hinj, hoff, ?_⟩
  have hdet : M.det = M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 :=
    det_fin_three_zero_diag M
      (interpolationMatrix_diag _ x 0)
      (interpolationMatrix_diag _ x 1)
      (interpolationMatrix_diag _ x 2)
  have h01 : M 0 1 < 0 := hoff 0 1 (by decide)
  have h12 : M 1 2 < 0 := hoff 1 2 (by decide)
  have h20 : M 2 0 < 0 := hoff 2 0 (by decide)
  have h02 : M 0 2 < 0 := hoff 0 2 (by decide)
  have h10 : M 1 0 < 0 := hoff 1 0 (by decide)
  have h21 : M 2 1 < 0 := hoff 2 1 (by decide)
  have hp1 : M 0 1 * M 1 2 * M 2 0 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h01 h12) h20
  have hp2 : M 0 2 * M 1 0 * M 2 1 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h02 h10) h21
  linarith

end Papers.arxiv_2312_13710
