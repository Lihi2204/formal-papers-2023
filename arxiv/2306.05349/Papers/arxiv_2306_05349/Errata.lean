module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae
   Yun, "Relativistic BGK model for gas mixtures", arXiv:2306.05349,
   https://arxiv.org/abs/2306.05349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2306_05349.NewtonianLimit

/-!
# Source Discrepancies and Repaired Counterparts for arXiv:2306.05349

This module formalizes concrete counterexamples on genuine carriers satisfying every standing
assumption, together with repaired statements proved under standard Lean axioms, for four
discrepancies in Hwang, Lee, and Yun (`arXiv:2306.05349`):

1. **Lorentz boost matrix `\eqref{Lorentz transform}` (`main.tex` lines 362–370, 377)**:
   `paperLorentzTransform` / `paperLorentzMatrix` omits `c⁻¹` in the spatial-time column and
   writes `(\widetilde{U}^0 - 1)` instead of `(\widetilde{U}^0 - c) / c` in the spatial block,
   failing Minkowski invariance whenever `c ≠ 1` and `|\widetilde{U}| ≠ 0`
   (`erratum_lorentzTransform_not_invariant`), whereas `restBoost` preserves `minkowskiInner`.
2. **Double-sum Kronecker factor `(2 - \delta_{ij})` (`main.tex` lines 469–470, 798)**:
   inserting `(2 - \delta_{ij})` in an unrestricted sum `\sum_{i,j=1}^N` double-counts off-diagonal
   terms whenever `N ≥ 2` (`erratum_doubleSum_factor_ne`), while the unrestricted sum with
   coefficient `1` gives the exact Minkowski square
   (`minkowskiInner_equilibriumMomentumSum_eq_doubleSum`).
3. **Newtonian-limit exponent remainder (`main.tex` lines 990–992)**:
   multiplying `O(\varepsilon^4)` by `m_i c^2 \widetilde{\beta} = \Theta(\varepsilon^{-2})` yields
   `O(\varepsilon^2)`, not `O(\varepsilon^4)` (`erratum_exponent_remainder_not_O_eps_pow_four`),
   with the general repaired `O(\varepsilon^2)` bound established in
   `juttnerExponentError_isBigO_eps_sq`.
4. **Spurious `m_i` in the denominator of `T^{nr}` (`main.tex` lines 1031, 1040)**:
   the extra factor `m_i` inside `\frac{3}{2}\sum_{i=1}^N \nu_i m_i n_i^{nr}` disagrees with the
   definition of `T^{nr}` and the limit of `(\varepsilon^2 c^2 \widetilde{\beta})^{-1}` whenever
   species masses are not identically `1` (`erratum_wrongEqTempNR_ne`).

## Source correspondence

Corresponds to `main.tex` lines 362–377, 469–471, 798, 990–992,
1031, and 1040.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2306_05349

/-! ### Shared Gaussian Witness Integrability Helpers -/

private lemma gaussian_integrable : Integrable (fun v : Mom ↦ Real.exp (-‖v‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_norm one_pos).const_mul (Real.exp 1)).mono'
    (by fun_prop : Continuous fun v : Mom ↦ Real.exp (-‖v‖ ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖v‖ - 1 / 2)])

private lemma gaussian_sq_integrable :
    Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_norm one_pos).const_mul (2 * Real.exp (1 / 2 : ℝ))).mono'
    ((continuous_norm.pow 2).mul
      (by fun_prop : Continuous fun v : Mom ↦ Real.exp (-‖v‖ ^ 2))).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hx : ‖v‖ ^ 2 * Real.exp (-(‖v‖ ^ 2 / 2)) ≤ 2 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (‖v‖ ^ 2 / 2)]
  calc ‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2)
      = (‖v‖ ^ 2 * Real.exp (-(‖v‖ ^ 2 / 2))) * Real.exp (-(‖v‖ ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (1 / 2 - ‖v‖) := mul_le_mul hx (Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg (‖v‖ - 1)])) (Real.exp_pos _).le zero_lt_two.le
    _ = 2 * Real.exp (1 / 2 : ℝ) * Real.exp (-1 * ‖v‖) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc]; ring_nf

private lemma gaussian_nonneg_ae :
    0 ≤ᵐ[volume] (fun v : Mom ↦ Real.exp (-‖v‖ ^ 2)) :=
  Eventually.of_forall fun _ ↦ (Real.exp_pos _).le

private lemma gaussian_ne_ae_zero :
    ¬ ((fun v : Mom ↦ Real.exp (-‖v‖ ^ 2)) =ᵐ[volume] 0) := by
  intro hzero
  rcases hzero.exists with ⟨v, hv⟩
  simp only [Pi.zero_apply] at hv
  linarith [Real.exp_pos (-‖v‖ ^ 2)]

private lemma integral_smul_eq_zero_of_even {g : Mom → ℝ} (hg : ∀ v : Mom, g (-v) = g v) :
    ∫ v : Mom, g v • v = 0 := by
  have hemb : MeasurableEmbedding (fun p : Mom ↦ -p) := (Homeomorph.neg Mom).measurableEmbedding
  have hmap : Measure.map (fun p : Mom ↦ -p) (volume : Measure Mom) = volume :=
    (LinearIsometryEquiv.neg ℝ (E := Mom)).measurePreserving.map_eq
  have hcomp : ∫ p : Mom, g (-p) • (-p) = ∫ p : Mom, g p • p := by
    conv_rhs => rw [← hmap]
    exact (hemb.integral_map (fun p : Mom ↦ g p • p)).symm
  have hneg : (fun p : Mom ↦ g (-p) • (-p)) = fun p : Mom ↦ -(g p • p) :=
    funext fun p ↦ by rw [hg p, smul_neg]
  rw [hneg, integral_neg] at hcomp
  let I : Mom := ∫ p : Mom, g p • p
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]; change I + I = 0
    calc I + I = -I + I := by rw [hcomp]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Discrepancy 1: Boost Matrix Formula -/

/-- Boost transformation as written in the paper, missing `c⁻¹` in the first column and
replacing `(U.1 - c) / c` by `U.1 - 1` in the spatial block. -/
def paperLorentzTransform (c : ℝ) (U v : Vec4) : Vec4 :=
  ((U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c,
    -v.1 • U.2 + v.2 + ((U.1 - 1) * ⟪U.2, v.2⟫_ℝ / ‖U.2‖ ^ 2) • U.2)

/-- Unfolding identity for `paperLorentzTransform`. -/
theorem paperLorentzTransform_def (c : ℝ) (U v : Vec4) :
    paperLorentzTransform c U v =
      ((U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c,
        -v.1 • U.2 + v.2 + ((U.1 - 1) * ⟪U.2, v.2⟫_ℝ / ‖U.2‖ ^ 2) • U.2) := rfl

/-- Time component of `paperLorentzTransform`. -/
@[simp] theorem paperLorentzTransform_fst (c : ℝ) (U v : Vec4) :
    (paperLorentzTransform c U v).1 = (U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c := rfl

/-- Spatial component of `paperLorentzTransform`. -/
@[simp] theorem paperLorentzTransform_snd (c : ℝ) (U v : Vec4) :
    (paperLorentzTransform c U v).2 =
      -v.1 • U.2 + v.2 + ((U.1 - 1) * ⟪U.2, v.2⟫_ℝ / ‖U.2‖ ^ 2) • U.2 := rfl

/-- The `4 × 4` boost matrix written in the paper. -/
def paperLorentzMatrix (c : ℝ) (U : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    Fin.cases (Fin.cases (c⁻¹ * U.1) (fun k ↦ -c⁻¹ * U.2 k) ν)
      (fun j ↦ Fin.cases (-U.2 j)
        (fun k ↦ (if j = k then (1 : ℝ) else 0) + (U.1 - 1) * (U.2 j * U.2 k) / ‖U.2‖ ^ 2)
        ν) μ

/-- Unfolding identity for `paperLorentzMatrix`. -/
theorem paperLorentzMatrix_def (c : ℝ) (U : Vec4) (μ ν : Fin 4) :
    paperLorentzMatrix c U μ ν =
      Fin.cases (Fin.cases (c⁻¹ * U.1) (fun k ↦ -c⁻¹ * U.2 k) ν)
        (fun j ↦ Fin.cases (-U.2 j)
          (fun k ↦ (if j = k then (1 : ℝ) else 0) + (U.1 - 1) * (U.2 j * U.2 k) / ‖U.2‖ ^ 2)
          ν) μ := rfl

/-- Coordinatewise agreement between `paperLorentzTransform` and `paperLorentzMatrix.mulVec`. -/
theorem vec4Coord_paperLorentzTransform_eq_mulVec (c : ℝ) (U v : Vec4) (μ : Fin 4) :
    vec4Coord (paperLorentzTransform c U v) μ =
      (paperLorentzMatrix c U).mulVec (vec4Coord v) μ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j ↦ ?_) μ
  · simp only [vec4Coord_zero, paperLorentzTransform_fst, paperLorentzMatrix_def,
      Fin.cases_zero, Fin.cases_succ, vec4Coord_succ, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [show (∑ i : Fin 3, -c⁻¹ * U.2 i * v.2 i) = -(c⁻¹ * ∑ x : Fin 3, v.2 x * U.2 x) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring]
    ring
  · simp only [vec4Coord_succ, paperLorentzTransform_snd, paperLorentzMatrix_def,
      Fin.cases_succ, Fin.cases_zero, vec4Coord_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum1 : ∑ x : Fin 3, ((if j = x then (1 : ℝ) else 0) +
        (U.1 - 1) * (U.2 j * U.2 x) / ‖U.2‖ ^ 2) * v.2 x =
        (∑ x : Fin 3, if j = x then v.2 x else 0) +
          ∑ x : Fin 3, ((U.1 - 1) * (U.2 j * U.2 x) / ‖U.2‖ ^ 2) * v.2 x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    have hsum2 : (U.1 - 1) * (∑ x : Fin 3, v.2 x * U.2 x) / ‖U.2‖ ^ 2 * U.2 j =
        ∑ x : Fin 3, ((U.1 - 1) * (U.2 j * U.2 x) / ‖U.2‖ ^ 2) * v.2 x := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum1
    rw [hsum1, ← hsum2]
    change -v.1 * U.2 j + v.2 j + _ = -U.2 j * v.1 + (v.2 j + _)
    ring

/-- Concrete counterexample showing that the paper's Lorentz boost matrix fails to preserve the
Minkowski inner product and the mass-shell norm `(c * m₀)^2`, whereas `restBoost` succeeds. -/
theorem erratum_lorentzTransform_not_invariant :
    let c : ℝ := 2
    let U : Vec4 := (Real.sqrt 13, EuclideanSpace.single 0 3)
    let m₀ : ℝ := 1
    let p : Vec4 := fourMomentum c m₀ 0
    0 < c ∧ 0 < m₀ ∧ 0 < U.1 ∧ minkowskiInner U U = c ^ 2 ∧ U.2 ≠ 0 ∧
      (minkowskiInner (paperLorentzTransform c U (1, 0)) (paperLorentzTransform c U (1, 0)) =
          -23 / 4 ∧
        minkowskiInner (paperLorentzTransform c U (1, 0)) (paperLorentzTransform c U (1, 0)) ≠
          minkowskiInner (1, 0) (1, 0)) ∧
      (minkowskiInner (paperLorentzTransform c U p) (paperLorentzTransform c U p) = -23 ∧
        minkowskiInner (paperLorentzTransform c U p) (paperLorentzTransform c U p) ≠
          (c * m₀) ^ 2) ∧
      (restBoost c U U = (c, 0) ∧
        minkowskiInner (restBoost c U p) (restBoost c U p) = (c * m₀) ^ 2) := by
  intro c U m₀ p
  have hc : 0 < c := by norm_num [c]
  have hm₀ : 0 < m₀ := by norm_num [m₀]
  have hU0 : 0 < U.1 := Real.sqrt_pos.mpr (by norm_num)
  have hU_inner : ⟪U.2, U.2⟫_ℝ = 9 := by
    dsimp [U]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp; norm_num
  have hU_sq : U.1 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hUU : minkowskiInner U U = c ^ 2 := by
    rw [minkowskiInner_def, hU_inner, ← sq, hU_sq]; norm_num [c]
  have hU_ne : U.2 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : Mom ↦ x 0) h
    simp [U] at h0
  have h10 : minkowskiInner (paperLorentzTransform c U (1, 0))
      (paperLorentzTransform c U (1, 0)) = -23 / 4 := by
    rw [minkowskiInner_def, paperLorentzTransform_fst, paperLorentzTransform_snd]
    simp only [inner_zero_right, zero_div, mul_zero, add_zero, zero_smul, neg_smul, one_smul,
      inner_neg_left, inner_neg_right, neg_neg, hU_inner]
    rw [show (U.1 * 1 - 0) / c * ((U.1 * 1 - 0) / c) = U.1 ^ 2 / c ^ 2 by ring, hU_sq]
    norm_num [c]
  have hp_fst : p.1 = 2 := by
    change (fourMomentum c m₀ 0).1 = 2
    rw [fourMomentum_fst, energy_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      c, m₀]
    rw [show ((2 : ℝ) * 1) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp_snd : p.2 = 0 := by
    change (fourMomentum c m₀ 0).2 = 0
    rw [fourMomentum_snd]
  have hp_lt : minkowskiInner (paperLorentzTransform c U p)
      (paperLorentzTransform c U p) = -23 := by
    rw [minkowskiInner_def, paperLorentzTransform_fst, paperLorentzTransform_snd, hp_fst, hp_snd]
    simp only [inner_zero_right, zero_div, mul_zero, add_zero, zero_smul, real_inner_smul_left,
      real_inner_smul_right, hU_inner]
    rw [show (U.1 * 2 - 0) / c * ((U.1 * 2 - 0) / c) = (2 / c) ^ 2 * U.1 ^ 2 by ring, hU_sq]
    norm_num [c]
  have hmink_10 : minkowskiInner (1, 0) (1, 0) = 1 := by simp [minkowskiInner_def]
  have hrest_U : restBoost c U U = (c, 0) := restBoost_self hc hU0 hUU
  have hrest_p : minkowskiInner (restBoost c U p) (restBoost c U p) = (c * m₀) ^ 2 := by
    rw [minkowskiInner_restBoost hc hU0 hUU]; exact minkowskiInner_fourMomentum_self c m₀ 0
  refine ⟨hc, hm₀, hU0, hUU, hU_ne, ⟨h10, ?_⟩, ⟨hp_lt, ?_⟩, hrest_U, hrest_p⟩
  · rw [h10, hmink_10]; norm_num
  · rw [hp_lt]; norm_num [c, m₀]

/-! ### Discrepancy 2: Double-Sum Factor `(2 - δ_{ij})` -/

/-- The paper's unrestricted double sum with the spurious factor `(2 - δ_{ij})` for the squared
Minkowski norm of the relaxation-weighted momentum sum. -/
def paperWrongDoubleSumNormSq {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    (2 - if i = j then (1 : ℝ) else 0) * ((m i / τ i) * (m j / τ j)) *
      eckartDensity c (m i) (f i) * eckartDensity c (m j) (f j) *
      minkowskiInner (eckartFourVelocity c (m i) (f i)) (eckartFourVelocity c (m j) (f j))

/-- Unfolding identity for `paperWrongDoubleSumNormSq`. -/
theorem paperWrongDoubleSumNormSq_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    paperWrongDoubleSumNormSq c m τ f =
      ∑ i : Fin N, ∑ j : Fin N,
        (2 - if i = j then (1 : ℝ) else 0) * ((m i / τ i) * (m j / τ j)) *
          eckartDensity c (m i) (f i) * eckartDensity c (m j) (f j) *
          minkowskiInner (eckartFourVelocity c (m i) (f i))
            (eckartFourVelocity c (m j) (f j)) := rfl

/-- The paper's unrestricted double sum with `(2 - δ_{ij})` without the velocity inner product. -/
def paperWrongWeightDoubleSum {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    (2 - if i = j then (1 : ℝ) else 0) * ((m i / τ i) * (m j / τ j)) *
      eckartDensity c (m i) (f i) * eckartDensity c (m j) (f j)

/-- Unfolding identity for `paperWrongWeightDoubleSum`. -/
theorem paperWrongWeightDoubleSum_def {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    paperWrongWeightDoubleSum c m τ f =
      ∑ i : Fin N, ∑ j : Fin N,
        (2 - if i = j then (1 : ℝ) else 0) * ((m i / τ i) * (m j / τ j)) *
          eckartDensity c (m i) (f i) * eckartDensity c (m j) (f j) := rfl

/-- Repaired double-sum identity for `minkowskiInner (equilibriumMomentumSum c m τ f)` with
coefficient `1` in the unrestricted sum over `(i, j)`. -/
theorem minkowskiInner_equilibriumMomentumSum_eq_doubleSum {N : ℕ} (c : ℝ) (m τ : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((m i / τ i) * (m j / τ j)) *
          eckartDensity c (m i) (f i) * eckartDensity c (m j) (f j) *
          minkowskiInner (eckartFourVelocity c (m i) (f i))
            (eckartFourVelocity c (m j) (f j)) := by
  rw [equilibriumMomentumSum_def, minkowskiInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [minkowskiInner_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [minkowskiInner_smul_left, minkowskiInner_smul_right]; ring

/-- Concrete two-species Gaussian mixture counterexample showing that the unrestricted double sum
with `(2 - δ_{ij})` strictly exceeds both the true Minkowski norm squared of
`equilibriumMomentumSum` and the squared sum of species weights. -/
theorem erratum_doubleSum_factor_ne :
    let m : Fin 2 → ℝ := ![1, 2]
    let τ : Fin 2 → ℝ := ![1, 3]
    let f : Fin 2 → Mom → ℝ := fun _ p ↦ Real.exp (-‖p‖ ^ 2)
    let c : ℝ := 2
    minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f) <
        paperWrongDoubleSumNormSq c m τ f ∧
      (∑ i : Fin 2, (m i / τ i) * eckartDensity c (m i) (f i)) ^ 2 <
        paperWrongWeightDoubleSum c m τ f := by
  intro m τ f c
  have hc : 0 < c := by norm_num [c]
  have hm : ∀ i, 0 < m i := Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩
  have hτ : ∀ i, 0 < τ i := Fin.forall_fin_two.mpr ⟨by norm_num [τ], by norm_num [τ]⟩
  have hf_int : ∀ i, Integrable (f i) := fun _ ↦ gaussian_integrable
  have hf_nn : ∀ i, 0 ≤ᵐ[volume] f i := fun _ ↦ gaussian_nonneg_ae
  have hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0) := fun _ ↦ gaussian_ne_ae_zero
  let w : Fin 2 → ℝ := fun i ↦ (m i / τ i) * eckartDensity c (m i) (f i)
  let U : Fin 2 → Vec4 := fun i ↦ eckartFourVelocity c (m i) (f i)
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦
    mul_pos (div_pos (hm i) (hτ i)) (eckartDensity_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i))
  have hU_ge : c ^ 2 ≤ minkowskiInner (U 0) (U 1) :=
    minkowskiInner_fourVelocity_ge hc
      (eckartFourVelocity_fst_pos hc (hm 0) (hf_int 0) (hf_nn 0) (hf_ne 0))
      (eckartFourVelocity_fst_pos hc (hm 1) (hf_int 1) (hf_nn 1) (hf_ne 1))
      (minkowskiInner_eckartFourVelocity_self hc (hm 0) (hf_int 0) (hf_nn 0) (hf_ne 0))
      (minkowskiInner_eckartFourVelocity_self hc (hm 1) (hf_int 1) (hf_nn 1) (hf_ne 1))
  have hU_pos : 0 < minkowskiInner (U 0) (U 1) := (sq_pos_of_pos hc).trans_le hU_ge
  have hdiff1 : paperWrongDoubleSumNormSq c m τ f -
      minkowskiInner (equilibriumMomentumSum c m τ f) (equilibriumMomentumSum c m τ f) =
      2 * w 0 * w 1 * minkowskiInner (U 0) (U 1) := by
    rw [paperWrongDoubleSumNormSq_def, minkowskiInner_equilibriumMomentumSum_eq_doubleSum]
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
    rw [minkowskiInner_comm (U 1) (U 0)]
    dsimp [w, U]; ring
  have hdiff2 : paperWrongWeightDoubleSum c m τ f -
      (∑ i : Fin 2, (m i / τ i) * eckartDensity c (m i) (f i)) ^ 2 = 2 * w 0 * w 1 := by
    rw [paperWrongWeightDoubleSum_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
    dsimp [w]; ring
  refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
  · rw [hdiff1]; exact mul_pos (mul_pos (mul_pos zero_lt_two (hw_pos 0)) (hw_pos 1)) hU_pos
  · rw [hdiff2]; exact mul_pos (mul_pos zero_lt_two (hw_pos 0)) (hw_pos 1)

/-! ### Discrepancy 3: Newtonian-Limit Exponent Remainder `O(ε²)` vs `O(ε⁴)` -/

/-- Difference between the dimensionless Jüttner exponent and its leading quadratic Maxwellian
exponent `-(ε² m_i c² β̃) ‖v - U^{nr}‖² / 2`. -/
def juttnerExponentError {N : ℕ} (ε c N_typ : ℝ) (m τ : Fin N → ℝ)
    (fbar : Fin N → Mom → ℝ) (i : Fin N) (v : Mom) : ℝ :=
  (-m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar *
      ((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
        ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1)) -
    (-(ε ^ 2 * m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
      ‖v - classicalEqVelNR (fun j ↦ 1 / τ j) m fbar‖ ^ 2 / 2)

/-- Unfolding identity for `juttnerExponentError`. -/
theorem juttnerExponentError_def {N : ℕ} (ε c N_typ : ℝ) (m τ : Fin N → ℝ)
    (fbar : Fin N → Mom → ℝ) (i : Fin N) (v : Mom) :
    juttnerExponentError ε c N_typ m τ fbar i v =
      (-m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar *
          ((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
            ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1)) -
        (-(ε ^ 2 * m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
          ‖v - classicalEqVelNR (fun j ↦ 1 / τ j) m fbar‖ ^ 2 / 2) := rfl

/-- Concrete single-species isotropic Gaussian counterexample showing that `juttnerExponentError`
has exact leading order `ε² / (8 * T^{nr})`, refuting `O(ε⁴)` and proving the `O(ε²)` bound. -/
theorem erratum_exponent_remainder_not_O_eps_pow_four :
    let c : ℝ := 1
    let N_typ : ℝ := 1
    let m : Fin 1 → ℝ := ![1]
    let τ : Fin 1 → ℝ := ![1]
    let fbar : Fin 1 → Mom → ℝ := fun _ v ↦ Real.exp (-‖v‖ ^ 2)
    let v₀ : Mom := EuclideanSpace.single 0 1
    Tendsto (fun ε : ℝ ↦ juttnerExponentError ε c N_typ m τ fbar 0 v₀ / ε ^ 2)
        (𝓝[>] 0) (𝓝 (1 / (8 * classicalEqTempNR (fun _ ↦ 1) m fbar))) ∧
      (¬ ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |juttnerExponentError ε c N_typ m τ fbar 0 v₀| ≤ C * ε ^ 4) ∧
      (∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |juttnerExponentError ε c N_typ m τ fbar 0 v₀| ≤ C * ε ^ 2) := by
  intro c N_typ m τ fbar v₀
  have hm : ∀ i : Fin 1, 0 < m i := fun i ↦ by rw [Fin.fin_one_eq_zero i]; norm_num [m]
  have hτ : ∀ i : Fin 1, 0 < τ i := fun i ↦ by rw [Fin.fin_one_eq_zero i]; norm_num [τ]
  have hf_int : ∀ i : Fin 1, Integrable (fbar i) := fun _ ↦ gaussian_integrable
  have hf_sq : ∀ i : Fin 1, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v) :=
    fun _ ↦ gaussian_sq_integrable
  have hf_nn : ∀ i : Fin 1, 0 ≤ᵐ[volume] fbar i := fun _ ↦ gaussian_nonneg_ae
  have hf_ne : ∀ i : Fin 1, ¬ (fbar i =ᵐ[volume] 0) := fun _ ↦ gaussian_ne_ae_zero
  have hν_eq : (fun j : Fin 1 ↦ 1 / τ j) = fun _ ↦ (1 : ℝ) :=
    funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; norm_num [τ]
  have hn₀ : 0 < ∫ v : Mom, Real.exp (-‖v‖ ^ 2) :=
    integral_pos_of_nonneg_ae_ne_zero gaussian_integrable gaussian_nonneg_ae gaussian_ne_ae_zero
  have hU_eq : ∀ ε : ℝ, dimlessU ε m τ fbar = (1, 0) := fun ε ↦ by
    have hodd : ∫ v : Mom, (fbar 0 v / dimlessGamma ε v) • v = 0 :=
      integral_smul_eq_zero_of_even fun v ↦ by
        simp [fbar, dimlessGamma_def, norm_neg]
    have hmτ : m 0 / τ 0 = 1 := by simp [m, τ]
    have hS : dimlessMomentumSum ε m τ fbar = (∫ v : Mom, Real.exp (-‖v‖ ^ 2), 0) := by
      rw [dimlessMomentumSum_def, Fin.sum_univ_one]
      simp only [Fin.isValue, hodd, smul_zero, fbar, hmτ, one_smul]
    rw [dimlessU_def, hS, minkowskiInner_def, inner_zero_right, sub_zero, ← sq,
      Real.sqrt_sq hn₀.le]
    refine Prod.ext ?_ (by simp)
    change (∫ v : Mom, Real.exp (-‖v‖ ^ 2))⁻¹ * (∫ v : Mom, Real.exp (-‖v‖ ^ 2)) = 1
    exact inv_mul_cancel₀ hn₀.ne'
  have hU_nr : classicalEqVelNR (fun j ↦ 1 / τ j) m fbar = 0 := by
    have hodd : ∫ v : Mom, fbar 0 v • v = 0 :=
      integral_smul_eq_zero_of_even fun v ↦ by simp [fbar, norm_neg]
    rw [classicalEqVelNR_def, Fin.sum_univ_one, Fin.sum_univ_one, classicalBulkVelNR_def, hodd]
    simp
  have hv₀_norm_sq : ‖v₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [v₀]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hT_pos : 0 < classicalEqTempNR (fun _ ↦ 1) m fbar :=
    classicalEqTempNR_pos (fun _ ↦ one_pos) hm hf_int hf_sq hf_nn hf_ne
  have hbeta_inv : Tendsto (fun ε : ℝ ↦ (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹)
      (𝓝[>] 0) (𝓝 (classicalEqTempNR (fun _ ↦ 1) m fbar)) := by
    simpa only [← hν_eq] using tendsto_scaled_dimlessBeta_inv one_pos one_pos one_pos hm hτ
      (fun _ ↦ rfl) hf_int hf_sq hf_nn hf_ne
  have hbeta_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * dimlessBeta ε c N_typ m τ fbar)
      (𝓝[>] 0) (𝓝 (classicalEqTempNR (fun _ ↦ 1) m fbar)⁻¹) := by
    have hinv := hbeta_inv.inv₀ hT_pos.ne'
    simpa [c] using hinv
  have hγ_lim : Tendsto (fun ε : ℝ ↦ 2 * (dimlessGamma ε v₀ + 1) ^ 2) (𝓝[>] 0) (𝓝 8) := by
    have hγc : ContinuousAt (fun ε : ℝ ↦ dimlessGamma ε v₀) 0 := by
      simp only [dimlessGamma_def]; fun_prop
    have hc0 : ContinuousAt (fun ε : ℝ ↦ 2 * (dimlessGamma ε v₀ + 1) ^ 2) 0 :=
      continuousAt_const.mul ((hγc.add continuousAt_const).pow 2)
    convert hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 2
    simp [dimlessGamma_def]; norm_num
  let L : ℝ := 1 / (8 * classicalEqTempNR (fun _ ↦ 1) m fbar)
  have hL_pos : 0 < L := by positivity
  have hlim : Tendsto (fun ε : ℝ ↦ juttnerExponentError ε c N_typ m τ fbar 0 v₀ / ε ^ 2)
      (𝓝[>] 0) (𝓝 L) := by
    have hdiv := hbeta_lim.div hγ_lim (by norm_num)
    rw [show (classicalEqTempNR (fun _ ↦ 1) m fbar)⁻¹ / 8 = L by dsimp [L]; ring] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hγ_ge : 1 ≤ dimlessGamma ε v₀ := dimlessGamma_ge_one ε v₀
    have hγ_sq : dimlessGamma ε v₀ ^ 2 - 1 = ε ^ 2 := by
      rw [dimlessGamma_sq ε v₀, hv₀_norm_sq]; ring
    have hm0 : m 0 = 1 := by simp [m]
    have hγ1 : dimlessGamma ε v₀ + 1 ≠ 0 := by linarith
    have hgm1 : dimlessGamma ε v₀ - 1 = ε ^ 2 / (dimlessGamma ε v₀ + 1) := by
      field_simp [hγ1]; linarith [hγ_sq]
    have hid : -(dimlessGamma ε v₀ - 1) - (-(ε ^ 2) / 2) =
        ε ^ 2 * (ε ^ 2 / (2 * (dimlessGamma ε v₀ + 1) ^ 2)) := by
      rw [hgm1]
      calc -(ε ^ 2 / (dimlessGamma ε v₀ + 1)) - (-(ε ^ 2) / 2)
          = ε ^ 2 * (dimlessGamma ε v₀ - 1) / (2 * (dimlessGamma ε v₀ + 1)) := by
            field_simp [hγ1]; ring
        _ = ε ^ 2 * (ε ^ 2 / (2 * (dimlessGamma ε v₀ + 1) ^ 2)) := by
            rw [hgm1]; field_simp [hγ1]
    dsimp only [Pi.div_apply]
    rw [juttnerExponentError_def, hU_eq ε, hU_nr, sub_zero, hv₀_norm_sq, hm0]
    simp only [c, one_pow, mul_one, neg_mul, one_mul, inner_zero_left]
    rw [show -(dimlessBeta ε 1 N_typ m τ fbar * (dimlessGamma ε v₀ - ε * 0 - 1)) -
        -(ε ^ 2 * dimlessBeta ε 1 N_typ m τ fbar) / 2 =
        dimlessBeta ε 1 N_typ m τ fbar * (-(dimlessGamma ε v₀ - 1) - (-(ε ^ 2) / 2)) by ring,
      hid]
    field_simp [(sq_pos_of_pos hε).ne', hγ1]
  have hnot : ¬ ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |juttnerExponentError ε c N_typ m τ fbar 0 v₀| ≤ C * ε ^ 4 := by
    rintro ⟨C, hC⟩
    have hCε_lim : Tendsto (fun ε : ℝ ↦ C * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0 : ℝ))).pow 2 |>.const_mul C).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev := ((hlim.eventually (Ioi_mem_nhds (half_lt_self hL_pos))).and hC).and
      ((hCε_lim.eventually (Iio_mem_nhds (half_pos hL_pos))).and self_mem_nhdsWithin)
    rcases hev.exists with ⟨ε, ⟨hgt, hle⟩, hClt, hε : 0 < ε⟩
    have hle2 : juttnerExponentError ε c N_typ m τ fbar 0 v₀ / ε ^ 2 ≤ C * ε ^ 2 := by
      have h1 : |juttnerExponentError ε c N_typ m τ fbar 0 v₀ / ε ^ 2| ≤ C * ε ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hε), div_le_iff₀ (sq_pos_of_pos hε)]
        simpa [pow_succ, pow_two, mul_assoc] using hle
      exact (le_abs_self _).trans h1
    linarith
  have hbigO : ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |juttnerExponentError ε c N_typ m τ fbar 0 v₀| ≤ C * ε ^ 2 := by
    refine ⟨L + 1, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually (Iio_mem_nhds (by linarith : L < L + 1)),
      hlim.eventually (Ioi_mem_nhds (by linarith : -(L + 1) < L))] with ε (hε : 0 < ε) hhi hlo
    rw [← div_le_iff₀ (sq_pos_of_pos hε), ← abs_of_pos (sq_pos_of_pos hε), ← abs_div]
    exact abs_le.mpr ⟨hlo.le, hhi.le⟩
  exact ⟨hlim, hnot, hbigO⟩

private lemma dimlessGamma_taylor_bound (ε : ℝ) (v : Mom) :
    |dimlessGamma ε v - (1 + ε ^ 2 * ‖v‖ ^ 2 / 2)| ≤ ε ^ 4 * ‖v‖ ^ 4 / 8 := by
  let γ := dimlessGamma ε v
  have hγ_ge : 1 ≤ γ := dimlessGamma_ge_one ε v
  have hden_pos : 0 < 1 + ε ^ 2 * ‖v‖ ^ 2 / 2 + γ := by positivity
  have hden_ge : 2 ≤ 1 + ε ^ 2 * ‖v‖ ^ 2 / 2 + γ := by linarith [sq_nonneg (ε * ‖v‖)]
  have hsq : γ ^ 2 = 1 + ε ^ 2 * ‖v‖ ^ 2 := dimlessGamma_sq ε v
  have heq : γ - (1 + ε ^ 2 * ‖v‖ ^ 2 / 2) =
      -(ε ^ 4 * ‖v‖ ^ 4 / (4 * (1 + ε ^ 2 * ‖v‖ ^ 2 / 2 + γ))) := by
    field_simp [hden_pos.ne']; linarith [hsq]
  change |γ - (1 + ε ^ 2 * ‖v‖ ^ 2 / 2)| ≤ _
  rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

private lemma dimlessMomentumSum_vec_sub_bound {N : ℕ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hm : ∀ j, 0 < m j) (hτ : ∀ j, 0 < τ j)
    (hf_int : ∀ j, Integrable (fbar j))
    (hf_sq : ∀ j, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar j v))
    (hf_cube : ∀ j, Integrable (fun v : Mom ↦ ‖v‖ ^ 3 * fbar j v))
    (hf_nn : ∀ j, 0 ≤ᵐ[volume] fbar j) (ε : ℝ) :
    ‖(∑ j : Fin N, (m j / τ j) • ∫ w : Mom, (fbar j w / dimlessGamma ε w) • w) -
        (∑ j : Fin N, (m j / τ j) • ∫ w : Mom, fbar j w • w)‖ ≤
      (1 / 2 * ∑ j : Fin N, (m j / τ j) * ∫ w : Mom, ‖w‖ ^ 3 * fbar j w) * ε ^ 2 := by
  have hdiff : (∑ j : Fin N, (m j / τ j) • ∫ w : Mom, (fbar j w / dimlessGamma ε w) • w) -
      (∑ j : Fin N, (m j / τ j) • ∫ w : Mom, fbar j w • w) =
      ∑ j : Fin N, (m j / τ j) •
        ∫ w : Mom, ((dimlessGamma ε w)⁻¹ - 1) • (fbar j w • w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub]
    congr 1
    have hi1 : Integrable (fun w : Mom ↦ (fbar j w / dimlessGamma ε w) • w) := by
      refine (integrable_smul_of_sq (hf_int j) (hf_sq j)).norm.mono' ?_ ?_
      · exact ((hf_int j).aestronglyMeasurable.mul
          (continuousOn_inv₀.comp_continuous (continuous_dimlessGamma ε)
            fun w ↦ (dimlessGamma_pos ε w).ne').aestronglyMeasurable).smul
          aestronglyMeasurable_id
      · refine Eventually.of_forall fun w ↦ ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (dimlessGamma_pos ε w)]
        exact mul_le_mul_of_nonneg_right
          (div_le_self (abs_nonneg _) (dimlessGamma_ge_one ε w)) (norm_nonneg _)
    rw [← integral_sub hi1 (integrable_smul_of_sq (hf_int j) (hf_sq j))]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, smul_smul, ← sub_smul]; congr 1; ring
  rw [hdiff]
  calc ‖∑ j : Fin N, (m j / τ j) •
          ∫ w : Mom, ((dimlessGamma ε w)⁻¹ - 1) • (fbar j w • w)‖
      ≤ ∑ j : Fin N, ‖(m j / τ j) •
          ∫ w : Mom, ((dimlessGamma ε w)⁻¹ - 1) • (fbar j w • w)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin N, (m j / τ j) * (ε ^ 2 / 2 * ∫ w : Mom, ‖w‖ ^ 3 * fbar j w) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (div_pos (hm j) (hτ j)).le]
        refine mul_le_mul_of_nonneg_left ?_ (div_pos (hm j) (hτ j)).le
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hf_cube j).const_mul _) ?_
        filter_upwards [hf_nn j] with w hw
        have hbd := dimlessGamma_sub_one_bound ε w
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          show |(dimlessGamma ε w)⁻¹ - 1| = 1 - (dimlessGamma ε w)⁻¹ by
            rw [abs_sub_comm, abs_of_nonneg hbd.1],
          abs_of_nonneg hw, mul_comm (fbar j w) ‖w‖]
        calc (1 - (dimlessGamma ε w)⁻¹) * (‖w‖ * fbar j w)
            ≤ (ε ^ 2 * ‖w‖ ^ 2 / 2) * (‖w‖ * fbar j w) :=
              mul_le_mul_of_nonneg_right hbd.2 (mul_nonneg (norm_nonneg w) hw)
          _ = ε ^ 2 / 2 * (‖w‖ ^ 3 * fbar j w) := by ring
    _ = (1 / 2 * ∑ j : Fin N, (m j / τ j) * ∫ w : Mom, ‖w‖ ^ 3 * fbar j w) * ε ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dimlessMomentumSum_sqrt_bound {M₀ C_V ε : ℝ} {V₀ Vε : Mom}
    (hM₀ : 0 < M₀) (hC_V : 0 ≤ C_V) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε_BV : ε * (‖V₀‖ + C_V) ≤ M₀ / 2) (hV_bd : ‖Vε - V₀‖ ≤ C_V * ε ^ 2) :
    let B_V := ‖V₀‖ + C_V
    let R := Real.sqrt (M₀ ^ 2 - ε ^ 2 * ‖Vε‖ ^ 2)
    let C_R := C_V * (‖V₀‖ + B_V) / (2 * M₀) + B_V ^ 4 / (2 * M₀ ^ 3)
    M₀ / 2 ≤ R ∧ |R - M₀| ≤ B_V ^ 2 / M₀ * ε ^ 2 ∧
      |(R - M₀) + ε ^ 2 * ‖V₀‖ ^ 2 / (2 * M₀)| ≤ C_R * ε ^ 4 := by
  intro B_V R C_R
  have hV_norm : ‖Vε‖ ≤ B_V := by
    have h1 : ‖Vε‖ ≤ ‖V₀‖ + C_V * ε ^ 2 := by
      calc ‖Vε‖ = ‖V₀ + (Vε - V₀)‖ := by congr 1; abel
        _ ≤ ‖V₀‖ + ‖Vε - V₀‖ := norm_add_le _ _
        _ ≤ ‖V₀‖ + C_V * ε ^ 2 := by linarith
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsq_le : ε ^ 2 * ‖Vε‖ ^ 2 ≤ (M₀ / 2) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hε.le (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left hV_norm hε.le).trans hε_BV) 2
  have hM₀_sq : (M₀ / 2) ^ 2 ≤ M₀ ^ 2 - ε ^ 2 * ‖Vε‖ ^ 2 := by
    linarith [show (M₀ / 2) ^ 2 = M₀ ^ 2 / 4 by ring, sq_pos_of_pos hM₀]
  have hR_ge : M₀ / 2 ≤ R := Real.le_sqrt_of_sq_le hM₀_sq
  have hsq : R ^ 2 = M₀ ^ 2 - ε ^ 2 * ‖Vε‖ ^ 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg (M₀ / 2)])
  have hRM0 : R + M₀ ≠ 0 := by linarith
  have hsub : R - M₀ = -(ε ^ 2 * ‖Vε‖ ^ 2) / (R + M₀) := by
    field_simp [hRM0]; linarith [hsq]
  have hR_sub_bd : |R - M₀| ≤ B_V ^ 2 / M₀ * ε ^ 2 := by
    rw [hsub, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    calc ε ^ 2 * ‖Vε‖ ^ 2 / (R + M₀)
        ≤ ε ^ 2 * B_V ^ 2 / M₀ :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hV_norm 2) (sq_nonneg ε)) hM₀ (by linarith)
      _ = B_V ^ 2 / M₀ * ε ^ 2 := by ring
  have hid : (R - M₀) + ε ^ 2 * ‖V₀‖ ^ 2 / (2 * M₀) =
      ε ^ 2 * ((‖V₀‖ ^ 2 - ‖Vε‖ ^ 2) / (2 * M₀) +
        ‖Vε‖ ^ 2 * (R - M₀) / (2 * M₀ * (R + M₀))) := by
    have h1 : ε ^ 2 * ‖V₀‖ ^ 2 / (2 * M₀) - ε ^ 2 * ‖Vε‖ ^ 2 / (R + M₀) =
        ε ^ 2 * ((‖V₀‖ ^ 2 - ‖Vε‖ ^ 2) / (2 * M₀) +
          ‖Vε‖ ^ 2 * (R - M₀) / (2 * M₀ * (R + M₀))) := by
      field_simp [hRM0, hM₀.ne']; ring
    conv_lhs => rw [hsub, neg_div, add_comm, ← sub_eq_add_neg, h1]
  have hnorm_diff : |‖V₀‖ ^ 2 - ‖Vε‖ ^ 2| ≤ C_V * (‖V₀‖ + B_V) * ε ^ 2 := by
    rw [show ‖V₀‖ ^ 2 - ‖Vε‖ ^ 2 = (‖V₀‖ - ‖Vε‖) * (‖V₀‖ + ‖Vε‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖V₀‖ - ‖Vε‖| ≤ C_V * ε ^ 2 :=
      (abs_norm_sub_norm_le V₀ Vε).trans (by simpa [norm_sub_rev] using hV_bd)
    calc |‖V₀‖ - ‖Vε‖| * (‖V₀‖ + ‖Vε‖)
        ≤ (C_V * ε ^ 2) * (‖V₀‖ + B_V) :=
          mul_le_mul h1 (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hC_V (sq_nonneg ε))
      _ = C_V * (‖V₀‖ + B_V) * ε ^ 2 := by ring
  have hR_exp_bd : |(R - M₀) + ε ^ 2 * ‖V₀‖ ^ 2 / (2 * M₀)| ≤ C_R * ε ^ 4 := by
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc ε ^ 2 * |(‖V₀‖ ^ 2 - ‖Vε‖ ^ 2) / (2 * M₀) +
            ‖Vε‖ ^ 2 * (R - M₀) / (2 * M₀ * (R + M₀))|
        ≤ ε ^ 2 * (|(‖V₀‖ ^ 2 - ‖Vε‖ ^ 2) / (2 * M₀)| +
            |‖Vε‖ ^ 2 * (R - M₀) / (2 * M₀ * (R + M₀))|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg ε)
      _ ≤ ε ^ 2 * (C_V * (‖V₀‖ + B_V) * ε ^ 2 / (2 * M₀) +
            B_V ^ 2 * (B_V ^ 2 / M₀ * ε ^ 2) / (2 * M₀ * M₀)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg ε)
          · rw [abs_div, abs_of_pos (mul_pos zero_lt_two hM₀)]
            exact div_le_div_of_nonneg_right hnorm_diff (by positivity)
          · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
              abs_of_pos (mul_pos (mul_pos zero_lt_two hM₀) (by linarith : 0 < R + M₀))]
            refine div_le_div₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
              hV_norm 2) hR_sub_bd (abs_nonneg _) (by positivity)) (by positivity) (by nlinarith)
      _ = C_R * ε ^ 4 := by dsimp [C_R]; ring
  exact ⟨hR_ge, hR_sub_bd, hR_exp_bd⟩

/-- General repaired quadratic remainder bound
`|juttnerExponentError ε c N_typ m τ fbar i v| ≤ C ε²` as `ε → 0⁺` for arbitrary multi-species
mixtures with finite third moments. -/
theorem juttnerExponentError_isBigO_eps_sq {N : ℕ} [NeZero N] {c N_typ : ℝ}
    {m τ : Fin N → ℝ} {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ j, 0 < m j) (hτ : ∀ j, 0 < τ j) (hf_int : ∀ j, Integrable (fbar j))
    (hf_sq : ∀ j, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar j v))
    (hf_cube : ∀ j, Integrable (fun v : Mom ↦ ‖v‖ ^ 3 * fbar j v))
    (hf_nn : ∀ j, 0 ≤ᵐ[volume] fbar j) (hf_ne : ∀ j, ¬ (fbar j =ᵐ[volume] 0))
    (i : Fin N) (v : Mom) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |juttnerExponentError ε c N_typ m τ fbar i v| ≤ C * ε ^ 2 := by
  let M₀ : ℝ := ∑ j : Fin N, (m j / τ j) * classicalDensityNR (fbar j)
  let V₀ : Mom := ∑ j : Fin N, (m j / τ j) • ∫ w : Mom, fbar j w • w
  let V : ℝ → Mom := fun ε ↦
    ∑ j : Fin N, (m j / τ j) • ∫ w : Mom, (fbar j w / dimlessGamma ε w) • w
  let R : ℝ → ℝ := fun ε ↦
    Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar))
  let U_nr : Mom := classicalEqVelNR (fun j ↦ 1 / τ j) m fbar
  have hM₀ : 0 < M₀ := Finset.sum_pos (fun j _ ↦ mul_pos (div_pos (hm j) (hτ j))
    (classicalDensityNR_pos (hf_int j) (hf_nn j) (hf_ne j))) Finset.univ_nonempty
  have hV₀_eq : V₀ = M₀ • U_nr := by
    dsimp [U_nr]
    rw [classicalEqVelNR_def]
    have hsum_eq : (∑ j : Fin N, 1 / τ j * m j * classicalDensityNR (fbar j)) = M₀ :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp [V₀]
    simp_rw [← classicalDensityNR_smul_classicalBulkVelNR (hf_int _) (hf_nn _) (hf_ne _), smul_smul,
      show ∀ j : Fin N, m j / τ j * classicalDensityNR (fbar j) =
        1 / τ j * m j * classicalDensityNR (fbar j) from fun _ ↦ by ring]
    rw [hsum_eq, mul_inv_cancel₀ hM₀.ne', one_smul]
  let C_V : ℝ := 1 / 2 * ∑ j : Fin N, (m j / τ j) * ∫ w : Mom, ‖w‖ ^ 3 * fbar j w
  have hC_V_nn : 0 ≤ C_V := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (div_pos (hm j) (hτ j)).le (integral_nonneg_of_ae
      ((hf_nn j).mono fun w hw ↦ mul_nonneg (pow_nonneg (norm_nonneg w) 3) hw)))
  have hV_bd : ∀ ε : ℝ, ‖V ε - V₀‖ ≤ C_V * ε ^ 2 :=
    dimlessMomentumSum_vec_sub_bound hm hτ hf_int hf_sq hf_cube hf_nn
  have hS_eq : ∀ ε : ℝ, minkowskiInner (dimlessMomentumSum ε m τ fbar)
      (dimlessMomentumSum ε m τ fbar) = M₀ ^ 2 - ε ^ 2 * ‖V ε‖ ^ 2 := fun ε ↦ by
    have hfst : (dimlessMomentumSum ε m τ fbar).1 = M₀ := by
      simp [dimlessMomentumSum_def, Prod.fst_sum, M₀, classicalDensityNR_def]
    have hsnd : (dimlessMomentumSum ε m τ fbar).2 = ε • V ε := by
      rw [dimlessMomentumSum_def, Prod.snd_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (m j / τ j) • (ε • _) = ε • ((m j / τ j) • _); rw [smul_comm]
    rw [minkowskiInner_def, hfst, hsnd, real_inner_self_eq_norm_sq, ← sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  let B_V : ℝ := ‖V₀‖ + C_V
  have hB_V_nn : 0 ≤ B_V := add_nonneg (norm_nonneg _) hC_V_nn
  let δ : ℝ := min 1 (M₀ / (2 * (B_V + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hM₀ (by positivity))
  let C_R : ℝ := C_V * (‖V₀‖ + B_V) / (2 * M₀) + B_V ^ 4 / (2 * M₀ ^ 3)
  let C_U : ℝ := (M₀ * ‖v‖ ^ 4 / 8 + C_V * ‖v‖ + C_R + B_V ^ 2 / M₀ * (‖v - U_nr‖ ^ 2 / 2)) /
    (M₀ / 2)
  have hC_U_nn : 0 ≤ C_U := by positivity
  have hT_pos : 0 < classicalEqTempNR (fun j ↦ 1 / τ j) m fbar :=
    classicalEqTempNR_pos (fun j ↦ one_div_pos.mpr (hτ j)) hm hf_int hf_sq hf_nn hf_ne
  have hbeta_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)
      (𝓝[>] 0) (𝓝 (classicalEqTempNR (fun j ↦ 1 / τ j) m fbar)⁻¹) :=
    ((tendsto_scaled_dimlessBeta_inv hc hN one_pos hm hτ (fun _ ↦ rfl) hf_int hf_sq hf_nn
      hf_ne).inv₀ hT_pos.ne').congr fun ε ↦ inv_inv _
  let C_β : ℝ := m i * ((classicalEqTempNR (fun j ↦ 1 / τ j) m fbar)⁻¹ + 1)
  have hC_β_pos : 0 < C_β := mul_pos (hm i) (by positivity)
  refine ⟨C_β * C_U + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ_pos,
    hbeta_lim.eventually (Iio_mem_nhds (by linarith :
      (classicalEqTempNR (fun j ↦ 1 / τ j) m fbar)⁻¹ <
        (classicalEqTempNR (fun j ↦ 1 / τ j) m fbar)⁻¹ + 1))]
    with ε (hε : 0 < ε) ⟨_, hεδ⟩ hβ_hi
  have hε1 : ε ≤ 1 := (hεδ.trans_le (min_le_left _ _)).le
  have hε_BV : ε * B_V ≤ M₀ / 2 := by
    have hle1 : ε ≤ M₀ / (2 * (B_V + 1)) := (hεδ.trans_le (min_le_right _ _)).le
    have hle2 : ε * (B_V + 1) ≤ M₀ / 2 := by
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B_V + 1)), mul_comm (2 : ℝ),
        ← mul_assoc, ← le_div_iff₀ zero_lt_two] at hle1
    nlinarith [hε.le]
  have hR_bds := dimlessMomentumSum_sqrt_bound hM₀ hC_V_nn hε hε1 hε_BV (hV_bd ε)
  rw [← hS_eq ε] at hR_bds
  obtain ⟨hR_ge, hR_sub_bd, hR_exp_bd⟩ := hR_bds
  have hR_pos : 0 < R ε := lt_of_lt_of_le (half_pos hM₀) hR_ge
  have hγ_bd := dimlessGamma_taylor_bound ε v
  have hU_fst : (dimlessU ε m τ fbar).1 = M₀ / R ε := by
    rw [dimlessU_def, Prod.smul_fst, smul_eq_mul]
    have hfst : (dimlessMomentumSum ε m τ fbar).1 = M₀ := by
      simp [dimlessMomentumSum_def, Prod.fst_sum, M₀, classicalDensityNR_def]
    rw [hfst]; dsimp [R]; ring
  have hU_inner : ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ = ε * ⟪V ε, v⟫_ℝ / R ε := by
    rw [dimlessU_def, Prod.smul_snd, real_inner_smul_left]
    have hsnd : (dimlessMomentumSum ε m τ fbar).2 = ε • V ε := by
      rw [dimlessMomentumSum_def, Prod.snd_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (m j / τ j) • (ε • _) = ε • ((m j / τ j) • _); rw [smul_comm]
    rw [hsnd, real_inner_smul_left]; dsimp [R]; ring
  have hquad_alg : M₀ * (ε ^ 2 * ‖v‖ ^ 2 / 2) - ε ^ 2 * ⟪V₀, v⟫_ℝ +
      ε ^ 2 * ‖V₀‖ ^ 2 / (2 * M₀) - M₀ * (ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) = 0 := by
    rw [hV₀_eq, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hM₀.le, mul_pow,
      norm_sub_sq_real, real_inner_comm v U_nr]
    field_simp [hM₀.ne']; ring
  have hnum_lhs : R ε * (((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
      ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) - ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) =
      M₀ * dimlessGamma ε v - ε ^ 2 * ⟪V ε, v⟫_ℝ - R ε -
        R ε * (ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) := by
    rw [hU_fst, hU_inner]; field_simp [hR_pos.ne']
  have hnum_eq : R ε * (((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
      ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) - ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) =
      M₀ * (dimlessGamma ε v - (1 + ε ^ 2 * ‖v‖ ^ 2 / 2)) -
        ε ^ 2 * ⟪V ε - V₀, v⟫_ℝ - ((R ε - M₀) + ε ^ 2 * ‖V₀‖ ^ 2 / (2 * M₀)) -
        (R ε - M₀) * (ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) := by
    rw [hnum_lhs, inner_sub_left]; linear_combination hquad_alg
  have hnum_bd : R ε * |((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
      ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) - ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2| ≤
      (M₀ / 2 * C_U) * ε ^ 4 := by
    rw [← abs_of_pos hR_pos, ← abs_mul, hnum_eq]
    have h1 : |M₀ * (dimlessGamma ε v - (1 + ε ^ 2 * ‖v‖ ^ 2 / 2))| ≤
        M₀ * (ε ^ 4 * ‖v‖ ^ 4 / 8) := by
      rw [abs_mul, abs_of_pos hM₀]
      exact mul_le_mul_of_nonneg_left hγ_bd hM₀.le
    have h2 : |ε ^ 2 * ⟪V ε - V₀, v⟫_ℝ| ≤ C_V * ‖v‖ * ε ^ 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      calc ε ^ 2 * |⟪V ε - V₀, v⟫_ℝ|
          ≤ ε ^ 2 * (‖V ε - V₀‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg ε)
        _ ≤ ε ^ 2 * (C_V * ε ^ 2 * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hV_bd ε) (norm_nonneg v)) (sq_nonneg ε)
        _ = C_V * ‖v‖ * ε ^ 4 := by ring
    have h3 : |(R ε - M₀) * (ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2)| ≤
        B_V ^ 2 / M₀ * (‖v - U_nr‖ ^ 2 / 2) * ε ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2)]
      calc |R ε - M₀| * (ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2)
          ≤ (B_V ^ 2 / M₀ * ε ^ 2) * (ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hR_sub_bd (by positivity)
        _ = B_V ^ 2 / M₀ * (‖v - U_nr‖ ^ 2 / 2) * ε ^ 4 := by ring
    have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) hR_exp_bd)) h3)
    refine htri.trans_eq ?_
    dsimp [C_U, C_R, B_V]; field_simp [hM₀.ne']
  have hU_exp_bd : |((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
      ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) - ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2| ≤ C_U * ε ^ 4 := by
    have hdiv := (le_div_iff₀' hR_pos).mpr hnum_bd
    exact hdiv.trans (div_le_of_le_mul₀ hR_pos.le (by positivity) (by
      calc M₀ / 2 * C_U * ε ^ 4 = C_U * ε ^ 4 * (M₀ / 2) := by ring
        _ ≤ C_U * ε ^ 4 * R ε := mul_le_mul_of_nonneg_left hR_ge (by positivity)))
  have hβ_pos : 0 < dimlessBeta ε c N_typ m τ fbar :=
    dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  have herr_eq : juttnerExponentError ε c N_typ m τ fbar i v =
      -(m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
        (((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
          ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) - ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2) := by
    rw [juttnerExponentError_def]; dsimp [U_nr]; ring
  rw [herr_eq, abs_mul, abs_neg,
    abs_of_pos (mul_pos (mul_pos (hm i) (sq_pos_of_pos hc)) hβ_pos)]
  have hβ_mul : m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar ≤ C_β * (ε ^ 2)⁻¹ := by
    have hle : (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) * ε ^ 2 ≤ C_β := by
      calc (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) * ε ^ 2
          = m i * (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) := by ring
        _ ≤ C_β := mul_le_mul_of_nonneg_left hβ_hi.le (hm i).le
    rw [← le_div_iff₀ (sq_pos_of_pos hε)] at hle
    exact hle.trans_eq (div_eq_mul_inv _ _)
  calc (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
        |((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
          ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) - ε ^ 2 * ‖v - U_nr‖ ^ 2 / 2|
      ≤ (C_β * (ε ^ 2)⁻¹) * (C_U * ε ^ 4) :=
        mul_le_mul hβ_mul hU_exp_bd (abs_nonneg _) (by positivity)
    _ = (C_β * C_U) * ε ^ 2 := by field_simp [(sq_pos_of_pos hε).ne']
    _ ≤ (C_β * C_U + 1) * ε ^ 2 := by nlinarith [sq_nonneg ε]

/-! ### Discrepancy 4: Spurious Mass Factor `m_i` in Denominator of `T^{nr}` -/

/-- The paper's misstated equilibrium temperature formula containing an extra factor `m_i` in
the denominator. -/
def paperWrongEqTempNR {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ) : ℝ :=
  (∑ i : Fin N, ν i * (1 / 2 * m i * classicalDensityNR (f i) *
      (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
        3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i))) /
    (3 / 2 * ∑ i : Fin N, ν i * m i * classicalDensityNR (f i))

/-- Unfolding identity for `paperWrongEqTempNR`. -/
theorem paperWrongEqTempNR_def {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    paperWrongEqTempNR ν m f =
      (∑ i : Fin N, ν i * (1 / 2 * m i * classicalDensityNR (f i) *
          (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
            3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i))) /
        (3 / 2 * ∑ i : Fin N, ν i * m i * classicalDensityNR (f i)) := rfl

/-- Single-species Gaussian counterexample (`m = ![2]`) showing that `paperWrongEqTempNR` equals
half of the true classical equilibrium temperature `classicalEqTempNR` and therefore cannot be the
limit of `(ε² c² dimlessBeta)⁻¹` as `ε → 0⁺`. -/
theorem erratum_wrongEqTempNR_ne :
    let ν : Fin 1 → ℝ := ![1]
    let m : Fin 1 → ℝ := ![2]
    let c : ℝ := 1
    let N_typ : ℝ := 1
    let τ : Fin 1 → ℝ := ![1]
    let fbar : Fin 1 → Mom → ℝ := fun _ v ↦ Real.exp (-‖v‖ ^ 2)
    (paperWrongEqTempNR ν m fbar = 1 / 2 * classicalEqTempNR ν m fbar ∧
      paperWrongEqTempNR ν m fbar ≠ classicalEqTempNR ν m fbar) ∧
      ¬ Tendsto (fun ε : ℝ ↦ (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹)
        (𝓝[>] 0) (𝓝 (paperWrongEqTempNR ν m fbar)) := by
  intro ν m c N_typ τ fbar
  have hc : 0 < c := by norm_num [c]
  have hN : 0 < N_typ := by norm_num [N_typ]
  have hm : ∀ i : Fin 1, 0 < m i := fun i ↦ by rw [Fin.fin_one_eq_zero i]; norm_num [m]
  have hτ : ∀ i : Fin 1, 0 < τ i := fun i ↦ by rw [Fin.fin_one_eq_zero i]; norm_num [τ]
  have hν : ∀ i : Fin 1, ν i = 1 / τ i := fun i ↦ by
    rw [Fin.fin_one_eq_zero i]; norm_num [ν, τ]
  have hf_int : ∀ i : Fin 1, Integrable (fbar i) := fun _ ↦ gaussian_integrable
  have hf_sq : ∀ i : Fin 1, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v) :=
    fun _ ↦ gaussian_sq_integrable
  have hf_nn : ∀ i : Fin 1, 0 ≤ᵐ[volume] fbar i := fun _ ↦ gaussian_nonneg_ae
  have hf_ne : ∀ i : Fin 1, ¬ (fbar i =ᵐ[volume] 0) := fun _ ↦ gaussian_ne_ae_zero
  have hn0 : 0 < classicalDensityNR (fbar 0) :=
    classicalDensityNR_pos (hf_int 0) (hf_nn 0) (hf_ne 0)
  have hT_pos : 0 < classicalEqTempNR ν m fbar :=
    classicalEqTempNR_pos (fun i ↦ by rw [hν i]; exact one_div_pos.mpr (hτ i))
      hm hf_int hf_sq hf_nn hf_ne
  have hhalf : paperWrongEqTempNR ν m fbar = 1 / 2 * classicalEqTempNR ν m fbar := by
    rw [paperWrongEqTempNR_def, classicalEqTempNR_def]
    simp only [Fin.sum_univ_one]
    have hν0 : ν 0 = 1 := by simp [ν]
    have hm0 : m 0 = 2 := by simp [m]
    rw [hν0, hm0]
    field_simp [hn0.ne']
  have hne : paperWrongEqTempNR ν m fbar ≠ classicalEqTempNR ν m fbar := by
    rw [hhalf]; linarith
  have htrue : Tendsto (fun ε : ℝ ↦ (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹)
      (𝓝[>] 0) (𝓝 (classicalEqTempNR ν m fbar)) :=
    tendsto_scaled_dimlessBeta_inv hc hN one_pos hm hτ hν hf_int hf_sq hf_nn hf_ne
  refine ⟨⟨hhalf, hne⟩, fun hwrong ↦ hne (tendsto_nhds_unique hwrong htrue)⟩

end Papers.arxiv_2306_05349
