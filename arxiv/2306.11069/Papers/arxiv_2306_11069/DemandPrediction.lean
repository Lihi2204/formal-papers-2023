module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Tiu, Shankar Ramharack, Patrick
   Hosein, "On the Optimal Placement of Electric Vehicle Charging Stations", arXiv:2306.11069,
   https://arxiv.org/abs/2306.11069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11069.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# EV Demand Prediction Model: WNA Smoothing, MSE, and Cubic Regression

Formalization of the Weighted Neighborhood Averaging (WNA) spatial demand smoothing model,
limiting regimes ($\kappa = 0$ and $\kappa \to \infty$), convexity and linearity properties,
demand-mismatch vs. Mean Square Error (MSE) bounds, and existence of least-squares cubic
polynomial regression fits in `arXiv:2306.11069`.

## Main declarations
- `wnaDemand_zero_eq_avg`: at $\kappa = 0$, `wnaDemand` equals the arithmetic mean over `J`.
- `tendsto_wnaDemand_atTop_self`, `tendsto_wnaDemand_atTop_euclid`: exact point recovery
  $\tilde{D}_k \to D_k$ as $\kappa \to \infty$ on abstract metric and planar Euclidean networks.
- `wnaDemand_const`, `wnaDemand_add`, `wnaDemand_smul`, `wnaDemand_mono`: linearity, constant
  preservation, and monotonicity of the WNA operator in the demand vector.
- `le_wnaDemand_of_forall_le`, `wnaDemand_le_of_forall_le`, `wnaDemand_eq_self_of_singleton`,
  `wnaWeight_le_self`, `wnaDemand_self_weight_dominance`: convex-combination bounds and self-weight
  dominance.
- `demandMismatch_sq_le_card_mul_mse`, `demandMismatch_le_card_mul_sqrt_mse`: Cauchy–Schwarz
  inequalities relating $L^1$ demand mismatch cost $C_{\mathrm{dm}}$ and $\mathrm{MSE}$.
- `cubicRegressionError`, `cubicRegressionError_def`, `cubicRegressionError_nonneg`,
  `cubicRegressionError_eq_card_mul_mse`, `exists_cubicPoly_leastSquares`: least-squares residual
  functional and existence of an optimal degree-$\le 3$ regression polynomial via Hilbert
  subspace projection.
- `sampleNetwork_wnaDemand_witness`: non-vacuity verification on `sampleNetwork`.

## Source correspondence
Anchored to `evdemand.tex` (`arXiv:2306.11069`), Sec. 3.1.
-/
@[expose] public section
namespace Papers.arxiv_2306_11069

/-! ### 1. Weighted Neighborhood Averaging limits, linearity, and convexity bounds -/

private lemma tendsto_wnaWeight_atTop_of_pos {dVal : ℝ} (hd : 0 < dVal) :
    Filter.Tendsto (fun κ ↦ wnaWeight dVal κ) Filter.atTop (nhds 0) := by
  have hInv : Filter.Tendsto (fun κ : ℝ ↦ ((1 + dVal) ^ κ)⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop_of_base_gt_one (1 + dVal) (by linarith)).inv_tendsto_atTop
  refine hInv.congr fun κ ↦ ?_
  rw [wnaWeight_def, Real.rpow_neg (by linarith)]

/-- At decay exponent $\kappa = 0$ on a nonempty demand set `J`, `wnaDemand` reduces to the
exact arithmetic mean of `D` across `J`. -/
theorem wnaDemand_zero_eq_avg {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ) (k : ι)
    (hJ : J.Nonempty) : wnaDemand J d D 0 k = (∑ j ∈ J, D j) / (J.card : ℝ) := by
  have hCard : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.card_ne_zero
  have hDen : ∑ j ∈ J, wnaWeight (d j k) 0 = (J.card : ℝ) := by simp [wnaWeight_zero_exp]
  rw [wnaDemand_def, hDen, div_eq_div_iff hCard hCard]
  simp [wnaWeight_zero_exp]

/-- As $\kappa \to \infty$, `wnaDemand J d D κ k` converges to `D k` whenever `k ∈ J`,
`d k k = 0`, and all distinct points `j ∈ J` have strictly positive distance `0 < d j k`. -/
theorem tendsto_wnaDemand_atTop_self {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ)
    (k : ι) (hk : k ∈ J) (hdiag : d k k = 0) (hd : ∀ j ∈ J, j ≠ k → 0 < d j k) :
    Filter.Tendsto (fun κ ↦ wnaDemand J d D κ k) Filter.atTop (nhds (D k)) := by
  classical
  have hNum : Filter.Tendsto
      (fun κ ↦ D k + ∑ j ∈ J.erase k, D j * wnaWeight (d j k) κ) Filter.atTop (nhds (D k)) := by
    have hSum : Filter.Tendsto
        (fun κ ↦ ∑ j ∈ J.erase k, D j * wnaWeight (d j k) κ) Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum (J.erase k) fun j hj ↦
        (tendsto_const_nhds (x := D j)).mul
          (tendsto_wnaWeight_atTop_of_pos (hd j (Finset.mem_of_mem_erase hj)
            (Finset.ne_of_mem_erase hj)))
    simpa using (tendsto_const_nhds (x := D k)).add hSum
  have hDen : Filter.Tendsto
      (fun κ ↦ 1 + ∑ j ∈ J.erase k, wnaWeight (d j k) κ) Filter.atTop (nhds 1) := by
    have hSum : Filter.Tendsto
        (fun κ ↦ ∑ j ∈ J.erase k, wnaWeight (d j k) κ) Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum (J.erase k) fun j hj ↦
        tendsto_wnaWeight_atTop_of_pos (hd j (Finset.mem_of_mem_erase hj)
          (Finset.ne_of_mem_erase hj))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hSum
  have hDiv := hNum.div hDen one_ne_zero
  rw [div_one] at hDiv
  refine hDiv.congr fun κ ↦ ?_
  simp only [Pi.div_apply]
  rw [wnaDemand_def, ← Finset.add_sum_erase J (fun j ↦ D j * wnaWeight (d j k) κ) hk,
    ← Finset.add_sum_erase J (fun j ↦ wnaWeight (d j k) κ) hk, hdiag, wnaWeight_zero_dist, mul_one]

/-- Euclidean specialization of the $\kappa \to \infty$ WNA point-recovery limit for a planar
`ChargingStationNetwork` with injective demand locations. -/
theorem tendsto_wnaDemand_atTop_euclid {I J : Type*} (N : ChargingStationNetwork I J)
    (S : Finset I) (D : I → ℝ) (k : I) (hInj : Function.Injective N.demandPos) (hk : k ∈ S) :
    Filter.Tendsto (fun κ ↦ wnaDemand S N.demandDist D κ k) Filter.atTop (nhds (D k)) :=
  tendsto_wnaDemand_atTop_self S N.demandDist D k hk (N.demandDist_self k)
    fun _ _ hne ↦ N.demandDist_pos_of_injective hInj hne

/-- Constant demand profiles are invariant under WNA smoothing on nonempty sets with nonnegative
distances. -/
theorem wnaDemand_const {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (c κ : ℝ) (k : ι)
    (hJ : J.Nonempty) (hd : ∀ j ∈ J, 0 ≤ d j k) :
    wnaDemand J d (fun _ ↦ c) κ k = c := by
  have hDen : ∑ j ∈ J, wnaWeight (d j k) κ ≠ 0 := (wnaDenom_pos J d κ k hJ hd).ne'
  rw [wnaDemand_def, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ c hDen

/-- Additivity of `wnaDemand J d · κ k` in the input demand vector. -/
theorem wnaDemand_add {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (D₁ D₂ : ι → ℝ)
    (κ : ℝ) (k : ι) :
    wnaDemand J d (D₁ + D₂) κ k = wnaDemand J d D₁ κ k + wnaDemand J d D₂ κ k := by
  simp only [wnaDemand_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

/-- Positive homogeneity of `wnaDemand J d · κ k` under scalar multiplication of demands. -/
theorem wnaDemand_smul {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (c : ℝ) (D : ι → ℝ)
    (κ : ℝ) (k : ι) :
    wnaDemand J d (c • D) κ k = c * wnaDemand J d D κ k := by
  simp only [wnaDemand_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of `wnaDemand J d · κ k` under pointwise ordering of demand vectors. -/
theorem wnaDemand_mono {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (D₁ D₂ : ι → ℝ)
    (κ : ℝ) (k : ι) (hd : ∀ j ∈ J, 0 ≤ d j k) (hD : ∀ j ∈ J, D₁ j ≤ D₂ j) :
    wnaDemand J d D₁ κ k ≤ wnaDemand J d D₂ κ k := by
  rw [wnaDemand_def, wnaDemand_def]
  refine div_le_div_of_nonneg_right ?_
    (Finset.sum_nonneg fun j hj ↦ (wnaWeight_pos (hd j hj)).le)
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (hD j hj) (wnaWeight_pos (hd j hj)).le

/-- Lower convex-combination bound: if `m ≤ D j` for all `j ∈ J`, then `m ≤ wnaDemand J d D κ k`. -/
theorem le_wnaDemand_of_forall_le {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ)
    (m κ : ℝ) (k : ι) (hJ : J.Nonempty) (hd : ∀ j ∈ J, 0 ≤ d j k)
    (hm : ∀ j ∈ J, m ≤ D j) : m ≤ wnaDemand J d D κ k := by
  calc
    m = wnaDemand J d (fun _ ↦ m) κ k := (wnaDemand_const J d m κ k hJ hd).symm
    _ ≤ wnaDemand J d D κ k := wnaDemand_mono J d (fun _ ↦ m) D κ k hd hm

/-- Upper convex-combination bound: if `D j ≤ M` for all `j ∈ J`, then `wnaDemand J d D κ k ≤ M`. -/
theorem wnaDemand_le_of_forall_le {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ)
    (M κ : ℝ) (k : ι) (hJ : J.Nonempty) (hd : ∀ j ∈ J, 0 ≤ d j k)
    (hM : ∀ j ∈ J, D j ≤ M) : wnaDemand J d D κ k ≤ M := by
  calc
    wnaDemand J d D κ k ≤ wnaDemand J d (fun _ ↦ M) κ k :=
      wnaDemand_mono J d D (fun _ ↦ M) κ k hd hM
    _ = M := wnaDemand_const J d M κ k hJ hd

/-- On a singleton demand set `{k}` with `d k k = 0`, `wnaDemand` recovers `D k` for all
exponents $\kappa$. -/
theorem wnaDemand_eq_self_of_singleton {ι : Type*} (d : ι → ι → ℝ) (D : ι → ℝ) (κ : ℝ)
    (k : ι) (hdiag : d k k = 0) : wnaDemand {k} d D κ k = D k := by
  simp [wnaDemand_def, hdiag, wnaWeight_zero_dist]

/-- For nonnegative decay exponent $\kappa \ge 0$, every neighbor's WNA weight is bounded above
by the self-weight `wnaWeight (d k k) κ`. -/
theorem wnaWeight_le_self {ι : Type*} (d : ι → ι → ℝ) (κ : ℝ) (j k : ι)
    (hdiag : d k k = 0) (hd : 0 ≤ d j k) (hκ : 0 ≤ κ) :
    wnaWeight (d j k) κ ≤ wnaWeight (d k k) κ := by
  rw [hdiag, wnaWeight_zero_dist]
  exact wnaWeight_le_one hd hκ

/-- Self-weight dominance: when `k ∈ J`, `d k k = 0`, and `∀ j ∈ J, 0 ≤ d j k`, the self-weight
`wnaWeight (d k k) κ = 1` implies `1 ≤ ∑ j ∈ J, wnaWeight (d j k) κ`. -/
theorem wnaDemand_self_weight_dominance {ι : Type*} (J : Finset ι) (d : ι → ι → ℝ) (κ : ℝ)
    (k : ι) (hk : k ∈ J) (hdiag : d k k = 0) (hd : ∀ j ∈ J, 0 ≤ d j k) :
    1 ≤ ∑ j ∈ J, wnaWeight (d j k) κ := by
  have hSelf : wnaWeight (d k k) κ = 1 := by rw [hdiag, wnaWeight_zero_dist]
  have hNonneg : ∀ j ∈ J, 0 ≤ wnaWeight (d j k) κ := fun j hj ↦
    (wnaWeight_pos (hd j hj)).le
  calc
    (1 : ℝ) = wnaWeight (d k k) κ := hSelf.symm
    _ ≤ ∑ j ∈ J, wnaWeight (d j k) κ := Finset.single_le_sum hNonneg hk

/-! ### 2. Cauchy–Schwarz inequality between demand mismatch and MSE -/

/-- Cauchy–Schwarz inequality relating the $L^1$ demand mismatch penalty `demandMismatch` and
the Mean Square Error `meanSquareError` across all demand locations `I`. -/
theorem demandMismatch_sq_le_card_mul_mse {I : Type*} [Fintype I] (β : ℝ) (Dhat D : I → ℝ)
    (hβ : 0 ≤ β) :
    (demandMismatch β Dhat D) ^ 2 ≤
      β ^ 2 * (Fintype.card I : ℝ) ^ 2 * meanSquareError Finset.univ Dhat D := by
  rw [demandMismatch_def, meanSquareError_def, Finset.card_univ, mul_pow]
  by_cases hCard : Fintype.card I = 0
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hCard
    simp [Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim]
  · have hN : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCard
    have hCS : (∑ i : I, |Dhat i - D i|) ^ 2 ≤
        (Fintype.card I : ℝ) * ∑ i : I, (Dhat i - D i) ^ 2 := by
      simpa [Finset.card_univ, sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I))
          (f := fun i ↦ |Dhat i - D i|))
    have hRhs : β ^ 2 * (Fintype.card I : ℝ) ^ 2 *
        ((∑ i : I, (Dhat i - D i) ^ 2) / (Fintype.card I : ℝ)) =
        β ^ 2 * ((Fintype.card I : ℝ) * ∑ i : I, (Dhat i - D i) ^ 2) := by
      field_simp
    rw [hRhs]
    exact mul_le_mul_of_nonneg_left hCS (pow_nonneg hβ 2)

/-- Unsquared Cauchy–Schwarz bound relating `demandMismatch` to root-mean-square error. -/
theorem demandMismatch_le_card_mul_sqrt_mse {I : Type*} [Fintype I] (β : ℝ) (Dhat D : I → ℝ)
    (hβ : 0 ≤ β) :
    demandMismatch β Dhat D ≤
      β * (Fintype.card I : ℝ) * Real.sqrt (meanSquareError Finset.univ Dhat D) := by
  rw [← Real.sqrt_sq (demandMismatch_nonneg Dhat D hβ)]
  have hNonneg : 0 ≤ β * (Fintype.card I : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _)
  calc
    Real.sqrt ((demandMismatch β Dhat D) ^ 2)
      ≤ Real.sqrt (β ^ 2 * (Fintype.card I : ℝ) ^ 2 * meanSquareError Finset.univ Dhat D) :=
        Real.sqrt_le_sqrt (demandMismatch_sq_le_card_mul_mse β Dhat D hβ)
    _ = Real.sqrt ((β * (Fintype.card I : ℝ)) ^ 2 * meanSquareError Finset.univ Dhat D) := by
        ring_nf
    _ = β * (Fintype.card I : ℝ) * Real.sqrt (meanSquareError Finset.univ Dhat D) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNonneg]

/-! ### 3. Least-squares cubic polynomial regression -/

/-- Sum of squared residuals $\sum_{s} (p(t_s) - y_s)^2$ for polynomial regression on time nodes
`t` and target series `y`. -/
def cubicRegressionError {T : ℕ} (t y : Fin T → ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ s : Fin T, (p.eval (t s) - y s) ^ 2

/-- Definitional unfolding of `cubicRegressionError`. -/
theorem cubicRegressionError_def {T : ℕ} (t y : Fin T → ℝ) (p : Polynomial ℝ) :
    cubicRegressionError t y p = ∑ s : Fin T, (p.eval (t s) - y s) ^ 2 := rfl

/-- Sum of squared regression residuals is always nonnegative. -/
theorem cubicRegressionError_nonneg {T : ℕ} (t y : Fin T → ℝ) (p : Polynomial ℝ) :
    0 ≤ cubicRegressionError t y p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Relation between `cubicRegressionError` and `meanSquareError` across training nodes `Fin T`. -/
theorem cubicRegressionError_eq_card_mul_mse {T : ℕ} (t y : Fin T → ℝ) (p : Polynomial ℝ) :
    cubicRegressionError t y p =
      (T : ℝ) * meanSquareError Finset.univ (fun s ↦ p.eval (t s)) y := by
  rw [cubicRegressionError_def, meanSquareError_def, Finset.card_univ, Fintype.card_fin]
  by_cases hT : T = 0
  · subst hT; simp
  · have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    exact (mul_div_cancel₀ _ hTR).symm

/-- Existence of a least-squares cubic polynomial regression fit: for any training time nodes
`t : Fin T → ℝ` and historical demand series `y : Fin T → ℝ`, there exists `p : Polynomial ℝ`
with `IsCubicPoly p` minimizing `cubicRegressionError t y`. -/
theorem exists_cubicPoly_leastSquares {T : ℕ} (t y : Fin T → ℝ) :
    ∃ p : Polynomial ℝ, IsCubicPoly p ∧
      ∀ q : Polynomial ℝ, IsCubicPoly q →
        cubicRegressionError t y p ≤ cubicRegressionError t y q := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin T)) :=
    { carrier := {v | ∃ p : Polynomial ℝ, IsCubicPoly p ∧ ∀ s, v s = p.eval (t s)}
      zero_mem' := ⟨0, isCubicPoly_zero, fun _ ↦ by simp⟩
      add_mem' := fun ⟨p, hp, hpv⟩ ⟨q, hq, hqv⟩ ↦
        ⟨p + q, isCubicPoly_add hp hq, fun s ↦ by simp [hpv s, hqv s]⟩
      smul_mem' := fun c _ ⟨p, hp, hpv⟩ ↦
        ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp,
          fun s ↦ by simp [hpv s]⟩ }
  have hComplete : IsComplete (K : Set (EuclideanSpace ℝ (Fin T))) :=
    K.isClosed_of_finiteDimensional.isComplete
  obtain ⟨v, hvK, hvMin⟩ :=
    Submodule.exists_norm_eq_iInf_of_complete_subspace K hComplete (WithLp.toLp 2 y)
  rcases hvK with ⟨p, hp, hpv⟩
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun s ↦ q.eval (t s)
  have hwK : w ∈ K := ⟨q, hq, fun _ ↦ rfl⟩
  have hNorm : ‖WithLp.toLp 2 y - v‖ ≤ ‖WithLp.toLp 2 y - w‖ := by
    rw [hvMin]
    exact ciInf_le (f := fun z : (K : Set (EuclideanSpace ℝ (Fin T))) ↦
      ‖WithLp.toLp 2 y - (z : EuclideanSpace ℝ (Fin T))‖)
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨w, hwK⟩
  have hSq : ‖WithLp.toLp 2 y - v‖ ^ 2 ≤ ‖WithLp.toLp 2 y - w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hLhs : ‖WithLp.toLp 2 y - v‖ ^ 2 = cubicRegressionError t y p := by
    rw [EuclideanSpace.real_norm_sq_eq, cubicRegressionError_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [PiLp.sub_apply, hpv s, sub_sq]
    ring
  have hRhs : ‖WithLp.toLp 2 y - w‖ ^ 2 = cubicRegressionError t y q := by
    rw [EuclideanSpace.real_norm_sq_eq, cubicRegressionError_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [PiLp.sub_apply, w, sub_sq]
    ring
  rw [← hLhs, ← hRhs]
  exact hSq

/-! ### 4. Benchmark non-vacuity witness -/

/-- Non-vacuity check on `sampleNetwork`: injective planar demand positions yield exact
$\kappa \to \infty$ WNA point recovery, and a least-squares cubic polynomial exists on the
benchmark demand series. -/
theorem sampleNetwork_wnaDemand_witness :
    Filter.Tendsto (fun κ ↦ wnaDemand Finset.univ sampleNetwork.demandDist
      sampleNetwork.predictedDemand κ 0) Filter.atTop (nhds (sampleNetwork.predictedDemand 0)) ∧
    ∃ p : Polynomial ℝ, IsCubicPoly p ∧ ∀ q : Polynomial ℝ, IsCubicPoly q →
      cubicRegressionError (fun i : Fin 2 ↦ (i : ℝ)) sampleNetwork.predictedDemand p ≤
        cubicRegressionError (fun i : Fin 2 ↦ (i : ℝ)) sampleNetwork.predictedDemand q := by
  have h01 : sampleNetwork.demandPos 0 ≠ sampleNetwork.demandPos 1 := by
    intro hEq
    have hPos : 0 < sampleNetwork.demandDist 0 1 := sampleNetwork_witness.1
    rw [ChargingStationNetwork.demandDist_def, hEq, dist_self] at hPos
    exact lt_irrefl 0 hPos
  have hInj : Function.Injective sampleNetwork.demandPos := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij.symm h01
    · rfl
  exact ⟨tendsto_wnaDemand_atTop_euclid sampleNetwork Finset.univ sampleNetwork.predictedDemand 0
    hInj (Finset.mem_univ 0), exists_cubicPoly_leastSquares _ _⟩

end Papers.arxiv_2306_11069
