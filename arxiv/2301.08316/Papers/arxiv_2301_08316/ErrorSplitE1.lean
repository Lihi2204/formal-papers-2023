module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.DiscreteWaveExp
public import Papers.arxiv_2301_08316.SpectralInterp
public import Papers.arxiv_2301_08316.WaveSemigroup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Energy-Norm Properties and Spatial Discretization Error $E_1$

Normed-space properties of `cContNorm`, continuous linear restriction and embedding maps
`inlCLM`/`inrCLM`/`stateRestrictCLM`, matrix exponential bridges to `toEuclideanCLM`, and the
spatial discretization error bound `norm_E1_le` ($E_1 = O(\Delta t\,\Delta x^{m-1})$).

## Main declarations

* `cContNorm_zero`, `cContNorm_neg`, `cContNorm_add_le`, `cContNorm_sub_le`,
  `cContNorm_toEnergyState_le`, `cContNorm_stateFourierInterp_le`: energy-norm triangle and
  projection bounds.
* `inlCLM`, `inrCLM`, `stateTrigInterp_sub`, `stateInclusion_stateInclusion`,
  `stateRestrict_stateInclusion`: discrete block-vector embeddings and interpolation-restriction
  identities.
* `toEuclideanCLM_exp_smul`, `toEuclideanCLM_exp_sub_smul`: matrix exponential bridges for
  continuous linear maps on `EuclideanSpace`.
* `norm_E1_le`: $O(\Delta t\,\Delta x^{m-1})$ spatial truncation bound for $E_1$.

## Source correspondence

Corresponds to Section 3.2 (lines 1051--1121, spatial truncation error $E_1$ in `thmconsist`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).
-/

public section

noncomputable section

open Complex Matrix Real MeasureTheory Filter Topology
open TauCeti (CircleSobolev)
open TauCeti.CircleSobolev (toContinuousMap inclusion derivative weight mulFourierSeries)
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosE1 : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Normed Properties of the Continuous Energy Norm -/

section CContNormProps

private def cContNormMap (pbar qbar : ℝ) (hp : 0 ≤ pbar) (hq : 0 ≤ qbar) :
    WaveState 0 →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ CircleSobolev 0 ℂ) :=
  let c₀ : ℂ := (Real.sqrt (2 * π * pbar) : ℂ)
  let c₁ : ℂ := (Real.sqrt (2 * π * qbar) : ℂ)
  let c₂ : ℂ := (Real.sqrt (2 * π) : ℂ)
  let φ : WaveState 0 →ₗ[ℂ] PiLp 2 (fun _ : Fin 3 ↦ CircleSobolev 0 ℂ) :=
    { toFun x := WithLp.toLp 2
        ![c₀ • derivative (2 * π) le_rfl x.1,
          c₁ • inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1, c₂ • x.2]
      map_add' x y := WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [map_add, smul_add])
      map_smul' a x := WithLp.ofLp_injective 2 (by
        ext i; fin_cases i <;> simp [map_smul, smul_comm a]) }
  φ.mkContinuous (Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1)) fun x ↦ by
    have hsq : ‖φ x‖ ^ 2 = cContNormSq pbar qbar x := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, cContNormSq_def]
      change ‖c₀ • derivative (2 * π) le_rfl x.1‖ ^ 2 +
          ‖c₁ • inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1‖ ^ 2 + ‖c₂ • x.2‖ ^ 2 = _
      simp only [norm_smul, c₀, c₁, c₂, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π * pbar),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π * qbar),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π)]
      ring
    have hnorm : ‖φ x‖ = cContNorm pbar qbar x := by
      rw [cContNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * π) *
      (Real.sqrt pbar + Real.sqrt qbar + 1) * ‖x‖), cContNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have hd := CircleSobolev.norm_derivative_le (T := 2 * π) (le_rfl : (0 : ℝ) + 1 ≤ 0 + 1) x.1
    rw [div_self Real.two_pi_pos.ne', one_mul] at hd
    have hi := CircleSobolev.norm_inclusion_le (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1
    rw [cContNormSq_def, show (Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) *
        ‖x‖) ^ 2 = 2 * π * ((Real.sqrt pbar + Real.sqrt qbar + 1) ^ 2 * ‖x‖ ^ 2) by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]; ring]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    calc pbar * ‖derivative (2 * π) le_rfl x.1‖ ^ 2 + qbar * ‖inclusion _ x.1‖ ^ 2 + ‖x.2‖ ^ 2
        ≤ pbar * ‖x‖ ^ 2 + qbar * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by
          gcongr <;> [exact hd.trans (le_max_left _ _); exact hi.trans (le_max_left _ _);
            exact le_max_right _ _]
      _ = (Real.sqrt pbar ^ 2 + Real.sqrt qbar ^ 2 + 1 ^ 2) * ‖x‖ ^ 2 := by
          rw [Real.sq_sqrt hp, Real.sq_sqrt hq]; ring
      _ ≤ (Real.sqrt pbar + Real.sqrt qbar + 1) ^ 2 * ‖x‖ ^ 2 := by
          gcongr; nlinarith [Real.sqrt_nonneg pbar, Real.sqrt_nonneg qbar]

private lemma norm_cContNormMap {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar)
    (x : WaveState 0) :
    ‖cContNormMap pbar qbar hp hq x‖ = cContNorm pbar qbar x := by
  have hsq : ‖cContNormMap pbar qbar hp hq x‖ ^ 2 = cContNormSq pbar qbar x := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, cContNormSq_def]
    change ‖(Real.sqrt (2 * π * pbar) : ℂ) • derivative (2 * π) le_rfl x.1‖ ^ 2 +
        ‖(Real.sqrt (2 * π * qbar) : ℂ) • inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1‖ ^ 2 +
        ‖(Real.sqrt (2 * π) : ℂ) • x.2‖ ^ 2 = _
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * π * pbar),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * π * qbar),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * π)]
    ring
  rw [cContNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Zero energy norm: $\|0\|_C = 0$. -/
@[simp] lemma cContNorm_zero (pbar qbar : ℝ) : cContNorm pbar qbar 0 = 0 := by
  simp [cContNorm_def, cContNormSq_def]

/-- Sign invariance of the energy norm: $\|-x\|_C = \|x\|_C$. -/
lemma cContNorm_neg (pbar qbar : ℝ) (x : WaveState 0) :
    cContNorm pbar qbar (-x) = cContNorm pbar qbar x := by
  simp [cContNorm_def, cContNormSq_def]

/-- Triangle inequality for the continuous energy norm `cContNorm`. -/
lemma cContNorm_add_le {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar) (x y : WaveState 0) :
    cContNorm pbar qbar (x + y) ≤ cContNorm pbar qbar x + cContNorm pbar qbar y := by
  rw [← norm_cContNormMap hp hq, ← norm_cContNormMap hp hq, ← norm_cContNormMap hp hq, map_add]
  exact norm_add_le _ _

/-- Subtractive triangle inequality for the continuous energy norm `cContNorm`. -/
lemma cContNorm_sub_le {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar) (x y : WaveState 0) :
    cContNorm pbar qbar (x - y) ≤ cContNorm pbar qbar x + cContNorm pbar qbar y := by
  rw [← norm_cContNormMap hp hq, ← norm_cContNormMap hp hq, ← norm_cContNormMap hp hq, map_sub]
  exact norm_sub_le _ _

/-- Continuous energy-norm bound for `toEnergyState hm w` in terms of `‖w.1‖ + ‖w.2‖`. -/
lemma cContNorm_toEnergyState_le {pbar qbar m : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar) (hm : 0 ≤ m)
    (w : WaveState m) :
    cContNorm pbar qbar (toEnergyState hm w) ≤
      Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) * (‖w.1‖ + ‖w.2‖) := by
  rw [cContNorm_def, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * π) *
    (Real.sqrt pbar + Real.sqrt qbar + 1) * (‖w.1‖ + ‖w.2‖))]
  refine Real.sqrt_le_sqrt ?_
  have hd : ‖derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) (toEnergyState hm w).1‖ ≤
      ‖w.1‖ := by
    have hle := CircleSobolev.norm_derivative_le (T := 2 * π)
      (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) (toEnergyState hm w).1
    rw [div_self Real.two_pi_pos.ne', one_mul] at hle
    exact hle.trans (CircleSobolev.norm_inclusion_le _ w.1)
  have hi : ‖inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) (toEnergyState hm w).1‖ ≤ ‖w.1‖ :=
    (CircleSobolev.norm_inclusion_le _ _).trans (CircleSobolev.norm_inclusion_le _ w.1)
  have h2 : ‖(toEnergyState hm w).2‖ ≤ ‖w.2‖ := CircleSobolev.norm_inclusion_le _ w.2
  rw [cContNormSq_def, show (Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) *
      (‖w.1‖ + ‖w.2‖)) ^ 2 = 2 * π * ((Real.sqrt pbar + Real.sqrt qbar + 1) ^ 2 *
      (‖w.1‖ + ‖w.2‖) ^ 2) by
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]; ring]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  calc pbar * ‖derivative (2 * π) _ (toEnergyState hm w).1‖ ^ 2 +
        qbar * ‖inclusion _ (toEnergyState hm w).1‖ ^ 2 + ‖(toEnergyState hm w).2‖ ^ 2
      ≤ pbar * (‖w.1‖ + ‖w.2‖) ^ 2 + qbar * (‖w.1‖ + ‖w.2‖) ^ 2 + (‖w.1‖ + ‖w.2‖) ^ 2 := by
        gcongr <;> [exact hd.trans (le_add_of_nonneg_right (norm_nonneg _));
          exact hi.trans (le_add_of_nonneg_right (norm_nonneg _));
          exact h2.trans (le_add_of_nonneg_left (norm_nonneg _))]
    _ = (Real.sqrt pbar ^ 2 + Real.sqrt qbar ^ 2 + 1 ^ 2) * (‖w.1‖ + ‖w.2‖) ^ 2 := by
        rw [Real.sq_sqrt hp, Real.sq_sqrt hq]; ring
    _ ≤ (Real.sqrt pbar + Real.sqrt qbar + 1) ^ 2 * (‖w.1‖ + ‖w.2‖) ^ 2 := by
        gcongr; nlinarith [Real.sqrt_nonneg pbar, Real.sqrt_nonneg qbar]

/-- Grid step upper bound $\Delta x = 2\pi / (2M) \le \pi$ for $M \ge 1$. -/
lemma gridStep_le_pi (M : ℕ) [NeZero M] : gridStep M ≤ π := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (NeZero.pos M)
  rw [gridStep_def, gridSize_eq]; push_cast
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- Uniform $C$-norm boundedness of `stateFourierInterp M hm 0` independently of $M$. -/
lemma cContNorm_stateFourierInterp_le {pbar qbar m : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar)
    (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (w : WaveState m),
      cContNorm pbar qbar (stateFourierInterp M hm 0 w) ≤ C * (‖w.1‖ + ‖w.2‖) := by
  obtain ⟨C₀, hC₀, hle⟩ :=
    cContNorm_toEnergyState_sub_stateFourierInterp_le hp hq hm (pbar := pbar) (qbar := qbar)
  refine ⟨Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) + C₀ * π ^ m,
    by positivity, fun M _ w ↦ ?_⟩
  have hsplit : stateFourierInterp M hm 0 w =
      toEnergyState (by linarith) w -
        (toEnergyState (by linarith) w - stateFourierInterp M hm 0 w) := by abel
  rw [hsplit]
  have hstep : (gridStep M) ^ m ≤ π ^ m :=
    Real.rpow_le_rpow (gridStep_pos M).le (gridStep_le_pi M) (by linarith)
  calc cContNorm pbar qbar (toEnergyState (by linarith) w -
          (toEnergyState (by linarith) w - stateFourierInterp M hm 0 w))
      ≤ cContNorm pbar qbar (toEnergyState (by linarith) w) +
          cContNorm pbar qbar (toEnergyState (by linarith) w - stateFourierInterp M hm 0 w) :=
        cContNorm_sub_le hp hq _ _
    _ ≤ Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) * (‖w.1‖ + ‖w.2‖) +
          C₀ * π ^ m * (‖w.1‖ + ‖w.2‖) := by
        have := add_le_add (cContNorm_toEnergyState_le hp hq (by linarith) w) (hle M w)
        have hmul : C₀ * (gridStep M) ^ m * (‖w.1‖ + ‖w.2‖) ≤
            C₀ * π ^ m * (‖w.1‖ + ‖w.2‖) := by gcongr
        linarith
    _ = (Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) + C₀ * π ^ m) *
          (‖w.1‖ + ‖w.2‖) := by ring

end CContNormProps

/-! ### 2. Error Split and $E_1$ Spatial Discretization Estimate -/

section ErrorSplitAndE1

/-- Bridge between `Matrix.toEuclideanCLM (NormedSpace.exp ((t : ℂ) • A))` and
`NormedSpace.exp (t • Matrix.toEuclideanCLM A)`. -/
lemma toEuclideanCLM_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    .restrictScalars ℚ ℂ _
  have hsmul : (t : ℂ) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A =
      t • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [NormedSpace.map_exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
    Matrix.continuous_toEuclideanCLM, map_smul, hsmul]

/-- Bridge between `Matrix.toEuclideanCLM (NormedSpace.exp (((a : ℂ) - (b : ℂ)) • A))` and
`NormedSpace.exp ((a - b) • Matrix.toEuclideanCLM A)`. -/
lemma toEuclideanCLM_exp_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (a b : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (((a : ℂ) - (b : ℂ)) • A)) =
      NormedSpace.exp ((a - b) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  rw [← Complex.ofReal_sub, toEuclideanCLM_exp_smul]

private def gridRestrictCLM (M : ℕ) :
    C(AddCircle (2 * π), ℂ) →L[ℂ] EuclideanSpace ℂ (Fin (gridSize M)) :=
  LinearMap.mkContinuous
    { toFun := gridRestrict M
      map_add' := fun f g ↦ WithLp.ofLp_injective 2 (by ext j; simp)
      map_smul' := fun c f ↦ WithLp.ofLp_injective 2 (by ext j; simp) }
    (Real.sqrt (gridSize M)) fun f ↦ by
      rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)),
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin (gridSize M), ‖gridRestrict M f j‖ ^ 2
          ≤ ∑ _j : Fin (gridSize M), ‖f‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            simpa only [gridRestrict_apply] using pow_le_pow_left₀ (norm_nonneg _)
              (ContinuousMap.norm_coe_le_norm f (gridPoint M j)) 2
        _ = (gridSize M : ℝ) * ‖f‖ ^ 2 := by simp [nsmul_eq_mul]

/-- Continuous linear embedding into the first block of `EuclideanSpace ℂ (Fin N ⊕ Fin N)`. -/
def inlCLM (M : ℕ) :
    EuclideanSpace ℂ (Fin (gridSize M)) →L[ℂ]
      EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim v.ofLp (0 : Fin (gridSize M) → ℂ))
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (by ext a; rcases a with j | j <;> simp)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (by ext a; rcases a with j | j <;> simp) }
    1 fun v ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fintype.sum_sum_type]; simp

@[simp] lemma inlCLM_apply (M : ℕ) (v : EuclideanSpace ℂ (Fin (gridSize M))) :
    inlCLM M v = WithLp.toLp 2 (Sum.elim v.ofLp (0 : Fin (gridSize M) → ℂ)) := by
  rw [inlCLM, LinearMap.mkContinuous_apply]; rfl

/-- Continuous linear embedding into the second block of `EuclideanSpace ℂ (Fin N ⊕ Fin N)`. -/
def inrCLM (M : ℕ) :
    EuclideanSpace ℂ (Fin (gridSize M)) →L[ℂ]
      EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim (0 : Fin (gridSize M) → ℂ) v.ofLp)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (by ext a; rcases a with j | j <;> simp)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (by ext a; rcases a with j | j <;> simp) }
    1 fun v ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fintype.sum_sum_type]; simp

@[simp] lemma inrCLM_apply (M : ℕ) (v : EuclideanSpace ℂ (Fin (gridSize M))) :
    inrCLM M v = WithLp.toLp 2 (Sum.elim (0 : Fin (gridSize M) → ℂ) v.ofLp) := by
  rw [inrCLM, LinearMap.mkContinuous_apply]; rfl

private def stateRestrictCLM (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) :
    WaveState m →L[ℂ] EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
  (inlCLM M).comp ((gridRestrictCLM M).comp
    ((toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1)).comp
      (ContinuousLinearMap.fst ℂ _ _))) +
  (inrCLM M).comp ((gridRestrictCLM M).comp
    ((toContinuousMap (2 * π) hm).comp (ContinuousLinearMap.snd ℂ _ _)))

private lemma stateRestrictCLM_apply (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (w : WaveState m) :
    stateRestrictCLM M hm w = stateRestrict M hm w := by
  ext a; rcases a with j | j <;> simp [stateRestrictCLM, gridRestrictCLM]

/-- Subtraction linearity of `stateTrigInterp`. -/
lemma stateTrigInterp_sub (M : ℕ) (m : ℝ)
    (g₁ g₂ : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    stateTrigInterp M m (g₁ - g₂) = stateTrigInterp M m g₁ - stateTrigInterp M m g₂ := by
  have h1 : WithLp.toLp 2 ((g₁.ofLp - g₂.ofLp) ∘ Sum.inl) =
      WithLp.toLp 2 (g₁.ofLp ∘ Sum.inl) - WithLp.toLp 2 (g₂.ofLp ∘ Sum.inl) :=
    WithLp.ofLp_injective 2 (by ext j; simp)
  have h2 : WithLp.toLp 2 ((g₁.ofLp - g₂.ofLp) ∘ Sum.inr) =
      WithLp.toLp 2 (g₁.ofLp ∘ Sum.inr) - WithLp.toLp 2 (g₂.ofLp ∘ Sum.inr) :=
    WithLp.ofLp_injective 2 (by ext j; simp)
  apply Prod.ext <;> simp [stateTrigInterp_fst, stateTrigInterp_snd, h1, h2]

private lemma stateInclusion_stateInclusion {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (w : WaveState t) :
    stateInclusion hrs (stateInclusion hst w) = stateInclusion (hrs.trans hst) w := by
  apply Prod.ext <;> apply CircleSobolev.ext <;> ext k <;> simp

private lemma stateRestrict_stateInclusion (M : ℕ) {r s : ℝ} (hr : 1 / 2 < r) (hrs : r ≤ s)
    (w : WaveState s) :
    stateRestrict M hr (stateInclusion hrs w) = stateRestrict M (hr.trans_le hrs) w := by
  ext a; rcases a with j | j <;> simp [CircleSobolev.toContinuousMap_inclusion]

private lemma stateTrigInterp_stateRestrict_waveGen_sub {pbar : ℝ}
    {q : AddCircle (2 * π) → ℝ}
    (hq : open scoped ContDiff in ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    {m : ℝ} (hm : 4 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (v : WaveState (m - 1 + 1)),
      cContNorm pbar (meanCoeff q) (stateTrigInterp M 0
        (stateRestrict M (by linarith : 1 / 2 < m - 1) (waveGen pbar q (m - 1) v) -
          WithLp.toLp 2 (discWaveSystem (fun _ ↦ pbar) q M *ᵥ
            (stateRestrict M (by linarith : 1 / 2 < m - 1)
              (stateInclusion (by linarith : m - 1 ≤ m - 1 + 1) v)).ofLp))) ≤
        C * (gridStep M) ^ (m - 1) * ‖v‖ := by
  obtain ⟨C₀, hC₀, hcomm⟩ := norm_fourierInterp_waveOp_sub_trigInterp_discWaveOp_le pbar hq
    (m := m) (by linarith)
  refine ⟨Real.sqrt (2 * π) * C₀, by positivity, fun M _ v ↦ ?_⟩
  set hm1 : 1 / 2 < m - 1 := by linarith
  set g : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    stateRestrict M hm1 (stateInclusion (by linarith : m - 1 ≤ m - 1 + 1) v)
  set F₀ : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    stateRestrict M hm1 (waveGen pbar q (m - 1) v) -
      WithLp.toLp 2 (discWaveSystem (fun _ ↦ pbar) q M *ᵥ g.ofLp)
  have hF1 : WithLp.toLp 2 (F₀.ofLp ∘ Sum.inl) = 0 := by
    apply WithLp.ofLp_injective 2; ext j
    have hmul : (discWaveSystem (fun _ ↦ pbar) q M *ᵥ g.ofLp) (Sum.inl j) = g (Sum.inr j) := by
      rw [discWaveSystem_def]; simp [Matrix.fromBlocks_mulVec]
    simp only [F₀, Function.comp_apply, PiLp.sub_apply, hmul, stateRestrict_apply_inl,
      waveGen_fst, g, stateRestrict_apply_inr, stateInclusion_snd,
      CircleSobolev.toContinuousMap_inclusion, PiLp.zero_apply, sub_self]
  have h1_zero : (stateTrigInterp M 0 F₀).1 = 0 := by
    rw [stateTrigInterp_fst, hF1, trigInterp_def, WithLp.ofLp_zero, Matrix.mulVec_zero]; simp
  have hnorm_c : cContNorm pbar (meanCoeff q) (stateTrigInterp M 0 F₀) =
      Real.sqrt (2 * π) * ‖(stateTrigInterp M 0 F₀).2‖ := by
    rw [cContNorm_def, cContNormSq_def, h1_zero]
    simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_add]
    rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
  set v₁ : CircleSobolev (m + 1) ℂ :=
    inclusion (le_of_eq (by ring) : m + 1 ≤ m - 1 + 1 + 1) v.1
  have hv₁_norm : ‖v₁‖ ≤ ‖v‖ := (CircleSobolev.norm_inclusion_le _ _).trans (le_max_left _ _)
  have hinc : inclusion (by linarith : m - 1 ≤ m + 1) v₁ =
      inclusion (by linarith : m - 1 ≤ m - 1 + 1 + 1) v.1 := by
    simp [v₁, CircleSobolev.inclusion_inclusion]
  have hd2 : derivative (2 * π) (by linarith : m - 1 + 1 ≤ m) (derivative (2 * π) le_rfl v₁) =
      derivative (2 * π) le_rfl (derivative (2 * π) le_rfl v.1) := by
    apply CircleSobolev.ext; ext k; simp [v₁]
  have hwave_eq : -(waveGen pbar q (m - 1) v).2 =
      (-(pbar : ℂ)) • derivative (2 * π) (by linarith : m - 1 + 1 ≤ m)
          (derivative (2 * π) le_rfl v₁) +
        mulFourierSeries (fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ))
          (inclusion (by linarith : m - 1 ≤ m + 1) v₁) := by
    rw [waveGen_snd pbar hq (m - 1) v, hinc, hd2, neg_sub, neg_smul]; abel
  have hF2 : WithLp.toLp 2 (F₀.ofLp ∘ Sum.inr) =
      -(gridRestrict M (toContinuousMap (2 * π) hm1 (-(waveGen pbar q (m - 1) v).2)) -
        WithLp.toLp 2 (discWaveOp (fun _ ↦ pbar) q M *ᵥ (gridRestrict M
          (toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) v₁)).ofLp)) := by
    apply WithLp.ofLp_injective 2; ext j
    have hmul : (discWaveSystem (fun _ ↦ pbar) q M *ᵥ g.ofLp) (Sum.inr j) =
        -(discWaveOp (fun _ ↦ pbar) q M *ᵥ (g.ofLp ∘ Sum.inl)) j := by
      rw [discWaveSystem_def]; simp [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
    have hg_inl : WithLp.toLp 2 (g.ofLp ∘ Sum.inl) =
        gridRestrict M (toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) v₁) :=
      WithLp.ofLp_injective 2 (by ext i; simp [g, v₁, CircleSobolev.toContinuousMap_inclusion])
    simp only [F₀, Function.comp_apply, PiLp.sub_apply, hmul, PiLp.neg_apply,
      stateRestrict_apply_inr, gridRestrict_apply, map_neg, ContinuousMap.neg_apply,
      sub_neg_eq_add]
    rw [← hg_inl]
    change _ = -(_ - (discWaveOp (fun _ ↦ pbar) q M *ᵥ (g.ofLp ∘ Sum.inl)) j)
    ring
  have h2_eq : (stateTrigInterp M 0 F₀).2 =
      -(fourierInterp M hm1 0 ((-(pbar : ℂ)) • derivative (2 * π)
          (by linarith : m - 1 + 1 ≤ m) (derivative (2 * π) le_rfl v₁) +
        mulFourierSeries (fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ))
          (inclusion (by linarith : m - 1 ≤ m + 1) v₁)) -
        trigInterp M 0 (WithLp.toLp 2 (discWaveOp (fun _ ↦ pbar) q M *ᵥ (gridRestrict M
          (toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) v₁)).ofLp))) := by
    rw [stateTrigInterp_snd, hF2, ← neg_one_smul ℂ, trigInterp_smul, trigInterp_sub,
      neg_one_smul, ← hwave_eq, fourierInterp_def]
  rw [hnorm_c, h2_eq, norm_neg]
  have hgnn : 0 ≤ C₀ * (gridStep M) ^ (m - 1) :=
    mul_nonneg hC₀ (Real.rpow_nonneg (gridStep_pos M).le _)
  calc Real.sqrt (2 * π) * ‖_‖
      ≤ Real.sqrt (2 * π) * (C₀ * (gridStep M) ^ (m - 1) * ‖v₁‖) :=
        mul_le_mul_of_nonneg_left (hcomm M v₁) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * π) * (C₀ * (gridStep M) ^ (m - 1) * ‖v‖) := by gcongr
    _ = (Real.sqrt (2 * π) * C₀) * (gridStep M) ^ (m - 1) * ‖v‖ := by ring

/-- Spatial discretization error bound for $E_1(\Delta t, \Delta x)$:
$\| \mathcal{I}_N \exp(\tilde{L}\Delta t) w - \mathcal{T}_N \exp(\tilde{L}_N \Delta t)
\mathcal{R}_N w \|_C \le C_1 \Delta t\, \Delta x^{m-1} \|w\|_{H^{m+1}\times H^m}$. -/
theorem norm_E1_le (ωmax : ℕ) {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q)
    {m T : ℝ} (hm : 4 ≤ m) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ), 0 ≤ dt → dt ≤ T →
      ∀ (w : WaveState m),
        cContNorm pbar (meanCoeff q)
          (stateFourierInterp M (by linarith : 1 / 2 < m) 0
              (waveGroup pbar q hpbar hq_pos m dt w) -
            stateTrigInterp M 0 (WithLp.toLp 2
              (NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M) *ᵥ
                (stateRestrict M (by linarith : 1 / 2 < m) w).ofLp))) ≤
          C₁ * dt * (gridStep M) ^ (m - 1) * ‖w‖ := by
  have hq_smooth : open scoped ContDiff in
      ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ) :=
    contDiff_ofReal_of_isBandLimited hq_cont hq_bl
  obtain ⟨C_comm, hC_comm, hcomm⟩ := stateTrigInterp_stateRestrict_waveGen_sub (pbar := pbar)
    hq_smooth hm
  set κ := sSup (Set.range fun x ↦ |fluctPart q x|) / Real.sqrt (meanCoeff q)
  set C_T := freeWaveGroupBound pbar (meanCoeff q) *
    Real.exp (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q (m - 1 + 1)‖ * T)
  have hC_T : 0 ≤ C_T := mul_nonneg (freeWaveGroupBound_nonneg _ _) (Real.exp_pos _).le
  refine ⟨Real.exp (κ * T) * C_comm * C_T, by positivity, fun M _ dt hdt0 hdtT w ↦ ?_⟩
  set hm_w : 1 / 2 < m := by linarith
  set hm1 : 1 / 2 < m - 1 := by linarith
  set Lt := discWaveSystem (fun _ ↦ pbar) q M
  set w' : WaveState (m - 1 + 1) := stateInclusion (le_of_eq (by ring) : m - 1 + 1 ≤ m) w
  set u : ℝ → WaveState (m - 1 + 1) := fun s ↦ waveGroup pbar q hpbar hq_pos (m - 1 + 1) s w'
  set g : ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) := fun s ↦
    stateRestrict M hm1 (stateInclusion (by linarith : m - 1 ≤ m - 1 + 1) (u s))
  set y : ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) := fun s ↦
    WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • Lt) *ᵥ (stateRestrict M hm_w w).ofLp)
  set δ : ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) := fun s ↦ g s - y s
  set F₀ : ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) := fun s ↦
    stateRestrict M hm1 (waveGen pbar q (m - 1) (u s)) - WithLp.toLp 2 (Lt *ᵥ (g s).ofLp)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (stateRestrict M hm1 (waveGen pbar q (m - 1) (u s))) s := fun s ↦ by
    have hg_eq : g = fun r ↦ stateRestrictCLM M hm1
        (stateInclusion (by linarith : m - 1 ≤ m - 1 + 1) (u r)) :=
      funext fun r ↦ (stateRestrictCLM_apply M hm1 _).symm
    rw [hg_eq, ← stateRestrictCLM_apply M hm1]
    exact ((stateRestrictCLM M hm1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_waveGroup hpbar hq_smooth hq_pos (m - 1) w' s)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (WithLp.toLp 2 (Lt *ᵥ (y s).ofLp)) s := fun s ↦
    hasDerivAt_exp_smul_matrix_mulVec Lt (stateRestrict M hm_w w) s
  let Ltop := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ) Lt
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ (Ltop (δ s) + F₀ s) s := fun s ↦ by
    refine ((hg_deriv s).sub (hy_deriv s)).congr_deriv ?_
    apply WithLp.ofLp_injective 2; ext a
    simp only [Ltop, Matrix.ofLp_toEuclideanCLM, δ, F₀, PiLp.add_apply, PiLp.sub_apply,
      WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  let restrLin : (EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) →L[ℂ]
        EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) →ₗ[ℝ]
      (EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) →L[ℝ]
        EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :=
    { toFun := fun T ↦ T.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let restr := restrLin.mkContinuous 1 fun T ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ T.le_opNorm x
  let E : ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) →L[ℂ]
      EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    fun s ↦ NormedSpace.exp ((dt - s) • Ltop)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (-(E s * Ltop)) s := fun s ↦
    ((hasDerivAt_exp_smul_const Ltop (dt - s)).scomp s
      ((hasDerivAt_id s).const_sub dt)).congr_deriv (by dsimp [E]; simp)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ E r (δ r)) (E s (F₀ s)) s := fun s ↦ by
    refine ((restr.hasFDerivAt.comp_hasDerivAt s (hE_deriv s)).clm_apply
      (hδ_deriv s)).congr_deriv ?_
    change (-(E s * Ltop)) (δ s) + E s (Ltop (δ s) + F₀ s) = E s (F₀ s)
    simp [ContinuousLinearMap.mul_def, map_add]
  have hF₀_cont : Continuous F₀ :=
    ((stateRestrictCLM M hm1).continuous.comp ((waveGen pbar q (m - 1)).continuous.comp
      (continuous_waveGroup_apply pbar q hpbar hq_pos (m - 1 + 1) w'))).congr
      (fun s ↦ stateRestrictCLM_apply M hm1 _) |>.sub
      (Ltop.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt))
  have hEF₀_cont : Continuous (fun s ↦ E s (F₀ s)) :=
    ((differentiable_exp_smul_const ℝ Ltop).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply hF₀_cont
  have hδ_int : δ dt = ∫ s in (0 : ℝ)..dt, E s (F₀ s) := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hφ_deriv s) (hEF₀_cont.intervalIntegrable 0 dt)
    have h0 : δ 0 = 0 := by
      have hg0 : g 0 = stateRestrict M hm_w w := by
        simp only [g, u, waveGroup_zero_apply, w', stateInclusion_stateInclusion]
        exact stateRestrict_stateInclusion M hm1 (by linarith) w
      have hy0 : y 0 = stateRestrict M hm_w w := by
        simp [y, NormedSpace.exp_zero, Matrix.one_mulVec]
      simp [δ, hg0, hy0]
    have hz0 : (0 : ℝ) • Ltop = 0 := zero_smul ℝ Ltop
    simpa [E, h0, hz0, NormedSpace.exp_zero] using hint.symm
  have hE_eq : ∀ s : ℝ, E s (F₀ s) =
      WithLp.toLp 2 (NormedSpace.exp (((dt - s : ℝ) : ℂ) • Lt) *ᵥ (F₀ s).ofLp) := fun s ↦ by
    rw [show NormedSpace.exp (((dt - s : ℝ) : ℂ) • Lt) *ᵥ (F₀ s).ofLp =
      (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (NormedSpace.exp (((dt - s : ℝ) : ℂ) • Lt))
        (F₀ s)).ofLp from rfl, toEuclideanCLM_exp_smul]
  have hg_dt : g dt = stateRestrict M hm_w (waveGroup pbar q hpbar hq_pos m dt w) := by
    dsimp only [g, u]
    rw [← stateInclusion_waveGroup hpbar hq_pos hq_smooth (by linarith) dt w,
      stateInclusion_stateInclusion]
    exact stateRestrict_stateInclusion M hm1 (by linarith) _
  have hsplit_eq : stateFourierInterp M hm_w 0 (waveGroup pbar q hpbar hq_pos m dt w) -
      stateTrigInterp M 0 (y dt) = stateTrigInterp M 0 (δ dt) := by
    rw [stateFourierInterp_def, ← hg_dt, stateTrigInterp_sub]
  rw [show WithLp.toLp 2 (NormedSpace.exp ((dt : ℂ) • Lt) *ᵥ (stateRestrict M hm_w w).ofLp) =
      y dt from rfl, hsplit_eq, cContNorm_stateTrigInterp hpbar.le hq_pos.le M]
  set C₁₂op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (blockConstWaveOpSqrt pbar (meanCoeff q) M)
  have hnorm_disc : cDiscNorm pbar (meanCoeff q) M (δ dt) ≤
      ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M (E s (F₀ s)) := by
    have hC_int : C₁₂op (δ dt) = ∫ s in (0 : ℝ)..dt, C₁₂op (E s (F₀ s)) := by
      rw [hδ_int]
      exact ((C₁₂op.restrictScalars ℝ).intervalIntegral_comp_comm
        (hEF₀_cont.intervalIntegrable 0 dt)).symm
    rw [cDiscNorm_def]; change ‖C₁₂op (δ dt)‖ ≤ _; rw [hC_int]
    exact intervalIntegral.norm_integral_le_integral_norm hdt0
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) dt,
      Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (E s (F₀ s)) ≤
        Real.exp (κ * T) * C_comm * (gridStep M) ^ (m - 1) * C_T * ‖w‖ := fun s hs ↦ by
    rw [hE_eq s]
    have hds_nn : 0 ≤ dt - s := by linarith [hs.2]
    have hds_le : |dt - s| ≤ T := by rw [abs_of_nonneg hds_nn]; linarith [hs.1, hdtT]
    have hexp_le : Real.exp (κ * |dt - s|) ≤ Real.exp (κ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hds_le
        (div_nonneg (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _))
          (Real.sqrt_nonneg _)))
    have hdisc_exp := cDiscNorm_exp_discWaveSystem_le hpbar.le hq_cont hq_pos M (dt - s) (F₀ s)
    have hu_norm : ‖u s‖ ≤ C_T * ‖w‖ := by
      have hs_abs : |s| ≤ T := by rw [abs_of_nonneg hs.1]; exact hs.2.trans hdtT
      have hwg := norm_waveGroup_le pbar q hpbar hq_pos (m - 1 + 1) s w'
      have hinc_w : ‖w'‖ ≤ ‖w‖ := norm_stateInclusion_le _ w
      have hexp_s : freeWaveGroupBound pbar (meanCoeff q) *
          Real.exp (freeWaveGroupBound pbar (meanCoeff q) *
            ‖fluctMulWaveOp q (m - 1 + 1)‖ * |s|) ≤ C_T :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs
          (mul_nonneg (freeWaveGroupBound_nonneg _ _) (norm_nonneg _))))
          (freeWaveGroupBound_nonneg _ _)
      exact hwg.trans (mul_le_mul hexp_s hinc_w (norm_nonneg _) hC_T)
    have hF_bd : Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (F₀ s) ≤
        C_comm * (gridStep M) ^ (m - 1) * (C_T * ‖w‖) := by
      rw [← cContNorm_stateTrigInterp hpbar.le hq_pos.le M]
      exact (hcomm M (u s)).trans (mul_le_mul_of_nonneg_left hu_norm
        (mul_nonneg hC_comm (Real.rpow_nonneg (gridStep_pos M).le _)))
    calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M
            (WithLp.toLp 2 (NormedSpace.exp (((dt - s : ℝ) : ℂ) • Lt) *ᵥ (F₀ s).ofLp))
        ≤ Real.sqrt (gridStep M) * (Real.exp (κ * |dt - s|) *
            cDiscNorm pbar (meanCoeff q) M (F₀ s)) :=
          mul_le_mul_of_nonneg_left hdisc_exp (Real.sqrt_nonneg _)
      _ = Real.exp (κ * |dt - s|) *
            (Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (F₀ s)) := by ring
      _ ≤ Real.exp (κ * T) * (C_comm * (gridStep M) ^ (m - 1) * (C_T * ‖w‖)) :=
          mul_le_mul hexp_le hF_bd
            (mul_nonneg (Real.sqrt_nonneg _) (cDiscNorm_nonneg _ _ _ _)) (Real.exp_pos _).le
      _ = Real.exp (κ * T) * C_comm * (gridStep M) ^ (m - 1) * C_T * ‖w‖ := by ring
  have hint_c : IntervalIntegrable
      (fun s ↦ Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (E s (F₀ s)))
      volume 0 dt :=
    ((C₁₂op.continuous.comp hEF₀_cont).norm.const_mul (Real.sqrt (gridStep M))).intervalIntegrable
      0 dt
  calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (δ dt)
      ≤ Real.sqrt (gridStep M) *
          ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M (E s (F₀ s)) :=
        mul_le_mul_of_nonneg_left hnorm_disc (Real.sqrt_nonneg _)
    _ = ∫ s in (0 : ℝ)..dt,
          Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (E s (F₀ s)) := by
        rw [← intervalIntegral.integral_const_mul]
    _ ≤ ∫ _ in (0 : ℝ)..dt, Real.exp (κ * T) * C_comm * (gridStep M) ^ (m - 1) * C_T * ‖w‖ :=
        intervalIntegral.integral_mono_on hdt0 hint_c intervalIntegrable_const hpt
    _ = (Real.exp (κ * T) * C_comm * C_T) * dt * (gridStep M) ^ (m - 1) * ‖w‖ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

end ErrorSplitAndE1

end Papers.arxiv_2301_08316
