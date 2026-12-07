module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "An extended Gauss-Newton
   method for full waveform inversion", arXiv:2302.04124, https://arxiv.org/abs/2302.04124.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04124.FWIFormulation
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Matrix

/-!
# Penalty Data Covariance and Asymptotic Convergence for Extended-Source FWI

This module formalizes the variable-projection data covariance `Q(m) = β⁻¹ S Sᴴ + I` and
weighted penalty misfit `E_β(m)` from Section 4 (Equations (31)–(32)) of Ali Gholami,
*An extended Gauss-Newton method for full waveform inversion* (`arXiv:2302.04124v2`,
`EGN_final_2024.tex`):

- `penaltyDataCov`, `penaltyDataCov_eq_smul`, `inv_penaltyDataCov_eq`, `posDef_penaltyDataCov`,
  `isUnit_penaltyDataCov` (Equation (32), `Q`).
- `weightedVecNormSq`, `penaltyMisfitObjective`, `penaltyMisfitObjective_re_nonneg`
  (Equation (31), `primal_penalty_red`).
- `tendsto_penaltyDataCov_atTop`, `tendsto_inv_penaltyDataCov_atTop`,
  `tendsto_penaltyMisfitObjective_atTop` (`β → ∞` convergence to reduced FWI).
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix Filter
open scoped Matrix RCLike ComplexOrder Topology

section PenaltyDataCovariance

variable {n r : Type*}

/-- Helper: matrix inverse commutes with nonzero real scalar multiplication. -/
private theorem matrix_inv_ofReal_smul_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {M : Matrix ι ι ℂ} (hM : IsUnit M) :
    ((c : ℂ) • M)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • M⁻¹ := by
  have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let u : ℂˣ := Units.mk0 (c : ℂ) hne
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h1 : (u • M)⁻¹ = u⁻¹ • M⁻¹ := Matrix.inv_smul' M u hdet
  have huinv : (u⁻¹ : ℂˣ).val = ((c⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hne
    have hmul : (u : ℂ) * (u⁻¹ : ℂˣ).val = 1 := Units.mul_inv u
    change (c : ℂ) * (u⁻¹ : ℂˣ).val = 1 at hmul
    rw [hmul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc, Complex.ofReal_one]
  change (u • M)⁻¹ = (u⁻¹ : ℂˣ).val • M⁻¹ at h1
  rwa [huinv] at h1

/-- Variable-projection data covariance matrix `Q(m) = β⁻¹ S Sᴴ + I` for extended-source FWI
(`EGN_final_2024.tex`, Section 4, eq. `Q`, line 421). -/
noncomputable def penaltyDataCov [Fintype n] [DecidableEq r]
    (S : Matrix r n ℂ) (lam : ℝ) : Matrix r r ℂ :=
  ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ) + 1

theorem penaltyDataCov_def [Fintype n] [DecidableEq r] (S : Matrix r n ℂ) (lam : ℝ) :
    penaltyDataCov S lam = ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ) + 1 := by
  unfold penaltyDataCov; rfl

@[simp]
theorem penaltyDataCov_apply [Fintype n] [DecidableEq r] (S : Matrix r n ℂ) (lam : ℝ) (i j : r) :
    penaltyDataCov S lam i j = ((lam⁻¹ : ℝ) : ℂ) * (S * Sᴴ) i j + if i = j then 1 else 0 := by
  simp [penaltyDataCov, Matrix.one_apply]

/-- Factorization `Q = β⁻¹ (S Sᴴ + β I)` for `β ≠ 0`. -/
theorem penaltyDataCov_eq_smul [Fintype n] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    penaltyDataCov S lam = ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ + (lam : ℂ) • 1) := by
  rw [penaltyDataCov_def, smul_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam,
    Complex.ofReal_one, one_smul]

/-- Inverse covariance formula `Q⁻¹ = β (S Sᴴ + β I)⁻¹` for `β > 0`. -/
theorem inv_penaltyDataCov_eq [Fintype n] [Fintype r] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    (penaltyDataCov S lam)⁻¹ = (lam : ℂ) • (S * Sᴴ + (lam : ℂ) • 1)⁻¹ := by
  rw [penaltyDataCov_eq_smul S hlam.ne']
  have hunit : IsUnit (S * Sᴴ + (lam : ℂ) • (1 : Matrix r r ℂ)) :=
    isUnit_mul_conjTranspose_add_smul_one S hlam
  rw [matrix_inv_ofReal_smul_cov (inv_ne_zero hlam.ne') hunit, inv_inv]

/-- For `β > 0`, `Q(m) = β⁻¹ S Sᴴ + I` is Hermitian positive definite
(`EGN_final_2024.tex`, eq. `Q`, line 421). -/
theorem posDef_penaltyDataCov [Finite r] [Fintype n] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    (penaltyDataCov S lam).PosDef := by
  rw [penaltyDataCov_eq_smul S hlam.ne']
  have hsmul :
      ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ + (lam : ℂ) • (1 : Matrix r r ℂ)) =
        lam⁻¹ • (S * Sᴴ + (lam : ℂ) • (1 : Matrix r r ℂ)) := by
    ext i j
    simp [Complex.real_smul]
    ring
  rw [hsmul]
  exact (posDef_mul_conjTranspose_add_smul_one S hlam).smul (inv_pos.mpr hlam)

/-- For `β > 0`, `Q(m)` is invertible (`IsUnit`). -/
theorem isUnit_penaltyDataCov [Fintype r] [Fintype n] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (penaltyDataCov S lam) :=
  (posDef_penaltyDataCov S hlam).isUnit

/-- Weighted squared norm `‖y‖_{Q⁻¹}² = yᴴ Q⁻¹ y` (`EGN_final_2024.tex`, eq.
`primal_penalty_red`, line 417). -/
noncomputable def weightedVecNormSq [Fintype r] (Qinv : Matrix r r ℂ) (y : r → ℂ) : ℂ :=
  star y ⬝ᵥ (Qinv *ᵥ y)

theorem weightedVecNormSq_def [Fintype r] (Qinv : Matrix r r ℂ) (y : r → ℂ) :
    weightedVecNormSq Qinv y = star y ⬝ᵥ (Qinv *ᵥ y) := by
  unfold weightedVecNormSq; rfl

@[simp]
theorem weightedVecNormSq_apply [Fintype r] (Qinv : Matrix r r ℂ) (y : r → ℂ) :
    weightedVecNormSq Qinv y = ∑ i : r, star (y i) * ∑ j : r, Qinv i j * y j := by
  simp [weightedVecNormSq, dotProduct, Matrix.mulVec]

theorem weightedVecNormSq_one [Fintype r] [DecidableEq r] (y : r → ℂ) :
    weightedVecNormSq (1 : Matrix r r ℂ) y = ((vecNormSq y : ℝ) : ℂ) := by
  rw [weightedVecNormSq_def, Matrix.one_mulVec, ← vecInner_def]
  exact vecInner_self_eq_ofReal y

theorem weightedVecNormSq_re_nonneg_of_posDef [Fintype r]
    {Qinv : Matrix r r ℂ} (hQ : Qinv.PosDef) (y : r → ℂ) :
    0 ≤ (weightedVecNormSq Qinv y).re := by
  rw [weightedVecNormSq_def]
  by_cases hy : y = 0
  · simp [hy]
  · exact (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hy)).1.le

/-- Variable-projection extended-source FWI penalty objective
`E_β(m) = (1/2) ∑_{s=1}^{N_s} ‖F_s(m) - d_s‖_{Q(m)⁻¹}²` (`EGN_final_2024.tex`, eq.
`primal_penalty_red`, line 417). -/
noncomputable def penaltyMisfitObjective [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * ∑ i : s,
    weightedVecNormSq (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹
      (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m)

theorem penaltyMisfitObjective_def [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) :
    penaltyMisfitObjective P Δ ω B D lam m =
      ((1 / 2 : ℝ) : ℂ) * ∑ i : s,
        weightedVecNormSq (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹
          (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) := by
  unfold penaltyMisfitObjective; rfl

/-- For `β > 0`, the real part of the penalty objective `E_β(m)` is nonnegative. -/
theorem penaltyMisfitObjective_re_nonneg [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) {lam : ℝ} (hlam : 0 < lam) (m : n → ℝ) :
    0 ≤ (penaltyMisfitObjective P Δ ω B D lam m).re := by
  rw [penaltyMisfitObjective_def]
  have hQinv : (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹.PosDef :=
    (posDef_penaltyDataCov _ hlam).inv
  have hre :
      (((1 / 2 : ℝ) : ℂ) * ∑ i : s,
        weightedVecNormSq (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹
          (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m)).re =
      (1 / 2 : ℝ) * ∑ i : s,
        (weightedVecNormSq (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹
          (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m)).re := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => weightedVecNormSq_re_nonneg_of_posDef hQinv _)

/-- As `β → ∞`, `Q(m) = β⁻¹ S Sᴴ + I → I` (`EGN_final_2024.tex`, Section 4, line 424). -/
theorem tendsto_penaltyDataCov_atTop [Fintype n] [DecidableEq r] (S : Matrix r n ℂ) :
    Tendsto (fun lam : ℝ => penaltyDataCov S lam) atTop (𝓝 1) := by
  have hinv : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hsmul : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ)) atTop (𝓝 0) := by
    simpa using hinv.smul_const (S * Sᴴ)
  simpa [penaltyDataCov_def] using hsmul.add_const (1 : Matrix r r ℂ)

/-- As `β → ∞`, `Q(m)⁻¹ → I`. -/
theorem tendsto_inv_penaltyDataCov_atTop [Fintype r] [Fintype n] [DecidableEq r]
    (S : Matrix r n ℂ) :
    Tendsto (fun lam : ℝ => (penaltyDataCov S lam)⁻¹) atTop (𝓝 1) := by
  have h1 : IsUnit (1 : Matrix r r ℂ).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hdet : ContinuousAt Ring.inverse (1 : Matrix r r ℂ).det :=
    NormedRing.inverse_continuousAt h1.unit
  have hinv_cont : ContinuousAt Inv.inv (1 : Matrix r r ℂ) :=
    continuousAt_matrix_inv (1 : Matrix r r ℂ) hdet
  have hcomp := hinv_cont.tendsto.comp (tendsto_penaltyDataCov_atTop S)
  have h1_inv : (1 : Matrix r r ℂ)⁻¹ = 1 := by simp
  rw [h1_inv] at hcomp
  exact hcomp

/-- Helper: finite sums of convergent `ℂ`-valued families converge to the sum of limits. -/
private theorem tendsto_finset_sum_complex_cov {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun lam : ℝ => ∑ i ∈ s, f i lam) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- As `β → ∞`, the penalty objective `E_β(m)` converges to the reduced FWI misfit `E(m)`
(`EGN_final_2024.tex`, Section 4, line 424). -/
theorem tendsto_penaltyMisfitObjective_atTop [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) :
    Tendsto (fun lam : ℝ => penaltyMisfitObjective P Δ ω B D lam m) atTop
      (𝓝 (misfitObjective P Δ ω B D m : ℂ)) := by
  have hQinv := tendsto_inv_penaltyDataCov_atTop (receiverGreenMatrix P Δ ω m)
  have hterm : ∀ i : s,
      Tendsto (fun lam : ℝ =>
        weightedVecNormSq (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹
          (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m)) atTop
        (𝓝 ((vecNormSq (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) : ℝ) : ℂ)) := by
    intro i
    let y := dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m
    have hmulVec : Tendsto (fun lam : ℝ =>
        (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *ᵥ y) atTop
        (𝓝 ((1 : Matrix r r ℂ) *ᵥ y)) := by
      rw [tendsto_pi_nhds]
      intro k
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finset_sum_complex_cov Finset.univ fun l _ => ?_
      have hentry : Tendsto (fun lam : ℝ =>
          (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ k l) atTop
          (𝓝 ((1 : Matrix r r ℂ) k l)) :=
        (continuous_apply l).continuousAt.tendsto.comp
          ((continuous_apply k).continuousAt.tendsto.comp hQinv)
      exact hentry.mul_const (y l)
    have hdot : Tendsto (fun lam : ℝ =>
        star y ⬝ᵥ ((penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *ᵥ y)) atTop
        (𝓝 (star y ⬝ᵥ ((1 : Matrix r r ℂ) *ᵥ y))) := by
      simp only [dotProduct]
      refine tendsto_finset_sum_complex_cov Finset.univ fun k _ => ?_
      exact ((tendsto_pi_nhds.mp hmulVec) k).const_mul (star (y k))
    have hlim : star y ⬝ᵥ ((1 : Matrix r r ℂ) *ᵥ y) = ((vecNormSq y : ℝ) : ℂ) := by
      rw [← weightedVecNormSq_def, weightedVecNormSq_one]
    rw [hlim] at hdot
    exact hdot
  have hsum : Tendsto (fun lam : ℝ =>
      ∑ i : s, weightedVecNormSq (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹
        (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m)) atTop
      (𝓝 (∑ i : s,
        ((vecNormSq (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) : ℝ) : ℂ))) :=
    tendsto_finset_sum_complex_cov Finset.univ fun i _ => hterm i
  have hfull := hsum.const_mul ((1 / 2 : ℝ) : ℂ)
  have htarget :
      ((1 / 2 : ℝ) : ℂ) * ∑ i : s,
        ((vecNormSq (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) : ℝ) : ℂ) =
      (misfitObjective P Δ ω B D m : ℂ) := by
    rw [misfitObjective_eq_sum_vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [htarget] at hfull
  exact hfull

end PenaltyDataCovariance

end Papers.arxiv_2302_04124
