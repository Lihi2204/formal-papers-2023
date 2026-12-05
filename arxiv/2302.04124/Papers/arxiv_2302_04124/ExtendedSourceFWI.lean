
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
# Extended-Source FWI and Multi-Frequency Generalized Sylvester Equation

This module formalizes Section 4 ("Application to extended-source FWI", Equations (30)–(40) and
Table 1) and Section 5 Equation (41) (`GSE`, lines 450–456) of Ali Gholami, *An extended
Gauss-Newton method for full waveform inversion* (`arXiv:2302.04124v1`):

- **Equations (30)–(31)** (`penaltyDataCov`, `weightedVecNormSq`, `penaltyMisfitObjective`,
  `posDef_penaltyDataCov`, `penaltyMisfitObjective_re_nonneg`, `tendsto_penaltyDataCov_atTop`,
  `tendsto_penaltyMisfitObjective_atTop`):
  variable-projection penalty covariance `Q(m) = λ⁻¹ S Sᴴ + I`, weighted misfit `E_λ(m)`,
  positivity for `λ > 0`, and convergence `Q(m) → I`, `E_λ(m) → E(m)` as `λ → ∞`.
- **Equations (33), (35), (40)** (`wriWavefieldObj`, `extendedSourcePerturb`,
  `extendedWavefield`, `helmholtzMatrix_mulVec_extendedWavefield`,
  `extendedWavefield_isGlobalMin_wriWavefieldObj`, `extendedSourceWavefieldMatrix`):
  variational characterization of the extended wavefield `u_i^λ` as the unique global minimizer of
  the WRI penalty functional `‖P u - d_i‖₂² + λ ‖A(m) u - b_i‖₂²`, source-extended Helmholtz
  equation `A u_i^λ = b_i - λ⁻¹ Sᴴ Q⁻¹ δd_i`, and extended source wavefield matrix `U_λ`.
- **Equations (32), (34), (37)–(39)** (`penaltyGnGradientVec`, `penaltyGnHessianMatrix`,
  `penaltyGaussNewton_system_iff_diag_eq`, `penaltyEgnDirection_eq_deblur`,
  `tendsto_penaltyEgnDirection_atTop`):
  penalty Gauss-Newton system, equivalence with `[Sᴴ Q⁻¹ S diag(δm) U_λᴴ U_λ]_{jj} =
  [Sᴴ Q⁻¹ Δd U_λ]_{jj}`, closed-form Guttman/Woodbury deblurring solution for `Δm`, and
  convergence to the reduced EGN search direction as `λ → ∞`.
- **Sparse WRI Hessian & Table 1** (`wri_sparse_hessian_deblur`, `parametricReceiverHessian`,
  `parametricEGNDirection`, `table1_reduced_instantiation`, `table1_penalty_instantiation`):
  sparse WRI receiver-side Hessian reduction `H_r = S Sᴴ + λ I` and unified parameterization of
  the reduced and penalty EGN methods.
- **Section 5 Equation (41)** (`multiFreqGSESideLHS`, `multiFreqGSESideRHS`,
  `multiFreqGSESideRHS_im_eq_zero_of_symm`, `multiFreqEgnUpdate_im_eq_zero_of_symm`):
  multi-frequency generalized Sylvester equation and automatic reality over symmetric frequency
  sets `Ω = -Ω`.
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix Filter
open scoped Matrix RCLike ComplexOrder Topology

section PenaltyDataCovariance

variable {n r : Type*}

/-- Helper: matrix inverse commutes with nonzero real scalar multiplication. -/
private theorem matrix_inv_ofReal_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-- Variable-projection data covariance matrix `Q(m) = λ⁻¹ S Sᴴ + I` for extended-source FWI
(`2022_EGN.tex`, Section 4, eq. `Q`, line 372). -/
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

/-- Factorization `Q = λ⁻¹ (S Sᴴ + λ I)` for `λ ≠ 0`. -/
theorem penaltyDataCov_eq_smul [Fintype n] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    penaltyDataCov S lam = ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ + (lam : ℂ) • 1) := by
  rw [penaltyDataCov_def, smul_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam,
    Complex.ofReal_one, one_smul]

/-- Inverse covariance formula `Q⁻¹ = λ (S Sᴴ + λ I)⁻¹` for `λ > 0`. -/
theorem inv_penaltyDataCov_eq [Fintype n] [Fintype r] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    (penaltyDataCov S lam)⁻¹ = (lam : ℂ) • (S * Sᴴ + (lam : ℂ) • 1)⁻¹ := by
  rw [penaltyDataCov_eq_smul S hlam.ne']
  have hunit : IsUnit (S * Sᴴ + (lam : ℂ) • (1 : Matrix r r ℂ)) :=
    isUnit_mul_conjTranspose_add_smul_one S hlam
  rw [matrix_inv_ofReal_smul (inv_ne_zero hlam.ne') hunit, inv_inv]

/-- For `λ > 0`, `Q(m) = λ⁻¹ S Sᴴ + I` is Hermitian positive definite
(`2022_EGN.tex`, eq. `Q`, line 372). -/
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

/-- For `λ > 0`, `Q(m)` is invertible (`IsUnit`). -/
theorem isUnit_penaltyDataCov [Fintype r] [Fintype n] [DecidableEq r] (S : Matrix r n ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (penaltyDataCov S lam) :=
  (posDef_penaltyDataCov S hlam).isUnit

/-- Weighted squared norm `‖y‖_{Q⁻¹}² = yᴴ Q⁻¹ y` (`2022_EGN.tex`, eq. `primal_penalty_red`,
line 370). -/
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
`E_λ(m) = (1/2) ∑_{i=1}^{N_s} ‖F_i(m) - d_i‖_{Q(m)⁻¹}²` (`2022_EGN.tex`, eq.
`primal_penalty_red`, line 368). -/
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

/-- For `λ > 0`, the real part of the penalty objective `E_λ(m)` is nonnegative. -/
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

/-- As `λ → ∞`, `Q(m) = λ⁻¹ S Sᴴ + I → I` (`2022_EGN.tex`, Section 4, line 374). -/
theorem tendsto_penaltyDataCov_atTop [Fintype n] [DecidableEq r] (S : Matrix r n ℂ) :
    Tendsto (fun lam : ℝ => penaltyDataCov S lam) atTop (𝓝 1) := by
  have hinv : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hsmul : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ)) atTop (𝓝 0) := by
    simpa using hinv.smul_const (S * Sᴴ)
  simpa [penaltyDataCov_def] using hsmul.add_const (1 : Matrix r r ℂ)

/-- As `λ → ∞`, `Q(m)⁻¹ → I`. -/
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
private theorem tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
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

/-- As `λ → ∞`, the penalty objective `E_λ(m)` converges to the reduced FWI misfit `E(m)`
(`2022_EGN.tex`, Section 4, line 374). -/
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
      refine tendsto_finset_sum_complex Finset.univ fun l _ => ?_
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
      refine tendsto_finset_sum_complex Finset.univ fun k _ => ?_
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
    tendsto_finset_sum_complex Finset.univ fun i _ => hterm i
  have hfull := hsum.const_mul ((1 / 2 : ℝ) : ℂ)
  have htarget :
      ((1 / 2 : ℝ) : ℂ) * ∑ i : s,
        ((vecNormSq (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) : ℝ) : ℂ) =
      (misfitObjective P Δ ω B D m : ℂ) := by
    rw [misfitObjective_eq_sum_vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [htarget] at hfull
  exact hfull

end PenaltyDataCovariance

section ExtendedWavefieldVariational

variable {n r : Type*}

/-- Wavefield reconstruction inversion (WRI) penalty functional
`‖P u - d_i‖₂² + λ ‖A(m) u - b_i‖₂²` (`2022_EGN.tex`, Section 4, eq. `extended_u`,
line 382). -/
noncomputable def wriWavefieldObj [Fintype n] [Fintype r] (P : Matrix r n ℂ) (A : Matrix n n ℂ)
    (b : n → ℂ) (d : r → ℂ) (lam : ℝ) (u : n → ℂ) : ℝ :=
  vecNormSq (P *ᵥ u - d) + lam * vecNormSq (A *ᵥ u - b)

theorem wriWavefieldObj_def [Fintype n] [Fintype r] (P : Matrix r n ℂ) (A : Matrix n n ℂ)
    (b : n → ℂ) (d : r → ℂ) (lam : ℝ) (u : n → ℂ) :
    wriWavefieldObj P A b d lam u = vecNormSq (P *ᵥ u - d) + lam * vecNormSq (A *ᵥ u - b) := by
  unfold wriWavefieldObj; rfl

/-- Extended source perturbation `δb_i = - λ⁻¹ Sᴴ Q⁻¹ δd_i` (`2022_EGN.tex`, eq. `ue_2`,
line 415, and Table 1). -/
noncomputable def extendedSourcePerturb [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) (lam : ℝ) (δd : r → ℂ) : n → ℂ :=
  -(((lam⁻¹ : ℝ) : ℂ) • (Sᴴ *ᵥ ((penaltyDataCov S lam)⁻¹ *ᵥ δd)))

theorem extendedSourcePerturb_def [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) (lam : ℝ) (δd : r → ℂ) :
    extendedSourcePerturb S lam δd =
      -(((lam⁻¹ : ℝ) : ℂ) • (Sᴴ *ᵥ ((penaltyDataCov S lam)⁻¹ *ᵥ δd))) := by
  unfold extendedSourcePerturb; rfl

/-- Equivalent damped-Gramian form of the extended source perturbation for `λ > 0`:
`δb_i = - Sᴴ (S Sᴴ + λ I)⁻¹ δd_i` (`2022_EGN.tex`, Table 1, line 439). -/
theorem extendedSourcePerturb_eq [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) {lam : ℝ} (hlam : 0 < lam) (δd : r → ℂ) :
    extendedSourcePerturb S lam δd =
      -(Sᴴ *ᵥ ((S * Sᴴ + (lam : ℂ) • 1)⁻¹ *ᵥ δd)) := by
  rw [extendedSourcePerturb_def, inv_penaltyDataCov_eq S hlam, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne',
    Complex.ofReal_one, one_smul]

/-- Extended wavefield `u_i^λ = A(m)⁻¹ (b_i + δb_i)` (`2022_EGN.tex`, eqs. `extended_u` and
`ue_2`, lines 382 and 415). -/
noncomputable def extendedWavefield [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    (lam : ℝ) (m : n → ℝ) : n → ℂ :=
  (helmholtzMatrix Δ ω m)⁻¹ *ᵥ
    (b + extendedSourcePerturb (receiverGreenMatrix P Δ ω m) lam (dataResidual P Δ ω b d m))

theorem extendedWavefield_def [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    (lam : ℝ) (m : n → ℝ) :
    extendedWavefield P Δ ω b d lam m =
      (helmholtzMatrix Δ ω m)⁻¹ *ᵥ
        (b + extendedSourcePerturb (receiverGreenMatrix P Δ ω m) lam
          (dataResidual P Δ ω b d m)) := by
  unfold extendedWavefield; rfl

/-- **Equation (40)** (`2022_EGN.tex`, eq. `ue_2`, line 414): the extended wavefield solves the
source-extended Helmholtz equation `A(m) u_i^λ = b_i - λ⁻¹ Sᴴ Q⁻¹ δd_i`. -/
theorem helmholtzMatrix_mulVec_extendedWavefield [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    (lam : ℝ) (m : n → ℝ) (hA : IsUnit (helmholtzMatrix Δ ω m)) :
    helmholtzMatrix Δ ω m *ᵥ extendedWavefield P Δ ω b d lam m =
      b - ((lam⁻¹ : ℝ) : ℂ) • ((receiverGreenMatrix P Δ ω m)ᴴ *ᵥ
        ((penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *ᵥ
          dataResidual P Δ ω b d m)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [extendedWavefield_def, extendedSourcePerturb_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, ← sub_eq_add_neg]

/-- Normal equation satisfied by the extended wavefield `u_i^λ` for `λ > 0`:
`(Pᴴ P + λ Aᴴ A) u_i^λ = Pᴴ d_i + λ Aᴴ b_i`. -/
theorem extendedWavefield_normal_eq [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    {lam : ℝ} (hlam : 0 < lam) (m : n → ℝ) (hA : IsUnit (helmholtzMatrix Δ ω m)) :
    (Pᴴ * P + (lam : ℂ) • ((helmholtzMatrix Δ ω m)ᴴ * helmholtzMatrix Δ ω m)) *ᵥ
      extendedWavefield P Δ ω b d lam m =
      Pᴴ *ᵥ d + (lam : ℂ) • ((helmholtzMatrix Δ ω m)ᴴ *ᵥ b) := by
  let A := helmholtzMatrix Δ ω m
  let S := receiverGreenMatrix P Δ ω m
  let Q := penaltyDataCov S lam
  let δd := dataResidual P Δ ω b d m
  let uStar := extendedWavefield P Δ ω b d lam m
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAu : A *ᵥ uStar = b - ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ *ᵥ (Q⁻¹ *ᵥ δd)) :=
    helmholtzMatrix_mulVec_extendedWavefield P Δ ω b d lam m hA
  have hPu_step1 : P *ᵥ uStar = S *ᵥ (A *ᵥ uStar) := by
    dsimp [S]
    rw [receiverGreenMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc P A⁻¹ A,
      Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]
  have hPu : P *ᵥ uStar = d + Q⁻¹ *ᵥ δd := by
    rw [hPu_step1, hAu, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec (Q⁻¹ *ᵥ δd) S Sᴴ]
    have hQsub : ((lam⁻¹ : ℝ) : ℂ) • (S * Sᴴ) = Q - 1 := by
      simp [Q, penaltyDataCov_def]
    rw [← Matrix.smul_mulVec, hQsub, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hQdet : IsUnit Q.det :=
      (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_penaltyDataCov S hlam)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQdet, Matrix.one_mulVec]
    have hSb : S *ᵥ b = d + δd := by
      dsimp [S, δd]
      rw [dataResidual_def, forwardOp_def, receiverGreenMatrix_def]
      abel
    rw [hSb]
    abel
  have hAHS : Aᴴ * Sᴴ = Pᴴ := by
    have hSA : S * A = P := by
      dsimp [S]
      rw [receiverGreenMatrix_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]
    calc Aᴴ * Sᴴ = (S * A)ᴴ := (Matrix.conjTranspose_mul S A).symm
      _ = Pᴴ := by rw [hSA]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hPu, hAu, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hlam.ne', Complex.ofReal_one, one_smul,
    Matrix.mulVec_mulVec (Q⁻¹ *ᵥ δd) (helmholtzMatrix Δ ω m)ᴴ Sᴴ, hAHS]
  abel

/-- Helper expansion of squared vector norm `‖x + y‖₂² = ‖x‖₂² + 2 Re ⟨x, y⟩ + ‖y‖₂²`. -/
private theorem vecNormSq_add_eq [Fintype n] (x y : n → ℂ) :
    vecNormSq (x + y) = vecNormSq x + 2 * RCLike.re (vecInner x y) + vecNormSq y := by
  have h0 : ((vecNormSq (x + y) : ℝ) : ℂ) = vecInner (x + y) (x + y) :=
    (vecInner_self_eq_ofReal (x + y)).symm
  have h1 : vecInner (x + y) (x + y) =
      vecInner x x + vecInner x y + vecInner y x + vecInner y y := by
    rw [vecInner_add_left, vecInner_add_right, vecInner_add_right]
    ring
  have hre := congrArg RCLike.re (h0.trans h1)
  simp only [vecInner_self_eq_ofReal, RCLike.re_to_complex, Complex.ofReal_re, RCLike.ofReal_re,
    map_add] at hre
  have hsym : RCLike.re (vecInner y x) = RCLike.re (vecInner x y) := by
    rw [← vecInner_conj_symm x y, RCLike.star_def, RCLike.conj_re]
  simp only [RCLike.re_to_complex] at hsym ⊢
  linarith

/-- Helper adjunction `⟨x, M *ᵥ y⟩ = ⟨Mᴴ *ᵥ x, y⟩`. -/
private theorem vecInner_mulVec_right [Fintype n] [Fintype r] (M : Matrix r n ℂ)
    (x : r → ℂ) (y : n → ℂ) :
    vecInner x (M *ᵥ y) = vecInner (Mᴴ *ᵥ x) y := by
  simp only [vecInner_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Equation (34)** (`2022_EGN.tex`, eq. `extended_u`, line 382): for `λ > 0` and invertible
`A(m)`, the extended wavefield `u_i^λ` is the unique global minimizer of the WRI penalty
objective `u ↦ ‖P u - d_i‖₂² + λ ‖A(m) u - b_i‖₂²` over all `u : n → ℂ`. -/
theorem extendedWavefield_isGlobalMin_wriWavefieldObj [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    {lam : ℝ} (hlam : 0 < lam) (m : n → ℝ) (hA : IsUnit (helmholtzMatrix Δ ω m)) :
    let uStar := extendedWavefield P Δ ω b d lam m
    (∀ u : n → ℂ,
      wriWavefieldObj P (helmholtzMatrix Δ ω m) b d lam uStar ≤
        wriWavefieldObj P (helmholtzMatrix Δ ω m) b d lam u) ∧
    (∀ u : n → ℂ,
      wriWavefieldObj P (helmholtzMatrix Δ ω m) b d lam u ≤
        wriWavefieldObj P (helmholtzMatrix Δ ω m) b d lam uStar → u = uStar) := by
  intro uStar
  let A := helmholtzMatrix Δ ω m
  have hnorm : Pᴴ *ᵥ (P *ᵥ uStar - d) + (lam : ℂ) • (Aᴴ *ᵥ (A *ᵥ uStar - b)) = 0 := by
    have heq := extendedWavefield_normal_eq P Δ ω b d hlam m hA
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      at heq
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub]
    calc
      (Pᴴ *ᵥ (P *ᵥ uStar) - Pᴴ *ᵥ d) +
          ((lam : ℂ) • (Aᴴ *ᵥ (A *ᵥ uStar)) - (lam : ℂ) • (Aᴴ *ᵥ b))
        = (Pᴴ *ᵥ (P *ᵥ uStar) + (lam : ℂ) • (Aᴴ *ᵥ (A *ᵥ uStar))) -
            (Pᴴ *ᵥ d + (lam : ℂ) • (Aᴴ *ᵥ b)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hexpand : ∀ u : n → ℂ,
      wriWavefieldObj P A b d lam u =
        wriWavefieldObj P A b d lam uStar +
          (vecNormSq (P *ᵥ (u - uStar)) + lam * vecNormSq (A *ᵥ (u - uStar))) := by
    intro u
    let δu := u - uStar
    have hu : u = uStar + δu := (add_sub_cancel uStar u).symm
    have hPsplit : P *ᵥ u - d = (P *ᵥ uStar - d) + P *ᵥ δu := by
      rw [hu, Matrix.mulVec_add]; abel
    have hAsplit : A *ᵥ u - b = (A *ᵥ uStar - b) + A *ᵥ δu := by
      rw [hu, Matrix.mulVec_add]; abel
    rw [wriWavefieldObj_def, wriWavefieldObj_def, hPsplit, hAsplit,
      vecNormSq_add_eq (P *ᵥ uStar - d) (P *ᵥ δu),
      vecNormSq_add_eq (A *ᵥ uStar - b) (A *ᵥ δu),
      vecInner_mulVec_right P (P *ᵥ uStar - d) δu,
      vecInner_mulVec_right A (A *ᵥ uStar - b) δu]
    have hlin :
        RCLike.re (vecInner (Pᴴ *ᵥ (P *ᵥ uStar - d)) δu) +
          lam * RCLike.re (vecInner (Aᴴ *ᵥ (A *ᵥ uStar - b)) δu) = 0 := by
      have h0 : RCLike.re
          (vecInner (Pᴴ *ᵥ (P *ᵥ uStar - d) + (lam : ℂ) • (Aᴴ *ᵥ (A *ᵥ uStar - b))) δu) = 0 := by
        rw [hnorm, vecInner_zero_left, map_zero]
      rw [vecInner_add_left, vecInner_smul_left, map_add] at h0
      have hsmul_re :
          RCLike.re (star (lam : ℂ) * vecInner (Aᴴ *ᵥ (A *ᵥ uStar - b)) δu) =
            lam * RCLike.re (vecInner (Aᴴ *ᵥ (A *ᵥ uStar - b)) δu) := by
        simp [RCLike.star_def]
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · intro u
    rw [hexpand u]
    have hnonneg : 0 ≤ vecNormSq (P *ᵥ (u - uStar)) + lam * vecNormSq (A *ᵥ (u - uStar)) :=
      add_nonneg (vecNormSq_nonneg _) (mul_nonneg hlam.le (vecNormSq_nonneg _))
    linarith
  · intro u hle
    rw [hexpand u] at hle
    have h1 : 0 ≤ vecNormSq (P *ᵥ (u - uStar)) := vecNormSq_nonneg _
    have h2 : 0 ≤ lam * vecNormSq (A *ᵥ (u - uStar)) :=
      mul_nonneg hlam.le (vecNormSq_nonneg _)
    have hlam_zero : lam * vecNormSq (A *ᵥ (u - uStar)) = 0 := by linarith
    have hA_norm_zero : vecNormSq (A *ᵥ (u - uStar)) = 0 :=
      (mul_eq_zero.mp hlam_zero).resolve_left hlam.ne'
    have hA_zero : A *ᵥ (u - uStar) = 0 := (vecNormSq_eq_zero_iff _).mp hA_norm_zero
    have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hdiff_zero : u - uStar = 0 := by
      calc u - uStar = (1 : Matrix n n ℂ) *ᵥ (u - uStar) := (Matrix.one_mulVec _).symm
        _ = (A⁻¹ * A) *ᵥ (u - uStar) := by rw [Matrix.nonsing_inv_mul A hdet]
        _ = A⁻¹ *ᵥ (A *ᵥ (u - uStar)) := (Matrix.mulVec_mulVec (u - uStar) A⁻¹ A).symm
        _ = 0 := by rw [hA_zero, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hdiff_zero

/-- **Equation (36)** (`2022_EGN.tex`, line 390): extended source-side wavefield matrix
`U_λ = ω² [B - λ⁻¹ Sᴴ Q⁻¹ Δd]ᴴ A⁻ᴴ` whose rows are the conjugate-scaled extended wavefields
`u_i^λ`. -/
noncomputable def extendedSourceWavefieldMatrix [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {s : Type*}
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) : Matrix s n ℂ :=
  sourceWavefieldMatrix Δ ω
    (B - ((lam⁻¹ : ℝ) : ℂ) • ((receiverGreenMatrix P Δ ω m)ᴴ *
      (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
      dataResidualMatrix P Δ ω B D m)) m

theorem extendedSourceWavefieldMatrix_def [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {s : Type*}
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) :
    extendedSourceWavefieldMatrix P Δ ω B D lam m =
      sourceWavefieldMatrix Δ ω
        (B - ((lam⁻¹ : ℝ) : ℂ) • ((receiverGreenMatrix P Δ ω m)ᴴ *
          (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
          dataResidualMatrix P Δ ω B D m)) m := by
  unfold extendedSourceWavefieldMatrix; rfl

/-- Entrywise relation `(U_λ)_{ij} = star(ω²) star((u_i^λ)_j)` (`2022_EGN.tex`, line 388). -/
theorem extendedSourceWavefieldMatrix_apply [Fintype n] [Fintype r] {s : Type*}
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) (i : s) (j : n) :
    extendedSourceWavefieldMatrix P Δ ω B D lam m i j =
      star (ω ^ 2) *
        star (extendedWavefield P Δ ω (fun k => B k i) (fun k => D k i) lam m j) := by
  rw [extendedSourceWavefieldMatrix_def, sourceWavefieldMatrix_apply]
  congr 2
  rw [wavefield_def, extendedWavefield_def, extendedSourcePerturb_def]
  congr 1
  ext k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, sub_eq_add_neg,
    dataResidualMatrix_col, Finset.mul_sum]
  congr 1
  refine congrArg Neg.neg ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℂ) rfl fun l _ => ?_
  refine Finset.sum_congr (M := ℂ) rfl fun p _ => by ring

end ExtendedWavefieldVariational

section PenaltyGaussNewtonAndDeblurring

variable {n r s : Type*}

/-- Extended-wavefield single-source Jacobian matrix `(J_i^λ)_{kj} = - ω² S_{kj} u_{i,j}^λ`
(`2022_EGN.tex`, Section 4, line 380). -/
noncomputable def extendedJacobianMatrix [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    (lam : ℝ) (m : n → ℝ) : Matrix r n ℂ :=
  Matrix.of fun k j =>
    -(ω ^ 2) * receiverGreenMatrix P Δ ω m k j * extendedWavefield P Δ ω b d lam m j

theorem extendedJacobianMatrix_def [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    (lam : ℝ) (m : n → ℝ) :
    extendedJacobianMatrix P Δ ω b d lam m =
      Matrix.of fun k j =>
        -(ω ^ 2) * receiverGreenMatrix P Δ ω m k j * extendedWavefield P Δ ω b d lam m j := by
  unfold extendedJacobianMatrix; rfl

@[simp]
theorem extendedJacobianMatrix_apply [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (d : r → ℂ)
    (lam : ℝ) (m : n → ℝ) (k : r) (j : n) :
    extendedJacobianMatrix P Δ ω b d lam m k j =
      -(ω ^ 2) * receiverGreenMatrix P Δ ω m k j * extendedWavefield P Δ ω b d lam m j := by
  simp [extendedJacobianMatrix]

/-- Penalty Gauss-Newton gradient vector `∑_{i=1}^{N_s} (J_i^λ)ᴴ Q⁻¹ δd_i`
(`2022_EGN.tex`, eq. `Gauss_Newton_WRI`, line 378). -/
noncomputable def penaltyGnGradientVec [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) : n → ℂ :=
  ∑ i : s,
    (extendedJacobianMatrix P Δ ω (fun k => B k i) (fun k => D k i) lam m)ᴴ *ᵥ
      ((penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *ᵥ
        dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m)

theorem penaltyGnGradientVec_def [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) :
    penaltyGnGradientVec P Δ ω B D lam m =
      ∑ i : s,
        (extendedJacobianMatrix P Δ ω (fun k => B k i) (fun k => D k i) lam m)ᴴ *ᵥ
          ((penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *ᵥ
            dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) := by
  unfold penaltyGnGradientVec; rfl

/-- Penalty Gauss-Newton Hessian matrix `∑_{i=1}^{N_s} (J_i^λ)ᴴ Q⁻¹ J_i^λ`
(`2022_EGN.tex`, eq. `Gauss_Newton_WRI`, line 378). -/
noncomputable def penaltyGnHessianMatrix [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) : Matrix n n ℂ :=
  ∑ i : s,
    (extendedJacobianMatrix P Δ ω (fun k => B k i) (fun k => D k i) lam m)ᴴ *
      (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
      extendedJacobianMatrix P Δ ω (fun k => B k i) (fun k => D k i) lam m

theorem penaltyGnHessianMatrix_def [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) :
    penaltyGnHessianMatrix P Δ ω B D lam m =
      ∑ i : s,
        (extendedJacobianMatrix P Δ ω (fun k => B k i) (fun k => D k i) lam m)ᴴ *
          (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
          extendedJacobianMatrix P Δ ω (fun k => B k i) (fun k => D k i) lam m := by
  unfold penaltyGnHessianMatrix; rfl

/-- Diagonal matrix representation of the penalty Gauss-Newton gradient:
`[∑_i (J_i^λ)ᴴ Q⁻¹ δd_i]_j = - [Sᴴ Q⁻¹ Δd U_λ]_{jj}` (`2022_EGN.tex`, line 386). -/
theorem penaltyGnGradientVec_apply_eq_diag [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) (j : n) :
    penaltyGnGradientVec P Δ ω B D lam m j =
      -((receiverGreenMatrix P Δ ω m)ᴴ *
        (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
        dataResidualMatrix P Δ ω B D m *
        extendedSourceWavefieldMatrix P Δ ω B D lam m) j j := by
  simp only [penaltyGnGradientVec_def, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, extendedJacobianMatrix_apply, Matrix.mul_apply,
    dataResidualMatrix_col, extendedSourceWavefieldMatrix_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  simp only [star_mul', star_neg]
  refine Finset.sum_congr (M := ℂ) rfl fun i _ => ?_
  exact Finset.sum_comm.trans
    (Finset.sum_congr (M := ℂ) rfl fun l _ =>
      Finset.sum_congr (M := ℂ) rfl fun k _ => by ring)

/-- Hadamard factorization of the penalty Gauss-Newton Hessian:
`∑_i (J_i^λ)ᴴ Q⁻¹ J_i^λ = (Sᴴ Q⁻¹ S) ⊙ (U_λᴴ U_λ)ᵀ`. -/
theorem penaltyGnHessianMatrix_eq_hadamard_transpose [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) :
    penaltyGnHessianMatrix P Δ ω B D lam m =
      ((receiverGreenMatrix P Δ ω m)ᴴ *
        (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
        receiverGreenMatrix P Δ ω m) ⊙
        ((extendedSourceWavefieldMatrix P Δ ω B D lam m)ᴴ *
          extendedSourceWavefieldMatrix P Δ ω B D lam m)ᵀ := by
  ext j l
  simp only [penaltyGnHessianMatrix_def, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, extendedJacobianMatrix_apply, Matrix.hadamard_apply,
    Matrix.transpose_apply, extendedSourceWavefieldMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [star_mul', star_neg, star_star]
  refine Finset.sum_congr (M := ℂ) rfl fun i _ => ?_
  refine Finset.sum_congr (M := ℂ) rfl fun p _ => ?_
  refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
  ring

/-- **Equation (35)** (`2022_EGN.tex`, eq. `Extended_GN_diag_pemalty`, line 386):
`δm` solves the penalty Gauss-Newton system `(∑_i (J_i^λ)ᴴ Q⁻¹ J_i^λ) δm = - ∑_i (J_i^λ)ᴴ Q⁻¹ δd_i`
if and only if `[Sᴴ Q⁻¹ S diag(δm) U_λᴴ U_λ]_{jj} = [Sᴴ Q⁻¹ Δd U_λ]_{jj}` for all `j`. -/
theorem penaltyGaussNewton_system_iff_diag_eq [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (lam : ℝ) (m : n → ℝ) (δm : n → ℂ) :
    penaltyGnHessianMatrix P Δ ω B D lam m *ᵥ δm = -penaltyGnGradientVec P Δ ω B D lam m ↔
      ∀ j : n,
        ((receiverGreenMatrix P Δ ω m)ᴴ *
          (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
          receiverGreenMatrix P Δ ω m *
          Matrix.diagonal δm *
          ((extendedSourceWavefieldMatrix P Δ ω B D lam m)ᴴ *
            extendedSourceWavefieldMatrix P Δ ω B D lam m)) j j =
        ((receiverGreenMatrix P Δ ω m)ᴴ *
          (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
          dataResidualMatrix P Δ ω B D m *
          extendedSourceWavefieldMatrix P Δ ω B D lam m) j j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [penaltyGnHessianMatrix_eq_hadamard_transpose, Pi.neg_apply,
    penaltyGnGradientVec_apply_eq_diag, neg_neg]
  have h1 := diag_mul_diagonal_mul_transpose
    ((receiverGreenMatrix P Δ ω m)ᴴ *
      (penaltyDataCov (receiverGreenMatrix P Δ ω m) lam)⁻¹ *
      receiverGreenMatrix P Δ ω m)
    ((extendedSourceWavefieldMatrix P Δ ω B D lam m)ᴴ *
      extendedSourceWavefieldMatrix P Δ ω B D lam m)ᵀ δm j
  rw [Matrix.transpose_transpose] at h1
  rw [← h1]

/-- Effective damping ratio `ε = λ / (λ + μ_S)` (`2022_EGN.tex`, Section 4, line 411). -/
noncomputable def penaltyEps (lam μS : ℝ) : ℝ :=
  lam / (lam + μS)

theorem penaltyEps_def (lam μS : ℝ) :
    penaltyEps lam μS = lam / (lam + μS) := by
  unfold penaltyEps; rfl

/-- Receiver-side Hessian matrix `H_r = ε⁻¹ (S Sᴴ + ε μ_S I)` so that
`H_r⁻¹ = ε (S Sᴴ + ε μ_S I)⁻¹` in `Δd^e = H_r⁻¹ Δd H_s⁻¹` (`2022_EGN.tex`, eqs.
`deblur_penalty`–`Hrs_penalty`, lines 405–409, and Table 1, line 432). -/
noncomputable def penaltyReceiverHessian [Fintype n] [DecidableEq r]
    (S : Matrix r n ℂ) (lam μS : ℝ) : Matrix r r ℂ :=
  (((penaltyEps lam μS)⁻¹ : ℝ) : ℂ) •
    (S * Sᴴ + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)

theorem penaltyReceiverHessian_def [Fintype n] [DecidableEq r]
    (S : Matrix r n ℂ) (lam μS : ℝ) :
    penaltyReceiverHessian S lam μS =
      (((penaltyEps lam μS)⁻¹ : ℝ) : ℂ) •
        (S * Sᴴ + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1) := by
  unfold penaltyReceiverHessian; rfl

/-- Source-side Hessian matrix `H_s = U_λ U_λᴴ + μ_U I` (`2022_EGN.tex`, eq. `Hrs_penalty`,
line 409). -/
noncomputable def penaltySourceHessian [Fintype n] [DecidableEq s]
    (U_lam : Matrix s n ℂ) (μU : ℝ) : Matrix s s ℂ :=
  U_lam * U_lamᴴ + (μU : ℂ) • 1

theorem penaltySourceHessian_def [Fintype n] [DecidableEq s]
    (U_lam : Matrix s n ℂ) (μU : ℝ) :
    penaltySourceHessian U_lam μU = U_lam * U_lamᴴ + (μU : ℂ) • 1 := by
  unfold penaltySourceHessian; rfl

/-- **Equations (37)–(39)** (`2022_EGN.tex`, eqs. `Delta_m_redp`–`Hrs_penalty`, lines 400–411):
for `λ > 0`, `μ_S > 0`, and `μ_U > 0`, the damped penalty EGN solution reduces via the Guttman
push-through identity to `Δm = Sᴴ (H_r⁻¹ Δd H_s⁻¹) U_λ`. -/
theorem penaltyEgnDirection_eq_deblur [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U_lam : Matrix s n ℂ) (Δd : Matrix r s ℂ)
    {lam μS μU : ℝ} (hlam : 0 < lam) (hμS : 0 < μS) (hμU : 0 < μU) :
    (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd * U_lam *
        (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹ =
      Sᴴ * ((penaltyReceiverHessian S lam μS)⁻¹ * Δd * (penaltySourceHessian U_lam μU)⁻¹) *
        U_lam := by
  have hsum_pos : 0 < lam + μS := add_pos hlam hμS
  have heps_pos : 0 < penaltyEps lam μS := div_pos hlam hsum_pos
  have hnu_pos : 0 < penaltyEps lam μS * μS := mul_pos heps_pos hμS
  have hR_side :
      U_lam * (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹ = (penaltySourceHessian U_lam μU)⁻¹ * U_lam := by
    rw [penaltySourceHessian_def]
    exact mul_inv_conjTranspose_mul_add_smul U_lam hμU
  have hQinv : (penaltyDataCov S lam)⁻¹ = (lam : ℂ) • (S * Sᴴ + (lam : ℂ) • 1)⁻¹ :=
    inv_penaltyDataCov_eq S hlam
  have hSQ :
      Sᴴ * (penaltyDataCov S lam)⁻¹ =
        (lam : ℂ) • ((Sᴴ * S + (lam : ℂ) • 1)⁻¹ * Sᴴ) := by
    rw [hQinv, Matrix.mul_smul]
    congr 1
    exact (inv_conjTranspose_mul_add_smul_mul_conjTranspose (𝕜 := ℂ) S hlam).symm
  have hG_lam_det : IsUnit (Sᴴ * S + (lam : ℂ) • (1 : Matrix n n ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_add_smul_one S hlam)
  have hprod :
      (Sᴴ * S + (lam : ℂ) • 1) *
        (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1) =
      ((lam + μS : ℝ) : ℂ) • (Sᴴ * S + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1) := by
    rw [hSQ, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_assoc (Sᴴ * S + (lam : ℂ) • 1)⁻¹ Sᴴ S,
      ← Matrix.mul_assoc (Sᴴ * S + (lam : ℂ) • 1) (Sᴴ * S + (lam : ℂ) • 1)⁻¹ (Sᴴ * S),
      Matrix.mul_nonsing_inv _ hG_lam_det, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    have hcoeff :
        ((lam + μS : ℝ) : ℂ) * ((penaltyEps lam μS * μS : ℝ) : ℂ) =
          (μS : ℂ) * (lam : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [penaltyEps_def]
      field_simp [hsum_pos.ne']
    simp only [smul_add, smul_smul]
    rw [← hcoeff]
    simp only [Complex.ofReal_add, add_smul]
    abel
  have hprod_inv :
      (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        (Sᴴ * S + (lam : ℂ) • 1)⁻¹ =
      (((lam + μS)⁻¹ : ℝ) : ℂ) •
        (Sᴴ * S + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)⁻¹ := by
    calc
      (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
          (Sᴴ * S + (lam : ℂ) • 1)⁻¹
        = ((Sᴴ * S + (lam : ℂ) • 1) *
            (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1))⁻¹ :=
          (Matrix.mul_inv_rev _ _).symm
      _ = (((lam + μS : ℝ) : ℂ) •
            (Sᴴ * S + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1))⁻¹ := by
          rw [hprod]
      _ = (((lam + μS)⁻¹ : ℝ) : ℂ) •
            (Sᴴ * S + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)⁻¹ :=
          matrix_inv_ofReal_smul hsum_pos.ne'
            (isUnit_conjTranspose_mul_add_smul_one S hnu_pos)
  have hHr_inv :
      (penaltyReceiverHessian S lam μS)⁻¹ =
        ((penaltyEps lam μS : ℝ) : ℂ) •
          (S * Sᴴ + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)⁻¹ := by
    rw [penaltyReceiverHessian_def]
    exact (matrix_inv_ofReal_smul (inv_ne_zero heps_pos.ne')
      (isUnit_mul_conjTranspose_add_smul_one S hnu_pos)).trans (by rw [inv_inv]; rfl)
  have hL_side :
      (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        Sᴴ * (penaltyDataCov S lam)⁻¹ =
      Sᴴ * (penaltyReceiverHessian S lam μS)⁻¹ := by
    rw [Matrix.mul_assoc _ Sᴴ (penaltyDataCov S lam)⁻¹]
    nth_rw 2 [hSQ]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hprod_inv, Matrix.smul_mul, smul_smul,
      ← Complex.ofReal_mul]
    have heps_eq : (lam : ℝ) * (lam + μS)⁻¹ = penaltyEps lam μS := by
      rw [penaltyEps_def, div_eq_mul_inv]
    have hS_push :
        (Sᴴ * S + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)⁻¹ * Sᴴ =
          Sᴴ * (S * Sᴴ + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)⁻¹ :=
      inv_conjTranspose_mul_add_smul_mul_conjTranspose S hnu_pos
    rw [heps_eq, hS_push, hHr_inv, Matrix.mul_smul]
  calc
    (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd * U_lam *
        (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹
      = ((Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
          Sᴴ * (penaltyDataCov S lam)⁻¹) * Δd *
          (U_lam * (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (Sᴴ * (penaltyReceiverHessian S lam μS)⁻¹) * Δd *
          ((penaltySourceHessian U_lam μU)⁻¹ * U_lam) := by
        rw [hL_side, hR_side]
    _ = Sᴴ * ((penaltyReceiverHessian S lam μS)⁻¹ * Δd *
          (penaltySourceHessian U_lam μU)⁻¹) * U_lam := by
        simp only [Matrix.mul_assoc]

/-- `1 × 1` witness confirming that `H_r⁻¹` in Equation (38) (`deblur_penalty`–`Hrs_penalty`,
lines 405–409) carries `ε = λ / (λ + μ_S)` in the numerator (`H_r = ε⁻¹ (S Sᴴ + ε μ_S I)`),
matching Table 1 (line 432), rather than `ε⁻¹`. -/
theorem penaltyReceiverHessian_scale_counterexample :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let lam : ℝ := 1
    let μS : ℝ := 1
    let eps : ℝ := penaltyEps lam μS
    let HrLiteral : Matrix (Fin 1) (Fin 1) ℂ :=
      (eps : ℂ) • (S * Sᴴ + ((eps * μS : ℝ) : ℂ) • 1)
    ((Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        Sᴴ * (penaltyDataCov S lam)⁻¹) 0 0 ≠
      (Sᴴ * HrLiteral⁻¹) 0 0 := by
  intro S lam μS eps HrLiteral
  have heps : eps = 1 / 2 := by
    dsimp [eps, penaltyEps, lam, μS]
    norm_num
  have hQ : penaltyDataCov S lam = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [penaltyDataCov, S, lam]
    norm_num
  have hQinv : (penaltyDataCov S lam)⁻¹ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hQ]
    ext i j
    fin_cases i; fin_cases j
    simp
  have hLHS :
      ((Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
          Sᴴ * (penaltyDataCov S lam)⁻¹) 0 0 = ((1 / 3 : ℝ) : ℂ) := by
    have hinner :
        Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1 =
          ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hQinv]
      ext i j
      fin_cases i; fin_cases j
      simp [S, μS]
      norm_num
    rw [hinner, hQinv]
    simp [S]
    norm_num
  have hRHS : (Sᴴ * HrLiteral⁻¹) 0 0 = ((4 / 3 : ℝ) : ℂ) := by
    have hHr : HrLiteral = ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      dsimp [HrLiteral]
      rw [heps]
      ext i j
      fin_cases i; fin_cases j
      simp [S, μS]
      norm_num
    rw [hHr]
    simp [S]
  rw [hLHS, hRHS]
  norm_num

/-- As `λ → ∞`, `ε = λ / (λ + μ_S) → 1` (`2022_EGN.tex`, Section 4, line 412). -/
theorem tendsto_penaltyEps_atTop (μS : ℝ) :
    Tendsto (fun lam : ℝ => penaltyEps lam μS) atTop (𝓝 1) := by
  have h1 : Tendsto (fun lam : ℝ => 1 + μS * lam⁻¹) atTop (𝓝 (1 + μS * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul μS)
  rw [mul_zero, add_zero] at h1
  have hinv := h1.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-μS))] with lam hlam
  have hlam_pos : 0 < lam := lt_of_le_of_lt (le_max_left 0 (-μS)) hlam
  have hsum_pos : 0 < lam + μS := by
    have hneg : -μS < lam := lt_of_le_of_lt (le_max_right 0 (-μS)) hlam
    linarith
  rw [penaltyEps_def]
  field_simp [hlam_pos.ne', hsum_pos.ne']

/-- Helper: entrywise limit of matrices implies `Filter.Tendsto` in the matrix product
topology. -/
private theorem tendsto_matrix_of_entrywise {ι κ : Type*}
    {f : ℝ → Matrix ι κ ℂ} {L : Matrix ι κ ℂ}
    (h : ∀ i j, Tendsto (fun lam : ℝ => f lam i j) atTop (𝓝 (L i j))) :
    Tendsto f atTop (𝓝 L) := by
  change Tendsto (fun lam i j => f lam i j) atTop
    (@nhds (ι → κ → ℂ) Pi.topologicalSpace (fun i j => L i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact h i j

/-- Helper: matrix multiplication is jointly continuous in both factors, so convergent matrix
families have convergent products. -/
private theorem tendsto_matrix_mul {ι κ ν : Type*} [Fintype κ]
    {f : ℝ → Matrix ι κ ℂ} {g : ℝ → Matrix κ ν ℂ}
    {L : Matrix ι κ ℂ} {M : Matrix κ ν ℂ}
    (hf : Tendsto f atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 M)) :
    Tendsto (fun lam : ℝ => f lam * g lam) atTop (𝓝 (L * M)) := by
  refine tendsto_matrix_of_entrywise fun i j => ?_
  simp only [Matrix.mul_apply]
  refine tendsto_finset_sum_complex Finset.univ fun k _ => ?_
  have hfi : Tendsto (fun lam : ℝ => f lam i k) atTop (𝓝 (L i k)) :=
    (continuous_apply k).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hf)
  have hgk : Tendsto (fun lam : ℝ => g lam k j) atTop (𝓝 (M k j)) :=
    (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hg)
  exact hfi.mul hgk

/-- Helper: conjugate transpose is continuous on matrices. -/
private theorem tendsto_matrix_conjTranspose {ι κ : Type*}
    {f : ℝ → Matrix ι κ ℂ} {L : Matrix ι κ ℂ}
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun lam : ℝ => (f lam)ᴴ) atTop (𝓝 Lᴴ) := by
  refine tendsto_matrix_of_entrywise fun i j => ?_
  simp only [Matrix.conjTranspose_apply]
  have hji : Tendsto (fun lam : ℝ => f lam j i) atTop (𝓝 (L j i)) :=
    (continuous_apply i).continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hf)
  exact Complex.continuous_conj.continuousAt.tendsto.comp hji

/-- As `λ → ∞`, the extended source wavefield matrix `U_λ` converges to the reduced source
wavefield matrix `U` (`2022_EGN.tex`, Section 4, line 412). -/
theorem tendsto_extendedSourceWavefieldMatrix_atTop [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) :
    Tendsto (fun lam : ℝ => extendedSourceWavefieldMatrix P Δ ω B D lam m) atTop
      (𝓝 (sourceWavefieldMatrix Δ ω B m)) := by
  let S := receiverGreenMatrix P Δ ω m
  let Δd := dataResidualMatrix P Δ ω B D m
  have hQinv := tendsto_inv_penaltyDataCov_atTop S
  have hinv : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hprod : Tendsto (fun lam : ℝ =>
      Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd) atTop (𝓝 (Sᴴ * (1 : Matrix r r ℂ) * Δd)) :=
    tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_const_nhds (x := Sᴴ))
        (hQinv : Tendsto _ atTop (𝓝 (1 : Matrix r r ℂ))))
      (tendsto_const_nhds (x := Δd))
  have hpert : Tendsto (fun lam : ℝ =>
      ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd)) atTop (𝓝 0) := by
    have hsmul := hinv.smul hprod
    simpa using hsmul
  have hsrc : Tendsto (fun lam : ℝ =>
      B - ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd)) atTop (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := B)).sub hpert
  have hconj := tendsto_matrix_conjTranspose hsrc
  have hmulA : Tendsto (fun lam : ℝ =>
      (B - ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd))ᴴ *
        (helmholtzMatrix Δ ω m)⁻¹ᴴ) atTop
      (𝓝 (Bᴴ * (helmholtzMatrix Δ ω m)⁻¹ᴴ)) :=
    tendsto_matrix_mul hconj tendsto_const_nhds
  simpa [extendedSourceWavefieldMatrix_def, sourceWavefieldMatrix_def, S, Δd, star_pow] using
    hmulA.const_smul ((star ω) ^ 2)

/-- **Equation (38) asymptotic limit** (`2022_EGN.tex`, Section 4, line 412): for `μ_S > 0` and
`μ_U > 0`, as `λ → ∞`, the penalty EGN search direction converges to the reduced EGN search
direction `(Sᴴ S + μ_S I)⁻¹ Sᴴ Δd U (Uᴴ U + μ_U I)⁻¹`. -/
theorem tendsto_penaltyEgnDirection_atTop [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) {μS μU : ℝ} (hμS : 0 < μS) (hμU : 0 < μU) :
    let S := receiverGreenMatrix P Δ ω m
    let U := sourceWavefieldMatrix Δ ω B m
    let Δd := dataResidualMatrix P Δ ω B D m
    Tendsto (fun lam : ℝ =>
      (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd *
        extendedSourceWavefieldMatrix P Δ ω B D lam m *
        ((extendedSourceWavefieldMatrix P Δ ω B D lam m)ᴴ *
          extendedSourceWavefieldMatrix P Δ ω B D lam m + (μU : ℂ) • 1)⁻¹) atTop
      (𝓝 ((Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹)) := by
  classical
  intro S U Δd
  have hQinv : Tendsto (fun lam : ℝ => (penaltyDataCov S lam)⁻¹) atTop (𝓝 1) :=
    tendsto_inv_penaltyDataCov_atTop S
  have hU_lam : Tendsto (fun lam : ℝ => extendedSourceWavefieldMatrix P Δ ω B D lam m) atTop
      (𝓝 U) :=
    tendsto_extendedSourceWavefieldMatrix_atTop P Δ ω B D m
  have hGr_lim :
      Tendsto (fun lam : ℝ => Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1) atTop
        (𝓝 (Sᴴ * S + (μS : ℂ) • 1)) := by
    have h1m := tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_const_nhds (x := Sᴴ)) hQinv)
      (tendsto_const_nhds (x := S))
    rw [Matrix.mul_one] at h1m
    exact h1m.add_const ((μS : ℂ) • 1)
  have hGr_unit : IsUnit (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_add_smul_one S hμS)
  have hGr_det : ContinuousAt Ring.inverse (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ)).det :=
    NormedRing.inverse_continuousAt hGr_unit.unit
  have hGr_inv :
      Tendsto (fun lam : ℝ => (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹) atTop
        (𝓝 (Sᴴ * S + (μS : ℂ) • 1)⁻¹) :=
    (continuousAt_matrix_inv _ hGr_det).tendsto.comp hGr_lim
  have hGu_lim :
      Tendsto (fun lam : ℝ =>
        (extendedSourceWavefieldMatrix P Δ ω B D lam m)ᴴ *
          extendedSourceWavefieldMatrix P Δ ω B D lam m + (μU : ℂ) • 1) atTop
        (𝓝 (Uᴴ * U + (μU : ℂ) • 1)) :=
    (tendsto_matrix_mul (tendsto_matrix_conjTranspose hU_lam) hU_lam).add_const ((μU : ℂ) • 1)
  have hGu_unit : IsUnit (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_add_smul_one U hμU)
  have hGu_det : ContinuousAt Ring.inverse (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ)).det :=
    NormedRing.inverse_continuousAt hGu_unit.unit
  have hGu_inv :
      Tendsto (fun lam : ℝ =>
        ((extendedSourceWavefieldMatrix P Δ ω B D lam m)ᴴ *
          extendedSourceWavefieldMatrix P Δ ω B D lam m + (μU : ℂ) • 1)⁻¹) atTop
        (𝓝 (Uᴴ * U + (μU : ℂ) • 1)⁻¹) :=
    (continuousAt_matrix_inv _ hGu_det).tendsto.comp hGu_lim
  have hfull :=
    tendsto_matrix_mul
      (tendsto_matrix_mul
        (tendsto_matrix_mul
          (tendsto_matrix_mul
            (tendsto_matrix_mul hGr_inv (tendsto_const_nhds (x := Sᴴ))) hQinv)
          (tendsto_const_nhds (x := Δd)))
        hU_lam)
      hGu_inv
  rw [Matrix.mul_one] at hfull
  exact hfull

end PenaltyGaussNewtonAndDeblurring

section SparseWRIAndTableUnification

variable {n r s : Type*}

/-- **Sparse WRI Hessian remark** (`2022_EGN.tex`, Section 4, line 419): under the sparse WRI
Gauss-Newton Hessian approximation `H_r = S Sᴴ + λ I`, the receiver-side deblurred residual
satisfies `Sᴴ H_r⁻¹ Δd = λ⁻¹ (Sᴴ Q⁻¹ Δd)` for `λ > 0`. -/
theorem wri_sparse_hessian_deblur [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) (Δd : Matrix r s ℂ) {lam : ℝ} (hlam : 0 < lam) :
    Sᴴ * (S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd =
      ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd) := by
  rw [inv_penaltyDataCov_eq S hlam, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one, one_smul]

/-- Unified parametric receiver-side Hessian `S Sᴴ + ε μ_S I` (`2022_EGN.tex`, Table 1,
line 432). -/
noncomputable def parametricReceiverHessian [Fintype n] [DecidableEq r]
    (ε μS : ℝ) (S : Matrix r n ℂ) : Matrix r r ℂ :=
  S * Sᴴ + ((ε * μS : ℝ) : ℂ) • 1

theorem parametricReceiverHessian_def [Fintype n] [DecidableEq r]
    (ε μS : ℝ) (S : Matrix r n ℂ) :
    parametricReceiverHessian ε μS S = S * Sᴴ + ((ε * μS : ℝ) : ℂ) • 1 := by
  unfold parametricReceiverHessian; rfl

/-- Unified parametric EGN search direction
`Δm = ε Sᴴ (S Sᴴ + ε μ_S I)⁻¹ Δd (U Uᴴ + μ_U I)⁻¹ U` (`2022_EGN.tex`, Table 1, line 432). -/
noncomputable def parametricEGNDirection [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq r] [DecidableEq s]
    (ε μS μU : ℝ) (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) : Matrix n n ℂ :=
  (ε : ℂ) •
    (Sᴴ * ((parametricReceiverHessian ε μS S)⁻¹ * Δd * (penaltySourceHessian U μU)⁻¹) * U)

theorem parametricEGNDirection_def [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq r] [DecidableEq s]
    (ε μS μU : ℝ) (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) :
    parametricEGNDirection ε μS μU S U Δd =
      (ε : ℂ) •
        (Sᴴ * ((parametricReceiverHessian ε μS S)⁻¹ * Δd * (penaltySourceHessian U μU)⁻¹) * U) := by
  unfold parametricEGNDirection; rfl

/-- **Table 1 (`reduced` row)** (`2022_EGN.tex`, Table 1, line 437): setting `ε = 1` and
`δB = 0` yields the reduced source wavefield matrix `U` and the reduced EGN search direction
`(Sᴴ S + μ_S I)⁻¹ Sᴴ Δd U (Uᴴ U + μ_U I)⁻¹`. -/
theorem table1_reduced_instantiation [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) {μS μU : ℝ} (hμS : 0 < μS) (hμU : 0 < μU) :
    let S := receiverGreenMatrix P Δ ω m
    let δB : Matrix n s ℂ := 0
    let U := sourceWavefieldMatrix Δ ω (B + δB) m
    let Δd := dataResidualMatrix P Δ ω B D m
    U = sourceWavefieldMatrix Δ ω B m ∧
    parametricEGNDirection 1 μS μU S U Δd =
      (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹ := by
  intro S δB U Δd
  have hU : U = sourceWavefieldMatrix Δ ω B m := by
    dsimp [U, δB]
    rw [add_zero]
  refine ⟨hU, ?_⟩
  have hS_push :
      Sᴴ * (S * Sᴴ + (μS : ℂ) • 1)⁻¹ = (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ :=
    (inv_conjTranspose_mul_add_smul_mul_conjTranspose S hμS).symm
  have hU_push :
      U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹ = (U * Uᴴ + (μU : ℂ) • 1)⁻¹ * U :=
    mul_inv_conjTranspose_mul_add_smul U hμU
  rw [parametricEGNDirection_def, parametricReceiverHessian_def, penaltySourceHessian_def,
    Complex.ofReal_one, one_smul, one_mul]
  simp only [← Matrix.mul_assoc]
  rw [hS_push]
  simp only [Matrix.mul_assoc]
  rw [hU_push]

/-- **Table 1 (`penalty` row)** (`2022_EGN.tex`, Table 1, line 439): setting
`ε = λ / (λ + μ_S)` and `δB = - Sᴴ (S Sᴴ + λ I)⁻¹ Δd` yields the extended source wavefield
matrix `U_λ` and the penalty EGN search direction
`(Sᴴ Q⁻¹ S + μ_S I)⁻¹ Sᴴ Q⁻¹ Δd U_λ (U_λᴴ U_λ + μ_U I)⁻¹`. -/
theorem table1_penalty_instantiation [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) {lam μS μU : ℝ}
    (hlam : 0 < lam) (hμS : 0 < μS) (hμU : 0 < μU) :
    let S := receiverGreenMatrix P Δ ω m
    let Δd := dataResidualMatrix P Δ ω B D m
    let ε := penaltyEps lam μS
    let δB : Matrix n s ℂ := -(Sᴴ * (S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd)
    let U_lam := sourceWavefieldMatrix Δ ω (B + δB) m
    U_lam = extendedSourceWavefieldMatrix P Δ ω B D lam m ∧
    parametricEGNDirection ε μS μU S U_lam Δd =
      (Sᴴ * (penaltyDataCov S lam)⁻¹ * S + (μS : ℂ) • 1)⁻¹ *
        Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd * U_lam *
        (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹ := by
  intro S Δd ε δB U_lam
  have hterm :
      ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd) =
        Sᴴ * (S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd := by
    rw [inv_penaltyDataCov_eq S hlam, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one, one_smul]
  have hδB :
      B + δB =
        B - ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd) := by
    rw [hterm, sub_eq_add_neg]
  have hU_lam : U_lam = extendedSourceWavefieldMatrix P Δ ω B D lam m := by
    dsimp [U_lam]
    rw [hδB, extendedSourceWavefieldMatrix_def]
  refine ⟨hU_lam, ?_⟩
  have hsum_pos : 0 < lam + μS := add_pos hlam hμS
  have heps_pos : 0 < penaltyEps lam μS := div_pos hlam hsum_pos
  have hnu_pos : 0 < penaltyEps lam μS * μS := mul_pos heps_pos hμS
  have hHr_inv :
      (penaltyReceiverHessian S lam μS)⁻¹ =
        ((penaltyEps lam μS : ℝ) : ℂ) •
          (S * Sᴴ + ((penaltyEps lam μS * μS : ℝ) : ℂ) • 1)⁻¹ := by
    rw [penaltyReceiverHessian_def]
    exact (matrix_inv_ofReal_smul (inv_ne_zero heps_pos.ne')
      (isUnit_mul_conjTranspose_add_smul_one S hnu_pos)).trans (by rw [inv_inv]; rfl)
  rw [penaltyEgnDirection_eq_deblur S U_lam Δd hlam hμS hμU, hHr_inv,
    parametricEGNDirection_def, parametricReceiverHessian_def]
  dsimp only [ε]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

end SparseWRIAndTableUnification

section MultiFrequencyGSE

variable {n r s : Type*}

/-- Left-hand side of the multi-frequency generalized Sylvester equation
`∑_{ω ∈ Ω} S_ωᴴ S_ω Δm U_ωᴴ U_ω` (`2022_EGN.tex`, Section 5, Equation (41), eq. `GSE`,
line 450). -/
noncomputable def multiFreqGSESideLHS [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ) (Δm : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ ω ∈ Ω,
    (receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ * receiverGreenMatrix P Δ (ω : ℂ) m * Δm *
      ((sourceWavefieldMatrix Δ (ω : ℂ) B m)ᴴ * sourceWavefieldMatrix Δ (ω : ℂ) B m)

theorem multiFreqGSESideLHS_def [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ) (Δm : Matrix n n ℂ) :
    multiFreqGSESideLHS P Δ B m Ω Δm =
      ∑ ω ∈ Ω,
        (receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ * receiverGreenMatrix P Δ (ω : ℂ) m * Δm *
          ((sourceWavefieldMatrix Δ (ω : ℂ) B m)ᴴ * sourceWavefieldMatrix Δ (ω : ℂ) B m) := by
  unfold multiFreqGSESideLHS; rfl

/-- Right-hand side of the multi-frequency generalized Sylvester equation
`∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` (`2022_EGN.tex`, Section 5, eq. `GSE`, line 451). -/
noncomputable def multiFreqGSESideRHS [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ) : Matrix n n ℂ :=
  ∑ ω ∈ Ω,
    (receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ *
      dataResidualMatrix P Δ (ω : ℂ) B D m *
      sourceWavefieldMatrix Δ (ω : ℂ) B m

theorem multiFreqGSESideRHS_def [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ) :
    multiFreqGSESideRHS P Δ B D m Ω =
      ∑ ω ∈ Ω,
        (receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ *
          dataResidualMatrix P Δ (ω : ℂ) B D m *
          sourceWavefieldMatrix Δ (ω : ℂ) B m := by
  unfold multiFreqGSESideRHS; rfl

/-- Helper: entrywise conjugation commutes with matrix multiplication over `ℂ`. -/
private theorem matrix_mul_map_conj {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Helper: entrywise conjugation commutes with conjugate transpose over `ℂ`. -/
private theorem matrix_conjTranspose_map_conj {ι κ : Type*} (A : Matrix ι κ ℂ) :
    Aᴴ.map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- Helper: entrywise conjugation commutes with matrix inversion over `ℂ`. -/
private theorem matrix_inv_map_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (A.map (starRingEnd ℂ))⁻¹ = A⁻¹.map (starRingEnd ℂ) := by
  by_cases hA : IsUnit A
  · have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hmul : A⁻¹.map (starRingEnd ℂ) * A.map (starRingEnd ℂ) = 1 := by
      rw [← matrix_mul_map_conj, Matrix.nonsing_inv_mul A hdet]
      ext i j
      simp [Matrix.one_apply]
    exact Matrix.inv_eq_left_inv hmul
  · have hnot : ¬ IsUnit (A.map (starRingEnd ℂ)) := by
      intro hA'
      have hdet' : IsUnit (A.map (starRingEnd ℂ)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hA'
      have hmul : (A.map (starRingEnd ℂ))⁻¹.map (starRingEnd ℂ) * A = 1 := by
        have h1 :
            (A.map (starRingEnd ℂ))⁻¹.map (starRingEnd ℂ) *
              (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = 1 := by
          rw [← matrix_mul_map_conj, Matrix.nonsing_inv_mul _ hdet']
          ext i j
          simp [Matrix.one_apply]
        have hstar : (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
          ext i j; simp
        rwa [hstar] at h1
      have hdetA : IsUnit A.det :=
        isUnit_iff_exists_inv.mpr
          ⟨((A.map (starRingEnd ℂ))⁻¹.map (starRingEnd ℂ)).det,
            by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩
      exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr hdetA)
    have hdet_not : ¬ IsUnit (A.map (starRingEnd ℂ)).det :=
      fun hd => hnot ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    have hdetA_not : ¬ IsUnit A.det :=
      fun hd => hA ((Matrix.isUnit_iff_isUnit_det A).mpr hd)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet_not,
      Matrix.nonsing_inv_apply_not_isUnit _ hdetA_not]
    ext i j
    simp

/-- Helper: for real `Δ` (`Δ.map star = Δ`) and real frequency `ω : ℝ`,
`A(m)` at `-ω` equals `A(m).map star` at `ω`. -/
private theorem helmholtzMatrix_neg_freq_eq_map_star [DecidableEq n]
    (Δ : Matrix n n ℂ) (hΔ : Δ.map star = Δ) (m : n → ℝ) (ω : ℝ) :
    helmholtzMatrix Δ ((-ω : ℝ) : ℂ) m = (helmholtzMatrix Δ (ω : ℂ) m).map star := by
  ext i j
  have hΔij : starRingEnd ℂ (Δ i j) = Δ i j := congrFun (congrFun hΔ i) j
  by_cases hij : i = j
  · subst hij
    simp [helmholtzMatrix_apply, RCLike.star_def, hΔij]
  · simp [helmholtzMatrix_apply, hij, RCLike.star_def, hΔij]

/-- Conjugate symmetry `S(-ω) = S(ω).map star` of the receiver Green matrix for real `(P, Δ, m)`. -/
theorem receiverGreenMatrix_neg_freq_eq_map_star [Fintype n] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (hP : P.map star = P) (hΔ : Δ.map star = Δ) (m : n → ℝ) (ω : ℝ) :
    receiverGreenMatrix P Δ ((-ω : ℝ) : ℂ) m =
      (receiverGreenMatrix P Δ (ω : ℂ) m).map star := by
  rw [receiverGreenMatrix_def, receiverGreenMatrix_def,
    helmholtzMatrix_neg_freq_eq_map_star Δ hΔ m ω]
  change P * ((helmholtzMatrix Δ (ω : ℂ) m).map (starRingEnd ℂ))⁻¹ =
    (P * (helmholtzMatrix Δ (ω : ℂ) m)⁻¹).map (starRingEnd ℂ)
  rw [matrix_inv_map_conj, matrix_mul_map_conj]
  exact congrArg (· * _) hP.symm

/-- Conjugate symmetry `U(-ω) = U(ω).map star` of the source wavefield matrix for real
`(Δ, B, m)`. -/
theorem sourceWavefieldMatrix_neg_freq_eq_map_star [Fintype n] [DecidableEq n]
    (Δ : Matrix n n ℂ) (B : Matrix n s ℂ)
    (hΔ : Δ.map star = Δ) (hB : B.map star = B) (m : n → ℝ) (ω : ℝ) :
    sourceWavefieldMatrix Δ ((-ω : ℝ) : ℂ) B m =
      (sourceWavefieldMatrix Δ (ω : ℂ) B m).map star := by
  rw [sourceWavefieldMatrix_def, sourceWavefieldMatrix_def,
    helmholtzMatrix_neg_freq_eq_map_star Δ hΔ m ω]
  change star (((-ω : ℝ) : ℂ) ^ 2) •
      (Bᴴ * ((helmholtzMatrix Δ (ω : ℂ) m).map (starRingEnd ℂ))⁻¹ᴴ) =
    (star ((ω : ℂ) ^ 2) • (Bᴴ * (helmholtzMatrix Δ (ω : ℂ) m)⁻¹ᴴ)).map (starRingEnd ℂ)
  rw [matrix_inv_map_conj]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Complex.ofReal_neg, neg_sq, map_mul]
  rw [map_sum]
  have hBij : ∀ k : s, ∀ l : n, starRingEnd ℂ (B l k) = B l k := fun k l =>
    congrFun (congrFun hB l) k
  congr 1
  · simp [RCLike.star_def]
  · refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
    simp only [RCLike.star_def, map_mul, hBij i k, starRingEnd_self_apply]

/-- Conjugate symmetry `Δd(-ω) = Δd(ω).map star` of the data residual matrix for real
`(P, Δ, B, D, m)`. -/
theorem dataResidualMatrix_neg_freq_eq_map_star [Fintype n] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (hP : P.map star = P) (hΔ : Δ.map star = Δ) (hB : B.map star = B) (hD : D.map star = D)
    (m : n → ℝ) (ω : ℝ) :
    dataResidualMatrix P Δ ((-ω : ℝ) : ℂ) B D m =
      (dataResidualMatrix P Δ (ω : ℂ) B D m).map star := by
  rw [dataResidualMatrix_def, dataResidualMatrix_def, forwardMatrix_def, forwardMatrix_def,
    helmholtzMatrix_neg_freq_eq_map_star Δ hΔ m ω]
  change P * ((helmholtzMatrix Δ (ω : ℂ) m).map (starRingEnd ℂ))⁻¹ * B - D =
    (P * (helmholtzMatrix Δ (ω : ℂ) m)⁻¹ * B - D).map (starRingEnd ℂ)
  rw [matrix_inv_map_conj]
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
  have hDij : starRingEnd ℂ (D i j) = D i j := congrFun (congrFun hD i) j
  rw [hDij]
  congr 1
  have hmul :
      P * ((helmholtzMatrix Δ (ω : ℂ) m)⁻¹).map (starRingEnd ℂ) * B =
        (P * (helmholtzMatrix Δ (ω : ℂ) m)⁻¹ * B).map (starRingEnd ℂ) := by
    rw [matrix_mul_map_conj, matrix_mul_map_conj]
    exact (congrArg (fun X => X * (helmholtzMatrix Δ (ω : ℂ) m)⁻¹.map (starRingEnd ℂ) * B)
      hP.symm).trans
      (congrArg (fun Y => P.map (starRingEnd ℂ) *
        (helmholtzMatrix Δ (ω : ℂ) m)⁻¹.map (starRingEnd ℂ) * Y) hB.symm)
  exact congrFun (congrFun hmul i) j

/-- **Section 5 Equation (41) conjugate invariance** (`2022_EGN.tex`, lines 451–455):
when `Ω` is symmetric (`∀ ω ∈ Ω, -ω ∈ Ω`) and `(P, Δ, B, D, m)` are real, the right-hand side
`∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` of the multi-frequency generalized Sylvester equation is invariant
under entrywise complex conjugation. -/
theorem multiFreqGSESideRHS_conj_eq_of_neg_mem [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (hP : P.map star = P) (hΔ : Δ.map star = Δ) (hB : B.map star = B) (hD : D.map star = D)
    (m : n → ℝ) (Ω : Finset ℝ) (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) :
    (multiFreqGSESideRHS P Δ B D m Ω).map star = multiFreqGSESideRHS P Δ B D m Ω := by
  let T : ℝ → Matrix n n ℂ := fun ω =>
    (receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ *
      dataResidualMatrix P Δ (ω : ℂ) B D m *
      sourceWavefieldMatrix Δ (ω : ℂ) B m
  have hT_neg : ∀ ω : ℝ, T (-ω) = (T ω).map star := by
    intro ω
    dsimp [T]
    rw [receiverGreenMatrix_neg_freq_eq_map_star P Δ hP hΔ m ω,
      dataResidualMatrix_neg_freq_eq_map_star P Δ B D hP hΔ hB hD m ω,
      sourceWavefieldMatrix_neg_freq_eq_map_star Δ B hΔ hB m ω]
    change ((receiverGreenMatrix P Δ (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
        (dataResidualMatrix P Δ (ω : ℂ) B D m).map (starRingEnd ℂ) *
        (sourceWavefieldMatrix Δ (ω : ℂ) B m).map (starRingEnd ℂ) =
      (T ω).map (starRingEnd ℂ)
    rw [← matrix_conjTranspose_map_conj, ← matrix_mul_map_conj, ← matrix_mul_map_conj]
  have hmap_sum : (∑ ω ∈ Ω, T ω).map star = ∑ ω ∈ Ω, (T ω).map star := by
    ext i j
    simp [Matrix.sum_apply]
  change (∑ ω ∈ Ω, T ω).map star = ∑ ω ∈ Ω, T ω
  rw [hmap_sum]
  simp_rw [← hT_neg]
  exact Finset.sum_bij (fun ω _ => -ω) (fun ω hω => hΩ ω hω)
    (fun _ _ _ _ h => neg_injective h)
    (fun ω hω => ⟨-ω, hΩ ω hω, neg_neg ω⟩)
    (fun _ _ => rfl)

/-- **Section 5 Equation (41) real-valuedness** (`2022_EGN.tex`, line 455): over a symmetric
frequency set `Ω = -Ω` with real acquisition/medium operators, every entry of the multi-frequency
generalized Sylvester right-hand side `∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` has zero imaginary part. -/
theorem multiFreqGSESideRHS_im_eq_zero_of_symm [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (hP : P.map star = P) (hΔ : Δ.map star = Δ) (hB : B.map star = B) (hD : D.map star = D)
    (m : n → ℝ) (Ω : Finset ℝ) (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) (j k : n) :
    (multiFreqGSESideRHS P Δ B D m Ω j k).im = 0 := by
  have hconj := congrFun (congrFun
    (multiFreqGSESideRHS_conj_eq_of_neg_mem P Δ B D hP hΔ hB hD m Ω hΩ) j) k
  exact Complex.conj_eq_iff_im.mp hconj

/-- Single-frequency EGN matrix update at real frequency `ω : ℝ` (`2022_EGN.tex`, Section 5,
line 456). -/
noncomputable def singleFreqEgnUpdate [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (μS μU : ℝ) (m : n → ℝ) (ω : ℝ) : Matrix n n ℂ :=
  let S := receiverGreenMatrix P Δ (ω : ℂ) m
  let U := sourceWavefieldMatrix Δ (ω : ℂ) B m
  let Δd := dataResidualMatrix P Δ (ω : ℂ) B D m
  (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹

/-- **Section 5 symmetric-frequency EGN update reality** (`2022_EGN.tex`, line 456): summing the
single-frequency EGN updates `Δm_ω` over a symmetric frequency set `Ω = -Ω` automatically
produces a matrix with zero imaginary part. -/
theorem multiFreqEgnUpdate_im_eq_zero_of_symm [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ)
    (hP : P.map star = P) (hΔ : Δ.map star = Δ) (hB : B.map star = B) (hD : D.map star = D)
    (μS μU : ℝ) (m : n → ℝ) (Ω : Finset ℝ) (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) (j k : n) :
    ((∑ ω ∈ Ω, singleFreqEgnUpdate P Δ B D μS μU m ω) j k).im = 0 := by
  have hneg : ∀ ω : ℝ,
      singleFreqEgnUpdate P Δ B D μS μU m (-ω) =
        (singleFreqEgnUpdate P Δ B D μS μU m ω).map star := by
    intro ω
    dsimp [singleFreqEgnUpdate]
    rw [receiverGreenMatrix_neg_freq_eq_map_star P Δ hP hΔ m ω,
      sourceWavefieldMatrix_neg_freq_eq_map_star Δ B hΔ hB m ω,
      dataResidualMatrix_neg_freq_eq_map_star P Δ B D hP hΔ hB hD m ω]
    have h1 :
        ((receiverGreenMatrix P Δ (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
            (receiverGreenMatrix P Δ (ω : ℂ) m).map (starRingEnd ℂ) + (μS : ℂ) • 1 =
          ((receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ *
            receiverGreenMatrix P Δ (ω : ℂ) m + (μS : ℂ) • 1).map (starRingEnd ℂ) := by
      rw [← matrix_conjTranspose_map_conj,
        ← matrix_mul_map_conj (receiverGreenMatrix P Δ (ω : ℂ) m)ᴴ
          (receiverGreenMatrix P Δ (ω : ℂ) m)]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_add, map_mul, Complex.conj_ofReal, Matrix.one_apply]
      split_ifs <;> simp
    have h2 :
        ((sourceWavefieldMatrix Δ (ω : ℂ) B m).map (starRingEnd ℂ))ᴴ *
            (sourceWavefieldMatrix Δ (ω : ℂ) B m).map (starRingEnd ℂ) + (μU : ℂ) • 1 =
          ((sourceWavefieldMatrix Δ (ω : ℂ) B m)ᴴ *
            sourceWavefieldMatrix Δ (ω : ℂ) B m + (μU : ℂ) • 1).map (starRingEnd ℂ) := by
      rw [← matrix_conjTranspose_map_conj,
        ← matrix_mul_map_conj (sourceWavefieldMatrix Δ (ω : ℂ) B m)ᴴ
          (sourceWavefieldMatrix Δ (ω : ℂ) B m)]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_add, map_mul, Complex.conj_ofReal, Matrix.one_apply]
      split_ifs <;> simp
    change (((receiverGreenMatrix P Δ (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
          (receiverGreenMatrix P Δ (ω : ℂ) m).map (starRingEnd ℂ) + (μS : ℂ) • 1)⁻¹ *
        ((receiverGreenMatrix P Δ (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
        (dataResidualMatrix P Δ (ω : ℂ) B D m).map (starRingEnd ℂ) *
        (sourceWavefieldMatrix Δ (ω : ℂ) B m).map (starRingEnd ℂ) *
        (((sourceWavefieldMatrix Δ (ω : ℂ) B m).map (starRingEnd ℂ))ᴴ *
          (sourceWavefieldMatrix Δ (ω : ℂ) B m).map (starRingEnd ℂ) + (μU : ℂ) • 1)⁻¹ =
      (singleFreqEgnUpdate P Δ B D μS μU m ω).map (starRingEnd ℂ)
    rw [h1, h2, matrix_inv_map_conj, matrix_inv_map_conj, ← matrix_conjTranspose_map_conj,
      ← matrix_mul_map_conj, ← matrix_mul_map_conj, ← matrix_mul_map_conj,
      ← matrix_mul_map_conj]
    rfl
  have hmap_sum :
      (∑ ω ∈ Ω, singleFreqEgnUpdate P Δ B D μS μU m ω).map star =
        ∑ ω ∈ Ω, (singleFreqEgnUpdate P Δ B D μS μU m ω).map star := by
    ext a b
    simp [Matrix.sum_apply]
  have hsum_eq :
      (∑ ω ∈ Ω, singleFreqEgnUpdate P Δ B D μS μU m ω).map star =
        ∑ ω ∈ Ω, singleFreqEgnUpdate P Δ B D μS μU m ω := by
    rw [hmap_sum]
    simp_rw [← hneg]
    exact Finset.sum_bij (fun ω _ => -ω) (fun ω hω => hΩ ω hω)
      (fun _ _ _ _ h => neg_injective h)
      (fun ω hω => ⟨-ω, hΩ ω hω, neg_neg ω⟩)
      (fun _ _ => rfl)
  exact Complex.conj_eq_iff_im.mp (congrFun (congrFun hsum_eq j) k)

end MultiFrequencyGSE

end Papers.arxiv_2302_04124
