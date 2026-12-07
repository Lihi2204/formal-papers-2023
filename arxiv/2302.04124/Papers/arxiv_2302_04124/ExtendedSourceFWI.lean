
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

public import Papers.arxiv_2302_04124.PenaltyCovariance

/-!
# Extended-Source FWI and Multi-Frequency Generalized Sylvester Equation

This module formalizes Section 4 ("Application of EGN to extended source FWI", Equations (31)–(40)
and Table 1) and Section 5 Equation (41) (`GSE`, lines 501–506) of Ali Gholami, *An extended
Gauss-Newton method for full waveform inversion* (`arXiv:2302.04124v2`):

- **Equations (31)–(32)** (re-exported from `PenaltyCovariance.lean`):
  variable-projection penalty covariance `Q(m) = β⁻¹ S Sᴴ + I`, weighted misfit `E_β(m)`,
  positivity for `β > 0`, and convergence `Q(m) → I`, `E_β(m) → E(m)` as `β → ∞`.
- **Equations (34a)–(34b), (36)** (`wriWavefieldObj`, `extendedSourcePerturb`,
  `extendedWavefield`, `helmholtzMatrix_mulVec_extendedWavefield`,
  `extendedWavefield_isGlobalMin_wriWavefieldObj`, `extendedSourceWavefieldMatrix`):
  variational characterization of the extended wavefield `u_s^β` as the unique global minimizer of
  the WRI penalty functional `‖P u - d_s‖₂² + β ‖A(m) u - b_s‖₂²`, source-extended Helmholtz
  equation `A u_s^β = b_s - β⁻¹ Sᴴ Q⁻¹ δd_s`, and extended source wavefield matrix `U_β`.
- **Equations (33), (35), (37)–(40)** (`penaltyGnGradientVec`, `penaltyGnHessianMatrix`,
  `penaltyGaussNewton_system_iff_diag_eq`, `penaltyEgnDirection_eq_deblur`,
  `tendsto_penaltyEgnDirection_atTop`):
  penalty Gauss-Newton system, equivalence with `[Sᴴ Q⁻¹ S diag(δm) U_βᴴ U_β]_{jj} =
  [Sᴴ Q⁻¹ Δd U_β]_{jj}`, closed-form Guttman/Woodbury deblurring solution for `Δm`, and
  convergence to the reduced EGN search direction as `β → ∞`.
- **Sparse WRI Hessian & Table 1** (`wri_sparse_hessian_deblur`, `wri_sparse_hessian_egn_direction`,
  `parametricReceiverHessian`, `parametricEGNDirection`, `table1_reduced_instantiation`,
  `table1_penalty_instantiation`):
  sparse WRI receiver-side Hessian reduction `H_r = S Sᴴ + β I` and unified parameterization of
  the reduced and penalty EGN methods.
- **Section 5 Equation (41)** (`multiFreqGSESideLHS`, `multiFreqGSESideRHS`,
  `multiFreqGSESideRHS_im_eq_zero_of_symm`, `multiFreqGSE_solution_im_eq_zero_of_symm`,
  `multiFreqEgnUpdate_im_eq_zero_of_symm`):
  multi-frequency generalized Sylvester equation with frequency-dependent conjugate-symmetric
  operators `(P_ω, Δ_ω, B_ω, D_ω)` and automatic reality over symmetric frequency sets `Ω = -Ω`.
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix Filter
open scoped Matrix RCLike ComplexOrder Topology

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

section ExtendedWavefieldVariational

variable {n r : Type*}

/-- Wavefield reconstruction inversion (WRI) penalty functional
`‖P u - d_i‖₂² + β ‖A(m) u - b_i‖₂²` (`EGN_final_2024.tex`, Section 4, eq. `extended_u`,
line 434). -/
noncomputable def wriWavefieldObj [Fintype n] [Fintype r] (P : Matrix r n ℂ) (A : Matrix n n ℂ)
    (b : n → ℂ) (d : r → ℂ) (lam : ℝ) (u : n → ℂ) : ℝ :=
  vecNormSq (P *ᵥ u - d) + lam * vecNormSq (A *ᵥ u - b)

theorem wriWavefieldObj_def [Fintype n] [Fintype r] (P : Matrix r n ℂ) (A : Matrix n n ℂ)
    (b : n → ℂ) (d : r → ℂ) (lam : ℝ) (u : n → ℂ) :
    wriWavefieldObj P A b d lam u = vecNormSq (P *ᵥ u - d) + lam * vecNormSq (A *ᵥ u - b) := by
  unfold wriWavefieldObj; rfl

/-- Extended source perturbation `δb_i = - β⁻¹ Sᴴ Q⁻¹ δd_i` (`EGN_final_2024.tex`, eq. `ue_2`,
line 435, and Table 1). -/
noncomputable def extendedSourcePerturb [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) (lam : ℝ) (δd : r → ℂ) : n → ℂ :=
  -(((lam⁻¹ : ℝ) : ℂ) • (Sᴴ *ᵥ ((penaltyDataCov S lam)⁻¹ *ᵥ δd)))

theorem extendedSourcePerturb_def [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) (lam : ℝ) (δd : r → ℂ) :
    extendedSourcePerturb S lam δd =
      -(((lam⁻¹ : ℝ) : ℂ) • (Sᴴ *ᵥ ((penaltyDataCov S lam)⁻¹ *ᵥ δd))) := by
  unfold extendedSourcePerturb; rfl

/-- Equivalent damped-Gramian form of the extended source perturbation for `β > 0`:
`δb_i = - Sᴴ (S Sᴴ + β I)⁻¹ δd_i` (`EGN_final_2024.tex`, Table 1, line 491). -/
theorem extendedSourcePerturb_eq [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) {lam : ℝ} (hlam : 0 < lam) (δd : r → ℂ) :
    extendedSourcePerturb S lam δd =
      -(Sᴴ *ᵥ ((S * Sᴴ + (lam : ℂ) • 1)⁻¹ *ᵥ δd)) := by
  rw [extendedSourcePerturb_def, inv_penaltyDataCov_eq S hlam, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne',
    Complex.ofReal_one, one_smul]

/-- Extended wavefield `u_i^β = A(m)⁻¹ (b_i + δb_i)` (`EGN_final_2024.tex`, eqs. `extended_u` and
`ue_2`, lines 434–435). -/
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

/-- **Equation (34b)** (`EGN_final_2024.tex`, eq. `ue_2`, line 435): the extended wavefield solves
the source-extended Helmholtz equation `A(m) u_i^β = b_i - β⁻¹ Sᴴ Q⁻¹ δd_i`. -/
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

/-- Normal equation satisfied by the extended wavefield `u_i^β` for `β > 0`:
`(Pᴴ P + β Aᴴ A) u_i^β = Pᴴ d_i + β Aᴴ b_i`. -/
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

/-- **Equation (34a)** (`EGN_final_2024.tex`, eq. `extended_u`, line 434): for `β > 0` and
invertible `A(m)`, the extended wavefield `u_i^β` is the unique global minimizer of the WRI penalty
objective `u ↦ ‖P u - d_i‖₂² + β ‖A(m) u - b_i‖₂²` over all `u : n → ℂ`. -/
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

/-- **Equation (36)** (`EGN_final_2024.tex`, line 445): extended source-side wavefield matrix
`U_β = ω² [B - β⁻¹ Sᴴ Q⁻¹ Δd]ᴴ A⁻ᴴ` whose rows are the conjugate-scaled extended wavefields
`u_i^β`. -/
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

/-- Entrywise relation `(U_β)_{ij} = star(ω²) star((u_i^β)_j)` (`EGN_final_2024.tex`, line 445). -/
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

/-- Extended-wavefield single-source Jacobian matrix `(J_i^β)_{kj} = - ω² S_{kj} u_{i,j}^β`
(`EGN_final_2024.tex`, Section 4, line 431). -/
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

/-- Penalty Gauss-Newton gradient vector `∑_{i=1}^{N_s} (J_i^β)ᴴ Q⁻¹ δd_i`
(`EGN_final_2024.tex`, eq. `Gauss_Newton_WRI`, line 429). -/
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

/-- Penalty Gauss-Newton Hessian matrix `∑_{i=1}^{N_s} (J_i^β)ᴴ Q⁻¹ J_i^β`
(`EGN_final_2024.tex`, eq. `Gauss_Newton_WRI`, line 429). -/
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
`[∑_i (J_i^β)ᴴ Q⁻¹ δd_i]_j = - [Sᴴ Q⁻¹ Δd U_β]_{jj}` (`EGN_final_2024.tex`, line 440). -/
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
`∑_i (J_i^β)ᴴ Q⁻¹ J_i^β = (Sᴴ Q⁻¹ S) ⊙ (U_βᴴ U_β)ᵀ`. -/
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

/-- **Equation (35)** (`EGN_final_2024.tex`, eq. `Extended_GN_diag_pemalty`, line 440):
`δm` solves the penalty Gauss-Newton system `(∑_i (J_i^β)ᴴ Q⁻¹ J_i^β) δm = - ∑_i (J_i^β)ᴴ Q⁻¹ δd_i`
if and only if `[Sᴴ Q⁻¹ S diag(δm) U_βᴴ U_β]_{jj} = [Sᴴ Q⁻¹ Δd U_β]_{jj}` for all `j`. -/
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

/-- Effective damping ratio `ε = β / (β + μ_S)` (`EGN_final_2024.tex`, Section 4, line 463). -/
noncomputable def penaltyEps (lam μS : ℝ) : ℝ :=
  lam / (lam + μS)

theorem penaltyEps_def (lam μS : ℝ) :
    penaltyEps lam μS = lam / (lam + μS) := by
  unfold penaltyEps; rfl

/-- Receiver-side Hessian matrix `H_r = ε⁻¹ (S Sᴴ + ε μ_S I)` so that
`H_r⁻¹ = ε (S Sᴴ + ε μ_S I)⁻¹` in `Δd^e = H_r⁻¹ Δd H_s⁻¹` (`EGN_final_2024.tex`, eqs.
`deblur_penalty`–`Hrs_penalty`, lines 456–462, and Table 1, line 484). -/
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

/-- Source-side Hessian matrix `H_s = U_β U_βᴴ + μ_U I` (`EGN_final_2024.tex`, eq. `Hrs_penalty`,
line 461). -/
noncomputable def penaltySourceHessian [Fintype n] [DecidableEq s]
    (U_lam : Matrix s n ℂ) (μU : ℝ) : Matrix s s ℂ :=
  U_lam * U_lamᴴ + (μU : ℂ) • 1

theorem penaltySourceHessian_def [Fintype n] [DecidableEq s]
    (U_lam : Matrix s n ℂ) (μU : ℝ) :
    penaltySourceHessian U_lam μU = U_lam * U_lamᴴ + (μU : ℂ) • 1 := by
  unfold penaltySourceHessian; rfl

/-- **Equations (37)–(40)** (`EGN_final_2024.tex`, eqs. `Delta_m_redp`–`Hrs_penalty`,
lines 449–463): for `β > 0`, `μ_S > 0`, and `μ_U > 0`, the damped penalty EGN solution reduces via
the Guttman push-through identity to `Δm = Sᴴ (H_r⁻¹ Δd H_s⁻¹) U_β`. -/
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

/-- `1 × 1` witness confirming that `H_r⁻¹` in Equations (39)–(40) (`deblur_penalty`–
`Hrs_penalty`, lines 456–462) carries `ε = β / (β + μ_S)` in the numerator
(`H_r = ε⁻¹ (S Sᴴ + ε μ_S I)`), matching Table 1 (line 484), rather than `ε⁻¹`. -/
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
    simp [penaltyDataCov_apply, S, lam]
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

/-- As `β → ∞`, `ε = β / (β + μ_S) → 1` (`EGN_final_2024.tex`, Section 4, line 464). -/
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

/-- As `β → ∞`, the extended source wavefield matrix `U_β` converges to the reduced source
wavefield matrix `U` (`EGN_final_2024.tex`, Section 4, line 464). -/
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

/-- **Equations (38)–(40) asymptotic limit** (`EGN_final_2024.tex`, Section 4, line 464): for
`μ_S > 0` and `μ_U > 0`, as `β → ∞`, the penalty EGN search direction converges to the reduced EGN
search direction `(Sᴴ S + μ_S I)⁻¹ Sᴴ Δd U (Uᴴ U + μ_U I)⁻¹`. -/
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

/-- **Sparse WRI Hessian remark** (`EGN_final_2024.tex`, Section 4, line 466): under the sparse
WRI Gauss-Newton Hessian approximation `H_r = S Sᴴ + β I`, the receiver-side deblurred residual
satisfies `Sᴴ H_r⁻¹ Δd = β⁻¹ (Sᴴ Q⁻¹ Δd)` for `β > 0`. -/
theorem wri_sparse_hessian_deblur [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix r n ℂ) (Δd : Matrix r s ℂ) {lam : ℝ} (hlam : 0 < lam) :
    Sᴴ * (S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd =
      ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd) := by
  rw [inv_penaltyDataCov_eq S hlam, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one, one_smul]

/-- **Sparse WRI extended search direction equivalence** (`EGN_final_2024.tex`, Section 4,
line 466): replacing `Sᴴ Q⁻¹ S` in the penalty EGN system with the sparse WRI approximation
`β I` yields the damped system `(β I) Δm (U_βᴴ U_β + μ_U I) = Sᴴ Q⁻¹ Δd U_β` if and only if
`Δm = Sᴴ (H_r⁻¹ Δd H_s⁻¹) U_β` with modified receiver-side Hessian `H_r = S Sᴴ + β I` and
source-side Hessian `H_s = U_β U_βᴴ + μ_U I`. -/
theorem wri_sparse_hessian_egn_direction [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U_lam : Matrix s n ℂ) (Δd : Matrix r s ℂ)
    {lam μU : ℝ} (hlam : 0 < lam) (hμU : 0 < μU) (Δm : Matrix n n ℂ) :
    ((lam : ℂ) • (1 : Matrix n n ℂ)) * Δm * (U_lamᴴ * U_lam + (μU : ℂ) • 1) =
      Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd * U_lam ↔
    Δm = Sᴴ * ((S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd *
      (U_lam * U_lamᴴ + (μU : ℂ) • 1)⁻¹) * U_lam := by
  have hU_det : IsUnit (U_lamᴴ * U_lam + (μU : ℂ) • (1 : Matrix n n ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_add_smul_one U_lam hμU)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_mul_assoc]
  have hrhs :
      Sᴴ * ((S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd * (U_lam * U_lamᴴ + (μU : ℂ) • 1)⁻¹) * U_lam =
        ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd * U_lam) *
          (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹ := by
    calc Sᴴ * ((S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd * (U_lam * U_lamᴴ + (μU : ℂ) • 1)⁻¹) * U_lam
        = (Sᴴ * (S * Sᴴ + (lam : ℂ) • 1)⁻¹ * Δd) *
            ((U_lam * U_lamᴴ + (μU : ℂ) • 1)⁻¹ * U_lam) := by simp only [Matrix.mul_assoc]
      _ = (((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd)) *
            (U_lam * (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹) := by
          have hpt : (U_lam * U_lamᴴ + (μU : ℂ) • 1)⁻¹ * U_lam =
              U_lam * (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹ := by
            simpa [RCLike.ofReal_eq_complex_ofReal] using
              (mul_inv_conjTranspose_mul_add_smul (𝕜 := ℂ) U_lam hμU).symm
          rw [wri_sparse_hessian_deblur S Δd hlam, hpt]
      _ = _ := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [hrhs]
  constructor
  · intro h
    have h1 : Δm * (U_lamᴴ * U_lam + (μU : ℂ) • 1) =
        ((lam⁻¹ : ℝ) : ℂ) • (Sᴴ * (penaltyDataCov S lam)⁻¹ * Δd * U_lam) := by
      have h' := congrArg (fun X => ((lam⁻¹ : ℝ) : ℂ) • X) h
      rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne',
        Complex.ofReal_one, one_smul] at h'
    have h2 := congrArg (fun X => X * (U_lamᴴ * U_lam + (μU : ℂ) • 1)⁻¹) h1
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU_det, Matrix.mul_one] at h2
  · intro h
    rw [h, Matrix.mul_assoc _ _ (U_lamᴴ * U_lam + (μU : ℂ) • 1),
      Matrix.nonsing_inv_mul _ hU_det, Matrix.mul_one, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hlam.ne', Complex.ofReal_one, one_smul]

/-- Unified parametric receiver-side Hessian `S Sᴴ + ε μ_S I` (`EGN_final_2024.tex`, Table 1,
line 484). -/
noncomputable def parametricReceiverHessian [Fintype n] [DecidableEq r]
    (ε μS : ℝ) (S : Matrix r n ℂ) : Matrix r r ℂ :=
  S * Sᴴ + ((ε * μS : ℝ) : ℂ) • 1

theorem parametricReceiverHessian_def [Fintype n] [DecidableEq r]
    (ε μS : ℝ) (S : Matrix r n ℂ) :
    parametricReceiverHessian ε μS S = S * Sᴴ + ((ε * μS : ℝ) : ℂ) • 1 := by
  unfold parametricReceiverHessian; rfl

/-- Unified parametric EGN search direction
`Δm = ε Sᴴ (S Sᴴ + ε μ_S I)⁻¹ Δd (U Uᴴ + μ_U I)⁻¹ U` (`EGN_final_2024.tex`, Table 1, line 484). -/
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

/-- **Table 1 (`reduced` row)** (`EGN_final_2024.tex`, Table 1, line 489): setting `ε = 1` and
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

/-- **Table 1 (`penalty` row)** (`EGN_final_2024.tex`, Table 1, line 491): setting
`ε = β / (β + μ_S)` and `δB = - Sᴴ (S Sᴴ + β I)⁻¹ Δd` yields the extended source wavefield
matrix `U_β` and the penalty EGN search direction
`(Sᴴ Q⁻¹ S + μ_S I)⁻¹ Sᴴ Q⁻¹ Δd U_β (U_βᴴ U_β + μ_U I)⁻¹`. -/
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
`∑_{ω ∈ Ω} S_ωᴴ S_ω Δm U_ωᴴ U_ω` with frequency-dependent operators `(P_ω, Δ_ω, B_ω)`
(`EGN_final_2024.tex`, Section 5, Equation (41), eq. `GSE`, lines 502–506). -/
noncomputable def multiFreqGSESideLHS [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ) (Δm : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ ω ∈ Ω,
    (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
      receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * Δm *
      ((sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ *
        sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)

theorem multiFreqGSESideLHS_def [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ) (Δm : Matrix n n ℂ) :
    multiFreqGSESideLHS P Δ B m Ω Δm =
      ∑ ω ∈ Ω,
        (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
          receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * Δm *
          ((sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ *
            sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m) := by
  unfold multiFreqGSESideLHS; rfl

/-- Right-hand side of the multi-frequency generalized Sylvester equation
`∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` with frequency-dependent operators `(P_ω, Δ_ω, B_ω, D_ω)`
(`EGN_final_2024.tex`, Section 5, Equation (41), eq. `GSE`, lines 502–506). -/
noncomputable def multiFreqGSESideRHS [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (m : n → ℝ) (Ω : Finset ℝ) : Matrix n n ℂ :=
  ∑ ω ∈ Ω,
    (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
      dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m *
      sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m

theorem multiFreqGSESideRHS_def [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (m : n → ℝ) (Ω : Finset ℝ) :
    multiFreqGSESideRHS P Δ B D m Ω =
      ∑ ω ∈ Ω,
        (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
          dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m *
          sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m := by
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
  have hdet_map : (A.map (starRingEnd ℂ)).det = star A.det := by
    simp [Matrix.det_apply']
  by_cases hdet : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [← matrix_mul_map_conj, Matrix.nonsing_inv_mul A hdet]
    ext i j; simp [Matrix.one_apply]
  · have hdet' : ¬ IsUnit (A.map (starRingEnd ℂ)).det := by
      rw [hdet_map]
      intro h; exact hdet (by simpa using h.map (starRingEnd ℂ))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet',
      Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    ext i j; simp

/-- Helper: entrywise conjugation commutes with symmetric finite sums over `Ω = -Ω`. -/
private theorem finset_sum_map_conj_eq_of_symm {ι : Type*}
    (T : ℝ → Matrix ι ι ℂ) (Ω : Finset ℝ) (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω)
    (hT : ∀ ω ∈ Ω, T (-ω) = (T ω).map star) :
    (∑ ω ∈ Ω, T ω).map star = ∑ ω ∈ Ω, T ω := by
  have hmap : (∑ ω ∈ Ω, T ω).map star = ∑ ω ∈ Ω, (T ω).map star := by
    ext i j; simp [Matrix.sum_apply]
  rw [hmap]
  calc
    ∑ ω ∈ Ω, (T ω).map star = ∑ ω ∈ Ω, T (-ω) :=
      Finset.sum_congr rfl fun ω hω => (hT ω hω).symm
    _ = ∑ ω ∈ Ω, T ω :=
      Finset.sum_bij (fun ω _ => -ω) (fun ω hω => hΩ ω hω) (fun _ _ _ _ h => neg_injective h)
        (fun ω hω => ⟨-ω, hΩ ω hω, neg_neg ω⟩) fun _ _ => rfl

/-- Helper: conjugation commutes with `Xᴴ * X + (μ : ℂ) • 1` for real `μ`. -/
private theorem gram_add_smul_map_conj {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (X : Matrix κ ι ℂ) (μ : ℝ) :
    (X.map (starRingEnd ℂ))ᴴ * X.map (starRingEnd ℂ) + (μ : ℂ) • 1 =
      (Xᴴ * X + (μ : ℂ) • 1).map (starRingEnd ℂ) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Helper: for conjugate-symmetric `Δ(-ω) = (Δ ω).map star` and real model `m : n → ℝ`,
`A_{-ω}(m) = (A_ω(m)).map star`. -/
private theorem helmholtzMatrix_neg_freq_eq_map_star [DecidableEq n]
    (Δ : ℝ → Matrix n n ℂ) (ω : ℝ) (hΔ : Δ (-ω) = (Δ ω).map star) (m : n → ℝ) :
    helmholtzMatrix (Δ (-ω)) ((-ω : ℝ) : ℂ) m =
      (helmholtzMatrix (Δ ω) (ω : ℂ) m).map star := by
  ext i j
  have hΔij : Δ (-ω) i j = star (Δ ω i j) := congrFun (congrFun hΔ i) j
  by_cases hij : i = j
  · subst hij; simp [helmholtzMatrix_apply, hΔij, RCLike.star_def]
  · simp [helmholtzMatrix_apply, hij, hΔij, RCLike.star_def]

/-- Conjugate symmetry `S_{-ω} = S_ω.map star` of the frequency-dependent receiver Green
matrix when `P(-ω) = (P ω).map star` and `Δ(-ω) = (Δ ω).map star`. -/
theorem receiverGreenMatrix_neg_freq_eq_map_star [Fintype n] [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (ω : ℝ)
    (hP : P (-ω) = (P ω).map star) (hΔ : Δ (-ω) = (Δ ω).map star) (m : n → ℝ) :
    receiverGreenMatrix (P (-ω)) (Δ (-ω)) ((-ω : ℝ) : ℂ) m =
      (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m).map star := by
  rw [receiverGreenMatrix_def, receiverGreenMatrix_def,
    helmholtzMatrix_neg_freq_eq_map_star Δ ω hΔ m, hP]
  change (P ω).map (starRingEnd ℂ) *
      ((helmholtzMatrix (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ))⁻¹ =
    (P ω * (helmholtzMatrix (Δ ω) (ω : ℂ) m)⁻¹).map (starRingEnd ℂ)
  rw [matrix_inv_map_conj, matrix_mul_map_conj]

/-- Conjugate symmetry `U_{-ω} = U_ω.map star` of the frequency-dependent source wavefield
matrix when `Δ(-ω) = (Δ ω).map star` and `B(-ω) = (B ω).map star`. -/
theorem sourceWavefieldMatrix_neg_freq_eq_map_star [Fintype n] [DecidableEq n]
    (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ) (ω : ℝ)
    (hΔ : Δ (-ω) = (Δ ω).map star) (hB : B (-ω) = (B ω).map star) (m : n → ℝ) :
    sourceWavefieldMatrix (Δ (-ω)) ((-ω : ℝ) : ℂ) (B (-ω)) m =
      (sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m).map star := by
  rw [sourceWavefieldMatrix_def, sourceWavefieldMatrix_def,
    helmholtzMatrix_neg_freq_eq_map_star Δ ω hΔ m, hB]
  change star (((-ω : ℝ) : ℂ) ^ 2) •
      (((B ω).map (starRingEnd ℂ))ᴴ *
        ((helmholtzMatrix (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ))⁻¹ᴴ) =
    (star ((ω : ℂ) ^ 2) •
      ((B ω)ᴴ * (helmholtzMatrix (Δ ω) (ω : ℂ) m)⁻¹ᴴ)).map (starRingEnd ℂ)
  rw [matrix_inv_map_conj]
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]

/-- Conjugate symmetry `Δd_{-ω} = Δd_ω.map star` of the frequency-dependent data residual
matrix when `P, Δ, B, D` satisfy conjugate symmetry at `ω`. -/
theorem dataResidualMatrix_neg_freq_eq_map_star [Fintype n] [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (ω : ℝ)
    (hP : P (-ω) = (P ω).map star) (hΔ : Δ (-ω) = (Δ ω).map star)
    (hB : B (-ω) = (B ω).map star) (hD : D (-ω) = (D ω).map star) (m : n → ℝ) :
    dataResidualMatrix (P (-ω)) (Δ (-ω)) ((-ω : ℝ) : ℂ) (B (-ω)) (D (-ω)) m =
      (dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m).map star := by
  rw [dataResidualMatrix_def, dataResidualMatrix_def, forwardMatrix_def, forwardMatrix_def,
    helmholtzMatrix_neg_freq_eq_map_star Δ ω hΔ m, hP, hB, hD]
  change (P ω).map (starRingEnd ℂ) *
      ((helmholtzMatrix (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ))⁻¹ *
      (B ω).map (starRingEnd ℂ) - (D ω).map (starRingEnd ℂ) =
    (P ω * (helmholtzMatrix (Δ ω) (ω : ℂ) m)⁻¹ * B ω - D ω).map (starRingEnd ℂ)
  rw [matrix_inv_map_conj, ← matrix_mul_map_conj, ← matrix_mul_map_conj]
  ext i j; simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]

/-- **Section 5 Equation (41) conjugate invariance** (`EGN_final_2024.tex`, lines 501–506):
when `Ω` is symmetric (`∀ ω ∈ Ω, -ω ∈ Ω`) and the frequency-dependent complex operators
`(P_ω, Δ_ω, B_ω, D_ω)` satisfy conjugate symmetry `X(-ω) = (X ω).map star` on `Ω`, the
right-hand side `∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` of the multi-frequency generalized Sylvester equation
is invariant under entrywise complex conjugation. -/
theorem multiFreqGSESideRHS_conj_eq_of_neg_mem [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (m : n → ℝ) (Ω : Finset ℝ)
    (hP : ∀ ω ∈ Ω, P (-ω) = (P ω).map star)
    (hΔ : ∀ ω ∈ Ω, Δ (-ω) = (Δ ω).map star)
    (hB : ∀ ω ∈ Ω, B (-ω) = (B ω).map star)
    (hD : ∀ ω ∈ Ω, D (-ω) = (D ω).map star)
    (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) :
    (multiFreqGSESideRHS P Δ B D m Ω).map star = multiFreqGSESideRHS P Δ B D m Ω := by
  rw [multiFreqGSESideRHS_def]
  refine finset_sum_map_conj_eq_of_symm _ Ω hΩ fun ω hω => ?_
  rw [receiverGreenMatrix_neg_freq_eq_map_star P Δ ω (hP ω hω) (hΔ ω hω) m,
    dataResidualMatrix_neg_freq_eq_map_star P Δ B D ω (hP ω hω) (hΔ ω hω) (hB ω hω) (hD ω hω) m,
    sourceWavefieldMatrix_neg_freq_eq_map_star Δ B ω (hΔ ω hω) (hB ω hω) m]
  change ((receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
      (dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m).map (starRingEnd ℂ) *
      (sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m).map (starRingEnd ℂ) = _
  rw [← matrix_conjTranspose_map_conj, ← matrix_mul_map_conj, ← matrix_mul_map_conj]
  rfl

/-- **Section 5 Equation (41) real-valuedness** (`EGN_final_2024.tex`, lines 501–506): over a
symmetric frequency set `Ω = -Ω` with conjugate-symmetric frequency-dependent complex operators
`(P_ω, Δ_ω, B_ω, D_ω)`, every entry of `∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` has zero imaginary part. -/
theorem multiFreqGSESideRHS_im_eq_zero_of_symm [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (m : n → ℝ) (Ω : Finset ℝ)
    (hP : ∀ ω ∈ Ω, P (-ω) = (P ω).map star)
    (hΔ : ∀ ω ∈ Ω, Δ (-ω) = (Δ ω).map star)
    (hB : ∀ ω ∈ Ω, B (-ω) = (B ω).map star)
    (hD : ∀ ω ∈ Ω, D (-ω) = (D ω).map star)
    (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) (j k : n) :
    (multiFreqGSESideRHS P Δ B D m Ω j k).im = 0 :=
  Complex.conj_eq_iff_im.mp (congrFun (congrFun
    (multiFreqGSESideRHS_conj_eq_of_neg_mem P Δ B D m Ω hP hΔ hB hD hΩ) j) k)

/-- **Section 5 Equation (41) LHS conjugate equivariance** (`EGN_final_2024.tex`, lines 501–506):
over a symmetric frequency set `Ω = -Ω` with conjugate-symmetric `(P_ω, Δ_ω, B_ω)`, entrywise
conjugation commutes with `multiFreqGSESideLHS`. -/
theorem multiFreqGSESideLHS_conj_eq_of_neg_mem [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (m : n → ℝ) (Ω : Finset ℝ)
    (hP : ∀ ω ∈ Ω, P (-ω) = (P ω).map star)
    (hΔ : ∀ ω ∈ Ω, Δ (-ω) = (Δ ω).map star)
    (hB : ∀ ω ∈ Ω, B (-ω) = (B ω).map star)
    (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) (Δm : Matrix n n ℂ) :
    (multiFreqGSESideLHS P Δ B m Ω Δm).map star =
      multiFreqGSESideLHS P Δ B m Ω (Δm.map star) := by
  rw [multiFreqGSESideLHS_def, multiFreqGSESideLHS_def]
  have hmap :
      (∑ ω ∈ Ω,
          (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
            receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * Δm *
            ((sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ *
              sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)).map star =
        ∑ ω ∈ Ω,
          ((receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
            receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * Δm *
            ((sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ *
              sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)).map star := by
    ext i j; simp only [Matrix.map_apply, Matrix.sum_apply, star_sum]
  rw [hmap]
  refine (Finset.sum_congr rfl fun ω hω => ?_).trans
    (Finset.sum_bij (fun ω _ => -ω) (fun ω hω => hΩ ω hω)
      (fun _ _ _ _ h => neg_injective h) (fun ω hω => ⟨-ω, hΩ ω hω, neg_neg ω⟩)
      fun _ _ => rfl)
  let S := receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m
  let U := sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m
  have hS : receiverGreenMatrix (P (-ω)) (Δ (-ω)) ((-ω : ℝ) : ℂ) m = S.map (starRingEnd ℂ) :=
    receiverGreenMatrix_neg_freq_eq_map_star P Δ ω (hP ω hω) (hΔ ω hω) m
  have hU : sourceWavefieldMatrix (Δ (-ω)) ((-ω : ℝ) : ℂ) (B (-ω)) m =
      U.map (starRingEnd ℂ) :=
    sourceWavefieldMatrix_neg_freq_eq_map_star Δ B ω (hΔ ω hω) (hB ω hω) m
  change (Sᴴ * S * Δm * (Uᴴ * U)).map (starRingEnd ℂ) =
    (receiverGreenMatrix (P (-ω)) (Δ (-ω)) ((-ω : ℝ) : ℂ) m)ᴴ *
      receiverGreenMatrix (P (-ω)) (Δ (-ω)) ((-ω : ℝ) : ℂ) m * Δm.map (starRingEnd ℂ) *
      ((sourceWavefieldMatrix (Δ (-ω)) ((-ω : ℝ) : ℂ) (B (-ω)) m)ᴴ *
        sourceWavefieldMatrix (Δ (-ω)) ((-ω : ℝ) : ℂ) (B (-ω)) m)
  rw [hS, hU, ← matrix_conjTranspose_map_conj, ← matrix_conjTranspose_map_conj,
    ← matrix_mul_map_conj, ← matrix_mul_map_conj, ← matrix_mul_map_conj,
    ← matrix_mul_map_conj]

/-- **Section 5 Equation (41) solution reality** (`EGN_final_2024.tex`, lines 501–506):
if `Δm` solves the multi-frequency generalized Sylvester equation
`∑_{ω ∈ Ω} S_ωᴴ S_ω Δm U_ωᴴ U_ω = ∑_{ω ∈ Ω} S_ωᴴ Δd_ω U_ω` over a symmetric frequency
set `Ω = -Ω` with conjugate-symmetric operators `(P_ω, Δ_ω, B_ω, D_ω)`, and for at least one
`ω₀ ∈ Ω` the Gramians `S_{ω₀}ᴴ S_{ω₀}` and `U_{ω₀}ᴴ U_{ω₀}` are positive definite, then every
entry of `Δm` is real-valued (`(Δm j k).im = 0`). -/
theorem multiFreqGSE_solution_im_eq_zero_of_symm [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (m : n → ℝ) (Ω : Finset ℝ)
    (hP : ∀ ω ∈ Ω, P (-ω) = (P ω).map star)
    (hΔ : ∀ ω ∈ Ω, Δ (-ω) = (Δ ω).map star)
    (hB : ∀ ω ∈ Ω, B (-ω) = (B ω).map star)
    (hD : ∀ ω ∈ Ω, D (-ω) = (D ω).map star)
    (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω)
    (hpos : ∃ ω₀ ∈ Ω,
      ((receiverGreenMatrix (P ω₀) (Δ ω₀) (ω₀ : ℂ) m)ᴴ *
        receiverGreenMatrix (P ω₀) (Δ ω₀) (ω₀ : ℂ) m).PosDef ∧
      ((sourceWavefieldMatrix (Δ ω₀) (ω₀ : ℂ) (B ω₀) m)ᴴ *
        sourceWavefieldMatrix (Δ ω₀) (ω₀ : ℂ) (B ω₀) m).PosDef)
    (Δm : Matrix n n ℂ)
    (hsol : multiFreqGSESideLHS P Δ B m Ω Δm = multiFreqGSESideRHS P Δ B D m Ω)
    (j k : n) :
    (Δm j k).im = 0 := by
  let H : Matrix n n ℂ := Δm - Δm.map star
  have hLHS_zero : multiFreqGSESideLHS P Δ B m Ω H = 0 := by
    have hconj : multiFreqGSESideLHS P Δ B m Ω (Δm.map star) =
        multiFreqGSESideRHS P Δ B D m Ω := by
      rw [← multiFreqGSESideLHS_conj_eq_of_neg_mem P Δ B m Ω hP hΔ hB hΩ Δm, hsol,
        multiFreqGSESideRHS_conj_eq_of_neg_mem P Δ B D m Ω hP hΔ hB hD hΩ]
    have hsub : multiFreqGSESideLHS P Δ B m Ω H =
        multiFreqGSESideLHS P Δ B m Ω Δm - multiFreqGSESideLHS P Δ B m Ω (Δm.map star) := by
      simp only [multiFreqGSESideLHS_def, H, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hsol, hconj, sub_self]
  have hsum_frob :
      (∑ ω ∈ Ω, frobNormSq
        (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * H *
          (sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ)) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum]
    have hterm : ∀ ω : ℝ,
        ((frobNormSq (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * H *
          (sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ) : ℝ) : ℂ) =
        frobInner H ((receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m)ᴴ *
          receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m * H *
          ((sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)ᴴ *
            sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m)) := by
      intro ω
      let S := receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m
      let U := sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m
      change ((frobNormSq (S * H * Uᴴ) : ℝ) : ℂ) = frobInner H (Sᴴ * S * H * (Uᴴ * U))
      rw [← RCLike.ofReal_eq_complex_ofReal,
        (frobInner_self_eq_ofReal (S * H * Uᴴ)).symm, frobInner_def, frobInner_def]
      have hLHS : ((S * H * Uᴴ)ᴴ * (S * H * Uᴴ)).trace =
          (U * (Hᴴ * (Sᴴ * (S * (H * Uᴴ))))).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hLHS, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp_rw [hterm]
    calc ∑ ω ∈ Ω, frobInner H _ = frobInner H (multiFreqGSESideLHS P Δ B m Ω H) := by
          rw [multiFreqGSESideLHS_def, frobInner_def, Matrix.mul_sum, Matrix.trace_sum]
          simp_rw [frobInner_def]
      _ = 0 := by rw [hLHS_zero, frobInner_def, Matrix.mul_zero, Matrix.trace_zero]
  rcases hpos with ⟨ω₀, hω₀, hS0, hU0⟩
  let S₀ := receiverGreenMatrix (P ω₀) (Δ ω₀) (ω₀ : ℂ) m
  let U₀ := sourceWavefieldMatrix (Δ ω₀) (ω₀ : ℂ) (B ω₀) m
  have hSHU : S₀ * H * U₀ᴴ = 0 := (frobNormSq_eq_zero_iff _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun ω _ => frobNormSq_nonneg _).mp hsum_frob ω₀ hω₀)
  have hS0_det : IsUnit (S₀ᴴ * S₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hS0.isUnit
  have hU0_det : IsUnit (U₀ᴴ * U₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hU0.isUnit
  have hHU0 : H * U₀ᴴ = 0 := calc
    H * U₀ᴴ = (S₀ᴴ * S₀)⁻¹ * (S₀ᴴ * S₀) * (H * U₀ᴴ) := by
        rw [Matrix.nonsing_inv_mul _ hS0_det, Matrix.one_mul]
    _ = (S₀ᴴ * S₀)⁻¹ * (S₀ᴴ * (S₀ * H * U₀ᴴ)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hSHU, Matrix.mul_zero, Matrix.mul_zero]
  have hUH : U₀ * Hᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hHU0
  have hHconj : Hᴴ = 0 := calc
    Hᴴ = (U₀ᴴ * U₀)⁻¹ * (U₀ᴴ * U₀) * Hᴴ := by
        rw [Matrix.nonsing_inv_mul _ hU0_det, Matrix.one_mul]
    _ = (U₀ᴴ * U₀)⁻¹ * (U₀ᴴ * (U₀ * Hᴴ)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hUH, Matrix.mul_zero, Matrix.mul_zero]
  have hH0 : H = 0 := by simpa using congrArg Matrix.conjTranspose hHconj
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp (congrFun (congrFun hH0 j) k)).symm

/-- Single-frequency EGN matrix update at real frequency `ω : ℝ` with frequency-dependent
operators `(P_ω, Δ_ω, B_ω, D_ω)` (`EGN_final_2024.tex`, Section 5, lines 505–506). -/
noncomputable def singleFreqEgnUpdate [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (μS μU : ℝ) (m : n → ℝ) (ω : ℝ) : Matrix n n ℂ :=
  let S := receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m
  let U := sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m
  let Δd := dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m
  (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹

theorem singleFreqEgnUpdate_def [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) (μS μU : ℝ) (m : n → ℝ) (ω : ℝ) :
    singleFreqEgnUpdate P Δ B D μS μU m ω =
      let S := receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m
      let U := sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m
      let Δd := dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m
      (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹ := by
  unfold singleFreqEgnUpdate; rfl

/-- **Section 5 symmetric-frequency EGN update reality** (`EGN_final_2024.tex`, lines 501–506):
for positive damping `μ_S, μ_U > 0`, summing the single-frequency EGN updates `Δm_ω` with
conjugate-symmetric frequency-dependent complex operators `(P_ω, Δ_ω, B_ω, D_ω)` over a
symmetric frequency set `Ω = -Ω` produces a real-valued matrix update (`im = 0`). -/
theorem multiFreqEgnUpdate_im_eq_zero_of_symm [Fintype n] [Fintype r] [Fintype s]
    [DecidableEq n]
    (P : ℝ → Matrix r n ℂ) (Δ : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n s ℂ)
    (D : ℝ → Matrix r s ℂ) {μS μU : ℝ} (_hμS : 0 < μS) (_hμU : 0 < μU)
    (m : n → ℝ) (Ω : Finset ℝ)
    (hP : ∀ ω ∈ Ω, P (-ω) = (P ω).map star)
    (hΔ : ∀ ω ∈ Ω, Δ (-ω) = (Δ ω).map star)
    (hB : ∀ ω ∈ Ω, B (-ω) = (B ω).map star)
    (hD : ∀ ω ∈ Ω, D (-ω) = (D ω).map star)
    (hΩ : ∀ ω ∈ Ω, -ω ∈ Ω) (j k : n) :
    ((∑ ω ∈ Ω, singleFreqEgnUpdate P Δ B D μS μU m ω) j k).im = 0 := by
  have hsum_eq := finset_sum_map_conj_eq_of_symm (singleFreqEgnUpdate P Δ B D μS μU m) Ω hΩ
    fun ω hω => by
      dsimp [singleFreqEgnUpdate]
      rw [receiverGreenMatrix_neg_freq_eq_map_star P Δ ω (hP ω hω) (hΔ ω hω) m,
        sourceWavefieldMatrix_neg_freq_eq_map_star Δ B ω (hΔ ω hω) (hB ω hω) m,
        dataResidualMatrix_neg_freq_eq_map_star P Δ B D ω
          (hP ω hω) (hΔ ω hω) (hB ω hω) (hD ω hω) m]
      change (((receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
            (receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ) +
            (μS : ℂ) • 1)⁻¹ *
          ((receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m).map (starRingEnd ℂ))ᴴ *
          (dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m).map (starRingEnd ℂ) *
          (sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m).map (starRingEnd ℂ) *
          (((sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m).map (starRingEnd ℂ))ᴴ *
            (sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m).map (starRingEnd ℂ) +
            (μU : ℂ) • 1)⁻¹ =
        (singleFreqEgnUpdate P Δ B D μS μU m ω).map (starRingEnd ℂ)
      rw [gram_add_smul_map_conj, gram_add_smul_map_conj, matrix_inv_map_conj,
        matrix_inv_map_conj, ← matrix_conjTranspose_map_conj, ← matrix_mul_map_conj,
        ← matrix_mul_map_conj, ← matrix_mul_map_conj, ← matrix_mul_map_conj]
      rfl
  exact Complex.conj_eq_iff_im.mp (congrFun (congrFun hsum_eq j) k)

/-- Non-triviality check: a complex frequency-dependent attenuated operator `Δ(ω) = iω • 1` has
nonzero imaginary part at a single frequency `ω = 1`, which cancels over `Ω = {-1, 1}`. -/
private example :
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
    let Δ : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun ω => (Complex.I * (ω : ℂ)) • 1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 0
    let m : Fin 1 → ℝ := fun _ => 1
    (multiFreqGSESideRHS P Δ B D m {1} 0 0).im ≠ 0 ∧
      (multiFreqGSESideRHS P Δ B D m ({-1, 1} : Finset ℝ) 0 0).im = 0 := by
  intro P Δ B D m
  have hA1 : helmholtzMatrix (Δ 1) (1 : ℂ) m = ((1 + Complex.I : ℂ)) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [helmholtzMatrix_apply, Δ, m]; ring
  have hinv1 : (helmholtzMatrix (Δ 1) (1 : ℂ) m)⁻¹ =
      (((1 - Complex.I) / 2 : ℂ)) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [hA1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have hc : (1 + Complex.I) * ((1 - Complex.I) / 2 : ℂ) = 1 := by
      apply Complex.ext <;> simp <;> norm_num
    rw [hc, one_smul]
  refine ⟨?_, ?_⟩
  · simp only [multiFreqGSESideRHS_def, Finset.sum_singleton, receiverGreenMatrix_def,
      dataResidualMatrix_def, forwardMatrix_def, sourceWavefieldMatrix_def, Complex.ofReal_one,
      hinv1, P, B, D]
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply]
  · refine multiFreqGSESideRHS_im_eq_zero_of_symm P Δ B D m ({-1, 1} : Finset ℝ)
      (fun _ _ => by ext i j; fin_cases i; fin_cases j; simp [P])
      (fun ω _ => by ext i j; fin_cases i; fin_cases j; simp [Δ])
      (fun _ _ => by ext i j; fin_cases i; fin_cases j; simp [B])
      (fun _ _ => by ext i j; simp [D])
      (fun ω hω => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hω ⊢
        rcases hω with rfl | rfl <;> simp)
      0 0

end MultiFrequencyGSE

end Papers.arxiv_2302_04124
