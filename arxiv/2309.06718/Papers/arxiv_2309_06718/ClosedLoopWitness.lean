module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v1), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06718.PlanarExample

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Closed-Loop IIDOB-CBF-QP Safe-Control Trajectory Witness

Explicit end-to-end inhabited trajectory witness on $[0, \infty)$ for the nonlinear plant
$(f, g) = (\mathrm{ex1Drift}, \mathrm{ex1InputMat})$ with time-varying disturbance,
non-equilibrium initial observer/error states ($z(0) \ne 0$, $e(0) \ne 0$, $r(0) = 2$), global
filter trajectory, and active closed-form `iidobCBFQPControl` input satisfying every hypothesis
and conclusion of `safeSet_forward_invariant_of_iidobCBFQP` for `arXiv:2309.06718v1`, proved
under standard Lean axioms.

## Main declarations

* `exists_inhabited_iidobCBFQP_closedLoop_trajectory`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v1`), Sections IV–V:
* Joint intended-domain non-vacuity witness for `safeSet_forward_invariant_of_iidobCBFQP`:
  `exists_inhabited_iidobCBFQP_closedLoop_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

section PrivateHelpers

private def cwProjCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp] private lemma cwProjCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    cwProjCLM i x = x.ofLp i := rfl

private def cwMatrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma cw_euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma cw_matrix_eq_sum_smul_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A = ∑ i : Fin n, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma cw_contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} :
    ContDiff ℝ r M ↔ ∀ (i : Fin n) (j : Fin m), ContDiff ℝ r (fun x ↦ M x i j) := by
  refine ⟨fun hM i j ↦ (cwMatrixEntryCLM i j).contDiff.comp hM, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ cw_matrix_eq_sum_smul_single (M x)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hcoord i j).smul contDiff_const

private lemma cw_hasDerivAt_euclidean_iff {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt v v' t ↔ ∀ i : Fin n, HasDerivAt (fun τ ↦ (v τ).ofLp i) (v'.ofLp i) t := by
  refine ⟨fun hv i ↦ (cwProjCLM i).hasFDerivAt.comp_hasDerivAt t hv, fun hcoord ↦ ?_⟩
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv
    (cw_euclideanSpace_eq_sum_single v').symm
  simpa only [Finset.sum_apply] using cw_euclideanSpace_eq_sum_single (v τ)

private lemma cw_fderiv_ex1Barrier1 (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex1Barrier1 x v = v.ofLp 0 := by
  have hd : HasFDerivAt ex1Barrier1 (cwProjCLM 0) x := (cwProjCLM 0).hasFDerivAt.add_const 1
  rw [hd.fderiv]; rfl

private lemma cw_gradient_ex1Barrier1 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ex1Barrier1 x = EuclideanSpace.single 0 1 := by
  ext j; rw [gradient_ofLp_eq_fderiv, cw_fderiv_ex1Barrier1]; fin_cases j <;> simp

end PrivateHelpers

section ClosedLoopSafeControlWitness

private def witnessDistMat (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1
private def witnessDist (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ((1 / 10 : ℝ) * Real.exp (-t)) • EuclideanSpace.single 0 1
private def witnessOnes : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private def witnessSinScale : ℝ := 1 + Real.sin 1000 ^ 2
private def witnessX (_ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1000, 0]
private def witnessU (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / 10) * Real.exp (-t), -(1 / 10) * Real.exp (-t) / witnessSinScale]
private def witnessVNom (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10) * Real.exp (-t), (1 / 10) * Real.exp (-t) / witnessSinScale]
private def witnessR (t : ℝ) : ℝ := 1 + Real.exp (-t)
private def witnessDHat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((13 / 120) * Real.exp (-t) + (11 / 120) * Real.exp (-13 * t)) • witnessOnes
private def witnessXi (t : ℝ) : EuclideanSpace ℝ (Fin 2) := witnessDHat t - (13 : ℝ) • witnessX t
private def witnessPhi (t : ℝ) : ℝ :=
  2 * t + 2 * (1 - Real.exp (-t)) + (1 / 2) * (1 - Real.exp (-2 * t))
private def witnessXHat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  witnessX 0 + Real.exp (-witnessPhi t) • (EuclideanSpace.single 0 1 +
    ∫ τ in (0 : ℝ)..t, Real.exp (witnessPhi τ) •
      (controlAffineRHS ex1Drift ex1InputMat (witnessX τ) (witnessU τ) + witnessDHat τ))

private lemma witnessPsi_eq (x u : EuclideanSpace ℝ (Fin 2)) :
    iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12 x u = 13 := by
  rw [iidobPsi_def]
  have hnorm : ‖witnessDistMat x‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]; simp [witnessDistMat]; norm_num
  have hjac : ∀ i : Fin 1, jacobianMat (fun y ↦ matCol (witnessDistMat y) i) x = 0 := fun i ↦ by
    ext r c
    have hc : (fun y ↦ matCol (witnessDistMat y) i) = Function.const _ witnessOnes := by
      funext y; ext k; fin_cases k <;> simp [matCol_apply, witnessDistMat, witnessOnes]
    rw [jacobianMat_apply, hc, fderiv_const]; simp
  rw [hnorm, Fin.sum_univ_one, hjac 0, zero_matMulVec, Matrix.zero_mul]
  simp only [norm_zero]; norm_num

private lemma witnessDelta_eq (i j : Fin 2) (x xHat u : EuclideanSpace ℝ (Fin 2)) :
    canonicalHadamardDelta (iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12)
      i j x xHat u = 0 := by
  rw [canonicalHadamardDelta_def]; split_ifs with hji
  · rfl
  · simp [show (fun y ↦ iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12 y u) =
      fun _ ↦ 13 from funext fun y ↦ witnessPsi_eq y u]

private lemma witnessBeta_eq (x xHat u : EuclideanSpace ℝ (Fin 2)) :
    iidobBeta (iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12) x xHat u = (13 : ℝ) • x := by
  ext i; rw [iidobBeta_apply, PiLp.smul_apply, smul_eq_mul]
  have hc : (fun τ : ℝ ↦ iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12
      (WithLp.toLp 2 (Function.update xHat.ofLp i τ)) u) = fun _ ↦ 13 :=
    funext fun _ ↦ witnessPsi_eq _ _
  rw [hc, intervalIntegral.integral_const]; simp [mul_comm]

private lemma witnessBetaJac_eq (x xHat u : EuclideanSpace ℝ (Fin 2)) :
    let ψ := iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12
    iidobBetaJacX ψ x xHat u = (13 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iidobBetaJacXHat ψ x xHat u = 0 ∧ iidobBetaJacU ψ x xHat u = 0 := by
  intro ψ
  have hp_cd : ContDiff ℝ 2 witnessDistMat := cw_contDiff_matrix_iff.mpr fun _ _ ↦ contDiff_const
  have hψ_cd := contDiff_iidobPsi (contDiff_ex1Drift.of_le le_top)
    (contDiff_ex1InputMat.of_le le_top) hp_cd 1 12
  refine ⟨?_, ?_, ?_⟩
  · rw [iidobBetaJacX_eq_diagonal hψ_cd]; ext i j
    by_cases hij : i = j <;> simp [witnessPsi_eq, hij]
  · ext i j; rw [iidobBetaJacXHat_apply,
      show (fun yHat ↦ iidobBeta ψ x yHat u) = Function.const _ ((13 : ℝ) • x) from
        funext fun yHat ↦ witnessBeta_eq x yHat u, fderiv_const]; simp
  · ext i j; rw [iidobBetaJacU_apply,
      show (fun w ↦ iidobBeta ψ x xHat w) = Function.const _ ((13 : ℝ) • x) from
        funext fun w ↦ witnessBeta_eq x xHat w, fderiv_const]; simp

/-- End-to-end inhabited global closed-loop trajectory witness on $[0, \infty)$ for the nonlinear
plant $(f, g) = (\mathrm{ex1Drift}, \mathrm{ex1InputMat})$ with time-varying disturbance,
non-equilibrium initial observer/error states ($z(0) \ne 0$, $e(0) \ne 0$, $r(0) = 2$), global
filter trajectory, and active closed-form `iidobCBFQPControl` input satisfying every hypothesis
and conclusion of `safeSet_forward_invariant_of_iidobCBFQP`. -/
theorem exists_inhabited_iidobCBFQP_closedLoop_trajectory :
    ∃ (p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (w : ℝ → EuclideanSpace ℝ (Fin 1))
      (x xHat u vNom ξ dHatF : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ),
      let ψ := iidobPsi ex1Drift ex1InputMat p 1 12; let δ := canonicalHadamardDelta ψ
      let κ := iidobKappa 12 1 1 2; let obsOmega := iidobOmega 1 (1 / 10) (1 / 10) 1
      let ζ := iidobZeta 10 1 κ; let lam : ℕ → ℝ := fun _ ↦ 2
      let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
        iidobCBFQPControl (vNom t)
          (iidobCBFPsi0 ex1Drift ex1InputMat p ex1Barrier1 δ lam 1 1 1 1 12 10 1 1 1 ζ κ obsOmega
            (x t) (xHat t) (u t) (r t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
            (dHatF t))
          (iidobCBFPsi1 ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega
            (x t) (u t) (r t) (dHatF t))
      w 0 ≠ w 1 ∧
      scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0) ≠ 0 ∧
      stateEstError (x 0) (xHat 0) ≠ 0 ∧ SatisfiesDisturbanceBound w (1 / 10) (1 / 10) ∧
      IsIIDOBTrajectory ex1Drift ex1InputMat p w δ 1 1 1 1 1 12 x xHat u v ξ r ∧
      IsIIDOBFilterTrajectory 10 1 ψ x xHat u ξ r dHatF ∧
      (∀ t ≥ 0, 0 < ex1Barrier1 (x t) ∧ x t ∈ safeSet ex1Barrier1) := by
  let ψ := iidobPsi ex1Drift ex1InputMat witnessDistMat 1 12; let δ := canonicalHadamardDelta ψ
  let κ := iidobKappa 12 1 1 2; let obsOmega := iidobOmega 1 (1 / 10) (1 / 10) 1
  let ζ := iidobZeta 10 1 κ; let lam : ℕ → ℝ := fun _ ↦ 2
  have hS : 0 < witnessSinScale := by dsimp [witnessSinScale]; positivity
  have hns1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hed : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦
    ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
  have hexp_le1 : ∀ {t : ℝ}, 0 ≤ t → Real.exp (-t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (by linarith)
  have hw_ne : witnessDist 0 ≠ witnessDist 1 := fun h ↦ by
    have h0 := congrArg (fun v ↦ v.ofLp 0) h
    simp only [witnessDist, PiLp.smul_apply, smul_eq_mul, neg_zero, Real.exp_zero] at h0
    have he0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    rw [he0, mul_one, mul_one] at h0
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hw_d : ∀ t : ℝ, HasDerivAt witnessDist
      ((-(1 / 10 : ℝ) * Real.exp (-t)) • EuclideanSpace.single 0 1) t := fun t ↦
    (((hed t).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)).smul_const _
  have hw_b : SatisfiesDisturbanceBound witnessDist (1 / 10) (1 / 10) :=
    SatisfiesDisturbanceBound.of_differentiable (by norm_num) (by norm_num)
      (fun t ↦ (hw_d t).differentiableAt)
      (fun t ht ↦ by
        rw [witnessDist, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          hns1, mul_one]; linarith [hexp_le1 ht])
      (fun t ht ↦ by
        rw [(hw_d t).deriv, norm_smul, Real.norm_eq_abs, hns1, mul_one,
          abs_of_neg (by linarith [Real.exp_pos (-t)])]; linarith [hexp_le1 ht])
  have hp_cd : ContDiff ℝ 2 witnessDistMat := cw_contDiff_matrix_iff.mpr fun _ _ ↦ contDiff_const
  have hparams : ValidIIDOBParams 1 1 1 1 1 12 2 := by
    rw [validIIDOBParams_iff, iidobKappa_def]; norm_num
  have hκ_eq : κ = 10 := by dsimp only [κ]; rw [iidobKappa_def]; norm_num
  have hζ_eq : ζ = 39 / 2 := by dsimp only [ζ]; rw [hκ_eq, iidobZeta_def]; norm_num
  have hω_eq : obsOmega = 201 / 20000 := by dsimp only [obsOmega]; rw [iidobOmega_def]; norm_num
  have hctrl_eq : ∀ t : ℝ, controlAffineRHS ex1Drift ex1InputMat (witnessX t) (witnessU t) =
      (-((1 / 10 : ℝ) * Real.exp (-t))) • witnessOnes := fun t ↦ by
    ext i; rw [controlAffineRHS_def]; fin_cases i
    · simp [witnessX, witnessU, witnessOnes, matMulVec_apply, Matrix.mulVec, dotProduct,
        ex1InputMat_apply]
    · have hdiv : ∀ a : ℝ, (1 + Real.sin 1000 ^ 2) * (a / (1 + Real.sin 1000 ^ 2)) = a :=
        fun a ↦ mul_div_cancel₀ _ (by positivity)
      simp [witnessX, witnessU, witnessOnes, matMulVec_apply, Matrix.mulVec, dotProduct,
        ex1InputMat_apply, witnessSinScale, hdiv]
  have hdist_eq : ∀ t : ℝ, totalDisturbance witnessDistMat witnessDist (witnessX t) t =
      ((1 / 10 : ℝ) * Real.exp (-t)) • witnessOnes := fun t ↦ by
    ext i; rw [totalDisturbance_def, matMulVec_apply]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, witnessDistMat, witnessDist, witnessOnes]
  have hdHat_eq : ∀ t xH, iidobEstDisturbance ψ (witnessXi t) (witnessX t) xH (witnessU t) =
      witnessDHat t := fun t xH ↦ by
    rw [iidobEstDisturbance_def, witnessBeta_eq]; dsimp only [witnessXi]; abel
  have hΔ_zero : ∀ j x1 x2 u1, iidobDeltaMat δ j x1 x2 u1 = 0 := fun j x1 x2 u1 ↦ by
    ext a b; simp [iidobDeltaMat_apply, δ, ψ, witnessDelta_eq]
  have hΛ_eq : ∀ x1 x2 u1 rt, iidobLambda δ 1 1 1 x1 x2 u1 rt =
      (1 + rt ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x1 x2 u1 rt ↦ by
    rw [iidobLambda_def]
    have hd0 : (Matrix.diagonal fun j ↦ ‖iidobDeltaMat δ j x1 x2 u1‖ ^ 2) = 0 := by
      ext a b; simp [hΔ_zero]
    rw [hd0, smul_zero, add_zero, one_mul]
  have hr_rhs : ∀ x1 x2 u1 rt, iidobRRHS δ 1 1 x1 x2 u1 rt = -(rt - 1) := fun x1 x2 u1 rt ↦ by
    rw [iidobRRHS_def]; simp [hΔ_zero]
  have hΦ_d : ∀ t : ℝ, HasDerivAt witnessPhi (1 + witnessR t ^ 2) t := fun t ↦ by
    have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id t).const_mul (-2)).exp).congr_deriv (by dsimp only [id]; ring)
    have hsq_exp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine ((((hasDerivAt_id t).const_mul 2).add
      (((hasDerivAt_const t (1 : ℝ)).sub (hed t)).const_mul 2)).add
      (((hasDerivAt_const t (1 : ℝ)).sub he2).const_mul (1 / 2))).congr_deriv ?_
    dsimp only [witnessR]; rw [hsq_exp]; ring
  have hrhsXHat_cont : Continuous (fun τ ↦ Real.exp (witnessPhi τ) •
      (controlAffineRHS ex1Drift ex1InputMat (witnessX τ) (witnessU τ) + witnessDHat τ)) := by
    have hdHat_cont : Continuous witnessDHat :=
      (((Real.continuous_exp.comp continuous_neg).const_mul _).add
        ((Real.continuous_exp.comp (continuous_id.const_mul (-13))).const_mul _)).smul
        continuous_const
    have hctrl_cont : Continuous (fun τ ↦
        controlAffineRHS ex1Drift ex1InputMat (witnessX τ) (witnessU τ)) := by
      rw [funext hctrl_eq]
      exact ((Real.continuous_exp.comp continuous_neg).const_mul _).neg.smul continuous_const
    exact (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t ↦
      (hΦ_d t).continuousAt)).smul (hctrl_cont.add hdHat_cont)
  have hxHat_d : ∀ t : ℝ, HasDerivAt witnessXHat
      (iidobXHatRHS ex1Drift ex1InputMat ψ δ 1 1 1
        (witnessX t) (witnessXHat t) (witnessU t) (witnessXi t) (witnessR t)) t := fun t ↦ by
    have hint := (hrhsXHat_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hexpΦ : HasDerivAt (fun s ↦ Real.exp (-witnessPhi s))
        (-(1 + witnessR t ^ 2) * Real.exp (-witnessPhi t)) t :=
      ((hΦ_d t).neg.exp).congr_deriv (mul_comm _ _)
    refine ((hexpΦ.smul (hint.const_add (EuclideanSpace.single 0 1))).const_add
      (witnessX 0)).congr_deriv ?_
    rw [iidobXHatRHS_def, hdHat_eq, hΛ_eq, smul_matMulVec, matMulVec_one, stateEstError_def]
    dsimp only [witnessXHat, witnessX]
    have hcancel : Real.exp (-witnessPhi t) * Real.exp (witnessPhi t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((controlAffineRHS ex1Drift ex1InputMat !₂[1000, 0] (witnessU t)).ofLp i +
      (witnessDHat t).ofLp i) * hcancel
  have hξ_d : ∀ t : ℝ, HasDerivAt witnessXi
      (iidobXiRHS ex1Drift ex1InputMat ψ δ 1 1 1
        (witnessX t) (witnessXHat t) (witnessU t) (witnessVNom t) (witnessXi t) (witnessR t)) t :=
    fun t ↦ by
      have he13 : HasDerivAt (fun s : ℝ ↦ Real.exp (-13 * s)) (-13 * Real.exp (-13 * t)) t :=
        (((hasDerivAt_id t).const_mul (-13)).exp).congr_deriv (by dsimp only [id]; ring)
      have hdHat_d : HasDerivAt witnessDHat
          ((-(13 / 120) * Real.exp (-t) - (143 / 120) * Real.exp (-13 * t)) • witnessOnes) t :=
        ((((hed t).const_mul (13 / 120)).add (he13.const_mul (11 / 120))).congr_deriv
          (by ring)).smul_const witnessOnes
      refine (hdHat_d.sub_const ((13 : ℝ) • witnessX 0)).congr_deriv ?_
      rcases witnessBetaJac_eq (witnessX t) (witnessXHat t) (witnessU t) with ⟨hJX, hJXH, hJU⟩
      rw [iidobXiRHS_def, hJX, hJXH, hJU, zero_matMulVec, zero_matMulVec, sub_zero, sub_zero,
        smul_matMulVec, matMulVec_one, hdHat_eq, hctrl_eq]
      dsimp only [witnessDHat]; ext i; simp only [PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
  have hu_d : ∀ t : ℝ, HasDerivAt witnessU (witnessVNom t) t := fun t ↦ by
    rw [cw_hasDerivAt_euclidean_iff]; intro i; fin_cases i
    · exact ((hed t).const_mul (-(1 / 10 : ℝ))).congr_deriv (by simp [witnessVNom])
    · exact (((hed t).const_mul (-(1 / 10 : ℝ))).div_const witnessSinScale).congr_deriv
        (by simp [witnessVNom])
  have htraj_nom : IsIIDOBTrajectory ex1Drift ex1InputMat witnessDistMat witnessDist δ 1 1 1 1 1 12
      witnessX witnessXHat witnessU witnessVNom witnessXi witnessR := by
    refine ⟨⟨fun t _ ↦ ?_, fun t _ ↦ (hu_d t).hasDerivWithinAt⟩, by dsimp [witnessR]; norm_num,
      fun t _ ↦ (hxHat_d t).hasDerivWithinAt, fun t _ ↦ (hξ_d t).hasDerivWithinAt, fun t _ ↦ ?_⟩
    · have hrhs0 : disturbedControlAffineRHS ex1Drift ex1InputMat witnessDistMat witnessDist
          (witnessX t) (witnessU t) t = 0 := by
        rw [disturbedControlAffineRHS_eq_add_totalDisturbance, hctrl_eq, hdist_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
      rw [hrhs0]; exact (hasDerivAt_const t (witnessX 0)).hasDerivWithinAt
    · rw [hr_rhs]; dsimp only [witnessR]
      exact ((hed t).const_add 1).congr_deriv (by ring) |>.hasDerivWithinAt
  have hψ_cd := contDiff_iidobPsi (contDiff_ex1Drift.of_le le_top)
    (contDiff_ex1InputMat.of_le le_top) hp_cd 1 12
  obtain ⟨dHatF, hfilt⟩ := exists_isIIDOBFilterTrajectory (ψ := ψ) (x := witnessX)
    (xHat := witnessXHat) (u := witnessU) (ξ := witnessXi) (r := witnessR) 10 1 hψ_cd
    continuousOn_const (fun t _ ↦ (hxHat_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hu_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hξ_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ ((hed t).const_add 1).continuousAt.continuousWithinAt)
  let z0 := scaledEstError (witnessXi 0) (iidobBeta ψ (witnessX 0) (witnessXHat 0) (witnessU 0))
    (totalDisturbance witnessDistMat witnessDist (witnessX 0) 0) (witnessR 0)
  have hz0_eq : z0 = (1 / 20 : ℝ) • witnessOnes := by
    dsimp only [z0]; have hd0 := hdHat_eq 0 (witnessXHat 0); rw [iidobEstDisturbance_def] at hd0
    rw [scaledEstError_def, hd0, hdist_eq 0]
    dsimp only [witnessDHat, witnessR]; ext i; fin_cases i <;> simp [witnessOnes] <;> norm_num
  have hz0_sq : ‖z0‖ ^ 2 = 1 / 200 := by
    rw [hz0_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [witnessOnes]; norm_num
  have hz0_ne : z0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz0_sq; norm_num at hz0_sq
  have he0_ne : stateEstError (witnessX 0) (witnessXHat 0) ≠ 0 := by
    have hΦ0 : witnessPhi 0 = 0 := by simp [witnessPhi]
    have hxHat0 : stateEstError (witnessX 0) (witnessXHat 0) = EuclideanSpace.single 0 1 := by
      rw [stateEstError_def]; simp [witnessXHat, hΦ0]
    rw [hxHat0]; intro h; have := congrArg (fun v ↦ v.ofLp 0) h; simp at this
  have hbar_eq : ∀ (y w_u : EuclideanSpace ℝ (Fin 2)) (ρ_r : ℝ) (d : EuclideanSpace ℝ (Fin 2)),
      iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega y w_u ρ_r d =
        2 * y.ofLp 0 + y.ofLp 1 + w_u.ofLp 0 + d.ofLp 0 - (1 + ρ_r ^ 2) / 35 - obsOmega + 2 := by
    intro y w_u ρ_r d
    rw [iidobAugmentedBarrier_def, Nat.sub_self, ecbfHierarchy_zero]; dsimp only
    rw [cw_gradient_ex1Barrier1, hζ_eq, ex1Barrier1_def]
    have hn1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    have hin : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        ex1Drift y + matMulVec (ex1InputMat y) w_u + d⟫ = y.ofLp 1 + w_u.ofLp 0 + d.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [matMulVec_apply, Matrix.mulVec, dotProduct, ex1InputMat_apply]
    rw [hin, hn1]; dsimp only [lam]; ring
  have hψ1_eq : ∀ yt ut rt dF,
      iidobCBFPsi1 ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega yt ut rt dF =
        EuclideanSpace.single 0 1 := fun yt ut rt dF ↦ by
    rw [iidobCBFPsi1_eq, Nat.sub_self, ecbfHierarchy_zero, cw_gradient_ex1Barrier1]
    ext j; rw [matMulVec_apply]; fin_cases j <;> simp [Matrix.mulVec, dotProduct, ex1InputMat_apply]
  have hGradX_eq : ∀ xt ut rt dF,
      iidobHGradX ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega xt ut rt dF =
        WithLp.toLp 2 ![2, 1] := fun xt ut rt dF ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (2 : ℝ) • cwProjCLM 0 + cwProjCLM 1
    have hfun : (fun y ↦ iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega
        y ut rt dF) = fun y ↦ L y + (ut.ofLp 0 + dF.ofLp 0 - (1 + rt ^ 2) / 35 - obsOmega + 2) :=
      funext fun y ↦ by rw [hbar_eq]; simp [L]; ring
    have hfd : fderiv ℝ (fun y ↦ iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ
        obsOmega y ut rt dF) xt = L := by rw [hfun]; exact (L.hasFDerivAt.add_const _).fderiv
    ext j; rw [iidobHGradX_def, gradient_ofLp_eq_fderiv, hfd]; fin_cases j <;> simp [L]
  have hDerivR_eq : ∀ xt ut rt dF,
      iidobHDerivR ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega xt ut rt dF =
        -(2 * rt) / 35 := fun xt ut rt dF ↦ by
    rw [iidobHDerivR_def, funext fun ρ_r ↦ hbar_eq xt ut ρ_r dF]
    exact ((((hasDerivAt_const rt (2 * xt.ofLp 0 + xt.ofLp 1 + ut.ofLp 0 + dF.ofLp 0)).sub
      (((hasDerivAt_pow 2 rt).const_add 1).div_const 35)).sub
      (hasDerivAt_const rt obsOmega) |>.add_const 2).congr_deriv (by simp; ring)).deriv
  have hGradDF_eq : ∀ xt ut rt dF,
      iidobHGradDHatF ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega xt ut rt dF =
        EuclideanSpace.single 0 1 := fun xt ut rt dF ↦ by
    have hfun : (fun d ↦ iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega
        xt ut rt d) = fun d ↦ cwProjCLM 0 d +
          (2 * xt.ofLp 0 + xt.ofLp 1 + ut.ofLp 0 - (1 + rt ^ 2) / 35 - obsOmega + 2) :=
      funext fun d ↦ by rw [hbar_eq]; simp; ring
    have hfd : fderiv ℝ (fun d ↦ iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ
        obsOmega xt ut rt d) dF = cwProjCLM 0 := by
      rw [hfun]; exact ((cwProjCLM 0).hasFDerivAt.add_const _).fderiv
    ext j; rw [iidobHGradDHatF_def, gradient_ofLp_eq_fderiv, hfd]; fin_cases j <;> simp
  have hef_le1 : ∀ {t : ℝ}, 0 ≤ t → ‖dHatF t - witnessDHat t‖ ≤ 1 := fun {t} ht ↦ by
    have hb := norm_filteringError_le_varpiF hparams (by norm_num)
      (by rw [iidobKappa_def]; norm_num) (contDiff_ex1Drift.of_le le_top)
      (contDiff_ex1InputMat.of_le le_top) hp_cd hw_b
      (isHadamardDecomposition_canonicalHadamardDelta hψ_cd) htraj_nom hfilt ht
    dsimp only at hb; rw [filteringError_def, hdHat_eq t (witnessXHat t)] at hb
    refine hb.trans (Real.sqrt_le_one.mpr ?_)
    have harg := (iidobVarpiF_sq_argument_nonneg (ζ := ζ) (obsOmega := obsOmega)
      (by rw [hζ_eq]; norm_num) (by rw [hω_eq]; norm_num) z0 ht).1
    rw [harg, hz0_sq, hω_eq, hζ_eq]
    have hex1 : Real.exp (-(39 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [Real.exp_nonneg (-(39 / 2) * t)]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    iidobCBFQPControl (witnessVNom t)
      (iidobCBFPsi0 ex1Drift ex1InputMat witnessDistMat ex1Barrier1 δ lam 1 1 1 1 12 10 1 1 1 ζ κ
        obsOmega (witnessX t) (witnessXHat t) (witnessU t) (witnessR t)
        (iidobEstDisturbance ψ (witnessXi t) (witnessX t) (witnessXHat t) (witnessU t)) (dHatF t))
      (iidobCBFPsi1 ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega
        (witnessX t) (witnessU t) (witnessR t) (dHatF t))
  have hv_eq : ∀ t ∈ Set.Ici (0 : ℝ), v t = witnessVNom t := fun t ht ↦ by
    dsimp only [v]
    rw [iidobCBFQPControl_def, ite_eq_left_iff]; intro hlt; exfalso; apply hlt; clear hlt
    rw [hdHat_eq t (witnessXHat t), hψ1_eq, iidobCBFPsi0_def]; dsimp only
    rw [hGradX_eq, hDerivR_eq, hGradDF_eq, hr_rhs, iidobFilterGain_def,
      (witnessBetaJac_eq (witnessX t) (witnessXHat t) (witnessU t)).1, hbar_eq, hκ_eq, hω_eq]
    have hJnorm : ‖(13 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 338 := by
      rw [frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num
    have hGXnorm : ‖(WithLp.toLp 2 ![2, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hJnorm, hGXnorm]
    have hr_lo : 1 ≤ witnessR t := by dsimp [witnessR]; linarith [Real.exp_pos (-t)]
    have hr_hi : witnessR t ≤ 2 := by dsimp [witnessR]; linarith [hexp_le1 ht]
    have hr2_hi : witnessR t ^ 2 ≤ 4 := by nlinarith
    have hr_prod : -(2 * witnessR t) / 35 * -(witnessR t - 1) ≥ 0 := by nlinarith
    have hef0_abs : |(dHatF t - witnessDHat t).ofLp 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (dHatF t - witnessDHat t) 0).trans (hef_le1 ht)
    have hfilt_in : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        -(10 + 1 * witnessR t ^ 2 * 338) • (dHatF t - witnessDHat t)⟫ ≥ -1362 := by
      have hin0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          -(10 + 1 * witnessR t ^ 2 * 338) • (dHatF t - witnessDHat t)⟫ =
          -(10 + 1 * witnessR t ^ 2 * 338) * (dHatF t - witnessDHat t).ofLp 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
      rw [hin0]; nlinarith [abs_le.mp hef0_abs]
    have hdHat0_lo : 0 ≤ (witnessDHat t).ofLp 0 := by
      dsimp only [witnessDHat, witnessOnes]
      simp only [neg_mul, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
      positivity
    have hdF0_lo : (dHatF t).ofLp 0 ≥ -6 / 5 := by
      have hsub : (dHatF t).ofLp 0 - (witnessDHat t).ofLp 0 =
          (dHatF t - witnessDHat t).ofLp 0 := rfl
      linarith [(abs_le.mp hef0_abs).1, hdHat0_lo]
    have hx_in : ⟪(WithLp.toLp 2 ![2, 1] : EuclideanSpace ℝ (Fin 2)),
        ex1Drift (witnessX t) + matMulVec (ex1InputMat (witnessX t)) (witnessU t) +
          witnessDHat t⟫ ≥ -3 / 10 := by
      rw [← controlAffineRHS_def, hctrl_eq]; dsimp only [witnessDHat, witnessOnes]
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      linarith [hexp_le1 ht, Real.exp_pos (-t), Real.exp_pos (-13 * t)]
    have hv_in : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), witnessVNom t⟫ ≥ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [witnessVNom, Fin.isValue, PiLp.single_eq_same, RCLike.inner_apply, conj_trivial,
        mul_one, Matrix.cons_val_zero, ne_eq, one_ne_zero, not_false_eq_true,
        PiLp.single_eq_of_ne, mul_zero, add_zero, ge_iff_le]
      positivity
    have hu0_lo : (witnessU t).ofLp 0 ≥ -1 / 10 := by
      dsimp only [witnessU]; simp only [Matrix.cons_val_zero]; linarith [hexp_le1 ht]
    change _ ≤ _ + lam 1 * (2 * 1000 + 0 + _ + _ - _ - _ + 2) + _
    dsimp only [lam]; linarith
  have htraj_v : IsIIDOBTrajectory ex1Drift ex1InputMat witnessDistMat witnessDist δ 1 1 1 1 1 12
      witnessX witnessXHat witnessU v witnessXi witnessR := by
    rw [isIIDOBTrajectory_iff] at htraj_nom ⊢
    refine ⟨⟨htraj_nom.1.1, fun t ht ↦ hv_eq t ht ▸ htraj_nom.1.2 t ht⟩, htraj_nom.2.1,
      htraj_nom.2.2.1, fun t ht ↦ hv_eq t ht ▸ htraj_nom.2.2.2.1 t ht, htraj_nom.2.2.2.2⟩
  have hsafe := safeSet_forward_invariant_of_iidobCBFQP (T₁ := 10) (T₂ := 1) (ρ := 1) (ρTilde := 1)
    (vNom := witnessVNom) lam hparams (contDiff_ex1Drift.of_le le_top)
    (contDiff_ex1InputMat.of_le le_top) hp_cd (contDiff_ex1Barrier1.of_le le_top) hw_b
    (isHadamardDecomposition_canonicalHadamardDelta hψ_cd) le_rfl
    (hasUniformLowerRelDeg_one ex1Drift ex1InputMat witnessDistMat ex1Barrier1)
    (by norm_num) (by change 1 / (4 * κ) < 1; rw [hκ_eq]; norm_num) (by norm_num) (by norm_num)
    (by change lam 1 < 2 * κ; rw [hκ_eq]; dsimp [lam]; norm_num)
    (by change lam 0 < ζ; rw [hζ_eq]; dsimp [lam]; norm_num) htraj_v hfilt
    (fun _ hi ↦ absurd hi (by omega))
    (by
      dsimp only
      have hef0 : filteringError (dHatF 0)
          (iidobEstDisturbance ψ (witnessXi 0) (witnessX 0) (witnessXHat 0) (witnessU 0)) = 0 := by
        rw [filteringError_def, hfilt.1, sub_self]
      rw [Nat.sub_self, ecbfHierarchy_zero, hef0, filterLyapunov_def, norm_zero, hz0_sq,
        ex1Barrier1_def]; dsimp [witnessX]; norm_num)
    (by
      dsimp only; rw [hbar_eq, hz0_sq, hω_eq]
      have hdF0 : (dHatF 0).ofLp 0 = 1 / 5 := by
        rw [hfilt.1, hdHat_eq 0 (witnessXHat 0)]; dsimp [witnessDHat, witnessOnes]; norm_num
      have hu0 : (witnessU 0).ofLp 0 = -1 / 10 := by dsimp [witnessU]; norm_num
      have hr0 : witnessR 0 = 2 := by dsimp [witnessR]; norm_num
      rw [hdF0, hu0, hr0]; dsimp [witnessX]; norm_num)
    (fun _ xt _ ut rt _ dHatFT _ _ _ _ _ _ ↦ by
      rw [ereal_iSup_affine_nonneg_iff, exists_affine_nonneg_iff_ne_zero_or_nonneg]
      refine Or.inl fun h0 ↦ ?_
      have hc := congrArg (fun q ↦ q.ofLp 0) (hψ1_eq xt ut rt dHatFT |>.symm.trans h0)
      simp at hc)
  exact ⟨witnessDistMat, witnessDist, witnessX, witnessXHat, witnessU, witnessVNom, witnessXi,
    dHatF, witnessR, hw_ne, hz0_ne, he0_ne, hw_b, htraj_v, hfilt, hsafe⟩

end ClosedLoopSafeControlWitness

end Papers.arxiv_2309_06718
