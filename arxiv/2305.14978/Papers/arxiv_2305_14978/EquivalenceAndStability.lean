module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanael Bosch, Philipp Hennig, Filip
   Tronarp, "Probabilistic Exponential Integrators", arXiv:2305.14978,
   https://arxiv.org/abs/2305.14978v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Papers.arxiv_2305_14978.IOUPTransition

/-!
# Equivalence to the PEC Exponential Trapezoidal Rule and L-Stability

Complete formalization in Lean with standard axioms of Sections 3.4–3.5 and Appendices B–C of
Bosch, Hennig, and Tronarp (*Probabilistic Exponential Integrators*, `arXiv:2305.14978v1`): the
classic exponential Euler predictor and predict-evaluate-correct (PEC) exponential trapezoidal rule,
the once-integrated Ornstein–Uhlenbeck ($q = 1$) observation-transition and covariance identities
$H \Phi(h) = H$, $Q(h) H^\top = \Phi_{12}(h)$, $H Q(h) H^\top = h I$, the null-space factorization
of noiseless filtering covariances, exact equivalence between the `EKL` probabilistic exponential
integrator mean and the PEC exponential trapezoidal rule on equidistant grids for every nonzero
diffusion scale $\kappa \ne 0$, exactness on both the real and complex scalar Dahlquist linear test
equations $\dot{y} = \lambda y$ ($\lambda \in \mathbb{C}$) for all smoothness orders $q \ge 1$ and
Jacobian rules, and $A$-stability and $L$-stability of the exponential stability function
$R(z) = \exp(z)$.

## Main declarations

- `Papers.arxiv_2305_14978.expEulerStep`, `Papers.arxiv_2305_14978.expTrapPecStep`,
  `Papers.arxiv_2305_14978.expTrapPecStep_fst_eq_div_h`,
  `Papers.arxiv_2305_14978.expTrapPecRun`:
  exponential Euler predictor and classic predict-evaluate-correct exponential trapezoidal rule.
- `Papers.arxiv_2305_14978.peiObsMatrix_mul_ltiTransition_ioupDrift_one`,
  `Papers.arxiv_2305_14978.ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix`,
  `Papers.arxiv_2305_14978.extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_zero`,
  `Papers.arxiv_2305_14978.extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_one`,
  `Papers.arxiv_2305_14978.peiObsMatrix_mul_ltiNoiseCov_mul_transpose_one`,
  `Papers.arxiv_2305_14978.peiLiftMat`,
  `Papers.arxiv_2305_14978.obs_annihilates_iff_rank_one_block`,
  `Papers.arxiv_2305_14978.ekfPredictCov_mul_transpose_peiObsMatrix_of_kappa`,
  `Papers.arxiv_2305_14978.ekfPredictCov_mul_transpose_peiObsMatrix`: once-integrated OU ($q = 1$)
  transition and covariance identities and noiseless filtering covariance structure for arbitrary
  diffusion scale $\kappa$.
- `Papers.arxiv_2305_14978.peiExpTrapInit`,
  `Papers.arxiv_2305_14978.peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa`,
  `Papers.arxiv_2305_14978.peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa`,
  `Papers.arxiv_2305_14978.peiEklFilterRun_equidistant_eq_expTrapPecRun`,
  `Papers.arxiv_2305_14978.peiEklFilterRun_mean_zero_eq_expTrapPec`: exact multi-step
  equivalence between the $q = 1$ `EKL` probabilistic exponential integrator mean and the PEC
  exponential trapezoidal rule on equidistant grids for every $\kappa \ne 0$.
- `Papers.arxiv_2305_14978.IsAStable`,
  `Papers.arxiv_2305_14978.isAStable_iff_isAStableAmplification`,
  `Papers.arxiv_2305_14978.IsLStable`, `Papers.arxiv_2305_14978.peiStabilityFunction`,
  `Papers.arxiv_2305_14978.complexToVec`, `Papers.arxiv_2305_14978.vecToComplex`,
  `Papers.arxiv_2305_14978.complexMulMatrix`,
  `Papers.arxiv_2305_14978.complexMulMatrix_mulVec`,
  `Papers.arxiv_2305_14978.exp_smul_complexMulMatrix`,
  `Papers.arxiv_2305_14978.pei_dahlquist_test_step`,
  `Papers.arxiv_2305_14978.pei_dahlquist_test_run`,
  `Papers.arxiv_2305_14978.pei_dahlquist_test_equidistant_step`,
  `Papers.arxiv_2305_14978.pei_dahlquist_scalar_test_step`,
  `Papers.arxiv_2305_14978.pei_dahlquist_complex_test_step`,
  `Papers.arxiv_2305_14978.isAStable_peiStabilityFunction`,
  `Papers.arxiv_2305_14978.isLStable_peiStabilityFunction`,
  `Papers.arxiv_2305_14978.norm_peiStabilityFunction_lt_one`,
  `Papers.arxiv_2305_14978.pei_is_lStable`,
  `Papers.arxiv_2305_14978.exists_expTrapPec_and_stability_witness`,
  `Papers.arxiv_2305_14978.exists_complex_dahlquist_and_kappa_witness`: $A$-stability,
  $L$-stability, exactness on real and complex Dahlquist linear test problems for all $q \ge 1$ and
  Jacobian rules, and non-degenerate intended-domain witnesses.

## Source correspondence

- `paper.tex` (`arXiv:2305.14978v1`):
  - `\label{prop:exp-trapezoidal}`, `\label{eq:exptrap:trap}`:
    `expEulerStep`, `expTrapPecStep`, `expTrapPecStep_fst_eq_div_h`, `expTrapPecRun`,
    `peiExpTrapInit`, `peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa`,
    `peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa`,
    `peiEklFilterRun_equidistant_eq_expTrapPecRun`,
    `peiEklFilterRun_mean_zero_eq_expTrapPec`.
  - `\label{prop:l-stability}`: `IsAStable`, `IsLStable`, `peiStabilityFunction`,
    `pei_dahlquist_test_step`, `pei_dahlquist_test_run`, `pei_dahlquist_test_equidistant_step`,
    `pei_dahlquist_scalar_test_step`, `pei_dahlquist_complex_test_step`,
    `isAStable_peiStabilityFunction`, `isLStable_peiStabilityFunction`,
    `norm_peiStabilityFunction_lt_one`, `pei_is_lStable`.
- `appendix.tex` (`arXiv:2305.14978v1`):
  - `\label{sec:equivalence-proof}`,
    `\label{sec:equivalence-proof:proof}`:
    `peiObsMatrix_mul_ltiTransition_ioupDrift_one`,
    `ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix`,
    `extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_zero`,
    `extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_one`,
    `peiObsMatrix_mul_ltiNoiseCov_mul_transpose_one`, `peiLiftMat`,
    `obs_annihilates_iff_rank_one_block`,
    `ekfPredictCov_mul_transpose_peiObsMatrix_of_kappa`,
    `ekfPredictCov_mul_transpose_peiObsMatrix`,
    `peiExpTrapInit`, `peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa`,
    `peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa`,
    `peiEklFilterRun_equidistant_eq_expTrapPecRun`,
    `peiEklFilterRun_mean_zero_eq_expTrapPec`.
  - `\label{appendix:l-stability}`: `IsAStable`, `isAStable_iff_isAStableAmplification`,
    `IsLStable`, `peiStabilityFunction`, `complexToVec`, `vecToComplex`, `complexMulMatrix`,
    `complexMulMatrix_mulVec`, `exp_smul_complexMulMatrix`,
    `pei_dahlquist_test_step`, `pei_dahlquist_test_run`,
    `pei_dahlquist_test_equidistant_step`, `pei_dahlquist_scalar_test_step`,
    `pei_dahlquist_complex_test_step`,
    `isAStable_peiStabilityFunction`, `isLStable_peiStabilityFunction`,
    `norm_peiStabilityFunction_lt_one`, `pei_is_lStable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Matrix Topology

namespace Papers.arxiv_2305_14978

/-! ### 1. Classic PEC Exponential Trapezoidal Rule -/

section ExpTrapezoidalScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step explicit exponential Euler update
$y_{n+1} = \varphi_0(h L) y_n + h \varphi_1(h L) N(y_n)$ for an autonomous semilinear ODE
$\dot{y} = L y + N(y)$. -/
noncomputable def expEulerStep (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (h • L) *ᵥ y + h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N y)

/-- Definitional unfolding of `expEulerStep`. -/
theorem expEulerStep_def (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (y : ι → ℝ) :
    expEulerStep L N h y =
      NormedSpace.exp (h • L) *ᵥ y + h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N y) := rfl

@[simp, grind =]
theorem expEulerStep_apply (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (y : ι → ℝ)
    (i : ι) :
    expEulerStep L N h y i =
      (NormedSpace.exp (h • L) *ᵥ y) i + h * (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N y) i :=
  rfl

/-- At zero step size $h = 0$, `expEulerStep` leaves the state unchanged. -/
@[simp]
theorem expEulerStep_zero (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    expEulerStep L N 0 y = y := by
  simp [expEulerStep_def]

/-- Single-step classic exponential trapezoidal rule in predict-evaluate-correct (PEC) mode:
given $(y_n, \tilde{y}_n)$, predicts
$\tilde{y}_{n+1} = \varphi_0(h L) y_n + h \varphi_1(h L) N(\tilde{y}_n)$ and corrects
$y_{n+1} = \tilde{y}_{n+1} - h \varphi_2(h L) (N(\tilde{y}_n) - N(\tilde{y}_{n+1}))$. -/
noncomputable def expTrapPecStep (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y yTilde : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  let yTildeNext :=
    NormedSpace.exp (h • L) *ᵥ y + h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTilde)
  let yNext :=
    yTildeNext - h • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ (N yTilde - N yTildeNext))
  (yNext, yTildeNext)

/-- Definitional unfolding of `expTrapPecStep`. -/
theorem expTrapPecStep_def (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y yTilde : ι → ℝ) :
    expTrapPecStep L N h y yTilde =
      let yTildeNext :=
        NormedSpace.exp (h • L) *ᵥ y + h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTilde)
      let yNext :=
        yTildeNext - h • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ (N yTilde - N yTildeNext))
      (yNext, yTildeNext) := rfl

@[simp, grind =]
theorem expTrapPecStep_snd (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y yTilde : ι → ℝ) :
    (expTrapPecStep L N h y yTilde).2 =
      NormedSpace.exp (h • L) *ᵥ y + h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTilde) :=
  rfl

@[simp, grind =]
theorem expTrapPecStep_fst (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y yTilde : ι → ℝ) :
    (expTrapPecStep L N h y yTilde).1 =
      (expTrapPecStep L N h y yTilde).2 -
        h • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ
          (N yTilde - N (expTrapPecStep L N h y yTilde).2)) := rfl

/-- When $y_n = \tilde{y}_n$, the predictor component `(expTrapPecStep L N h y y).2` coincides
with `expEulerStep L N h y`. -/
theorem expTrapPecStep_snd_self (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y : ι → ℝ) :
    (expTrapPecStep L N h y y).2 = expEulerStep L N h y := rfl

/-- Divided-difference form of the PEC exponential trapezoidal corrector for $h \ne 0$:
$y_{n+1} = \varphi_0(h L) y_n + h \varphi_1(h L) N(\tilde{y}_n) +
h^2 \varphi_2(h L) \frac{N(\tilde{y}_{n+1}) - N(\tilde{y}_n)}{h}$. -/
theorem expTrapPecStep_fst_eq_div_h (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) {h : ℝ}
    (hh : h ≠ 0) (y yTilde : ι → ℝ) :
    let yTildeNext := (expTrapPecStep L N h y yTilde).2
    (expTrapPecStep L N h y yTilde).1 =
      NormedSpace.exp (h • L) *ᵥ y + h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTilde) +
        (h ^ 2) • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ
          ((h⁻¹) • (N yTildeNext - N yTilde))) := by
  intro yTildeNext
  have hdiff : N yTilde - N yTildeNext = -(N yTildeNext - N yTilde) := (neg_sub _ _).symm
  have hscale : h ^ 2 * h⁻¹ = h := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hh, mul_one]
  rw [expTrapPecStep_fst, hdiff, Matrix.mulVec_neg, smul_neg, sub_neg_eq_add,
    Matrix.mulVec_smul, smul_smul, hscale]
  rfl

/-- Multi-step trajectory $(n \mapsto (y_n, \tilde{y}_n))$ of the PEC exponential trapezoidal rule
initialized at $(y_0, y_0)$. -/
noncomputable def expTrapPecRun (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (y₀ : ι → ℝ) : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => (y₀, y₀)
  | n + 1 =>
      let prev := expTrapPecRun L N h y₀ n
      expTrapPecStep L N h prev.1 prev.2

/-- Recursor characterization of `expTrapPecRun`. -/
theorem expTrapPecRun_def (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (y₀ : ι → ℝ) :
    expTrapPecRun L N h y₀ =
      Nat.rec (y₀, y₀) fun _ prev ↦ expTrapPecStep L N h prev.1 prev.2 := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [expTrapPecRun, ih]

@[simp, grind =]
theorem expTrapPecRun_zero (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (y₀ : ι → ℝ) :
    expTrapPecRun L N h y₀ 0 = (y₀, y₀) := rfl

@[simp, grind =]
theorem expTrapPecRun_succ (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (y₀ : ι → ℝ)
    (n : ℕ) :
    expTrapPecRun L N h y₀ (n + 1) =
      let prev := expTrapPecRun L N h y₀ n
      expTrapPecStep L N h prev.1 prev.2 := rfl

end ExpTrapezoidalScheme

/-! ### 2. Once-Integrated OU Transition & Covariance Identities -/

section OnceIntegratedOUIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Observation-Transition Invariance (`prop:QH` part 1)**: for the once-integrated
Ornstein–Uhlenbeck prior ($q = 1$), the `EKL` observation matrix $H = E_1 - L E_0$ is invariant
under right-multiplication by the transition matrix $\Phi(h) = \exp(h A_{\mathrm{IOUP}(d, 1)})$:
$H \Phi(h) = H$. -/
theorem peiObsMatrix_mul_ltiTransition_ioupDrift_one (L : Matrix ι ι ℝ) (h : ℝ) :
    peiObsMatrix le_rfl L * ltiTransition (ioupDrift 1 L) h = peiObsMatrix le_rfl L := by
  set Φ := ltiTransition (ioupDrift 1 L) h
  ext i ⟨c, j⟩
  let M (r : Fin 2) : Matrix ι (Fin 2 × ι) ℝ := selectMatrix 1 (r : Fin 2) * Φ
  let M₀ : Matrix ι (Fin 2 × ι) ℝ := L * selectMatrix 1 (0 : Fin 2)
  have hrow1 (r : Fin 2) (k : ι) :
      M r k (c, j) = NumericalAnalysis.extractBlock Φ r c k j := by
    simp only [M, Matrix.mul_apply, selectMatrix_apply, Fintype.sum_prod_type,
      NumericalAnalysis.extractBlock_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  simp only [peiObsMatrix_def, ekfObsMatrix_def, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.sub_apply]
  change M 1 i (c, j) - (L * M 0) i (c, j) =
    selectMatrix 1 (1 : Fin 2) i (c, j) - M₀ i (c, j)
  rw [hrow1 1 i]
  have hL0 : (L * M 0) i (c, j) =
      (L * NumericalAnalysis.extractBlock Φ 0 c) i j := by
    simp only [Matrix.mul_apply, hrow1 0, NumericalAnalysis.extractBlock_apply]
  rw [hL0]
  fin_cases c
  · simp only [Fin.zero_eta]
    have h10 : NumericalAnalysis.extractBlock Φ 1 0 = 0 :=
      extractBlock_ltiTransition_ioupDrift_last_lt 1 L h (c := 0) (by decide)
    have h00 : NumericalAnalysis.extractBlock Φ 0 0 = 1 := by
      rw [extractBlock_ltiTransition_ioupDrift_lt_lt 1 L h (r := 0) (c := 0)
          (by decide) (by decide), ltiTransition_def, extractBlock_exp_smul_iwpDrift]
      simp
    rw [h10, h00, Matrix.mul_one, Matrix.zero_apply, zero_sub]
    simp [M₀, Matrix.mul_apply, selectMatrix_apply]
  · simp only [Fin.mk_one]
    have h11 : NumericalAnalysis.extractBlock Φ 1 1 = NormedSpace.exp (h • L) :=
      extractBlock_ltiTransition_ioupDrift_last_last 1 L h
    have h01 : NumericalAnalysis.extractBlock Φ 0 1 =
        h • NumericalAnalysis.phiSeries 1 (h • L) := by
      simpa using extractBlock_ltiTransition_ioupDrift_lt_last 1 L h (r := 0) (by decide)
    have hLphi : L * (h • NumericalAnalysis.phiSeries 1 (h • L)) =
        NormedSpace.exp (h • L) - 1 := by
      rw [Matrix.mul_smul, ← Matrix.smul_mul, mul_phiSeries_one (h • L)]
    rw [h11, h01, hLphi, Matrix.sub_apply, sub_sub_cancel]
    simp [M₀, Matrix.mul_apply, selectMatrix_apply, Matrix.one_apply]

/-- **Process-Noise Cross-Covariance Identity (`prop:QH` part 2)**: for the once-integrated
Ornstein–Uhlenbeck prior ($q = 1$), right-multiplying the unit-diffusion process noise covariance
$Q(h)$ by $H^\top = (E_1 - L E_0)^\top$ yields
$\Phi_{12}(h) = [h^2 \varphi_2(h L); h \varphi_1(h L)]$. -/
theorem ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix (L : Matrix ι ι ℝ) (h : ℝ) :
    ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ =
      ioupPhi12 1 L h := by
  set A := ioupDrift 1 L
  set B := ioupDiffusion (ι := ι) 1
  set H := peiObsMatrix (ι := ι) le_rfl L
  have hHB : ∀ τ : ℝ, (Bᵀ * (ltiTransition A τ)ᵀ) * Hᵀ = 1 := fun τ ↦ by
    have h1 : H * ltiTransition A τ * B = 1 := by
      rw [peiObsMatrix_mul_ltiTransition_ioupDrift_one]
      simp [B, peiObsMatrix_def, ekfObsMatrix_def, ioupDiffusion_def, iwpDiffusion_def,
        Matrix.sub_mul, Matrix.mul_assoc, selectMatrix_mul_transpose]
    calc (Bᵀ * (ltiTransition A τ)ᵀ) * Hᵀ
        = (H * ltiTransition A τ * B)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (1 : Matrix ι ι ℝ)ᵀ := by rw [h1]
      _ = 1 := Matrix.transpose_one
  ext ⟨r, i⟩ j
  rw [ltiNoiseCov_mul_eq_integral_tau]
  have hint_eq : (fun τ : ℝ ↦
      ((ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) * Hᵀ) (r, i) j) =
      fun τ : ℝ ↦ NumericalAnalysis.extractBlock (ltiTransition A τ) r 1 i j := by
    funext τ
    have hmat : (ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) * Hᵀ =
        ltiTransition A τ * (selectMatrix 1 1)ᵀ := by
      calc (ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) * Hᵀ
          = ltiTransition A τ * B * ((Bᵀ * (ltiTransition A τ)ᵀ) * Hᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = ltiTransition A τ * (selectMatrix 1 1)ᵀ := by
            rw [hHB τ, Matrix.mul_one]; rfl
    rw [hmat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, selectMatrix_apply, Fintype.sum_prod_type,
      NumericalAnalysis.extractBlock_apply]
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h1; exact (h1 (Finset.mem_univ (1 : Fin 2))).elim
  rw [hint_eq]
  fin_cases r
  · simp only [Fin.zero_eta]
    have hblk : (fun τ : ℝ ↦ NumericalAnalysis.extractBlock (ltiTransition A τ) 0 1 i j) =
        fun τ : ℝ ↦ (τ ^ 1 • NumericalAnalysis.phiSeries 1 (τ • L)) i j := by
      funext τ
      have h01 := extractBlock_ltiTransition_ioupDrift_lt_last 1 L τ (r := 0) (by decide)
      simpa using congr_fun (congr_fun h01 i) j
    rw [hblk, integral_pow_smul_phiSeries 1 L h i j]
    rfl
  · simp only [Fin.mk_one]
    have hblk : (fun τ : ℝ ↦ NumericalAnalysis.extractBlock (ltiTransition A τ) 1 1 i j) =
        fun τ : ℝ ↦ (τ ^ 0 • NumericalAnalysis.phiSeries 0 (τ • L)) i j := by
      funext τ
      have h11 := extractBlock_ltiTransition_ioupDrift_last_last 1 L τ
      simpa using congr_fun (congr_fun h11 i) j
    rw [hblk, integral_pow_smul_phiSeries 0 L h i j]
    rfl

/-- Top $\iota \times \iota$ block (row `0`) of $Q(h) H^\top$ at $q = 1$: equals
$h^2 \varphi_2(h L)$. -/
theorem extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_zero (L : Matrix ι ι ℝ) (h : ℝ) :
    (Matrix.of fun i j ↦
      (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ) (0, i) j) =
      (h ^ 2) • NumericalAnalysis.phiSeries 2 (h • L) := by
  rw [ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix]
  simpa using ioupPhi12_block 1 L h 0

/-- Bottom $\iota \times \iota$ block (row `1`) of $Q(h) H^\top$ at $q = 1$: equals
$h \varphi_1(h L)$. -/
theorem extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_one (L : Matrix ι ι ℝ) (h : ℝ) :
    (Matrix.of fun i j ↦
      (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ) (1, i) j) =
      h • NumericalAnalysis.phiSeries 1 (h • L) := by
  rw [ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix]
  simpa using ioupPhi12_block 1 L h 1

/-- Selection-matrix row `0` extraction of $Q(h) H^\top$ at $q = 1$:
$E_0 (Q(h) H^\top) = h^2 \varphi_2(h L)$. -/
theorem selectMatrix_zero_mul_ltiNoiseCov_mul_transpose (L : Matrix ι ι ℝ) (h : ℝ) :
    selectMatrix 1 0 *
      (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ) =
      (h ^ 2) • NumericalAnalysis.phiSeries 2 (h • L) := by
  rw [← extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_zero L h]
  ext i j
  simp only [Matrix.mul_apply, selectMatrix_apply, Fintype.sum_prod_type, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro h0; exact (h0 (Finset.mem_univ (0 : Fin 2))).elim

/-- Selection-matrix row `1` extraction of $Q(h) H^\top$ at $q = 1$:
$E_1 (Q(h) H^\top) = h \varphi_1(h L)$. -/
theorem selectMatrix_one_mul_ltiNoiseCov_mul_transpose (L : Matrix ι ι ℝ) (h : ℝ) :
    selectMatrix 1 1 *
      (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ) =
      h • NumericalAnalysis.phiSeries 1 (h • L) := by
  rw [← extractBlock_ltiNoiseCov_ioupDrift_one_mul_transpose_one L h]
  ext i j
  simp only [Matrix.mul_apply, selectMatrix_apply, Fintype.sum_prod_type, Matrix.of_apply]
  rw [Finset.sum_eq_single (1 : Fin 2)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro h1; exact (h1 (Finset.mem_univ (1 : Fin 2))).elim

/-- **Projected Process-Noise Covariance Identity (`prop:HQH` part 3)**: for the once-integrated
Ornstein–Uhlenbeck prior ($q = 1$), $H Q(h) H^\top = h I$ for all $h \in \mathbb{R}$. -/
theorem peiObsMatrix_mul_ltiNoiseCov_mul_transpose_one (L : Matrix ι ι ℝ) (h : ℝ) :
    peiObsMatrix le_rfl L * ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h *
      (peiObsMatrix le_rfl L)ᵀ = h • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.mul_assoc]
  conv_lhs =>
    arg 1
    rw [peiObsMatrix_def, ekfObsMatrix_def]
  rw [Fin.mk_one, Matrix.sub_mul, Matrix.mul_assoc,
    selectMatrix_one_mul_ltiNoiseCov_mul_transpose,
    selectMatrix_zero_mul_ltiNoiseCov_mul_transpose]
  have hL : L * ((h ^ 2) • NumericalAnalysis.phiSeries 2 (h • L)) =
      h • (NumericalAnalysis.phiSeries 1 (h • L) - 1) := by
    calc L * ((h ^ 2) • NumericalAnalysis.phiSeries 2 (h • L))
        = h • ((h • L) * NumericalAnalysis.phiSeries 2 (h • L)) := by
          rw [sq, mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]
      _ = h • (NumericalAnalysis.phiSeries 1 (h • L) - 1) := by
          rw [mul_phiSeries_two (h • L)]
  rw [hL, ← smul_sub, sub_sub_cancel]

/-- Lifting matrix $V_L = E_0^\top + E_1^\top L = \begin{bmatrix} I \\ L \end{bmatrix}$ spanning
the kernel of $H = E_1 - L E_0$ for $q = 1$. -/
def peiLiftMat (L : Matrix ι ι ℝ) : Matrix (Fin 2 × ι) ι ℝ :=
  (selectMatrix 1 0)ᵀ + (selectMatrix 1 1)ᵀ * L

/-- Definitional unfolding of `peiLiftMat`. -/
theorem peiLiftMat_def (L : Matrix ι ι ℝ) :
    peiLiftMat L = (selectMatrix 1 0)ᵀ + (selectMatrix 1 1)ᵀ * L := rfl

@[simp, grind =]
theorem peiLiftMat_apply (L : Matrix ι ι ℝ) (x : Fin 2 × ι) (j : ι) :
    peiLiftMat L x j =
      if x.1 = 0 then (if x.2 = j then 1 else 0) else L x.2 j := by
  simp only [peiLiftMat, Matrix.add_apply, Matrix.transpose_apply, selectMatrix_apply,
    Matrix.mul_apply]
  rcases x with ⟨r, i⟩
  fin_cases r
  · simp [eq_comm]
  · simp

/-- Left-multiplying `peiLiftMat L` by `selectMatrix 1 0` extracts the identity block `1`. -/
@[simp]
theorem selectMatrix_zero_mul_peiLiftMat (L : Matrix ι ι ℝ) :
    selectMatrix 1 (0 : Fin 2) * peiLiftMat L = (1 : Matrix ι ι ℝ) := by
  ext i j
  simp [Matrix.mul_apply, selectMatrix_apply, peiLiftMat_apply, Fintype.sum_prod_type,
    Matrix.one_apply]

/-- Left-multiplying `peiLiftMat L` by `selectMatrix 1 1` extracts `L`. -/
@[simp]
theorem selectMatrix_one_mul_peiLiftMat (L : Matrix ι ι ℝ) :
    selectMatrix 1 (1 : Fin 2) * peiLiftMat L = L := by
  ext i j
  simp [Matrix.mul_apply, selectMatrix_apply, peiLiftMat_apply, Fintype.sum_prod_type]

/-- Kernel annihilation $H V_L = 0$. -/
@[simp]
theorem peiObsMatrix_mul_peiLiftMat (L : Matrix ι ι ℝ) :
    peiObsMatrix le_rfl L * peiLiftMat L = 0 := by
  rw [peiObsMatrix_def, ekfObsMatrix_def, Matrix.sub_mul, Matrix.mul_assoc]
  change selectMatrix 1 (1 : Fin 2) * peiLiftMat L -
    L * (selectMatrix 1 (0 : Fin 2) * peiLiftMat L) = 0
  simp

/-- **Noiseless Filtering Covariance Structure (`eq:filtcovstructure`)**: a symmetric covariance
matrix $P \in \mathbb{R}^{(\mathrm{Fin}\,2 \times \iota) \times (\mathrm{Fin}\,2 \times \iota)}$
satisfies $H P = 0$ if and only if $P = V_L P_{0,0} V_L^\top$. -/
theorem obs_annihilates_iff_rank_one_block (L : Matrix ι ι ℝ)
    {P : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hSymm : P.IsSymm) :
    peiObsMatrix le_rfl L * P = 0 ↔
      P = peiLiftMat L * NumericalAnalysis.extractBlock P 0 0 * (peiLiftMat L)ᵀ := by
  constructor
  · intro hHP
    have hblk_rel (c : Fin 2) :
        NumericalAnalysis.extractBlock P 1 c = L * NumericalAnalysis.extractBlock P 0 c := by
      have h0 : selectMatrix 1 1 * P * (selectMatrix 1 c)ᵀ -
          L * (selectMatrix 1 0 * P * (selectMatrix 1 c)ᵀ) = 0 := by
        calc selectMatrix 1 1 * P * (selectMatrix 1 c)ᵀ -
              L * (selectMatrix 1 0 * P * (selectMatrix 1 c)ᵀ)
            = (peiObsMatrix le_rfl L * P) * (selectMatrix 1 c)ᵀ := by
              simp [peiObsMatrix_def, ekfObsMatrix_def, Matrix.sub_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hHP, Matrix.zero_mul]
      rw [selectMatrix_mul_mul_transpose, selectMatrix_mul_mul_transpose] at h0
      exact sub_eq_zero.mp h0
    have hP00_symm : (NumericalAnalysis.extractBlock P 0 0).IsSymm := by
      ext i j
      exact congr_fun (congr_fun hSymm (0, i)) (0, j)
    have hP01 : NumericalAnalysis.extractBlock P 0 1 =
        NumericalAnalysis.extractBlock P 0 0 * Lᵀ := by
      have htr : (NumericalAnalysis.extractBlock P 1 0)ᵀ =
          NumericalAnalysis.extractBlock P 0 1 := by
        ext i j
        exact congr_fun (congr_fun hSymm (0, i)) (1, j)
      rw [← htr, hblk_rel 0, Matrix.transpose_mul, hP00_symm.eq]
    have hP11 : NumericalAnalysis.extractBlock P 1 1 =
        L * NumericalAnalysis.extractBlock P 0 0 * Lᵀ := by
      rw [hblk_rel 1, hP01, Matrix.mul_assoc]
    ext ⟨r, i⟩ ⟨c, j⟩
    change NumericalAnalysis.extractBlock P r c i j =
      NumericalAnalysis.extractBlock
        (peiLiftMat L * NumericalAnalysis.extractBlock P 0 0 * (peiLiftMat L)ᵀ) r c i j
    have hfact (a b : Fin 2) :
        NumericalAnalysis.extractBlock
            (peiLiftMat L * NumericalAnalysis.extractBlock P 0 0 * (peiLiftMat L)ᵀ) a b =
          (selectMatrix 1 a * peiLiftMat L) * NumericalAnalysis.extractBlock P 0 0 *
            (selectMatrix 1 b * peiLiftMat L)ᵀ := by
      rw [← selectMatrix_mul_mul_transpose, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hfact]
    fin_cases r <;> fin_cases c
    · simp only [Fin.zero_eta, selectMatrix_zero_mul_peiLiftMat, Matrix.one_mul,
        Matrix.transpose_one, Matrix.mul_one]
    · simp only [Fin.zero_eta, Fin.mk_one, selectMatrix_zero_mul_peiLiftMat,
        selectMatrix_one_mul_peiLiftMat, Matrix.one_mul]
      exact congr_fun (congr_fun hP01 i) j
    · simp only [Fin.zero_eta, Fin.mk_one, selectMatrix_one_mul_peiLiftMat,
        selectMatrix_zero_mul_peiLiftMat, Matrix.transpose_one, Matrix.mul_one]
      exact congr_fun (congr_fun (hblk_rel 0) i) j
    · simp only [Fin.mk_one, selectMatrix_one_mul_peiLiftMat]
      exact congr_fun (congr_fun hP11 i) j
  · intro hP
    rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, peiObsMatrix_mul_peiLiftMat,
      Matrix.zero_mul, Matrix.zero_mul]

/-- **Prediction Cross-Covariance Identity for Arbitrary Diffusion (`prob:HSigmapH`)**: if $P$ is
symmetric and satisfies $H P = 0$, then for every diffusion scale $\kappa \in \mathbb{R}$ and step
size $h \in \mathbb{R}$, $\Sigma_{\mathrm{pred}} H^\top = \kappa^2 Q(h) H^\top$. -/
theorem ekfPredictCov_mul_transpose_peiObsMatrix_of_kappa (L : Matrix ι ι ℝ) (κ : ℝ)
    {P : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hSymm : P.IsSymm)
    (hHP : peiObsMatrix le_rfl L * P = 0) (h : ℝ) :
    ekfPredictCov (ltiTransition (ioupDrift 1 L) h)
      (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h) κ P * (peiObsMatrix le_rfl L)ᵀ =
      (κ ^ 2) • (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ) := by
  have hP_struct := (obs_annihilates_iff_rank_one_block L hSymm).mp hHP
  have hPHT : P * (peiObsMatrix le_rfl L)ᵀ = 0 := by
    calc P * (peiObsMatrix le_rfl L)ᵀ
        = (peiLiftMat L * NumericalAnalysis.extractBlock P 0 0 * (peiLiftMat L)ᵀ) *
            (peiObsMatrix le_rfl L)ᵀ := by
          conv_lhs =>
            arg 1
            rw [hP_struct]
      _ = peiLiftMat L * NumericalAnalysis.extractBlock P 0 0 *
            (peiObsMatrix le_rfl L * peiLiftMat L)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [peiObsMatrix_mul_peiLiftMat, Matrix.transpose_zero, Matrix.mul_zero]
  rw [ekfPredictCov_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.transpose_mul, peiObsMatrix_mul_ltiTransition_ioupDrift_one, hPHT, Matrix.mul_zero,
    zero_add, Matrix.smul_mul]

/-- **Prediction Cross-Covariance Identity (`prob:HSigmapH`)**: if $P$ is symmetric and satisfies
$H P = 0$, then for unit diffusion $\kappa = 1$ and every step size $h \in \mathbb{R}$,
$\Sigma_{\mathrm{pred}} H^\top = Q(h) H^\top$. -/
theorem ekfPredictCov_mul_transpose_peiObsMatrix (L : Matrix ι ι ℝ)
    {P : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hSymm : P.IsSymm)
    (hHP : peiObsMatrix le_rfl L * P = 0) (h : ℝ) :
    ekfPredictCov (ltiTransition (ioupDrift 1 L) h)
      (ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h) 1 P * (peiObsMatrix le_rfl L)ᵀ =
      ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h * (peiObsMatrix le_rfl L)ᵀ := by
  simpa using ekfPredictCov_mul_transpose_peiObsMatrix_of_kappa L 1 hSymm hHP h

end OnceIntegratedOUIdentities

/-! ### 3. Equivalence to the PEC Exponential Trapezoidal Rule -/

section EquivalenceProof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial Gaussian state moments $(\mu_0, \Sigma_0) = ([y_0; L y_0 + N(y_0)], 0)$ of the
once-integrated Ornstein–Uhlenbeck `EKL` solver in Proposition `prop:exp-trapezoidal`. -/
noncomputable def peiExpTrapInit (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (y₀ : ι → ℝ) :
    (Fin 2 × ι → ℝ) × Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  ((selectMatrix 1 0)ᵀ *ᵥ y₀ + (selectMatrix 1 1)ᵀ *ᵥ (L *ᵥ y₀ + N y₀), 0)

/-- Definitional unfolding of `peiExpTrapInit`. -/
theorem peiExpTrapInit_def (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (y₀ : ι → ℝ) :
    peiExpTrapInit L N y₀ =
      ((selectMatrix 1 0)ᵀ *ᵥ y₀ + (selectMatrix 1 1)ᵀ *ᵥ (L *ᵥ y₀ + N y₀), 0) := rfl

@[simp, grind =]
theorem peiExpTrapInit_fst (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (y₀ : ι → ℝ) :
    (peiExpTrapInit L N y₀).1 =
      (selectMatrix 1 0)ᵀ *ᵥ y₀ + (selectMatrix 1 1)ᵀ *ᵥ (L *ᵥ y₀ + N y₀) := rfl

@[simp, grind =]
theorem peiExpTrapInit_snd (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ)) (y₀ : ι → ℝ) :
    (peiExpTrapInit L N y₀).2 = 0 := rfl

/-- Zeroth derivative block of `(peiExpTrapInit L N y₀).1` equals `y₀`. -/
theorem selectMatrix_zero_mulVec_peiExpTrapInit_fst (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ))
    (y₀ : ι → ℝ) :
    selectMatrix 1 0 *ᵥ (peiExpTrapInit L N y₀).1 = y₀ := by
  rw [peiExpTrapInit_fst, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    selectMatrix_mul_transpose, selectMatrix_mul_transpose]
  simp

/-- First derivative block of `(peiExpTrapInit L N y₀).1` equals $L y_0 + N(y_0)$. -/
theorem selectMatrix_one_mulVec_peiExpTrapInit_fst (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ))
    (y₀ : ι → ℝ) :
    selectMatrix 1 1 *ᵥ (peiExpTrapInit L N y₀).1 = L *ᵥ y₀ + N y₀ := by
  rw [peiExpTrapInit_fst, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    selectMatrix_mul_transpose, selectMatrix_mul_transpose]
  simp

private theorem exp_smul_commute_self (L : Matrix ι ι ℝ) (h : ℝ) :
    NormedSpace.exp (h • L) * L = L * NormedSpace.exp (h • L) := by
  have hcomm : Commute (h • L) L := (Commute.refl L).smul_left h
  simpa using (NumericalAnalysis.commute_phiSeries 0 hcomm).eq

/-- **Inductive Trajectory Equivalence for Arbitrary Diffusion (`sec:equivalence-proof:proof`)**:
for every nonzero diffusion scale $\kappa \ne 0$, nonzero step size $h \ne 0$, autonomous
nonlinearity $N$, and equidistant grid $t_n = n h$, the $n$-th `EKL` filtering state
$(\mu_n, \Sigma_n)$ starting from `peiExpTrapInit L N y₀` satisfies $\Sigma_n = \Sigma_n^\top$,
$H \Sigma_n = 0$, $E_0 \mu_n = y_n$, and $E_1 \mu_n = L y_n + N(\tilde{y}_n)$, where
$(y_n, \tilde{y}_n)$ is the $n$-th iterate of the classic PEC exponential trapezoidal rule. -/
theorem peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → (ι → ℝ)) {κ h : ℝ} (hκ : κ ≠ 0) (hh : h ≠ 0) (y₀ : ι → ℝ) (n : ℕ) :
    let st :=
      peiEklFilterRun le_rfl L (fun y _ ↦ N y) κ (fun k ↦ (k : ℝ) * h)
        (peiExpTrapInit L N y₀) n
    let pec := expTrapPecRun L N h y₀ n
    ((st.2).IsSymm ∧ peiObsMatrix le_rfl L * st.2 = 0) ∧
      (selectMatrix 1 0 *ᵥ st.1 = pec.1 ∧ selectMatrix 1 1 *ᵥ st.1 = L *ᵥ pec.1 + N pec.2) := by
  induction n with
  | zero =>
    refine ⟨⟨Matrix.isSymm_zero, Matrix.mul_zero _⟩,
      selectMatrix_zero_mulVec_peiExpTrapInit_fst L N y₀,
      selectMatrix_one_mulVec_peiExpTrapInit_fst L N y₀⟩
  | succ n ih =>
    rcases ih with ⟨⟨hSymm, hHP⟩, hμ0, hμ1⟩
    set st :=
      peiEklFilterRun le_rfl L (fun y _ ↦ N y) κ (fun k ↦ (k : ℝ) * h)
        (peiExpTrapInit L N y₀) n
    set yₙ := (expTrapPecRun L N h y₀ n).1
    set yTildeₙ := (expTrapPecRun L N h y₀ n).2
    set Φ := ltiTransition (ioupDrift 1 L) h
    set Q := ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) h
    set H := peiObsMatrix (ι := ι) le_rfl L
    have hdt : (((n + 1 : ℕ) : ℝ) * h) - ((n : ℝ) * h) = h := by push_cast; ring
    have hstep :
        peiEklFilterRun le_rfl L (fun y _ ↦ N y) κ (fun k ↦ (k : ℝ) * h)
          (peiExpTrapInit L N y₀) (n + 1) =
        (ekfCorrectMean le_rfl (semilinearField L (fun y _ ↦ N y)) H
            (ekfPredictMean Φ st.1) (ekfPredictCov Φ Q κ st.2) (((n + 1 : ℕ) : ℝ) * h),
          ekfCorrectCov H (ekfPredictCov Φ Q κ st.2)) := by
      rw [peiEklFilterRun_succ, peiEklStep_eq, hdt]
    set μPred := ekfPredictMean Φ st.1
    set Ppred := ekfPredictCov Φ Q κ st.2
    set yTildeNext := (expTrapPecStep L N h yₙ yTildeₙ).2
    set yNext := (expTrapPecStep L N h yₙ yTildeₙ).1
    have hμPred0 : selectMatrix 1 0 *ᵥ μPred = yTildeNext := by
      dsimp only [μPred]
      rw [ekfPredictMean_def, selectMatrix_mulVec, NumericalAnalysis.extractBlockVec_mulVec,
        Fin.sum_univ_two, ← selectMatrix_mulVec, ← selectMatrix_mulVec, hμ0, hμ1]
      have h00 : NumericalAnalysis.extractBlock Φ 0 0 = 1 := by
        rw [extractBlock_ltiTransition_ioupDrift_lt_lt 1 L h (r := 0) (c := 0)
            (by decide) (by decide), ltiTransition_def, extractBlock_exp_smul_iwpDrift]
        simp
      have h01 : NumericalAnalysis.extractBlock Φ 0 1 =
          h • NumericalAnalysis.phiSeries 1 (h • L) := by
        simpa using extractBlock_ltiTransition_ioupDrift_lt_last 1 L h (r := 0) (by decide)
      have hphi1 : (h • NumericalAnalysis.phiSeries 1 (h • L)) *ᵥ (L *ᵥ yₙ) =
          NormedSpace.exp (h • L) *ᵥ yₙ - yₙ := by
        calc (h • NumericalAnalysis.phiSeries 1 (h • L)) *ᵥ (L *ᵥ yₙ)
            = (NumericalAnalysis.phiSeries 1 (h • L) * (h • L)) *ᵥ yₙ := by
              rw [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul]
          _ = (NormedSpace.exp (h • L) - 1) *ᵥ yₙ := by rw [phiSeries_one_mul (h • L)]
          _ = NormedSpace.exp (h • L) *ᵥ yₙ - yₙ := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [h00, h01, Matrix.one_mulVec, Matrix.mulVec_add, hphi1, Matrix.smul_mulVec]
      dsimp only [yTildeNext, expTrapPecStep_snd]
      abel
    have hμPred1 : selectMatrix 1 1 *ᵥ μPred =
        NormedSpace.exp (h • L) *ᵥ (L *ᵥ yₙ + N yTildeₙ) := by
      dsimp only [μPred]
      rw [ekfPredictMean_def, selectMatrix_mulVec, NumericalAnalysis.extractBlockVec_mulVec,
        Fin.sum_univ_two, ← selectMatrix_mulVec, ← selectMatrix_mulVec, hμ0, hμ1]
      have h10 : NumericalAnalysis.extractBlock Φ 1 0 = 0 :=
        extractBlock_ltiTransition_ioupDrift_last_lt 1 L h (c := 0) (by decide)
      have h11 : NumericalAnalysis.extractBlock Φ 1 1 = NormedSpace.exp (h • L) :=
        extractBlock_ltiTransition_ioupDrift_last_last 1 L h
      rw [h10, h11, Matrix.zero_mulVec, zero_add]
    have hzHat : infoOperatorState le_rfl (semilinearField L (fun y _ ↦ N y)) μPred
        (((n + 1 : ℕ) : ℝ) * h) = N yTildeₙ - N yTildeNext := by
      change selectMatrix 1 1 *ᵥ μPred -
        semilinearField L (fun y _ ↦ N y) (selectMatrix 1 0 *ᵥ μPred)
          (((n + 1 : ℕ) : ℝ) * h) = N yTildeₙ - N yTildeNext
      rw [hμPred1, hμPred0, semilinearField_def]
      have hexpL : NormedSpace.exp (h • L) *ᵥ (L *ᵥ yₙ) = L *ᵥ (NormedSpace.exp (h • L) *ᵥ yₙ) := by
        rw [Matrix.mulVec_mulVec, exp_smul_commute_self L h, ← Matrix.mulVec_mulVec]
      have hLphi1 : L *ᵥ (h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTildeₙ)) =
          NormedSpace.exp (h • L) *ᵥ N yTildeₙ - N yTildeₙ := by
        calc L *ᵥ (h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTildeₙ))
            = ((h • L) * NumericalAnalysis.phiSeries 1 (h • L)) *ᵥ N yTildeₙ := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, Matrix.smul_mul]
          _ = (NormedSpace.exp (h • L) - 1) *ᵥ N yTildeₙ := by rw [mul_phiSeries_one (h • L)]
          _ = NormedSpace.exp (h • L) *ᵥ N yTildeₙ - N yTildeₙ := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      dsimp only [yTildeNext, expTrapPecStep_snd]
      rw [Matrix.mulVec_add, hexpL, Matrix.mulVec_add, hLphi1]
      abel
    have hPpred_HT : Ppred * Hᵀ = (κ ^ 2) • ioupPhi12 1 L h := by
      rw [ekfPredictCov_mul_transpose_peiObsMatrix_of_kappa L κ hSymm hHP h,
        ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix]
    have hS_eq : ekfInnovCov H Ppred = (κ ^ 2 * h) • (1 : Matrix ι ι ℝ) := by
      rw [ekfInnovCov_def, Matrix.mul_assoc, hPpred_HT,
        ← ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix L h, Matrix.mul_smul,
        ← Matrix.mul_assoc, peiObsMatrix_mul_ltiNoiseCov_mul_transpose_one, smul_smul]
    have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
    have hκh : κ ^ 2 * h ≠ 0 := mul_ne_zero hκ2 hh
    have hS_inv : (ekfInnovCov H Ppred)⁻¹ = (κ ^ 2 * h)⁻¹ • (1 : Matrix ι ι ℝ) := by
      rw [hS_eq]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκh, one_smul,
        Matrix.mul_one]
    have hS_unit : IsUnit (ekfInnovCov H Ppred) := by
      rw [hS_eq]
      exact ⟨⟨(κ ^ 2 * h) • (1 : Matrix ι ι ℝ), (κ ^ 2 * h)⁻¹ • (1 : Matrix ι ι ℝ),
        by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκh, one_smul,
          Matrix.mul_one],
        by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hκh, one_smul,
          Matrix.mul_one]⟩, rfl⟩
    have hK_eq : ekfGain H Ppred = h⁻¹ • ioupPhi12 1 L h := by
      have hcancel : κ ^ 2 * (κ ^ 2 * h)⁻¹ = h⁻¹ := by
        field_simp [hκ, hh]
      rw [ekfGain_def, hPpred_HT, hS_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, hcancel]
    have hK0 : selectMatrix 1 0 *ᵥ (ekfGain H Ppred *ᵥ (N yTildeₙ - N yTildeNext)) =
        h • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ (N yTildeₙ - N yTildeNext)) := by
      rw [hK_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        ← ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix L h,
        selectMatrix_zero_mul_ltiNoiseCov_mul_transpose, Matrix.smul_mulVec, smul_smul,
        sq, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    have hK1 : selectMatrix 1 1 *ᵥ (ekfGain H Ppred *ᵥ (N yTildeₙ - N yTildeNext)) =
        NumericalAnalysis.phiSeries 1 (h • L) *ᵥ (N yTildeₙ - N yTildeNext) := by
      rw [hK_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        ← ltiNoiseCov_ioupDrift_one_mul_transpose_peiObsMatrix L h,
        selectMatrix_one_mul_ltiNoiseCov_mul_transpose, Matrix.smul_mulVec, smul_smul,
        inv_mul_cancel₀ hh, one_smul]
    have hPpred_symm : Ppred.IsSymm :=
      isSymm_ekfPredictCov Φ κ (isSymm_ltiNoiseCov _ _ h) hSymm
    have hμNext0 : selectMatrix 1 0 *ᵥ
        ekfCorrectMean le_rfl (semilinearField L (fun y _ ↦ N y)) H μPred Ppred
          (((n + 1 : ℕ) : ℝ) * h) = yNext := by
      rw [ekfCorrectMean_def, Matrix.mulVec_sub, hμPred0, hzHat, hK0]
      rfl
    have hμNext1 : selectMatrix 1 1 *ᵥ
        ekfCorrectMean le_rfl (semilinearField L (fun y _ ↦ N y)) H μPred Ppred
          (((n + 1 : ℕ) : ℝ) * h) = L *ᵥ yNext + N yTildeNext := by
      rw [ekfCorrectMean_def, Matrix.mulVec_sub, hμPred1, hzHat, hK1]
      have hexpL : L *ᵥ (NormedSpace.exp (h • L) *ᵥ yₙ) =
          NormedSpace.exp (h • L) *ᵥ (L *ᵥ yₙ) := by
        rw [Matrix.mulVec_mulVec, ← exp_smul_commute_self L h, ← Matrix.mulVec_mulVec]
      have hLphi1 : L *ᵥ (h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTildeₙ)) =
          NormedSpace.exp (h • L) *ᵥ N yTildeₙ - N yTildeₙ := by
        calc L *ᵥ (h • (NumericalAnalysis.phiSeries 1 (h • L) *ᵥ N yTildeₙ))
            = ((h • L) * NumericalAnalysis.phiSeries 1 (h • L)) *ᵥ N yTildeₙ := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, Matrix.smul_mul]
          _ = (NormedSpace.exp (h • L) - 1) *ᵥ N yTildeₙ := by rw [mul_phiSeries_one (h • L)]
          _ = NormedSpace.exp (h • L) *ᵥ N yTildeₙ - N yTildeₙ := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hLphi2 :
          L *ᵥ (h • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ (N yTildeₙ - N yTildeNext))) =
            NumericalAnalysis.phiSeries 1 (h • L) *ᵥ (N yTildeₙ - N yTildeNext) -
              (N yTildeₙ - N yTildeNext) := by
        calc L *ᵥ (h • (NumericalAnalysis.phiSeries 2 (h • L) *ᵥ (N yTildeₙ - N yTildeNext)))
            = ((h • L) * NumericalAnalysis.phiSeries 2 (h • L)) *ᵥ (N yTildeₙ - N yTildeNext) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, Matrix.smul_mul]
          _ = (NumericalAnalysis.phiSeries 1 (h • L) - 1) *ᵥ (N yTildeₙ - N yTildeNext) := by
              rw [mul_phiSeries_two (h • L)]
          _ = NumericalAnalysis.phiSeries 1 (h • L) *ᵥ (N yTildeₙ - N yTildeNext) -
                (N yTildeₙ - N yTildeNext) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      dsimp only [yNext]
      rw [expTrapPecStep_fst]
      conv_rhs =>
        rw [Matrix.mulVec_sub, hLphi2]
      dsimp only [yTildeNext]
      rw [expTrapPecStep_snd]
      conv_rhs =>
        rw [Matrix.mulVec_add, hexpL, hLphi1]
      conv_lhs =>
        rw [Matrix.mulVec_add]
      abel
    rw [hstep]
    exact ⟨⟨isSymm_ekfCorrectCov hPpred_symm hS_unit, obs_mul_ekfCorrectCov_eq_zero hS_unit⟩,
      hμNext0, hμNext1⟩

/-- **Equivalence to the PEC Exponential Trapezoidal Rule for Arbitrary Diffusion
(`prop:exp-trapezoidal`)**: on an equidistant time grid $t_n = n h$ ($h \ne 0$) and for every
nonzero diffusion scale $\kappa \ne 0$, the zeroth-derivative posterior mean $E_0 \mu_n$ of the
`EKL` probabilistic exponential integrator with a once-integrated Ornstein–Uhlenbeck prior
($q = 1$) initialized at `peiExpTrapInit L N y₀` equals the $n$-th iterate $y_n$ of the classic PEC
exponential trapezoidal rule. -/
theorem peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → (ι → ℝ)) {κ h : ℝ} (hκ : κ ≠ 0) (hh : h ≠ 0) (y₀ : ι → ℝ) (n : ℕ) :
    selectMatrix 1 0 *ᵥ
        (peiEklFilterRun le_rfl L (fun y _ ↦ N y) κ (fun k ↦ (k : ℝ) * h)
          (peiExpTrapInit L N y₀) n).1 =
      (expTrapPecRun L N h y₀ n).1 :=
  (peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa L N hκ hh y₀ n).2.1

/-- **Inductive Trajectory Equivalence (`sec:equivalence-proof:proof`)**: specialization of
`peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa` to unit diffusion $\kappa = 1$. -/
theorem peiEklFilterRun_equidistant_eq_expTrapPecRun (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → (ι → ℝ)) {h : ℝ} (hh : h ≠ 0) (y₀ : ι → ℝ) (n : ℕ) :
    let st :=
      peiEklFilterRun le_rfl L (fun y _ ↦ N y) 1 (fun k ↦ (k : ℝ) * h)
        (peiExpTrapInit L N y₀) n
    let pec := expTrapPecRun L N h y₀ n
    ((st.2).IsSymm ∧ peiObsMatrix le_rfl L * st.2 = 0) ∧
      (selectMatrix 1 0 *ᵥ st.1 = pec.1 ∧ selectMatrix 1 1 *ᵥ st.1 = L *ᵥ pec.1 + N pec.2) :=
  peiEklFilterRun_equidistant_eq_expTrapPecRun_of_kappa L N one_ne_zero hh y₀ n

/-- **Equivalence to the PEC Exponential Trapezoidal Rule (`prop:exp-trapezoidal`)**: specialization
of `peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa` to unit diffusion $\kappa = 1$. -/
theorem peiEklFilterRun_mean_zero_eq_expTrapPec (L : Matrix ι ι ℝ) (N : (ι → ℝ) → (ι → ℝ))
    {h : ℝ} (hh : h ≠ 0) (y₀ : ι → ℝ) (n : ℕ) :
    selectMatrix 1 0 *ᵥ
        (peiEklFilterRun le_rfl L (fun y _ ↦ N y) 1 (fun k ↦ (k : ℝ) * h)
          (peiExpTrapInit L N y₀) n).1 =
      (expTrapPecRun L N h y₀ n).1 :=
  peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa L N one_ne_zero hh y₀ n

end EquivalenceProof

/-! ### 4. A-Stability, Linear Test-Equation Exactness, and L-Stability -/

section StabilityAnalysis

/-- **$A$-stability (`appendix:l-stability`)**: a complex stability function
$R : \mathbb{C} \to \mathbb{C}$ is $A$-stable if $\|R(z)\| \le 1$ throughout the open left
complex half-plane $\mathrm{Re}(z) < 0$. -/
def IsAStable (R : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z.re < 0 → ‖R z‖ ≤ 1

/-- Definitional unfolding of `IsAStable`. -/
theorem isAStable_def (R : ℂ → ℂ) :
    IsAStable R = ∀ z : ℂ, z.re < 0 → ‖R z‖ ≤ 1 := rfl

@[simp, grind =]
theorem isAStable_iff {R : ℂ → ℂ} :
    IsAStable R ↔ ∀ z : ℂ, z.re < 0 → ‖R z‖ ≤ 1 := Iff.rfl

/-- For every continuous amplification function $R : \mathbb{C} \to \mathbb{C}$, `IsAStable R` on
the open left half-plane is equivalent to `Dahlquist.IsAStableAmplification R` on the closed left
half-plane. -/
theorem isAStable_iff_isAStableAmplification {R : ℂ → ℂ} (hR : Continuous R) :
    IsAStable R ↔ Dahlquist.IsAStableAmplification R := by
  refine ⟨fun hA z hz ↦ ?_, fun hA z hz ↦ hA z hz.le⟩
  let w : ℕ → ℂ := fun n ↦ z - Complex.ofReal ((1 : ℝ) / ((n : ℝ) + 1))
  have hw_re : ∀ n : ℕ, (w n).re < 0 := fun n ↦ by
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    simp only [w, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hw_tendsto : Filter.Tendsto w Filter.atTop (nhds z) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal ((1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (nhds (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [w] using tendsto_const_nhds.sub h2
  have hnorm_tendsto : Filter.Tendsto (fun n : ℕ ↦ ‖R (w n)‖) Filter.atTop (nhds ‖R z‖) :=
    (hR.norm.tendsto z).comp hw_tendsto
  exact le_of_tendsto' hnorm_tendsto fun n ↦ hA (w n) (hw_re n)

/-- **$L$-stability (`appendix:l-stability`)**: a stability function $R : \mathbb{C} \to \mathbb{C}$
is $L$-stable if it is $A$-stable and $R(z) \to 0$ as $\mathrm{Re}(z) \to -\infty$. -/
def IsLStable (R : ℂ → ℂ) : Prop :=
  IsAStable R ∧ Filter.Tendsto R (Filter.comap Complex.re Filter.atBot) (nhds 0)

/-- Definitional unfolding of `IsLStable`. -/
theorem isLStable_def (R : ℂ → ℂ) :
    IsLStable R =
      (IsAStable R ∧ Filter.Tendsto R (Filter.comap Complex.re Filter.atBot) (nhds 0)) := rfl

@[simp, grind =]
theorem isLStable_iff {R : ℂ → ℂ} :
    IsLStable R ↔
      IsAStable R ∧ Filter.Tendsto R (Filter.comap Complex.re Filter.atBot) (nhds 0) := Iff.rfl

/-- Linear stability function $R(z) = \exp(z)$ of the probabilistic exponential integrator. -/
noncomputable def peiStabilityFunction : ℂ → ℂ := Complex.exp

/-- Definitional unfolding of `peiStabilityFunction`. -/
theorem peiStabilityFunction_def : peiStabilityFunction = Complex.exp := rfl

@[simp, grind =]
theorem peiStabilityFunction_apply (z : ℂ) : peiStabilityFunction z = Complex.exp z := rfl

section LinearTestExactness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exp_smul_one (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix ι ι ℝ)) = Real.exp r • (1 : Matrix ι ι ℝ) := by
  have h1 := NumericalAnalysis.hasSum_matrix_phiSeries 0 (r • (1 : Matrix ι ι ℝ))
  simp only [NumericalAnalysis.matrix_phiSeries_zero, add_zero] at h1
  let scaleHom : ℝ →+ Matrix ι ι ℝ :=
    { toFun := fun c ↦ c • (1 : Matrix ι ι ℝ)
      map_zero' := zero_smul ℝ _
      map_add' := fun a b ↦ add_smul a b _ }
  have hcont : Continuous scaleHom := continuous_id.smul continuous_const
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) r).map scaleHom hcont
  have hcongr : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (r • (1 : Matrix ι ι ℝ)) ^ k) =
      (scaleHom ∘ fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • r ^ k) := by
    funext k
    simp [scaleHom, smul_pow, one_pow]
  rw [hcongr] at h1
  simpa [scaleHom, Real.exp_eq_exp_ℝ] using h1.unique h2

/-- **Exact Single-Step Linear Test-Equation Evolution**: when applied to a homogeneous linear ODE
$\dot{y} = L y$ ($N = 0$) at any smoothness order $q \ge 1$ and any Jacobian rule `jac` (covering
`EK0`, `EK1`, and `EKL` uniformly), one step of `peiStep` from `ioupJetLift q L y` has zero
innovation and advances the posterior mean to `ioupJetLift q L (exp(h L) y)`. -/
theorem pei_dahlquist_test_step {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) (κ h : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tNext : ℝ) (y : ι → ℝ)
    (P : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    (peiStep hq L 0 κ h jac tNext (ioupJetLift q L y, P)).1 =
      ioupJetLift q L (NormedSpace.exp (h • L) *ᵥ y) := by
  rw [peiStep_def, ekfStep_def]
  dsimp only
  have hμPred : ekfPredictMean (ltiTransition (ioupDrift q L) h) (ioupJetLift q L y) =
      ioupJetLift q L (NormedSpace.exp (h • L) *ᵥ y) := by
    rw [ekfPredictMean_def, ltiTransition_ioupDrift_mulVec_ioupJetLift]
  rw [hμPred, ekfCorrectMean_def]
  have hinfo : infoOperatorState hq (semilinearField L 0)
      (ioupJetLift q L (NormedSpace.exp (h • L) *ᵥ y)) tNext = 0 := by
    simp [infoOperatorState_def, selectMatrix_one_mulVec_ioupJetLift hq, semilinearField_def]
  rw [hinfo, Matrix.mulVec_zero, sub_zero]

/-- **Exact Multi-Step Linear Test-Equation Evolution**: over any time grid `t : ℕ → ℝ`, any
smoothness order $q \ge 1$, and any Jacobian rule `jac`, the posterior mean of `peiFilterRun`
applied to $\dot{y} = L y$ ($N = 0$) from `(ioupJetLift q L y₀, P₀)` equals
`ioupJetLift q L (exp((t n - t 0) L) y₀)` at every step `n : ℕ`. -/
theorem pei_dahlquist_test_run {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ) (y₀ : ι → ℝ)
    (P₀ : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    (peiFilterRun hq L 0 κ jac t (ioupJetLift q L y₀, P₀) n).1 =
      ioupJetLift q L (NormedSpace.exp ((t n - t 0) • L) *ᵥ y₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [peiFilterRun_succ]
    have hpair : peiFilterRun hq L 0 κ jac t (ioupJetLift q L y₀, P₀) n =
        ((peiFilterRun hq L 0 κ jac t (ioupJetLift q L y₀, P₀) n).1,
          (peiFilterRun hq L 0 κ jac t (ioupJetLift q L y₀, P₀) n).2) := rfl
    rw [hpair, ih, pei_dahlquist_test_step]
    congr 1
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl L).smul_left _).smul_right _), ← add_smul, sub_add_sub_cancel]

/-- **Equidistant Zeroth-Block Linear Test-Equation Recurrence**: on an equidistant grid
$t_n = n h$, the zeroth-block posterior mean of `peiFilterRun` on $\dot{y} = L y$ satisfies
$E_0 \mu_{n+1} = \exp(h L) E_0 \mu_n$. -/
theorem pei_dahlquist_test_equidistant_step {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) (κ h : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (y₀ : ι → ℝ)
    (P₀ : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    selectMatrix q 0 *ᵥ (peiFilterRun hq L 0 κ jac t (ioupJetLift q L y₀, P₀) (n + 1)).1 =
      NormedSpace.exp (h • L) *ᵥ
        (selectMatrix q 0 *ᵥ (peiFilterRun hq L 0 κ jac t (ioupJetLift q L y₀, P₀) n).1) := by
  intro t
  rw [pei_dahlquist_test_run, pei_dahlquist_test_run, selectMatrix_zero_mulVec_ioupJetLift,
    selectMatrix_zero_mulVec_ioupJetLift, Matrix.mulVec_mulVec,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl L).smul_left _).smul_right _), ← add_smul]
  refine congrArg (fun s : ℝ ↦ NormedSpace.exp (s • L) *ᵥ y₀) ?_
  dsimp only [t]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  push_cast
  ring

/-- **1D Scalar Dahlquist Test-Equation Recurrence**: for $\iota = \mathrm{Fin}\,1$ and rate
$L = \begin{bmatrix} r \end{bmatrix}$, every step advances the zeroth-block mean by exact
multiplication by $\exp(h r)$. -/
theorem pei_dahlquist_scalar_test_step {q : ℕ} (hq : 1 ≤ q) (r κ h : ℝ)
    (jac : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ) (y₀ : Fin 1 → ℝ)
    (P₀ : Matrix (Fin (q + 1) × Fin 1) (Fin (q + 1) × Fin 1) ℝ) (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    (selectMatrix q 0 *ᵥ
      (peiFilterRun hq (!![r] : Matrix (Fin 1) (Fin 1) ℝ) 0 κ jac t
        (ioupJetLift q !![r] y₀, P₀) (n + 1)).1) 0 =
      Real.exp (h * r) *
        (selectMatrix q 0 *ᵥ
          (peiFilterRun hq (!![r] : Matrix (Fin 1) (Fin 1) ℝ) 0 κ jac t
            (ioupJetLift q !![r] y₀, P₀) n).1) 0 := by
  intro t
  dsimp only [t]
  have hstep := congr_fun
    (pei_dahlquist_test_equidistant_step hq (!![r] : Matrix (Fin 1) (Fin 1) ℝ) κ h jac y₀ P₀ n) 0
  rw [hstep]
  have hexp1 : NormedSpace.exp (h • (!![r] : Matrix (Fin 1) (Fin 1) ℝ)) =
      !![Real.exp (h * r)] := by
    have hsmul : h • (!![r] : Matrix (Fin 1) (Fin 1) ℝ) =
        (h * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [hsmul, exp_smul_one]
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [hexp1]
  simp [Matrix.mulVec, dotProduct]

end LinearTestExactness

section ComplexDahlquistBridge

/-- Canonical real $2$-vector representation $\mathbb{C} \to \mathbb{R}^2$ sending $z \mapsto
(\mathrm{Re}\,z, \mathrm{Im}\,z)$. -/
def complexToVec (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

/-- Definitional unfolding of `complexToVec`. -/
theorem complexToVec_def (z : ℂ) : complexToVec z = ![z.re, z.im] := rfl

@[simp, grind =]
theorem complexToVec_apply (z : ℂ) (i : Fin 2) :
    complexToVec z i = if i = 0 then z.re else z.im := by
  fin_cases i <;> rfl

/-- Canonical inverse $\mathbb{R}^2 \to \mathbb{C}$ sending $(v_0, v_1) \mapsto v_0 + i v_1$. -/
def vecToComplex (v : Fin 2 → ℝ) : ℂ := ⟨v 0, v 1⟩

/-- Definitional unfolding of `vecToComplex`. -/
theorem vecToComplex_def (v : Fin 2 → ℝ) : vecToComplex v = ⟨v 0, v 1⟩ := rfl

@[simp, grind =]
theorem vecToComplex_re (v : Fin 2 → ℝ) : (vecToComplex v).re = v 0 := rfl

@[simp, grind =]
theorem vecToComplex_im (v : Fin 2 → ℝ) : (vecToComplex v).im = v 1 := rfl

/-- Real $2 \times 2$ matrix representation $\begin{bmatrix} a & -b \\ b & a \end{bmatrix}$ of
multiplication by $\lambda = a + i b \in \mathbb{C}$ on $\mathbb{R}^2 \simeq \mathbb{C}$. -/
def complexMulMatrix (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam.re, -lam.im; lam.im, lam.re]

/-- Definitional unfolding of `complexMulMatrix`. -/
theorem complexMulMatrix_def (lam : ℂ) :
    complexMulMatrix lam = !![lam.re, -lam.im; lam.im, lam.re] := rfl

@[simp, grind =]
theorem complexMulMatrix_apply (lam : ℂ) (i j : Fin 2) :
    complexMulMatrix lam i j =
      if i = 0 then (if j = 0 then lam.re else -lam.im)
      else (if j = 0 then lam.im else lam.re) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Left inverse `vecToComplex (complexToVec z) = z`. -/
@[simp]
theorem vecToComplex_complexToVec (z : ℂ) : vecToComplex (complexToVec z) = z := by
  apply Complex.ext <;> simp

/-- Right inverse `complexToVec (vecToComplex v) = v`. -/
@[simp]
theorem complexToVec_vecToComplex (v : Fin 2 → ℝ) : complexToVec (vecToComplex v) = v := by
  ext i
  fin_cases i <;> simp

/-- Matrix-vector multiplication by `complexMulMatrix lam` corresponds under `vecToComplex` to
complex multiplication by `lam`. -/
theorem complexMulMatrix_mulVec (lam : ℂ) (v : Fin 2 → ℝ) :
    vecToComplex (complexMulMatrix lam *ᵥ v) = lam * vecToComplex v := by
  apply Complex.ext
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_im]
    ring

/-- The matrix exponential of $h \cdot M_\lambda$ equals the $2 \times 2$ real representation of
$\exp(h \lambda)$ for every step size $h \in \mathbb{R}$ and complex rate $\lambda \in \mathbb{C}$.
-/
theorem exp_smul_complexMulMatrix (h : ℝ) (lam : ℂ) :
    NormedSpace.exp (h • complexMulMatrix lam) =
      complexMulMatrix (Complex.exp ((h : ℂ) * lam)) := by
  let ringHom : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := complexMulMatrix
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun z w ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring
      map_zero' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_add' := fun z w ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Complex.add_re, Complex.add_im]
        ring }
  have hcont : Continuous ringHom := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [ringHom] using Complex.continuous_re
    · simpa [ringHom] using Complex.continuous_im.neg
    · simpa [ringHom] using Complex.continuous_im
    · simpa [ringHom] using Complex.continuous_re
  have hsmul_real (r : ℝ) (z : ℂ) : r • ringHom z = ringHom ((r : ℂ) * z) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ringHom, Complex.mul_re, Complex.mul_im]
  have hsmul_rat (q : ℚ) (z : ℂ) : q • ringHom z = ringHom (q • z) := by
    have hqz : q • z = ((q : ℝ) : ℂ) * z := by
      rw [Rat.smul_def]
      norm_cast
    rw [hqz, ← hsmul_real]
    ext i j
    simp [Matrix.smul_apply, Rat.smul_def]
  have h1 := NumericalAnalysis.hasSum_matrix_phiSeries 0 (h • complexMulMatrix lam)
  simp only [NumericalAnalysis.matrix_phiSeries_zero, add_zero] at h1
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) ((h : ℂ) * lam)).map
    ringHom.toAddMonoidHom hcont
  have hcongr : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (h • complexMulMatrix lam) ^ k) =
      (ringHom.toAddMonoidHom ∘ fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • ((h : ℂ) * lam) ^ k) := by
    funext k
    change ((k.factorial : ℚ)⁻¹) • (h • ringHom lam) ^ k =
      ringHom (((k.factorial : ℚ)⁻¹) • ((h : ℂ) * lam) ^ k)
    rw [hsmul_real, ← map_pow, ← hsmul_rat]
  rw [hcongr] at h1
  simpa [ringHom, Complex.exp_eq_exp_ℂ] using h1.unique h2

/-- **Complex Scalar Dahlquist Test-Equation Recurrence (`appendix:l-stability`)**: when applied to
the real $2 \times 2$ formulation of $\dot{y} = \lambda y$ for any $\lambda \in \mathbb{C}$, any
smoothness order $q \ge 1$, any diffusion scale $\kappa \in \mathbb{R}$, and any Jacobian rule
`jac`, every step of `peiFilterRun` multiplies the zeroth-block posterior mean (identified with
$\mathbb{C}$ via `vecToComplex`) by `peiStabilityFunction (h * lam) = Complex.exp (h * lam)`. -/
theorem pei_dahlquist_complex_test_step {q : ℕ} (hq : 1 ≤ q) (lam : ℂ) (κ h : ℝ)
    (jac : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : ℂ)
    (P₀ : Matrix (Fin (q + 1) × Fin 2) (Fin (q + 1) × Fin 2) ℝ) (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    vecToComplex (selectMatrix q 0 *ᵥ
      (peiFilterRun hq (complexMulMatrix lam) 0 κ jac t
        (ioupJetLift q (complexMulMatrix lam) (complexToVec y₀), P₀) (n + 1)).1) =
      peiStabilityFunction ((h : ℂ) * lam) *
        vecToComplex (selectMatrix q 0 *ᵥ
          (peiFilterRun hq (complexMulMatrix lam) 0 κ jac t
            (ioupJetLift q (complexMulMatrix lam) (complexToVec y₀), P₀) n).1) := by
  intro t
  dsimp only [t]
  rw [pei_dahlquist_test_equidistant_step hq (complexMulMatrix lam) κ h jac (complexToVec y₀) P₀ n,
    exp_smul_complexMulMatrix, complexMulMatrix_mulVec, peiStabilityFunction_apply]

end ComplexDahlquistBridge

/-- **`prop:l-stability` (Part 1 — $A$-stability)**: the probabilistic exponential integrator
stability function $R(z) = \exp(z)$ is $A$-stable. -/
theorem isAStable_peiStabilityFunction : IsAStable peiStabilityFunction := by
  intro z hz
  rw [peiStabilityFunction_apply, Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr hz.le

/-- **`prop:l-stability` (Part 2 — $L$-stability)**: the probabilistic exponential integrator
stability function $R(z) = \exp(z)$ is $L$-stable. -/
theorem isLStable_peiStabilityFunction : IsLStable peiStabilityFunction := by
  refine ⟨isAStable_peiStabilityFunction, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun z : ℂ ↦ ‖peiStabilityFunction z‖) = fun z : ℂ ↦ Real.exp z.re := by
    funext z
    rw [peiStabilityFunction_apply, Complex.norm_exp]
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp Filter.tendsto_comap

/-- Strict contraction $\|R(z)\| < 1$ of `peiStabilityFunction` on the open left half-plane
$\mathrm{Re}(z) < 0$ (`appendix:l-stability`). -/
theorem norm_peiStabilityFunction_lt_one {z : ℂ} (hz : z.re < 0) :
    ‖peiStabilityFunction z‖ < 1 := by
  rw [peiStabilityFunction_apply, Complex.norm_exp]
  exact Real.exp_lt_one_iff.mpr hz

/-- **Complete Proposition `prop:l-stability`**: for every smoothness order $q \ge 1$, complex test
parameter $\lambda \in \mathbb{C}$, diffusion scale $\kappa \in \mathbb{R}$, step size
$h \in \mathbb{R}$, and Jacobian rule `jac`, the probabilistic exponential integrator advances the
complex Dahlquist test equation $\dot{y} = \lambda y$ with exact stability function
`peiStabilityFunction (h * lam) = Complex.exp (h * lam)`, which is $L$-stable and strictly
contractive ($\|R(z)\| < 1$) on the open left half-plane $\mathrm{Re}(z) < 0$. -/
theorem pei_is_lStable :
    (∀ {q : ℕ} (hq : 1 ≤ q) (lam : ℂ) (κ h : ℝ)
      (jac : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : ℂ)
      (P₀ : Matrix (Fin (q + 1) × Fin 2) (Fin (q + 1) × Fin 2) ℝ) (n : ℕ),
      let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
      vecToComplex (selectMatrix q 0 *ᵥ
        (peiFilterRun hq (complexMulMatrix lam) 0 κ jac t
          (ioupJetLift q (complexMulMatrix lam) (complexToVec y₀), P₀) (n + 1)).1) =
        peiStabilityFunction ((h : ℂ) * lam) *
          vecToComplex (selectMatrix q 0 *ᵥ
            (peiFilterRun hq (complexMulMatrix lam) 0 κ jac t
              (ioupJetLift q (complexMulMatrix lam) (complexToVec y₀), P₀) n).1)) ∧
      IsLStable peiStabilityFunction ∧
      (∀ z : ℂ, z.re < 0 → ‖peiStabilityFunction z‖ < 1) :=
  ⟨fun hq lam κ h jac y₀ P₀ n ↦ pei_dahlquist_complex_test_step hq lam κ h jac y₀ P₀ n,
    isLStable_peiStabilityFunction, fun _ hz ↦ norm_peiStabilityFunction_lt_one hz⟩

/-- **Non-Degenerate Intended-Domain Witness**: on the 2D nonlinear system
$\dot{y} = -I y + (y_0^2, y_1^2)^\top$ with initial condition $y_0 = (1, 2)^\top$ and step size
$h = 1/10$, the `EKL` probabilistic exponential integrator mean agrees identically with the
classic PEC exponential trapezoidal rule across all steps $n \in \mathbb{N}$ with a nontrivial
first-step update, and `peiStabilityFunction` is $L$-stable with $\|R(-10)\| < 1$. -/
theorem exists_expTrapPec_and_stability_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := -1
    let N : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦ (y i) ^ 2
    let y₀ : Fin 2 → ℝ := ![1, 2]
    let h : ℝ := 1 / 10
    (∀ n : ℕ,
      selectMatrix 1 0 *ᵥ
          (peiEklFilterRun le_rfl L (fun y _ ↦ N y) 1 (fun k ↦ (k : ℝ) * h)
            (peiExpTrapInit L N y₀) n).1 =
        (expTrapPecRun L N h y₀ n).1) ∧
      (expTrapPecRun L N h y₀ 1).1 ≠ y₀ ∧
      IsLStable peiStabilityFunction ∧
      ‖peiStabilityFunction (-10)‖ < 1 := by
  intro L N y₀ h
  have hh_val : h = 1 / 10 := rfl
  have hh : h ≠ 0 := by rw [hh_val]; norm_num
  refine ⟨fun n ↦ peiEklFilterRun_mean_zero_eq_expTrapPec L N hh y₀ n, ?_,
    isLStable_peiStabilityFunction, ?_⟩
  · have hL_eq : h • L = (-h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [L]
    have hexp_neg : NormedSpace.exp (h • L) = Real.exp (-h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hL_eq, exp_smul_one]
    have hphi1_smul : h • NumericalAnalysis.phiSeries 1 (h • L) =
        (1 - Real.exp (-h)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hrec : (-h) • NumericalAnalysis.phiSeries 1 (h • L) =
          (Real.exp (-h) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc (-h) • NumericalAnalysis.phiSeries 1 (h • L)
            = (h • L) * NumericalAnalysis.phiSeries 1 (h • L) := by
              rw [hL_eq, Matrix.smul_mul, Matrix.one_mul]
          _ = NormedSpace.exp (h • L) - 1 := mul_phiSeries_one (h • L)
          _ = (Real.exp (-h) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [hexp_neg, sub_smul, one_smul]
      calc h • NumericalAnalysis.phiSeries 1 (h • L)
          = (-1 : ℝ) • ((-h) • NumericalAnalysis.phiSeries 1 (h • L)) := by
            rw [smul_smul]; ring_nf
        _ = (1 - Real.exp (-h)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [hrec, smul_smul]; ring_nf
    have hphi1_unscaled : NumericalAnalysis.phiSeries 1 (h • L) =
        (10 * (1 - Real.exp (-h))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc NumericalAnalysis.phiSeries 1 (h • L)
          = (10 : ℝ) • (h • NumericalAnalysis.phiSeries 1 (h • L)) := by
            rw [smul_smul, hh_val]; norm_num
        _ = (10 * (1 - Real.exp (-h))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [hphi1_smul, smul_smul]
    have hphi2_smul : h • NumericalAnalysis.phiSeries 2 (h • L) =
        (10 * Real.exp (-h) - 9) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hrec : (-h) • NumericalAnalysis.phiSeries 2 (h • L) =
          (10 * (1 - Real.exp (-h)) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc (-h) • NumericalAnalysis.phiSeries 2 (h • L)
            = (h • L) * NumericalAnalysis.phiSeries 2 (h • L) := by
              rw [hL_eq, Matrix.smul_mul, Matrix.one_mul]
          _ = NumericalAnalysis.phiSeries 1 (h • L) - 1 := mul_phiSeries_two (h • L)
          _ = (10 * (1 - Real.exp (-h)) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [hphi1_unscaled, sub_smul, one_smul]
      calc h • NumericalAnalysis.phiSeries 2 (h • L)
          = (-1 : ℝ) • ((-h) • NumericalAnalysis.phiSeries 2 (h • L)) := by
            rw [smul_smul]; ring_nf
        _ = (10 * Real.exp (-h) - 9) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [hrec, smul_smul]; ring_nf
    have he_lt_one : Real.exp (-h) < 1 := by
      rw [hh_val]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have he_gt : (9 : ℝ) / 10 < Real.exp (-h) := by
      rw [hh_val]
      have h1 := Real.add_one_lt_exp (show -(1 / 10 : ℝ) ≠ 0 by norm_num)
      linarith
    have hyTilde1 : (expTrapPecStep L N h y₀ y₀).2 1 =
        Real.exp (-h) * 2 + (1 - Real.exp (-h)) * 2 ^ 2 := by
      rw [expTrapPecStep_snd, hexp_neg, ← Matrix.smul_mulVec, hphi1_smul]
      simp [Matrix.smul_mulVec, Matrix.one_mulVec, N, y₀]
    have hy1 : (expTrapPecStep L N h y₀ y₀).1 1 =
        (expTrapPecStep L N h y₀ y₀).2 1 -
          (10 * Real.exp (-h) - 9) * (2 ^ 2 - ((expTrapPecStep L N h y₀ y₀).2 1) ^ 2) := by
      rw [expTrapPecStep_fst, ← Matrix.smul_mulVec, hphi2_smul]
      simp [Matrix.smul_mulVec, Matrix.one_mulVec, N, y₀]
    intro heq
    have hcoord := congr_fun heq 1
    rw [expTrapPecRun_succ, expTrapPecRun_zero, hy1, hyTilde1] at hcoord
    dsimp only [y₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
    have hyTilde_gt : 2 < Real.exp (-h) * 2 + (1 - Real.exp (-h)) * 2 ^ 2 := by nlinarith
    have hphi2_pos : 0 < 10 * Real.exp (-h) - 9 := by linarith
    have hsq_lt : (2 : ℝ) ^ 2 < (Real.exp (-h) * 2 + (1 - Real.exp (-h)) * 2 ^ 2) ^ 2 := by
      nlinarith
    nlinarith
  · rw [peiStabilityFunction_apply, Complex.norm_exp]
    simp only [Complex.neg_re, Real.exp_lt_one_iff]
    norm_num

/-- **Non-Degenerate Witness for Non-Unit Diffusion and Complex Off-Axis Damping**: verifies
exact PEC exponential trapezoidal equivalence at non-unit diffusion $\kappa = 2$ on the nonlinear
2D system $\dot{y} = -I y + (y_0^2, y_1^2)^\top$ together with exact complex Dahlquist evolution
and strict contraction $\|R(-10 + 3 i)\| < 1$ off the real axis. -/
theorem exists_complex_dahlquist_and_kappa_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := -1
    let N : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦ (y i) ^ 2
    let y₀ : Fin 2 → ℝ := ![1, 2]
    let h : ℝ := 1 / 10
    let lam : ℂ := -10 + 3 * Complex.I
    (∀ n : ℕ,
      selectMatrix 1 0 *ᵥ
          (peiEklFilterRun le_rfl L (fun y _ ↦ N y) 2 (fun k ↦ (k : ℝ) * h)
            (peiExpTrapInit L N y₀) n).1 =
        (expTrapPecRun L N h y₀ n).1) ∧
      (expTrapPecRun L N h y₀ 1).1 ≠ y₀ ∧
      (∀ (n : ℕ),
        vecToComplex (selectMatrix 1 0 *ᵥ
          (peiFilterRun le_rfl (complexMulMatrix lam) 0 2 (fun _ _ ↦ 0) (fun k ↦ (k : ℝ) * 1)
            (ioupJetLift 1 (complexMulMatrix lam) (complexToVec (1 + Complex.I)), 0) (n + 1)).1) =
          peiStabilityFunction lam *
            vecToComplex (selectMatrix 1 0 *ᵥ
              (peiFilterRun le_rfl (complexMulMatrix lam) 0 2 (fun _ _ ↦ 0) (fun k ↦ (k : ℝ) * 1)
                (ioupJetLift 1 (complexMulMatrix lam) (complexToVec (1 + Complex.I)), 0) n).1)) ∧
      ‖peiStabilityFunction lam‖ < 1 := by
  intro L N y₀ h lam
  have hκ : (2 : ℝ) ≠ 0 := by norm_num
  have hh : h ≠ 0 := by norm_num [h]
  refine ⟨fun n ↦ peiEklFilterRun_mean_zero_eq_expTrapPec_of_kappa L N hκ hh y₀ n,
    exists_expTrapPec_and_stability_witness.2.1, fun n ↦ ?_, ?_⟩
  · simpa using
      pei_dahlquist_complex_test_step (q := 1) le_rfl lam 2 1 (fun _ _ ↦ 0) (1 + Complex.I) 0 n
  · refine norm_peiStabilityFunction_lt_one ?_
    simp [lam]

end StabilityAnalysis

end Papers.arxiv_2305_14978
