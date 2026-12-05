module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan,
   Zhiguo Ding, "Energy Consumption Minimization in Secure Multi-antenna UAV-assisted MEC
   Networks with Channel Uncertainty", arXiv:2302.09547 (v1), https://arxiv.org/abs/2302.09547v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09547.ProblemStages
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Semidefinite Relaxation and Complex $\mathcal{S}$-Procedure Equivalences

This module formalizes Section III.1 of Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan, and Zhiguo Ding,
*"Energy Consumption Minimization in Secure Multi-antenna UAV-assisted MEC Networks with Channel
Uncertainty"*, `arXiv:2302.09547v1`, under standard Lean axioms. It proves the rank-one beamforming
and channel-error quadratic expansion identities, the semidefinite relaxation from Problem
$\mathbf{P}_1$ to Problem $\mathbf{P}_2$ together with exact rank-one recovery, the complex
inhomogeneous $\mathcal{S}$-procedure (unconditional LMI sufficiency, exact equivalence under
Slater strict feasibility, and a genuine 4-antenna counterexample when Slater fails), Proposition 1
on bottom-right diagonal monotonicity of homogenized Hermitian block matrices, and the exact
equivalence between Problems $\mathbf{P}_2$ and $\mathbf{P}_3$.

## Main declarations

- `Papers.arxiv_2302_09547.isHermitian_rankOneBeam`,
  `Papers.arxiv_2302_09547.posSemidef_rankOneBeam`,
  `Papers.arxiv_2302_09547.re_trace_rankOneBeam`,
  `Papers.arxiv_2302_09547.re_quad_rankOneBeam`: Hermitian, positive-semidefinite, trace, and
  quadratic-form identities for rank-one beamforming outer products `w wᴴ`.
- `Papers.arxiv_2302_09547.guOffloadQuadRhs_eq`,
  `Papers.arxiv_2302_09547.uavOffloadQuadRhs_eq_of_isHermitian`,
  `Papers.arxiv_2302_09547.uavOffloadQuadRhs_rankOneBeam`,
  `Papers.arxiv_2302_09547.sinrGU_ge_iff_guSinrQuadLhs_nonpos`,
  `Papers.arxiv_2302_09547.sinrEve_le_iff_eveSecrecyQuadLhs_nonneg`: exact quadratic expansions
  of the uplink/relay channel gains and multicast download SINR/secrecy constraints.
- `Papers.arxiv_2302_09547.isCompact_channelEllipsoid`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP2_of_isFeasibleP1`,
  `Papers.arxiv_2302_09547.sInf_tau1_isFeasibleP2_le_sInf_objectiveP1`,
  `Papers.arxiv_2302_09547.isFeasibleP1_of_isFeasibleP2_rankOne`: compactness of bounded
  channel-error ellipsoids, SDR lifting $\mathbf{P}_1 \to \mathbf{P}_2$, optimal-value lower bound,
  and rank-one recovery $\mathbf{P}_2 \to \mathbf{P}_1$.
- `Papers.arxiv_2302_09547.lemma1_of_lmi`, `Papers.arxiv_2302_09547.lemma1_iff`,
  `Papers.arxiv_2302_09547.lemma1_counterexample_without_slater`: complex inhomogeneous
  $\mathcal{S}$-procedure and Slater necessity counterexample on `AntennaIdx 2 2`.
- `Papers.arxiv_2302_09547.prop1_block_posSemidef_mono`,
  `Papers.arxiv_2302_09547.isFeasibleP2_of_isFeasibleP3`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP3_of_isFeasibleP2`,
  `Papers.arxiv_2302_09547.sInf_tau1_isFeasibleP2_eq_isFeasibleP3`: bottom-right block-matrix
  monotonicity and exact bidirectional equivalence $\mathbf{P}_2 \leftrightarrow \mathbf{P}_3$.

## Source correspondence

Compiled source `UAV_MEC_save.tex` (`arXiv:2302.09547v1`):
- Eqs. , , – (lines 388–431):
  `re_trace_rankOneBeam`, `re_quad_rankOneBeam`, `guOffloadQuadRhs_eq`,
  `uavOffloadQuadRhs_eq_of_isHermitian`, `uavOffloadQuadRhs_rankOneBeam`,
  `sinrGU_ge_iff_guSinrQuadLhs_nonpos`, `sinrEve_le_iff_eveSecrecyQuadLhs_nonneg`.
- SDR Problem $\mathbf{P}_2$ – (lines 432–451):
  `isCompact_channelEllipsoid`, `tau1_nonneg_of_isFeasibleP2`,
  `exists_isFeasibleP2_of_isFeasibleP1`, `sInf_tau1_isFeasibleP2_le_sInf_objectiveP1`,
  `ScheduleP2.toScheduleP1`, `isFeasibleP1_of_isFeasibleP2_rankOne`.
- Lemma 1 (lines 472–494): `lemma1_of_lmi`, `lemma1_iff`, `lemma1_counterexample_without_slater`.
- Rescaled error ellipsoids – and S-procedure LMIs
  – (lines 452–541):
  `guOffload_rescaledEllipsoid_iff_lmi`, `guSinr_rescaledEllipsoid_iff_lmi`,
  `eveSecrecy_rescaledEllipsoid_iff_lmi`, `uavOffload_rescaledEllipsoid_iff_lmi`.
- Proposition 1 (lines 543–578) and decoupled Problem $\mathbf{P}_3$ –
  (lines 579–624): `prop1_block_posSemidef_mono`, `isFeasibleP2_of_isFeasibleP3`,
  `exists_isFeasibleP3_of_isFeasibleP2`, `sInf_tau1_isFeasibleP2_eq_isFeasibleP3`.

## Formalization Notes

- Lemma 1 (`UAV_MEC_save.tex:472–491`) states the bidirectional complex inhomogeneous
  $\mathcal{S}$-procedure equivalence without the Slater strict feasibility condition
  `∃ x₀, x₀ᴴ F₁ x₀ + 2 Re(g₁ᴴ x₀) + h₁ < 0`. `lemma1_counterexample_without_slater` exhibits a
  4-antenna counterexample on `AntennaIdx 2 2` when Slater strict feasibility fails, while
  `lemma1_iff` restores the exact equivalence under Slater strict feasibility. In Section III.1's
  applications (– $\leftrightarrow$ –), Slater
  strict feasibility holds automatically at `0 : AntennaIdx Nx Ny → ℂ` because `-d² < 0` whenever
  `H > 0`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_09547

open Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ### Definitional Equation Bridges for Upstream Stage Carriers -/

private lemma complexVecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    complexVecNormSq v = ∑ i : ι, Complex.normSq (v i) := rfl

private lemma losChannel_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q u : PlaneCoord) (a : AntennaIdx Nx Ny → ℂ) :
    losChannel net q u a = ((Real.sqrt net.rho / dist3D net.H q u : ℝ) : ℂ) • a := rfl

private lemma offloadBitsGU_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (theta_k p_k : ℝ) (h_k : AntennaIdx Nx Ny → ℂ) :
    offloadBitsGU net k theta_k p_k h_k = theta_k * net.hatDeltaT * net.B *
      Real.logb 2 (1 + p_k * complexVecNormSq h_k / net.sigma_gu_sq k) := rfl

private lemma offloadBitsUAV_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (theta_a : ℝ) (w_a h_a : AntennaIdx Nx Ny → ℂ) :
    offloadBitsUAV net theta_a w_a h_a = theta_a * net.hatDeltaT * net.B *
      Real.logb 2 (1 + Complex.normSq (star h_a ⬝ᵥ w_a) / net.sigma_a_sq) := rfl

private lemma sinrGU_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (h_k : AntennaIdx Nx Ny → ℂ) :
    sinrGU net k w Z h_k = Complex.normSq (star h_k ⬝ᵥ w k) /
      (net.sigma_gu_sq k + (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ w j)) +
        (star h_k ⬝ᵥ Z *ᵥ h_k).re) := rfl

private lemma sinrEve_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (k : Fin K) (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (h_eve : AntennaIdx Nx Ny → ℂ) :
    sinrEve net m k w Z h_eve = Complex.normSq (star h_eve ⬝ᵥ w k) /
      (net.sigma_eve_sq m + (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_eve ⬝ᵥ w j)) +
        (star h_eve ⬝ᵥ Z *ᵥ h_eve).re) := rfl

private lemma energyGU_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (f_l theta p : Fin K → ℝ) :
    energyGU net f_l theta p = ∑ k : Fin K,
      (net.v_l * f_l k ^ 3 * net.hatDeltaT + theta k * net.hatDeltaT * p k) := rfl

private lemma uavComputeEnergy_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (theta_a f_uk : ℝ) :
    uavComputeEnergy net theta_a f_uk = net.v_u * f_uk ^ 3 * theta_a * net.hatDeltaT := rfl

private lemma objectiveP1_expanded_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (S : ScheduleP1 K Nx Ny) :
    objectiveP1 net q_prev S = energyGU net S.f_l S.theta S.p + net.eta *
      ((∑ k : Fin K, uavComputeEnergy net S.theta_a (S.f_u k)) +
        S.theta_a * net.hatDeltaT * complexVecNormSq S.w_a +
        net.t_d * ((∑ k : Fin K, complexVecNormSq (S.w k)) + (Matrix.trace S.Z).re) +
        propulsionPower net ‖uavVelocity net q_prev S.q‖ * net.deltaT) := rfl

private lemma X_req_def {K Nx Ny : ℕ} (Gamma_req : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_req Gamma_req k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - (Gamma_req⁻¹ : ℝ) • W k := rfl

private lemma X_seq_def {K Nx Ny : ℕ} (Gamma_seq : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_seq Gamma_seq k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - (Gamma_seq⁻¹ : ℝ) • W k := rfl

private lemma tau1_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (L : ScheduleP2 K Nx Ny) :
    tau1 net q_prev L = energyGU net L.f_l L.theta L.p + net.eta *
      ((∑ k : Fin K, uavComputeEnergy net L.theta_a (L.f_u k)) +
        L.theta_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
        net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
        propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT) := rfl

private lemma guOffloadQuadRhs_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (k : Fin K) (p_k : ℝ) (e_k : AntennaIdx Nx Ny → ℂ) :
    guOffloadQuadRhs net q_prev q k p_k e_k =
      p_k * (net.rho * (numAntennas Nx Ny : ℝ) / dist3D net.H q (net.u_gu k) ^ 2 +
        2 * (star e_k ⬝ᵥ (((Real.sqrt net.rho / dist3D net.H q (net.u_gu k) : ℝ) : ℂ) •
          upaSteeringAt net q_prev (net.u_gu k))).re + (star e_k ⬝ᵥ e_k).re) := rfl

private lemma uavOffloadQuadRhs_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (e_a : AntennaIdx Nx Ny → ℂ) :
    uavOffloadQuadRhs net q_prev q W_a e_a =
      net.rho * (star (upaSteeringAt net q_prev net.u_a) ⬝ᵥ
          W_a *ᵥ upaSteeringAt net q_prev net.u_a).re / dist3D net.H q net.u_a ^ 2 +
        2 * (star e_a ⬝ᵥ (((Real.sqrt net.rho / dist3D net.H q net.u_a : ℝ) : ℂ) •
          (W_a *ᵥ upaSteeringAt net q_prev net.u_a))).re + (star e_a ⬝ᵥ W_a *ᵥ e_a).re := rfl

private lemma guSinrQuadLhs_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (e_k : AntennaIdx Nx Ny → ℂ) :
    guSinrQuadLhs net q_prev q k W Z e_k =
      net.sigma_gu_sq k * dist3D net.H q (net.u_gu k) ^ 2 +
        net.rho * (star (upaSteeringAt net q_prev (net.u_gu k)) ⬝ᵥ
          X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)).re +
        2 * (star e_k ⬝ᵥ (((dist3D net.H q (net.u_gu k) * Real.sqrt net.rho : ℝ) : ℂ) •
          (X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)))).re +
        dist3D net.H q (net.u_gu k) ^ 2 *
          (star e_k ⬝ᵥ X_req net.Gamma_req k W Z *ᵥ e_k).re := rfl

private lemma eveSecrecyQuadLhs_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (m : Fin M) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (e_m : AntennaIdx Nx Ny → ℂ) :
    eveSecrecyQuadLhs net q_prev q m k W Z e_m =
      net.sigma_eve_sq m * dist3D net.H q (net.u_eve m) ^ 2 +
        net.rho * (star (upaSteeringAt net q_prev (net.u_eve m)) ⬝ᵥ
          X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)).re +
        2 * (star e_m ⬝ᵥ (((dist3D net.H q (net.u_eve m) * Real.sqrt net.rho : ℝ) : ℂ) •
          (X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)))).re +
        dist3D net.H q (net.u_eve m) ^ 2 *
          (star e_m ⬝ᵥ X_seq net.Gamma_seq k W Z *ᵥ e_m).re := rfl

private lemma lmiBlockGUOffload_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K) (lam_k p_k beta_k : ℝ) :
    lmiBlockGUOffload net q_prev k lam_k p_k beta_k = Matrix.complexHomogQuadMatrix
      (lam_k • net.C_gu k + (p_k : ℂ) • (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ))
      (((p_k * Real.sqrt net.rho : ℝ) : ℂ) • upaSteeringAt net q_prev (net.u_gu k))
      (p_k * net.rho * (numAntennas Nx Ny : ℝ) - beta_k) := rfl

private lemma lmiBlockGUDown_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam_ku beta_ku : ℝ) :
    lmiBlockGUDown net q_prev k W Z lam_ku beta_ku = Matrix.complexHomogQuadMatrix
      (lam_ku • net.C_gu k - X_req net.Gamma_req k W Z)
      (((-Real.sqrt net.rho : ℝ) : ℂ) •
        (X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)))
      (-beta_ku - net.rho * (star (upaSteeringAt net q_prev (net.u_gu k)) ⬝ᵥ
        X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)).re) := rfl

private lemma lmiBlockEveSecrecy_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (m : Fin M) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam_mku beta_mku : ℝ) :
    lmiBlockEveSecrecy net q_prev m k W Z lam_mku beta_mku = Matrix.complexHomogQuadMatrix
      (lam_mku • net.C_eve m + X_seq net.Gamma_seq k W Z)
      (((Real.sqrt net.rho : ℝ) : ℂ) •
        (X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)))
      (beta_mku + net.rho * (star (upaSteeringAt net q_prev (net.u_eve m)) ⬝ᵥ
        X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)).re) := rfl

private lemma lmiBlockUAVOffload_def {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (lam_a beta_a : ℝ) :
    lmiBlockUAVOffload net q_prev W_a lam_a beta_a = Matrix.complexHomogQuadMatrix
      (lam_a • net.C_a + W_a)
      (((Real.sqrt net.rho : ℝ) : ℂ) • (W_a *ᵥ upaSteeringAt net q_prev net.u_a))
      (net.rho * (star (upaSteeringAt net q_prev net.u_a) ⬝ᵥ
        W_a *ᵥ upaSteeringAt net q_prev net.u_a).re - beta_a) := rfl

/-! ### Rank-One Beamforming Identities and Quadratic Channel Expansions -/

/-- Every rank-one beamforming matrix `w wᴴ` is Hermitian. -/
theorem isHermitian_rankOneBeam {ι : Type*} (w : ι → ℂ) :
    (rankOneBeam w).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Every rank-one beamforming matrix `w wᴴ` is positive semidefinite. -/
theorem posSemidef_rankOneBeam {ι : Type*} [Finite ι] (w : ι → ℂ) :
    (rankOneBeam w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w

/-- The real trace of a rank-one beamforming matrix `w wᴴ` equals `complexVecNormSq w`. -/
@[simp]
theorem re_trace_rankOneBeam {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (Matrix.trace (rankOneBeam w)).re = complexVecNormSq w := by
  rw [complexVecNormSq_eq_re_dotProduct]
  simp only [Matrix.trace, Matrix.diag_apply, rankOneBeam_apply, dotProduct, Pi.star_apply,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg Complex.re (mul_comm _ _)

/-- The Hermitian quadratic form of `w wᴴ` evaluated at `h` equals `|hᴴ w|²`. -/
theorem re_quad_rankOneBeam {ι : Type*} [Fintype ι] (w h : ι → ℂ) :
    (star h ⬝ᵥ rankOneBeam w *ᵥ h).re = Complex.normSq (star h ⬝ᵥ w) := by
  have hmul : rankOneBeam w *ᵥ h = (star w ⬝ᵥ h) • w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, rankOneBeam_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hconj : star w ⬝ᵥ h = star (star h ⬝ᵥ w) := by
    simp only [dotProduct, Pi.star_apply]
    rw [star_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hconj, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]

private lemma isHermitian_real_smul {ι : Type*} (r : ℝ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : (r • M).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul, hM.apply]

private lemma isHermitian_finset_sum {α ι : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).apply i j

/-- The SINR-QoS matrix `X_{k,req}` is Hermitian whenever all `W_j` and `Z` are Hermitian. -/
theorem isHermitian_X_req {K Nx Ny : ℕ} (Gamma_req : ℝ) (k : Fin K)
    {W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    (hW : ∀ j, (W j).IsHermitian) (hZ : Z.IsHermitian) :
    (X_req Gamma_req k W Z).IsHermitian := by
  rw [X_req_def]
  exact (hZ.add (isHermitian_finset_sum _ _ fun j _ ↦ hW j)).sub
    (isHermitian_real_smul Gamma_req⁻¹ (hW k))

/-- The SINR-secrecy matrix `X_{k,seq}` is Hermitian whenever all `W_j` and `Z` are Hermitian. -/
theorem isHermitian_X_seq {K Nx Ny : ℕ} (Gamma_seq : ℝ) (k : Fin K)
    {W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    (hW : ∀ j, (W j).IsHermitian) (hZ : Z.IsHermitian) :
    (X_seq Gamma_seq k W Z).IsHermitian := by
  rw [X_seq_def]
  exact (hZ.add (isHermitian_finset_sum _ _ fun j _ ↦ hW j)).sub
    (isHermitian_real_smul Gamma_seq⁻¹ (hW k))

private lemma star_ofReal_smul_vec {ι : Type*} (r : ℝ) (x : ι → ℂ) :
    star ((r : ℂ) • x) = (r : ℂ) • star x := by
  ext i; simp

private lemma re_star_dotProduct_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  have h : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
    simp only [dotProduct, Pi.star_apply]
    rw [star_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  rw [← h, Complex.star_def, Complex.conj_re]

private lemma re_hermitian_mulVec_comm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (a e : ι → ℂ) :
    (star a ⬝ᵥ M *ᵥ e).re = (star e ⬝ᵥ M *ᵥ a).re := by
  rw [re_star_dotProduct_comm a (M *ᵥ e), Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]

private lemma re_quad_channelVec_smul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (c : ℝ) (a e : ι → ℂ) :
    (star (channelVec ((c : ℂ) • a) e) ⬝ᵥ M *ᵥ channelVec ((c : ℂ) • a) e).re =
      c ^ 2 * (star a ⬝ᵥ M *ᵥ a).re + 2 * (star e ⬝ᵥ ((c : ℂ) • (M *ᵥ a))).re +
        (star e ⬝ᵥ M *ᵥ e).re := by
  have hchan : channelVec ((c : ℂ) • a) e = (c : ℂ) • a + e := rfl
  rw [hchan, Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_ofReal_smul_vec,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [re_hermitian_mulVec_comm hM a e]
  ring

private lemma re_quad_real_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (r : ℝ) (x : ι → ℂ) :
    (star (((r : ℝ) : ℂ) • x) ⬝ᵥ M *ᵥ (((r : ℝ) : ℂ) • x)).re =
      r ^ 2 * (star x ⬝ᵥ M *ᵥ x).re := by
  rw [Matrix.mulVec_smul, star_ofReal_smul_vec, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq]

private lemma re_dotProduct_real_smul_left {ι : Type*} [Fintype ι]
    (r s : ℝ) (e v : ι → ℂ) :
    (star ((r : ℂ) • e) ⬝ᵥ ((s : ℂ) • v)).re = r * s * (star e ⬝ᵥ v).re := by
  rw [star_ofReal_smul_vec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma re_dotProduct_real_smul_right {ι : Type*} [Fintype ι]
    (s : ℝ) (e v : ι → ℂ) :
    (star e ⬝ᵥ ((s : ℂ) • v)).re = s * (star e ⬝ᵥ v).re := by
  rw [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Exact quadratic expansion of `p_k ‖h_k‖²` for ground user `k`'s uplink channel. -/
theorem guOffloadQuadRhs_eq {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (k : Fin K) (p_k : ℝ) (e_k : AntennaIdx Nx Ny → ℂ) :
    p_k * complexVecNormSq
        (channelVec (losChannel net q (net.u_gu k) (upaSteeringAt net q_prev (net.u_gu k))) e_k) =
      guOffloadQuadRhs net q_prev q k p_k e_k := by
  rw [complexVecNormSq_eq_re_dotProduct, losChannel_def, guOffloadQuadRhs_def]
  have h1 : (star (channelVec
        (((Real.sqrt net.rho / dist3D net.H q (net.u_gu k) : ℝ) : ℂ) •
          upaSteeringAt net q_prev (net.u_gu k)) e_k) ⬝ᵥ
      channelVec
        (((Real.sqrt net.rho / dist3D net.H q (net.u_gu k) : ℝ) : ℂ) •
          upaSteeringAt net q_prev (net.u_gu k)) e_k).re =
      (star (channelVec
        (((Real.sqrt net.rho / dist3D net.H q (net.u_gu k) : ℝ) : ℂ) •
          upaSteeringAt net q_prev (net.u_gu k)) e_k) ⬝ᵥ
        (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) *ᵥ
          channelVec (((Real.sqrt net.rho / dist3D net.H q (net.u_gu k) : ℝ) : ℂ) •
            upaSteeringAt net q_prev (net.u_gu k)) e_k).re := by rw [Matrix.one_mulVec]
  rw [h1, re_quad_channelVec_smul isHermitian_one, Matrix.one_mulVec, Matrix.one_mulVec,
    ← complexVecNormSq_eq_re_dotProduct (upaSteeringAt net q_prev (net.u_gu k)),
    complexVecNormSq_upaSteeringAt, div_pow, Real.sq_sqrt net.rho_nonneg, div_mul_eq_mul_div]

/-- Exact quadratic expansion of `Re(h_aᴴ W_a h_a)` for any Hermitian covariance `W_a`. -/
theorem uavOffloadQuadRhs_eq_of_isHermitian {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) {W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    (hW_a : W_a.IsHermitian) (e_a : AntennaIdx Nx Ny → ℂ) :
    (star (channelVec (losChannel net q net.u_a (upaSteeringAt net q_prev net.u_a)) e_a) ⬝ᵥ
        W_a *ᵥ channelVec (losChannel net q net.u_a (upaSteeringAt net q_prev net.u_a)) e_a).re =
      uavOffloadQuadRhs net q_prev q W_a e_a := by
  rw [losChannel_def, uavOffloadQuadRhs_def, re_quad_channelVec_smul hW_a,
    div_pow, Real.sq_sqrt net.rho_nonneg, div_mul_eq_mul_div]

/-- Exact rank-one specialization of `uavOffloadQuadRhs` to `|h_aᴴ w_a|²`. -/
theorem uavOffloadQuadRhs_rankOneBeam {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (w_a e_a : AntennaIdx Nx Ny → ℂ) :
    uavOffloadQuadRhs net q_prev q (rankOneBeam w_a) e_a =
      Complex.normSq
        (star (channelVec (losChannel net q net.u_a (upaSteeringAt net q_prev net.u_a)) e_a) ⬝ᵥ
          w_a) := by
  rw [← uavOffloadQuadRhs_eq_of_isHermitian net q_prev q (isHermitian_rankOneBeam w_a) e_a,
    re_quad_rankOneBeam]

private lemma re_quad_X_rankOneBeam {K Nx Ny : ℕ} (Gamma : ℝ) (k : Fin K)
    (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (h : AntennaIdx Nx Ny → ℂ) :
    (star h ⬝ᵥ (Z + (∑ j ∈ Finset.univ.erase k, rankOneBeam (w j)) -
        (Gamma⁻¹ : ℝ) • rankOneBeam (w k)) *ᵥ h).re =
      (star h ⬝ᵥ Z *ᵥ h).re +
        (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h ⬝ᵥ w j)) -
        Gamma⁻¹ * Complex.normSq (star h ⬝ᵥ w k) := by
  have hsum_mulVec : (∑ j ∈ Finset.univ.erase k, rankOneBeam (w j)) *ᵥ h =
      ∑ j ∈ Finset.univ.erase k, rankOneBeam (w j) *ᵥ h := by
    ext i
    simp only [Matrix.mulVec, Matrix.sum_apply, dotProduct, Finset.sum_mul]
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_comm
  have hdot_sum : star h ⬝ᵥ ∑ j ∈ Finset.univ.erase k, rankOneBeam (w j) *ᵥ h =
      ∑ j ∈ Finset.univ.erase k, star h ⬝ᵥ rankOneBeam (w j) *ᵥ h := by
    simp only [dotProduct]
    conv_lhs => enter [2, i]; rw [Finset.sum_apply]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, hsum_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, hdot_sum, dotProduct_smul, Complex.real_smul,
    Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_quad_rankOneBeam]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ re_quad_rankOneBeam (w j) h

private lemma expand_scaled_sinr_quad {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    {q : PlaneCoord} (u : PlaneCoord) (hd_pos : 0 < dist3D net.H q u)
    (sigma_sq : ℝ) (a e : AntennaIdx Nx Ny → ℂ)
    {X : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ} (hX : X.IsHermitian) :
    let d := dist3D net.H q u
    let h := channelVec (losChannel net q u a) e
    sigma_sq * d ^ 2 + net.rho * (star a ⬝ᵥ X *ᵥ a).re +
        2 * (star e ⬝ᵥ (((d * Real.sqrt net.rho : ℝ) : ℂ) • (X *ᵥ a))).re +
        d ^ 2 * (star e ⬝ᵥ X *ᵥ e).re =
      d ^ 2 * (sigma_sq + (star h ⬝ᵥ X *ᵥ h).re) := by
  intro d h
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hh : h = channelVec (((Real.sqrt net.rho / d : ℝ) : ℂ) • a) e := rfl
  rw [hh, re_quad_channelVec_smul hX, div_pow, Real.sq_sqrt net.rho_nonneg,
    re_dotProduct_real_smul_right, re_dotProduct_real_smul_right]
  have h1 : d ^ 2 * (net.rho / d ^ 2 * (star a ⬝ᵥ X *ᵥ a).re) =
      net.rho * (star a ⬝ᵥ X *ᵥ a).re := by field_simp [hd_ne]
  have h2 : d ^ 2 * (Real.sqrt net.rho / d) = d * Real.sqrt net.rho := by field_simp [hd_ne]
  calc
    sigma_sq * d ^ 2 + net.rho * (star a ⬝ᵥ X *ᵥ a).re +
        2 * (d * Real.sqrt net.rho * (star e ⬝ᵥ X *ᵥ a).re) + d ^ 2 * (star e ⬝ᵥ X *ᵥ e).re
      = sigma_sq * d ^ 2 + d ^ 2 * (net.rho / d ^ 2 * (star a ⬝ᵥ X *ᵥ a).re) +
        2 * ((d ^ 2 * (Real.sqrt net.rho / d)) * (star e ⬝ᵥ X *ᵥ a).re) +
        d ^ 2 * (star e ⬝ᵥ X *ᵥ e).re := by rw [h1, h2]
    _ = d ^ 2 * (sigma_sq + (net.rho / d ^ 2 * (star a ⬝ᵥ X *ᵥ a).re +
        2 * (Real.sqrt net.rho / d * (star e ⬝ᵥ X *ᵥ a).re) +
        (star e ⬝ᵥ X *ᵥ e).re)) := by ring

private lemma gamma_le_div_iff {Gamma num sigma_sq s z d_sq : ℝ}
    (hGamma : 0 < Gamma) (hD : 0 < sigma_sq + s + z) (hd : 0 < d_sq) :
    Gamma ≤ num / (sigma_sq + s + z) ↔
      d_sq * (sigma_sq + (z + s - Gamma⁻¹ * num)) ≤ 0 := by
  rw [le_div_iff₀ hD]
  have hdist : Gamma * (sigma_sq + (z + s - Gamma⁻¹ * num)) =
      Gamma * (sigma_sq + s + z) - num := by
    calc
      Gamma * (sigma_sq + (z + s - Gamma⁻¹ * num))
        = Gamma * (sigma_sq + s + z) - (Gamma * Gamma⁻¹) * num := by ring
      _ = Gamma * (sigma_sq + s + z) - num := by rw [mul_inv_cancel₀ hGamma.ne', one_mul]
  exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hd.le
      (nonpos_of_mul_nonpos_right (by linarith) hGamma),
    fun h ↦ by
      have := mul_nonpos_of_nonneg_of_nonpos hGamma.le (nonpos_of_mul_nonpos_right h hd)
      linarith⟩

private lemma div_le_gamma_iff {Gamma num sigma_sq s z d_sq : ℝ}
    (hGamma : 0 < Gamma) (hD : 0 < sigma_sq + s + z) (hd : 0 < d_sq) :
    num / (sigma_sq + s + z) ≤ Gamma ↔
      0 ≤ d_sq * (sigma_sq + (z + s - Gamma⁻¹ * num)) := by
  rw [div_le_iff₀ hD]
  have hdist : Gamma * (sigma_sq + (z + s - Gamma⁻¹ * num)) =
      Gamma * (sigma_sq + s + z) - num := by
    calc
      Gamma * (sigma_sq + (z + s - Gamma⁻¹ * num))
        = Gamma * (sigma_sq + s + z) - (Gamma * Gamma⁻¹) * num := by ring
      _ = Gamma * (sigma_sq + s + z) - num := by rw [mul_inv_cancel₀ hGamma.ne', one_mul]
  exact ⟨fun h ↦ mul_nonneg hd.le (nonneg_of_mul_nonneg_right (by linarith) hGamma),
    fun h ↦ by
      have := mul_nonneg hGamma.le (nonneg_of_mul_nonneg_right h hd)
      linarith⟩

/-- Equivalence between the ground-user download SINR requirement `Γ_req ≤ Γ_k` and the quadratic
inequality `guSinrQuadLhs ≤ 0` for rank-one beamformers `W_j = w_j w_jᴴ`. -/
theorem sinrGU_ge_iff_guSinrQuadLhs_nonpos {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (k : Fin K)
    (w : Fin K → AntennaIdx Nx Ny → ℂ)
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ} (hZ : Z.PosSemidef)
    (e_k : AntennaIdx Nx Ny → ℂ) :
    net.Gamma_req ≤ sinrGU net k w Z
        (channelVec (losChannel net q (net.u_gu k) (upaSteeringAt net q_prev (net.u_gu k))) e_k) ↔
      guSinrQuadLhs net q_prev q k (fun j ↦ rankOneBeam (w j)) Z e_k ≤ 0 := by
  have hd_pos := dist3D_pos hnet.H_pos.ne' q (net.u_gu k)
  have hX_herm :=
    isHermitian_X_req net.Gamma_req k (fun j ↦ isHermitian_rankOneBeam (w j)) hZ.isHermitian
  rw [sinrGU_def, guSinrQuadLhs_def,
    expand_scaled_sinr_quad net (net.u_gu k) hd_pos (net.sigma_gu_sq k) _ e_k hX_herm,
    X_req_def, re_quad_X_rankOneBeam]
  exact gamma_le_div_iff hnet.Gamma_req_pos (sinrGU_denom_pos (hnet.sigma_gu_sq_pos k) w hZ _)
    (sq_pos_of_pos hd_pos)

/-- Equivalence between the eavesdropper secrecy requirement `Γ_{m,k} ≤ Γ_seq` and the quadratic
inequality `0 ≤ eveSecrecyQuadLhs` for rank-one beamformers `W_j = w_j w_jᴴ`. -/
theorem sinrEve_le_iff_eveSecrecyQuadLhs_nonneg {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (m : Fin M) (k : Fin K)
    (w : Fin K → AntennaIdx Nx Ny → ℂ)
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ} (hZ : Z.PosSemidef)
    (e_m : AntennaIdx Nx Ny → ℂ) :
    sinrEve net m k w Z
        (channelVec (losChannel net q (net.u_eve m) (upaSteeringAt net q_prev (net.u_eve m)))
          e_m) ≤ net.Gamma_seq ↔
      0 ≤ eveSecrecyQuadLhs net q_prev q m k (fun j ↦ rankOneBeam (w j)) Z e_m := by
  have hd_pos := dist3D_pos hnet.H_pos.ne' q (net.u_eve m)
  have hX_herm :=
    isHermitian_X_seq net.Gamma_seq k (fun j ↦ isHermitian_rankOneBeam (w j)) hZ.isHermitian
  rw [sinrEve_def, eveSecrecyQuadLhs_def,
    expand_scaled_sinr_quad net (net.u_eve m) hd_pos (net.sigma_eve_sq m) _ e_m hX_herm,
    X_seq_def, re_quad_X_rankOneBeam]
  exact div_le_gamma_iff hnet.Gamma_seq_pos (sinrEve_denom_pos k (hnet.sigma_eve_sq_pos m) w hZ _)
    (sq_pos_of_pos hd_pos)

/-! ### Semidefinite Relaxation $\mathbf{P}_1 \to \mathbf{P}_2$ and Rank-One Recovery -/

private lemma continuous_sum_real {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_re_quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    Continuous (fun x : ι → ℂ ↦ (star x ⬝ᵥ M *ᵥ x).re) := by
  have heq : (fun x : ι → ℂ ↦ (star x ⬝ᵥ M *ᵥ x).re) =
      fun x ↦ ∑ i : ι, ∑ j : ι, (star (x i) * (M i j * x j)).re := by
    ext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
  rw [heq]
  refine continuous_sum_real _ _ fun i _ ↦ continuous_sum_real _ _ fun j _ ↦ ?_
  exact Complex.continuous_re.comp
    ((continuous_star.comp (continuous_apply i)).mul (continuous_const.mul (continuous_apply j)))

private lemma continuous_re_star_dotProduct_const {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Continuous (fun x : ι → ℂ ↦ (star x ⬝ᵥ v).re) := by
  have heq : (fun x : ι → ℂ ↦ (star x ⬝ᵥ v).re) = fun x ↦ ∑ i : ι, (star (x i) * v i).re := by
    ext x; simp [dotProduct, Complex.re_sum]
  rw [heq]
  refine continuous_sum_real _ _ fun i _ ↦ ?_
  exact Complex.continuous_re.comp
    ((continuous_star.comp (continuous_apply i)).mul continuous_const)

/-- Every channel-error ellipsoid `channelEllipsoid C` shaped by a positive definite matrix `C` is
compact. -/
theorem isCompact_channelEllipsoid {ι : Type*} [Fintype ι] {C : Matrix ι ι ℂ}
    (hC : C.PosDef) : IsCompact (channelEllipsoid C) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact (Set.toFinite (channelEllipsoid C)).isCompact
  · have hcont : Continuous (fun x : ι → ℂ ↦ (star x ⬝ᵥ C *ᵥ x).re) := continuous_re_quad C
    have hclosed : IsClosed (channelEllipsoid C) := isClosed_Iic.preimage hcont
    let S₁ : Set (ι → ℂ) := Metric.sphere 0 1
    have hS₁_compact : IsCompact S₁ := isCompact_sphere 0 1
    have hS₁_nonempty : S₁.Nonempty := ⟨fun _ ↦ (1 : ℂ), by simp [S₁, pi_norm_const]⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS₁_compact.exists_isMinOn hS₁_nonempty hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S₁] using hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hqu₀_pos : 0 < (star u₀ ⬝ᵥ C *ᵥ u₀).re := by simpa using hC.re_dotProduct_pos hu₀_ne
    let R : ℝ := max 1 (Real.sqrt (1 / (star u₀ ⬝ᵥ C *ᵥ u₀).re))
    have hsub : channelEllipsoid C ⊆ Metric.closedBall 0 R := by
      intro e he
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases he0 : e = 0
      · rw [he0, norm_zero]
        exact le_trans zero_le_one (le_max_left _ _)
      · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
        let u : ι → ℂ := ((‖e‖⁻¹ : ℝ) : ℂ) • e
        have hu_mem : u ∈ S₁ := by
          simp [S₁, u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le),
            inv_mul_cancel₀ he_pos.ne']
        have hmin_le : (star u₀ ⬝ᵥ C *ᵥ u₀).re ≤ (star u ⬝ᵥ C *ᵥ u).re := hu₀_min hu_mem
        rw [re_quad_real_smul] at hmin_le
        have hsq_le : ‖e‖ ^ 2 * (star u₀ ⬝ᵥ C *ᵥ u₀).re ≤ (star e ⬝ᵥ C *ᵥ e).re := by
          have hmul := mul_le_mul_of_nonneg_left hmin_le (sq_nonneg ‖e‖)
          have hcancel : ‖e‖ ^ 2 * (‖e‖⁻¹ ^ 2 * (star e ⬝ᵥ C *ᵥ e).re) =
              (star e ⬝ᵥ C *ᵥ e).re := by field_simp [he_pos.ne']
          rwa [hcancel] at hmul
        have hnorm_sq : ‖e‖ ^ 2 ≤ 1 / (star u₀ ⬝ᵥ C *ᵥ u₀).re :=
          (le_div_iff₀ hqu₀_pos).mpr (le_trans hsq_le he)
        have hnorm_le : ‖e‖ ≤ Real.sqrt (1 / (star u₀ ⬝ᵥ C *ᵥ u₀).re) := by
          rw [← Real.sqrt_sq (norm_nonneg e)]
          exact Real.sqrt_le_sqrt hnorm_sq
        exact le_trans hnorm_le (le_max_right _ _)
    exact Metric.isCompact_of_isClosed_isBounded hclosed
      (Metric.isBounded_closedBall.subset hsub)

/-- Nonnegativity of the relaxed energy objective `tau1` on the feasible set of Problem
$\mathbf{P}_2$. -/
theorem tau1_nonneg_of_isFeasibleP2 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord} {L : ScheduleP2 K Nx Ny}
    (hL : IsFeasibleP2 net slotIdx q_prev L) :
    0 ≤ tau1 net q_prev L := by
  rw [tau1_def, energyGU_def]
  have hhat : 0 ≤ net.hatDeltaT := hnet.hatDeltaT_pos.le
  have hgu : 0 ≤ ∑ k : Fin K,
      (net.v_l * L.f_l k ^ 3 * net.hatDeltaT + L.theta k * net.hatDeltaT * L.p k) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg hnet.v_l_nonneg (pow_nonneg (hL.f_l_bounds k).1 3)) hhat)
      (mul_nonneg (mul_nonneg (hL.nonneg_vars.1 k) hhat) (hL.p_bounds k).1)
  have hu_comp : 0 ≤ ∑ k : Fin K, uavComputeEnergy net L.theta_a (L.f_u k) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [uavComputeEnergy_def]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg hnet.v_u_nonneg (pow_nonneg (hL.nonneg_vars.2.2 k) 3)) hL.nonneg_vars.2.1) hhat
  have hWa_tr : 0 ≤ (Matrix.trace L.W_a).re :=
    (Complex.nonneg_iff.mp hL.W_a_posSemidef.trace_nonneg).1
  have hu_off : 0 ≤ L.theta_a * net.hatDeltaT * (Matrix.trace L.W_a).re :=
    mul_nonneg (mul_nonneg hL.nonneg_vars.2.1 hhat) hWa_tr
  have hu_down : 0 ≤ net.t_d *
      ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) :=
    mul_nonneg hnet.t_d_nonneg (add_nonneg
      (Finset.sum_nonneg fun k _ ↦ (Complex.nonneg_iff.mp (hL.W_posSemidef k).trace_nonneg).1)
      (Complex.nonneg_iff.mp hL.Z_posSemidef.trace_nonneg).1)
  have hu_prop : 0 ≤ propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT :=
    mul_nonneg (propulsionPower_nonneg hnet (norm_nonneg _)) hnet.deltaT_pos.le
  have hu := mul_nonneg hnet.eta_pos.le (show 0 ≤
      (∑ k : Fin K, uavComputeEnergy net L.theta_a (L.f_u k)) +
        L.theta_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
        net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
        propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT by linarith)
  linarith

private lemma exists_min_on_channelEllipsoid {ι : Type*} [Fintype ι] {C : Matrix ι ι ℂ}
    (hC : C.PosDef) {f : (ι → ℂ) → ℝ} (hf : Continuous f) :
    ∃ e_min ∈ channelEllipsoid C, ∀ e ∈ channelEllipsoid C, f e_min ≤ f e := by
  obtain ⟨e_min, he_mem, he_min⟩ :=
    (isCompact_channelEllipsoid hC).exists_isMinOn ⟨0, zero_mem_channelEllipsoid _⟩ hf.continuousOn
  exact ⟨e_min, he_mem, fun e he ↦ he_min he⟩

/-- Semidefinite relaxation lifting $\mathbf{P}_1 \to \mathbf{P}_2$: every feasible schedule `S` of
Problem $\mathbf{P}_1$ lifts via `W_k = w_k w_kᴴ`, `W_a = w_a w_aᴴ`, and worst-case channel-gain
minima `(α_k, α_a)` to a feasible schedule `L` of Problem $\mathbf{P}_2$ with identical energy
objective `tau1 = objectiveP1`. -/
theorem exists_isFeasibleP2_of_isFeasibleP1 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord} {S : ScheduleP1 K Nx Ny}
    (hS : IsFeasibleP1 net slotIdx q_prev S) :
    ∃ L : ScheduleP2 K Nx Ny,
      IsFeasibleP2 net slotIdx q_prev L ∧
      tau1 net q_prev L = objectiveP1 net q_prev S ∧
      L.W_a = rankOneBeam S.w_a ∧
      ∀ k, L.W k = rankOneBeam (S.w k) := by
  have hex_gu : ∀ k : Fin K, ∃ e_min ∈ channelEllipsoid (net.C_gu k),
      ∀ e_k ∈ channelEllipsoid (net.C_gu k),
        guOffloadQuadRhs net q_prev S.q k (S.p k) e_min ≤
          guOffloadQuadRhs net q_prev S.q k (S.p k) e_k := fun k ↦ by
    refine exists_min_on_channelEllipsoid (hnet.C_gu_posDef k) ?_
    have hfun : guOffloadQuadRhs net q_prev S.q k (S.p k) = fun e_k ↦
        S.p k * (net.rho * (numAntennas Nx Ny : ℝ) / dist3D net.H S.q (net.u_gu k) ^ 2 +
          2 * (star e_k ⬝ᵥ (((Real.sqrt net.rho / dist3D net.H S.q (net.u_gu k) : ℝ) : ℂ) •
            upaSteeringAt net q_prev (net.u_gu k))).re +
          (star e_k ⬝ᵥ (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) *ᵥ e_k).re) := by
      ext e_k; rw [guOffloadQuadRhs_def, Matrix.one_mulVec]
    rw [hfun]
    exact continuous_const.mul
      ((continuous_const.add (continuous_const.mul (continuous_re_star_dotProduct_const _))).add
        (continuous_re_quad _))
  choose e_gu_min he_gu_mem he_gu_min using hex_gu
  have hex_a : ∃ e_min ∈ channelEllipsoid net.C_a,
      ∀ e_a ∈ channelEllipsoid net.C_a,
        uavOffloadQuadRhs net q_prev S.q (rankOneBeam S.w_a) e_min ≤
          uavOffloadQuadRhs net q_prev S.q (rankOneBeam S.w_a) e_a := by
    refine exists_min_on_channelEllipsoid hnet.C_a_posDef ?_
    have hfun : uavOffloadQuadRhs net q_prev S.q (rankOneBeam S.w_a) = fun e_a ↦
        net.rho * (star (upaSteeringAt net q_prev net.u_a) ⬝ᵥ
            rankOneBeam S.w_a *ᵥ upaSteeringAt net q_prev net.u_a).re /
            dist3D net.H S.q net.u_a ^ 2 +
          2 * (star e_a ⬝ᵥ (((Real.sqrt net.rho / dist3D net.H S.q net.u_a : ℝ) : ℂ) •
            (rankOneBeam S.w_a *ᵥ upaSteeringAt net q_prev net.u_a))).re +
          (star e_a ⬝ᵥ rankOneBeam S.w_a *ᵥ e_a).re := by
      ext e_a; exact uavOffloadQuadRhs_def _ _ _ _ _
    rw [hfun]
    exact (continuous_const.add (continuous_const.mul (continuous_re_star_dotProduct_const _))).add
      (continuous_re_quad _)
  obtain ⟨e_a_min, he_a_mem, he_a_min⟩ := hex_a
  let L : ScheduleP2 K Nx Ny := {
    f_l := S.f_l, f_u := S.f_u, theta := S.theta, theta_a := S.theta_a, p := S.p, q := S.q
    alpha := fun k ↦ guOffloadQuadRhs net q_prev S.q k (S.p k) (e_gu_min k)
    alpha_a := uavOffloadQuadRhs net q_prev S.q (rankOneBeam S.w_a) e_a_min
    W := fun k ↦ rankOneBeam (S.w k), W_a := rankOneBeam S.w_a, Z := S.Z
  }
  refine ⟨L, ?_, ?_, rfl, fun _ ↦ rfl⟩
  · refine {
      slot_bounds := hS.slot_bounds
      W_a_posSemidef := posSemidef_rankOneBeam S.w_a
      W_posSemidef := fun k ↦ posSemidef_rankOneBeam (S.w k)
      Z_posSemidef := hS.Z_posSemidef
      f_l_bounds := hS.f_l_bounds
      f_u_sum_le := hS.f_u_sum_le
      p_bounds := hS.p_bounds
      step_dist_le := hS.step_dist_le
      rem_dist_le := hS.rem_dist_le
      nonneg_vars := hS.nonneg_vars
      time_sum_le := hS.time_sum_le
      task_split_le := hS.task_split_le
      W_a_trace_le := by simpa [L] using hS.w_a_power_le
      down_trace_le := by simpa [L] using hS.down_power_le
      alpha_dom_pos := fun k ↦ by
        dsimp only [L]; rw [← guOffloadQuadRhs_eq]
        have hdiv := div_nonneg (mul_nonneg (hS.p_bounds k).1
          (complexVecNormSq_nonneg (channelVec
            (losChannel net S.q (net.u_gu k) (upaSteeringAt net q_prev (net.u_gu k)))
            (e_gu_min k)))) (hnet.sigma_gu_sq_pos k).le
        linarith
      alpha_a_dom_pos := by
        dsimp only [L]; rw [uavOffloadQuadRhs_rankOneBeam]
        have hdiv := div_nonneg (Complex.normSq_nonneg
          (star (channelVec (losChannel net S.q net.u_a (upaSteeringAt net q_prev net.u_a))
            e_a_min) ⬝ᵥ S.w_a)) hnet.sigma_a_sq_pos.le
        linarith
      offload_gu_rate_ge := fun k ↦ by
        dsimp only [L]; rw [← guOffloadQuadRhs_eq]
        have hoff := hS.offload_gu_ge k (e_gu_min k) (he_gu_mem k)
        rwa [offloadBitsGU_def] at hoff
      offload_uav_rate_ge := by
        dsimp only [L]; rw [uavOffloadQuadRhs_rankOneBeam]
        have hoff := hS.offload_uav_ge e_a_min he_a_mem
        rwa [offloadBitsUAV_def] at hoff
      alpha_le_quad := fun k e_k he_k ↦ he_gu_min k e_k he_k
      alpha_a_le_quad := fun e_a he_a ↦ he_a_min e_a he_a
      sinr_gu_quad_nonpos := fun k e_k he_k ↦
        (sinrGU_ge_iff_guSinrQuadLhs_nonpos hnet q_prev S.q k S.w hS.Z_posSemidef e_k).mp
          (hS.sinr_gu_ge k e_k he_k)
      sinr_eve_quad_nonneg := fun m k e_m he_m ↦
        (sinrEve_le_iff_eveSecrecyQuadLhs_nonneg hnet q_prev S.q m k S.w hS.Z_posSemidef e_m).mp
          (hS.sinr_eve_le m k e_m he_m)
    }
  · rw [tau1_def, objectiveP1_expanded_def]; simp [L]

/-- The SDR Problem $\mathbf{P}_2$ provides a valid lower bound on the optimal energy of Problem
$\mathbf{P}_1$ whenever Problem $\mathbf{P}_1$ is feasible. -/
theorem sInf_tau1_isFeasibleP2_le_sInf_objectiveP1 {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    (hne : {S | IsFeasibleP1 net slotIdx q_prev S}.Nonempty) :
    sInf (tau1 net q_prev '' {L | IsFeasibleP2 net slotIdx q_prev L}) ≤
      sInf (objectiveP1 net q_prev '' {S | IsFeasibleP1 net slotIdx q_prev S}) := by
  have hbdd : BddBelow (tau1 net q_prev '' {L | IsFeasibleP2 net slotIdx q_prev L}) :=
    ⟨0, by rintro _ ⟨L, hL, rfl⟩; exact tau1_nonneg_of_isFeasibleP2 hnet hL⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨L, hL, htau, _, _⟩ := exists_isFeasibleP2_of_isFeasibleP1 hnet hS
  exact htau ▸ csInf_le hbdd ⟨L, hL, rfl⟩

/-- Recover a `ScheduleP1` from a `ScheduleP2` given beamforming vectors `w` and `w_a`. -/
@[expose] def ScheduleP2.toScheduleP1 {K Nx Ny : ℕ} (L : ScheduleP2 K Nx Ny)
    (w : Fin K → AntennaIdx Nx Ny → ℂ) (w_a : AntennaIdx Nx Ny → ℂ) :
    ScheduleP1 K Nx Ny where
  f_l := L.f_l
  f_u := L.f_u
  theta := L.theta
  theta_a := L.theta_a
  p := L.p
  w := w
  w_a := w_a
  Z := L.Z
  q := L.q

/-- Exact rank-one recovery $\mathbf{P}_2 \to \mathbf{P}_1$: whenever a feasible `ScheduleP2` has
rank-one beamforming covariances `W_a = w_a w_aᴴ` and `W_k = w_k w_kᴴ`, the recovered `ScheduleP1`
is feasible for Problem $\mathbf{P}_1$ with `objectiveP1 = tau1`. -/
theorem isFeasibleP1_of_isFeasibleP2_rankOne {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {L : ScheduleP2 K Nx Ny} (hL : IsFeasibleP2 net slotIdx q_prev L)
    {w : Fin K → AntennaIdx Nx Ny → ℂ} {w_a : AntennaIdx Nx Ny → ℂ}
    (hw_a : L.W_a = rankOneBeam w_a) (hw : ∀ k, L.W k = rankOneBeam (w k)) :
    IsFeasibleP1 net slotIdx q_prev (L.toScheduleP1 w w_a) ∧
      objectiveP1 net q_prev (L.toScheduleP1 w w_a) = tau1 net q_prev L := by
  have hW_eq : L.W = fun j ↦ rankOneBeam (w j) := funext hw
  refine ⟨?_, ?_⟩
  · refine {
      slot_bounds := hL.slot_bounds
      f_l_bounds := hL.f_l_bounds
      f_u_sum_le := hL.f_u_sum_le
      p_bounds := hL.p_bounds
      w_a_power_le := by simpa [ScheduleP2.toScheduleP1, hw_a] using hL.W_a_trace_le
      down_power_le := by simpa [ScheduleP2.toScheduleP1, hW_eq] using hL.down_trace_le
      sinr_gu_ge := fun k e_k he_k ↦ by
        dsimp only [ScheduleP2.toScheduleP1]
        rw [sinrGU_ge_iff_guSinrQuadLhs_nonpos hnet q_prev L.q k w hL.Z_posSemidef e_k, ← hW_eq]
        exact hL.sinr_gu_quad_nonpos k e_k he_k
      sinr_eve_le := fun m k e_m he_m ↦ by
        dsimp only [ScheduleP2.toScheduleP1]
        rw [sinrEve_le_iff_eveSecrecyQuadLhs_nonneg hnet q_prev L.q m k w hL.Z_posSemidef e_m,
          ← hW_eq]
        exact hL.sinr_eve_quad_nonneg m k e_m he_m
      step_dist_le := hL.step_dist_le
      rem_dist_le := hL.rem_dist_le
      nonneg_vars := hL.nonneg_vars
      Z_posSemidef := hL.Z_posSemidef
      time_sum_le := hL.time_sum_le
      offload_gu_ge := fun k e_k he_k ↦ by
        dsimp only [ScheduleP2.toScheduleP1]; rw [offloadBitsGU_def]
        refine le_trans (hL.offload_gu_rate_ge k) (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (hL.nonneg_vars.1 k) hnet.hatDeltaT_pos.le) hnet.B_pos.le))
        refine Real.logb_le_logb_of_le (by norm_num) (hL.alpha_dom_pos k) ?_
        have hquad := hL.alpha_le_quad k e_k he_k
        rw [← guOffloadQuadRhs_eq] at hquad
        linarith [div_le_div_of_nonneg_right hquad (hnet.sigma_gu_sq_pos k).le]
      offload_uav_ge := fun e_a he_a ↦ by
        dsimp only [ScheduleP2.toScheduleP1]; rw [offloadBitsUAV_def]
        refine le_trans hL.offload_uav_rate_ge (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg hL.nonneg_vars.2.1 hnet.hatDeltaT_pos.le) hnet.B_pos.le))
        refine Real.logb_le_logb_of_le (by norm_num) hL.alpha_a_dom_pos ?_
        have hquad := hL.alpha_a_le_quad e_a he_a
        rw [hw_a, uavOffloadQuadRhs_rankOneBeam] at hquad
        linarith [div_le_div_of_nonneg_right hquad hnet.sigma_a_sq_pos.le]
      task_split_le := hL.task_split_le
    }
  · rw [objectiveP1_expanded_def, tau1_def]
    simp [ScheduleP2.toScheduleP1, hw_a, hW_eq]

/-! ### Complex $\mathcal{S}$-Procedure and Slater Counterexample -/

/-- Unconditional LMI sufficiency for the complex inhomogeneous $\mathcal{S}$-procedure: if `0 ≤ λ`
and `complexHomogQuadMatrix F₂ g₂ h₂ ≤ λ • complexHomogQuadMatrix F₁ g₁ h₁` in the Loewner order,
then `complexInhomogQuad F₁ g₁ h₁ x ≤ 0` implies `complexInhomogQuad F₂ g₂ h₂ x ≤ 0`. -/
theorem lemma1_of_lmi {ι : Type*} [Fintype ι] {F₁ F₂ : Matrix ι ι ℂ}
    {g₁ g₂ : ι → ℂ} {h₁ h₂ lam : ℝ} (hlam : 0 ≤ lam)
    (hLMI : Matrix.complexHomogQuadMatrix F₂ g₂ h₂ ≤
      lam • Matrix.complexHomogQuadMatrix F₁ g₁ h₁) :
    ∀ x : ι → ℂ,
      Matrix.complexInhomogQuad F₁ g₁ h₁ x ≤ 0 →
        Matrix.complexInhomogQuad F₂ g₂ h₂ x ≤ 0 := by
  rw [Matrix.le_iff] at hLMI
  exact Matrix.complexInhomogQuad_nonpos_of_lmi hlam hLMI

/-- Complex inhomogeneous $\mathcal{S}$-procedure under Slater strict feasibility: for Hermitian
matrices `F₁` and `F₂` with `∃ x₀, complexInhomogQuad F₁ g₁ h₁ x₀ < 0`, the quadratic implication
holds for all `x` if and only if there exists `λ ≥ 0` satisfying the homogenized Loewner LMI. -/
theorem lemma1_iff {ι : Type*} [Fintype ι] {F₁ F₂ : Matrix ι ι ℂ}
    (hF₁ : F₁.IsHermitian) (hF₂ : F₂.IsHermitian) {g₁ g₂ : ι → ℂ} {h₁ h₂ : ℝ}
    (hSlater : ∃ x₀ : ι → ℂ, Matrix.complexInhomogQuad F₁ g₁ h₁ x₀ < 0) :
    (∀ x : ι → ℂ,
      Matrix.complexInhomogQuad F₁ g₁ h₁ x ≤ 0 →
        Matrix.complexInhomogQuad F₂ g₂ h₂ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        Matrix.complexHomogQuadMatrix F₂ g₂ h₂ ≤
          lam • Matrix.complexHomogQuadMatrix F₁ g₁ h₁ := by
  simpa only [Matrix.le_iff] using Matrix.complex_sLemma_inhomog_lmi_iff hF₁ hF₂ hSlater

/-- Genuine 4-antenna counterexample on `AntennaIdx 2 2` demonstrating that the converse LMI
direction of the complex inhomogeneous $\mathcal{S}$-procedure fails when Slater strict feasibility
is omitted (`F₁ = 1, g₁ = 0, h₁ = 0` and `F₂ = 0, g₂ (0, 0) = 1/2, h₂ = 0`). -/
theorem lemma1_counterexample_without_slater :
    let F₁ : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ := 1
    let g₁ : AntennaIdx 2 2 → ℂ := 0
    let h₁ : ℝ := 0
    let F₂ : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ := 0
    let g₂ : AntennaIdx 2 2 → ℂ := fun idx ↦ if idx = (0, 0) then (1 / 2 : ℂ) else 0
    let h₂ : ℝ := 0
    F₁.IsHermitian ∧ F₂.IsHermitian ∧
      (¬ ∃ x₀ : AntennaIdx 2 2 → ℂ, Matrix.complexInhomogQuad F₁ g₁ h₁ x₀ < 0) ∧
      (∀ x : AntennaIdx 2 2 → ℂ,
        Matrix.complexInhomogQuad F₁ g₁ h₁ x ≤ 0 →
          Matrix.complexInhomogQuad F₂ g₂ h₂ x ≤ 0) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧
        Matrix.complexHomogQuadMatrix F₂ g₂ h₂ ≤
          lam • Matrix.complexHomogQuadMatrix F₁ g₁ h₁ := by
  intro F₁ g₁ h₁ F₂ g₂ h₂
  have hQ₁ : ∀ x : AntennaIdx 2 2 → ℂ,
      Matrix.complexInhomogQuad F₁ g₁ h₁ x = complexVecNormSq x := by
    intro x
    rw [Matrix.complexInhomogQuad_apply, complexVecNormSq_eq_re_dotProduct]
    simp [F₁, g₁, h₁]
  have hQ₂ : ∀ x : AntennaIdx 2 2 → ℂ,
      Matrix.complexInhomogQuad F₂ g₂ h₂ x = (x (0, 0)).re := by
    intro x
    rw [Matrix.complexInhomogQuad_apply]
    simp only [F₂, g₂, h₂, Matrix.zero_mulVec, add_zero, dotProduct, Pi.star_apply,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re, zero_add]
    rw [Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2))]
    · have h00 : (if ((0 : Fin 2), (0 : Fin 2)) = (0, 0) then (1 / 2 : ℂ) else 0) =
          (1 / 2 : ℂ) := rfl
      have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by apply Complex.ext <;> simp
      rw [h00, hstar, Complex.mul_re]
      norm_num; ring
    · intro idx _ hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, star_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨isHermitian_one, isHermitian_zero, ?_, ?_, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    rw [hQ₁] at hx₀
    linarith [complexVecNormSq_nonneg x₀]
  · intro x hx
    rw [hQ₁, complexVecNormSq_def] at hx
    rw [hQ₂]
    have h00_le : Complex.normSq (x (0, 0)) ≤ ∑ i : AntennaIdx 2 2, Complex.normSq (x i) :=
      Finset.single_le_sum (fun idx _ ↦ Complex.normSq_nonneg (x idx)) (Finset.mem_univ (0, 0))
    have hx00 : x (0, 0) = 0 :=
      Complex.normSq_eq_zero.mp (le_antisymm (le_trans h00_le hx) (Complex.normSq_nonneg _))
    simp [hx00]
  · rintro ⟨lam, hlam, hLMI⟩
    rw [Matrix.le_iff, ← Matrix.complexHomogQuadMatrix_smul, ← Matrix.complexHomogQuadMatrix_sub,
      Matrix.complexHomogQuadMatrix_posSemidef_iff] at hLMI
    let t : ℝ := 1 / (lam + 1)
    let x : AntennaIdx 2 2 → ℂ := fun idx ↦ if idx = (0, 0) then (t : ℂ) else 0
    have htest := hLMI.2 x
    rw [Matrix.complexInhomogQuad_sub, Matrix.complexInhomogQuad_smul, hQ₁, hQ₂] at htest
    have hx_norm : complexVecNormSq x = t ^ 2 := by
      rw [complexVecNormSq_def, Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2))]
      · simp [x, Complex.normSq_ofReal, sq]
      · intro idx _ hne
        have hx_idx : x idx = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
        simp [hx_idx]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hx_re : (x (0, 0)).re = t := by simp [x]
    rw [hx_norm, hx_re] at htest
    have hmul : t * (lam + 1) = 1 := by
      dsimp only [t]; field_simp [show lam + 1 ≠ 0 by linarith]
    have hscaled : t * (lam + 1) ^ 2 ≤ lam * (t * (lam + 1)) ^ 2 := by
      nlinarith [sq_nonneg (lam + 1)]
    rw [hmul] at hscaled
    nlinarith

/-! ### Diagonal Block Monotonicity and Equivalence $\mathbf{P}_2 \leftrightarrow \mathbf{P}_3$ -/

/-- Bottom-right diagonal monotonicity of homogenized Hermitian block matrices: if
`[[A, b], [bᴴ, c]] ⪰ 0` and `c ≤ d`, then `[[A, b], [bᴴ, d]] ⪰ 0` via the decomposition
`G = F + [[0, 0], [0, d - c]]`. -/
theorem prop1_block_posSemidef_mono {ι : Type*} [Finite ι]
    (A : Matrix ι ι ℂ) (b : ι → ℂ) {c d : ℝ}
    (hF : (Matrix.complexHomogQuadMatrix A b c).PosSemidef) (hcd : c ≤ d) :
    (Matrix.complexHomogQuadMatrix A b d).PosSemidef := by
  cases nonempty_fintype ι
  let H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
    Matrix.complexHomogQuadMatrix (0 : Matrix ι ι ℂ) 0 (d - c)
  have hH : H.PosSemidef := by
    rw [Matrix.complexHomogQuadMatrix_posSemidef_iff]
    refine ⟨isHermitian_zero, fun x ↦ ?_⟩
    rw [Matrix.complexInhomogQuad_apply]
    simp [sub_nonneg.mpr hcd]
  have hG : Matrix.complexHomogQuadMatrix A b d =
      Matrix.complexHomogQuadMatrix A b c + H := by
    dsimp only [H]
    rw [← Matrix.complexHomogQuadMatrix_add, add_zero, add_zero, add_sub_cancel]
  exact hG ▸ hF.add hH

private lemma mem_rescaledEllipsoid_smul_iff {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) {d : ℝ} (hd : d ≠ 0) (e : ι → ℂ) :
    ((d : ℂ) • e) ∈ rescaledEllipsoid C d ↔ e ∈ channelEllipsoid C := by
  rw [mem_rescaledEllipsoid_iff, mem_channelEllipsoid_iff, re_quad_real_smul]
  have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by simpa using h) hd_sq_pos,
    fun h ↦ by simpa using mul_le_mul_of_nonneg_left h hd_sq_pos.le⟩

private lemma forall_channelEllipsoid_iff_rescaledEllipsoid {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) {d : ℝ} (hd : d ≠ 0) (P : (ι → ℂ) → Prop) :
    (∀ e ∈ channelEllipsoid C, P (((d : ℂ) • e))) ↔
      ∀ ebar ∈ rescaledEllipsoid C d, P ebar := by
  constructor
  · intro h ebar hebar
    let e : ι → ℂ := ((d⁻¹ : ℝ) : ℂ) • ebar
    have hsmul : ((d : ℂ) • e) = ebar := by
      ext i
      dsimp only [e, Pi.smul_apply]
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hd, Complex.ofReal_one, one_mul]
    have he : e ∈ channelEllipsoid C := by
      rw [← mem_rescaledEllipsoid_smul_iff C hd e, hsmul]; exact hebar
    simpa only [hsmul] using h e he
  · intro h e he
    exact h (((d : ℂ) • e)) ((mem_rescaledEllipsoid_smul_iff C hd e).mpr he)

private lemma rescaledEllipsoid_ge_iff_lmi_generic {ι : Type*} [Fintype ι]
    {C G : Matrix ι ι ℂ} (hC : C.IsHermitian) (hG : G.IsHermitian)
    (g : ι → ℂ) (γ : ℝ) {d : ℝ} (hd : 0 < d) :
    (∀ ebar ∈ rescaledEllipsoid C d, 0 ≤ Matrix.complexInhomogQuad G g γ ebar) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        (Matrix.complexHomogQuadMatrix (lam • C + G) g (γ - lam * d ^ 2)).PosSemidef := by
  have hSlater : ∃ ebar : ι → ℂ, Matrix.complexInhomogQuad C 0 (-d ^ 2) ebar < 0 :=
    ⟨0, by rw [Matrix.complexInhomogQuad_zero]; linarith [sq_pos_of_pos hd]⟩
  have hlhs : (∀ ebar ∈ rescaledEllipsoid C d, 0 ≤ Matrix.complexInhomogQuad G g γ ebar) ↔
      ∀ ebar : ι → ℂ,
        Matrix.complexInhomogQuad C 0 (-d ^ 2) ebar ≤ 0 →
          0 ≤ Matrix.complexInhomogQuad G g γ ebar := by
    refine forall_congr' fun ebar ↦ imp_congr_left ?_
    rw [mem_rescaledEllipsoid_iff, Matrix.complexInhomogQuad_apply]; simp
  rw [hlhs, Matrix.complex_sLemma_inhomog_ge_lmi_iff hC hG hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  suffices hmat : Matrix.complexHomogQuadMatrix G g γ +
      lam • Matrix.complexHomogQuadMatrix C 0 (-d ^ 2) =
      Matrix.complexHomogQuadMatrix (lam • C + G) g (γ - lam * d ^ 2) by rw [hmat]
  rw [← Matrix.complexHomogQuadMatrix_smul, ← Matrix.complexHomogQuadMatrix_add]
  congr 1
  · exact add_comm _ _
  · simp
  · ring

private lemma rescaledEllipsoid_le_iff_lmi_generic {ι : Type*} [Fintype ι]
    {C G : Matrix ι ι ℂ} (hC : C.IsHermitian) (hG : G.IsHermitian)
    (g : ι → ℂ) (γ : ℝ) {d : ℝ} (hd : 0 < d) :
    (∀ ebar ∈ rescaledEllipsoid C d, Matrix.complexInhomogQuad G g γ ebar ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        (Matrix.complexHomogQuadMatrix (lam • C - G) (-g) (-lam * d ^ 2 - γ)).PosSemidef := by
  have hSlater : ∃ ebar : ι → ℂ, Matrix.complexInhomogQuad C 0 (-d ^ 2) ebar < 0 :=
    ⟨0, by rw [Matrix.complexInhomogQuad_zero]; linarith [sq_pos_of_pos hd]⟩
  have hlhs : (∀ ebar ∈ rescaledEllipsoid C d, Matrix.complexInhomogQuad G g γ ebar ≤ 0) ↔
      ∀ ebar : ι → ℂ,
        Matrix.complexInhomogQuad C 0 (-d ^ 2) ebar ≤ 0 →
          Matrix.complexInhomogQuad G g γ ebar ≤ 0 := by
    refine forall_congr' fun ebar ↦ imp_congr_left ?_
    rw [mem_rescaledEllipsoid_iff, Matrix.complexInhomogQuad_apply]; simp
  rw [hlhs, Matrix.complex_sLemma_inhomog_lmi_iff hC hG hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  suffices hmat : lam • Matrix.complexHomogQuadMatrix C 0 (-d ^ 2) -
      Matrix.complexHomogQuadMatrix G g γ =
      Matrix.complexHomogQuadMatrix (lam • C - G) (-g) (-lam * d ^ 2 - γ) by rw [hmat]
  rw [← Matrix.complexHomogQuadMatrix_smul, ← Matrix.complexHomogQuadMatrix_sub]
  congr 1
  · simp
  · ring

/-- Exact $\mathcal{S}$-procedure equivalence between the rescaled ground-user offloading channel
inequality on `rescaledEllipsoid (net.C_gu k) d_k` and the homogenized LMI block. -/
theorem guOffload_rescaledEllipsoid_iff_lmi {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (k : Fin K) (p_k alpha_k : ℝ) :
    (∀ ebar ∈ rescaledEllipsoid (net.C_gu k) (dist3D net.H q (net.u_gu k)),
      alpha_k * dist3D net.H q (net.u_gu k) ^ 2 ≤
        p_k * net.rho * (numAntennas Nx Ny : ℝ) +
          2 * (star ebar ⬝ᵥ (((p_k * Real.sqrt net.rho : ℝ) : ℂ) •
            upaSteeringAt net q_prev (net.u_gu k))).re +
          p_k * (star ebar ⬝ᵥ ebar).re) ↔
      ∃ lam_k : ℝ, 0 ≤ lam_k ∧
        (lmiBlockGUOffload net q_prev k lam_k p_k
          ((alpha_k + lam_k) * dist3D net.H q (net.u_gu k) ^ 2)).PosSemidef := by
  set d_k := dist3D net.H q (net.u_gu k)
  set a_k := upaSteeringAt net q_prev (net.u_gu k)
  let G : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ :=
    (p_k : ℂ) • (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
  let g : AntennaIdx Nx Ny → ℂ := (((p_k * Real.sqrt net.rho : ℝ) : ℂ) • a_k)
  let γ : ℝ := p_k * net.rho * (numAntennas Nx Ny : ℝ) - alpha_k * d_k ^ 2
  have hG_herm : G.IsHermitian := by
    have heq : G = p_k • (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) := by
      ext i j; simp [G, Complex.real_smul]
    exact heq ▸ isHermitian_real_smul p_k isHermitian_one
  have hlhs :
      (∀ ebar ∈ rescaledEllipsoid (net.C_gu k) d_k,
        alpha_k * d_k ^ 2 ≤ p_k * net.rho * (numAntennas Nx Ny : ℝ) +
          2 * (star ebar ⬝ᵥ g).re + p_k * (star ebar ⬝ᵥ ebar).re) ↔
      ∀ ebar ∈ rescaledEllipsoid (net.C_gu k) d_k, 0 ≤ Matrix.complexInhomogQuad G g γ ebar := by
    refine forall_congr' fun ebar ↦ imp_congr_right fun _ ↦ ?_
    rw [Matrix.complexInhomogQuad_apply, re_star_dotProduct_comm g ebar]
    simp only [G, γ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, rescaledEllipsoid_ge_iff_lmi_generic (hnet.C_gu_posDef k).isHermitian hG_herm g γ
    (dist3D_pos hnet.H_pos.ne' q (net.u_gu k))]
  refine exists_congr fun lam_k ↦ and_congr_right fun _ ↦ ?_
  rw [lmiBlockGUOffload_def]
  suffices hmat : Matrix.complexHomogQuadMatrix (lam_k • net.C_gu k + G) g (γ - lam_k * d_k ^ 2) =
      Matrix.complexHomogQuadMatrix
        (lam_k • net.C_gu k + (p_k : ℂ) • (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ))
        (((p_k * Real.sqrt net.rho : ℝ) : ℂ) • a_k)
        (p_k * net.rho * (numAntennas Nx Ny : ℝ) - (alpha_k + lam_k) * d_k ^ 2) by rw [hmat]
  congr 1; dsimp only [γ]; ring

/-- Exact $\mathcal{S}$-procedure equivalence between the rescaled ground-user download SINR
quadratic inequality on `rescaledEllipsoid (net.C_gu k) d_k` and the homogenized LMI block. -/
theorem guSinr_rescaledEllipsoid_iff_lmi {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (k : Fin K)
    {W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    (hW : ∀ j, (W j).IsHermitian) (hZ : Z.IsHermitian) :
    (∀ ebar ∈ rescaledEllipsoid (net.C_gu k) (dist3D net.H q (net.u_gu k)),
      net.sigma_gu_sq k * dist3D net.H q (net.u_gu k) ^ 2 +
        net.rho * (star (upaSteeringAt net q_prev (net.u_gu k)) ⬝ᵥ
          X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)).re +
        2 * (star ebar ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) •
          (X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)))).re +
        (star ebar ⬝ᵥ X_req net.Gamma_req k W Z *ᵥ ebar).re ≤ 0) ↔
      ∃ lam_ku : ℝ, 0 ≤ lam_ku ∧
        (lmiBlockGUDown net q_prev k W Z lam_ku
          ((lam_ku + net.sigma_gu_sq k) * dist3D net.H q (net.u_gu k) ^ 2)).PosSemidef := by
  set d_k := dist3D net.H q (net.u_gu k)
  set a_k := upaSteeringAt net q_prev (net.u_gu k)
  set Xreq := X_req net.Gamma_req k W Z
  let g : AntennaIdx Nx Ny → ℂ := (((Real.sqrt net.rho : ℝ) : ℂ) • (Xreq *ᵥ a_k))
  let γ : ℝ := net.sigma_gu_sq k * d_k ^ 2 + net.rho * (star a_k ⬝ᵥ Xreq *ᵥ a_k).re
  have hlhs :
      (∀ ebar ∈ rescaledEllipsoid (net.C_gu k) d_k,
        γ + 2 * (star ebar ⬝ᵥ g).re + (star ebar ⬝ᵥ Xreq *ᵥ ebar).re ≤ 0) ↔
      ∀ ebar ∈ rescaledEllipsoid (net.C_gu k) d_k, Matrix.complexInhomogQuad Xreq g γ ebar ≤ 0 := by
    refine forall_congr' fun ebar ↦ imp_congr_right fun _ ↦ ?_
    rw [Matrix.complexInhomogQuad_apply, re_star_dotProduct_comm g ebar]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, rescaledEllipsoid_le_iff_lmi_generic (hnet.C_gu_posDef k).isHermitian
    (isHermitian_X_req net.Gamma_req k hW hZ) g γ (dist3D_pos hnet.H_pos.ne' q (net.u_gu k))]
  refine exists_congr fun lam_ku ↦ and_congr_right fun _ ↦ ?_
  rw [lmiBlockGUDown_def]
  suffices hmat : Matrix.complexHomogQuadMatrix (lam_ku • net.C_gu k - Xreq) (-g)
      (-lam_ku * d_k ^ 2 - γ) =
      Matrix.complexHomogQuadMatrix (lam_ku • net.C_gu k - Xreq)
        (((-Real.sqrt net.rho : ℝ) : ℂ) • (Xreq *ᵥ a_k))
        (-((lam_ku + net.sigma_gu_sq k) * d_k ^ 2) -
          net.rho * (star a_k ⬝ᵥ Xreq *ᵥ a_k).re) by rw [hmat]
  congr 1
  · ext i; simp [g]
  · dsimp only [γ]; ring

/-- Exact $\mathcal{S}$-procedure equivalence between the rescaled eavesdropper secrecy quadratic
inequality on `rescaledEllipsoid (net.C_eve m) d_m` and the homogenized LMI block. -/
theorem eveSecrecy_rescaledEllipsoid_iff_lmi {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (m : Fin M) (k : Fin K)
    {W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    (hW : ∀ j, (W j).IsHermitian) (hZ : Z.IsHermitian) :
    (∀ ebar ∈ rescaledEllipsoid (net.C_eve m) (dist3D net.H q (net.u_eve m)),
      0 ≤ (star ebar ⬝ᵥ X_seq net.Gamma_seq k W Z *ᵥ ebar).re +
        2 * (star ebar ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) •
          (X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)))).re +
        net.sigma_eve_sq m * dist3D net.H q (net.u_eve m) ^ 2 +
        net.rho * (star (upaSteeringAt net q_prev (net.u_eve m)) ⬝ᵥ
          X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)).re) ↔
      ∃ lam_mku : ℝ, 0 ≤ lam_mku ∧
        (lmiBlockEveSecrecy net q_prev m k W Z lam_mku
          ((net.sigma_eve_sq m - lam_mku) * dist3D net.H q (net.u_eve m) ^ 2)).PosSemidef := by
  set d_m := dist3D net.H q (net.u_eve m)
  set a_m := upaSteeringAt net q_prev (net.u_eve m)
  set Xseq := X_seq net.Gamma_seq k W Z
  let g : AntennaIdx Nx Ny → ℂ := (((Real.sqrt net.rho : ℝ) : ℂ) • (Xseq *ᵥ a_m))
  let γ : ℝ := net.sigma_eve_sq m * d_m ^ 2 + net.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re
  have hlhs :
      (∀ ebar ∈ rescaledEllipsoid (net.C_eve m) d_m,
        0 ≤ (star ebar ⬝ᵥ Xseq *ᵥ ebar).re + 2 * (star ebar ⬝ᵥ g).re +
          net.sigma_eve_sq m * d_m ^ 2 + net.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re) ↔
      ∀ ebar ∈ rescaledEllipsoid (net.C_eve m) d_m,
        0 ≤ Matrix.complexInhomogQuad Xseq g γ ebar := by
    refine forall_congr' fun ebar ↦ imp_congr_right fun _ ↦ ?_
    rw [Matrix.complexInhomogQuad_apply, re_star_dotProduct_comm g ebar]
    dsimp only [γ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, rescaledEllipsoid_ge_iff_lmi_generic (hnet.C_eve_posDef m).isHermitian
    (isHermitian_X_seq net.Gamma_seq k hW hZ) g γ (dist3D_pos hnet.H_pos.ne' q (net.u_eve m))]
  refine exists_congr fun lam_mku ↦ and_congr_right fun _ ↦ ?_
  rw [lmiBlockEveSecrecy_def]
  suffices hmat : Matrix.complexHomogQuadMatrix (lam_mku • net.C_eve m + Xseq) g
      (γ - lam_mku * d_m ^ 2) =
      Matrix.complexHomogQuadMatrix (lam_mku • net.C_eve m + Xseq)
        (((Real.sqrt net.rho : ℝ) : ℂ) • (Xseq *ᵥ a_m))
        ((net.sigma_eve_sq m - lam_mku) * d_m ^ 2 +
          net.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re) by rw [hmat]
  congr 1; dsimp only [γ]; ring

/-- Exact $\mathcal{S}$-procedure equivalence between the rescaled UAV relay offloading channel
inequality on `rescaledEllipsoid net.C_a d_a` and the homogenized LMI block. -/
theorem uavOffload_rescaledEllipsoid_iff_lmi {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord)
    {W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ}
    (hW_a : W_a.IsHermitian) (alpha_a : ℝ) :
    (∀ ebar ∈ rescaledEllipsoid net.C_a (dist3D net.H q net.u_a),
      alpha_a * dist3D net.H q net.u_a ^ 2 ≤
        net.rho * (star (upaSteeringAt net q_prev net.u_a) ⬝ᵥ
          W_a *ᵥ upaSteeringAt net q_prev net.u_a).re +
        2 * (star ebar ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) •
          (W_a *ᵥ upaSteeringAt net q_prev net.u_a))).re +
        (star ebar ⬝ᵥ W_a *ᵥ ebar).re) ↔
      ∃ lam_a : ℝ, 0 ≤ lam_a ∧
        (lmiBlockUAVOffload net q_prev W_a lam_a
          ((alpha_a + lam_a) * dist3D net.H q net.u_a ^ 2)).PosSemidef := by
  set d_a := dist3D net.H q net.u_a
  set a_a := upaSteeringAt net q_prev net.u_a
  let g : AntennaIdx Nx Ny → ℂ := (((Real.sqrt net.rho : ℝ) : ℂ) • (W_a *ᵥ a_a))
  let γ : ℝ := net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re - alpha_a * d_a ^ 2
  have hlhs :
      (∀ ebar ∈ rescaledEllipsoid net.C_a d_a,
        alpha_a * d_a ^ 2 ≤ net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re +
          2 * (star ebar ⬝ᵥ g).re + (star ebar ⬝ᵥ W_a *ᵥ ebar).re) ↔
      ∀ ebar ∈ rescaledEllipsoid net.C_a d_a, 0 ≤ Matrix.complexInhomogQuad W_a g γ ebar := by
    refine forall_congr' fun ebar ↦ imp_congr_right fun _ ↦ ?_
    rw [Matrix.complexInhomogQuad_apply, re_star_dotProduct_comm g ebar]
    dsimp only [γ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, rescaledEllipsoid_ge_iff_lmi_generic hnet.C_a_posDef.isHermitian hW_a g γ
    (dist3D_pos hnet.H_pos.ne' q net.u_a)]
  refine exists_congr fun lam_a ↦ and_congr_right fun _ ↦ ?_
  rw [lmiBlockUAVOffload_def]
  suffices hmat : Matrix.complexHomogQuadMatrix (lam_a • net.C_a + W_a) g (γ - lam_a * d_a ^ 2) =
      Matrix.complexHomogQuadMatrix (lam_a • net.C_a + W_a)
        (((Real.sqrt net.rho : ℝ) : ℂ) • (W_a *ᵥ a_a))
        (net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re - (alpha_a + lam_a) * d_a ^ 2) by rw [hmat]
  congr 1; dsimp only [γ]; ring

private lemma guOffload_channelEllipsoid_iff_rescaled {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (k : Fin K) (p_k alpha_k : ℝ) :
    (∀ e_k ∈ channelEllipsoid (net.C_gu k),
      alpha_k ≤ guOffloadQuadRhs net q_prev q k p_k e_k) ↔
      ∀ ebar ∈ rescaledEllipsoid (net.C_gu k) (dist3D net.H q (net.u_gu k)),
        alpha_k * dist3D net.H q (net.u_gu k) ^ 2 ≤
          p_k * net.rho * (numAntennas Nx Ny : ℝ) +
            2 * (star ebar ⬝ᵥ (((p_k * Real.sqrt net.rho : ℝ) : ℂ) •
              upaSteeringAt net q_prev (net.u_gu k))).re +
            p_k * (star ebar ⬝ᵥ ebar).re := by
  set d_k := dist3D net.H q (net.u_gu k)
  set a_k := upaSteeringAt net q_prev (net.u_gu k)
  have hd_pos : 0 < d_k := dist3D_pos hnet.H_pos.ne' q (net.u_gu k)
  have hd_sq_pos : 0 < d_k ^ 2 := sq_pos_of_pos hd_pos
  rw [← forall_channelEllipsoid_iff_rescaledEllipsoid (net.C_gu k) hd_pos.ne']
  refine forall_congr' fun e_k ↦ imp_congr_right fun _ ↦ ?_
  have hrhs : p_k * net.rho * (numAntennas Nx Ny : ℝ) +
      2 * (star ((d_k : ℂ) • e_k) ⬝ᵥ (((p_k * Real.sqrt net.rho : ℝ) : ℂ) • a_k)).re +
      p_k * (star ((d_k : ℂ) • e_k) ⬝ᵥ ((d_k : ℂ) • e_k)).re =
      guOffloadQuadRhs net q_prev q k p_k e_k * d_k ^ 2 := by
    have hdot2 : (star ((d_k : ℂ) • e_k) ⬝ᵥ ((d_k : ℂ) • e_k)).re =
        d_k ^ 2 * (star e_k ⬝ᵥ e_k).re := by
      simpa using re_quad_real_smul (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) d_k e_k
    rw [hdot2, guOffloadQuadRhs_def, re_dotProduct_real_smul_left, re_dotProduct_real_smul_right]
    have hd_eq : d_k * (p_k * Real.sqrt net.rho) = p_k * d_k ^ 2 * (Real.sqrt net.rho / d_k) := by
      field_simp [hd_pos.ne']
    have hconst : p_k * (net.rho * (numAntennas Nx Ny : ℝ) / d_k ^ 2) * d_k ^ 2 =
        p_k * net.rho * (numAntennas Nx Ny : ℝ) := by field_simp [hd_sq_pos.ne']
    rw [hd_eq]; linarith
  rw [hrhs]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_right h hd_sq_pos.le,
    fun h ↦ le_of_mul_le_mul_right h hd_sq_pos⟩

private lemma guSinr_channelEllipsoid_iff_rescaled {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    (∀ e_k ∈ channelEllipsoid (net.C_gu k), guSinrQuadLhs net q_prev q k W Z e_k ≤ 0) ↔
      ∀ ebar ∈ rescaledEllipsoid (net.C_gu k) (dist3D net.H q (net.u_gu k)),
        net.sigma_gu_sq k * dist3D net.H q (net.u_gu k) ^ 2 +
          net.rho * (star (upaSteeringAt net q_prev (net.u_gu k)) ⬝ᵥ
            X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)).re +
          2 * (star ebar ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) •
            (X_req net.Gamma_req k W Z *ᵥ upaSteeringAt net q_prev (net.u_gu k)))).re +
          (star ebar ⬝ᵥ X_req net.Gamma_req k W Z *ᵥ ebar).re ≤ 0 := by
  have hd_pos := dist3D_pos hnet.H_pos.ne' q (net.u_gu k)
  rw [← forall_channelEllipsoid_iff_rescaledEllipsoid (net.C_gu k) hd_pos.ne']
  refine forall_congr' fun e_k ↦ imp_congr_right fun _ ↦ ?_
  rw [guSinrQuadLhs_def, re_quad_real_smul, re_dotProduct_real_smul_left,
    re_dotProduct_real_smul_right]

private lemma eveSecrecy_channelEllipsoid_iff_rescaled {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical) (q_prev q : PlaneCoord)
    (m : Fin M) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    (∀ e_m ∈ channelEllipsoid (net.C_eve m), 0 ≤ eveSecrecyQuadLhs net q_prev q m k W Z e_m) ↔
      ∀ ebar ∈ rescaledEllipsoid (net.C_eve m) (dist3D net.H q (net.u_eve m)),
        0 ≤ (star ebar ⬝ᵥ X_seq net.Gamma_seq k W Z *ᵥ ebar).re +
          2 * (star ebar ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) •
            (X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)))).re +
          net.sigma_eve_sq m * dist3D net.H q (net.u_eve m) ^ 2 +
          net.rho * (star (upaSteeringAt net q_prev (net.u_eve m)) ⬝ᵥ
            X_seq net.Gamma_seq k W Z *ᵥ upaSteeringAt net q_prev (net.u_eve m)).re := by
  have hd_pos := dist3D_pos hnet.H_pos.ne' q (net.u_eve m)
  rw [← forall_channelEllipsoid_iff_rescaledEllipsoid (net.C_eve m) hd_pos.ne']
  refine forall_congr' fun e_m ↦ imp_congr_right fun _ ↦ ?_
  rw [eveSecrecyQuadLhs_def, re_quad_real_smul, re_dotProduct_real_smul_left,
    re_dotProduct_real_smul_right]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma uavOffload_channelEllipsoid_iff_rescaled {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical) (q_prev q : PlaneCoord)
    (W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (alpha_a : ℝ) :
    (∀ e_a ∈ channelEllipsoid net.C_a, alpha_a ≤ uavOffloadQuadRhs net q_prev q W_a e_a) ↔
      ∀ ebar ∈ rescaledEllipsoid net.C_a (dist3D net.H q net.u_a),
        alpha_a * dist3D net.H q net.u_a ^ 2 ≤
          net.rho * (star (upaSteeringAt net q_prev net.u_a) ⬝ᵥ
            W_a *ᵥ upaSteeringAt net q_prev net.u_a).re +
          2 * (star ebar ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) •
            (W_a *ᵥ upaSteeringAt net q_prev net.u_a))).re +
          (star ebar ⬝ᵥ W_a *ᵥ ebar).re := by
  set d_a := dist3D net.H q net.u_a
  set a_a := upaSteeringAt net q_prev net.u_a
  have hd_pos : 0 < d_a := dist3D_pos hnet.H_pos.ne' q net.u_a
  have hd_sq_pos : 0 < d_a ^ 2 := sq_pos_of_pos hd_pos
  rw [← forall_channelEllipsoid_iff_rescaledEllipsoid net.C_a hd_pos.ne']
  refine forall_congr' fun e_a ↦ imp_congr_right fun _ ↦ ?_
  have hrhs : net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re +
      2 * (star ((d_a : ℂ) • e_a) ⬝ᵥ (((Real.sqrt net.rho : ℝ) : ℂ) • (W_a *ᵥ a_a))).re +
      (star ((d_a : ℂ) • e_a) ⬝ᵥ W_a *ᵥ ((d_a : ℂ) • e_a)).re =
      uavOffloadQuadRhs net q_prev q W_a e_a * d_a ^ 2 := by
    rw [uavOffloadQuadRhs_def, re_quad_real_smul, re_dotProduct_real_smul_left,
      re_dotProduct_real_smul_right]
    have hd_eq : d_a * Real.sqrt net.rho = d_a ^ 2 * (Real.sqrt net.rho / d_a) := by
      field_simp [hd_pos.ne']
    have hconst : (net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re / d_a ^ 2) * d_a ^ 2 =
        net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re := by field_simp [hd_sq_pos.ne']
    rw [hd_eq]; linarith
  rw [hrhs]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_right h hd_sq_pos.le,
    fun h ↦ le_of_mul_le_mul_right h hd_sq_pos⟩

/-- Every feasible schedule `L` of Problem $\mathbf{P}_3$ projects via `L.toScheduleP2` to a
feasible schedule of Problem $\mathbf{P}_2$. -/
theorem isFeasibleP2_of_isFeasibleP3 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {L : ScheduleP3 K M Nx Ny} (hL : IsFeasibleP3 net slotIdx q_prev L) :
    IsFeasibleP2 net slotIdx q_prev L.toScheduleP2 where
  slot_bounds := hL.slot_bounds
  W_a_posSemidef := hL.psd_matrices.1
  W_posSemidef := hL.psd_matrices.2.1
  Z_posSemidef := hL.psd_matrices.2.2
  f_l_bounds := hL.f_l_bounds
  f_u_sum_le := hL.f_u_sum_le
  p_bounds := hL.p_bounds
  step_dist_le := hL.step_dist_le
  rem_dist_le := hL.rem_dist_le
  nonneg_vars := hL.nonneg_vars
  time_sum_le := hL.time_sum_le
  task_split_le := hL.task_split_le
  W_a_trace_le := hL.trace_bounds.1
  down_trace_le := hL.trace_bounds.2
  alpha_dom_pos := hL.alpha_dom_pos.1
  alpha_a_dom_pos := hL.alpha_dom_pos.2
  offload_gu_rate_ge := hL.offload_gu_rate_ge
  offload_uav_rate_ge := hL.offload_uav_rate_ge
  alpha_le_quad := fun k ↦ by
    rw [guOffload_channelEllipsoid_iff_rescaled hnet q_prev L.q k (L.p k) (L.alpha k),
      guOffload_rescaledEllipsoid_iff_lmi hnet q_prev L.q k (L.p k) (L.alpha k)]
    refine ⟨L.lam k, hL.lam_nonneg.1 k, ?_⟩
    have hlmi := hL.lmi_gu_offload k
    rw [lmiBlockGUOffload_def] at hlmi ⊢
    exact prop1_block_posSemidef_mono _ _ hlmi (by linarith [hL.beta_ge k])
  alpha_a_le_quad := by
    rw [uavOffload_channelEllipsoid_iff_rescaled hnet q_prev L.q L.W_a L.alpha_a,
      uavOffload_rescaledEllipsoid_iff_lmi hnet q_prev L.q hL.psd_matrices.1.isHermitian L.alpha_a]
    refine ⟨L.lam_a, hL.lam_nonneg.2.1, ?_⟩
    have hlmi := hL.lmi_uav_offload
    rw [lmiBlockUAVOffload_def] at hlmi ⊢
    exact prop1_block_posSemidef_mono _ _ hlmi (by linarith [hL.beta_a_ge])
  sinr_gu_quad_nonpos := fun k ↦ by
    rw [guSinr_channelEllipsoid_iff_rescaled hnet q_prev L.q k L.W L.Z,
      guSinr_rescaledEllipsoid_iff_lmi hnet q_prev L.q k
        (fun j ↦ (hL.psd_matrices.2.1 j).isHermitian) hL.psd_matrices.2.2.isHermitian]
    refine ⟨L.lam_u k, hL.lam_nonneg.2.2.1 k, ?_⟩
    have hlmi := hL.lmi_gu_down k
    rw [lmiBlockGUDown_def] at hlmi ⊢
    exact prop1_block_posSemidef_mono _ _ hlmi (by linarith [hL.beta_u_ge k])
  sinr_eve_quad_nonneg := fun m k ↦ by
    rw [eveSecrecy_channelEllipsoid_iff_rescaled hnet q_prev L.q m k L.W L.Z,
      eveSecrecy_rescaledEllipsoid_iff_lmi hnet q_prev L.q m k
        (fun j ↦ (hL.psd_matrices.2.1 j).isHermitian) hL.psd_matrices.2.2.isHermitian]
    refine ⟨L.lam_eve m k, hL.lam_nonneg.2.2.2 m k, ?_⟩
    have hlmi := hL.lmi_eve_secrecy m k
    rw [lmiBlockEveSecrecy_def] at hlmi ⊢
    exact prop1_block_posSemidef_mono _ _ hlmi (by linarith [hL.beta_eve_le m k])

/-- Every feasible schedule `L` of Problem $\mathbf{P}_2$ lifts to a feasible schedule `L3` of
Problem $\mathbf{P}_3$ with `L3.toScheduleP2 = L`. -/
theorem exists_isFeasibleP3_of_isFeasibleP2 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {L : ScheduleP2 K Nx Ny} (hL : IsFeasibleP2 net slotIdx q_prev L) :
    ∃ L3 : ScheduleP3 K M Nx Ny,
      L3.toScheduleP2 = L ∧ IsFeasibleP3 net slotIdx q_prev L3 := by
  have hW_herm : ∀ j, (L.W j).IsHermitian := fun j ↦ (hL.W_posSemidef j).isHermitian
  have hZ_herm : L.Z.IsHermitian := hL.Z_posSemidef.isHermitian
  have hWa_herm : L.W_a.IsHermitian := hL.W_a_posSemidef.isHermitian
  have hex_lam : ∀ k : Fin K, ∃ lam_k : ℝ, 0 ≤ lam_k ∧
      (lmiBlockGUOffload net q_prev k lam_k (L.p k)
        ((L.alpha k + lam_k) * dist3D net.H L.q (net.u_gu k) ^ 2)).PosSemidef := fun k ↦
    (guOffload_rescaledEllipsoid_iff_lmi hnet q_prev L.q k (L.p k) (L.alpha k)).mp
      ((guOffload_channelEllipsoid_iff_rescaled hnet q_prev L.q k (L.p k) (L.alpha k)).mp
        (hL.alpha_le_quad k))
  choose lam hlam_nonneg hlam_lmi using hex_lam
  have hex_lam_a : ∃ lam_a : ℝ, 0 ≤ lam_a ∧
      (lmiBlockUAVOffload net q_prev L.W_a lam_a
        ((L.alpha_a + lam_a) * dist3D net.H L.q net.u_a ^ 2)).PosSemidef :=
    (uavOffload_rescaledEllipsoid_iff_lmi hnet q_prev L.q hWa_herm L.alpha_a).mp
      ((uavOffload_channelEllipsoid_iff_rescaled hnet q_prev L.q L.W_a L.alpha_a).mp
        hL.alpha_a_le_quad)
  obtain ⟨lam_a, hlam_a_nonneg, hlam_a_lmi⟩ := hex_lam_a
  have hex_lam_u : ∀ k : Fin K, ∃ lam_ku : ℝ, 0 ≤ lam_ku ∧
      (lmiBlockGUDown net q_prev k L.W L.Z lam_ku
        ((lam_ku + net.sigma_gu_sq k) * dist3D net.H L.q (net.u_gu k) ^ 2)).PosSemidef :=
    fun k ↦
      (guSinr_rescaledEllipsoid_iff_lmi hnet q_prev L.q k hW_herm hZ_herm).mp
        ((guSinr_channelEllipsoid_iff_rescaled hnet q_prev L.q k L.W L.Z).mp
          (hL.sinr_gu_quad_nonpos k))
  choose lam_u hlam_u_nonneg hlam_u_lmi using hex_lam_u
  have hex_lam_eve : ∀ (m : Fin M) (k : Fin K), ∃ lam_mku : ℝ, 0 ≤ lam_mku ∧
      (lmiBlockEveSecrecy net q_prev m k L.W L.Z lam_mku
        ((net.sigma_eve_sq m - lam_mku) * dist3D net.H L.q (net.u_eve m) ^ 2)).PosSemidef :=
    fun m k ↦
      (eveSecrecy_rescaledEllipsoid_iff_lmi hnet q_prev L.q m k hW_herm hZ_herm).mp
        ((eveSecrecy_channelEllipsoid_iff_rescaled hnet q_prev L.q m k L.W L.Z).mp
          (hL.sinr_eve_quad_nonneg m k))
  choose lam_eve hlam_eve_nonneg hlam_eve_lmi using fun p : Fin M × Fin K ↦ hex_lam_eve p.1 p.2
  let L3 : ScheduleP3 K M Nx Ny := {
    toScheduleP2 := L, lam := lam, lam_a := lam_a, lam_u := lam_u
    lam_eve := fun m k ↦ lam_eve (m, k)
    beta := fun k ↦ (L.alpha k + lam k) * dist3D net.H L.q (net.u_gu k) ^ 2
    beta_a := (L.alpha_a + lam_a) * dist3D net.H L.q net.u_a ^ 2
    beta_u := fun k ↦ (lam_u k + net.sigma_gu_sq k) * dist3D net.H L.q (net.u_gu k) ^ 2
    beta_eve := fun m k ↦
      (net.sigma_eve_sq m - lam_eve (m, k)) * dist3D net.H L.q (net.u_eve m) ^ 2
  }
  refine ⟨L3, rfl, ?_⟩
  exact {
    slot_bounds := hL.slot_bounds
    lam_nonneg := ⟨hlam_nonneg, hlam_a_nonneg, hlam_u_nonneg, fun m k ↦ hlam_eve_nonneg (m, k)⟩
    psd_matrices := ⟨hL.W_a_posSemidef, hL.W_posSemidef, hL.Z_posSemidef⟩
    f_l_bounds := hL.f_l_bounds
    f_u_sum_le := hL.f_u_sum_le
    p_bounds := hL.p_bounds
    step_dist_le := hL.step_dist_le
    rem_dist_le := hL.rem_dist_le
    nonneg_vars := hL.nonneg_vars
    time_sum_le := hL.time_sum_le
    task_split_le := hL.task_split_le
    trace_bounds := ⟨hL.W_a_trace_le, hL.down_trace_le⟩
    alpha_dom_pos := ⟨hL.alpha_dom_pos, hL.alpha_a_dom_pos⟩
    offload_gu_rate_ge := hL.offload_gu_rate_ge
    offload_uav_rate_ge := hL.offload_uav_rate_ge
    beta_ge := fun _ ↦ le_rfl
    beta_a_ge := le_rfl
    beta_u_ge := fun _ ↦ le_rfl
    beta_eve_le := fun _ _ ↦ le_rfl
    lmi_gu_offload := hlam_lmi
    lmi_gu_down := hlam_u_lmi
    lmi_eve_secrecy := fun m k ↦ hlam_eve_lmi (m, k)
    lmi_uav_offload := hlam_a_lmi
  }

/-- Problems $\mathbf{P}_2$ and $\mathbf{P}_3$ achieve identical sets of feasible objective values
under physical network parameters. -/
theorem image_tau1_isFeasibleP2_eq_isFeasibleP3 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (slotIdx : ℕ) (q_prev : PlaneCoord) :
    tau1 net q_prev '' {L | IsFeasibleP2 net slotIdx q_prev L} =
      (fun L : ScheduleP3 K M Nx Ny ↦ tau1 net q_prev L.toScheduleP2) ''
        {L | IsFeasibleP3 net slotIdx q_prev L} := by
  ext v
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨L3, rfl, hL3⟩ := exists_isFeasibleP3_of_isFeasibleP2 hnet hL
    exact ⟨L3, hL3, rfl⟩
  · rintro ⟨L3, hL3, rfl⟩
    exact ⟨L3.toScheduleP2, isFeasibleP2_of_isFeasibleP3 hnet hL3, rfl⟩

/-- Exact optimal-value equality between Problems $\mathbf{P}_2$ and $\mathbf{P}_3$. -/
theorem sInf_tau1_isFeasibleP2_eq_isFeasibleP3 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (slotIdx : ℕ) (q_prev : PlaneCoord) :
    sInf (tau1 net q_prev '' {L | IsFeasibleP2 net slotIdx q_prev L}) =
      sInf ((fun L : ScheduleP3 K M Nx Ny ↦ tau1 net q_prev L.toScheduleP2) ''
        {L | IsFeasibleP3 net slotIdx q_prev L}) := by
  rw [image_tau1_isFeasibleP2_eq_isFeasibleP3 hnet slotIdx q_prev]

end Papers.arxiv_2302_09547
