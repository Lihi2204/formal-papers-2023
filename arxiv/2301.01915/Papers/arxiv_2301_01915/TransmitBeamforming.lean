module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Jiang, Bin Lyu, Pengcheng Chen, Zhen
   Yang, "Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN", arXiv:2301.01915
   (v1), https://arxiv.org/abs/2301.01915. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01915.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SDP-Based Transmit Beamforming, Rank-One Tightness, and WET RIS Lifting

Formalizes Sections IV.B, IV.C, and Appendix A of Jiang, Lyu, Chen, and Yang
(`arXiv:2301.01915v1`), covering the semidefinite relaxation (SDR) of the transmit beamforming
and resource allocation subproblem (**P2** / **P2-1**), Proposition 1 on rank-one tightness
(with a sharp spectral-gap repair and an explicit unconditional counterexample), and the lifted
SDR reformulation (**P2-2**) for the WET active-RIS phase/amplitude matrix.

## Main declarations

- `perspectiveRate`, `perspectiveRate_nonneg`, `perspectiveRate_mono_energy`,
  `perspectiveRate_le_mul`, `perspectiveRate_concave`: perspective rate function
  `τ log(1 + ε e / τ)` and its joint concavity (`\eqref{pro_obj_2}`).
- `witChannelGain`, `userRate_eq_perspectiveRate`: equivalent uplink channel gain `ε_k` and
  rewriting of `R_k` in terms of `e_k = p_k τ_k`.
- `downlinkCov`, `uplinkRisGainDiag`, `trace_downlinkCov_mul_outer`, `trace_outer_self`,
  `witRisAmpPower_mul_tau_eq`, `IsFeasibleRelaxedP21`, `IsFeasibleP21`,
  `exists_beamformer_of_rank_one_posSemidef`: exact SDR reformulation **P2** ↔ rank-1 **P2-1**
  (`\eqref{E_k3}`, `\eqref{Pr_WIT2}`, `\eqref{pro_w}`–`\eqref{W_0_rankone}`).
- `RelaxedP21KKTStationary`, `rankOne_of_kkt_simple_top_eig`,
  `unconditional_rankOne_counterexample`: repaired Proposition 1 (`\label{RankOne}`, Appendix A)
  and an explicit global-maximizer counterexample to the unconditional rank-one claim.
- `liftedWetVec`, `liftedWetMat`, `wetHarvestMatrix`, `wetNoiseMatrix`, `liftedWetDiagGram`,
  `harvestedEnergy_eq_trace_lifted`, `frobNormSq_risMatWET_mul_eq_trace_diag`,
  `wetRisAmpPower_eq_trace_lifted`, `wetRisAmpPower_lifted_offDiag_counterexample`: Section IV.C
  lifting (`\textbf{P2-2}`, `\eqref{E_k4}`, and exact lifted trace formula for `\eqref{Pr_WET}`).

## Source correspondence

- `final_main.tex`: Section IV.B (`\label{EBSection}`, Eqs.
  `\eqref{pro_obj_2}`–`\eqref{W_0_rankone}`, Proposition `\ref{RankOne}`), Section IV.C
  (Eqs. `\eqref{Pr_WET3}`–`\eqref{Psi_rankone}`), and Appendix A.
-/

@[expose] public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate ComplexOrder Matrix

section Definitions

variable {M N L K : ℕ}

/-- Perspective rate function `τ log(1 + ε e / τ)` for `τ > 0`, extended by `0` at `τ ≤ 0`
(`\eqref{pro_obj_2}`). -/
noncomputable def perspectiveRate (ε τ e : ℝ) : ℝ :=
  if 0 < τ then τ * Real.log (1 + ε * e / τ) else 0

lemma perspectiveRate_def (ε τ e : ℝ) :
    perspectiveRate ε τ e = if 0 < τ then τ * Real.log (1 + ε * e / τ) else 0 := rfl

/-- Equivalent WIT channel gain `ε_k` after receive beamforming (`\eqref{pro_obj_2}`–line 231). -/
noncomputable def witChannelGain (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : ℝ :=
  ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2 /
    (vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
      vecNormSq (u.w_rx k) * sys.σ_r_sq)

lemma witChannelGain_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    witChannelGain sys u k =
      ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2 /
        (vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
          vecNormSq (u.w_rx k) * sys.σ_r_sq) := rfl

/-- Equivalent downlink channel covariance matrix `H_k = h_k h_k^H` (`\eqref{E_k3}`–line 231). -/
noncomputable def downlinkCov (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec (equivDownlink sys u k) (star (equivDownlink sys u k))

/-- Diagonal uplink user-to-RIS channel gain matrix `G_{u,k} = diag(|g_{u,k,n}|^2)`
(`\eqref{Pr_WIT2}`–line 231). -/
noncomputable def uplinkRisGainDiag (sys : WpcnChannelModel M N L K) (k : Fin K) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (‖sys.g_u k n‖ ^ 2 : ℂ))

/-- Feasible set of the semidefinite relaxation of problem **(P2-1)** (`\eqref{time}`,
`\eqref{positive_2}`, `\eqref{E_k3}`, `\eqref{Pr_WIT2}`, `\eqref{W_0}`, without rank-1). -/
def IsFeasibleRelaxedP21 (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (W_0 : Matrix (Fin M) (Fin M) ℂ) (τ : Fin K → ℝ) (e : Fin K → ℝ) : Prop :=
  W_0.PosSemidef ∧
  (W_0.trace).re ≤ sys.P_0 ∧
  0 ≤ u.τ_0 ∧
  (∀ k, 0 ≤ τ k) ∧
  u.τ_0 + ∑ k : Fin K, τ k ≤ 1 ∧
  (∀ k, 0 ≤ e k) ∧
  (∀ k, e k ≤ sys.β * u.τ_0 *
    (((downlinkCov sys u k * W_0).trace).re +
      vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) * sys.σ_v_sq)) ∧
  (∀ k, e k * (star (phiWIT u k) ⬝ᵥ (uplinkRisGainDiag sys k).mulVec (phiWIT u k)).re +
    τ k * sys.σ_v_sq * (star (phiWIT u k) ⬝ᵥ phiWIT u k).re ≤ τ k * sys.P_r)

/-- Feasible set of rank-one problem **(P2-1)** (`\eqref{pro_w}`–`\eqref{W_0_rankone}`). -/
def IsFeasibleP21 (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (W_0 : Matrix (Fin M) (Fin M) ℂ) (τ : Fin K → ℝ) (e : Fin K → ℝ) : Prop :=
  IsFeasibleRelaxedP21 sys u W_0 τ e ∧ W_0.rank = 1

/-- Objective function `∑_{k=1}^K τ_k log(1 + ε_k e_k / τ_k)` of **(P2)** and **(P2-1)**
(`\eqref{pro_obj_2}`, `\eqref{pro_w}`). -/
noncomputable def relaxedP21Objective (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (τ : Fin K → ℝ) (e : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, perspectiveRate (witChannelGain sys u k) (τ k) (e k)

/-- KKT stationarity condition `\eqref{pro_lag_a}`–`\eqref{KKTEquality}` for relaxed **(P2-1)**
with dual multipliers `ξ ≥ 0` for `Tr(W_0) ≤ P_0` and `lam_k ≥ 0` for `\eqref{E_k3}`. -/
def RelaxedP21KKTStationary (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (W_0 : Matrix (Fin M) (Fin M) ℂ) (ξ : ℝ) (lam : Fin K → ℝ) : Prop :=
  0 ≤ ξ ∧
  (∀ k, 0 ≤ lam k) ∧
  (ξ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ∑ k : Fin K, ((lam k * sys.β * u.τ_0 : ℝ) : ℂ) • downlinkCov sys u k) * W_0 = 0

/-- Lifted WET RIS vector `\tilde{\varphi}_0 = [conj(ϕ_{0,1}), …, conj(ϕ_{0,N}), 1]^T`
(line 266). -/
noncomputable def liftedWetVec (u : WpcnControl M N L K) : Fin (N + 1) → ℂ :=
  Fin.snoc (fun n ↦ star (phiWET u n)) 1

/-- Lifted rank-one WET RIS matrix `\Psi_0 = \tilde{\varphi}_0 \tilde{\varphi}_0^H`
(line 266). -/
noncomputable def liftedWetMat (u : WpcnControl M N L K) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (liftedWetVec u) (star (liftedWetVec u))

/-- Lifted channel matrix `[H_{u,k}^H H_r ; h_{d,k}^H] ∈ ℂ^{(N+1) × M}` for WET energy
harvesting. -/
noncomputable def wetLiftChannelMat (sys : WpcnChannelModel M N L K) (k : Fin K) :
    Matrix (Fin (N + 1)) (Fin M) ℂ :=
  Matrix.of fun i m ↦ Fin.lastCases (star (sys.h_d k m))
    (fun n ↦ star (sys.h_u k n) * sys.H_r n m) i

/-- Lifted WET energy harvesting matrix `V_k` (`\eqref{E_k4}`–line 276) evaluated at
`W_0 = w_0 w_0^H`. -/
noncomputable def wetHarvestMatrix (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  wetLiftChannelMat sys k * Matrix.vecMulVec u.w_0 (star u.w_0) * (wetLiftChannelMat sys k)ᴴ

/-- Lifted WET RIS thermal-noise matrix `Q_{u,k} = diag(|h_{u,k,1}|^2, …, |h_{u,k,N}|^2, 1)`
(line 266). -/
noncomputable def wetNoiseMatrix (sys : WpcnChannelModel M N L K) (k : Fin K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.snoc (fun n ↦ (‖sys.h_u k n‖ ^ 2 : ℂ)) 1)

/-- Lifted Gram matrix `\tilde{H}_r = diag(H_r H_r^H, 0)` written in `\eqref{Pr_WET3}`
(line 283). -/
noncomputable def liftedWetChannelGram (sys : WpcnChannelModel M N L K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases 0
    (fun n ↦ Fin.lastCases 0 (fun m ↦ (sys.H_r * sys.H_rᴴ) n m) j) i

/-- Repaired lifted diagonal Gram matrix `diag((H_r H_r^H)_{1,1}, …, (H_r H_r^H)_{N,N}, 0)` for
the WET active-RIS amplification power `\eqref{Pr_WET3}`. -/
noncomputable def liftedWetDiagGram (sys : WpcnChannelModel M N L K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.snoc (fun n ↦ (sys.H_r * sys.H_rᴴ) n n) 0)

end Definitions

end Papers.arxiv_2301_01915

public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate ComplexOrder Matrix

section OuterAndRankHelpers

variable {M : ℕ}

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private lemma vecNormSq_eq {n : ℕ} (x : Fin n → ℂ) :
    vecNormSq x = ∑ i : Fin n, ‖x i‖ ^ 2 := rfl

private lemma frobNormSq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := rfl

private lemma outer_trace_re (w : Fin M → ℂ) :
    ((Matrix.vecMulVec w (star w)).trace).re = vecNormSq w := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, vecNormSq_eq,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

private lemma outer_mul_outer_trace_re (a b : Fin M → ℂ) :
    ((Matrix.vecMulVec a (star a) * Matrix.vecMulVec b (star b)).trace).re =
      ‖star a ⬝ᵥ b‖ ^ 2 := by
  have htr : (Matrix.vecMulVec a (star a) * Matrix.vecMulVec b (star b)).trace =
      (star a ⬝ᵥ b) * star (star a ⬝ᵥ b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      dotProduct, star_sum, star_mul, star_star]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, mul_star_self_eq_norm_sq, Complex.ofReal_re]

private lemma posSemidef_quad_nonneg {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (x : Fin M → ℂ) :
    0 ≤ (star x ⬝ᵥ W.mulVec x).re :=
  (RCLike.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg x)).1

private lemma posSemidef_diag_re_nonneg {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (j : Fin M) : 0 ≤ (W j j).re := by
  have h := posSemidef_quad_nonneg hW (Pi.single j 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma posSemidef_col_eq_zero_of_diag_eq_zero {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) {j : Fin M} (hjj : (W j j).re = 0) (i : Fin M) : W i j = 0 := by
  by_contra hij
  have hherm : W j i = star (W i j) :=
    (congr_fun (congr_fun hW.1 j) i).symm
  have hjj0 : W j j = 0 := by
    have him : (W j j).im = 0 := by
      have hself : star (W j j) = W j j :=
        congr_fun (congr_fun hW.1 j) j
      have := congr_arg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext hjj him
  set a : ℝ := (W i i).re
  have ha : 0 ≤ a := posSemidef_diag_re_nonneg hW i
  set ε : ℝ := 1 / (a + 1)
  have hε : 0 < ε := by positivity
  set t : ℂ := ((-ε : ℝ) : ℂ) * W i j
  have hquad := posSemidef_quad_nonneg hW (Pi.single i t + Pi.single j 1)
  have hexp : (star (Pi.single i t + Pi.single j 1) ⬝ᵥ
      W.mulVec (Pi.single i t + Pi.single j 1)).re =
      ε ^ 2 * ‖W i j‖ ^ 2 * a - 2 * ε * ‖W i j‖ ^ 2 := by
    have hunit_mulVec : ∀ k : Fin M, W.mulVec (Pi.single k 1) = fun r ↦ W r k := by
      intro k; ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hunit_dot : ∀ r k : Fin M, star (Pi.single r 1) ⬝ᵥ (fun x ↦ W x k) = W r k := by
      intro r k; simp [dotProduct, Pi.single_apply]
    have hsingle_t : Pi.single i t = t • (Pi.single i 1 : Fin M → ℂ) := by
      ext r; simp [Pi.single_apply]
    have hcalc : star (Pi.single i t + Pi.single j 1) ⬝ᵥ
        W.mulVec (Pi.single i t + Pi.single j 1) =
        star t * t * W i i + star t * W i j + t * W j i + W j j := by
      rw [hsingle_t, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        hunit_mulVec, hunit_mulVec, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hunit_dot, hunit_dot, hunit_dot, hunit_dot, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [hcalc, hherm, hjj0]
    have h1 : star t * t = ((ε ^ 2 * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [t, star_mul', Complex.star_def, Complex.conj_ofReal]
      calc ((-ε : ℝ) : ℂ) * star (W i j) * (((-ε : ℝ) : ℂ) * W i j)
          = ((-ε : ℝ) : ℂ) * ((-ε : ℝ) : ℂ) * (star (W i j) * W i j) := by ring
        _ = ((ε ^ 2 * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [star_mul_self_eq_norm_sq]; push_cast; ring
    have h2 : star t * W i j = ((-ε * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [t, star_mul', Complex.star_def, Complex.conj_ofReal]
      calc ((-ε : ℝ) : ℂ) * star (W i j) * W i j
          = ((-ε : ℝ) : ℂ) * (star (W i j) * W i j) := by ring
        _ = ((-ε * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [star_mul_self_eq_norm_sq]; push_cast; ring
    have h3 : t * star (W i j) = ((-ε * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [t]
      calc ((-ε : ℝ) : ℂ) * W i j * star (W i j)
          = ((-ε : ℝ) : ℂ) * (W i j * star (W i j)) := by ring
        _ = ((-ε * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq]; push_cast; ring
    rw [h1, h2, h3, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re]
    simp only [a]
    ring
  rw [hexp] at hquad
  have hnorm_pos : 0 < ‖W i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have hstrict : ε ^ 2 * ‖W i j‖ ^ 2 * a - 2 * ε * ‖W i j‖ ^ 2 < 0 := by
    have hεa : ε * a < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
      linarith
    have h1 : ε ^ 2 * ‖W i j‖ ^ 2 * a < ε * ‖W i j‖ ^ 2 := by
      calc ε ^ 2 * ‖W i j‖ ^ 2 * a = (ε * a) * (ε * ‖W i j‖ ^ 2) := by ring
        _ < 1 * (ε * ‖W i j‖ ^ 2) := mul_lt_mul_of_pos_right hεa (mul_pos hε hnorm_pos)
        _ = ε * ‖W i j‖ ^ 2 := one_mul _
    nlinarith [mul_pos hε hnorm_pos]
  linarith

/-- Any rank-one positive semidefinite Hermitian matrix `W_0 ∈ ℂ^{M × M}` factors as
`W_0 = w_0 w_0^H` with `‖w_0‖^2 = Re(Tr(W_0))` (Section IV.B Cholesky/spectral recovery). -/
theorem exists_beamformer_of_rank_one_posSemidef {W_0 : Matrix (Fin M) (Fin M) ℂ}
    (hpsd : W_0.PosSemidef) (hrank : W_0.rank = 1) :
    ∃ w_0 : Fin M → ℂ,
      Matrix.vecMulVec w_0 (star w_0) = W_0 ∧ vecNormSq w_0 = (W_0.trace).re := by
  have hfin : Module.finrank ℂ (LinearMap.range W_0.mulVecLin) = 1 := hrank
  have hnt : Nontrivial (LinearMap.range W_0.mulVecLin) :=
    Module.finrank_pos_iff.mp (hfin ▸ Nat.zero_lt_one)
  obtain ⟨⟨y, hy⟩, hy0⟩ := exists_ne (0 : LinearMap.range W_0.mulVecLin)
  have hy_ne : y ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
  have hspan :=
    (finrank_eq_one_iff_of_ne_zero' (⟨y, hy⟩ : LinearMap.range W_0.mulVecLin) hy0).mp hfin
  have hcol_span : ∀ j : Fin M, ∃ c : ℂ, (fun i ↦ W_0 i j) = c • y := by
    intro j
    have hmem : (fun i ↦ W_0 i j) ∈ LinearMap.range W_0.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec]
    obtain ⟨c, hc⟩ := hspan ⟨fun i ↦ W_0 i j, hmem⟩
    exact ⟨c, (congr_arg Subtype.val hc).symm⟩
  choose c hc using hcol_span
  have houter : ∀ i k : Fin M, W_0 i k = y i * c k := fun i k ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun (hc k) i
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hW0 : W_0 = 0 := by
      ext i k
      rw [houter i k, hc0, Pi.zero_apply, mul_zero, Matrix.zero_apply]
    rw [hW0, Matrix.rank_zero] at hrank
    omega
  obtain ⟨j, hcj⟩ : ∃ j : Fin M, c j ≠ 0 := Function.ne_iff.mp hc_ne
  have hcolj_ne : (fun i ↦ W_0 i j) ≠ 0 := by
    rw [hc j]
    exact smul_ne_zero hcj hy_ne
  have hjj_pos : 0 < (W_0 j j).re := by
    have hnonneg := posSemidef_diag_re_nonneg hpsd j
    refine lt_of_le_of_ne hnonneg fun h0 ↦ hcolj_ne ?_
    ext i
    exact posSemidef_col_eq_zero_of_diag_eq_zero hpsd h0.symm i
  set d : ℝ := (W_0 j j).re
  have hjj_eq : W_0 j j = (d : ℂ) := by
    have him : (W_0 j j).im = 0 := by
      have hself : star (W_0 j j) = W_0 j j := by
        simpa using congr_fun (congr_fun hpsd.1 j) j
      have := congr_arg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl him
  let w_0 : Fin M → ℂ := ((1 / Real.sqrt d : ℝ) : ℂ) • (fun i ↦ W_0 i j)
  have hfac : Matrix.vecMulVec w_0 (star w_0) = W_0 := by
    ext i k
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, w_0, Pi.smul_apply, smul_eq_mul]
    have hstar : star (W_0 k j) = W_0 j k := by
      simpa using congr_fun (congr_fun hpsd.1 j) k
    have hscale : ((1 / Real.sqrt d : ℝ) : ℂ) * star ((1 / Real.sqrt d : ℝ) : ℂ) =
        ((1 / d : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [one_div_mul_one_div, Real.mul_self_sqrt hjj_pos.le]
    have hprod : W_0 i j * W_0 j k = W_0 j j * W_0 i k := by
      rw [houter i j, houter j k, houter j j, houter i k]
      ring
    calc ((1 / Real.sqrt d : ℝ) : ℂ) * W_0 i j *
          star (((1 / Real.sqrt d : ℝ) : ℂ) * W_0 k j)
        = (((1 / Real.sqrt d : ℝ) : ℂ) * star ((1 / Real.sqrt d : ℝ) : ℂ)) *
            (W_0 i j * star (W_0 k j)) := by rw [star_mul']; ring
      _ = ((1 / d : ℝ) : ℂ) * (W_0 j j * W_0 i k) := by rw [hscale, hstar, hprod]
      _ = W_0 i k := by
          rw [hjj_eq, ← mul_assoc]
          norm_cast
          rw [one_div_mul_cancel hjj_pos.ne', Complex.ofReal_one, one_mul]
  refine ⟨w_0, hfac, ?_⟩
  rw [← outer_trace_re w_0, hfac]

end OuterAndRankHelpers

section PerspectiveAndSdr

variable {M N L K : ℕ}

/-- Nonnegativity of the perspective rate function for `ε ≥ 0`, `τ ≥ 0`, `e ≥ 0`. -/
lemma perspectiveRate_nonneg {ε τ e : ℝ} (hε : 0 ≤ ε) (he : 0 ≤ e) :
    0 ≤ perspectiveRate ε τ e := by
  rw [perspectiveRate_def]
  split_ifs with hτ
  · exact mul_nonneg hτ.le (Real.log_nonneg (by linarith [div_nonneg (mul_nonneg hε he) hτ.le]))
  · exact le_rfl

/-- Monotonicity of the perspective rate function in energy `e ≥ 0` for `ε ≥ 0`. -/
lemma perspectiveRate_mono_energy {ε τ e₁ e₂ : ℝ} (hε : 0 ≤ ε) (he₁ : 0 ≤ e₁) (he : e₁ ≤ e₂) :
    perspectiveRate ε τ e₁ ≤ perspectiveRate ε τ e₂ := by
  rw [perspectiveRate_def, perspectiveRate_def]
  split_ifs with hτ
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hτ.le
    gcongr
  · exact le_rfl

/-- Linear upper bound `τ log(1 + ε e / τ) ≤ ε e` via `log(1 + x) ≤ x`
(`Real.log_le_sub_one_of_pos`). -/
lemma perspectiveRate_le_mul {ε τ e : ℝ} (hε : 0 ≤ ε) (he : 0 ≤ e) :
    perspectiveRate ε τ e ≤ ε * e := by
  rw [perspectiveRate_def]
  split_ifs with hτ
  · have hlog : Real.log (1 + ε * e / τ) ≤ ε * e / τ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ε * e / τ by positivity)]
    calc τ * Real.log (1 + ε * e / τ) ≤ τ * (ε * e / τ) :=
          mul_le_mul_of_nonneg_left hlog hτ.le
      _ = ε * e := mul_div_cancel₀ _ hτ.ne'
  · exact mul_nonneg hε he

/-- Joint concavity of `(τ, e) ↦ τ log(1 + ε e / τ)` on `τ > 0, e ≥ 0` for `ε ≥ 0`
(`\eqref{pro_obj_2}`). -/
theorem perspectiveRate_concave {ε θ τ₁ τ₂ e₁ e₂ : ℝ}
    (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    (1 - θ) * perspectiveRate ε τ₁ e₁ + θ * perspectiveRate ε τ₂ e₂ ≤
      perspectiveRate ε ((1 - θ) * τ₁ + θ * τ₂) ((1 - θ) * e₁ + θ * e₂) := by
  set τ : ℝ := (1 - θ) * τ₁ + θ * τ₂
  set e : ℝ := (1 - θ) * e₁ + θ * e₂
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hτ : 0 < τ := by
    rcases eq_or_lt_of_le hθ0 with rfl | hθpos
    · simp [τ, hτ₁]
    · have : 0 ≤ (1 - θ) * τ₁ := mul_nonneg h1θ hτ₁.le
      have : 0 < θ * τ₂ := mul_pos hθpos hτ₂
      linarith
  have he : 0 ≤ e := add_nonneg (mul_nonneg h1θ he₁) (mul_nonneg hθ0 he₂)
  simp only [perspectiveRate_def, hτ₁, hτ₂, hτ, ↓reduceIte]
  set x₁ : ℝ := 1 + ε * e₁ / τ₁
  set x₂ : ℝ := 1 + ε * e₂ / τ₂
  set x : ℝ := 1 + ε * e / τ
  have hx₁ : 0 < x₁ := by positivity
  have hx₂ : 0 < x₂ := by positivity
  have hx : 0 < x := by positivity
  have hlog₁ : Real.log x₁ - Real.log x ≤ x₁ / x - 1 := by
    rw [← Real.log_div hx₁.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx₁ hx)
  have hlog₂ : Real.log x₂ - Real.log x ≤ x₂ / x - 1 := by
    rw [← Real.log_div hx₂.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx₂ hx)
  have hw₁ : 0 ≤ (1 - θ) * τ₁ := mul_nonneg h1θ hτ₁.le
  have hw₂ : 0 ≤ θ * τ₂ := mul_nonneg hθ0 hτ₂.le
  have hcomb : (1 - θ) * τ₁ * (Real.log x₁ - Real.log x) +
      θ * τ₂ * (Real.log x₂ - Real.log x) ≤
      (1 - θ) * τ₁ * (x₁ / x - 1) + θ * τ₂ * (x₂ / x - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hlog₁ hw₁) (mul_le_mul_of_nonneg_left hlog₂ hw₂)
  have htx₁ : τ₁ * x₁ = τ₁ + ε * e₁ := by
    simp only [x₁]
    field_simp [hτ₁.ne']
  have htx₂ : τ₂ * x₂ = τ₂ + ε * e₂ := by
    simp only [x₂]
    field_simp [hτ₂.ne']
  have htx : τ * x = τ + ε * e := by
    simp only [x]
    field_simp [hτ.ne']
  have hrhs : (1 - θ) * τ₁ * (x₁ / x - 1) + θ * τ₂ * (x₂ / x - 1) = 0 := by
    have hnum : (1 - θ) * τ₁ * x₁ + θ * τ₂ * x₂ = τ * x := by
      calc (1 - θ) * τ₁ * x₁ + θ * τ₂ * x₂
          = (1 - θ) * (τ₁ * x₁) + θ * (τ₂ * x₂) := by ring
        _ = (1 - θ) * (τ₁ + ε * e₁) + θ * (τ₂ + ε * e₂) := by rw [htx₁, htx₂]
        _ = ((1 - θ) * τ₁ + θ * τ₂) + ε * ((1 - θ) * e₁ + θ * e₂) := by ring
        _ = τ * x := htx.symm
    calc (1 - θ) * τ₁ * (x₁ / x - 1) + θ * τ₂ * (x₂ / x - 1)
        = ((1 - θ) * τ₁ * x₁ + θ * τ₂ * x₂) / x - ((1 - θ) * τ₁ + θ * τ₂) := by ring
      _ = (τ * x) / x - τ := by rw [hnum]
      _ = 0 := by rw [mul_div_cancel_right₀ _ hx.ne', sub_self]
  linarith [show (1 - θ) * (τ₁ * Real.log x₁) + θ * (τ₂ * Real.log x₂) - τ * Real.log x =
      (1 - θ) * τ₁ * (Real.log x₁ - Real.log x) + θ * τ₂ * (Real.log x₂ - Real.log x) by
    dsimp [τ]; ring]

/-- Rewriting user `k`'s achievable rate `R_k` via `perspectiveRate` and `e_k = p_k τ_k`
(`\eqref{pro_obj_2}`). -/
theorem userRate_eq_perspectiveRate (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    {k : Fin K} (hτ : 0 < u.τ k) {e_k : ℝ} (he : e_k = u.p k * u.τ k) :
    userRate sys u k = perspectiveRate (witChannelGain sys u k) (u.τ k) e_k := by
  rw [userRate_def, perspectiveRate_def]
  simp only [hτ, ↓reduceIte]
  rw [he, witChannelGain_def, snr_def]
  congr 3
  have hτ_ne : u.τ k ≠ 0 := hτ.ne'
  field_simp [hτ_ne]

/-- Trace identity `Re(Tr(H_k w_0 w_0^H)) = |h_k^H w_0|^2` (`\eqref{E_k3}`). -/
theorem trace_downlinkCov_mul_outer (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) (w_0 : Fin M → ℂ) :
    ((downlinkCov sys u k * Matrix.vecMulVec w_0 (star w_0)).trace).re =
      ‖star (equivDownlink sys u k) ⬝ᵥ w_0‖ ^ 2 :=
  outer_mul_outer_trace_re (equivDownlink sys u k) w_0

/-- Trace identity `Re(Tr(w_0 w_0^H)) = ‖w_0‖^2` (`\eqref{W_0}`). -/
theorem trace_outer_self (w_0 : Fin M → ℂ) :
    ((Matrix.vecMulVec w_0 (star w_0)).trace).re = vecNormSq w_0 :=
  outer_trace_re w_0

/-- Quadratic reformulation of the WIT RIS amplification power constraint `\eqref{Pr_WIT2}`
under `e_k = p_k τ_k`. -/
theorem witRisAmpPower_mul_tau_eq (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    {k : Fin K} {τ_k e_k : ℝ} (he : e_k = u.p k * τ_k) :
    τ_k * witRisAmpPower sys u k =
      e_k * (star (phiWIT u k) ⬝ᵥ (uplinkRisGainDiag sys k).mulVec (phiWIT u k)).re +
        τ_k * sys.σ_v_sq * (star (phiWIT u k) ⬝ᵥ phiWIT u k).re := by
  rw [witRisAmpPower_def]
  have h1 : vecNormSq ((risMatWIT u k).mulVec (sys.g_u k)) =
      (star (phiWIT u k) ⬝ᵥ (uplinkRisGainDiag sys k).mulVec (phiWIT u k)).re := by
    simp only [vecNormSq_eq, risMatWIT_def, Matrix.mulVec_diagonal, norm_mul, mul_pow,
      uplinkRisGainDiag, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmul : star (phiWIT u k n) * ((‖sys.g_u k n‖ ^ 2 : ℂ) * phiWIT u k n) =
        ((‖phiWIT u k n‖ ^ 2 * ‖sys.g_u k n‖ ^ 2 : ℝ) : ℂ) := by
      have hpp : star (phiWIT u k n) * phiWIT u k n = ((‖phiWIT u k n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      calc star (phiWIT u k n) * ((‖sys.g_u k n‖ ^ 2 : ℂ) * phiWIT u k n)
          = (star (phiWIT u k n) * phiWIT u k n) * (‖sys.g_u k n‖ ^ 2 : ℂ) := by ring
        _ = ((‖phiWIT u k n‖ ^ 2 * ‖sys.g_u k n‖ ^ 2 : ℝ) : ℂ) := by rw [hpp]; push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have h2 : frobNormSq (risMatWIT u k * (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (star (phiWIT u k) ⬝ᵥ phiWIT u k).re := by
    rw [Matrix.mul_one]
    simp only [frobNormSq_eq, risMatWIT_def, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_eq_single n]
    · have hpp : star (phiWIT u k n) * phiWIT u k n = ((‖phiWIT u k n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [Matrix.diagonal_apply_eq, hpp, Complex.ofReal_re]
    · intro m _ hm
      rw [Matrix.diagonal_apply_ne _ hm.symm, norm_zero, sq, mul_zero]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  rw [h1, h2, he]
  ring

end PerspectiveAndSdr

section PropositionOne

/-- Repaired Proposition 1 (`\label{RankOne}`, Appendix A): if a nonzero matrix `W_0` satisfies
the KKT stationarity equation `\eqref{KKTEquality}` and the dual slack matrix
`A = ξ I_M - ∑_k λ_k β τ_0 H_k` has rank at least `M - 1` (simple top eigenvalue), then
`rank(W_0) = 1`. -/
theorem rankOne_of_kkt_simple_top_eig {M N L K : ℕ}
    (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    {W_0 : Matrix (Fin M) (Fin M) ℂ} {ξ : ℝ} {lam : Fin K → ℝ}
    (hkkt : RelaxedP21KKTStationary sys u W_0 ξ lam)
    (hW0 : W_0 ≠ 0)
    (hrankA : M - 1 ≤ (ξ • (1 : Matrix (Fin M) (Fin M) ℂ) -
      ∑ k : Fin K, ((lam k * sys.β * u.τ_0 : ℝ) : ℂ) • downlinkCov sys u k).rank) :
    W_0.rank = 1 := by
  set A : Matrix (Fin M) (Fin M) ℂ :=
    ξ • (1 : Matrix (Fin M) (Fin M) ℂ) -
      ∑ k : Fin K, ((lam k * sys.β * u.τ_0 : ℝ) : ℂ) • downlinkCov sys u k
  have hAW : A * W_0 = 0 := hkkt.2.2
  have hmul_le : A.rank + W_0.rank ≤ M := by
    have h := Matrix.rank_mul_ge A W_0
    rw [hAW, Matrix.rank_zero, Fintype.card_fin] at h
    omega
  have hM : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    exact hW0 (Subsingleton.elim _ _)
  have hW_le : W_0.rank ≤ 1 := by omega
  have hW_ne : W_0.rank ≠ 0 := by
    intro hr0
    have hbot : LinearMap.range W_0.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hW0
    ext i j
    have hcol : W_0.mulVec (Pi.single j 1) = 0 := by
      have hmem : W_0.mulVec (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin M → ℂ)) :=
        hbot ▸ ⟨Pi.single j 1, rfl⟩
      simpa using hmem
    simpa [Matrix.mulVec, Pi.single_apply] using congr_fun hcol i
  omega

private lemma counterexample_poly_le (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hxy : x ^ 2 + y ^ 2 = a * b) :
    (1 + a) * (1 + b) * (1 + (a + b + 2 * x)) * (1 + (a + b - 2 * x)) *
      (1 + (a + b + 2 * y)) * (1 + (a + b - 2 * y)) ≤ 32 := by
  set s : ℝ := a + b
  set p : ℝ := a * b
  have hp0 : 0 ≤ p := mul_nonneg ha hb
  have hp1 : p ≤ 1 := by nlinarith
  have h1 : 1 + s + p ≤ 2 + p := by linarith
  have h2 : 0 ≤ (1 + s) ^ 2 - 2 * p := by nlinarith [sq_nonneg (a - b)]
  have h3 : (1 + s) ^ 2 - 2 * p ≤ 4 - 2 * p := by nlinarith
  have h4 : ((1 + s) ^ 2 - 2 * p) ^ 2 ≤ (4 - 2 * p) ^ 2 := by nlinarith
  have h23 : ((1 + s) ^ 2 - 4 * x ^ 2) * ((1 + s) ^ 2 - 4 * y ^ 2) ≤
      ((1 + s) ^ 2 - 2 * p) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have hpoly : (2 + p) * (4 - 2 * p) ^ 2 ≤ 32 := by
    have : 0 ≤ p * (4 - p ^ 2) := mul_nonneg hp0 (by nlinarith)
    nlinarith [sq_nonneg p]
  calc (1 + a) * (1 + b) * (1 + (a + b + 2 * x)) * (1 + (a + b - 2 * x)) *
        (1 + (a + b + 2 * y)) * (1 + (a + b - 2 * y))
      = (1 + s + p) * (((1 + s) ^ 2 - 4 * x ^ 2) * ((1 + s) ^ 2 - 4 * y ^ 2)) := by
          dsimp [s, p]; ring
    _ ≤ (1 + s + p) * ((1 + s) ^ 2 - 2 * p) ^ 2 :=
          mul_le_mul_of_nonneg_left h23 (by linarith)
    _ ≤ (2 + p) * (4 - 2 * p) ^ 2 :=
          mul_le_mul h1 h4 (sq_nonneg _) (by linarith)
    _ ≤ 32 := hpoly

private lemma counterexample_six_channel_bound (w : Fin 2 → ℂ) (hw : vecNormSq w ≤ 1) :
    ∑ k : Fin 6, Real.log (1 + ‖star ((![![1, 0], ![0, 1], ![1, 1], ![1, -1],
      ![1, Complex.I], ![1, -Complex.I]] : Fin 6 → Fin 2 → ℂ) k) ⬝ᵥ w‖ ^ 2) ≤ Real.log 32 := by
  let hd : Fin 6 → Fin 2 → ℂ :=
    ![![1, 0], ![0, 1], ![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I]]
  set a : ℝ := ‖w 0‖ ^ 2
  set b : ℝ := ‖w 1‖ ^ 2
  set x : ℝ := (w 0 * star (w 1)).re
  set y : ℝ := (w 0 * star (w 1)).im
  have ha0 : 0 ≤ a := sq_nonneg _
  have hb0 : 0 ≤ b := sq_nonneg _
  have hab : a + b ≤ 1 := by simpa [a, b, vecNormSq_eq, Fin.sum_univ_two] using hw
  have hxy : x ^ 2 + y ^ 2 = a * b := by
    have h1 : ‖w 0 * star (w 1)‖ ^ 2 = a * b := by rw [norm_mul, norm_star, mul_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    linarith
  have hy_eq : y = (w 0).im * (w 1).re - (w 0).re * (w 1).im := by simp [y]; ring
  have hg0 : ‖star (hd 0) ⬝ᵥ w‖ ^ 2 = a := by simp [hd, dotProduct, Fin.sum_univ_two, a]
  have hg1 : ‖star (hd 1) ⬝ᵥ w‖ ^ 2 = b := by simp [hd, dotProduct, Fin.sum_univ_two, b]
  have hg2 : ‖star (hd 2) ⬝ᵥ w‖ ^ 2 = a + b + 2 * x := by
    have hdot : star (hd 2) ⬝ᵥ w = w 0 + w 1 := by simp [hd, dotProduct, Fin.sum_univ_two]
    rw [hdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp [Complex.normSq_eq_norm_sq, a, b, x]
  have hg3 : ‖star (hd 3) ⬝ᵥ w‖ ^ 2 = a + b - 2 * x := by
    have hdot : star (hd 3) ⬝ᵥ w = w 0 - w 1 := by
      simp [hd, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    rw [hdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq, a, b, x]
  have hg4 : ‖star (hd 4) ⬝ᵥ w‖ ^ 2 = a + b - 2 * y := by
    have hdot : star (hd 4) ⬝ᵥ w = w 0 - Complex.I * w 1 := by
      simp [hd, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    rw [hdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq, a, b, hy_eq]
  have hg5 : ‖star (hd 5) ⬝ᵥ w‖ ^ 2 = a + b + 2 * y := by
    have hdot : star (hd 5) ⬝ᵥ w = w 0 + Complex.I * w 1 := by
      simp [hd, dotProduct, Fin.sum_univ_two]
    rw [hdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp [Complex.normSq_eq_norm_sq, a, b, hy_eq]
  rw [Fin.sum_univ_six]
  change Real.log (1 + ‖star (hd 0) ⬝ᵥ w‖ ^ 2) + Real.log (1 + ‖star (hd 1) ⬝ᵥ w‖ ^ 2) +
      Real.log (1 + ‖star (hd 2) ⬝ᵥ w‖ ^ 2) + Real.log (1 + ‖star (hd 3) ⬝ᵥ w‖ ^ 2) +
      Real.log (1 + ‖star (hd 4) ⬝ᵥ w‖ ^ 2) + Real.log (1 + ‖star (hd 5) ⬝ᵥ w‖ ^ 2) ≤
    Real.log 32
  rw [hg0, hg1, hg2, hg3, hg4, hg5]
  have hf0 : 0 < 1 + a := by linarith
  have hf1 : 0 < 1 + b := by linarith
  have h4x : 4 * x ^ 2 ≤ (a + b) ^ 2 :=
    by nlinarith [sq_nonneg (a - b), sq_nonneg y]
  have h4y : 4 * y ^ 2 ≤ (a + b) ^ 2 :=
    by nlinarith [sq_nonneg (a - b), sq_nonneg x]
  have hf2 : 0 < 1 + (a + b + 2 * x) := by nlinarith [sq_nonneg (a + b + 2 * x)]
  have hf3 : 0 < 1 + (a + b - 2 * x) := by nlinarith [sq_nonneg (a + b - 2 * x)]
  have hf4 : 0 < 1 + (a + b - 2 * y) := by nlinarith [sq_nonneg (a + b - 2 * y)]
  have hf5 : 0 < 1 + (a + b + 2 * y) := by nlinarith [sq_nonneg (a + b + 2 * y)]
  rw [← Real.log_mul hf0.ne' hf1.ne',
    ← Real.log_mul (mul_pos hf0 hf1).ne' hf2.ne',
    ← Real.log_mul (mul_pos (mul_pos hf0 hf1) hf2).ne' hf3.ne',
    ← Real.log_mul (mul_pos (mul_pos (mul_pos hf0 hf1) hf2) hf3).ne' hf4.ne',
    ← Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos hf0 hf1) hf2) hf3) hf4).ne' hf5.ne']
  have hmul_comm :
      (1 + a) * (1 + b) * (1 + (a + b + 2 * x)) * (1 + (a + b - 2 * x)) *
        (1 + (a + b - 2 * y)) * (1 + (a + b + 2 * y)) =
      (1 + a) * (1 + b) * (1 + (a + b + 2 * x)) * (1 + (a + b - 2 * x)) *
        (1 + (a + b + 2 * y)) * (1 + (a + b - 2 * y)) := by ring
  rw [hmul_comm]
  exact Real.log_le_log (by positivity) (counterexample_poly_le a b x y ha0 hb0 hab hxy)

/-- Unconditional Proposition 1 counterexample: on a symmetric `M = 2, N = 1, L = 1, K = 6`
channel model (`h_d` spanning the three mutually unbiased bases of `ℂ^2`, `P_0 = 1`, `β = 1`,
`τ_0 = 1/7`, `τ_k = 1/7`, `P_r = 10`, `σ_v^2 = 0`, `σ_r^2 = 1`), the isotropic rank-2 matrix
`W_0^* = (1/2) I_2` is feasible for relaxed **(P2-1)**, achieves strictly higher objective
`(1/7) log 36` than every rank-`≤ 1` feasible matrix (`≤ (1/7) log 32`), and has
`rank(W_0^*) = 2`. -/
theorem unconditional_rankOne_counterexample :
    ∃ (sys : WpcnChannelModel 2 1 1 6) (u : WpcnControl 2 1 1 6)
      (W_star : Matrix (Fin 2) (Fin 2) ℂ) (e_star : Fin 6 → ℝ),
      let τ_star : Fin 6 → ℝ := fun _ ↦ 1 / 7
      IsFeasibleRelaxedP21 sys u W_star τ_star e_star ∧
      W_star.rank = 2 ∧
      (∀ (W : Matrix (Fin 2) (Fin 2) ℂ) (e : Fin 6 → ℝ),
        IsFeasibleRelaxedP21 sys u W τ_star e → W.rank ≤ 1 →
        relaxedP21Objective sys u τ_star e < relaxedP21Objective sys u τ_star e_star) := by
  let hd : Fin 6 → Fin 2 → ℂ :=
    ![![1, 0], ![0, 1], ![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I]]
  let sys : WpcnChannelModel 2 1 1 6 := {
    H_r := 0, h_u := fun _ _ ↦ 0, h_d := hd, g_u := fun _ _ ↦ 0, G_r := 0, g_d := fun _ _ ↦ 1
    P_0 := 1, P_r := 10, β := 1, σ_v_sq := 0, σ_r_sq := 1, a_max := fun _ ↦ 1
    hP_0 := by norm_num, hP_r := by norm_num, hβ_pos := by norm_num, hβ_le_one := by norm_num
    hσ_v := by norm_num, hσ_r := by norm_num, ha_max := fun _ ↦ by norm_num
  }
  let u : WpcnControl 2 1 1 6 := {
    τ_0 := 1 / 7, τ := fun _ ↦ 1 / 7, w_0 := 0, a_0 := fun _ ↦ 0, θ_0 := fun _ ↦ 0
    a_wit := fun _ _ ↦ 0, θ_wit := fun _ _ ↦ 0, p := fun _ ↦ 0, w_rx := fun _ _ ↦ 1
  }
  let W_star : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let τ_star : Fin 6 → ℝ := fun _ ↦ 1 / 7
  let e_star : Fin 6 → ℝ := ![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7]
  have hgain : ∀ k : Fin 6, witChannelGain sys u k = 1 := by
    intro k
    simp [sys, u, witChannelGain_def, equivUplink_def, vecNormSq_eq, dotProduct]
  have heq_down : ∀ k : Fin 6, equivDownlink sys u k = hd k := by
    intro k; ext m; simp [sys, equivDownlink_apply]
  have hcov_star : ∀ k : Fin 6,
      ((downlinkCov sys u k * W_star).trace).re = (1 / 2 : ℝ) * vecNormSq (hd k) := by
    intro k
    have h1 : downlinkCov sys u k * W_star = ((1 / 2 : ℝ) : ℂ) • downlinkCov sys u k := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W_star, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [h1, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    simp only [downlinkCov, heq_down, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
      Pi.star_apply, vecNormSq_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
  have hpos7 : (0 : ℝ) < 1 / 7 := by norm_num
  have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
    rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩
  refine ⟨sys, u, W_star, e_star, ?_, ?_, ?_⟩
  · refine ⟨Matrix.PosSemidef.one.smul hhalf, ?_,
      by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
    · simp [W_star, sys, Matrix.trace]
    · simp [u]; norm_num
    · intro k; fin_cases k <;> simp [e_star]
    · intro k
      rw [hcov_star k]
      fin_cases k <;> simp [sys, u, e_star, hd, vecNormSq_eq, Fin.sum_univ_two]
      all_goals norm_num
    · intro k; simp [sys, u, phiWIT_def, dotProduct]
  · have hunit : IsUnit W_star := by
      refine ⟨⟨W_star, (2 : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
        · ext i j; fin_cases i <;> fin_cases j <;> simp [W_star]
    simpa using Matrix.rank_of_isUnit W_star hunit
  · intro W e hfeas hrank1
    rcases hfeas with ⟨hpsd, htrW, _, _, _, he0, heE, _⟩
    have hex_w : ∃ w : Fin 2 → ℂ,
        Matrix.vecMulVec w (star w) = W ∧ vecNormSq w ≤ 1 := by
      by_cases hr0 : W.rank = 0
      · have hW0 : W = 0 := by
          have hbot : LinearMap.range W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
          ext i j
          have hcol : W.mulVec (Pi.single j 1) = 0 := by
            have hmem : W.mulVec (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
              hbot ▸ ⟨Pi.single j 1, rfl⟩
            simpa using hmem
          simpa [Matrix.mulVec, Pi.single_apply] using congr_fun hcol i
        refine ⟨0, ?_, by simp⟩
        ext i j; simp [hW0]
      · have hr1 : W.rank = 1 := by omega
        obtain ⟨w, hw1, hw2⟩ := exists_beamformer_of_rank_one_posSemidef hpsd hr1
        exact ⟨w, hw1, hw2 ▸ htrW⟩
    obtain ⟨w, rfl, hwnorm⟩ := hex_w
    have htr_k : ∀ k : Fin 6,
        ((downlinkCov sys u k * Matrix.vecMulVec w (star w)).trace).re =
          ‖star (hd k) ⬝ᵥ w‖ ^ 2 := by
      intro k; rw [trace_downlinkCov_mul_outer, heq_down]
    have hobj_le : relaxedP21Objective sys u τ_star e ≤
        ∑ k : Fin 6, (1 / 7 : ℝ) * Real.log (1 + ‖star (hd k) ⬝ᵥ w‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hgain k]
      have hek : e k ≤ (1 / 7 : ℝ) * ‖star (hd k) ⬝ᵥ w‖ ^ 2 := by
        have h := heE k; rw [htr_k k] at h; simpa [sys, u] using h
      calc perspectiveRate 1 (τ_star k) (e k)
          ≤ perspectiveRate 1 (τ_star k) ((1 / 7 : ℝ) * ‖star (hd k) ⬝ᵥ w‖ ^ 2) :=
            perspectiveRate_mono_energy zero_le_one (he0 k) hek
        _ = (1 / 7 : ℝ) * Real.log (1 + ‖star (hd k) ⬝ᵥ w‖ ^ 2) := by
            simp only [perspectiveRate_def, τ_star, hpos7, ↓reduceIte]
            congr 2; ring
    have hstar_val : relaxedP21Objective sys u τ_star e_star = (1 / 7 : ℝ) * Real.log 36 := by
      rw [relaxedP21Objective, Fin.sum_univ_six]
      simp only [hgain, perspectiveRate_def, τ_star, hpos7, ↓reduceIte, e_star]
      have he0' :
          (![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7] : Fin 6 → ℝ) 0 = 1 / 14 := rfl
      have he1' :
          (![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7] : Fin 6 → ℝ) 1 = 1 / 14 := rfl
      have he2' :
          (![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7] : Fin 6 → ℝ) 2 = 1 / 7 := rfl
      have he3' :
          (![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7] : Fin 6 → ℝ) 3 = 1 / 7 := rfl
      have he4' :
          (![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7] : Fin 6 → ℝ) 4 = 1 / 7 := rfl
      have he5' :
          (![(1 / 14 : ℝ), 1 / 14, 1 / 7, 1 / 7, 1 / 7, 1 / 7] : Fin 6 → ℝ) 5 = 1 / 7 := rfl
      rw [he0', he1', he2', he3', he4', he5']
      have h1 : 1 + 1 * (1 / 14 : ℝ) / (1 / 7) = 3 / 2 := by norm_num
      have h2 : 1 + 1 * (1 / 7 : ℝ) / (1 / 7) = 2 := by norm_num
      rw [h1, h2]
      have hsum36 : Real.log (3 / 2) + Real.log (3 / 2) + Real.log 2 + Real.log 2 +
          Real.log 2 + Real.log 2 = Real.log 36 := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hupper : relaxedP21Objective sys u τ_star e ≤ (1 / 7 : ℝ) * Real.log 32 := by
      calc relaxedP21Objective sys u τ_star e
          ≤ ∑ k : Fin 6, (1 / 7 : ℝ) * Real.log (1 + ‖star (hd k) ⬝ᵥ w‖ ^ 2) := hobj_le
        _ = (1 / 7 : ℝ) * ∑ k : Fin 6, Real.log (1 + ‖star (hd k) ⬝ᵥ w‖ ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / 7 : ℝ) * Real.log 32 :=
            mul_le_mul_of_nonneg_left (counterexample_six_channel_bound w hwnorm) (by norm_num)
    have hlt : Real.log 32 < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

end PropositionOne

section WetLifting

variable {M N L K : ℕ}

/-- Lifted trace reformulation `\eqref{E_k4}` of harvested DC energy `E_k` in terms of
`\Psi_0 = \tilde{\varphi}_0 \tilde{\varphi}_0^H`, `V_k`, and `Q_{u,k}`. -/
theorem harvestedEnergy_eq_trace_lifted (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) :
    harvestedEnergy sys u k =
      sys.β * u.τ_0 *
        (((wetHarvestMatrix sys u k + (sys.σ_v_sq : ℂ) • wetNoiseMatrix sys k) *
          liftedWetMat u).trace).re - sys.β * u.τ_0 * sys.σ_v_sq := by
  let v : Fin (N + 1) → ℂ := (wetLiftChannelMat sys k).mulVec u.w_0
  have hV_outer : wetHarvestMatrix sys u k = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [wetHarvestMatrix, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, v, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
      star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
    ring
  have hv_dot : star v ⬝ᵥ liftedWetVec u = star (star (equivDownlink sys u k) ⬝ᵥ u.w_0) := by
    simp only [v, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
      liftedWetVec, wetLiftChannelMat, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, star_star, mul_one,
      equivDownlink_apply, add_mul, Finset.sum_mul]
    rw [Finset.sum_add_distrib, add_comm,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin M)))]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have htr1 : ((wetHarvestMatrix sys u k * liftedWetMat u).trace).re =
      ‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖ ^ 2 := by
    rw [hV_outer, liftedWetMat, outer_mul_outer_trace_re, hv_dot, norm_star]
  have htr2 : ((wetNoiseMatrix sys k * liftedWetMat u).trace).re =
      vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) + 1 := by
    simp only [wetNoiseMatrix, liftedWetMat, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, liftedWetVec, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, vecNormSq_eq, Complex.add_re, Complex.re_sum, star_star]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul_self_eq_norm_sq]
      have hcast : ((‖sys.h_u k n‖ ^ 2 : ℂ) * ((‖phiWET u n‖ ^ 2 : ℝ) : ℂ)).re =
          ‖sys.h_u k n‖ ^ 2 * ‖phiWET u n‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
      rw [hcast, norm_mul, norm_star, mul_pow]
    · simp
  have hlin : (((wetHarvestMatrix sys u k + (sys.σ_v_sq : ℂ) • wetNoiseMatrix sys k) *
      liftedWetMat u).trace).re =
      ((wetHarvestMatrix sys u k * liftedWetMat u).trace).re +
        sys.σ_v_sq * ((wetNoiseMatrix sys k * liftedWetMat u).trace).re := by
    rw [add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
  rw [hlin, htr1, htr2, harvestedEnergy_def]
  ring

/-- Exact diagonal-Gram trace identity for the WET RIS amplification power `\eqref{Pr_WET}`:
`‖Φ_0 H_r‖_F^2 = Re(Tr(diag((H_r H_r^H)_{n,n}) diag(a_{0,n}^2)))`. -/
theorem frobNormSq_risMatWET_mul_eq_trace_diag (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) :
    frobNormSq (risMatWET u * sys.H_r) =
      ((Matrix.diagonal (fun n ↦ (sys.H_r * sys.H_rᴴ) n n) *
        Matrix.diagonal (fun n ↦ (u.a_0 n ^ 2 : ℂ))).trace).re := by
  simp only [frobNormSq_eq, risMatWET_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hlhs : ∑ m : Fin M, ‖∑ j : Fin N, Matrix.diagonal (phiWET u) n j * sys.H_r j m‖ ^ 2 =
      u.a_0 n ^ 2 * ∑ m : Fin M, ‖sys.H_r n m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single n]
    · simp [mul_pow, normSq_phiWET]
    · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  rw [hlhs, Finset.sum_eq_single n]
  · simp only [Matrix.diagonal_apply_eq]
    have hcast : ((∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)) *
        ((u.a_0 n ^ 2 : ℝ) : ℂ)).re =
        (∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)).re * u.a_0 n ^ 2 := by
      rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
    have hsum : (∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)).re =
        ∑ m : Fin M, ‖sys.H_r n m‖ ^ 2 := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_star_self_eq_norm_sq]
      norm_cast
    have hnorm : ((∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)) * (u.a_0 n ^ 2 : ℂ)).re =
        (∑ m : Fin M, ‖sys.H_r n m‖ ^ 2) * u.a_0 n ^ 2 := by
      calc ((∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)) * (u.a_0 n ^ 2 : ℂ)).re
          = ((∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)) *
              ((u.a_0 n ^ 2 : ℝ) : ℂ)).re := by push_cast; rfl
        _ = (∑ m : Fin M, sys.H_r n m * star (sys.H_r n m)).re * u.a_0 n ^ 2 := hcast
        _ = (∑ m : Fin M, ‖sys.H_r n m‖ ^ 2) * u.a_0 n ^ 2 := by rw [hsum]
    rw [hnorm, mul_comm]
  · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul, Complex.zero_re]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Exact lifted trace formula for the WET RIS amplification power `\eqref{Pr_WET}`:
`wetRisAmpPower sys u = P_0 Re(Tr(liftedWetDiagGram sys * \Psi_0)) + σ_v^2 (Re(Tr(\Psi_0)) - 1)`. -/
theorem wetRisAmpPower_eq_trace_lifted (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) :
    wetRisAmpPower sys u =
      sys.P_0 * ((liftedWetDiagGram sys * liftedWetMat u).trace).re +
        sys.σ_v_sq * (((liftedWetMat u).trace).re - 1) := by
  have htr1 : ((liftedWetDiagGram sys * liftedWetMat u).trace).re =
      frobNormSq (risMatWET u * sys.H_r) := by
    rw [frobNormSq_risMatWET_mul_eq_trace_diag]
    simp only [liftedWetDiagGram, liftedWetMat, Matrix.trace, Matrix.diag,
      Matrix.vecMulVec_apply, Pi.star_apply, liftedWetVec, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Fin.castSucc_inj, Fin.castSucc_ne_last, ite_true, ite_false,
      Complex.add_re, add_zero, Complex.re_sum, star_star]
    have hlast0 :
        (∑ i : Fin N, (if Fin.last N = i.castSucc then (0 : ℂ) else (0 : ℂ)).re) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    ext i
    by_cases h : n = i
    · subst h
      simp only [ite_true, star_mul_self_eq_norm_sq, normSq_phiWET, Complex.ofReal_pow]
    · simp only [h, Ne.symm h, ite_false]
  have htr2 : ((liftedWetMat u).trace).re =
      frobNormSq (risMatWET u * (1 : Matrix (Fin N) (Fin N) ℂ)) + 1 := by
    rw [Matrix.mul_one]
    simp only [liftedWetMat, frobNormSq_eq, risMatWET_def, Matrix.trace, Matrix.diag,
      Matrix.vecMulVec_apply, Pi.star_apply, liftedWetVec, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Complex.add_re, Complex.re_sum, star_star]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_eq_single n]
      · rw [Matrix.diagonal_apply_eq, star_mul_self_eq_norm_sq, normSq_phiWET, Complex.ofReal_re]
      · intro m _ hm
        rw [Matrix.diagonal_apply_ne _ hm.symm, norm_zero, sq, mul_zero]
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    · simp
  rw [wetRisAmpPower_def, htr1, htr2]
  ring

/-- Counterexample showing that retaining off-diagonal entries of `H_r H_r^H` in `\eqref{Pr_WET3}`
underestimates the true WET RIS amplification power on `N = 2, M = 1` (`H_r = !![1; 1]`,
`a_0 = ![1, 1]`, `θ_0 = ![0, π]`): `Re(Tr(\tilde{H}_r \Psi_0)) = 0` whereas
`‖Φ_0 H_r‖_F^2 = 2`. -/
theorem wetRisAmpPower_lifted_offDiag_counterexample :
    ∃ (sys : WpcnChannelModel 1 2 1 1) (u : WpcnControl 1 2 1 1),
      sys.H_r = !![(1 : ℂ); 1] ∧
      u.a_0 = ![1, 1] ∧
      u.θ_0 = ![0, Real.pi] ∧
      ((liftedWetChannelGram sys * liftedWetMat u).trace).re = 0 ∧
      frobNormSq (risMatWET u * sys.H_r) = 2 := by
  let sys : WpcnChannelModel 1 2 1 1 := {
    H_r := !![(1 : ℂ); 1], h_u := fun _ _ ↦ 0, h_d := fun _ _ ↦ 0
    g_u := fun _ _ ↦ 0, G_r := 0, g_d := fun _ _ ↦ 0
    P_0 := 1, P_r := 10, β := 1, σ_v_sq := 0, σ_r_sq := 1, a_max := fun _ ↦ 1
    hP_0 := by norm_num, hP_r := by norm_num, hβ_pos := by norm_num, hβ_le_one := by norm_num
    hσ_v := by norm_num, hσ_r := by norm_num, ha_max := fun _ ↦ by norm_num
  }
  let u : WpcnControl 1 2 1 1 := {
    τ_0 := 1 / 2, τ := fun _ ↦ 1 / 2, w_0 := 0, a_0 := ![1, 1], θ_0 := ![0, Real.pi]
    a_wit := fun _ _ ↦ 0, θ_wit := fun _ _ ↦ 0, p := fun _ ↦ 0, w_rx := fun _ _ ↦ 0
  }
  have hphi0 : phiWET u 0 = 1 := by simp [u, phiWET_def]
  have hphi1 : phiWET u 1 = -1 := by simp [u, phiWET_def, Complex.exp_pi_mul_I]
  have hsum3 : ∀ f : Fin (2 + 1) → ℂ, ∑ i, f i = f 0 + f 1 + f 2 := fun f ↦ by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]; rfl
  refine ⟨sys, u, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [liftedWetChannelGram, liftedWetMat, liftedWetVec, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, hsum3,
      Matrix.conjTranspose_apply, Fin.sum_univ_one, sys]
    change (((1 * star 1) * (star (phiWET u 0) * star (star (phiWET u 0))) +
        (1 * star 1) * (star (phiWET u 1) * star (star (phiWET u 0))) +
        0 * (1 * star (star (phiWET u 0)))) +
      ((1 * star 1) * (star (phiWET u 0) * star (star (phiWET u 1))) +
        (1 * star 1) * (star (phiWET u 1) * star (star (phiWET u 1))) +
        0 * (1 * star (star (phiWET u 1)))) +
      (0 * (star (phiWET u 0) * star 1) + 0 * (star (phiWET u 1) * star 1) +
        0 * (1 * star 1))).re = 0
    rw [hphi0, hphi1]
    norm_num
  · simp only [frobNormSq_eq, risMatWET_def, Matrix.diagonal_mul, Fin.sum_univ_two,
      Fin.sum_univ_one, hphi0, hphi1, sys]
    norm_num

end WetLifting

end Papers.arxiv_2301_01915
