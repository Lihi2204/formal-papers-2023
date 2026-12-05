module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Mobile-UAV Trajectory Slack Reformulation

Formalization of the distance-explicit channel expansion and sign-branched slack variable
reformulation for the mobile-UAV trajectory optimization subproblem (`\label{subprob_tra}`,
`\label{cons_v1hat_tra}`--`\label{cons_min_ratep_tra}`, lines
639–707 and 724 of `arXiv:2306.14008v1`):

1. **Trajectory-Independent Channel and Power Coefficients**: direct-link gain coefficient
   `mobileTrajC0`, cascaded RIS-link gain coefficient `mobileTrajC1`, direct-RIS cross-term
   coefficient `mobileTrajC2`, repaired active-RIS incident power coefficient `mobileTrajC3`
   (correcting the extraneous UE sum in line 724), inverse noise variance `mobileTrajRho`,
   and exact channel power expansion `mobileChannelGain_eq`.
2. **Slack Variable Bundle and Sign-Branched Bounds**: real vector space `MobileTrajSlacks`,
   canonical complex embeddings `realToComplex1` and `realToComplex3`, sign-branched effective
   channel bound `mobileTrajSlackGain`, and exact slack feasibility
   predicate `IsMobileTrajSlackFeasible`.
3. **Soundness and Anchor Tightness**: `mobileTrajSlacks_sound` proving active RIS power and
   average rate transfer back to `(P_tra)`, canonical slack assignment
   `canonicalMobileTrajSlacks`, and `mobileTrajSlacks_tight` proving anchor self-feasibility.

## Main declarations

- `Papers.arxiv_2306_14008.mobileTrajC0`, `Papers.arxiv_2306_14008.mobileTrajC1`,
  `Papers.arxiv_2306_14008.mobileTrajC2`, `Papers.arxiv_2306_14008.mobileTrajC3`,
  `Papers.arxiv_2306_14008.mobileTrajC3Literal`,
  `Papers.arxiv_2306_14008.mobileTrajC3Literal_counterexample`,
  `Papers.arxiv_2306_14008.mobileTrajRho`, `Papers.arxiv_2306_14008.mobileChannelGain_eq`.
- `Papers.arxiv_2306_14008.MobileTrajSlacks`, `Papers.arxiv_2306_14008.realToComplex1`,
  `Papers.arxiv_2306_14008.realToComplex3`,
  `Papers.arxiv_2306_14008.mobileTrajSlackGain`,
  `Papers.arxiv_2306_14008.IsMobileTrajSlackFeasible`,
  `Papers.arxiv_2306_14008.mobileTrajSlacks_sound`,
  `Papers.arxiv_2306_14008.canonicalMobileTrajSlacks`,
  `Papers.arxiv_2306_14008.mobileTrajSlacks_tight`.

## Source correspondence

Corresponds to Section IV-C (`\label{subprob_tra}`, `\label{cons_v1hat_tra}`--
`\label{cons_min_ratep_tra}`) of
`main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

1. **Extraneous UE summation in `c_{3,n}[t]` (line 724 of `arXiv:2306.14008v1`)**:
   TDMA uses a single slot beamformer `\mathbf{w}[t]`, so `c_{3,n}[t] = \zeta_0
   \|\mathbf{g}_{1,n}[t]\|^2 \|\mathbf{w}[t]\|^2` without `\sum_{k=1}^K`
   (`mobileTrajC3Literal_counterexample`).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2306_14008

section TrajectorySlacks

/-- Trajectory-independent direct-link gain coefficient `c̄_{0,k}[t] = ζ₀ |g_{0,k}ᴴ[t] w[t]|^2`. -/
noncomputable def mobileTrajC0 (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) : ℝ :=
  net.zeta0 * ‖⟪net.g0 t k, w_t⟫_ℂ‖ ^ 2

theorem mobileTrajC0_def (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    mobileTrajC0 net t k w_t = net.zeta0 * ‖⟪net.g0 t k, w_t⟫_ℂ‖ ^ 2 := rfl

/-- Trajectory-independent cascaded RIS-link gain coefficient
`c̄_{1,k}[t] = ζ₀ |h_{2,k}ᴴ Υ[t] G₁[t] w[t]|^2`. -/
noncomputable def mobileTrajC1 (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) (α_t : Fin net.N → ℂ) : ℝ :=
  net.zeta0 * ‖⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
    Matrix.toEuclideanLin (risMatrix α_t * net.G1 t) w_t⟫_ℂ‖ ^ 2

theorem mobileTrajC1_def (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) (α_t : Fin net.N → ℂ) :
    mobileTrajC1 net t k w_t α_t =
      net.zeta0 * ‖⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
        Matrix.toEuclideanLin (risMatrix α_t * net.G1 t) w_t⟫_ℂ‖ ^ 2 := rfl

/-- Trajectory-independent direct-RIS cross-term coefficient
`c̄_{2,k}[t] = 2 ζ₀ Re(w[t]ᴴ g_{0,k}[t] h_{2,k}ᴴ Υ[t] G₁[t] w[t])`. -/
noncomputable def mobileTrajC2 (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) (α_t : Fin net.N → ℂ) : ℝ :=
  2 * net.zeta0 * ((starRingEnd ℂ) ⟪net.g0 t k, w_t⟫_ℂ *
    ⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
      Matrix.toEuclideanLin (risMatrix α_t * net.G1 t) w_t⟫_ℂ).re

theorem mobileTrajC2_def (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) (α_t : Fin net.N → ℂ) :
    mobileTrajC2 net t k w_t α_t =
      2 * net.zeta0 * ((starRingEnd ℂ) ⟪net.g0 t k, w_t⟫_ℂ *
        ⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
          Matrix.toEuclideanLin (risMatrix α_t * net.G1 t) w_t⟫_ℂ).re := rfl

/-- Repaired trajectory-independent RIS-incident power coefficient
`c_{3,n}[t] = ζ₀ ‖g_{1,n}[t]‖^2 ‖w[t]‖^2` (correcting the extraneous `∑ k` in line 724). -/
noncomputable def mobileTrajC3 (net : MobileNetwork) (t : Fin net.T) (n : Fin net.N)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) : ℝ :=
  net.zeta0 * (∑ j, ‖net.G1 t n j‖ ^ 2) * ‖w_t‖ ^ 2

theorem mobileTrajC3_def (net : MobileNetwork) (t : Fin net.T) (n : Fin net.N)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    mobileTrajC3 net t n w_t = net.zeta0 * (∑ j, ‖net.G1 t n j‖ ^ 2) * ‖w_t‖ ^ 2 := rfl

/-- Inverse aggregated noise variance `ρ_k[t] = (σ_r^2 ‖h_{2,k}ᴴ Ψ[t]‖^2 + σ_u^2)⁻¹`. -/
noncomputable def mobileTrajRho (net : MobileNetwork) (α_t : Fin net.N → ℂ)
    (k : Fin net.K) : ℝ :=
  (net.sigmaR2 * (∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
    ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2) +
    net.sigmaU2)⁻¹

theorem mobileTrajRho_def (net : MobileNetwork) (α_t : Fin net.N → ℂ) (k : Fin net.K) :
    mobileTrajRho net α_t k =
      (net.sigmaR2 * (∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2) +
        net.sigmaU2)⁻¹ := rfl

lemma mobileTrajRho_eq_inv_noiseVar (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileTrajRho net (dec.risCoeff t) k = (mobileNoiseVar net dec t k)⁻¹ := by
  rw [mobileTrajRho_def, mobileNoiseVar_def]

private lemma toEuclideanLin_smul_matrix {m n : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin (c • M) x = c • Matrix.toEuclideanLin M x := by
  ext i
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.smul_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma mobileTraj_rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (e / 2 : ℝ)) ^ 2 = x ^ e := by
  rw [← Real.rpow_natCast (x ^ (e / 2 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

/-- Exact path-loss expansion of the instantaneous effective channel power `|h_kᴴ[t] w[t]|^2` as a
function of the UAV slot position `v[t]`. -/
theorem mobileChannelGain_eq (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (α_t : Fin net.N → ℂ) (hZeta : 0 ≤ net.zeta0) :
    let h := effectiveChannel
      (directChannel net.zeta0 net.eps0 v_t (net.ueLoc k) (net.g0 t k))
      (uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t))
      (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) α_t
    ‖⟪h, w_t⟫_ℂ‖ ^ 2 =
      mobileTrajC0 net t k w_t * ‖v_t - net.ueLoc k‖ ^ (-net.eps0) +
        mobileTrajC1 net t k w_t α_t * ‖v_t - net.risLoc‖ ^ (-net.eps1) +
        mobileTrajC2 net t k w_t α_t *
          ‖v_t - net.ueLoc k‖ ^ (-net.eps0 / 2) * ‖v_t - net.risLoc‖ ^ (-net.eps1 / 2) := by
  intro h
  set s₀ : ℝ := net.zeta0 ^ (1 / 2 : ℝ) * ‖v_t - net.ueLoc k‖ ^ (-net.eps0 / 2 : ℝ)
  set s₁ : ℝ := net.zeta0 ^ (1 / 2 : ℝ) * ‖v_t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)
  set z₀ : ℂ := ⟪net.g0 t k, w_t⟫_ℂ
  set z₁ : ℂ := ⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
    Matrix.toEuclideanLin (risMatrix α_t * net.G1 t) w_t⟫_ℂ
  have hinner : ⟪h, w_t⟫_ℂ = (s₀ : ℂ) * z₀ + (s₁ : ℂ) * z₁ := by
    rw [inner_effectiveChannel, directChannel_def, uavRisChannel_def, inner_smul_left,
      Complex.conj_ofReal, Matrix.mul_smul, toEuclideanLin_smul_matrix, inner_smul_right]
  have hnormSq : ‖(s₀ : ℂ) * z₀ + (s₁ : ℂ) * z₁‖ ^ 2 =
      s₀ ^ 2 * ‖z₀‖ ^ 2 + s₁ ^ 2 * ‖z₁‖ ^ 2 + 2 * (s₀ * s₁) * ((starRingEnd ℂ) z₀ * z₁).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hconj : (s₀ : ℂ) * z₀ * (starRingEnd ℂ) ((s₁ : ℂ) * z₁) =
        ((s₀ * s₁ : ℝ) : ℂ) * (z₀ * (starRingEnd ℂ) z₁) := by
      simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [hconj, Complex.re_ofReal_mul]; simp; ring
  have hs₀ : s₀ ^ 2 = net.zeta0 * ‖v_t - net.ueLoc k‖ ^ (-net.eps0) := by
    dsimp only [s₀]
    rw [mul_pow, mobileTraj_rpow_half_sq hZeta 1, Real.rpow_one,
      mobileTraj_rpow_half_sq (norm_nonneg _) (-net.eps0)]
  have hs₁ : s₁ ^ 2 = net.zeta0 * ‖v_t - net.risLoc‖ ^ (-net.eps1) := by
    dsimp only [s₁]
    rw [mul_pow, mobileTraj_rpow_half_sq hZeta 1, Real.rpow_one,
      mobileTraj_rpow_half_sq (norm_nonneg _) (-net.eps1)]
  have hs₀₁ : s₀ * s₁ = net.zeta0 *
      ‖v_t - net.ueLoc k‖ ^ (-net.eps0 / 2) * ‖v_t - net.risLoc‖ ^ (-net.eps1 / 2) := by
    dsimp only [s₀, s₁]
    have hzz : net.zeta0 ^ (1 / 2 : ℝ) * net.zeta0 ^ (1 / 2 : ℝ) = net.zeta0 := by
      rw [← sq, mobileTraj_rpow_half_sq hZeta 1, Real.rpow_one]
    calc (net.zeta0 ^ (1 / 2 : ℝ) * ‖v_t - net.ueLoc k‖ ^ (-net.eps0 / 2 : ℝ)) *
          (net.zeta0 ^ (1 / 2 : ℝ) * ‖v_t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ))
        = (net.zeta0 ^ (1 / 2 : ℝ) * net.zeta0 ^ (1 / 2 : ℝ)) *
            ‖v_t - net.ueLoc k‖ ^ (-net.eps0 / 2 : ℝ) *
            ‖v_t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ) := by ring
      _ = _ := by rw [hzz]
  rw [hinner, hnormSq, hs₀, hs₁, hs₀₁, mobileTrajC0_def, mobileTrajC1_def, mobileTrajC2_def]; ring

lemma mobileSlotRisPower_eq_traj (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (hZeta : 0 ≤ net.zeta0) :
    mobileSlotRisPower net dec t =
      ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
        (net.sigmaR2 + mobileTrajC3 net t n (dec.beamformer t) *
          (‖dec.uavTraj t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)) ^ 2) := by
  rw [mobileSlotRisPower_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hj : ∀ j : Fin net.Nt,
      ‖uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t) n j‖ ^ 2 =
      (net.zeta0 * (‖dec.uavTraj t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)) ^ 2) *
        ‖net.G1 t n j‖ ^ 2 := fun j ↦ by
    rw [uavRisChannel_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hZeta _)
        (Real.rpow_nonneg (norm_nonneg _) _)), mul_pow, mul_pow,
      mobileTraj_rpow_half_sq hZeta 1, Real.rpow_one]
  have hrow : (∑ j, ‖uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc
      (net.G1 t) n j‖ ^ 2) * ‖dec.beamformer t‖ ^ 2 =
      mobileTrajC3 net t n (dec.beamformer t) *
        (‖dec.uavTraj t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)) ^ 2 := by
    simp_rw [hj, ← Finset.mul_sum, mobileTrajC3_def]; ring
  rw [hrow]

/-- Pure-data slack variable bundle `V[t] = {v̂_{0,k}[t], v̄_{0,k}[t], v̂_1[t], v̄_1[t], â_k[t],
ṽ_1[t]}` for the mobile-UAV trajectory subproblem. -/
@[ext]
structure MobileTrajSlacks (K T : ℕ) where
  /-- Lower-bound slack variables `v̂_{0,k}[t]` for `‖v[t] - u_k‖^(-ε₀/2)`. -/
  v0Hat : Fin T → Fin K → ℝ
  /-- Upper-bound slack variables `v̄_{0,k}[t]` for `‖v[t] - u_k‖^(-ε₀/2)`. -/
  v0Bar : Fin T → Fin K → ℝ
  /-- Lower-bound slack variables `v̂_1[t]` for `‖v[t] - r‖^(-ε₁/2)`. -/
  v1Hat : Fin T → ℝ
  /-- Upper-bound slack variables `v̄_1[t]` for `‖v[t] - r‖^(-ε₁/2)`. -/
  v1Bar : Fin T → ℝ
  /-- Lower-bound slack variables `â_k[t]` for the effective channel power `|h_kᴴ[t] w[t]|^2`. -/
  aHat : Fin T → Fin K → ℝ
  /-- Upper-bound slack variables `ṽ_1[t]` for `‖v[t] - r‖^(-ε₁/2)` in RIS power. -/
  v1Tilde : Fin T → ℝ

instance instAddMobileTrajSlacks (K T : ℕ) : Add (MobileTrajSlacks K T) where
  add x y := ⟨fun t k ↦ x.v0Hat t k + y.v0Hat t k, fun t k ↦ x.v0Bar t k + y.v0Bar t k,
    fun t ↦ x.v1Hat t + y.v1Hat t, fun t ↦ x.v1Bar t + y.v1Bar t,
    fun t k ↦ x.aHat t k + y.aHat t k, fun t ↦ x.v1Tilde t + y.v1Tilde t⟩

instance instZeroMobileTrajSlacks (K T : ℕ) : Zero (MobileTrajSlacks K T) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0⟩

instance instSMulMobileTrajSlacks (K T : ℕ) : SMul ℝ (MobileTrajSlacks K T) where
  smul r x := ⟨fun t k ↦ r * x.v0Hat t k, fun t k ↦ r * x.v0Bar t k,
    fun t ↦ r * x.v1Hat t, fun t ↦ r * x.v1Bar t,
    fun t k ↦ r * x.aHat t k, fun t ↦ r * x.v1Tilde t⟩

instance instAddCommMonoidMobileTrajSlacks (K T : ℕ) :
    AddCommMonoid (MobileTrajSlacks K T) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul := nsmulRec

instance instModuleMobileTrajSlacks (K T : ℕ) : Module ℝ (MobileTrajSlacks K T) where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

/-- Canonical embedding of a real scalar into `EuclideanSpace ℂ (Fin 1)` for `FQua`. -/
noncomputable def realToComplex1 (x : ℝ) : EuclideanSpace ℂ (Fin 1) :=
  EuclideanSpace.single 0 (x : ℂ)

/-- Definitional equality for `realToComplex1`. -/
theorem realToComplex1_def (x : ℝ) :
    realToComplex1 x = EuclideanSpace.single 0 (x : ℂ) := rfl

/-- Coordinate evaluation of `realToComplex1`. -/
@[simp, grind =]
theorem realToComplex1_apply (x : ℝ) (i : Fin 1) :
    realToComplex1 x i = (x : ℂ) := by
  fin_cases i; simp [realToComplex1]

/-- Canonical embedding of `EuclideanSpace ℝ (Fin 3)` into `EuclideanSpace ℂ (Fin 3)` for `FQua`. -/
noncomputable def realToComplex3 (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i ↦ (v i : ℂ)

/-- Definitional equality for `realToComplex3`. -/
theorem realToComplex3_def (v : EuclideanSpace ℝ (Fin 3)) :
    realToComplex3 v = (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i ↦ (v i : ℂ) := rfl

/-- Coordinate evaluation of `realToComplex3`. -/
@[simp, grind =]
theorem realToComplex3_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    realToComplex3 v i = (v i : ℂ) := rfl

lemma realToComplex3_norm (v : EuclideanSpace ℝ (Fin 3)) :
    ‖realToComplex3 v‖ = ‖v‖ := by
  have hsq : ‖realToComplex3 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [realToComplex3]
  nlinarith [norm_nonneg (realToComplex3 v), norm_nonneg v]

lemma realToComplex3_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    realToComplex3 (u - v) = realToComplex3 u - realToComplex3 v := by
  ext i; simp [realToComplex3]

/-- Sign-branched slack gain upper bound `\hat{f}_k[t]` for
`|h_kᴴ[t] w[t]|^2`. -/
noncomputable def mobileTrajSlackGain (c₀ c₁ c₂ v0Hat v1Hat v0Bar v1Bar : ℝ) : ℝ :=
  c₀ * v0Hat ^ 2 + c₁ * v1Hat ^ 2 +
    (if 0 ≤ c₂ then |c₂| * (v0Bar * v1Bar) else -(|c₂| * (v0Bar * v1Bar)))

theorem mobileTrajSlackGain_def (c₀ c₁ c₂ v0Hat v1Hat v0Bar v1Bar : ℝ) :
    mobileTrajSlackGain c₀ c₁ c₂ v0Hat v1Hat v0Bar v1Bar =
      c₀ * v0Hat ^ 2 + c₁ * v1Hat ^ 2 +
        (if 0 ≤ c₂ then |c₂| * (v0Bar * v1Bar) else -(|c₂| * (v0Bar * v1Bar))) := rfl

private lemma mobileTrajSlackGain_le {c₀ c₁ c₂ v0Hat v1Hat v0Bar v1Bar d₀ d₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hv0HatPos : 0 < v0Hat) (hv1HatPos : 0 < v1Hat)
    (hv0HatLe : v0Hat ≤ d₀) (hv1HatLe : v1Hat ≤ d₁)
    (hv0BarSpec : if 0 ≤ c₂ then v0Bar = v0Hat else d₀ ≤ v0Bar)
    (hv1BarSpec : if 0 ≤ c₂ then v1Bar = v1Hat else d₁ ≤ v1Bar) :
    mobileTrajSlackGain c₀ c₁ c₂ v0Hat v1Hat v0Bar v1Bar ≤
      c₀ * d₀ ^ 2 + c₁ * d₁ ^ 2 + c₂ * d₀ * d₁ := by
  rw [mobileTrajSlackGain_def]
  have h0 : c₀ * v0Hat ^ 2 ≤ c₀ * d₀ ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hv0HatLe) hc₀
  have h1 : c₁ * v1Hat ^ 2 ≤ c₁ * d₁ ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hv1HatLe) hc₁
  split_ifs at hv0BarSpec hv1BarSpec ⊢ with hc₂
  · rw [abs_of_nonneg hc₂, hv0BarSpec, hv1BarSpec]
    have hprod := mul_le_mul hv0HatLe hv1HatLe hv1HatPos.le hd₀.le
    have h2 := mul_le_mul_of_nonneg_left hprod hc₂
    linarith
  · have hc₂_neg : c₂ < 0 := lt_of_not_ge hc₂
    rw [abs_of_neg hc₂_neg]
    have hprod := mul_le_mul hv0BarSpec hv1BarSpec hd₁.le (hd₀.le.trans hv0BarSpec)
    have h2 := mul_le_mul_of_nonneg_left hprod (neg_nonneg.mpr hc₂_neg.le)
    linarith

lemma mobileTrajSlackGain_self (c₀ c₁ c₂ d₀ d₁ : ℝ) :
    mobileTrajSlackGain c₀ c₁ c₂ d₀ d₁ d₀ d₁ = c₀ * d₀ ^ 2 + c₁ * d₁ ^ 2 + c₂ * d₀ * d₁ := by
  rw [mobileTrajSlackGain_def]
  split_ifs with hc₂
  · rw [abs_of_nonneg hc₂]; ring
  · rw [abs_of_neg (lt_of_not_ge hc₂)]; ring

/-- Exact sign-branched slack reformulation (`\label{cons_v1hat_tra}`--`\label{def_f_hat}`, and
`\label{eq_pris_approx}`) for subproblem `\label{subprob_tra}`. -/
def IsMobileTrajSlackFeasible (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (sl : MobileTrajSlacks net.K net.T) (τ : ℝ) : Prop :=
  IsMobileSeparated net v ∧
    (∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
    (∀ t : Fin (net.T - 1),
      ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ - v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤
        net.dMax ^ 2) ∧
    (∀ t k, 0 < sl.v0Hat t k) ∧ (∀ t, 0 < sl.v1Hat t) ∧ (∀ t k, 0 < sl.v0Bar t k) ∧
    (∀ t, 0 < sl.v1Bar t) ∧ (∀ t, 0 < sl.v1Tilde t) ∧ (∀ t k, 0 ≤ sl.aHat t k) ∧
    (∀ t k, sl.v0Hat t k ≤ ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)) ∧
    (∀ t, sl.v1Hat t ≤ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)) ∧
    (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k
      else ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ sl.v0Bar t k) ∧
    (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t
      else ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Bar t) ∧
    (∀ t k, sl.aHat t k ≤ mobileTrajSlackGain (mobileTrajC0 net t k (w t))
      (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
      (sl.v0Hat t k) (sl.v1Hat t) (sl.v0Bar t k) (sl.v1Bar t)) ∧
    (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
      b t k * Real.log (1 + mobileTrajRho net (α t) k * sl.aHat t k)) ∧
    (∀ t, ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Tilde t) ∧
    (∀ t, ∑ n ∈ net.activeSet, ‖α t n‖ ^ 2 *
      (net.sigmaR2 + mobileTrajC3 net t n (w t) * sl.v1Tilde t ^ 2) ≤ net.pMaxRis)

/-- Definitional equality for `IsMobileTrajSlackFeasible`. -/
theorem isMobileTrajSlackFeasible_def (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (sl : MobileTrajSlacks net.K net.T) (τ : ℝ) :
    IsMobileTrajSlackFeasible net b v w α sl τ =
      (IsMobileSeparated net v ∧
        (∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1), ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
          v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, 0 < sl.v0Hat t k) ∧ (∀ t, 0 < sl.v1Hat t) ∧ (∀ t k, 0 < sl.v0Bar t k) ∧
        (∀ t, 0 < sl.v1Bar t) ∧ (∀ t, 0 < sl.v1Tilde t) ∧ (∀ t k, 0 ≤ sl.aHat t k) ∧
        (∀ t k, sl.v0Hat t k ≤ ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)) ∧
        (∀ t, sl.v1Hat t ≤ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k
          else ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ sl.v0Bar t k) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t
          else ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Bar t) ∧
        (∀ t k, sl.aHat t k ≤ mobileTrajSlackGain (mobileTrajC0 net t k (w t))
          (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
          (sl.v0Hat t k) (sl.v1Hat t) (sl.v0Bar t k) (sl.v1Bar t)) ∧
        (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
          b t k * Real.log (1 + mobileTrajRho net (α t) k * sl.aHat t k)) ∧
        (∀ t, ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Tilde t) ∧
        (∀ t, ∑ n ∈ net.activeSet, ‖α t n‖ ^ 2 *
          (net.sigmaR2 + mobileTrajC3 net t n (w t) * sl.v1Tilde t ^ 2) ≤ net.pMaxRis)) := rfl

/-- Unfolding characterization for `IsMobileTrajSlackFeasible`. -/
@[simp, grind =]
theorem isMobileTrajSlackFeasible_iff (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (sl : MobileTrajSlacks net.K net.T) (τ : ℝ) :
    IsMobileTrajSlackFeasible net b v w α sl τ ↔
      IsMobileSeparated net v ∧
        (∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1), ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
          v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, 0 < sl.v0Hat t k) ∧ (∀ t, 0 < sl.v1Hat t) ∧ (∀ t k, 0 < sl.v0Bar t k) ∧
        (∀ t, 0 < sl.v1Bar t) ∧ (∀ t, 0 < sl.v1Tilde t) ∧ (∀ t k, 0 ≤ sl.aHat t k) ∧
        (∀ t k, sl.v0Hat t k ≤ ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)) ∧
        (∀ t, sl.v1Hat t ≤ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k
          else ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ sl.v0Bar t k) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t
          else ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Bar t) ∧
        (∀ t k, sl.aHat t k ≤ mobileTrajSlackGain (mobileTrajC0 net t k (w t))
          (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
          (sl.v0Hat t k) (sl.v1Hat t) (sl.v0Bar t k) (sl.v1Bar t)) ∧
        (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
          b t k * Real.log (1 + mobileTrajRho net (α t) k * sl.aHat t k)) ∧
        (∀ t, ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Tilde t) ∧
        (∀ t, ∑ n ∈ net.activeSet, ‖α t n‖ ^ 2 *
          (net.sigmaR2 + mobileTrajC3 net t n (w t) * sl.v1Tilde t ^ 2) ≤ net.pMaxRis) :=
  Iff.rfl

/-- Soundness of the slack reformulation `IsMobileTrajSlackFeasible`: every feasible `(v, sl)`
guarantees the slot active RIS power budget and achieves
`τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k`. -/
theorem mobileTrajSlacks_sound (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ)
    (sl : MobileTrajSlacks net.K net.T) (τ : ℝ)
    (hZeta : 0 ≤ net.zeta0) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (hb : ∀ t k, 0 ≤ b t k)
    (hSlack : IsMobileTrajSlackFeasible net b v w α sl τ) :
    (∀ t, mobileSlotRisPower net ⟨b, v, w, α⟩ t ≤ net.pMaxRis) ∧
      (∀ k, τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k) := by
  rcases hSlack with ⟨hSep, _, _, hv0HatPos, hv1HatPos, _, _, _, haHatNonneg,
    hv0HatLe, hv1HatLe, hv0BarSpec, hv1BarSpec, haHatLe, hRate, hv1TildeGe, hRisSl⟩
  constructor
  · intro t
    rw [mobileSlotRisPower_eq_traj net ⟨b, v, w, α⟩ t hZeta]
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hRisSl t)
    have hc3 : 0 ≤ mobileTrajC3 net t n (w t) := by
      rw [mobileTrajC3_def]
      exact mul_nonneg (mul_nonneg hZeta (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
    have hd1 : 0 ≤ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hsq : (‖v t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)) ^ 2 ≤ sl.v1Tilde t ^ 2 :=
      sq_le_sq' (by linarith [hv1TildeGe t]) (hv1TildeGe t)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hc3)) (sq_nonneg _)
  · intro k
    refine (hRate k).trans ?_
    rw [mobileAvgRate_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (hb t k)
    rw [mobileSlotRate_def, mobileSlotSinr_def, div_eq_mul_inv,
      ← mobileTrajRho_eq_inv_noiseVar net ⟨b, v, w, α⟩ t k]
    set rho := mobileTrajRho net (α t) k
    have hrhoPos : 0 < rho := by
      dsimp only [rho]
      rw [mobileTrajRho_eq_inv_noiseVar net ⟨b, v, w, α⟩ t k]
      exact inv_pos.mpr (mobileNoiseVar_pos net ⟨b, v, w, α⟩ hU hR t k)
    have hLogPos : 0 < 1 + rho * sl.aHat t k := by
      linarith [mul_nonneg hrhoPos.le (haHatNonneg t k)]
    refine Real.log_le_log hLogPos ?_
    rw [mul_comm _ rho]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hrhoPos.le)
    rw [mobileChannelGain_eq net t k (v t) (w t) (α t) hZeta,
      ← mobileTraj_rpow_half_sq (norm_nonneg _) (-net.eps0),
      ← mobileTraj_rpow_half_sq (norm_nonneg _) (-net.eps1)]
    have hd0Pos : 0 < ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.1 t k))) _
    have hd1Pos : 0 < ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.2.1 t))) _
    exact (haHatLe t k).trans (mobileTrajSlackGain_le (mul_nonneg hZeta (sq_nonneg _))
      (mul_nonneg hZeta (sq_nonneg _)) hd0Pos hd1Pos (hv0HatPos t k) (hv1HatPos t)
      (hv0HatLe t k) (hv1HatLe t) (hv0BarSpec t k) (hv1BarSpec t k))

/-- Canonical exact slack assignment achieving equality in all slack bounds at `v`. -/
noncomputable def canonicalMobileTrajSlacks (net : MobileNetwork)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) : MobileTrajSlacks net.K net.T where
  v0Hat t k := ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)
  v0Bar t k := ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)
  v1Hat t := ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)
  v1Bar t := ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)
  aHat t k :=
    let h := effectiveChannel
      (directChannel net.zeta0 net.eps0 (v t) (net.ueLoc k) (net.g0 t k))
      (uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t))
      (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
      (α t)
    ‖⟪h, w t⟫_ℂ‖ ^ 2
  v1Tilde t := ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)

/-- Definitional equality for `canonicalMobileTrajSlacks`. -/
theorem canonicalMobileTrajSlacks_def (net : MobileNetwork)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) :
    canonicalMobileTrajSlacks net v w α =
      { v0Hat := fun t k ↦ ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)
        v0Bar := fun t k ↦ ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2)
        v1Hat := fun t ↦ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)
        v1Bar := fun t ↦ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2)
        aHat := fun t k ↦
          let h := effectiveChannel
            (directChannel net.zeta0 net.eps0 (v t) (net.ueLoc k) (net.g0 t k))
            (uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t))
            (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) (α t)
          ‖⟪h, w t⟫_ℂ‖ ^ 2
        v1Tilde := fun t ↦ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) } := rfl

@[simp, grind =]
theorem canonicalMobileTrajSlacks_v0Hat (net : MobileNetwork)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) (k : Fin net.K) :
    (canonicalMobileTrajSlacks net v w α).v0Hat t k = ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) := rfl

@[simp, grind =]
theorem canonicalMobileTrajSlacks_v1Hat (net : MobileNetwork)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) :
    (canonicalMobileTrajSlacks net v w α).v1Hat t = ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) := rfl

@[simp, grind =]
theorem canonicalMobileTrajSlacks_v1Tilde (net : MobileNetwork)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) :
    (canonicalMobileTrajSlacks net v w α).v1Tilde t = ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) := rfl

/-- Tightness of `canonicalMobileTrajSlacks`: any separated feasible `(b, v, w, α)`
achieving `τ` yields a feasible point of `IsMobileTrajSlackFeasible`. -/
theorem mobileTrajSlacks_tight (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (τ : ℝ)
    (hZeta : 0 ≤ net.zeta0) (hSep : IsMobileSeparated net v)
    (hInit : ∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩)
    (hVel : ∀ t : Fin (net.T - 1),
      ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
        v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2)
    (hRis : ∀ t, mobileSlotRisPower net ⟨b, v, w, α⟩ t ≤ net.pMaxRis)
    (hRate : ∀ k, τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k) :
    IsMobileTrajSlackFeasible net b v w α (canonicalMobileTrajSlacks net v w α) τ := by
  refine ⟨hSep, hInit, hVel, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    ?_, ?_, ?_, ?_, fun _ ↦ le_rfl, ?_⟩
  · exact fun t k ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.1 t k))) _
  · exact fun t ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.2.1 t))) _
  · exact fun t k ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.1 t k))) _
  · exact fun t ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.2.1 t))) _
  · exact fun t ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.2.1 t))) _
  · exact fun _ _ ↦ sq_nonneg _
  · intro t k; split_ifs <;> rfl
  · intro t k; split_ifs <;> rfl
  · intro t k
    dsimp only [canonicalMobileTrajSlacks]
    rw [mobileChannelGain_eq net t k (v t) (w t) (α t) hZeta,
      ← mobileTraj_rpow_half_sq (norm_nonneg _) (-net.eps0),
      ← mobileTraj_rpow_half_sq (norm_nonneg _) (-net.eps1),
      mobileTrajSlackGain_self]
  · intro k
    refine (hRate k).trans_eq ?_
    rw [mobileAvgRate_def]
    refine congrArg ((net.T : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [mobileSlotRate_def, mobileSlotSinr_def, div_eq_mul_inv,
      ← mobileTrajRho_eq_inv_noiseVar net ⟨b, v, w, α⟩ t k]
    dsimp only [canonicalMobileTrajSlacks]
    rw [mul_comm _ (mobileTrajRho net (α t) k)]
  · intro t
    dsimp only [canonicalMobileTrajSlacks]
    rw [← mobileSlotRisPower_eq_traj net ⟨b, v, w, α⟩ t hZeta]
    exact hRis t

/-- Literal `c_{3,n}[t]` from line 724 of `arXiv:2306.14008v1` containing an extraneous
summation `∑ _k : Fin net.K` over UEs. -/
noncomputable def mobileTrajC3Literal (net : MobileNetwork) (t : Fin net.T) (n : Fin net.N)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) : ℝ :=
  net.zeta0 * (∑ j, ‖net.G1 t n j‖ ^ 2) * ∑ _k : Fin net.K, ‖w_t‖ ^ 2

theorem mobileTrajC3Literal_def (net : MobileNetwork) (t : Fin net.T) (n : Fin net.N)
    (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    mobileTrajC3Literal net t n w_t =
      net.zeta0 * (∑ j, ‖net.G1 t n j‖ ^ 2) * ∑ _k : Fin net.K, ‖w_t‖ ^ 2 := rfl

/-- Counterexample showing that using `mobileTrajC3Literal` (line 724) in `\eqref{eq_pris_approx}`
violates `pMaxRis` (`4 > 2`) on a well-posed `K = 2` feasible mobile-UAV network whose actual
active RIS power equals `pMaxRis`. -/
theorem mobileTrajC3Literal_counterexample :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T)
      (sl : MobileTrajSlacks net.K net.T) (t : Fin net.T),
      IsMobileWellPosed net ∧ net.K = 2 ∧ IsMobileFeasible net dec ∧
      sl = canonicalMobileTrajSlacks net dec.uavTraj dec.beamformer dec.risCoeff ∧
      mobileSlotRisPower net dec t = net.pMaxRis ∧
      net.pMaxRis < ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
        (net.sigmaR2 + mobileTrajC3Literal net t n (dec.beamformer t) * sl.v1Tilde t ^ 2) := by
  let ue : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ if k = 0 then !₂[1, 0, 0] else !₂[-1, 0, 0]
  let net : MobileNetwork :=
    { K := 2, N := 1, Nt := 1, T := 1, activeSet := {0}, risLoc := 0, ueLoc := ue,
      g0 := fun _ _ ↦ 0, G1 := fun _ ↦ 1, g2 := fun _ ↦ 0, zeta0 := 1, eps0 := 2, eps1 := 2,
      eps2 := 2, pMaxUav := 2, pMaxRis := 2, aMax := 1, sigmaU2 := 1, sigmaR2 := 0, dMax := 1 }
  let dec : MobileDecision 2 1 1 1 :=
    { sched := fun _ k ↦ if k = 0 then 1 else 0
      uavTraj := fun _ ↦ !₂[0, 0, 1]
      beamformer := fun _ ↦ EuclideanSpace.single 0 (√2 : ℂ)
      risCoeff := fun _ _ ↦ 1 }
  let sl := canonicalMobileTrajSlacks net dec.uavTraj dec.beamformer dec.risCoeff
  have hvNorm : ‖dec.uavTraj 0‖ = 1 := by
    have h1 : ‖dec.uavTraj 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, dec]
    nlinarith [norm_nonneg (dec.uavTraj 0)]
  have hRisNeUe : ∀ k : Fin 2, net.risLoc ≠ net.ueLoc k := fun k h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    fin_cases k <;> norm_num [net, ue] at h0
  have hWell : IsMobileWellPosed net :=
    ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hRisNeUe⟩
  have hSep : IsMobileSeparated net dec.uavTraj :=
    ⟨fun _ k h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
        fin_cases k <;> norm_num [dec, net, ue] at h2,
      fun _ h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
        norm_num [dec, net] at h2,
      hRisNeUe⟩
  have hFeas : IsMobileFeasible net dec := by
    refine ⟨hSep, fun _ ↦ rfl, fun t ↦ Fin.elim0 t,
      fun _ k ↦ by fin_cases k <;> simp [dec],
      fun _ ↦ by norm_num [Fin.sum_univ_two, dec],
      fun _ ↦ by norm_num [dec, net],
      fun _ n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ _ ↦ by norm_num [dec, net],
      fun _ ↦ by rw [mobileSlotRisPower_def]; simp [net, dec, hvNorm]⟩
  refine ⟨net, dec, sl, 0, hWell, rfl, hFeas, rfl, ?_, ?_⟩
  · rw [mobileSlotRisPower_def]; simp [net, dec, hvNorm]
  · simp [sl, mobileTrajC3Literal_def, net, dec, hvNorm]

end TrajectorySlacks

end Papers.arxiv_2306_14008

end
