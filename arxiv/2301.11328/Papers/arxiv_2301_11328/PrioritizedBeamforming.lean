module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Demirhan, Ahmed Alkhateeb, "Cell-Free
   ISAC MIMO Systems: Joint Sensing and Communication Beamforming", arXiv:2301.11328 (v1),
   https://arxiv.org/abs/2301.11328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2301_11328.SystemModel

/-!
# Communication-Prioritized and Sensing-Prioritized Beamforming Designs

This module formalizes the two baseline decoupled beamforming strategies of Demirhan and
Alkhateeb (`arXiv:2301.11328v1`, Sections III and IV):

1. **Communication-prioritized sensing beamforming** (Section III):
   * Conjugate sensing beamforming $\mathbf{f}_{mq}^{\mathrm{CB}}$ (`eq:sensing-CB`) and its
     Cauchy–Schwarz sensing SNR optimality when no communication users are active.
   * Nullspace sensing beamforming $\mathbf{f}_{mq}^{\mathrm{NS}}$ (`eq:sensing-NS`) using
     the orthogonal projector $\mathbf{I} - \mathbf{H}_m(\mathbf{H}_m^H \mathbf{H}_m)^\dagger
     \mathbf{H}_m^H$, proving zero multi-user sensing interference and optimality within the
     communication nullspace.
2. **Sensing-prioritized communication beamforming** (Section IV):
   * Regularized zero-forcing (RZF) communication beamforming (`eq:comm-RZF`) and positive
     definiteness of the regularized Gram matrix.
   * The max-min SINR optimization problem `(P1.1)` (`eq:maxminSINR`), its fixed-SINR
     feasibility problem `(P1.2)` (`eq:SOCP`), the exact second-order cone (SOCP)
     reformulation (`eq:SOCPfinal`), and monotonicity in the target SINR $\gamma$ for
     bisection search.

## Main declarations

* `Papers.«arxiv-2301.11328».conjugateSensingBeam` and
  `Papers.«arxiv-2301.11328».conjugateSensingBeam_optimal`: eq. (15) and its sensing optimality.
* `Papers.«arxiv-2301.11328».commNullspaceProj` and
  `Papers.«arxiv-2301.11328».nullspaceSensingBeam`: eq. (16), zero UE interference
  (`commSinr_with_nullspaceSensingBeam`), and nullspace optimality (`nullspaceSensingBeam_optimal`).
* `Papers.«arxiv-2301.11328».rzfGramMatrix` and `Papers.«arxiv-2301.11328».rzfCommBeam`:
  eq. (17) and per-AP power satisfaction (`vecNormSq_rzfCommBeam`).
* `Papers.«arxiv-2301.11328».IsFeasibleP12`, `Papers.«arxiv-2301.11328».IsFeasibleP12Socp`, and
  `Papers.«arxiv-2301.11328».feasibleP12_iff_socp`: exact equivalence between `(P1.2)` (eq. (19))
  and its SOCP form (eq. (20)).

## Source correspondence

* Section III (`sec:comm-prioritized`, eqs. (15)–(16)): conjugate and nullspace sensing beams.
* Section IV (`sec:sensing-prioritized`, eqs. (17)–(20)): RZF and max-min SINR SOCP design.
-/

@[expose] public section

namespace Papers.arxiv_2301_11328

open scoped ComplexOrder Matrix
open Complex Matrix

noncomputable section

section CommPrioritizedSensing

/-- Conjugate sensing beamforming vector $\mathbf{f}_{mq}^{\mathrm{CB}} =
\sqrt{p_{mq} / N_t} \, \mathbf{a}(\theta_m)$ (eq. (15), `\label{eq:sensing-CB}`). -/
def conjugateSensingBeam {ιMt ιNt : Type*} [Fintype ιNt]
    (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt) : ιNt → ℂ :=
  (Real.sqrt (p / (Fintype.card ιNt : ℝ)) : ℂ) • aTx m

/-- Transmit power of conjugate sensing beamforming equals $p_{mq}$ when
$\|\mathbf{a}(\theta_m)\|_2^2 = N_t$, $N_t > 0$, and $p_{mq} \ge 0$. -/
theorem vecNormSq_conjugateSensingBeam {ιMt ιNt : Type*} [Fintype ιNt]
    (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt)
    (hp : 0 ≤ p) (hNt : 0 < Fintype.card ιNt)
    (ha : vecNormSq (aTx m) = (Fintype.card ιNt : ℝ)) :
    vecNormSq (conjugateSensingBeam aTx p m) = p := by
  have hNt0 : (Fintype.card ιNt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  rw [vecNormSq_def]
  simp only [conjugateSensingBeam, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (div_nonneg hp (Nat.cast_nonneg _)),
    ← Finset.mul_sum]
  rw [← vecNormSq_def, ha, div_mul_cancel₀ _ hNt0]

/-- Complex Cauchy–Schwarz inequality for finite-dimensional vectors:
$|\mathbf{u}^H \mathbf{v}|^2 \le \|\mathbf{u}\|_2^2 \|\mathbf{v}\|_2^2$. -/
lemma normSq_star_dotProduct_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (star u ⬝ᵥ v) ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
    calc ‖star u ⬝ᵥ v‖
        = ‖∑ i : ι, star (u i) * v i‖ := rfl
      _ ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by simp
  have h2 : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  have h3 : Complex.normSq (star u ⬝ᵥ v) ≤ (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 := by
    rw [← Complex.sq_norm]
    exact sq_le_sq' (by linarith [norm_nonneg (star u ⬝ᵥ v)]) h1
  simpa [vecNormSq_def, Complex.sq_norm] using h3.trans h2

/-- Optimality of conjugate sensing beamforming (Section III, eq. (15)): among all beamforming
vectors $\mathbf{w} \in \mathbb{C}^{N_t}$ satisfying $\|\mathbf{w}\|_2^2 \le p_{mq}$,
$\mathbf{f}_{mq}^{\mathrm{CB}}$ maximizes $|\mathbf{a}^H(\theta_m)\mathbf{w}|^2$. -/
theorem conjugateSensingBeam_optimal {ιMt ιNt : Type*} [Fintype ιNt]
    (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt) (w : ιNt → ℂ)
    (hp : 0 ≤ p) (hNt : 0 < Fintype.card ιNt)
    (ha : vecNormSq (aTx m) = (Fintype.card ιNt : ℝ))
    (hw : vecNormSq w ≤ p) :
    Complex.normSq (star (aTx m) ⬝ᵥ w) ≤
      Complex.normSq (star (aTx m) ⬝ᵥ conjugateSensingBeam aTx p m) := by
  have hNt0 : (Fintype.card ιNt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  have hcb : Complex.normSq (star (aTx m) ⬝ᵥ conjugateSensingBeam aTx p m) =
      (Fintype.card ιNt : ℝ) * p := by
    simp only [conjugateSensingBeam, dotProduct_smul, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt (div_nonneg hp (Nat.cast_nonneg _))]
    have him : (star (aTx m) ⬝ᵥ aTx m).im = 0 := by
      simp [dotProduct, Complex.im_sum, mul_comm]
    have hnorm : Complex.normSq (star (aTx m) ⬝ᵥ aTx m) =
        (vecNormSq (aTx m)) ^ 2 := by
      rw [vecNormSq_eq_re_star_dotProduct, Complex.normSq_apply, him]
      ring
    rw [hnorm, ha]
    field_simp
  rw [hcb]
  calc Complex.normSq (star (aTx m) ⬝ᵥ w)
      ≤ vecNormSq (aTx m) * vecNormSq w := normSq_star_dotProduct_le (aTx m) w
    _ = (Fintype.card ιNt : ℝ) * vecNormSq w := by rw [ha]
    _ ≤ (Fintype.card ιNt : ℝ) * p :=
        mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

/-- Per-AP multi-user channel matrix $\mathbf{H}_m = [\mathbf{h}_{m1}, \dots, \mathbf{h}_{mU}]
\in \mathbb{C}^{N_t \times U}$ (Section III). -/
def apChannelMatrix {ιMt ιNt ιU : Type*}
    (h : ιMt → ιU → ιNt → ℂ) (m : ιMt) : Matrix ιNt ιU ℂ :=
  Matrix.of fun i u ↦ h m u i

/-- Orthogonal projector onto the nullspace of $\mathbf{H}_m^H$:
$\mathbf{P}_m^\perp = \mathbf{I} - \mathbf{H}_m(\mathbf{H}_m^H \mathbf{H}_m)^\dagger
\mathbf{H}_m^H$ (Section III, eq. (16)). -/
def commNullspaceProj {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (m : ιMt) : Matrix ιNt ιNt ℂ :=
  let Hm := apChannelMatrix h m
  1 - Hm * (Hmᴴ * Hm).pinv * Hmᴴ

lemma commNullspaceProj_isHermitian {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (m : ιMt) :
    (commNullspaceProj h m).IsHermitian := by
  dsimp only [commNullspaceProj]
  have hgram : ((apChannelMatrix h m)ᴴ * apChannelMatrix h m).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self _
  have hpinv : ((apChannelMatrix h m)ᴴ * apChannelMatrix h m).pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hgram.eq]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hpinv.eq, Matrix.mul_assoc]

lemma conjTranspose_apChannelMatrix_mul_commNullspaceProj {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (m : ιMt) :
    (apChannelMatrix h m)ᴴ * commNullspaceProj h m = 0 := by
  dsimp only [commNullspaceProj]
  set Hm := apChannelMatrix h m
  have hker : (Hmᴴ * Hm).pinv * (Hmᴴ * Hm) = Hm.pinv * Hm :=
    Matrix.pinv_mul_eq_of_ker_eq (Matrix.ker_mulVecLin_conjTranspose_mul_self Hm)
  have hgram : (Hmᴴ * Hm).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Hm
  have hcomm : (Hmᴴ * Hm) * (Hmᴴ * Hm).pinv = (Hmᴴ * Hm).pinv * (Hmᴴ * Hm) := by
    have hh := (Matrix.isHermitian_mul_pinv (Hmᴴ * Hm)).eq
    rw [Matrix.conjTranspose_mul, ← Matrix.pinv_conjTranspose, hgram.eq] at hh
    exact hh.symm
  calc Hmᴴ * (1 - Hm * (Hmᴴ * Hm).pinv * Hmᴴ)
      = Hmᴴ - ((Hmᴴ * Hm) * (Hmᴴ * Hm).pinv) * Hmᴴ := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = Hmᴴ - (Hm.pinv * Hm) * Hmᴴ := by rw [hcomm, hker]
    _ = Hmᴴ - (Hm * Hm.pinv * Hm)ᴴ := by
        have hp : (Hm.pinv * Hm).IsHermitian := Matrix.isHermitian_pinv_mul Hm
        rw [← hp.eq, ← Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self]

lemma commNullspaceProj_mul_self {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (m : ιMt) :
    commNullspaceProj h m * commNullspaceProj h m = commNullspaceProj h m := by
  have hH : (apChannelMatrix h m)ᴴ * commNullspaceProj h m = 0 :=
    conjTranspose_apChannelMatrix_mul_commNullspaceProj h m
  dsimp only [commNullspaceProj]
  set Hm := apChannelMatrix h m
  have hzero : Hm * (Hmᴴ * Hm).pinv * (Hmᴴ * commNullspaceProj h m) = 0 := by
    rw [hH, Matrix.mul_zero]
  calc commNullspaceProj h m * commNullspaceProj h m
      = (1 - Hm * (Hmᴴ * Hm).pinv * Hmᴴ) * commNullspaceProj h m := rfl
    _ = commNullspaceProj h m -
          Hm * (Hmᴴ * Hm).pinv * (Hmᴴ * commNullspaceProj h m) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = commNullspaceProj h m := by rw [hzero, sub_zero]

/-- Nullspace (NS) sensing beamforming vector $\mathbf{f}_{mq}^{\mathrm{NS}}$ obtained by
projecting $\mathbf{a}(\theta_m)$ onto the orthogonal complement of the UE channels
(eq. (16), `\label{eq:sensing-NS}`). -/
def nullspaceSensingBeam {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt) : ιNt → ℂ :=
  let proj := commNullspaceProj h m *ᵥ aTx m
  let nrm := Real.sqrt (vecNormSq proj)
  if nrm = 0 then 0 else (Real.sqrt p / nrm : ℂ) • proj

/-- Nullspace sensing beamforming eliminates all sensing interference at every UE
$u \in \mathcal{U}$ (Section III). -/
theorem inner_channel_nullspaceSensingBeam_eq_zero {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt) (u : ιU) :
    star (h m u) ⬝ᵥ nullspaceSensingBeam h aTx p m = 0 := by
  dsimp only [nullspaceSensingBeam]
  split_ifs with h0
  · simp
  · rw [dotProduct_smul, smul_eq_mul]
    have horth : star (h m u) ⬝ᵥ (commNullspaceProj h m *ᵥ aTx m) = 0 := by
      have hrow : (((apChannelMatrix h m)ᴴ * commNullspaceProj h m) *ᵥ aTx m) u = 0 := by
        rw [conjTranspose_apChannelMatrix_mul_commNullspaceProj, Matrix.zero_mulVec, Pi.zero_apply]
      rw [← Matrix.mulVec_mulVec] at hrow
      simpa [mulVec, dotProduct, apChannelMatrix, Matrix.conjTranspose_apply] using hrow
    rw [horth, mul_zero]

/-- Adding nullspace sensing beams does not degrade or alter the communication SINR of any UE
(Section III). -/
theorem commSinr_with_nullspaceSensingBeam {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιNt] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (aTx : ιMt → ιNt → ℂ)
    (fComm : ιMt → ιU → ιNt → ℂ) (pS : ιMt → ιQ → ℝ) (sigmaSq : ιU → ℝ) (u : ιU) :
    let fJoint : ιMt → ιU ⊕ ιQ → ιNt → ℂ :=
      fun m ↦ Sum.elim (fComm m) (fun q ↦ nullspaceSensingBeam h aTx (pS m q) m)
    let fZeroS : ιMt → ιU ⊕ ιQ → ιNt → ℂ := fun m ↦ Sum.elim (fComm m) (fun _ ↦ 0)
    commSinr h fJoint sigmaSq u = commSinr h fZeroS sigmaSq u := by
  intro fJoint fZeroS
  simp only [commSinr_def, stacked_inner_eq_sum_ap, fJoint, fZeroS, Sum.elim_inl, Sum.elim_inr]
  simp_rw [inner_channel_nullspaceSensingBeam_eq_zero]
  simp

/-- Nullspace sensing beamforming uses exact power $p_{mq}$ whenever
$\mathbf{P}_m^\perp \mathbf{a}(\theta_m) \neq 0$ and $p_{mq} \ge 0$. -/
theorem vecNormSq_nullspaceSensingBeam {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt)
    (hp : 0 ≤ p) (hne : commNullspaceProj h m *ᵥ aTx m ≠ 0) :
    vecNormSq (nullspaceSensingBeam h aTx p m) = p := by
  dsimp only [nullspaceSensingBeam]
  set proj := commNullspaceProj h m *ᵥ aTx m
  set nrm := Real.sqrt (vecNormSq proj)
  have hpos : 0 < vecNormSq proj := by
    rw [vecNormSq_def]
    refine Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hnrm : nrm ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [hnrm, ↓reduceIte, vecNormSq_def, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    ← Complex.ofReal_div, Complex.normSq_ofReal, ← Finset.mul_sum]
  rw [← vecNormSq_def]
  have hnrmSq : nrm ^ 2 = vecNormSq proj := Real.sq_sqrt hpos.le
  calc (Real.sqrt p / nrm) * (Real.sqrt p / nrm) * vecNormSq proj
      = (Real.sqrt p * Real.sqrt p) * (vecNormSq proj / nrm ^ 2) := by ring
    _ = p * 1 := by rw [Real.mul_self_sqrt hp, hnrmSq, div_self hpos.ne']
    _ = p := mul_one p

/-- Optimality of nullspace sensing beamforming (Section III, eq. (16)): among all vectors
$\mathbf{w} \in \mathbb{C}^{N_t}$ in the communication nullspace ($\mathbf{H}_m^H \mathbf{w} = 0$)
with $\|\mathbf{w}\|_2^2 \le p_{mq}$, $\mathbf{f}_{mq}^{\mathrm{NS}}$ maximizes
$|\mathbf{a}^H(\theta_m)\mathbf{w}|^2$. -/
theorem nullspaceSensingBeam_optimal {ιMt ιNt ιU : Type*}
    [Fintype ιNt] [Fintype ιU] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (aTx : ιMt → ιNt → ℂ) (p : ℝ) (m : ιMt) (w : ιNt → ℂ)
    (hp : 0 ≤ p) (hne : commNullspaceProj h m *ᵥ aTx m ≠ 0)
    (hnull : (apChannelMatrix h m)ᴴ *ᵥ w = 0)
    (hw : vecNormSq w ≤ p) :
    Complex.normSq (star (aTx m) ⬝ᵥ w) ≤
      Complex.normSq (star (aTx m) ⬝ᵥ nullspaceSensingBeam h aTx p m) := by
  set P := commNullspaceProj h m
  have hPw : P *ᵥ w = w := by
    dsimp only [P, commNullspaceProj]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hnull,
      Matrix.mulVec_zero, sub_zero]
  have hinner : star (aTx m) ⬝ᵥ w = star (P *ᵥ aTx m) ⬝ᵥ w := by
    calc star (aTx m) ⬝ᵥ w
        = star (aTx m) ⬝ᵥ (P *ᵥ w) := by rw [hPw]
      _ = (star (aTx m) ᵥ* P) ⬝ᵥ w := Matrix.dotProduct_mulVec (star (aTx m)) P w
      _ = star (Pᴴ *ᵥ aTx m) ⬝ᵥ w := by
          congr 1
          ext j
          simp only [vecMul, dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul, star_star]
      _ = star (P *ᵥ aTx m) ⬝ᵥ w := by rw [(commNullspaceProj_isHermitian h m).eq]
  have hpos : 0 < vecNormSq (P *ᵥ aTx m) := by
    rw [vecNormSq_def]
    refine Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hnrm : Real.sqrt (vecNormSq (P *ᵥ aTx m)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hns : Complex.normSq (star (aTx m) ⬝ᵥ nullspaceSensingBeam h aTx p m) =
      p * vecNormSq (P *ᵥ aTx m) := by
    have hns_def : nullspaceSensingBeam h aTx p m =
        (Real.sqrt p / Real.sqrt (vecNormSq (P *ᵥ aTx m)) : ℂ) • (P *ᵥ aTx m) := by
      dsimp only [nullspaceSensingBeam]
      change (if Real.sqrt (vecNormSq (P *ᵥ aTx m)) = 0 then 0 else _) = _
      exact ite_eq_right_iff.mpr fun h0 ↦ (hnrm h0).elim
    rw [hns_def, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, ← Complex.ofReal_div,
      Complex.normSq_ofReal]
    have hinnerSelf : star (aTx m) ⬝ᵥ (P *ᵥ aTx m) =
        star (P *ᵥ aTx m) ⬝ᵥ (P *ᵥ aTx m) := by
      calc star (aTx m) ⬝ᵥ (P *ᵥ aTx m)
          = star (aTx m) ⬝ᵥ ((P * P) *ᵥ aTx m) := by rw [commNullspaceProj_mul_self]
        _ = star (aTx m) ⬝ᵥ (P *ᵥ (P *ᵥ aTx m)) := by rw [Matrix.mulVec_mulVec]
        _ = (star (aTx m) ᵥ* P) ⬝ᵥ (P *ᵥ aTx m) :=
            Matrix.dotProduct_mulVec (star (aTx m)) P (P *ᵥ aTx m)
        _ = star (P *ᵥ aTx m) ⬝ᵥ (P *ᵥ aTx m) := by
            congr 1
            ext j
            have hH := (commNullspaceProj_isHermitian h m).eq
            simp only [vecMul, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hij : star (P i j) = P j i := congrFun (congrFun hH j) i
            rw [← hij, star_star]
    rw [hinnerSelf]
    have him : (star (P *ᵥ aTx m) ⬝ᵥ (P *ᵥ aTx m)).im = 0 := by
      simp [dotProduct, Complex.im_sum, mul_comm]
    have hnorm : Complex.normSq (star (P *ᵥ aTx m) ⬝ᵥ (P *ᵥ aTx m)) =
        (vecNormSq (P *ᵥ aTx m)) ^ 2 := by
      rw [vecNormSq_eq_re_star_dotProduct, Complex.normSq_apply, him]
      ring
    rw [hnorm]
    have hsq : Real.sqrt (vecNormSq (P *ᵥ aTx m)) ^ 2 = vecNormSq (P *ᵥ aTx m) :=
      Real.sq_sqrt hpos.le
    calc (Real.sqrt p / Real.sqrt (vecNormSq (P *ᵥ aTx m))) *
          (Real.sqrt p / Real.sqrt (vecNormSq (P *ᵥ aTx m))) * vecNormSq (P *ᵥ aTx m) ^ 2
        = (Real.sqrt p * Real.sqrt p) *
            (vecNormSq (P *ᵥ aTx m) ^ 2 / Real.sqrt (vecNormSq (P *ᵥ aTx m)) ^ 2) := by ring
      _ = p * (vecNormSq (P *ᵥ aTx m) ^ 2 / vecNormSq (P *ᵥ aTx m)) := by
          rw [Real.mul_self_sqrt hp, hsq]
      _ = p * vecNormSq (P *ᵥ aTx m) := by
          rw [sq, mul_div_cancel_right₀ _ hpos.ne']
  rw [hinner, hns, mul_comm p]
  exact (normSq_star_dotProduct_le (P *ᵥ aTx m) w).trans
    (mul_le_mul_of_nonneg_left hw (vecNormSq_nonneg _))

end CommPrioritizedSensing

section SensingPrioritizedComm

/-- Regularized zero-forcing (RZF) Gram matrix
$\lambda \mathbf{I} + \sum_{u' \in \mathcal{U}} \mathbf{h}_{u'} \mathbf{h}_{u'}^H$
(Section IV, eq. (17)). -/
def rzfGramMatrix {ιMt ιNt ιU : Type*}
    [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (lam : ℝ) :
    Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  (lam : ℂ) • (1 : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) +
    ∑ u' : ιU, userChannelMatrix h u'

/-- For any $\lambda > 0$, the RZF Gram matrix is Hermitian positive definite (`Matrix.PosDef`),
hence invertible (Section IV, eq. (17)). -/
theorem rzfGramMatrix_posDef {ιMt ιNt ιU : Type*}
    [Finite ιMt] [Finite ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    (rzfGramMatrix h lam).PosDef := by
  have : Fintype ιMt := Fintype.ofFinite ιMt
  have : Fintype ιNt := Fintype.ofFinite ιNt
  have h1 : ((lam : ℂ) • (1 : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hlam)
  have h2 : (∑ u' : ιU, userChannelMatrix h u').PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun u' _ ↦ ?_
    rw [userChannelMatrix_def]
    exact outerSelf_posSemidef _
  exact Matrix.PosDef.add_posSemidef h1 h2

/-- Unnormalized RZF beamforming vector $\tilde{\mathbf{f}}_u^{\mathrm{RZF}} =
(\lambda \mathbf{I} + \sum_{u'} \mathbf{h}_{u'} \mathbf{h}_{u'}^H)^{-1} \mathbf{h}_u$
(eq. (17), `\label{eq:comm-RZF}`). -/
def unnormalizedRzfBeam {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (lam : ℝ) (u : ιU) : ιMt × ιNt → ℂ :=
  (rzfGramMatrix h lam)⁻¹ *ᵥ stackedChannel h u

/-- Normalized per-AP RZF communication beamforming vector $\mathbf{f}_{mu}^{\mathrm{RZF}}$
allocated power $p_{mu}$ (Section IV, eq. (17)). -/
def rzfCommBeam {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (lam : ℝ) (p : ιMt → ιU → ℝ)
    (m : ιMt) (u : ιU) : ιNt → ℂ :=
  let raw : ιNt → ℂ := fun i ↦ unnormalizedRzfBeam h lam u (m, i)
  let nrm := Real.sqrt (vecNormSq raw)
  if nrm = 0 then 0 else (Real.sqrt (p m u) / nrm : ℂ) • raw

/-- Normalized RZF communication beam satisfies exact per-stream power $p_{mu}$ when non-zero
and $p_{mu} \ge 0$. -/
theorem vecNormSq_rzfCommBeam {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (lam : ℝ) (p : ιMt → ιU → ℝ)
    (m : ιMt) (u : ιU) (hp : 0 ≤ p m u)
    (hne : (fun i : ιNt ↦ unnormalizedRzfBeam h lam u (m, i)) ≠ 0) :
    vecNormSq (rzfCommBeam h lam p m u) = p m u := by
  dsimp only [rzfCommBeam]
  set raw : ιNt → ℂ := fun i ↦ unnormalizedRzfBeam h lam u (m, i)
  set nrm := Real.sqrt (vecNormSq raw)
  have hpos : 0 < vecNormSq raw := by
    rw [vecNormSq_def]
    refine Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hnrm : nrm ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [hnrm, ↓reduceIte, vecNormSq_def, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    ← Complex.ofReal_div, Complex.normSq_ofReal, ← Finset.mul_sum]
  rw [← vecNormSq_def]
  have hnrmSq : nrm ^ 2 = vecNormSq raw := Real.sq_sqrt hpos.le
  calc (Real.sqrt (p m u) / nrm) * (Real.sqrt (p m u) / nrm) * vecNormSq raw
      = (Real.sqrt (p m u) * Real.sqrt (p m u)) * (vecNormSq raw / nrm ^ 2) := by ring
    _ = p m u * 1 := by rw [Real.mul_self_sqrt hp, hnrmSq, div_self hpos.ne']
    _ = p m u := mul_one _

/-- Feasibility of communication beamforming vectors $\{\mathbf{f}_{mu}\}$ for the fixed-SINR
problem `(P1.2)` given sensing beams $\{\mathbf{f}_{mq}\}$ (eq. (19), `\label{eq:SOCP}`). -/
def IsFeasibleP12 {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (fSens : ιMt → ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (Pc : ιMt → ℝ) (gamma : ℝ)
    (fComm : ιMt → ιU → ιNt → ℂ) : Prop :=
  (∀ u : ιU, commSinr h (fun m ↦ Sum.elim (fComm m) (fSens m)) sigmaSq u ≥ gamma) ∧
  (∀ m : ιMt, ∑ u : ιU, vecNormSq (fComm m u) ≤ Pc m)

/-- Second-order cone (SOCP) reformulation of `(P1.2)` (eq. (20), `\label{eq:SOCPfinal}`):
$\sqrt{1 + \gamma^{-1}} \, \mathrm{Re}\!\left(\sum_{m \in \mathcal{M}_t} \mathbf{h}_{mu}^H
\mathbf{f}_{mu}\right) \ge \sqrt{\sum_{s \in \mathcal{S}} \left|\sum_{m \in \mathcal{M}_t}
\mathbf{h}_{mu}^H \mathbf{f}_{ms}\right|^2 + \sigma_u^2}$. -/
def IsFeasibleP12Socp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    (h : ιMt → ιU → ιNt → ℂ) (fSens : ιMt → ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (Pc : ιMt → ℝ) (gamma : ℝ)
    (fComm : ιMt → ιU → ιNt → ℂ) : Prop :=
  (∀ u : ιU,
    Real.sqrt (1 + gamma⁻¹) *
      (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re ≥
    Real.sqrt ((∑ s : ιU ⊕ ιQ,
      Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) s)) + sigmaSq u)) ∧
  (∀ m : ιMt, ∑ u : ιU, vecNormSq (fComm m u) ≤ Pc m)

/-- Monotonicity of `(P1.2)` feasibility in the target SINR $\gamma > 0$, enabling bisection
over $[\gamma_{\min}, \gamma_{\max}]$ for `(P1.1)` (Section IV). -/
theorem feasibleP12_anti {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (fSens : ιMt → ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (Pc : ιMt → ℝ) {gamma1 gamma2 : ℝ}
    (hle : gamma1 ≤ gamma2) (fComm : ιMt → ιU → ιNt → ℂ)
    (hfeas : IsFeasibleP12 h fSens sigmaSq Pc gamma2 fComm) :
    IsFeasibleP12 h fSens sigmaSq Pc gamma1 fComm :=
  ⟨fun u ↦ hle.trans (hfeas.1 u), hfeas.2⟩

/-- Exact feasibility equivalence between `(P1.2)` (eq. (19)) and its second-order cone
reformulation (eq. (20)) for $\gamma > 0$ and $\sigma_u^2 > 0$ (Section IV). -/
theorem feasibleP12_iff_socp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (fSens : ιMt → ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (Pc : ιMt → ℝ) {gamma : ℝ}
    (hgamma : 0 < gamma) (hsigma : ∀ u : ιU, 0 < sigmaSq u) :
    (∃ fComm, IsFeasibleP12 h fSens sigmaSq Pc gamma fComm) ↔
      (∃ fComm, IsFeasibleP12Socp h fSens sigmaSq Pc gamma fComm) := by
  have h1g : 0 < 1 + gamma⁻¹ := by positivity
  constructor
  · rintro ⟨fComm, hsinr, hpow⟩
    let phi : ιU → ℂ := fun u ↦
      let z := ∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u
      if z = 0 then 1 else star z / (Real.sqrt (Complex.normSq z) : ℂ)
    have hphi_norm : ∀ u : ιU, Complex.normSq (phi u) = 1 := by
      intro u
      dsimp only [phi]
      set z := ∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u
      split_ifs with hz
      · simp
      · have hzpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
        rw [Complex.normSq_div, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal,
          Real.mul_self_sqrt hzpos.le, div_self hzpos.ne']
    let fRot : ιMt → ιU → ιNt → ℂ := fun m u ↦ phi u • fComm m u
    refine ⟨fRot, fun u ↦ ?_, fun m ↦ ?_⟩
    · have hrot_u : (∑ m : ιMt, star (h m u) ⬝ᵥ fRot m u) =
          (Real.sqrt (Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u)) : ℂ) := by
        dsimp only [fRot, phi]
        set z := ∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u
        have hsum : (∑ m : ιMt, star (h m u) ⬝ᵥ (phi u • fComm m u)) = phi u * z := by
          simp only [dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
          rfl
        dsimp only [phi] at hsum
        rw [hsum]
        split_ifs with hz
        · have hz' : z = 0 := hz
          rw [hz']
          simp
        · have hzpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
          have hsqpos : (Real.sqrt (Complex.normSq z) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hzpos).ne'
          calc (star z / (Real.sqrt (Complex.normSq z) : ℂ)) * z
              = (star z * z) / (Real.sqrt (Complex.normSq z) : ℂ) := div_mul_eq_mul_div _ _ _
            _ = (Complex.normSq z : ℂ) / (Real.sqrt (Complex.normSq z) : ℂ) := by
                rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
            _ = (Real.sqrt (Complex.normSq z) : ℂ) := by
                rw [div_eq_iff hsqpos]
                exact_mod_cast (Real.mul_self_sqrt hzpos.le).symm
      have hre : (∑ m : ιMt, star (h m u) ⬝ᵥ fRot m u).re =
          Real.sqrt (Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u)) := by
        rw [hrot_u, Complex.ofReal_re]
      have hterm_u' : ∀ u' : ιU,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ
            Sum.elim (fRot m) (fSens m) (Sum.inl u')) =
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ
            Sum.elim (fComm m) (fSens m) (Sum.inl u')) := by
        intro u'
        simp only [Sum.elim_inl, fRot, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum,
          Complex.normSq_mul, hphi_norm u', one_mul]
      have hterm_q : ∀ q : ιQ,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fRot m) (fSens m) (Sum.inr q)) =
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) (Sum.inr q)) :=
        fun _ ↦ rfl
      have hden : 0 < (∑ u' ∈ Finset.univ.erase u,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) (Sum.inl u'))) +
          (∑ q : ιQ,
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) (Sum.inr q))) +
          sigmaSq u := by
        have h1 : 0 ≤ ∑ u' ∈ Finset.univ.erase u,
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) (Sum.inl u')) :=
          Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
        have h2 : 0 ≤ ∑ q : ιQ,
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) (Sum.inr q)) :=
          Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
        linarith [hsigma u]
      have hsu := hsinr u
      rw [← commSinrPerAp_eq_commSinr, commSinrPerAp_def, ge_iff_le, le_div_iff₀ hden] at hsu
      have hquad : (∑ s : ιU ⊕ ιQ,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fRot m) (fSens m) s)) + sigmaSq u ≤
          (1 + gamma⁻¹) * Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) := by
        rw [Fintype.sum_sum_type]
        simp_rw [hterm_u', hterm_q]
        rw [← Finset.add_sum_erase Finset.univ
          (fun u' : ιU ↦ Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ
            Sum.elim (fComm m) (fSens m) (Sum.inl u'))) (Finset.mem_univ u)]
        simp only [Sum.elim_inl, Sum.elim_inr] at hsu ⊢
        have hmul : gamma * ((∑ u' ∈ Finset.univ.erase u,
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u')) +
            (∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fSens m q)) + sigmaSq u) ≤
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) := hsu
        have hdiv := (le_div_iff₀' hgamma).mpr hmul
        have hinv : Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) / gamma =
            gamma⁻¹ * Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) :=
          div_eq_inv_mul _ _
        rw [hinv] at hdiv
        linarith
      rw [ge_iff_le, hre, ← Real.sqrt_mul h1g.le]
      exact Real.sqrt_le_sqrt hquad
    · have hvec : ∀ u : ιU, vecNormSq (fRot m u) = vecNormSq (fComm m u) := fun u ↦ by
        simp only [fRot, vecNormSq_def, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
          hphi_norm u, one_mul]
      simp_rw [hvec]
      exact hpow m
  · rintro ⟨fComm, hsocp, hpow⟩
    refine ⟨fComm, fun u ↦ ?_, hpow⟩
    have h1 := hsocp u
    have hrhs_nonneg : 0 ≤ (∑ s : ιU ⊕ ιQ,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ
          Sum.elim (fComm m) (fSens m) s)) + sigmaSq u := by
      have hsum0 : 0 ≤ ∑ s : ιU ⊕ ιQ,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) s) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      linarith [hsigma u]
    have hre_nonneg : 0 ≤ (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re := by
      have hsq_nonneg : 0 ≤ Real.sqrt ((∑ s : ιU ⊕ ιQ,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ
            Sum.elim (fComm m) (fSens m) s)) + sigmaSq u) :=
        Real.sqrt_nonneg _
      have hprod : 0 ≤ Real.sqrt (1 + gamma⁻¹) *
          (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re := hsq_nonneg.trans h1
      exact nonneg_of_mul_nonneg_right hprod (Real.sqrt_pos.mpr h1g)
    have hre_sq : ((∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re) ^ 2 ≤
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) := by
      rw [Complex.normSq_apply]
      nlinarith
    have hsq1 : ((∑ s : ιU ⊕ ιQ,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) s)) + sigmaSq u) ≤
        (1 + gamma⁻¹) * ((∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re) ^ 2 := by
      have hsq_le := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt hrhs_nonneg] at hsq_le
      calc (∑ s : ιU ⊕ ιQ,
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) s)) + sigmaSq u
          ≤ (Real.sqrt (1 + gamma⁻¹) * (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re) *
              (Real.sqrt (1 + gamma⁻¹) * (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re) := hsq_le
        _ = (Real.sqrt (1 + gamma⁻¹) * Real.sqrt (1 + gamma⁻¹)) *
              ((∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re) ^ 2 := by ring
        _ = (1 + gamma⁻¹) * ((∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u).re) ^ 2 := by
            rw [Real.mul_self_sqrt h1g.le]
    have hquad : (∑ s : ιU ⊕ ιQ,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ Sum.elim (fComm m) (fSens m) s)) + sigmaSq u ≤
        (1 + gamma⁻¹) * Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) :=
      hsq1.trans (mul_le_mul_of_nonneg_left hre_sq h1g.le)
    rw [Fintype.sum_sum_type, ← Finset.add_sum_erase Finset.univ
      (fun u' : ιU ↦ Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ
        Sum.elim (fComm m) (fSens m) (Sum.inl u'))) (Finset.mem_univ u)] at hquad
    simp only [Sum.elim_inl, Sum.elim_inr] at hquad
    have hden : 0 < (∑ u' ∈ Finset.univ.erase u,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u')) +
        (∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fSens m q)) + sigmaSq u := by
      have h2 : 0 ≤ ∑ u' ∈ Finset.univ.erase u,
          Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u') :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      have h3 : 0 ≤ ∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fSens m q) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      linarith [hsigma u]
    rw [← commSinrPerAp_eq_commSinr, commSinrPerAp_def, ge_iff_le]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [le_div_iff₀ hden]
    have hrem : (∑ u' ∈ Finset.univ.erase u,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u')) +
        (∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fSens m q)) + sigmaSq u ≤
        gamma⁻¹ * Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) := by
      linarith
    have hdiv_le : (∑ u' ∈ Finset.univ.erase u,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u')) +
        (∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fSens m q)) + sigmaSq u ≤
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ fComm m u) / gamma := by
      rwa [div_eq_inv_mul]
    exact (le_div_iff₀' hgamma).mp hdiv_le

end SensingPrioritizedComm

end

end Papers.arxiv_2301_11328
