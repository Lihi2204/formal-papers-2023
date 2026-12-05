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

public import PaperLib.Analysis.Matrix.RankOneProjection
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2301_11328.SystemModel
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Joint Sensing and Communication Beamforming SDP and Rank-One Reconstruction

This module formalizes the joint sensing and communication (JSC) beamforming problem `(P2.1)`,
its rank-constrained semidefinite program reformulation `(P2.1-SDP)`, its semidefinite relaxation
`(P2.1-SDR)`, and the exact rank-one reconstruction theorem (Proposition 1) of Demirhan and
Alkhateeb (`arXiv:2301.11328v1`, Section V and Appendix C).

## Main declarations

* `Papers.«arxiv-2301.11328».IsFeasibleP21`: feasibility of beamforming vectors
  $\{\mathbf{f}_{ms}\}$ for `(P2.1)` (eq. (21)).
* `Papers.«arxiv-2301.11328».IsFeasibleP21Sdr` and `Papers.«arxiv-2301.11328».IsFeasibleP21Sdp`:
  feasibility of $(\{\mathbf{F}_u\}_{u \in \mathcal{U}}, \mathbf{F}_{\mathcal{Q}})$ for
  `(P2.1-SDR)` and `(P2.1-SDP)` (eq. (27)).
* `Papers.«arxiv-2301.11328».sinr_ge_iff_sdpTrace`: equivalence between the fractional SINR
  constraint $\mathrm{SINR}_u^{(\mathrm{c})} \ge \gamma_u$ and the linear SDP trace inequality
  (eq. (25)).
* `Papers.«arxiv-2301.11328».feasibleP21_to_p21Sdp` and
  `Papers.«arxiv-2301.11328».feasibleP21Sdp_to_p21`: exact equivalence between `(P2.1)` and
  `(P2.1-SDP)`.
* `Papers.«arxiv-2301.11328».reconstructedCommBeam`, `Papers.«arxiv-2301.11328».reconstructedFu`,
  `Papers.«arxiv-2301.11328».reconstructedFQ`, `Papers.«arxiv-2301.11328».reconstructedSensingBeam`,
  and `Papers.«arxiv-2301.11328».proposition1_rankOne_reconstruction`: Proposition 1 rank-one
  reconstruction from any `(P2.1-SDR)` solution and spectral extraction of sensing beams when
  $\mathrm{rank}(\mathbf{F}''_{\mathcal{Q}}) \le Q$.

## Source correspondence

* Section V (`sec:beamforming`, eqs. (21)–(30)): `(P2.1)`, `(P2.1-SDP)`, `(P2.1-SDR)`, and
  Proposition 1.
* Appendix C (`sec:appendixb`, eqs. (59)–(60)): proof of Proposition 1.
-/

public section

namespace Papers.arxiv_2301_11328

open scoped ComplexOrder InnerProductSpace Matrix
open Complex Matrix

noncomputable section

section ProblemFormulations

/-- Feasibility predicate for the joint sensing and communication beamforming problem `(P2.1)`
(eq. (21), `\label{eq:JSC}`): per-UE communication SINR constraints
$\mathrm{SINR}_u^{(\mathrm{c})} \ge \gamma_u$ and per-AP transmit power budgets
$\sum_{s \in \mathcal{S}} \|\mathbf{f}_{ms}\|_2^2 \le P_m$. -/
@[expose] def IsFeasibleP21 {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) : Prop :=
  (∀ u : ιU, gamma u ≤ commSinr h f sigmaSq u) ∧
    (∀ m : ιMt, ∑ s : ιU ⊕ ιQ, vecNormSq (f m s) ≤ P m)

/-- Definitional expansion of `IsFeasibleP21`. -/
theorem isFeasibleP21_iff {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) :
    IsFeasibleP21 h gamma sigmaSq P f ↔
      (∀ u : ιU, gamma u ≤ commSinr h f sigmaSq u) ∧
        (∀ m : ιMt, ∑ s : ιU ⊕ ιQ, vecNormSq (f m s) ≤ P m) :=
  Iff.rfl

/-- Feasibility predicate for the semidefinite relaxation `(P2.1-SDR)` (eqs. (27a)–(27c),
`\label{eq:JSCSDP-1}`–`\label{eq:JSCSDP-3}`): positive semidefinite beamforming matrices
$\{\mathbf{F}_u\}_{u \in \mathcal{U}}$ and $\mathbf{F}_{\mathcal{Q}}$ satisfying the
linearized SINR constraints and per-AP power constraints. -/
@[expose] def IsFeasibleP21Sdr {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) : Prop :=
  (∀ u : ιU, sigmaSq u ≤
    (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re -
      ((userChannelMatrix h u * ((∑ u' : ιU, Fu u') + FQ)).trace).re) ∧
    (∀ m : ιMt,
      ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, Fu u') + FQ)).trace).re ≤ P m) ∧
    (∀ u : ιU, (Fu u).PosSemidef) ∧
    FQ.PosSemidef

/-- Definitional expansion of `IsFeasibleP21Sdr`. -/
theorem isFeasibleP21Sdr_iff {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    IsFeasibleP21Sdr h gamma sigmaSq P Fu FQ ↔
      (∀ u : ιU, sigmaSq u ≤
        (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re -
          ((userChannelMatrix h u * ((∑ u' : ιU, Fu u') + FQ)).trace).re) ∧
        (∀ m : ιMt,
          ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, Fu u') + FQ)).trace).re ≤ P m) ∧
        (∀ u : ιU, (Fu u).PosSemidef) ∧
        FQ.PosSemidef :=
  Iff.rfl

/-- Feasibility predicate for the rank-constrained semidefinite program `(P2.1-SDP)` (eq. (27),
`\label{eq:JSCSDP}`): `(P2.1-SDR)` feasibility together with $\mathrm{rank}(\mathbf{F}_u) = 1$
for all $u \in \mathcal{U}$ and $\mathrm{rank}(\mathbf{F}_{\mathcal{Q}}) \le Q$. -/
@[expose] def IsFeasibleP21Sdp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) : Prop :=
  IsFeasibleP21Sdr h gamma sigmaSq P Fu FQ ∧
    (∀ u : ιU, (Fu u).rank = 1) ∧
    FQ.rank ≤ Fintype.card ιQ

/-- Definitional expansion of `IsFeasibleP21Sdp`. -/
theorem isFeasibleP21Sdp_iff {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιMt] [DecidableEq ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    IsFeasibleP21Sdp (ιQ := ιQ) h gamma sigmaSq P Fu FQ ↔
      IsFeasibleP21Sdr h gamma sigmaSq P Fu FQ ∧
        (∀ u : ιU, (Fu u).rank = 1) ∧
        FQ.rank ≤ Fintype.card ιQ :=
  Iff.rfl

/-- `(P2.1-SDR)` relaxes `(P2.1-SDP)` by dropping the rank constraints. -/
theorem p21Sdr_relaxes_p21Sdp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιMt] [DecidableEq ιNt]
    {h : ιMt → ιU → ιNt → ℂ} {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdp : IsFeasibleP21Sdp (ιQ := ιQ) h gamma sigmaSq P Fu FQ) :
    IsFeasibleP21Sdr h gamma sigmaSq P Fu FQ :=
  hSdp.1

/-- Sensing SNR objective of `(P2.1-SDP)` and `(P2.1-SDR)` expressed in terms of
$\{\mathbf{F}_u\}_{u \in \mathcal{U}}$ and $\mathbf{F}_{\mathcal{Q}} = \sum_{q \in \mathcal{Q}}
\mathbf{F}_q$ (eqs. (23) and (27a)). -/
@[expose] def sdpTotalObjective {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) : ℝ :=
  ((sensingMatrix aTx zetaSq * ((∑ u' : ιU, Fu u') + FQ)).trace).re / ∑ mr : ιMr, varsigSq mr

/-- Definitional formula for `sdpTotalObjective`. -/
theorem sdpTotalObjective_def {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    sdpTotalObjective aTx zetaSq varsigSq Fu FQ =
      ((sensingMatrix aTx zetaSq * ((∑ u' : ιU, Fu u') + FQ)).trace).re / ∑ mr : ιMr, varsigSq mr :=
  rfl

/-- Agreement between `sensingSnrSdp` indexed by $\mathcal{U} \oplus \mathcal{Q}$ and
`sdpTotalObjective` grouped into $\{\mathbf{F}_u\}$ and $\mathbf{F}_{\mathcal{Q}}$. -/
theorem sensingSnrSdp_eq_sdpTotalObjective {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ)
    (F : ιU ⊕ ιQ → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    sensingSnrSdp aTx zetaSq varsigSq F =
      sdpTotalObjective aTx zetaSq varsigSq
        (fun u ↦ F (Sum.inl u)) (∑ q : ιQ, F (Sum.inr q)) := by
  rw [sensingSnrSdp_def, sdpTotalObjective_def, Fintype.sum_sum_type]

end ProblemFormulations

section EquivalenceP21AndSdp

private lemma trace_outerSelf_mul_outerSelf {ι : Type*} [Fintype ι] (w v : ι → ℂ) :
    ((outerSelf w * outerSelf v).trace).re = Complex.normSq (star w ⬝ᵥ v) := by
  rw [trace_mul_outerSelf]
  have hmul : star v ⬝ᵥ (outerSelf w *ᵥ v) =
      star (star w ⬝ᵥ v) * (star w ⬝ᵥ v) := by
    simp only [dotProduct, mulVec, outerSelf_apply, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]

private lemma trace_userChannelMatrix_mul_outerSelf {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) (v : ιMt × ιNt → ℂ) :
    ((userChannelMatrix h u * outerSelf v).trace).re =
      Complex.normSq (star (stackedChannel h u) ⬝ᵥ v) :=
  trace_outerSelf_mul_outerSelf (stackedChannel h u) v

/-- Equivalence between the fractional communication SINR constraint
$\mathrm{SINR}_u^{(\mathrm{c})} \ge \gamma_u$ and the linear SDP trace constraint
$(1 + \gamma_u^{-1}) \mathrm{Tr}(\mathbf{Q}_u \mathbf{f}_u \mathbf{f}_u^H) -
\mathrm{Tr}(\mathbf{Q}_u \sum_s \mathbf{f}_s \mathbf{f}_s^H) \ge \sigma_u^2$ (eq. (25)). -/
theorem sinr_ge_iff_sdpTrace {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (u : ιU)
    (hgamma : 0 < gamma u) (hsigma : 0 < sigmaSq u) :
    gamma u ≤ commSinr h f sigmaSq u ↔
      sigmaSq u ≤
        (1 + (gamma u)⁻¹) *
          ((userChannelMatrix h u * outerSelf (stackedBeam f (Sum.inl u))).trace).re -
          ((userChannelMatrix h u * ∑ s : ιU ⊕ ιQ, outerSelf (stackedBeam f s)).trace).re := by
  let S : ℝ := Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u))
  let I : ℝ :=
    (∑ u' ∈ Finset.univ.erase u,
        Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u'))) +
      (∑ q : ιQ, Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inr q)))
  have hI_nonneg : 0 ≤ I :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  have hdenom_pos : 0 < I + sigmaSq u := add_pos_of_nonneg_of_pos hI_nonneg hsigma
  have hFu_tr :
      ((userChannelMatrix h u * outerSelf (stackedBeam f (Sum.inl u))).trace).re = S :=
    trace_userChannelMatrix_mul_outerSelf h u (stackedBeam f (Sum.inl u))
  have hsum_tr :
      ((userChannelMatrix h u * ∑ s : ιU ⊕ ιQ, outerSelf (stackedBeam f s)).trace).re = S + I := by
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
      trace_userChannelMatrix_mul_outerSelf]
    rw [Fintype.sum_sum_type]
    dsimp only [I, S]
    rw [← Finset.add_sum_erase Finset.univ
      (fun u' : ιU ↦ Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u')))
      (Finset.mem_univ u), add_assoc]
  have hsinr : commSinr h f sigmaSq u = S / (I + sigmaSq u) := rfl
  rw [hsinr, hFu_tr, hsum_tr, le_div_iff₀ hdenom_pos]
  constructor
  · intro hle
    have hmul : I + sigmaSq u ≤ (gamma u)⁻¹ * S := by
      have h1 : (gamma u)⁻¹ * (gamma u * (I + sigmaSq u)) ≤ (gamma u)⁻¹ * S :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hgamma.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hgamma.ne', one_mul] at h1
    linarith
  · intro hle
    have hmul : I + sigmaSq u ≤ (gamma u)⁻¹ * S := by linarith
    have h1 : gamma u * (I + sigmaSq u) ≤ gamma u * ((gamma u)⁻¹ * S) :=
      mul_le_mul_of_nonneg_left hmul hgamma.le
    rwa [← mul_assoc, mul_inv_cancel₀ hgamma.ne', one_mul] at h1

private lemma posSemidef_sum {α ι : Type*} (s : Finset α) (M : α → Matrix ι ι ℂ)
    (hM : ∀ a ∈ s, (M a).PosSemidef) :
    (∑ a ∈ s, M a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))

private lemma rank_sum_le {α m n : Type*} [Fintype n] (s : Finset α)
    (M : α → Matrix m n ℂ) :
    (∑ a ∈ s, M a).rank ≤ ∑ a ∈ s, (M a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (M a) (∑ b ∈ t, M b)).trans (Nat.add_le_add_left ih _)

private lemma rank_outerSelf_le_one {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (outerSelf v).rank ≤ 1 := by
  have heq : outerSelf v = Matrix.vecMulVec v (star v) := rfl
  rw [heq]
  exact Matrix.rank_vecMulVec_le v (star v)

private lemma rank_outerSelf_eq_one_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    (outerSelf v).rank = 1 := by
  refine le_antisymm (rank_outerSelf_le_one v) ?_
  have hmem : (vecNormSq v : ℂ) • v ∈ LinearMap.range (outerSelf v).mulVecLin := by
    refine ⟨v, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, outerSelf_apply, Pi.smul_apply,
      smul_eq_mul, vecNormSq_def, Complex.ofReal_sum, Complex.star_def, Complex.normSq_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply Complex.ext <;> simp <;> ring
  have hnorm_ne : (vecNormSq v : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hpos : 0 < vecNormSq v := by
      rw [vecNormSq_def]
      exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩
    exact hpos.ne'
  have hv_mem : v ∈ LinearMap.range (outerSelf v).mulVecLin := by
    have h1 := (LinearMap.range (outerSelf v).mulVecLin).smul_mem (vecNormSq v : ℂ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hnorm_ne, one_smul] at h1
  have hne : Nontrivial (LinearMap.range (outerSelf v).mulVecLin) :=
    ⟨⟨⟨v, hv_mem⟩, 0, fun h0 ↦ hv (congrArg Subtype.val h0)⟩⟩
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hne)

/-- Any feasible solution $f$ of `(P2.1)` induces rank-1 communication matrices
$\mathbf{F}_u = \mathbf{f}_u \mathbf{f}_u^H$ and a rank-$\le Q$ sensing covariance matrix
$\mathbf{F}_{\mathcal{Q}} = \sum_{q \in \mathcal{Q}} \mathbf{f}_q \mathbf{f}_q^H$ feasible
for `(P2.1-SDP)` with identical sensing SNR objective (Section V). -/
theorem feasibleP21_to_p21Sdp {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    {aTx : ιMt → ιNt → ℂ} {h : ιMt → ιU → ιNt → ℂ}
    {zetaSq : ιMt → ιMr → ℝ} {varsigSq : ιMr → ℝ}
    {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {f : ιMt → ιU ⊕ ιQ → ιNt → ℂ}
    (hf : IsFeasibleP21 h gamma sigmaSq P f)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) :
    let Fu := fun u : ιU ↦ outerSelf (stackedBeam f (Sum.inl u))
    let FQ := ∑ q : ιQ, outerSelf (stackedBeam f (Sum.inr q))
    IsFeasibleP21Sdp (ιQ := ιQ) h gamma sigmaSq P Fu FQ ∧
      sensingSnr aTx f zetaSq varsigSq = sdpTotalObjective aTx zetaSq varsigSq Fu FQ := by
  intro Fu FQ
  have hsum : (∑ u' : ιU, Fu u') + FQ = ∑ s : ιU ⊕ ιQ, outerSelf (stackedBeam f s) := by
    rw [Fintype.sum_sum_type]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro u
    rw [hsum]
    exact (sinr_ge_iff_sdpTrace h f gamma sigmaSq u (hgamma u) (hsigma u)).mp (hf.1 u)
  · intro m
    rw [hsum]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, trace_apSelection_outerSelf]
    exact hf.2 m
  · intro u
    exact outerSelf_posSemidef (stackedBeam f (Sum.inl u))
  · exact posSemidef_sum Finset.univ _ fun q _ ↦ outerSelf_posSemidef (stackedBeam f (Sum.inr q))
  · intro u
    refine rank_outerSelf_eq_one_of_ne_zero fun hzero ↦ ?_
    have hsinr0 : commSinr h f sigmaSq u = 0 := by
      rw [commSinr_def]
      simp [hzero]
    linarith [hgamma u, hf.1 u]
  · refine (rank_sum_le Finset.univ _).trans ?_
    calc ∑ q : ιQ, (outerSelf (stackedBeam f (Sum.inr q))).rank
        ≤ ∑ _q : ιQ, 1 := Finset.sum_le_sum fun q _ ↦ rank_outerSelf_le_one _
      _ = Fintype.card ιQ := by simp
  · rw [sensingSnr_eq_sensingSnrSdp, sensingSnrSdp_eq_sdpTotalObjective]

/-- Any feasible solution $(\{\mathbf{F}_u\}, \mathbf{F}_{\mathcal{Q}})$ of `(P2.1-SDP)`
decomposes into beamforming vectors $\{\mathbf{f}_{ms}\}$ feasible for `(P2.1)` with identical
sensing SNR objective (Section V). -/
theorem feasibleP21Sdp_to_p21 {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    {aTx : ιMt → ιNt → ℂ} {h : ιMt → ιU → ιNt → ℂ}
    {zetaSq : ιMt → ιMr → ℝ} {varsigSq : ιMr → ℝ}
    {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdp : IsFeasibleP21Sdp (ιQ := ιQ) h gamma sigmaSq P Fu FQ)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) :
    ∃ f : ιMt → ιU ⊕ ιQ → ιNt → ℂ,
      IsFeasibleP21 h gamma sigmaSq P f ∧
        sensingSnr aTx f zetaSq varsigSq = sdpTotalObjective aTx zetaSq varsigSq Fu FQ := by
  have hexU : ∀ u : ιU, ∃ vu : ιMt × ιNt → ℂ, outerSelf vu = Fu u := by
    intro u
    have hle : (Fu u).rank ≤ Fintype.card Unit := by
      rw [hSdp.2.1 u, Fintype.card_unit]
    obtain ⟨Au, hAu⟩ := (hSdp.1.2.2.1 u).exists_eq_conjTranspose_mul_self_of_rank_le hle
    refine ⟨fun p ↦ star (Au () p), ?_⟩
    ext p r
    rw [hAu]
    simp [outerSelf_apply, Matrix.mul_apply]
  choose vu hvu using hexU
  obtain ⟨AQ, hAQ⟩ := hSdp.1.2.2.2.exists_eq_conjTranspose_mul_self_of_rank_le hSdp.2.2
  let vq : ιQ → ιMt × ιNt → ℂ := fun q p ↦ star (AQ q p)
  have hvq : ∑ q : ιQ, outerSelf (vq q) = FQ := by
    ext p r
    rw [hAQ]
    simp [vq, outerSelf_apply, Matrix.sum_apply, Matrix.mul_apply]
  let f : ιMt → ιU ⊕ ιQ → ιNt → ℂ := fun m s i ↦
    match s with
    | Sum.inl u => vu u (m, i)
    | Sum.inr q => vq q (m, i)
  have hf_inl : ∀ u : ιU, outerSelf (stackedBeam f (Sum.inl u)) = Fu u := by
    intro u
    have hbeam : stackedBeam f (Sum.inl u) = vu u := by
      ext ⟨m, i⟩
      rfl
    rw [hbeam, hvu u]
  have hf_inr : (∑ q : ιQ, outerSelf (stackedBeam f (Sum.inr q))) = FQ := by
    have hbeam : ∀ q : ιQ, stackedBeam f (Sum.inr q) = vq q := by
      intro q
      ext ⟨m, i⟩
      rfl
    simp_rw [hbeam, hvq]
  have hsum :
      (∑ s : ιU ⊕ ιQ, outerSelf (stackedBeam f s)) = (∑ u' : ιU, Fu u') + FQ := by
    rw [Fintype.sum_sum_type]
    simp_rw [hf_inl]
    rw [hf_inr]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro u
    rw [sinr_ge_iff_sdpTrace h f gamma sigmaSq u (hgamma u) (hsigma u), hf_inl u, hsum]
    exact hSdp.1.1 u
  · intro m
    have hpow :
        (∑ s : ιU ⊕ ιQ, vecNormSq (f m s)) =
          ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, Fu u') + FQ)).trace).re := by
      simp_rw [← trace_apSelection_outerSelf f m]
      rw [← hsum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hpow]
    exact hSdp.1.2.1 m
  · rw [sensingSnr_eq_sensingSnrSdp, sensingSnrSdp_eq_sdpTotalObjective]
    simp_rw [hf_inl]
    rw [hf_inr]

end EquivalenceP21AndSdp

section Proposition1

/-- Reconstructed rank-1 communication beamforming vector $\mathbf{f}''_u =
(\mathbf{h}_u^H \mathbf{F}'_u \mathbf{h}_u)^{-1/2} \mathbf{F}'_u \mathbf{h}_u$
(Proposition 1, eq. (29), `\label{eq:proposition}`). -/
@[expose] def reconstructedCommBeam {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) : ιMt × ιNt → ℂ :=
  ((Real.sqrt ((star (stackedChannel h u) ⬝ᵥ F'u u *ᵥ stackedChannel h u).re)⁻¹ : ℝ) : ℂ) •
    (F'u u *ᵥ stackedChannel h u)

/-- Definitional formula for `reconstructedCommBeam`. -/
theorem reconstructedCommBeam_def {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) :
    reconstructedCommBeam F'u h u =
      ((Real.sqrt ((star (stackedChannel h u) ⬝ᵥ F'u u *ᵥ stackedChannel h u).re)⁻¹ : ℝ) : ℂ) •
        (F'u u *ᵥ stackedChannel h u) :=
  rfl

/-- Reconstructed rank-1 communication beamforming matrix
$\mathbf{F}''_u = \mathbf{f}''_u (\mathbf{f}''_u)^H$ (Proposition 1, eq. (60)). -/
@[expose] def reconstructedFu {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  outerSelf (reconstructedCommBeam F'u h u)

/-- Definitional formula for `reconstructedFu`. -/
theorem reconstructedFu_def {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) :
    reconstructedFu F'u h u = outerSelf (reconstructedCommBeam F'u h u) :=
  rfl

/-- Reconstructed aggregate sensing covariance matrix
$\mathbf{F}''_{\mathcal{Q}} = \mathbf{F}'_{\mathcal{Q}} + \sum_{u \in \mathcal{U}} \mathbf{F}'_u
- \sum_{u \in \mathcal{U}} \mathbf{F}''_u$ (Proposition 1, eq. (28),
`\label{eq:proposition-sensingbeams}`). -/
@[expose] def reconstructedFQ {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt] [Fintype ιU]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  F'Q + (∑ u : ιU, F'u u) - ∑ u : ιU, reconstructedFu F'u h u

/-- Definitional formula for `reconstructedFQ`. -/
theorem reconstructedFQ_def {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt] [Fintype ιU]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) :
    reconstructedFQ F'u F'Q h = F'Q + (∑ u : ιU, F'u u) - ∑ u : ιU, reconstructedFu F'u h u :=
  rfl

/-- Conservation of total transmit covariance under Proposition 1 reconstruction:
$\sum_{u \in \mathcal{U}} \mathbf{F}''_u + \mathbf{F}''_{\mathcal{Q}} =
\sum_{u \in \mathcal{U}} \mathbf{F}'_u + \mathbf{F}'_{\mathcal{Q}}$ (eq. (28)). -/
theorem reconstructed_sum_eq {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt] [Fintype ιU]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) :
    (∑ u : ιU, reconstructedFu F'u h u) + reconstructedFQ F'u F'Q h =
      (∑ u : ιU, F'u u) + F'Q := by
  rw [reconstructedFQ_def]
  abel

private lemma trace_userChannelMatrix_mul_eq_re_quadForm {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) (M : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    ((userChannelMatrix h u * M).trace).re =
      (star (stackedChannel h u) ⬝ᵥ M *ᵥ stackedChannel h u).re := by
  rw [Matrix.trace_mul_comm, userChannelMatrix_def, trace_mul_outerSelf]

private lemma trace_userChannelMatrix_mul_nonneg_of_posSemidef {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU)
    {M : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ} (hM : M.PosSemidef) :
    0 ≤ ((userChannelMatrix h u * M).trace).re := by
  rw [trace_userChannelMatrix_mul_eq_re_quadForm]
  exact hM.re_dotProduct_nonneg (stackedChannel h u)

private lemma userChannelMatrix_eq_one_smul_vecMulVec {ιMt ιNt ιU : Type*}
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) :
    userChannelMatrix h u =
      (1 : ℂ) • Matrix.vecMulVec (stackedChannel h u) (star (stackedChannel h u)) := by
  rw [one_smul]
  rfl

private lemma hermTraceInner_userChannelMatrix {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) (M : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    Matrix.hermTraceInner (userChannelMatrix h u) M =
      (star (stackedChannel h u) ⬝ᵥ M *ᵥ stackedChannel h u).re := by
  rw [Matrix.hermTraceInner_def, Matrix.trace_mul_comm, userChannelMatrix_def,
    trace_mul_outerSelf]

/-- For a positive semidefinite matrix $\mathbf{F}'_u$, $\mathbf{F}''_u = \mathbf{f}''_u
(\mathbf{f}''_u)^H$ agrees with the rank-one Hermitian compression of $\mathbf{F}'_u$ along
$\mathbf{Q}_u = \mathbf{h}_u \mathbf{h}_u^H$. -/
theorem reconstructedFu_eq_rankOneCompress {ιMt ιNt ιU : Type*} [Fintype ιMt] [Fintype ιNt]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) (hFu : (F'u u).PosSemidef) :
    reconstructedFu F'u h u = Matrix.rankOneCompress (F'u u) (userChannelMatrix h u) := by
  let d : ℝ := (star (stackedChannel h u) ⬝ᵥ F'u u *ᵥ stackedChannel h u).re
  have hd_nonneg : 0 ≤ d := hFu.re_dotProduct_nonneg (stackedChannel h u)
  have hsq :
      (Real.sqrt d⁻¹ : ℂ) * (Real.sqrt d⁻¹ : ℂ) = ((d⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hd_nonneg)]
  rw [reconstructedFu_def, reconstructedCommBeam_def,
    Matrix.rankOneCompress_vecMulVec_eq hFu.isHermitian zero_lt_one
      (userChannelMatrix_eq_one_smul_vecMulVec h u)]
  ext p r
  have htr : Matrix.hermTraceInner
      (Matrix.vecMulVec (stackedChannel h u) (star (stackedChannel h u))) (F'u u) = d :=
    hermTraceInner_userChannelMatrix h u (F'u u)
  rw [htr]
  simp only [outerSelf_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Matrix.smul_apply,
    Matrix.vecMulVec_apply]
  change ((Real.sqrt d⁻¹ : ℂ) * (F'u u *ᵥ stackedChannel h u) p) *
        star ((Real.sqrt d⁻¹ : ℂ) * (F'u u *ᵥ stackedChannel h u) r) =
      ((d⁻¹ : ℝ) : ℂ) *
        ((F'u u *ᵥ stackedChannel h u) p * star ((F'u u *ᵥ stackedChannel h u) r))
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination
    ((F'u u *ᵥ stackedChannel h u) p * (starRingEnd ℂ) ((F'u u *ᵥ stackedChannel h u) r)) * hsq

/-- Strict positivity of the denominator $\mathbf{h}_u^H \mathbf{F}'_u \mathbf{h}_u > 0$ for any
`(P2.1-SDR)` feasible solution when $\gamma_u > 0$ and $\sigma_u^2 > 0$. -/
theorem reconstructed_channel_quadForm_pos {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    {h : ιMt → ιU → ιNt → ℂ} {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdr : IsFeasibleP21Sdr h gamma sigmaSq P F'u F'Q)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) (u : ιU) :
    0 < (star (stackedChannel h u) ⬝ᵥ F'u u *ᵥ stackedChannel h u).re := by
  have hsum_psd : ((∑ u' : ιU, F'u u') + F'Q).PosSemidef :=
    (posSemidef_sum Finset.univ F'u fun u' _ ↦ hSdr.2.2.1 u').add hSdr.2.2.2
  have htr_nonneg :
      0 ≤ ((userChannelMatrix h u * ((∑ u' : ιU, F'u u') + F'Q)).trace).re :=
    trace_userChannelMatrix_mul_nonneg_of_posSemidef h u hsum_psd
  have hsinr := hSdr.1 u
  rw [trace_userChannelMatrix_mul_eq_re_quadForm] at hsinr
  have hc_pos : 0 < 1 + (gamma u)⁻¹ := add_pos zero_lt_one (inv_pos.mpr (hgamma u))
  have hprod_pos :
      0 < (1 + (gamma u)⁻¹) * (star (stackedChannel h u) ⬝ᵥ F'u u *ᵥ stackedChannel h u).re := by
    linarith [hsigma u]
  exact pos_of_mul_pos_right hprod_pos hc_pos.le

/-- Every reconstructed communication covariance matrix $\mathbf{F}''_u$ has exact rank $1$. -/
theorem reconstructedFu_rank_one {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    {h : ιMt → ιU → ιNt → ℂ} {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdr : IsFeasibleP21Sdr h gamma sigmaSq P F'u F'Q)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) (u : ιU) :
    (reconstructedFu F'u h u).rank = 1 := by
  rw [reconstructedFu_eq_rankOneCompress F'u h u (hSdr.2.2.1 u)]
  refine Matrix.rank_rankOneCompress_eq_one (hSdr.2.2.1 u) zero_lt_one
    (userChannelMatrix_eq_one_smul_vecMulVec h u) ?_
  rw [hermTraceInner_userChannelMatrix]
  exact (reconstructed_channel_quadForm_pos hSdr hgamma hsigma u).ne'

/-- Loewner dominance $\mathbf{F}'_u - \mathbf{F}''_u \succeq 0$ (Appendix C). -/
theorem posSemidef_sub_reconstructedFu {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    {h : ιMt → ιU → ιNt → ℂ} {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdr : IsFeasibleP21Sdr h gamma sigmaSq P F'u F'Q)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) (u : ιU) :
    (F'u u - reconstructedFu F'u h u).PosSemidef := by
  rw [reconstructedFu_eq_rankOneCompress F'u h u (hSdr.2.2.1 u)]
  refine Matrix.posSemidef_sub_rankOneCompress (hSdr.2.2.1 u) zero_lt_one
    (userChannelMatrix_eq_one_smul_vecMulVec h u) ?_
  rw [hermTraceInner_userChannelMatrix]
  exact (reconstructed_channel_quadForm_pos hSdr hgamma hsigma u).ne'

/-- Positive semidefiniteness of $\mathbf{F}''_{\mathcal{Q}} = \mathbf{F}'_{\mathcal{Q}} +
\sum_{u \in \mathcal{U}} (\mathbf{F}'_u - \mathbf{F}''_u) \succeq 0$ (Appendix C). -/
theorem reconstructedFQ_posSemidef {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    {h : ιMt → ιU → ιNt → ℂ} {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdr : IsFeasibleP21Sdr h gamma sigmaSq P F'u F'Q)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) :
    (reconstructedFQ F'u F'Q h).PosSemidef := by
  have hdecomp :
      reconstructedFQ F'u F'Q h = F'Q + ∑ u : ιU, (F'u u - reconstructedFu F'u h u) := by
    rw [reconstructedFQ_def, Finset.sum_sub_distrib]
    abel
  rw [hdecomp]
  exact hSdr.2.2.2.add
    (posSemidef_sum Finset.univ _ fun u _ ↦ posSemidef_sub_reconstructedFu hSdr hgamma hsigma u)

/-- The reconstructed pair $(\{\mathbf{F}''_u\}, \mathbf{F}''_{\mathcal{Q}})$ is feasible for
`(P2.1-SDR)` and achieves the exact same objective value as $(\{\mathbf{F}'_u\},
\mathbf{F}'_{\mathcal{Q}})$ (Proposition 1, Appendix C). -/
theorem reconstructed_isFeasibleP21Sdr {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [DecidableEq ιMt] [DecidableEq ιNt]
    {aTx : ιMt → ιNt → ℂ} {h : ιMt → ιU → ιNt → ℂ}
    {zetaSq : ιMt → ιMr → ℝ} {varsigSq : ιMr → ℝ}
    {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdr : IsFeasibleP21Sdr h gamma sigmaSq P F'u F'Q)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) :
    IsFeasibleP21Sdr h gamma sigmaSq P (reconstructedFu F'u h) (reconstructedFQ F'u F'Q h) ∧
      sdpTotalObjective aTx zetaSq varsigSq (reconstructedFu F'u h) (reconstructedFQ F'u F'Q h) =
        sdpTotalObjective aTx zetaSq varsigSq F'u F'Q := by
  have hsum := reconstructed_sum_eq F'u F'Q h
  have hsinr : ∀ u : ιU, sigmaSq u ≤
      (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * reconstructedFu F'u h u).trace).re -
        ((userChannelMatrix h u *
          ((∑ u' : ιU, reconstructedFu F'u h u') + reconstructedFQ F'u F'Q h)).trace).re := by
    intro u
    have htr_eq :
        ((userChannelMatrix h u * reconstructedFu F'u h u).trace).re =
          ((userChannelMatrix h u * F'u u).trace).re := by
      have hHermQ : (userChannelMatrix h u)ᴴ = userChannelMatrix h u :=
        (outerSelf_posSemidef _).isHermitian.eq
      rw [reconstructedFu_eq_rankOneCompress F'u h u (hSdr.2.2.1 u), ← hHermQ,
        ← Matrix.hermTraceInner_def, ← Matrix.hermTraceInner_def]
      refine Matrix.hermTraceInner_rankOneCompress_eq (hSdr.2.2.1 u) zero_lt_one
        (hHermQ.trans (userChannelMatrix_eq_one_smul_vecMulVec h u)) ?_
      rw [hHermQ, hermTraceInner_userChannelMatrix]
      exact (reconstructed_channel_quadForm_pos hSdr hgamma hsigma u).ne'
    rw [htr_eq, hsum]
    exact hSdr.1 u
  have hpow : ∀ m : ιMt,
      ((apSelectionMatrix (ιNt := ιNt) m *
        ((∑ u' : ιU, reconstructedFu F'u h u') + reconstructedFQ F'u F'Q h)).trace).re ≤ P m := by
    intro m
    rw [hsum]
    exact hSdr.2.1 m
  have hpsd_u : ∀ u : ιU, (reconstructedFu F'u h u).PosSemidef :=
    fun u ↦ outerSelf_posSemidef (reconstructedCommBeam F'u h u)
  have hpsd_Q : (reconstructedFQ F'u F'Q h).PosSemidef :=
    reconstructedFQ_posSemidef hSdr hgamma hsigma
  have hobj :
      sdpTotalObjective aTx zetaSq varsigSq (reconstructedFu F'u h) (reconstructedFQ F'u F'Q h) =
        sdpTotalObjective aTx zetaSq varsigSq F'u F'Q := by
    rw [sdpTotalObjective_def, sdpTotalObjective_def, hsum]
  exact ⟨⟨hsinr, hpow, hpsd_u, hpsd_Q⟩, hobj⟩

/-- Reconstructed sensing beamforming vector $\mathbf{f}''_q = \sqrt{\lambda_q} \mathbf{u}_q$
obtained from the $q$-th largest eigenvalue $\lambda_q$ and corresponding eigenvector
$\mathbf{u}_q$ of $\mathbf{F}''_{\mathcal{Q}}$, padded by zero when $q \ge M_t N_t$
(Proposition 1, eq. (30), `\label{eq:sensingapprox}`). -/
@[expose] def reconstructedSensingBeam {ιMt ιNt ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιQ] [DecidableEq ιMt] [DecidableEq ιNt]
    (F''Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) (hHerm : F''Q.IsHermitian)
    (q : ιQ) : ιMt × ιNt → ℂ :=
  let N := Fintype.card (ιMt × ιNt)
  let idx := (Fintype.equivFin ιQ q).val
  if hidx : idx < N then
    let i : Fin N := ⟨idx, hidx⟩
    let e : Fin N ≃ ιMt × ιNt := Fintype.equivOfCardEq (Fintype.card_fin N)
    ((Real.sqrt (hHerm.eigenvalues₀ i) : ℝ) : ℂ) •
      fun p ↦ (hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) p (e i)
  else
    0

/-- Combined communication and sensing beamforming vectors $\mathbf{f}''_{ms}$ constructed
by Proposition 1 from `(F'u, F'Q)` (eqs. (29)–(30)). -/
@[expose] def reconstructedBeam {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιMt] [DecidableEq ιNt]
    (F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (h : ιMt → ιU → ιNt → ℂ)
    (hHerm : (reconstructedFQ F'u F'Q h).IsHermitian)
    (m : ιMt) (s : ιU ⊕ ιQ) (i : ιNt) : ℂ :=
  match s with
  | Sum.inl u => reconstructedCommBeam F'u h u (m, i)
  | Sum.inr q => reconstructedSensingBeam (reconstructedFQ F'u F'Q h) hHerm q (m, i)

/-- Spectral rank-1 decomposition $\sum_{q \in \mathcal{Q}} \mathbf{f}''_q (\mathbf{f}''_q)^H =
\mathbf{F}''_{\mathcal{Q}}$ whenever $\mathbf{F}''_{\mathcal{Q}} \succeq 0$ and
$\mathrm{rank}(\mathbf{F}''_{\mathcal{Q}}) \le Q$ (eq. (30) and Appendix C). -/
theorem sum_outerSelf_reconstructedSensingBeam {ιMt ιNt ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιQ] [DecidableEq ιMt] [DecidableEq ιNt]
    {B : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hB : B.PosSemidef) (hrank : B.rank ≤ Fintype.card ιQ) :
    (∑ q : ιQ, outerSelf (reconstructedSensingBeam B hB.isHermitian q)) = B := by
  have hHerm : B.IsHermitian := hB.isHermitian
  let e : Fin (Fintype.card (ιMt × ιNt)) ≃ ιMt × ιNt :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  ext p r
  let g : ℕ → ℂ := fun k ↦
    if hk : k < Fintype.card (ιMt × ιNt) then
      (hHerm.eigenvalues₀ ⟨k, hk⟩ : ℂ) *
        ((hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) p (e ⟨k, hk⟩) *
          star ((hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) r (e ⟨k, hk⟩)))
    else
      0
  have hB_entry : B p r = ∑ k ∈ Finset.range (Fintype.card (ιMt × ιNt)), g k := by
    have hspec := congrFun (congrFun hHerm.spectral_theorem p) r
    rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    refine (Equiv.sum_comp e (fun x ↦
      ((hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) p x *
        (hHerm.eigenvalues x : ℂ)) *
      (star (hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)) x r)).symm.trans
      ((Finset.sum_fin_eq_sum_range _).trans ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkN : k < Fintype.card (ιMt × ιNt)
    · have hev : hHerm.eigenvalues (e ⟨k, hkN⟩) = hHerm.eigenvalues₀ ⟨k, hkN⟩ :=
        hHerm.eigenvalues_apply_equivOfCardEq ⟨k, hkN⟩
      have hstar :
          (star (hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)) (e ⟨k, hkN⟩) r =
            star ((hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) r (e ⟨k, hkN⟩)) :=
        rfl
      simp only [g, hkN, ↓reduceDIte, hev, hstar]
      ring
    · simp only [g, hkN, ↓reduceDIte]
  have hsum_entry :
      (∑ q : ιQ, outerSelf (reconstructedSensingBeam B hHerm q)) p r =
        ∑ k ∈ Finset.range (Fintype.card ιQ), g k := by
    rw [Matrix.sum_apply]
    refine (Equiv.sum_comp (Fintype.equivFin ιQ).symm
      (fun q ↦ outerSelf (reconstructedSensingBeam B hHerm q) p r)).symm.trans
      ((Finset.sum_fin_eq_sum_range _).trans ?_)
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkQ : k < Fintype.card ιQ := Finset.mem_range.mp hk
    have hidx : (Fintype.equivFin ιQ ((Fintype.equivFin ιQ).symm ⟨k, hkQ⟩)).val = k := by simp
    simp only [hkQ, ↓reduceDIte, outerSelf_apply, reconstructedSensingBeam, hidx, g]
    by_cases hkN : k < Fintype.card (ιMt × ιNt)
    · simp only [hkN, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq :
          (Real.sqrt (hHerm.eigenvalues₀ ⟨k, hkN⟩) : ℂ) *
            (Real.sqrt (hHerm.eigenvalues₀ ⟨k, hkN⟩) : ℂ) =
          (hHerm.eigenvalues₀ ⟨k, hkN⟩ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hB.eigenvalues₀_nonneg ⟨k, hkN⟩)]
      linear_combination
        ((hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) p (e ⟨k, hkN⟩) *
          (starRingEnd ℂ) ((hHerm.eigenvectorUnitary : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) r
            (e ⟨k, hkN⟩))) *
        hsq
    · simp only [hkN, ↓reduceDIte, Pi.zero_apply, star_zero, mul_zero]
  rw [hsum_entry, hB_entry]
  by_cases hQN : Fintype.card ιQ ≤ Fintype.card (ιMt × ιNt)
  · refine Finset.sum_subset (Finset.range_mono hQN) fun k hkN hkQ ↦ ?_
    have hk_lt : k < Fintype.card (ιMt × ιNt) := Finset.mem_range.mp hkN
    have hQ_le : Fintype.card ιQ ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hkQ)
    have hev0 : hHerm.eigenvalues₀ ⟨k, hk_lt⟩ = 0 :=
      hB.eigenvalues₀_eq_zero_of_rank_le hrank ⟨k, hk_lt⟩ hQ_le
    simp only [g, hk_lt, ↓reduceDIte, hev0, Complex.ofReal_zero, zero_mul]
  · have hNQ : Fintype.card (ιMt × ιNt) ≤ Fintype.card ιQ := Nat.le_of_not_ge hQN
    refine (Finset.sum_subset (Finset.range_mono hNQ) fun k _ hkN ↦ ?_).symm
    have hk_ge : ¬ k < Fintype.card (ιMt × ιNt) := Finset.mem_range.not.mp hkN
    simp only [g, hk_ge, ↓reduceDIte]

/-- **Proposition 1** (`arXiv:2301.11328v1`, Section V, eqs. (28)–(30)):
Given any feasible solution $(\{\mathbf{F}'_u\}_{u \in \mathcal{U}}, \mathbf{F}'_{\mathcal{Q}})$
of `(P2.1-SDR)` (with $\gamma_u > 0$ and $\sigma_u^2 > 0$):
1. The reconstructed pair $(\{\mathbf{F}''_u\}_{u \in \mathcal{U}}, \mathbf{F}''_{\mathcal{Q}})$
   defined by $\mathbf{f}''_u = (\mathbf{h}_u^H \mathbf{F}'_u \mathbf{h}_u)^{-1/2} \mathbf{F}'_u
   \mathbf{h}_u$, $\mathbf{F}''_u = \mathbf{f}''_u (\mathbf{f}''_u)^H$, and
   $\mathbf{F}''_{\mathcal{Q}} = \mathbf{F}'_{\mathcal{Q}} + \sum_u \mathbf{F}'_u - \sum_u
   \mathbf{F}''_u$ satisfies $\mathrm{rank}(\mathbf{F}''_u) = 1$ for all $u \in \mathcal{U}$,
   is feasible for `(P2.1-SDR)` with identical sensing SNR objective, and is optimal for
   `(P2.1-SDR)` whenever $(\{\mathbf{F}'_u\}, \mathbf{F}'_{\mathcal{Q}})$ is optimal.
2. If in addition $\mathrm{rank}(\mathbf{F}''_{\mathcal{Q}}) \le Q$, then
   $(\{\mathbf{F}''_u\}, \mathbf{F}''_{\mathcal{Q}})$ is feasible (and optimal when
   $(\{\mathbf{F}'_u\}, \mathbf{F}'_{\mathcal{Q}})$ is optimal) for `(P2.1-SDP)`, and the
   explicit beamformer $\mathbf{f}''$ constructed from $\{\mathbf{f}''_u\}$ and the top-$Q$
   eigenpairs $\mathbf{f}''_q = \sqrt{\lambda_q} \mathbf{u}_q$ of $\mathbf{F}''_{\mathcal{Q}}$
   is feasible for `(P2.1)` with the same objective value. -/
theorem proposition1_rankOne_reconstruction {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    {aTx : ιMt → ιNt → ℂ} {h : ιMt → ιU → ιNt → ℂ}
    {zetaSq : ιMt → ιMr → ℝ} {varsigSq : ιMr → ℝ}
    {gamma : ιU → ℝ} {sigmaSq : ιU → ℝ} {P : ιMt → ℝ}
    {F'u : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    {F'Q : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ}
    (hSdr : IsFeasibleP21Sdr h gamma sigmaSq P F'u F'Q)
    (hgamma : ∀ u : ιU, 0 < gamma u) (hsigma : ∀ u : ιU, 0 < sigmaSq u) :
    let F''u := reconstructedFu F'u h
    let F''Q := reconstructedFQ F'u F'Q h
    (∀ u : ιU, (F''u u).rank = 1) ∧
      IsFeasibleP21Sdr h gamma sigmaSq P F''u F''Q ∧
      sdpTotalObjective aTx zetaSq varsigSq F''u F''Q =
        sdpTotalObjective aTx zetaSq varsigSq F'u F'Q ∧
      ((∀ Fu FQ, IsFeasibleP21Sdr h gamma sigmaSq P Fu FQ →
          sdpTotalObjective aTx zetaSq varsigSq Fu FQ ≤
            sdpTotalObjective aTx zetaSq varsigSq F'u F'Q) →
        ∀ Fu FQ, IsFeasibleP21Sdr h gamma sigmaSq P Fu FQ →
          sdpTotalObjective aTx zetaSq varsigSq Fu FQ ≤
            sdpTotalObjective aTx zetaSq varsigSq F''u F''Q) ∧
      (F''Q.rank ≤ Fintype.card ιQ →
        ∃ hHerm : F''Q.IsHermitian,
          IsFeasibleP21Sdp (ιQ := ιQ) h gamma sigmaSq P F''u F''Q ∧
            IsFeasibleP21 h gamma sigmaSq P (reconstructedBeam (ιQ := ιQ) F'u F'Q h hHerm) ∧
            sensingSnr aTx (reconstructedBeam (ιQ := ιQ) F'u F'Q h hHerm) zetaSq varsigSq =
              sdpTotalObjective aTx zetaSq varsigSq F'u F'Q) := by
  intro F''u F''Q
  obtain ⟨hSdr'', hobj''⟩ :=
    reconstructed_isFeasibleP21Sdr (aTx := aTx) (zetaSq := zetaSq) (varsigSq := varsigSq)
      hSdr hgamma hsigma
  have hrank1 : ∀ u : ιU, (F''u u).rank = 1 :=
    fun u ↦ reconstructedFu_rank_one hSdr hgamma hsigma u
  refine ⟨hrank1, hSdr'', hobj'', ?_, ?_⟩
  · intro hopt Fu FQ hfeas
    rw [hobj'']
    exact hopt Fu FQ hfeas
  · intro hrankQ
    have hFQ_psd : F''Q.PosSemidef := reconstructedFQ_posSemidef hSdr hgamma hsigma
    have hHerm : F''Q.IsHermitian := hFQ_psd.isHermitian
    let f'' : ιMt → ιU ⊕ ιQ → ιNt → ℂ := reconstructedBeam (ιQ := ιQ) F'u F'Q h hHerm
    have hf_inl : ∀ u : ιU, outerSelf (stackedBeam f'' (Sum.inl u)) = F''u u := by
      intro u
      have hb : stackedBeam f'' (Sum.inl u) = reconstructedCommBeam F'u h u := by
        ext ⟨m, i⟩
        rfl
      rw [hb]
      rfl
    have hf_inr : (∑ q : ιQ, outerSelf (stackedBeam f'' (Sum.inr q))) = F''Q := by
      have hb : ∀ q : ιQ,
          stackedBeam f'' (Sum.inr q) = reconstructedSensingBeam F''Q hHerm q := by
        intro q
        ext ⟨m, i⟩
        rfl
      simp_rw [hb]
      exact sum_outerSelf_reconstructedSensingBeam hFQ_psd hrankQ
    have hsum :
        (∑ s : ιU ⊕ ιQ, outerSelf (stackedBeam f'' s)) = (∑ u' : ιU, F''u u') + F''Q := by
      rw [Fintype.sum_sum_type]
      simp_rw [hf_inl]
      rw [hf_inr]
    have hsinr'' : ∀ u : ιU, gamma u ≤ commSinr h f'' sigmaSq u := by
      intro u
      rw [sinr_ge_iff_sdpTrace h f'' gamma sigmaSq u (hgamma u) (hsigma u), hf_inl u, hsum]
      exact hSdr''.1 u
    have hpow'' : ∀ m : ιMt, ∑ s : ιU ⊕ ιQ, vecNormSq (f'' m s) ≤ P m := by
      intro m
      have hpow :
          (∑ s : ιU ⊕ ιQ, vecNormSq (f'' m s)) =
            ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, F''u u') + F''Q)).trace).re := by
        simp_rw [← trace_apSelection_outerSelf f'' m]
        rw [← hsum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [hpow]
      exact hSdr''.2.1 m
    have hobj_f'' :
        sensingSnr aTx f'' zetaSq varsigSq = sdpTotalObjective aTx zetaSq varsigSq F'u F'Q := by
      rw [sensingSnr_eq_sensingSnrSdp, sensingSnrSdp_eq_sdpTotalObjective]
      simp_rw [hf_inl]
      rw [hf_inr, hobj'']
    exact ⟨hHerm, ⟨hSdr'', hrank1, hrankQ⟩, ⟨hsinr'', hpow''⟩, hobj_f''⟩

end Proposition1

end

end Papers.arxiv_2301_11328
