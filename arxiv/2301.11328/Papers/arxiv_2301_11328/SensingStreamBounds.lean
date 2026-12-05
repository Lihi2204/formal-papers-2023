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

public import Papers.arxiv_2301_11328.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Lagrangian Duality and Sensing Stream Rank Bounds for Cell-Free ISAC

This module formalizes the Lagrangian dual `(D2.1-SDR)` and the sensing stream rank bounds of
Demirhan and Alkhateeb (`arXiv:2301.11328v1`, Section V-B and Appendix D) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2301.11328».dualMatrixB_u` and `Papers.«arxiv-2301.11328».dualMatrixB_Q`:
  dual matrix variables $\mathbf{B}_u$ and $\mathbf{B}_{\mathcal{Q}}$ for `(D2.1-SDR)`.
* `Papers.«arxiv-2301.11328».lagrangianP21Sdr` and
  `Papers.«arxiv-2301.11328».lagrangianP21Sdr_eq_compact`: Lagrangian of `(P2.1-SDR)` and its
  compact dual-matrix identity.
* `Papers.«arxiv-2301.11328».weakDuality_p21Sdr_d21Sdr`: weak duality between `(P2.1-SDR)` and
  `(D2.1-SDR)`.
* `Papers.«arxiv-2301.11328».remark1_dualMatrix_sub` and
  `Papers.«arxiv-2301.11328».kkt_complementary_nullspace`: Remark 1 identity
  $\mathbf{B}_u - \mathbf{B}_{\mathcal{Q}} = \lambda_u(1 + \gamma_u^{-1})\mathbf{Q}_u$ and
  KKT complementary slackness $\mathbf{B}\mathbf{F} = \mathbf{0}$.
* `Papers.«arxiv-2301.11328».proposition2_sensingMatrix_nullspace`: Proposition 2 showing
  $\mathbf{Q}_u \mathbf{F}_{\mathcal{Q}}^\star = \mathbf{0}$ for $\lambda_u^\star > 0$ and
  $(\mathbf{A} - \sum_m \nu_m^\star \mathbf{D}_m)\mathbf{F}_{\mathcal{Q}}^\star = \mathbf{0}$.
* `Papers.«arxiv-2301.11328».remark2_sensingMatrix_blockDiagonal` and
  `Papers.«arxiv-2301.11328».proposition3_sensingStreams_le_numTxAp`: Remark 2 block-diagonal
  structure of $\mathbf{A}$ and Proposition 3 bound
  $\mathrm{rank}(\mathbf{F}_{\mathcal{Q}}^\star) \le M_t$.
* `Papers.«arxiv-2301.11328».proposition4_rayleigh_sensingStreams_ae_le`: Proposition 4 showing
  that under i.i.d. proper complex Gaussian Rayleigh channels,
  $\mathrm{rank}(\mathbf{F}_{\mathcal{Q}}^\star) \le \max(M_t - U, 0)$ with probability $1$.

## Source correspondence

* Section V-B (`How Many Sensing Streams Do We Need?`, eqs. (31)–(39)): dual problem `(D2.1-SDR)`,
  Remark 1, KKT complementary slackness, Proposition 2, Remark 2, Proposition 3, and Proposition 4.
* Appendix D (`sec:appendixc`, eqs. (61)–(63)): Lagrangian derivation of `(D2.1-SDR)`.
-/

public section

namespace Papers.arxiv_2301_11328

open scoped ComplexOrder Matrix
open Complex Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

noncomputable section

section DualAndKkt

/-- Dual matrix variable $\mathbf{B}_u = \mathbf{A} + \lambda_u \gamma_u^{-1} \mathbf{Q}_u -
\sum_{u' \in \mathcal{U} \setminus \{u\}} \lambda_{u'} \mathbf{Q}_{u'} -
\sum_{m \in \mathcal{M}_t} \nu_m \mathbf{D}_m$ for UE $u$ in `(D2.1-SDR)` (eq. (32)). -/
@[expose] def dualMatrixB_u {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (lam : ιU → ℝ) (nu : ιMt → ℝ) (u : ιU) :
    Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  sensingMatrix aTx zetaSq +
    ((lam u * (gamma u)⁻¹ : ℝ) : ℂ) • userChannelMatrix h u -
    (∑ u' ∈ Finset.univ.erase u, (lam u' : ℂ) • userChannelMatrix h u') -
    ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m

lemma dualMatrixB_u_def {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (lam : ιU → ℝ) (nu : ιMt → ℝ) (u : ιU) :
    dualMatrixB_u aTx zetaSq h gamma lam nu u =
      sensingMatrix aTx zetaSq +
        ((lam u * (gamma u)⁻¹ : ℝ) : ℂ) • userChannelMatrix h u -
        (∑ u' ∈ Finset.univ.erase u, (lam u' : ℂ) • userChannelMatrix h u') -
        ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m :=
  rfl

/-- Dual matrix variable $\mathbf{B}_{\mathcal{Q}} = \mathbf{A} -
\sum_{u' \in \mathcal{U}} \lambda_{u'} \mathbf{Q}_{u'} -
\sum_{m \in \mathcal{M}_t} \nu_m \mathbf{D}_m$ for the aggregate sensing matrix in
`(D2.1-SDR)` (eq. (33)). -/
@[expose] def dualMatrixB_Q {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (lam : ιU → ℝ) (nu : ιMt → ℝ) :
    Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  sensingMatrix aTx zetaSq -
    (∑ u' : ιU, (lam u' : ℂ) • userChannelMatrix h u') -
    ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m

lemma dualMatrixB_Q_def {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (lam : ιU → ℝ) (nu : ιMt → ℝ) :
    dualMatrixB_Q aTx zetaSq h lam nu =
      sensingMatrix aTx zetaSq -
        (∑ u' : ιU, (lam u' : ℂ) • userChannelMatrix h u') -
        ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m :=
  rfl

/-- Lagrangian $\mathcal{L}(\{\mathbf{F}_u\}, \mathbf{F}_{\mathcal{Q}}, \{\mathbf{Z}_u\},
\mathbf{Z}_{\mathcal{Q}}, \{\lambda_u\}, \{\nu_m\})$ of `(P2.1-SDR)` (Appendix D, eq. (61)). -/
@[expose] def lagrangianP21Sdr {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (Zu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (ZQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (lam : ιU → ℝ) (nu : ιMt → ℝ) : ℝ :=
  (∑ u : ιU, ((sensingMatrix aTx zetaSq * Fu u).trace).re) +
    ((sensingMatrix aTx zetaSq * FQ).trace).re +
    (∑ u : ιU, lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re) -
    (∑ u : ιU, ∑ u' : ιU, lam u' * ((userChannelMatrix h u' * Fu u).trace).re) -
    (∑ u' : ιU, lam u' * ((userChannelMatrix h u' * FQ).trace).re) -
    (∑ u : ιU, lam u * sigmaSq u) -
    (∑ u : ιU, ∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * Fu u).trace).re) -
    (∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * FQ).trace).re) +
    (∑ m : ιMt, nu m * P m) +
    (∑ u : ιU, ((Zu u * Fu u).trace).re) +
    ((ZQ * FQ).trace).re

lemma lagrangianP21Sdr_def {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (Zu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (ZQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (lam : ιU → ℝ) (nu : ιMt → ℝ) :
    lagrangianP21Sdr aTx zetaSq h gamma sigmaSq P Fu FQ Zu ZQ lam nu =
      (∑ u : ιU, ((sensingMatrix aTx zetaSq * Fu u).trace).re) +
        ((sensingMatrix aTx zetaSq * FQ).trace).re +
        (∑ u : ιU, lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re) -
        (∑ u : ιU, ∑ u' : ιU, lam u' * ((userChannelMatrix h u' * Fu u).trace).re) -
        (∑ u' : ιU, lam u' * ((userChannelMatrix h u' * FQ).trace).re) -
        (∑ u : ιU, lam u * sigmaSq u) -
        (∑ u : ιU, ∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * Fu u).trace).re) -
        (∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * FQ).trace).re) +
        (∑ m : ιMt, nu m * P m) +
        (∑ u : ιU, ((Zu u * Fu u).trace).re) +
        ((ZQ * FQ).trace).re :=
  rfl

private lemma re_trace_real_smul_mul {ι : Type*} [Fintype ι] (r : ℝ)
    (M F : Matrix ι ι ℂ) :
    (((r : ℂ) • M * F).trace).re = r * ((M * F).trace).re := by
  simp [Matrix.smul_mul, Matrix.trace_smul, Complex.mul_re]

/-- Compact dual-matrix form of the Lagrangian of `(P2.1-SDR)` (Appendix D, eq. (62)):
$\mathcal{L} = \sum_m \nu_m P_m - \sum_u \lambda_u \sigma_u^2 +
\sum_u \mathrm{Re}\,\mathrm{Tr}((\mathbf{B}_u + \mathbf{Z}_u)\mathbf{F}_u) +
\mathrm{Re}\,\mathrm{Tr}((\mathbf{B}_{\mathcal{Q}} +
\mathbf{Z}_{\mathcal{Q}})\mathbf{F}_{\mathcal{Q}})$. -/
theorem lagrangianP21Sdr_eq_compact {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (Zu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (ZQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (lam : ιU → ℝ) (nu : ιMt → ℝ) :
    lagrangianP21Sdr aTx zetaSq h gamma sigmaSq P Fu FQ Zu ZQ lam nu =
      (∑ m : ιMt, nu m * P m) - (∑ u : ιU, lam u * sigmaSq u) +
        (∑ u : ιU, (((dualMatrixB_u aTx zetaSq h gamma lam nu u + Zu u) * Fu u).trace).re) +
        (((dualMatrixB_Q aTx zetaSq h lam nu + ZQ) * FQ).trace).re := by
  have hBuTerm : ∀ u : ιU,
      (((dualMatrixB_u aTx zetaSq h gamma lam nu u + Zu u) * Fu u).trace).re =
        ((sensingMatrix aTx zetaSq * Fu u).trace).re +
          lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re -
          (∑ u' : ιU, lam u' * ((userChannelMatrix h u' * Fu u).trace).re) -
          (∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * Fu u).trace).re) +
          ((Zu u * Fu u).trace).re := by
    intro u
    rw [dualMatrixB_u_def]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_sum, Complex.add_re, Complex.sub_re, Complex.re_sum, re_trace_real_smul_mul]
    rw [← Finset.add_sum_erase Finset.univ
      (fun u' : ιU ↦ lam u' * ((userChannelMatrix h u' * Fu u).trace).re) (Finset.mem_univ u)]
    ring
  have hBQTerm :
      (((dualMatrixB_Q aTx zetaSq h lam nu + ZQ) * FQ).trace).re =
        ((sensingMatrix aTx zetaSq * FQ).trace).re -
          (∑ u' : ιU, lam u' * ((userChannelMatrix h u' * FQ).trace).re) -
          (∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * FQ).trace).re) +
          ((ZQ * FQ).trace).re := by
    rw [dualMatrixB_Q_def]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_sum, Complex.add_re, Complex.sub_re, Complex.re_sum, re_trace_real_smul_mul]
  simp_rw [hBuTerm]
  rw [hBQTerm, lagrangianP21Sdr_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Weak duality between `(P2.1-SDR)` and `(D2.1-SDR)` (eqs. (27), (31)–(33) and Appendix D):
for any primal-feasible `(Fu, FQ)` and dual-feasible `(lam, nu)`, the primal objective is bounded
above by the dual objective $\sum_m \nu_m P_m - \sum_u \lambda_u \sigma_u^2$. -/
theorem weakDuality_p21Sdr_d21Sdr {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (Fu : ιU → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (lam : ιU → ℝ) (nu : ιMt → ℝ)
    (hSinr : ∀ u : ιU,
      sigmaSq u ≤ (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re -
        ((userChannelMatrix h u * ((∑ u' : ιU, Fu u') + FQ)).trace).re)
    (hPow : ∀ m : ιMt,
      ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, Fu u') + FQ)).trace).re ≤ P m)
    (hFu : ∀ u : ιU, (Fu u).PosSemidef)
    (hFQ : FQ.PosSemidef)
    (hlam : ∀ u : ιU, 0 ≤ lam u)
    (hnu : ∀ m : ιMt, 0 ≤ nu m)
    (hBu : ∀ u : ιU, (-dualMatrixB_u aTx zetaSq h gamma lam nu u).PosSemidef)
    (hBQ : (-dualMatrixB_Q aTx zetaSq h lam nu).PosSemidef) :
    ((sensingMatrix aTx zetaSq * ((∑ u : ιU, Fu u) + FQ)).trace).re ≤
      (∑ m : ιMt, nu m * P m) - (∑ u : ιU, lam u * sigmaSq u) := by
  have hprimal_le_L :
      ((sensingMatrix aTx zetaSq * ((∑ u : ιU, Fu u) + FQ)).trace).re ≤
        lagrangianP21Sdr aTx zetaSq h gamma sigmaSq P Fu FQ 0 0 lam nu := by
    have hSinrTerm : 0 ≤ ∑ u : ιU, lam u *
        ((1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re -
          ((userChannelMatrix h u * ((∑ u' : ιU, Fu u') + FQ)).trace).re - sigmaSq u) := by
      refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (hlam u) ?_
      linarith [hSinr u]
    have hPowTerm : 0 ≤ ∑ m : ιMt, nu m *
        (P m - ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, Fu u') + FQ)).trace).re) := by
      refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnu m) ?_
      linarith [hPow m]
    have hExpand :
        lagrangianP21Sdr aTx zetaSq h gamma sigmaSq P Fu FQ 0 0 lam nu -
          ((sensingMatrix aTx zetaSq * ((∑ u : ιU, Fu u) + FQ)).trace).re =
        (∑ u : ιU, lam u *
          ((1 + (gamma u)⁻¹) * ((userChannelMatrix h u * Fu u).trace).re -
            ((userChannelMatrix h u * ((∑ u' : ιU, Fu u') + FQ)).trace).re - sigmaSq u)) +
        (∑ m : ιMt, nu m *
          (P m - ((apSelectionMatrix (ιNt := ιNt) m * ((∑ u' : ιU, Fu u') + FQ)).trace).re)) := by
      rw [lagrangianP21Sdr_def]
      simp only [Matrix.trace_add, Matrix.trace_sum,
        Complex.add_re, Complex.re_sum, Pi.zero_apply, Matrix.zero_mul, Matrix.trace_zero,
        Complex.zero_re, Finset.sum_const_zero, add_zero, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      have hswapU :
          (∑ u : ιU, ∑ u' : ιU, lam u * ((userChannelMatrix h u * Fu u').trace).re) =
            ∑ u : ιU, ∑ u' : ιU, lam u' * ((userChannelMatrix h u' * Fu u).trace).re := by
        rw [Finset.sum_comm]
      have hswapM :
          (∑ m : ιMt, ∑ u' : ιU, nu m * ((apSelectionMatrix (ιNt := ιNt) m * Fu u').trace).re) =
            ∑ u : ιU, ∑ m : ιMt, nu m * ((apSelectionMatrix (ιNt := ιNt) m * Fu u).trace).re := by
        rw [Finset.sum_comm]
      rw [hswapU, hswapM]
      ring_nf
    linarith
  have hL_le_dual :
      lagrangianP21Sdr aTx zetaSq h gamma sigmaSq P Fu FQ 0 0 lam nu ≤
        (∑ m : ιMt, nu m * P m) - (∑ u : ιU, lam u * sigmaSq u) := by
    rw [lagrangianP21Sdr_eq_compact]
    simp only [Pi.zero_apply, add_zero]
    have hBuNonpos : ∀ u : ιU,
        ((dualMatrixB_u aTx zetaSq h gamma lam nu u * Fu u).trace).re ≤ 0 := by
      intro u
      have hnonneg := (hBu u).re_trace_mul_nonneg (hFu u)
      simp only [RCLike.re_to_complex, neg_mul, Matrix.trace_neg, Complex.neg_re,
        Left.nonneg_neg_iff] at hnonneg
      exact hnonneg
    have hBQNonpos : ((dualMatrixB_Q aTx zetaSq h lam nu * FQ).trace).re ≤ 0 := by
      have hnonneg := hBQ.re_trace_mul_nonneg hFQ
      simp only [RCLike.re_to_complex, neg_mul, Matrix.trace_neg, Complex.neg_re,
        Left.nonneg_neg_iff] at hnonneg
      exact hnonneg
    have hsumNonpos :
        (∑ u : ιU, ((dualMatrixB_u aTx zetaSq h gamma lam nu u * Fu u).trace).re) ≤ 0 :=
      Finset.sum_nonpos fun u _ ↦ hBuNonpos u
    linarith
  exact hprimal_le_L.trans hL_le_dual

/-- Remark 1 (`eq:b-c-relation`): difference between the per-UE and sensing dual matrices equals
$\lambda_u (1 + \gamma_u^{-1}) \mathbf{Q}_u$. -/
theorem remark1_dualMatrix_sub {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (lam : ιU → ℝ) (nu : ιMt → ℝ) (u : ιU) :
    dualMatrixB_u aTx zetaSq h gamma lam nu u - dualMatrixB_Q aTx zetaSq h lam nu =
      ((lam u * (1 + (gamma u)⁻¹) : ℝ) : ℂ) • userChannelMatrix h u := by
  rw [dualMatrixB_u_def, dualMatrixB_Q_def]
  rw [← Finset.add_sum_erase Finset.univ
    (fun u' : ιU ↦ (lam u' : ℂ) • userChannelMatrix h u') (Finset.mem_univ u)]
  push_cast
  module

/-- KKT complementary slackness (`eq:F_q_ns`): if $-\mathbf{B} \succeq 0$, $\mathbf{F} \succeq 0$,
and $\mathrm{Re}\,\mathrm{Tr}(\mathbf{B}\mathbf{F}) = 0$, then
$\mathbf{B}\mathbf{F} = \mathbf{0}$. -/
theorem kkt_complementary_nullspace {ι : Type*} [Fintype ι]
    {B F : Matrix ι ι ℂ} (hB : (-B).PosSemidef) (hF : F.PosSemidef)
    (htr : ((B * F).trace).re = 0) :
    B * F = 0 := by
  have htr' : RCLike.re ((-B * F).trace) = 0 := by
    simp [htr]
  have hmul : -B * F = 0 := (hB.re_trace_mul_eq_zero_iff hF).mp htr'
  rw [neg_mul, neg_eq_zero] at hmul
  exact hmul

/-- Proposition 2 (`proposition2_sensingMatrix_nullspace`, Section V-B):
for any KKT primal-dual point satisfying $\mathbf{B}_u^\star \preceq 0$,
$\mathbf{B}_{\mathcal{Q}}^\star \preceq 0$, $\mathbf{F}_{\mathcal{Q}}^\star \succeq 0$, and
$\mathbf{B}_{\mathcal{Q}}^\star \mathbf{F}_{\mathcal{Q}}^\star = \mathbf{0}$:
1. For every UE $u$ with $\lambda_u^\star > 0$, $\mathbf{Q}_u \mathbf{F}_{\mathcal{Q}}^\star = 0$
   and $\mathbf{h}_u^H (\mathbf{F}_{\mathcal{Q}}^\star \mathbf{x}) = 0$ for all $\mathbf{x}$.
2. $(\mathbf{A} - \sum_{m \in \mathcal{M}_t} \nu_m^\star \mathbf{D}_m)
   \mathbf{F}_{\mathcal{Q}}^\star = \mathbf{0}$. -/
theorem proposition2_sensingMatrix_nullspace {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (h : ιMt → ιU → ιNt → ℂ)
    (gamma : ιU → ℝ) (lam : ιU → ℝ) (nu : ιMt → ℝ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (hgamma : ∀ u : ιU, 0 < gamma u)
    (hlam : ∀ u : ιU, 0 ≤ lam u)
    (hBu : ∀ u : ιU, (-dualMatrixB_u aTx zetaSq h gamma lam nu u).PosSemidef)
    (hFQ : FQ.PosSemidef)
    (hKKT : dualMatrixB_Q aTx zetaSq h lam nu * FQ = 0) :
    (∀ u : ιU, 0 < lam u →
      userChannelMatrix h u * FQ = 0 ∧
        ∀ x : ιMt × ιNt → ℂ, star (stackedChannel h u) ⬝ᵥ (FQ *ᵥ x) = 0) ∧
    (sensingMatrix aTx zetaSq -
      ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m) * FQ = 0 := by
  have hQ : ∀ u : ιU, 0 < lam u → userChannelMatrix h u * FQ = 0 := by
    intro u hlam_u
    have hsub := congrArg (· * FQ) (remark1_dualMatrix_sub aTx zetaSq h gamma lam nu u)
    simp only [Matrix.sub_mul, hKKT, sub_zero, Matrix.smul_mul] at hsub
    have htr : ((dualMatrixB_u aTx zetaSq h gamma lam nu u * FQ).trace).re =
        lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * FQ).trace).re := by
      rw [hsub, ← Matrix.smul_mul]
      exact re_trace_real_smul_mul (lam u * (1 + (gamma u)⁻¹)) (userChannelMatrix h u) FQ
    have hnonpos : ((dualMatrixB_u aTx zetaSq h gamma lam nu u * FQ).trace).re ≤ 0 := by
      have h1 := (hBu u).re_trace_mul_nonneg hFQ
      simp only [RCLike.re_to_complex, neg_mul, Matrix.trace_neg, Complex.neg_re,
        Left.nonneg_neg_iff] at h1
      exact h1
    have hQuPSD : (userChannelMatrix h u).PosSemidef := outerSelf_posSemidef _
    have hnonneg : 0 ≤ ((userChannelMatrix h u * FQ).trace).re := by
      simpa using hQuPSD.re_trace_mul_nonneg hFQ
    have hcoeff : 0 < lam u * (1 + (gamma u)⁻¹) := by
      have hginv : 0 < (gamma u)⁻¹ := inv_pos.mpr (hgamma u)
      positivity
    have hprod_le : lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * FQ).trace).re ≤ 0 := by
      linarith
    have hprod_ge : 0 ≤ lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * FQ).trace).re :=
      mul_nonneg hcoeff.le hnonneg
    have htrQ : RCLike.re ((userChannelMatrix h u * FQ).trace) = 0 := by
      have h0 : lam u * (1 + (gamma u)⁻¹) * ((userChannelMatrix h u * FQ).trace).re = 0 :=
        le_antisymm hprod_le hprod_ge
      have h1 := (mul_eq_zero.mp h0).resolve_left hcoeff.ne'
      simpa using h1
    exact (hQuPSD.re_trace_mul_eq_zero_iff hFQ).mp htrQ
  refine ⟨fun u hlam_u ↦ ⟨hQ u hlam_u, fun x ↦ ?_⟩, ?_⟩
  · by_cases hzero : stackedChannel h u = 0
    · simp [hzero]
    · obtain ⟨p, hp⟩ := Function.ne_iff.mp hzero
      have hfac : stackedChannel h u p * (star (stackedChannel h u) ⬝ᵥ (FQ *ᵥ x)) = 0 := by
        calc
          stackedChannel h u p * (star (stackedChannel h u) ⬝ᵥ (FQ *ᵥ x))
              = ((outerSelf (stackedChannel h u) * FQ) *ᵥ x) p := by
                simp only [mulVec, dotProduct, Matrix.mul_apply, outerSelf_apply,
                  Finset.mul_sum, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ rfl
          _ = 0 := by
                rw [← userChannelMatrix_def, hQ u hlam_u, Matrix.zero_mulVec, Pi.zero_apply]
      exact (mul_eq_zero.mp hfac).resolve_left hp
  · have hdecomp :
        sensingMatrix aTx zetaSq - ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m =
          dualMatrixB_Q aTx zetaSq h lam nu +
            ∑ u : ιU, (lam u : ℂ) • userChannelMatrix h u := by
      rw [dualMatrixB_Q_def]
      abel
    rw [hdecomp, Matrix.add_mul, hKKT, zero_add, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Matrix.smul_mul]
    rcases eq_or_lt_of_le (hlam u) with h0 | hpos
    · simp [← h0]
    · rw [hQ u hpos, smul_zero]

end DualAndKkt

section BlockStructureAndProp3

/-- $m$-th AP block steering vector in $\mathbb{C}^{M_t N_t}$ supported on AP $m$. -/
@[expose] def sensingBlockVec {ιMt ιNt : Type*} [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (m : ιMt) : ιMt × ιNt → ℂ :=
  fun p ↦ if p.1 = m then aTx m p.2 else 0

lemma sensingBlockVec_def {ιMt ιNt : Type*} [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (m : ιMt) (p : ιMt × ιNt) :
    sensingBlockVec aTx m p = if p.1 = m then aTx m p.2 else 0 :=
  rfl

/-- Subspace of $\mathbb{C}^{M_t N_t}$ spanned by the per-AP steering vectors
$\{[\mathbf{0}, \ldots, \mathbf{a}(\theta_m), \ldots, \mathbf{0}]\}_{m \in \mathcal{M}_t}$. -/
@[expose] def sensingBeamSubspace {ιMt ιNt : Type*} [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) : Submodule ℂ (ιMt × ιNt → ℂ) :=
  Submodule.span ℂ (Set.range (sensingBlockVec aTx))

lemma sensingBeamSubspace_def {ιMt ιNt : Type*} [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) :
    sensingBeamSubspace aTx = Submodule.span ℂ (Set.range (sensingBlockVec aTx)) :=
  rfl

private lemma finrank_sensingBeamSubspace_le {ιMt ιNt : Type*}
    [Fintype ιMt] [DecidableEq ιMt] (aTx : ιMt → ιNt → ℂ) :
    Module.finrank ℂ (sensingBeamSubspace aTx) ≤ Fintype.card ιMt := by
  rw [sensingBeamSubspace_def]
  exact finrank_range_le_card (sensingBlockVec aTx)

private lemma sensingMatrix_apply_entry {ιMt ιMr ιNt : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (p q : ιMt × ιNt) :
    sensingMatrix aTx zetaSq p q =
      if p.1 = q.1 then
        ((totalSensingGain zetaSq p.1 : ℂ) • outerSelf (aTx p.1)) p.2 q.2
      else 0 := by
  simp only [sensingMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ mt : ιMt,
      (apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt * outerSelf (stackedSteering aTx) *
        apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt) p q =
      if p.1 = mt ∧ q.1 = mt then outerSelf (aTx mt) p.2 q.2 else 0 := by
    intro mt
    simp only [Matrix.mul_apply, apSelectionMatrix_apply, outerSelf_apply, stackedSteering_def,
      Fintype.sum_prod_type]
    by_cases hp : p.1 = mt
    · by_cases hq : q.1 = mt
      · simp only [hp, hq, true_and, ↓reduceIte, ite_and]
        rw [Finset.sum_eq_single (a := mt)]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single (a := q.2)]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single (a := mt)]
            · simp only [↓reduceIte]
              rw [Finset.sum_eq_single (a := p.2)]
              · simp
              · intro i _ hi; simp [hi.symm]
              · intro hmem; exact (hmem (Finset.mem_univ p.2)).elim
            · intro b _ hb; simp [hb]
            · intro hmem; exact (hmem (Finset.mem_univ mt)).elim
          · intro j _ hj; simp [hj]
          · intro hmem; exact (hmem (Finset.mem_univ q.2)).elim
        · intro b _ hb; simp [hb]
        · intro hmem; exact (hmem (Finset.mem_univ mt)).elim
      · simp [hp, hq]
    · simp [hp]
  simp_rw [hterm]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceIte]
    rw [Finset.sum_eq_single (a := q.1)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact (hmem (Finset.mem_univ q.1)).elim
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun mt _ ↦ ?_
    have hnot : ¬ (p.1 = mt ∧ q.1 = mt) := fun ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
    simp [hnot]

private lemma outerSelf_rank_le_one {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (outerSelf v).rank ≤ 1 := by
  have hrange : LinearMap.range (outerSelf v).mulVecLin ≤ Submodule.span ℂ {v} := by
    rintro _ ⟨x, rfl⟩
    have hvec : outerSelf v *ᵥ x = (star v ⬝ᵥ x) • v := by
      ext i
      simp only [mulVec, dotProduct, outerSelf_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Matrix.mulVecLin_apply, hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  refine (Submodule.finrank_mono hrange).trans ?_
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]
    exact zero_le
  · exact (finrank_span_singleton hv).le

private lemma outerSelf_rank_eq_one {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    (outerSelf v).rank = 1 := by
  refine le_antisymm (outerSelf_rank_le_one v) ?_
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
  have hnt : Nontrivial (LinearMap.range (outerSelf v).mulVecLin) :=
    ⟨⟨⟨v, hv_mem⟩, 0, fun h0 ↦ hv (congrArg Subtype.val h0)⟩⟩
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hnt)

private lemma matrix_rank_smul_le {m n : Type*} [Fintype n] (c : ℂ)
    (A : Matrix m n ℂ) : (c • A).rank ≤ A.rank := by
  have hle : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact Submodule.finrank_mono hle

private lemma matrix_rank_smul_eq {m n : Type*} [Fintype n] {c : ℂ} (hc : c ≠ 0)
    (A : Matrix m n ℂ) : (c • A).rank = A.rank := by
  refine le_antisymm (matrix_rank_smul_le c A) ?_
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range (c • A).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (c * A i j) * (c⁻¹ * x j) = (c * c⁻¹) * (A i j * x j) := by ring
      _ = A i j * x j := by rw [mul_inv_cancel₀ hc, one_mul]
  exact Submodule.finrank_mono hle

/-- Remark 2 (`remark2_sensingMatrix_blockDiagonal`, Section V-B):
1. $\mathbf{A}$ is block-diagonal with $m$-th diagonal block
   $\mathbf{A}_m = \bar{\zeta}_m \mathbf{a}(\theta_m)\mathbf{a}^H(\theta_m)$.
2. Every diagonal block satisfies $\mathrm{rank}(\mathbf{A}_m) \le 1$, with equality when
   $\bar{\zeta}_m \neq 0$ and $\mathbf{a}(\theta_m) \neq \mathbf{0}$.
3. $\mathrm{rank}(\mathbf{A}) \le M_t$, with equality when $\bar{\zeta}_m \neq 0$ and
   $\mathbf{a}(\theta_m) \neq \mathbf{0}$ for every $m \in \mathcal{M}_t$. -/
theorem remark2_sensingMatrix_blockDiagonal {ιMt ιMr ιNt : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) :
    (∀ p q : ιMt × ιNt, sensingMatrix aTx zetaSq p q =
      if p.1 = q.1 then
        ((totalSensingGain zetaSq p.1 : ℂ) • outerSelf (aTx p.1)) p.2 q.2
      else 0) ∧
    (∀ m : ιMt, ((totalSensingGain zetaSq m : ℂ) • outerSelf (aTx m)).rank ≤ 1) ∧
    (∀ m : ιMt, totalSensingGain zetaSq m ≠ 0 → aTx m ≠ 0 →
      ((totalSensingGain zetaSq m : ℂ) • outerSelf (aTx m)).rank = 1) ∧
    (sensingMatrix aTx zetaSq).rank ≤ Fintype.card ιMt ∧
    ((∀ m : ιMt, totalSensingGain zetaSq m ≠ 0) → (∀ m : ιMt, aTx m ≠ 0) →
      (sensingMatrix aTx zetaSq).rank = Fintype.card ιMt) := by
  have hrange_le : LinearMap.range (sensingMatrix aTx zetaSq).mulVecLin ≤
      sensingBeamSubspace aTx := by
    rintro _ ⟨x, rfl⟩
    have hvec : sensingMatrix aTx zetaSq *ᵥ x =
        ∑ m : ιMt, ((totalSensingGain zetaSq m : ℂ) *
          ∑ j : ιNt, star (aTx m j) * x (m, j)) • sensingBlockVec aTx m := by
      ext ⟨m, i⟩
      simp only [mulVec, dotProduct, sensingMatrix_apply_entry, Matrix.smul_apply,
        outerSelf_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
        sensingBlockVec_def, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Matrix.mulVecLin_apply, hvec, sensingBeamSubspace_def]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨m, rfl⟩
  refine ⟨sensingMatrix_apply_entry aTx zetaSq, fun m ↦ ?_, fun m hzeta ha ↦ ?_, ?_,
    fun hzeta ha ↦ ?_⟩
  · exact (matrix_rank_smul_le _ _).trans (outerSelf_rank_le_one _)
  · rw [matrix_rank_smul_eq (Complex.ofReal_ne_zero.mpr hzeta)]
    exact outerSelf_rank_eq_one ha
  · exact (Submodule.finrank_mono hrange_le).trans (finrank_sensingBeamSubspace_le aTx)
  · have hli : LinearIndependent ℂ (sensingBlockVec aTx) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc m
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (ha m)
      have h0 := congrFun hc (m, j)
      simp only [Finset.sum_apply, Pi.smul_apply, sensingBlockVec_def, smul_eq_mul, mul_ite,
        mul_zero, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single (a := m)] at h0
      · simp only [↓reduceIte] at h0
        exact (mul_eq_zero.mp h0).resolve_right hj
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact (hmem (Finset.mem_univ m)).elim
    have hrange_eq : LinearMap.range (sensingMatrix aTx zetaSq).mulVecLin =
        sensingBeamSubspace aTx := by
      refine le_antisymm hrange_le ?_
      rw [sensingBeamSubspace_def, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (ha m)
      let coeff : ℂ := (totalSensingGain zetaSq m : ℂ) * star (aTx m j)
      have hcoeff : coeff ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (hzeta m)) (star_ne_zero.mpr hj)
      have hcol : sensingMatrix aTx zetaSq *ᵥ Pi.single (m, j) 1 =
          coeff • sensingBlockVec aTx m := by
        ext ⟨m', i'⟩
        simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sensingMatrix_apply_entry,
          Matrix.smul_apply, outerSelf_apply, smul_eq_mul, Pi.smul_apply, sensingBlockVec_def,
          coeff]
        by_cases hm : m' = m
        · subst hm; simp only [↓reduceIte]; ring
        · simp [hm]
      refine ⟨Pi.single (m, j) coeff⁻¹, ?_⟩
      have hsingle : Pi.single (m, j) coeff⁻¹ = coeff⁻¹ • Pi.single (m, j) (1 : ℂ) := by
        ext p; simp [Pi.single_apply]
      rw [Matrix.mulVecLin_apply, hsingle, Matrix.mulVec_smul, hcol, smul_smul,
        inv_mul_cancel₀ hcoeff, one_smul]
    rw [Matrix.rank, hrange_eq, sensingBeamSubspace_def, finrank_span_eq_card hli]

/-- Per-block nullspace characterization (Section V-B): when $\nu_m > 0$ for all
$m \in \mathcal{M}_t$, any vector $\mathbf{x} \in \ker(\mathbf{A} - \sum_m \nu_m \mathbf{D}_m)$
lies in $\mathrm{span}\{\mathbf{a}_{\mathrm{block}, m}\}_{m \in \mathcal{M}_t}$. -/
theorem mem_sensingBeamSubspace_of_nullspace {ιMt ιMr ιNt : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (nu : ιMt → ℝ)
    (hnu : ∀ m : ιMt, 0 < nu m)
    {x : ιMt × ιNt → ℂ}
    (hx : (sensingMatrix aTx zetaSq -
      ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m) *ᵥ x = 0) :
    x ∈ sensingBeamSubspace aTx := by
  let eta : ιMt → ℂ := fun m ↦
    (nu m : ℂ)⁻¹ * ((totalSensingGain zetaSq m : ℂ) * ∑ j : ιNt, star (aTx m j) * x (m, j))
  have hx_eq : x = ∑ m : ιMt, eta m • sensingBlockVec aTx m := by
    ext ⟨m, i⟩
    have hrow := congrFun hx (m, i)
    simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hrow
    have hAx : (sensingMatrix aTx zetaSq *ᵥ x) (m, i) =
        ((totalSensingGain zetaSq m : ℂ) * ∑ j : ιNt, star (aTx m j) * x (m, j)) * aTx m i := by
      simp only [mulVec, dotProduct, sensingMatrix_apply_entry, Matrix.smul_apply, outerSelf_apply,
        smul_eq_mul, Fintype.sum_prod_type, ite_mul, zero_mul]
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact (hmem (Finset.mem_univ m)).elim
    have hDx : (∑ m' : ιMt, (nu m' : ℂ) * (apSelectionMatrix (ιNt := ιNt) m' *ᵥ x) (m, i)) =
        (nu m : ℂ) * x (m, i) := by
      rw [Finset.sum_eq_single m]
      · simp only [mulVec, dotProduct, apSelectionMatrix_apply, true_and, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact (hmem (Finset.mem_univ m)).elim
      · intro b _ hb
        have hzero : (apSelectionMatrix (ιNt := ιNt) b *ᵥ x) (m, i) = 0 := by
          simp [mulVec, dotProduct, apSelectionMatrix_apply, hb.symm]
        simp [hzero]
      · intro hmem; exact (hmem (Finset.mem_univ m)).elim
    rw [hAx, hDx] at hrow
    have hnu_ne : (nu m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnu m).ne'
    have hcoeff : x (m, i) = eta m * aTx m i := by
      dsimp only [eta]
      calc
        x (m, i) = (nu m : ℂ)⁻¹ * ((nu m : ℂ) * x (m, i)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnu_ne, one_mul]
        _ = (nu m : ℂ)⁻¹ *
            (((totalSensingGain zetaSq m : ℂ) * ∑ j : ιNt, star (aTx m j) * x (m, j)) *
              aTx m i) := by rw [hrow]
        _ = _ := by ring
    simp only [Finset.sum_apply, Pi.smul_apply, sensingBlockVec_def, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single m]
    · simp [hcoeff]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact (hmem (Finset.mem_univ m)).elim
  rw [hx_eq, sensingBeamSubspace_def]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Proposition 3 (`proposition3_sensingStreams_le_numTxAp`, Section V-B, eq. (38)):
for $\nu_m^\star > 0$ for all $m \in \mathcal{M}_t$, any sensing matrix
$\mathbf{F}_{\mathcal{Q}}^\star$ in the nullspace of
$\mathbf{A} - \sum_m \nu_m^\star \mathbf{D}_m$ has rank at most $M_t$, and
$\mathrm{rank}(\mathbf{A} - \sum_m \nu_m^\star \mathbf{D}_m) \ge M_t (N_t - 1)$. -/
theorem proposition3_sensingStreams_le_numTxAp {ιMt ιMr ιNt : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (nu : ιMt → ℝ)
    (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ)
    (hnu : ∀ m : ιMt, 0 < nu m)
    (hnull : (sensingMatrix aTx zetaSq -
      ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m) * FQ = 0) :
    FQ.rank ≤ Fintype.card ιMt ∧
      Fintype.card ιMt * (Fintype.card ιNt - 1) ≤
        (sensingMatrix aTx zetaSq -
          ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m).rank := by
  let M := sensingMatrix aTx zetaSq - ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m
  have hker_le : LinearMap.ker M.mulVecLin ≤ sensingBeamSubspace aTx := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    exact mem_sensingBeamSubspace_of_nullspace aTx zetaSq nu hnu hx
  refine ⟨?_, ?_⟩
  · have hrange_le : LinearMap.range FQ.mulVecLin ≤ sensingBeamSubspace aTx := by
      rintro _ ⟨x, rfl⟩
      refine hker_le ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      change (M * FQ) *ᵥ x = 0
      rw [hnull, Matrix.zero_mulVec]
    exact (Submodule.finrank_mono hrange_le).trans (finrank_sensingBeamSubspace_le aTx)
  · have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi, Fintype.card_prod] at hrk
    have hker_finrank : Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≤ Fintype.card ιMt :=
      (Submodule.finrank_mono hker_le).trans (finrank_sensingBeamSubspace_le aTx)
    change Fintype.card ιMt * (Fintype.card ιNt - 1) ≤ M.rank
    rcases Nat.eq_zero_or_pos (Fintype.card ιNt) with h0 | hpos
    · simp [h0]
    · have hprod : Fintype.card ιMt * (Fintype.card ιNt - 1) + Fintype.card ιMt =
          Fintype.card ιMt * Fintype.card ιNt := by
        calc
          Fintype.card ιMt * (Fintype.card ιNt - 1) + Fintype.card ιMt
              = Fintype.card ιMt * ((Fintype.card ιNt - 1) + 1) := by ring
          _ = Fintype.card ιMt * Fintype.card ιNt := by rw [Nat.sub_add_cancel hpos]
      have hM_rank : M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
      omega

end BlockStructureAndProp3

section RayleighProp4

/-- Linear functional $\mathbf{x} \mapsto \mathbf{z}^H \mathbf{x}$. -/
@[expose] def dotProductLinear {ι : Type*} [Fintype ι] (z : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun x := star z ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

private lemma mem_ker_dotProductLinear_iff {ι : Type*} [Fintype ι] (z x : ι → ℂ) :
    x ∈ LinearMap.ker (dotProductLinear z) ↔ star z ⬝ᵥ x = 0 :=
  Iff.rfl

private def orthoComplementSubmodule {ι : Type*} [Fintype ι] (W : Submodule ℂ (ι → ℂ)) :
    Submodule ℂ (ι → ℂ) where
  carrier := {z : ι → ℂ | ∀ x ∈ W, star z ⬝ᵥ x = 0}
  zero_mem' x _ := by simp
  add_mem' hz₁ hz₂ x hx := by
    simp only [star_add, add_dotProduct]
    rw [hz₁ x hx, hz₂ x hx, add_zero]
  smul_mem' c z hz x hx := by
    simp only [star_smul, smul_dotProduct, smul_eq_mul]
    rw [hz x hx, mul_zero]

private lemma ae_not_forall_dotProduct_eq_zero_properComplexGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → ℂ)) (hW : 0 < Module.finrank ℂ W) :
    ∀ᵐ z ∂properComplexGaussianMeasure (0 : ι → ℂ) 1, ¬ (∀ x ∈ W, star z ⬝ᵥ x = 0) := by
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hW
    exact Nat.lt_irrefl 0 hW
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let WperpR : Submodule ℝ (ι → ℂ) := (orthoComplementSubmodule W).restrictScalars ℝ
  have hne_top : WperpR ≠ ⊤ := by
    intro htop
    have hw₀_perp : w₀ ∈ orthoComplementSubmodule W := by
      have : w₀ ∈ WperpR := by rw [htop]; trivial
      exact this
    have hdot0 : star w₀ ⬝ᵥ w₀ = 0 := hw₀_perp w₀ hw₀_mem
    have hnorm0 : vecNormSq w₀ = 0 := by
      rw [vecNormSq_eq_re_star_dotProduct, hdot0, Complex.zero_re]
    have hzero : w₀ = 0 := by
      ext i
      have hsum : ∑ j : ι, Complex.normSq (w₀ j) = 0 := hnorm0
      have hi : Complex.normSq (w₀ i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsum i
          (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp hi
    exact hw₀_ne hzero
  have hvol0 : volume (WperpR : Set (ι → ℂ)) = 0 :=
    Measure.addHaar_submodule volume WperpR hne_top
  have hmeas_set : MeasurableSet (WperpR : Set (ι → ℂ)) :=
    (Submodule.isClosed_of_finiteDimensional WperpR).measurableSet
  have hgauss0 : properComplexGaussianMeasure (0 : ι → ℂ) 1 (WperpR : Set (ι → ℂ)) = 0 := by
    rw [properComplexGaussianMeasure_eq_withDensity (0 : ι → ℂ) Matrix.PosDef.one,
      withDensity_apply _ hmeas_set, setLIntegral_measure_zero _ _ hvol0]
  simp only [ae_iff, Classical.not_not]
  exact hgauss0

private lemma finrank_inf_ker_dotProduct_le {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (ι → ℂ)) (z : ι → ℂ) (hz : ¬ (∀ x ∈ W, star z ⬝ᵥ x = 0)) :
    Module.finrank ℂ ((W ⊓ LinearMap.ker (dotProductLinear z) : Submodule ℂ (ι → ℂ))) ≤
      Module.finrank ℂ W - 1 := by
  let ψ : W →ₗ[ℂ] ℂ := (dotProductLinear z).domRestrict W
  have hker_map : Submodule.map W.subtype (LinearMap.ker ψ) =
      (W ⊓ LinearMap.ker (dotProductLinear z) : Submodule ℂ (ι → ℂ)) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨hxW, hxker⟩
      exact ⟨⟨x, hxW⟩, hxker, rfl⟩
  have hker_finrank :
      Module.finrank ℂ ((W ⊓ LinearMap.ker (dotProductLinear z) : Submodule ℂ (ι → ℂ))) =
        Module.finrank ℂ (LinearMap.ker ψ) := by
    rw [← hker_map]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype
      (Submodule.injective_subtype W) (LinearMap.ker ψ)).symm
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  push Not at hz
  obtain ⟨x, hxW, hxz⟩ := hz
  have hnt : Nontrivial (LinearMap.range ψ) :=
    ⟨⟨⟨ψ ⟨x, hxW⟩, LinearMap.mem_range_self ψ ⟨x, hxW⟩⟩, 0,
      fun h0 ↦ hxz (congrArg Subtype.val h0)⟩⟩
  have hrange_pos : 1 ≤ Module.finrank ℂ (LinearMap.range ψ) :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hnt)
  omega

/-- Subspace of $\mathbb{C}^{M_t N_t}$ consisting of vectors in the per-AP sensing beam span
that are orthogonal to the stacked channels $\mathbf{h}_u$ for all $u \in s$. -/
@[expose] def restrictedSensingSubspace {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (s : Finset ιU) (h : ιU → ιMt × ιNt → ℂ) :
    Submodule ℂ (ιMt × ιNt → ℂ) :=
  sensingBeamSubspace aTx ⊓ ⨅ u ∈ s, LinearMap.ker (dotProductLinear (h u))

lemma restrictedSensingSubspace_def {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (s : Finset ιU) (h : ιU → ιMt × ιNt → ℂ) :
    restrictedSensingSubspace aTx s h =
      sensingBeamSubspace aTx ⊓ ⨅ u ∈ s, LinearMap.ker (dotProductLinear (h u)) :=
  rfl

private lemma restrictedSensingSubspace_empty {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (h : ιU → ιMt × ιNt → ℂ) :
    restrictedSensingSubspace aTx ∅ h = sensingBeamSubspace aTx := by
  simp [restrictedSensingSubspace_def]

private lemma restrictedSensingSubspace_insert {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιU]
    (aTx : ιMt → ιNt → ℂ) (u : ιU) (s : Finset ιU) (h : ιU → ιMt × ιNt → ℂ) :
    restrictedSensingSubspace aTx (insert u s) h =
      restrictedSensingSubspace aTx s h ⊓ LinearMap.ker (dotProductLinear (h u)) := by
  simp only [restrictedSensingSubspace_def, Finset.mem_insert, iInf_or, iInf_inf_eq,
    iInf_iInf_eq_left]
  ac_rfl

private lemma measurableSet_finrank_restrictedSensingSubspace_le {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (s : Finset ιU) (k : ℕ) :
    MeasurableSet {h : ιU → ιMt × ιNt → ℂ |
      Module.finrank ℂ (restrictedSensingSubspace aTx s h) ≤ k} := by
  let W₀ := sensingBeamSubspace aTx
  let b := Module.finBasis ℂ W₀
  let mat : (ιU → ιMt × ιNt → ℂ) → Matrix s (Fin (Module.finrank ℂ W₀)) ℂ :=
    fun h ↦ Matrix.of fun u j ↦ star (h u.1) ⬝ᵥ (b j).1
  have hfinrank_rel : ∀ h : ιU → ιMt × ιNt → ℂ,
      (mat h).rank + Module.finrank ℂ (restrictedSensingSubspace aTx s h) =
        Module.finrank ℂ W₀ := by
    intro h
    let L : W₀ →ₗ[ℂ] (s → ℂ) :=
      { toFun := fun w u ↦ star (h u.1) ⬝ᵥ w.1
        map_add' := fun w₁ w₂ ↦ by ext u; exact dotProduct_add _ _ _
        map_smul' := fun c w ↦ by ext u; exact dotProduct_smul _ _ _ }
    have hker_eq : Submodule.map W₀.subtype (LinearMap.ker L) =
        restrictedSensingSubspace aTx s h := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        restrictedSensingSubspace_def, Submodule.mem_inf]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.2, (Submodule.mem_iInf _).2 fun u ↦ (Submodule.mem_iInf _).2 fun hu ↦ ?_⟩
        exact congrFun hw ⟨u, hu⟩
      · rintro ⟨hxW, hxker⟩
        refine ⟨⟨x, hxW⟩, ?_, rfl⟩
        ext ⟨u, hu⟩
        exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hxker u) hu
    have hker_fin : Module.finrank ℂ (restrictedSensingSubspace aTx s h) =
        Module.finrank ℂ (LinearMap.ker L) := by
      rw [← hker_eq]
      exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W₀.subtype
        (Submodule.injective_subtype W₀) (LinearMap.ker L))).symm
    have htoMat : LinearMap.toMatrix b (Pi.basisFun ℂ s) L = mat h := by
      ext u j
      simp [LinearMap.toMatrix_apply, L, mat]
    have hrk_mat : (mat h).rank = Module.finrank ℂ (LinearMap.range L) := by
      rw [← htoMat, LinearMap.rank_toMatrix]
    rw [hrk_mat, hker_fin]
    exact LinearMap.finrank_range_add_finrank_ker L
  have hset_eq : {h : ιU → ιMt × ιNt → ℂ |
      Module.finrank ℂ (restrictedSensingSubspace aTx s h) ≤ k} =
      {h : ιU → ιMt × ιNt → ℂ | Module.finrank ℂ W₀ - k ≤ (mat h).rank} := by
    ext h
    simp only [Set.mem_ofPred_eq]
    have hrel := hfinrank_rel h
    omega
  rw [hset_eq]
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W₀ - k) with h0 | hpos
  · simp [h0]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hr]
    have hcompl : {h : ιU → ιMt × ιNt → ℂ | r + 1 ≤ (mat h).rank} =
        (⋂ (rowIdx : Fin (r + 1) ↪ s) (colIdx : Fin (r + 1) ↪ Fin (Module.finrank ℂ W₀)),
          {h : ιU → ιMt × ιNt → ℂ | ((mat h).submatrix rowIdx colIdx).det = 0})ᶜ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
      rw [← Nat.lt_iff_add_one_le, ← not_le, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    rw [hcompl]
    refine MeasurableSet.compl
      (MeasurableSet.iInter fun rowIdx ↦ MeasurableSet.iInter fun colIdx ↦ ?_)
    have hmeas_det : Measurable fun h : ιU → ιMt × ιNt → ℂ ↦
        ((mat h).submatrix rowIdx colIdx).det := by
      simp only [Matrix.det_apply, Matrix.submatrix_apply, mat, Matrix.of_apply, dotProduct]
      refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
      refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_sum _ fun p _ ↦ ?_
      refine Measurable.mul ?_ measurable_const
      exact continuous_star.measurable.comp ((measurable_pi_apply p).comp (measurable_pi_apply _))
    exact measurableSet_eq_fun hmeas_det measurable_const

private lemma ae_finrank_restrictedSensingSubspace_le {ιMt ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (s : Finset ιU) :
    ∀ᵐ h ∂Measure.pi (fun _ : ιU ↦
        properComplexGaussianMeasure (0 : ιMt × ιNt → ℂ) 1),
      Module.finrank ℂ (restrictedSensingSubspace aTx s h) ≤
        Module.finrank ℂ (sensingBeamSubspace aTx) - s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Filter.Eventually.of_forall fun h ↦ ?_
    rw [restrictedSensingSubspace_empty]
    exact le_rfl
  | @insert u s hu ih =>
    let γ : Measure (ιMt × ιNt → ℂ) := properComplexGaussianMeasure (0 : ιMt × ιNt → ℂ) 1
    let p : ιU → Prop := fun v ↦ v ≠ u
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ιU ↦ ιMt × ιNt → ℂ) p
    let μ₁ : Measure (∀ v : Subtype p, ιMt × ιNt → ℂ) := Measure.pi (fun _ ↦ γ)
    let μ₂ : Measure (∀ v : {v : ιU // ¬ p v}, ιMt × ιNt → ℂ) := Measure.pi (fun _ ↦ γ)
    have hmp : MeasurePreserving e (Measure.pi (fun _ : ιU ↦ γ)) (μ₁.prod μ₂) :=
      measurePreserving_piEquivPiSubtypeProd (fun _ : ιU ↦ γ) p
    have hmeas_insert : MeasurableSet {q : (∀ v : Subtype p, ιMt × ιNt → ℂ) ×
        (∀ v : {v : ιU // ¬ p v}, ιMt × ιNt → ℂ) |
        Module.finrank ℂ (restrictedSensingSubspace aTx (insert u s) (e.symm q)) ≤
          Module.finrank ℂ (sensingBeamSubspace aTx) - (insert u s).card} :=
      e.symm.measurable (measurableSet_finrank_restrictedSensingSubspace_le aTx (insert u s) _)
    have hrest_eq : ∀ (h₁ : ∀ v : Subtype p, ιMt × ιNt → ℂ)
        (h₂ : ∀ v : {v : ιU // ¬ p v}, ιMt × ιNt → ℂ) (v : ιU) (hv : v ∈ s),
        e.symm (h₁, h₂) v = h₁ ⟨v, fun hvu ↦ hu (hvu ▸ hv)⟩ := by
      intro h₁ h₂ v hv
      have hpv : p v := fun hvu ↦ hu (hvu ▸ hv)
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hpv]
    have hu_eq : ∀ (h₁ : ∀ v : Subtype p, ιMt × ιNt → ℂ)
        (h₂ : ∀ v : {v : ιU // ¬ p v}, ιMt × ιNt → ℂ),
        e.symm (h₁, h₂) u = h₂ ⟨u, not_not.mpr rfl⟩ := by
      intro h₁ h₂
      have hnpu : ¬ p u := not_not.mpr rfl
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hnpu]
    let liftRest : (∀ v : Subtype p, ιMt × ιNt → ℂ) → (ιU → ιMt × ιNt → ℂ) :=
      fun h₁ v ↦ if hv : p v then h₁ ⟨v, hv⟩ else 0
    have hW_eq : ∀ h₁ h₂,
        restrictedSensingSubspace aTx s (e.symm (h₁, h₂)) =
          restrictedSensingSubspace aTx s (liftRest h₁) := by
      intro h₁ h₂
      ext x
      simp only [restrictedSensingSubspace_def, Submodule.mem_inf, Submodule.mem_iInf,
        mem_ker_dotProductLinear_iff]
      refine and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ ?_
      have hpv : p v := fun hvu ↦ hu (hvu ▸ hv)
      rw [hrest_eq h₁ h₂ v hv]
      simp [liftRest, hpv]
    have ih_rest : ∀ᵐ h₁ ∂μ₁,
        Module.finrank ℂ (restrictedSensingSubspace aTx s (liftRest h₁)) ≤
          Module.finrank ℂ (sensingBeamSubspace aTx) - s.card := by
      have hmp_fst : MeasurePreserving (Prod.fst ∘ e) (Measure.pi (fun _ : ιU ↦ γ)) μ₁ :=
        measurePreserving_fst.comp hmp
      have hmeas_s : MeasurableSet {h₁ : ∀ v : Subtype p, ιMt × ιNt → ℂ |
          Module.finrank ℂ (restrictedSensingSubspace aTx s (liftRest h₁)) ≤
            Module.finrank ℂ (sensingBeamSubspace aTx) - s.card} := by
        have hcont_lift : Continuous liftRest := by
          refine continuous_pi fun v ↦ ?_
          by_cases hv : p v
          · simp only [liftRest, hv, ↓reduceDIte]
            exact continuous_apply (⟨v, hv⟩ : Subtype p)
          · simp only [liftRest, hv, ↓reduceDIte]
            exact continuous_const
        exact hcont_lift.measurable (measurableSet_finrank_restrictedSensingSubspace_le aTx s _)
      rw [← hmp_fst.map_eq, ae_map_iff hmp_fst.measurable.aemeasurable hmeas_s]
      filter_upwards [ih] with h hh
      have hsub_eq : restrictedSensingSubspace aTx s (liftRest (e h).1) =
          restrictedSensingSubspace aTx s h := by
        ext x
        simp only [restrictedSensingSubspace_def, Submodule.mem_inf, Submodule.mem_iInf,
          mem_ker_dotProductLinear_iff]
        refine and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ ?_
        have hpv : p v := fun hvu ↦ hu (hvu ▸ hv)
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, liftRest, hpv]
      exact hsub_eq ▸ hh
    have hae_prod : ∀ᵐ q ∂μ₁.prod μ₂,
        Module.finrank ℂ (restrictedSensingSubspace aTx (insert u s) (e.symm q)) ≤
          Module.finrank ℂ (sensingBeamSubspace aTx) - (insert u s).card := by
      rw [Measure.ae_prod_iff_ae_ae hmeas_insert]
      filter_upwards [ih_rest] with h₁ hh₁
      let W : Submodule ℂ (ιMt × ιNt → ℂ) := restrictedSensingSubspace aTx s (liftRest h₁)
      have hh₁' : Module.finrank ℂ W ≤ Module.finrank ℂ (sensingBeamSubspace aTx) - s.card := hh₁
      rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with hW0 | hWpos
      · refine Filter.Eventually.of_forall fun h₂ ↦ ?_
        rw [restrictedSensingSubspace_insert, hW_eq, Finset.card_insert_of_notMem hu]
        have hle :
            Module.finrank ℂ ((W ⊓ LinearMap.ker (dotProductLinear (e.symm (h₁, h₂) u)) :
              Submodule ℂ (ιMt × ιNt → ℂ))) ≤ Module.finrank ℂ W :=
          Submodule.finrank_mono inf_le_left
        dsimp only [W] at hle hW0
        omega
      · let uIdx : {v : ιU // ¬ p v} := ⟨u, not_not.mpr rfl⟩
        have hmp_u : MeasurePreserving
            (fun h₂ : ∀ v : {v : ιU // ¬ p v}, ιMt × ιNt → ℂ ↦ h₂ uIdx) μ₂ γ :=
          measurePreserving_eval (fun _ : {v : ιU // ¬ p v} ↦ γ) uIdx
        have hae_u : ∀ᵐ h₂ ∂μ₂, ¬ (∀ x ∈ W, star (h₂ uIdx) ⬝ᵥ x = 0) :=
          hmp_u.quasiMeasurePreserving.ae
            (ae_not_forall_dotProduct_eq_zero_properComplexGaussian W hWpos)
        filter_upwards [hae_u] with h₂ hh₂
        rw [restrictedSensingSubspace_insert, hW_eq, hu_eq, Finset.card_insert_of_notMem hu]
        have hdrop := finrank_inf_ker_dotProduct_le W (h₂ uIdx) hh₂
        dsimp only [W, uIdx] at hdrop
        omega
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_prod] with h hh
    rw [e.symm_apply_apply] at hh
    exact hh

/-- Proposition 4 (`proposition4_rayleigh_sensingStreams_ae_le`, Section V-B, eq. (39)):
under i.i.d. Rayleigh channels $\mathbf{h}_{mu} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_t})$
(equivalently $\mathbf{h}_u \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{M_t N_t})$), with
probability $1$ every KKT sensing beamforming matrix $\mathbf{F}_{\mathcal{Q}}^\star$ (for any
$\nu_m^\star > 0$ and $\lambda_u^\star > 0$) satisfies
$\mathrm{rank}(\mathbf{F}_{\mathcal{Q}}^\star) \le \max(M_t - U, 0)$. -/
theorem proposition4_rayleigh_sensingStreams_ae_le {ιMt ιMr ιNt ιU : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) :
    ∀ᵐ h ∂Measure.pi (fun _ : ιU ↦
        properComplexGaussianMeasure (0 : ιMt × ιNt → ℂ) 1),
      ∀ (nu : ιMt → ℝ) (lam : ιU → ℝ)
        (FQ : Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ),
        (∀ m : ιMt, 0 < nu m) →
        (∀ u : ιU, 0 < lam u) →
        (sensingMatrix aTx zetaSq -
          ∑ m : ιMt, (nu m : ℂ) • apSelectionMatrix (ιNt := ιNt) m) * FQ = 0 →
        (∀ u : ιU, 0 < lam u →
          userChannelMatrix (fun m u' i ↦ h u' (m, i)) u * FQ = 0) →
        FQ.rank ≤ max (Fintype.card ιMt - Fintype.card ιU) 0 := by
  filter_upwards [ae_finrank_restrictedSensingSubspace_le aTx Finset.univ] with h hh
  intro nu lam FQ hnu hlam hA_null hQ_null
  have hrange_le : LinearMap.range FQ.mulVecLin ≤ restrictedSensingSubspace aTx Finset.univ h := by
    rintro _ ⟨x, rfl⟩
    rw [restrictedSensingSubspace_def, Submodule.mem_inf]
    refine ⟨?_, (Submodule.mem_iInf _).2 fun u ↦ (Submodule.mem_iInf _).2 fun _ ↦ ?_⟩
    · refine mem_sensingBeamSubspace_of_nullspace aTx zetaSq nu hnu ?_
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA_null, Matrix.zero_mulVec]
    · rw [mem_ker_dotProductLinear_iff, Matrix.mulVecLin_apply]
      let h' : ιMt → ιU → ιNt → ℂ := fun m u' i ↦ h u' (m, i)
      have hstack : stackedChannel h' u = h u := by
        ext ⟨m, i⟩; rfl
      rw [← hstack]
      by_cases hzero : stackedChannel h' u = 0
      · simp [hzero]
      · obtain ⟨p, hp⟩ := Function.ne_iff.mp hzero
        have hfac : stackedChannel h' u p * (star (stackedChannel h' u) ⬝ᵥ (FQ *ᵥ x)) = 0 := by
          calc
            stackedChannel h' u p * (star (stackedChannel h' u) ⬝ᵥ (FQ *ᵥ x))
                = ((outerSelf (stackedChannel h' u) * FQ) *ᵥ x) p := by
                  simp only [mulVec, dotProduct, Matrix.mul_apply, outerSelf_apply,
                    Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ rfl
            _ = 0 := by
                  rw [← userChannelMatrix_def, hQ_null u (hlam u), Matrix.zero_mulVec,
                    Pi.zero_apply]
        exact (mul_eq_zero.mp hfac).resolve_left hp
  have hW0 : Module.finrank ℂ (sensingBeamSubspace aTx) ≤ Fintype.card ιMt :=
    finrank_sensingBeamSubspace_le aTx
  rw [Finset.card_univ] at hh
  have hsub : Module.finrank ℂ (restrictedSensingSubspace aTx Finset.univ h) ≤
      Fintype.card ιMt - Fintype.card ιU := by
    omega
  have hrk : FQ.rank ≤ Fintype.card ιMt - Fintype.card ιU :=
    (Submodule.finrank_mono hrange_le).trans hsub
  simpa using hrk

end RayleighProp4

end

end Papers.arxiv_2301_11328
