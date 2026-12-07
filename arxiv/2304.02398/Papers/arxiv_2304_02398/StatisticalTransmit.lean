module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v2), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02398.BoundedTransmit
public import Papers.arxiv_2304_02398.StatisticalBti

/-!
# Statistical-CSI Transmit Beamforming Relaxation and Rank-One Analysis

Formalization of Section 4.1 (`\label{ActiveBeamStat}`: quadratic-lifted outage constraint
`(\eqref{inequaw})`, Bernstein-type inequality approximation `(\eqref{BTIw})`–`(\eqref{C2Bw2New})`,
Problem **P8**, its semidefinite relaxation dropping `C10`, rank-one tightness under dual-slack
nullity one, and a multicast rank-two uniqueness counterexample) from Bin Lyu, Chao Zhou, Shimin
Gong, Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS Enabled
Symbiotic Radio Multicast Communications*, `arXiv:2304.02398v2` (`FINAL_VERSION.tex`), formalized
under standard Lean axioms.

## Main declarations

- **Quadratic-lifted outage constraint and BTI transmit blocks**: `inequawProb`,
  `constraintC20_iff_inequaw_outerProd`, `bMatW`, `bMatW_isHermitian`, `bVecWPaper`,
  `star_bVecWPaper`, `bVecWCorr`, `bScalW`, `ConstraintC2Bw1`, `ConstraintC2Bw2`,
  `ConstraintC2Bw2New`, `constraintC2Bw2_iff_new`, `ConstraintC2Bw3`, `activeBeamStat_safe_of_C2Bw`,
  `constraintC20_of_C2Bw`, `exists_bVecWPaper_ne_bVecWCorr`.
- **Problem P8 and semidefinite relaxation**: `FeasibleP8`, `IsOptimalP8`, `FeasibleP8Relaxed`,
  `IsOptimalP8Relaxed`, `feasibleP7_of_feasibleP8`.
- **Rank-one tightness and multicast counterexample**: `p8Relaxed_ne_zero_of_pos_snr`,
  `p8Relaxed_rank_one_of_nullity_one`, `exists_p8Relaxed_unique_optimal_rank_two`.

## Source correspondence

- Section 4.1 (`\label{ActiveBeamStat}`, `FINAL_VERSION.tex` lines 567–618): `inequawProb`
  `(\eqref{inequaw})`, `bMatW`, `bVecWPaper`, `bVecWCorr`, `bScalW` `(\eqref{BTIw})`,
  `ConstraintC2Bw1` `(\eqref{C2Bw1})`, `ConstraintC2Bw2` `(\eqref{C2Bw2})`, `ConstraintC2Bw3`
  `(\eqref{C2Bw3})`, `ConstraintC2Bw2New` `(\eqref{C2Bw2New})`.
- Section 4.1, Problem **P8** (`\tag{\textbf{P8}}`, `FINAL_VERSION.tex`
  lines 619–628): `FeasibleP8`, `IsOptimalP8`, `FeasibleP8Relaxed`, `IsOptimalP8Relaxed`,
  `feasibleP7_of_feasibleP8`, `p8Relaxed_rank_one_of_nullity_one`.

## Formalization Notes

- **Section 4.1 (`FINAL_VERSION.tex` lines 585–587)**: In `(\eqref{BTIw})`, the row vector
  $\bm{b}_q^H = [-\epsilon_{g,q} \hat{\bm{g}}_{e,q} \bm{J}_w,\; -\epsilon_{h,q} \hat{\bm{h}}_{e,q}
  \bm{W}]$ omits Hermitian conjugation on $\hat{\bm{g}}_{e,q}$ and $\hat{\bm{h}}_{e,q}$ (whereas
  `(\eqref{C2Bw2New})` uses the conjugated blocks $\bm{J}_w \hat{\bm{g}}_{e,q}$ and
  $\bm{W} \hat{\bm{h}}_{e,q}$). Both `bVecWPaper` and `bVecWCorr` are formalized, and
  `exists_bVecWPaper_ne_bVecWCorr` shows that they differ on non-real channel estimates.
- **Section 4.1 (`FINAL_VERSION.tex` line 627)**: Line 627 claims unconditionally that the optimal
  solution $\bm{W}^*$ to the semidefinite relaxation of **P8** is rank-one. While rank-one
  tightness holds when the PSD dual slack $\bm{\Omega}$ satisfies $\dim \ker \bm{\Omega} = 1$
  (`p8Relaxed_rank_one_of_nullity_one`), `exists_p8Relaxed_unique_optimal_rank_two` exhibits a
  non-degenerate multicast system ($N = 2, M = 2, K = 6, Q = 1$) where **P8** is feasible yet the
  unique optimal solution to the SDR relaxation of **P8** is $\bm{W}^* = \bm{I}_2$ of rank $2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ComplexConjugate Matrix

namespace Papers.arxiv_2304_02398

/-! ### 1. Transmit-Side BTI Relaxation under Statistical CSI -/

/-- Quadratic-lifted transmit-side Eve outage probability constraint with statistical CSI laws. -/
def inequawProb {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : Prop :=
  HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ∧
    ∀ q : Fin Q, 1 - ρ q ≤ P.real {ω | 0 ≤ pt.γe * nc.σeSq q -
      ((star (ch.hEveHat q + Δh q ω) ⬝ᵥ (W *ᵥ (ch.hEveHat q + Δh q ω))).re +
        (star (ch.gEveHat q + Δg q ω) ⬝ᵥ
          (jwMat ch.G v W pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg q ω))).re)}
/-- Definitional characterization of `inequawProb`. -/
theorem inequawProb_def {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    inequawProb P ch nc pt SigmaH SigmaG ρ Δh Δg W v ↔
      HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ∧
        ∀ q, 1 - ρ q ≤ P.real {ω | 0 ≤ pt.γe * nc.σeSq q -
          ((star (ch.hEveHat q + Δh q ω) ⬝ᵥ (W *ᵥ (ch.hEveHat q + Δh q ω))).re +
            (star (ch.gEveHat q + Δg q ω) ⬝ᵥ
              (jwMat ch.G v W pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg q ω))).re)} := Iff.rfl

/-- Exact equivalence between `ConstraintC20` and `inequawProb` on `W = outerProd w`. -/
theorem constraintC20_iff_inequaw_outerProd {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    {SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ} {SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ}
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) (hstat : HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) :
    ConstraintC20 P ch nc pt ρ Δh Δg w v ↔
      inequawProb P ch nc pt SigmaH SigmaG ρ Δh Δg (outerProd w) v := by
  rw [constraintC20_def, inequawProb_def]
  have hset (q : Fin Q) : {ω | eveSnr ch nc (reflectionDiag v) w q (Δh q ω) (Δg q ω) ≤ pt.γe} =
      {ω | 0 ≤ pt.γe * nc.σeSq q -
        ((star (ch.hEveHat q + Δh q ω) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh q ω))).re +
          (star (ch.gEveHat q + Δg q ω) ⬝ᵥ
            (jwMat ch.G v (outerProd w) pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg q ω))).re)} := by
    ext ω; simp only [Set.mem_ofPred_eq, eveSnr_le_iff_jwMat ch nc pt v w q (hσe q) hσI, sub_nonneg]
  simp_rw [hset]; exact ⟨fun h ↦ ⟨hstat, h⟩, fun h ↦ h.2⟩

section TransmitBtiDefs

variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds)

/-- Transmit-side BTI quadratic matrix $\bm{B}_q =
\mathrm{diag}(-\epsilon_{g,q}^2 \bm{J}_w,\; -\epsilon_{h,q}^2 \bm{W})$. -/
def bMatW (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) (q : Fin Q) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  statBMat (jwMat ch.G v W pt.γe nc.σISq) W (εg q) (εh q)
/-- Definitional formula for `bMatW`. -/
theorem bMatW_def (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) (q : Fin Q) :
    bMatW ch nc pt εg εh W v q = statBMat (jwMat ch.G v W pt.γe nc.σISq) W (εg q) (εh q) := rfl

/-- `bMatW` is Hermitian whenever `W` is Hermitian. -/
theorem bMatW_isHermitian (εg εh : Fin Q → ℝ) {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian)
    (v : Fin M → ℂ) (q : Fin Q) : (bMatW ch nc pt εg εh W v q).IsHermitian :=
  statBMat_isHermitian (jwMat_isHermitian ch.G v hW pt.γe nc.σISq) hW (εg q) (εh q)

/-- Literal unconjugated transmit-side BTI linear vector whose conjugate transpose has blocks
$-\epsilon_{g,q} \hat{\bm{g}}_{e,q}^T \bm{J}_w$ and
$-\epsilon_{h,q} \hat{\bm{h}}_{e,q}^T \bm{W}$. -/
def bVecWPaper (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) (q : Fin Q) :
    Fin M ⊕ Fin N → ℂ :=
  star (Sum.elim (-((εg q : ℂ) • (ch.gEveHat q ᵥ* jwMat ch.G v W pt.γe nc.σISq)))
    (-((εh q : ℂ) • (ch.hEveHat q ᵥ* W))))
/-- Definitional formula for `bVecWPaper`. -/
theorem bVecWPaper_def (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ)
    (q : Fin Q) : bVecWPaper ch nc pt εg εh W v q =
      star (Sum.elim (-((εg q : ℂ) • (ch.gEveHat q ᵥ* jwMat ch.G v W pt.γe nc.σISq)))
        (-((εh q : ℂ) • (ch.hEveHat q ᵥ* W)))) := rfl

/-- Conjugate-transpose row vector of `bVecWPaper`. -/
@[simp] theorem star_bVecWPaper (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) (q : Fin Q) : star (bVecWPaper ch nc pt εg εh W v q) =
      Sum.elim (-((εg q : ℂ) • (ch.gEveHat q ᵥ* jwMat ch.G v W pt.γe nc.σISq)))
        (-((εh q : ℂ) • (ch.hEveHat q ᵥ* W))) := star_star _

/-- Corrected transmit-side BTI linear vector $\bm{b}_q$ with Hermitian-conjugated estimates. -/
def bVecWCorr (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) (q : Fin Q) :
    Fin M ⊕ Fin N → ℂ :=
  statBVecCorr (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q)
/-- Definitional formula for `bVecWCorr`. -/
theorem bVecWCorr_def (εg εh : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ)
    (q : Fin Q) : bVecWCorr ch nc pt εg εh W v q = statBVecCorr (jwMat ch.G v W pt.γe nc.σISq) W
      (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q) := rfl

/-- Transmit-side BTI scalar term $b_q$. -/
def bScalW (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) (q : Fin Q) : ℝ :=
  statBScal (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q)
/-- Definitional formula for `bScalW`. -/
theorem bScalW_def (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) (q : Fin Q) :
    bScalW ch nc pt W v q = statBScal (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q)
      (ch.hEveHat q) pt.γe (nc.σeSq q) := rfl

/-- First transmit-side BTI deterministic linear constraint across $q \in \mathcal{Q}$. -/
def ConstraintC2Bw1 (εg εh ρ e f : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, 0 ≤ (bMatW ch nc pt εg εh W v q).trace.re -
    √(2 * Real.log (1 / ρ q)) * e q + Real.log (ρ q) * f q + bScalW ch nc pt W v q
/-- Definitional characterization of `ConstraintC2Bw1`. -/
theorem constraintC2Bw1_def (εg εh ρ e f : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) : ConstraintC2Bw1 ch nc pt εg εh ρ e f W v ↔ ∀ q,
      0 ≤ (bMatW ch nc pt εg εh W v q).trace.re - √(2 * Real.log (1 / ρ q)) * e q +
        Real.log (ρ q) * f q + bScalW ch nc pt W v q := Iff.rfl

/-- Second transmit-side BTI second-order-cone constraint in Frobenius-norm form. -/
def ConstraintC2Bw2 (εg εh e : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, √(∑ i, ∑ j, ‖bMatW ch nc pt εg εh W v q i j‖ ^ 2 +
    2 * ‖WithLp.toLp 2 (bVecWCorr ch nc pt εg εh W v q)‖ ^ 2) ≤ e q
/-- Definitional characterization of `ConstraintC2Bw2`. -/
theorem constraintC2Bw2_def (εg εh e : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) : ConstraintC2Bw2 ch nc pt εg εh e W v ↔ ∀ q,
      √(∑ i, ∑ j, ‖bMatW ch nc pt εg εh W v q i j‖ ^ 2 +
        2 * ‖WithLp.toLp 2 (bVecWCorr ch nc pt εg εh W v q)‖ ^ 2) ≤ e q := Iff.rfl

/-- Simplified transmit-side BTI second-order-cone constraint in stacked $\ell_2$-norm form. -/
def ConstraintC2Bw2New (εg εh e : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, ‖WithLp.toLp 2 (statSocVec (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q)
    (ch.hEveHat q) (εg q) (εh q))‖ ≤ e q
/-- Definitional characterization of `ConstraintC2Bw2New`. -/
theorem constraintC2Bw2New_def (εg εh e : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) : ConstraintC2Bw2New ch nc pt εg εh e W v ↔ ∀ q, ‖WithLp.toLp 2 (statSocVec
      (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q))‖ ≤ e q :=
  Iff.rfl

/-- Equivalence between `ConstraintC2Bw2` and `ConstraintC2Bw2New`. -/
theorem constraintC2Bw2_iff_new (εg εh e : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) :
    ConstraintC2Bw2 ch nc pt εg εh e W v ↔ ConstraintC2Bw2New ch nc pt εg εh e W v := by
  rw [constraintC2Bw2_def, constraintC2Bw2New_def]
  exact forall_congr' fun q ↦ by rw [bMatW_def, bVecWCorr_def, ← norm_statSocVec_eq_sqrt]

/-- Third transmit-side BTI LMI constraint $f_q \bm{I}_{M+N} + \bm{B}_q \succeq \bm{0}$ and
$f_q \ge 0$. -/
def ConstraintC2Bw3 (εg εh f : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, (f q • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
    bMatW ch nc pt εg εh W v q).PosSemidef ∧ 0 ≤ f q
/-- Definitional characterization of `ConstraintC2Bw3`. -/
theorem constraintC2Bw3_def (εg εh f : Fin Q → ℝ) (W : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin M → ℂ) : ConstraintC2Bw3 ch nc pt εg εh f W v ↔ ∀ q,
      (f q • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
        bMatW ch nc pt εg εh W v q).PosSemidef ∧ 0 ≤ f q := Iff.rfl

end TransmitBtiDefs

/-- Safety theorem for transmit beamforming under statistical CSI for any Hermitian `W`. -/
theorem activeBeamStat_safe_of_C2Bw {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ e f : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    (W : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ)
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hW : W.IsHermitian) (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1)
    (hc1 : ConstraintC2Bw1 ch nc pt εg εh ρ e f W v)
    (hc2 : ConstraintC2Bw2New ch nc pt εg εh e W v)
    (hc3 : ConstraintC2Bw3 ch nc pt εg εh f W v) :
    inequawProb P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
      (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) W v :=
  ⟨hasStatisticalCsiLaw_isoErr εh εg iVec hi, fun q ↦
    statBti_socVec_implies_outage (hi q) (jwMat_isHermitian ch.G v hW pt.γe nc.σISq) hW
      (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q) pt.γe (nc.σeSq q) (ρ q) (e q) (f q)
      (hρ q).1 (hρ q).2 (hc1 q) (hc2 q) (hc3 q)⟩

/-- Specialization of `activeBeamStat_safe_of_C2Bw` to rank-one `W = outerProd w`. -/
theorem constraintC20_of_C2Bw {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ e f : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (w : Fin N → ℂ)
    (v : Fin M → ℂ)
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1) (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hc1 : ConstraintC2Bw1 ch nc pt εg εh ρ e f (outerProd w) v)
    (hc2 : ConstraintC2Bw2New ch nc pt εg εh e (outerProd w) v)
    (hc3 : ConstraintC2Bw3 ch nc pt εg εh f (outerProd w) v) :
    ConstraintC20 P ch nc pt ρ (isoErrH εh iVec) (isoErrG εg iVec) w v :=
  (constraintC20_iff_inequaw_outerProd ch nc pt ρ (isoErrH εh iVec) (isoErrG εg iVec) w v
    (hasStatisticalCsiLaw_isoErr εh εg iVec hi) hσe hσI).mpr
    (activeBeamStat_safe_of_C2Bw ch nc pt εg εh ρ e f iVec (outerProd w) v hi
      (outerProd_isHermitian w) hρ hc1 hc2 hc3)

/-- Non-degenerate counterexample (`N = 2, M = 2, K = 1, Q = 1`) with non-real channel estimates
showing that `bVecWPaper` differs from `bVecWCorr` in vector value, Euclidean norm, and linear
BTI cross-term. -/
theorem exists_bVecWPaper_ne_bVecWCorr :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh : Fin 1 → ℝ) (w v : Fin 2 → ℂ) (z : Fin 2 ⊕ Fin 2 → ℂ),
      0 < εg 0 ∧ 0 < εh 0 ∧ (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧
        0 < nc.σeSq 0 ∧ 0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧
        1 < pt.η ∧ 0 < pt.L ∧ w ≠ 0 ∧ v ≠ 0 ∧
        bVecWPaper ch nc pt εg εh (outerProd w) v 0 ≠ bVecWCorr ch nc pt εg εh (outerProd w) v 0 ∧
        ‖WithLp.toLp 2 (bVecWPaper ch nc pt εg εh (outerProd w) v 0)‖ ≠
          ‖WithLp.toLp 2 (bVecWCorr ch nc pt εg εh (outerProd w) v 0)‖ ∧
        (star (bVecWPaper ch nc pt εg εh (outerProd w) v 0) ⬝ᵥ z).re ≠
          (star (bVecWCorr ch nc pt εg εh (outerProd w) v 0) ⬝ᵥ z).re := by
  let w : Fin 2 → ℂ := ![1, Complex.I]; let v : Fin 2 → ℂ := ![1, 0]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ v, hSU := v, hEveHat := fun _ ↦ w,
      gPU := fun _ ↦ v, gSU := v, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 1, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let εg : Fin 1 → ℝ := fun _ ↦ 1; let εh : Fin 1 → ℝ := fun _ ↦ 1
  let z : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim 0 v
  have hw0 : w ≠ 0 := by intro h; have := congrFun h 0; norm_num [w] at this
  have hv0 : v ≠ 0 := by intro h; have := congrFun h 0; norm_num [v] at this
  have hpaper0 : bVecWPaper ch nc pt εg εh (outerProd w) v 0 = 0 := by
    ext (i | i)
    · simp [bVecWPaper_def, ch, Matrix.zero_vecMul]
    · fin_cases i <;> simp [bVecWPaper_def, ch, εh, w, outerProd_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
  have hcorr_inr0 : bVecWCorr ch nc pt εg εh (outerProd w) v 0 (Sum.inr 0) = -2 := by
    simp [bVecWCorr_def, ch, εh, w, outerProd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hne : bVecWPaper ch nc pt εg εh (outerProd w) v 0 ≠
      bVecWCorr ch nc pt εg εh (outerProd w) v 0 := by
    intro heq; have h := congrFun heq (Sum.inr 0); rw [hpaper0, hcorr_inr0] at h; norm_num at h
  have hnorm_ne : ‖WithLp.toLp 2 (bVecWPaper ch nc pt εg εh (outerProd w) v 0)‖ ≠
      ‖WithLp.toLp 2 (bVecWCorr ch nc pt εg εh (outerProd w) v 0)‖ := by
    rw [hpaper0, WithLp.toLp_zero, norm_zero]; intro hnorm
    exact hne (hpaper0.trans (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm.symm)).symm)
  have hdot_ne : (star (bVecWPaper ch nc pt εg εh (outerProd w) v 0) ⬝ᵥ z).re ≠
      (star (bVecWCorr ch nc pt εg εh (outerProd w) v 0) ⬝ᵥ z).re := by
    rw [hpaper0, star_zero, zero_dotProduct, Complex.zero_re, dotProduct, Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, Fin.sum_univ_two, v, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, add_zero,
      Pi.star_apply, hcorr_inr0]
    norm_num
  exact ⟨ch, nc, pt, εg, εh, w, v, z, zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num [pt],
    by decide, hw0, hv0, hne, hnorm_ne, hdot_ne⟩

/-! ### 2. Problem `P8` and Semidefinite Relaxation `P8Relaxed` -/

section ProblemP8

variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds) (εg εh ρ : Fin Q → ℝ) (v : Fin M → ℂ)

/-- Feasibility predicate for the rank-constrained statistical-CSI transmit sub-problem `P8`. -/
def FeasibleP8 (W : Matrix (Fin N) (Fin N) ℂ) (e f : Fin Q → ℝ) : Prop :=
  ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
    ConstraintC10 W ∧ ConstraintC11 W ∧ ConstraintC2Bw1 ch nc pt εg εh ρ e f W v ∧
    ConstraintC2Bw3 ch nc pt εg εh f W v ∧ ConstraintC2Bw2New ch nc pt εg εh e W v
/-- Definitional characterization of `FeasibleP8`. -/
theorem feasibleP8_def (W : Matrix (Fin N) (Fin N) ℂ) (e f : Fin Q → ℝ) :
    FeasibleP8 ch nc pt εg εh ρ v W e f ↔
      ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
        ConstraintC10 W ∧ ConstraintC11 W ∧ ConstraintC2Bw1 ch nc pt εg εh ρ e f W v ∧
        ConstraintC2Bw3 ch nc pt εg εh f W v ∧ ConstraintC2Bw2New ch nc pt εg εh e W v := Iff.rfl

/-- Global optimality predicate for `P8`, minimizing `objectiveP2 ch v W`. -/
def IsOptimalP8 (WStar : Matrix (Fin N) (Fin N) ℂ) (eStar fStar : Fin Q → ℝ) : Prop :=
  FeasibleP8 ch nc pt εg εh ρ v WStar eStar fStar ∧
    ∀ W e f, FeasibleP8 ch nc pt εg εh ρ v W e f → objectiveP2 ch v WStar ≤ objectiveP2 ch v W
/-- Definitional characterization of `IsOptimalP8`. -/
theorem isOptimalP8_def (WStar : Matrix (Fin N) (Fin N) ℂ) (eStar fStar : Fin Q → ℝ) :
    IsOptimalP8 ch nc pt εg εh ρ v WStar eStar fStar ↔
      FeasibleP8 ch nc pt εg εh ρ v WStar eStar fStar ∧ ∀ W e f,
        FeasibleP8 ch nc pt εg εh ρ v W e f → objectiveP2 ch v WStar ≤ objectiveP2 ch v W :=
  Iff.rfl

/-- Feasibility predicate for the semidefinite relaxation `P8Relaxed` dropping `ConstraintC10`. -/
def FeasibleP8Relaxed (W : Matrix (Fin N) (Fin N) ℂ) (e f : Fin Q → ℝ) : Prop :=
  ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
    ConstraintC11 W ∧ ConstraintC2Bw1 ch nc pt εg εh ρ e f W v ∧
    ConstraintC2Bw3 ch nc pt εg εh f W v ∧ ConstraintC2Bw2New ch nc pt εg εh e W v
/-- Definitional characterization of `FeasibleP8Relaxed`. -/
theorem feasibleP8Relaxed_def (W : Matrix (Fin N) (Fin N) ℂ) (e f : Fin Q → ℝ) :
    FeasibleP8Relaxed ch nc pt εg εh ρ v W e f ↔
      ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
        ConstraintC11 W ∧ ConstraintC2Bw1 ch nc pt εg εh ρ e f W v ∧
        ConstraintC2Bw3 ch nc pt εg εh f W v ∧ ConstraintC2Bw2New ch nc pt εg εh e W v := Iff.rfl

/-- Global optimality predicate for `P8Relaxed`, minimizing `objectiveP2 ch v W`. -/
def IsOptimalP8Relaxed (WStar : Matrix (Fin N) (Fin N) ℂ) (eStar fStar : Fin Q → ℝ) : Prop :=
  FeasibleP8Relaxed ch nc pt εg εh ρ v WStar eStar fStar ∧
    ∀ W e f, FeasibleP8Relaxed ch nc pt εg εh ρ v W e f →
      objectiveP2 ch v WStar ≤ objectiveP2 ch v W
/-- Definitional characterization of `IsOptimalP8Relaxed`. -/
theorem isOptimalP8Relaxed_def (WStar : Matrix (Fin N) (Fin N) ℂ) (eStar fStar : Fin Q → ℝ) :
    IsOptimalP8Relaxed ch nc pt εg εh ρ v WStar eStar fStar ↔
      FeasibleP8Relaxed ch nc pt εg εh ρ v WStar eStar fStar ∧ ∀ W e f,
        FeasibleP8Relaxed ch nc pt εg εh ρ v W e f →
          objectiveP2 ch v WStar ≤ objectiveP2 ch v W := Iff.rfl

end ProblemP8

/-- Any `FeasibleP8` point `(W, e, f)` paired with a `ConstraintC5`-feasible reflection vector `v`
factors as `W = outerProd w` and satisfies `FeasibleP7` under isotropic CSCG CSI errors. -/
theorem feasibleP7_of_feasibleP8 {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ : Fin Q → ℝ) {v : Fin M → ℂ} {W : Matrix (Fin N) (Fin N) ℂ} {e f : Fin Q → ℝ}
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    (hP8 : FeasibleP8 ch nc pt εg εh ρ v W e f) (hC5 : ConstraintC5 pt.η v)
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) :
    ∃ w : Fin N → ℂ, W = outerProd w ∧
      FeasibleP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
        (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) w v := by
  obtain ⟨hC6, hC7, hC8, hC10, hC11, hc1, hc3, hc2⟩ := hP8
  obtain ⟨w, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hC11 hC10.le
  exact ⟨w, rfl, hasStatisticalCsiLaw_isoErr εh εg iVec hi,
    (constraintC6_outerProd_iff ch nc pt w v hσp hσI).mp hC6,
    constraintC20_of_C2Bw ch nc pt εg εh ρ e f iVec w v hi hρ hσe hσI hc1 hc2 hc3,
    (constraintC7_outerProd_iff ch nc pt w v hσs hσI).mp hC7,
    (constraintC8_outerProd_iff ch nc pt w v hσs hσI).mp hC8, hC5⟩

/-! ### 3. Rank-One Tightness under Nullity One and Multicast Counterexample -/

/-- Any `FeasibleP8Relaxed` matrix `W` is nonzero whenever `0 ≤ pt.γs`, `0 ≤ nc.σISq`, and
`0 < pt.γs * nc.σsSq`. -/
theorem p8Relaxed_ne_zero_of_pos_snr {N M K Q : ℕ} {ch : ChannelWeights N M K Q}
    {nc : NoiseVariances K Q} {pt : PowerThresholds} {εg εh ρ : Fin Q → ℝ} {v : Fin M → ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} {e f : Fin Q → ℝ}
    (hfeas : FeasibleP8Relaxed ch nc pt εg εh ρ v W e f)
    (hγs : 0 ≤ pt.γs) (hσI : 0 ≤ nc.σISq) (hpos : 0 < pt.γs * nc.σsSq) : W ≠ 0 := by
  intro hzero; have hC7 := hfeas.2.1
  rw [constraintC7_def, hzero, Matrix.hermTraceInner_zero_right,
    Matrix.hermTraceInner_zero_right, add_zero, kappaTerm_def] at hC7
  linarith [mul_nonneg hγs (mul_nonneg hσI (l2NormSq_nonneg (star ch.gSU ᵥ* reflectionDiag v)))]

private lemma rank_le_finrank_ker_of_hermTraceInner_eq_zero {N : ℕ}
    {Ω W : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ω.PosSemidef) (hW : W.PosSemidef)
    (hcomp : Matrix.hermTraceInner Ω W = 0) :
    W.rank ≤ Module.finrank ℂ (LinearMap.ker Ω.mulVecLin) := by
  have hmul := (hΩ.hermTraceInner_eq_zero_iff_mul_eq_zero hW).mp hcomp
  have hle : LinearMap.range W.mulVecLin ≤ LinearMap.ker Ω.mulVecLin := by
    rintro _ ⟨x, rfl⟩; change Ω *ᵥ (W *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  rw [Matrix.rank]; exact Submodule.finrank_mono hle

/-- If `(WStar, eStar, fStar)` is globally optimal for `P8Relaxed` with `0 < pt.γs * nc.σsSq` and
admits a positive semidefinite complementary-slackness matrix `Ω` with `hermTraceInner Ω WStar = 0`
and one-dimensional kernel, then `WStar` has rank one, factors as `outerProd w` for `w ≠ 0`, and is
globally optimal for `P8`. -/
theorem p8Relaxed_rank_one_of_nullity_one {N M K Q : ℕ} {ch : ChannelWeights N M K Q}
    {nc : NoiseVariances K Q} {pt : PowerThresholds} {εg εh ρ : Fin Q → ℝ} {v : Fin M → ℂ}
    {WStar : Matrix (Fin N) (Fin N) ℂ} {eStar fStar : Fin Q → ℝ}
    {Ω : Matrix (Fin N) (Fin N) ℂ}
    (hopt : IsOptimalP8Relaxed ch nc pt εg εh ρ v WStar eStar fStar)
    (hγs : 0 ≤ pt.γs) (hσI : 0 ≤ nc.σISq) (hpos : 0 < pt.γs * nc.σsSq)
    (hΩ : Ω.PosSemidef) (hcomp : Matrix.hermTraceInner Ω WStar = 0)
    (hnull : Module.finrank ℂ (LinearMap.ker Ω.mulVecLin) = 1) :
    WStar.rank = 1 ∧ (∃ w : Fin N → ℂ, w ≠ 0 ∧ WStar = outerProd w) ∧
      IsOptimalP8 ch nc pt εg εh ρ v WStar eStar fStar := by
  have hWne := p8Relaxed_ne_zero_of_pos_snr hopt.1 hγs hσI hpos
  obtain ⟨hC6, hC7, hC8, hC11, hc1, hc3, hc2⟩ := hopt.1
  have hle : WStar.rank ≤ 1 :=
    (rank_le_finrank_ker_of_hermTraceInner_eq_zero hΩ hC11 hcomp).trans_eq hnull
  have hge : 1 ≤ WStar.rank := by
    by_contra hlt
    have hr0 : WStar.rank = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hbot : LinearMap.range WStar.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hWne; ext i j
    have hmem : WStar.mulVecLin (Pi.single j 1) ∈ LinearMap.range WStar.mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single_one] using congrFun hmem i
  have hrank : WStar.rank = 1 := le_antisymm hle hge
  obtain ⟨w, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hC11 hle
  have hwne : w ≠ 0 := by intro hw; apply hWne; subst hw; ext i j; simp [outerProd_apply]
  refine ⟨hrank, ⟨w, hwne, rfl⟩, ⟨hC6, hC7, hC8, hrank, hC11, hc1, hc3, hc2⟩,
    fun W e f hP8 ↦ hopt.2 W e f ?_⟩
  obtain ⟨h6, h7, h8, _, h11, h21, h23, h22⟩ := hP8
  exact ⟨h6, h7, h8, h11, h21, h23, h22⟩

private lemma abs_re_dotProduct_mulVec_le_frob {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    |(star z ⬝ᵥ (A *ᵥ z)).re| ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ i, ‖z i‖ ^ 2 := by
  have hre : |(star z ⬝ᵥ (A *ᵥ z)).re| ≤ ∑ i, ∑ j, ‖A i j‖ * ‖z i‖ * ‖z j‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_; rw [dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_star, Matrix.mulVec, dotProduct]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]; exact le_of_eq (by ring)
  have hcs : (∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖z i‖ * ‖z j‖) ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ‖z i‖ ^ 2) ^ 2 := by
    have hsum_eq : ∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖z i‖ * ‖z j‖ =
        ∑ p : ι × ι, ‖A p.1 p.2‖ * (‖z p.1‖ * ‖z p.2‖) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hz_eq : (∑ i : ι, ‖z i‖ ^ 2) ^ 2 = ∑ p : ι × ι, (‖z p.1‖ * ‖z p.2‖) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hA_eq : ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 = ∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
    rw [hsum_eq, hz_eq, hA_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : ι × ι ↦ ‖A p.1 p.2‖) (fun p : ι × ι ↦ ‖z p.1‖ * ‖z p.2‖)
  refine hre.trans ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by positivity) (by positivity)).mp ?_)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hcs

private lemma posSemidef_smul_one_add_of_frob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {f : ℝ} (hf : 0 ≤ f)
    (hfrob : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ f ^ 2) : (f • (1 : Matrix ι ι ℂ) + B).PosSemidef := by
  have h1 : (f • (1 : Matrix ι ι ℂ)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.conjTranspose_apply, eq_comm]
  have hsum_herm : (f • (1 : Matrix ι ι ℂ) + B).IsHermitian := h1.add hB
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsum_herm fun z ↦
    RCLike.nonneg_iff.mpr ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hsum_herm.star_dotProduct_mulVec_comm z z)⟩
  change 0 ≤ (star z ⬝ᵥ ((f • (1 : Matrix ι ι ℂ) + B) *ᵥ z)).re
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have h1z : (star z ⬝ᵥ z).re = ∑ i : ι, ‖z i‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
  have hle : |(star z ⬝ᵥ (B *ᵥ z)).re| ≤ f * ∑ i, ‖z i‖ ^ 2 :=
    (abs_re_dotProduct_mulVec_le_frob B z).trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_iff).mpr ⟨hf, hfrob⟩) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [h1z]; linarith [(neg_abs_le (star z ⬝ᵥ (B *ᵥ z)).re).trans' (neg_le_neg hle)]

private lemma hermTraceInner_hMat_eq_re_quad {N : ℕ} (h : Fin N → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hermTraceInner (hMat h) W = (star h ⬝ᵥ (W *ᵥ h)).re := by
  rw [hMat_def, Matrix.hermTraceInner_comm, Matrix.hermTraceInner_def, re_trace_mul_outerProd]

private lemma eq_one_of_quad_bounds {W : Matrix (Fin 2) (Fin 2) ℂ} (hH : W.IsHermitian)
    (h0 : 1 ≤ (star ![1, 0] ⬝ᵥ (W *ᵥ ![1, 0])).re)
    (h1 : 1 ≤ (star ![0, 1] ⬝ᵥ (W *ᵥ ![0, 1])).re)
    (h2 : 2 ≤ (star ![1, 1] ⬝ᵥ (W *ᵥ ![1, 1])).re)
    (h3 : 2 ≤ (star ![1, -1] ⬝ᵥ (W *ᵥ ![1, -1])).re)
    (h4 : 2 ≤ (star ![1, Complex.I] ⬝ᵥ (W *ᵥ ![1, Complex.I])).re)
    (h5 : 2 ≤ (star ![1, -Complex.I] ⬝ᵥ (W *ᵥ ![1, -Complex.I])).re)
    (hobj : 2 * (W 0 0).re + (W 1 1).re ≤ 3) : W = 1 := by
  have ha_ge : 1 ≤ (W 0 0).re := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hd_ge : 1 ≤ (W 1 1).re := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have h00_im : (W 0 0).im = 0 := by
    linarith [show -(W 0 0).im = (W 0 0).im from congrArg Complex.im (hH.apply 0 0)]
  have h11_im : (W 1 1).im = 0 := by
    linarith [show -(W 1 1).im = (W 1 1).im from congrArg Complex.im (hH.apply 1 1)]
  have hW00 : W 0 0 = 1 :=
    Complex.ext ((by linarith : (W 0 0).re = 1).trans Complex.one_re.symm)
      (h00_im.trans Complex.one_im.symm)
  have hW11 : W 1 1 = 1 :=
    Complex.ext ((by linarith : (W 1 1).re = 1).trans Complex.one_re.symm)
      (h11_im.trans Complex.one_im.symm)
  let x : ℂ := W 0 1; have hW01_eq : W 0 1 = x := rfl
  have hW10 : W 1 0 = star x := (hH.apply 1 0).symm
  have hquad_re (b : ℂ) : (star ![1, b] ⬝ᵥ (W *ᵥ ![1, b])).re =
      1 + (b.re ^ 2 + b.im ^ 2) + 2 * (x.re * b.re - x.im * b.im) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, hW00, hW11, hW10, hW01_eq, one_mul, mul_one,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.one_re, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hquad_re] at h2 h3 h4 h5
  simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at h2 h3 h4 h5
  have hx0 : x = 0 := Complex.ext ((by linarith : x.re = 0).trans Complex.zero_re.symm)
    ((by linarith : x.im = 0).trans Complex.zero_im.symm)
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact hW00
  · exact hW01_eq.trans hx0
  · rw [hW10, hx0, star_zero]; rfl
  · exact hW11

/-- Non-degenerate multicast system (`N = 2, M = 2, K = 6, Q = 1`, all noise variances, SNR
thresholds, active amplification `1 < η`, and CSI error deviations strictly positive) where
`FeasibleP8` is nonempty, `WStar = 1` (with explicit `eStar, fStar`) is globally optimal for
`P8Relaxed`, and every optimal solution `(W, e, f)` of `P8Relaxed` satisfies `W = 1`, `W.rank = 2`,
and `¬ ConstraintC10 W`. -/
theorem exists_p8Relaxed_unique_optimal_rank_two :
    ∃ (ch : ChannelWeights 2 2 6 1) (nc : NoiseVariances 6 1) (pt : PowerThresholds)
      (εg εh ρ : Fin 1 → ℝ) (v : Fin 2 → ℂ) (eStar fStar : Fin 1 → ℝ),
      0 < εg 0 ∧ 0 < εh 0 ∧ 0 < ρ 0 ∧ ρ 0 < 1 ∧
        (∀ k : Fin 6, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        v ≠ 0 ∧ ConstraintC5 pt.η v ∧
        (∃ W₁ e₁ f₁, FeasibleP8 ch nc pt εg εh ρ v W₁ e₁ f₁) ∧
        IsOptimalP8Relaxed ch nc pt εg εh ρ v 1 eStar fStar ∧
        ∀ W e f, IsOptimalP8Relaxed ch nc pt εg εh ρ v W e f →
          W = 1 ∧ W.rank = 2 ∧ ¬ ConstraintC10 W := by
  let v : Fin 2 → ℂ := ![1, 0]
  let hPU : Fin 6 → Fin 2 → ℂ :=
    ![![1, 0], ![0, 1], ![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I]]
  let ch : ChannelWeights 2 2 6 1 :=
    { G := Matrix.diagonal ![1, 0], hPU := hPU, hSU := v, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ 0, gSU := v, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 6 1 :=
    { σpSq := ![1, 1, 2, 2, 2, 2], σsSq := 1, σeSq := fun _ ↦ 1000, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 2, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let εg : Fin 1 → ℝ := fun _ ↦ 1 / 4; let εh : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let ρ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let eStar : Fin 1 → ℝ := fun _ ↦ 2; let fStar : Fin 1 → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := by intro h; have := congrFun h 0; norm_num [v] at this
  have hC5 : ConstraintC5 pt.η v := by
    rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [v, pt]
  have hgMat_pu (k : Fin 6) : gMat (ch.gPU k) ch.G v = 0 := by
    ext i j; simp [gMat_def, ch, outerProd_apply]
  have hkap_pu (k : Fin 6) : kappaTerm (ch.gPU k) v (nc.σpSq k) nc.σISq = nc.σpSq k := by
    simp [kappaTerm_def, ch, Matrix.zero_vecMul]
  have hgMat_su : gMat ch.gSU ch.G v = hMat v := by
    have hv_eq : ch.Gᴴ *ᵥ ((reflectionDiag v)ᴴ *ᵥ ch.gSU) = v := by
      ext i; fin_cases i <;>
        simp [ch, v, reflectionDiag_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [gMat_def, hMat_def, hv_eq]
  have hkap_su : kappaTerm ch.gSU v nc.σsSq nc.σISq = 2 := by
    rw [kappaTerm_eq]; simp [ch, v, nc, Fin.sum_univ_two]; norm_num
  have hups : upsilonMat ch.G v = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upsilonMat_def, ch, v, reflectionDiag_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hobj_eq (W : Matrix (Fin 2) (Fin 2) ℂ) :
      objectiveP2 ch v W = 2 * (W 0 0).re + (W 1 1).re := by
    rw [objectiveP2_def, hups, Matrix.hermTraceInner_def]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.zero_re]
    ring
  have hbti_helper {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.IsHermitian) {e₀ f₀ : ℝ}
      (hf0 : 0 ≤ f₀) (hf_le : f₀ ≤ e₀) (he_le : e₀ ≤ 2)
      (hsoc : ‖WithLp.toLp 2 (statSocVec (jwMat ch.G v W pt.γe nc.σISq) W 0 0 (1 / 4) (1 / 4))‖ ≤
        f₀)
      (htr : -10 ≤ (bMatW ch nc pt εg εh W v 0).trace.re) :
      ConstraintC2Bw1 ch nc pt εg εh ρ (fun _ ↦ e₀) (fun _ ↦ f₀) W v ∧
        ConstraintC2Bw3 ch nc pt εg εh (fun _ ↦ f₀) W v ∧
        ConstraintC2Bw2New ch nc pt εg εh (fun _ ↦ e₀) W v := by
    have hscal : bScalW ch nc pt W v 0 = 1000 := by simp [bScalW_def, statBScal_def, ch, pt, nc]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq2 : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [hscal]; dsimp only [ρ]
      rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
      nlinarith [Real.sqrt_nonneg (2 * Real.log 2), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      refine ⟨posSemidef_smul_one_add_of_frob_le (bMatW_isHermitian ch nc pt εg εh hW v 0)
        hf0 ?_, hf0⟩
      have hsub : ∑ i, ∑ j, ‖bMatW ch nc pt εg εh W v 0 i j‖ ^ 2 ≤
          ‖WithLp.toLp 2 (statSocVec (jwMat ch.G v W pt.γe nc.σISq) W 0 0 (1 / 4) (1 / 4))‖ ^ 2 :=
        by rw [bMatW_def, norm_statSocVec_eq_sqrt, Real.sq_sqrt (by positivity)]
           exact le_add_of_nonneg_right (by positivity)
      exact hsub.trans (pow_le_pow_left₀ (norm_nonneg _) hsoc 2)
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      have hsoc' : ‖WithLp.toLp 2 (statSocVec (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat 0)
          (ch.hEveHat 0) (εg 0) (εh 0))‖ ≤ f₀ := by simpa [ch, εg, εh] using hsoc
      exact hsoc'.trans hf_le
  have hfeas1 : FeasibleP8Relaxed ch nc pt εg εh ρ v 1 eStar fStar := by
    have hjw1 : jwMat ch.G v 1 pt.γe nc.σISq = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [jwMat_def, ch, v, pt, nc, reflectionDiag_def]
    have hbti1 := hbti_helper Matrix.isHermitian_one (e₀ := 2) (f₀ := 1)
      zero_le_one one_le_two le_rfl (by
        rw [hjw1, norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr]
        refine (Real.sqrt_le_iff).mpr ⟨zero_le_one, ?_⟩
        simp [Fin.sum_univ_two, Matrix.one_apply]; norm_num) (by
        rw [bMatW_def, hjw1, statBMat_trace_re]; simp [Matrix.trace, εg, εh]; norm_num)
    refine ⟨fun k ↦ ?_, ?_, ?_, Matrix.PosSemidef.one, hbti1.1, hbti1.2.1, hbti1.2.2⟩
    · rw [hgMat_pu, hkap_pu, Matrix.hermTraceInner_zero_left, add_zero,
        hermTraceInner_hMat_eq_re_quad]
      fin_cases k <;>
        simp [ch, hPU, nc, pt, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rw [constraintC7_def, hgMat_su, hkap_su, hermTraceInner_hMat_eq_re_quad]
      simp [ch, v, pt, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · rw [constraintC8_def, hgMat_su, hkap_su, hermTraceInner_hMat_eq_re_quad]
      simp [v, pt, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hP8_nonempty : ∃ W₁ e₁ f₁, FeasibleP8 ch nc pt εg εh ρ v W₁ e₁ f₁ := by
    let w₁ : Fin 2 → ℂ := ![3, 2 + Complex.I]
    have hw₁_ne : w₁ ≠ 0 := by intro h; have := congrFun h 0; norm_num [w₁] at this
    have hjw_w₁ : jwMat ch.G v (outerProd w₁) pt.γe nc.σISq = Matrix.diagonal ![8, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [jwMat_def, ch, v, w₁, pt, nc, reflectionDiag_def, outerProd_apply, Matrix.mul_apply,
          Fin.sum_univ_two, map_ofNat]; norm_num
    have hw₁_frob : ∑ i : Fin 2, ∑ j : Fin 2, ‖outerProd w₁ i j‖ ^ 2 = 196 := by
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [Fin.sum_univ_two, outerProd_apply, norm_mul, norm_star, mul_pow, w₁,
        Matrix.cons_val_zero, Matrix.cons_val_one, hn]
      norm_num
    have hbti_w₁ := hbti_helper (outerProd_isHermitian w₁) (e₀ := 2) (f₀ := 2)
      zero_le_two le_rfl le_rfl (by
        rw [hjw_w₁, norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr,
          hw₁_frob, Matrix.mulVec_zero, Matrix.mulVec_zero, l2NormSq_zero]
        refine (Real.sqrt_le_iff).mpr ⟨zero_le_two, ?_⟩
        simp [Fin.sum_univ_two]; norm_num) (by
        rw [bMatW_def, hjw_w₁, statBMat_trace_re, re_trace_outerProd, l2NormSq_eq_sum]
        have hn : ‖(2 : ℂ) + Complex.I‖ ^ 2 = 5 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
        simp [Fin.sum_univ_two, Matrix.trace, w₁, εg, εh, hn]; norm_num)
    refine ⟨outerProd w₁, fun _ ↦ 2, fun _ ↦ 2, fun k ↦ ?_, ?_, ?_,
      outerProd_rank_eq_one hw₁_ne, outerProd_posSemidef w₁, hbti_w₁.1, hbti_w₁.2.1, hbti_w₁.2.2⟩
    · rw [hgMat_pu, hkap_pu, Matrix.hermTraceInner_zero_left, add_zero,
        hermTraceInner_hMat_outerProd]
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      fin_cases k <;>
        simp [ch, hPU, w₁, nc, pt, dotProduct, Fin.sum_univ_two, hn] <;> norm_num
    · rw [constraintC7_def, hgMat_su, hkap_su, hermTraceInner_hMat_outerProd]
      simp [ch, v, w₁, pt, dotProduct, Fin.sum_univ_two]; norm_num
    · rw [constraintC8_def, hgMat_su, hkap_su, hermTraceInner_hMat_outerProd]
      simp [v, w₁, pt, dotProduct, Fin.sum_univ_two]; norm_num
  have hlower : ∀ W e f, FeasibleP8Relaxed ch nc pt εg εh ρ v W e f → 3 ≤ objectiveP2 ch v W := by
    intro W e f hfeas; have h0 := hfeas.1 0; have h1 := hfeas.1 1
    rw [hgMat_pu, hkap_pu, Matrix.hermTraceInner_zero_left, add_zero,
      hermTraceInner_hMat_eq_re_quad] at h0 h1
    have ha : 1 ≤ (W 0 0).re := by
      simpa [ch, hPU, nc, pt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hd : 1 ≤ (W 1 1).re := by
      simpa [ch, hPU, nc, pt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    rw [hobj_eq]; linarith
  have hopt1 : IsOptimalP8Relaxed ch nc pt εg εh ρ v 1 eStar fStar :=
    ⟨hfeas1, fun W e f hfeas ↦ (by rw [hobj_eq]; norm_num : objectiveP2 ch v 1 = 3).trans_le
      (hlower W e f hfeas)⟩
  refine ⟨ch, nc, pt, εg, εh, ρ, v, eStar, fStar, by norm_num [εg], by norm_num [εh],
    by norm_num [ρ], by norm_num [ρ], fun k ↦ by fin_cases k <;> norm_num [nc],
    zero_lt_one, fun _ ↦ by norm_num [nc], zero_lt_one, zero_lt_one, by norm_num [pt],
    zero_lt_one, by norm_num [pt], hv_ne, hC5, hP8_nonempty, hopt1, fun W e f hoptW ↦ ?_⟩
  have hle3 : 2 * (W 0 0).re + (W 1 1).re ≤ 3 := by
    have h := hoptW.2 1 eStar fStar hfeas1; rw [hobj_eq, hobj_eq] at h; norm_num at h; exact h
  have hk (k : Fin 6) : pt.γs * nc.σpSq k ≤ (star (hPU k) ⬝ᵥ (W *ᵥ hPU k)).re := by
    have hk0 := hoptW.1.1 k
    rwa [hgMat_pu, hkap_pu, Matrix.hermTraceInner_zero_left, add_zero,
      hermTraceInner_hMat_eq_re_quad] at hk0
  have hW_eq1 : W = 1 := eq_one_of_quad_bounds hoptW.1.2.2.2.1.isHermitian
    (by simpa [pt, nc, hPU] using hk 0) (by simpa [pt, nc, hPU] using hk 1)
    (by simpa [pt, nc, hPU] using hk 2) (by simpa [pt, nc, hPU] using hk 3)
    (by simpa [pt, nc, hPU] using hk 4) (by simpa [pt, nc, hPU] using hk 5) hle3
  have hrank2 : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by simp [Matrix.rank_one]
  subst hW_eq1; exact ⟨rfl, hrank2, by rw [constraintC10_def, hrank2]; norm_num⟩

end Papers.arxiv_2304_02398
