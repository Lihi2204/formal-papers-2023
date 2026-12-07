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

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Papers.arxiv_2304_02398.Defs

/-!
# CSI Uncertainty Models, Problems P1 & P7, and Shared SDR Lifted Matrices

Formalization of Section 2.3 (bounded and statistical CSI uncertainty models), Problem **P1**
(Section 3 intro), Problem **P7** (Section 4 intro), and shared semidefinite-relaxation (SDR)
lifted matrices and algebraic trace/quadratic bridges (Sections 3.1–3.2) from Bin Lyu, Chao Zhou,
Shimin Gong, Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS
Enabled Symbiotic Radio Multicast Communications*, `arXiv:2304.02398v2` (`FINAL_VERSION.tex`),
under standard Lean axioms.

## Main declarations

- **CSI uncertainty and optimization problems**: `BoundedCsiBall`, `ConstraintC1`,
  `ConstraintC2`, `ConstraintC3`, `ConstraintC4`, `ConstraintC5`, `FeasibleP1`, `IsOptimalP1`,
  `HasStatisticalCsiLaw`, `ConstraintC20`, `FeasibleP7`, `IsOptimalP7`.
- **SDR lifted matrices and bridge identities**: `hMat`, `gMat`, `kappaTerm`, `upsilonMat`,
  `jwMat`, `gTildeMat`, `upsilonBarMat`, `kappaTildePaper`, `kappaTildeCorr`, `jvPaper`, `jvCorr`,
  and exact trace/quadratic bridge identities.
- **Non-vacuity and erratum witnesses**: `exists_feasibleP1_nontrivial`,
  `exists_kappaTildePaper_ne_kappaTildeCorr`.

## Source correspondence

- Section 2.3 (`FINAL_VERSION.tex` lines 229–263): `BoundedCsiBall` `(11)–(12)`,
  `HasStatisticalCsiLaw` `(13)`.
- Section 3 intro (`FINAL_VERSION.tex` lines 267–286): `ConstraintC1`–`ConstraintC5`,
  `FeasibleP1`, `IsOptimalP1`.
- Sections 3.1–3.2 (`FINAL_VERSION.tex` lines 315–390, 412–439): SDR lifted matrices and trace
  reductions.
- Section 4 intro (`FINAL_VERSION.tex` lines 522–537): `ConstraintC20` `(19)`, `FeasibleP7`,
  `IsOptimalP7`.

## Formalization Notes

- In Section 3.2 (`FINAL_VERSION.tex` lines 418 and 423), the reflection-beamforming lifting
  formulas define $\tilde{\kappa}_{p,k} = \sigma_I^2 \bm{g}_{p,k}^H \bm{V} \bm{g}_{p,k}$,
  $\tilde{\kappa}_s = \sigma_I^2 \bm{g}_s^H \bm{V} \bm{g}_s$, and
  $\bm{J}_v = \mathrm{diag}(\bm{G}\bm{w}) \bm{V} \mathrm{diag}(\bm{G}\bm{w})^H -
  \sigma_I^2 \gamma_e \bm{V}$. For rank-one $\bm{V} = \bm{v}\bm{v}^H$, these yield
  $|\bm{g}^H \bm{v}|^2$ rather than $\|\bm{g}^H \mathrm{diag}(\bm{v})\|_2^2 =
  \bm{g}^H \mathrm{diag}(\mathrm{diag}(\bm{V})) \bm{g}$. Both `kappaTildePaper`/`jvPaper` and
  the corrected `kappaTildeCorr`/`jvCorr` are formalized below.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ComplexConjugate Matrix

namespace Papers.arxiv_2304_02398

/-! ### 1. CSI Uncertainty Models and Problems `P1` and `P7` -/

/-- Bounded CSI error ball $\|\Delta \bm{h}_{e,q}\|_2 \le \xi_{h,q}$ and
$\|\Delta \bm{g}_{e,q}\|_2 \le \xi_{g,q}$. -/
def BoundedCsiBall {N M : ℕ} (ξh ξg : ℝ) (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) : Prop :=
  ‖WithLp.toLp 2 Δh‖ ≤ ξh ∧ ‖WithLp.toLp 2 Δg‖ ≤ ξg

/-- Definitional equivalence for `BoundedCsiBall`. -/
theorem boundedCsiBall_def {N M : ℕ} (ξh ξg : ℝ) (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) :
    BoundedCsiBall ξh ξg Δh Δg ↔ ‖WithLp.toLp 2 Δh‖ ≤ ξh ∧ ‖WithLp.toLp 2 Δg‖ ≤ ξg := Iff.rfl

/-- Squared-norm equivalence for `BoundedCsiBall` when `0 ≤ ξh` and `0 ≤ ξg`. -/
theorem boundedCsiBall_iff_l2NormSq {N M : ℕ} {ξh ξg : ℝ} (hξh : 0 ≤ ξh) (hξg : 0 ≤ ξg)
    (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) :
    BoundedCsiBall ξh ξg Δh Δg ↔ l2NormSq Δh ≤ ξh ^ 2 ∧ l2NormSq Δg ≤ ξg ^ 2 := by
  rw [boundedCsiBall_def, l2NormSq_def, l2NormSq_def,
    sq_le_sq₀ (norm_nonneg (WithLp.toLp 2 Δh)) hξh,
    sq_le_sq₀ (norm_nonneg (WithLp.toLp 2 Δg)) hξg]

/-- Zero error belongs to `BoundedCsiBall` whenever radii are nonnegative. -/
theorem zero_mem_boundedCsiBall {N M : ℕ} {ξh ξg : ℝ} (hξh : 0 ≤ ξh) (hξg : 0 ≤ ξg) :
    BoundedCsiBall ξh ξg (0 : Fin N → ℂ) (0 : Fin M → ℂ) := by
  rw [boundedCsiBall_iff_l2NormSq hξh hξg, l2NormSq_zero, l2NormSq_zero]
  exact ⟨sq_nonneg _, sq_nonneg _⟩

/-- Combined squared-error ball relaxation implied by `BoundedCsiBall`. -/
theorem boundedCsiBall_sum_l2NormSq_le {N M : ℕ} {ξh ξg : ℝ} {Δh : Fin N → ℂ} {Δg : Fin M → ℂ}
    (h : BoundedCsiBall ξh ξg Δh Δg) : l2NormSq Δh + l2NormSq Δg ≤ ξh ^ 2 + ξg ^ 2 := by
  have hs := (boundedCsiBall_iff_l2NormSq
    ((norm_nonneg _).trans h.1) ((norm_nonneg _).trans h.2) Δh Δg).mp h
  exact add_le_add hs.1 hs.2

/-- Constraint `C1`: $\gamma_{p,k} \ge \gamma_s$ for all primary users $k \in \mathcal{K}$. -/
def ConstraintC1 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ k : Fin K, pt.γs ≤ puSnr ch nc (reflectionDiag v) w k

/-- Definitional equivalence for `ConstraintC1`. -/
theorem constraintC1_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC1 ch nc pt w v ↔ ∀ k : Fin K, pt.γs ≤ puSnr ch nc (reflectionDiag v) w k := Iff.rfl

/-- Constraint `C2`: worst-case eavesdropper SNR $\gamma_{e,q} \le \gamma_e$ over
`BoundedCsiBall` for all $q \in \mathcal{Q}$. -/
def ConstraintC2 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, ∀ Δh : Fin N → ℂ, ∀ Δg : Fin M → ℂ,
    BoundedCsiBall (ξh q) (ξg q) Δh Δg → eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe

/-- Definitional equivalence for `ConstraintC2`. -/
theorem constraintC2_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC2 ch nc pt ξh ξg w v ↔ ∀ q Δh Δg,
      BoundedCsiBall (ξh q) (ξg q) Δh Δg → eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe :=
  Iff.rfl

/-- Constraint `C3`: $\gamma_s^{(s)} \ge \gamma_s$ at the secondary user. -/
def ConstraintC3 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  pt.γs ≤ suPrimarySnr ch nc (reflectionDiag v) w

/-- Definitional equivalence for `ConstraintC3`. -/
theorem constraintC3_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC3 ch nc pt w v ↔ pt.γs ≤ suPrimarySnr ch nc (reflectionDiag v) w := Iff.rfl

/-- Constraint `C4`: $\gamma_s^{(c)} \ge \gamma_c$ at the secondary user. -/
def ConstraintC4 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  pt.γc ≤ suSecondarySnr pt.L ch.gSU ch.G (reflectionDiag v) w nc.σsSq nc.σISq

/-- Definitional equivalence for `ConstraintC4`. -/
theorem constraintC4_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (w : Fin N → ℂ) (v : Fin M → ℂ) : ConstraintC4 ch nc pt w v ↔
    pt.γc ≤ suSecondarySnr pt.L ch.gSU ch.G (reflectionDiag v) w nc.σsSq nc.σISq := Iff.rfl

/-- Constraint `C5`: existence of RIS amplitudes `β` and phases `θ` satisfying
`IsRisAmplitudePhase η β θ` with `v = reflectionVector β θ`. -/
def ConstraintC5 {M : ℕ} (η : ℝ) (v : Fin M → ℂ) : Prop :=
  ∃ β θ : Fin M → ℝ, IsRisAmplitudePhase η β θ ∧ v = reflectionVector β θ

/-- Definitional equivalence for `ConstraintC5`. -/
theorem constraintC5_def {M : ℕ} (η : ℝ) (v : Fin M → ℂ) : ConstraintC5 η v ↔
    ∃ β θ : Fin M → ℝ, IsRisAmplitudePhase η β θ ∧ v = reflectionVector β θ := Iff.rfl

/-- Equivalence between `ConstraintC5 η v` and `risNormBound η v`. -/
theorem constraintC5_iff_risNormBound {M : ℕ} (η : ℝ) (v : Fin M → ℂ) :
    ConstraintC5 η v ↔ risNormBound η v :=
  (risNormBound_iff_exists_polar η v).symm

/-- Feasibility predicate for Problem **P1** (bounded CSI error model). -/
def FeasibleP1 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ConstraintC1 ch nc pt w v ∧ ConstraintC2 ch nc pt ξh ξg w v ∧
    ConstraintC3 ch nc pt w v ∧ ConstraintC4 ch nc pt w v ∧ ConstraintC5 pt.η v

/-- Definitional equivalence for `FeasibleP1`. -/
theorem feasibleP1_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    FeasibleP1 ch nc pt ξh ξg w v ↔
      ConstraintC1 ch nc pt w v ∧ ConstraintC2 ch nc pt ξh ξg w v ∧
        ConstraintC3 ch nc pt w v ∧ ConstraintC4 ch nc pt w v ∧ ConstraintC5 pt.η v := Iff.rfl

/-- Global optimality predicate for Problem **P1**. -/
def IsOptimalP1 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ)
    (wStar : Fin N → ℂ) (vStar : Fin M → ℂ) : Prop :=
  FeasibleP1 ch nc pt ξh ξg wStar vStar ∧
    ∀ w v, FeasibleP1 ch nc pt ξh ξg w v →
      totalPowerActive ch.G (reflectionDiag vStar) wStar nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC

/-- Definitional equivalence for `IsOptimalP1`. -/
theorem isOptimalP1_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (wStar : Fin N → ℂ) (vStar : Fin M → ℂ) :
    IsOptimalP1 ch nc pt ξh ξg wStar vStar ↔ FeasibleP1 ch nc pt ξh ξg wStar vStar ∧
      ∀ w v, FeasibleP1 ch nc pt ξh ξg w v →
        totalPowerActive ch.G (reflectionDiag vStar) wStar nc.σISq pt.PSW pt.PDC ≤
          totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC := Iff.rfl

/-- Statistical CSI error model: $\Delta\bm{h}_{e,q} \sim \mathcal{CN}(\bm{0}, \bm{\Sigma}_{h,q})$
and $\Delta\bm{g}_{e,q} \sim \mathcal{CN}(\bm{0}, \bm{\Sigma}_{g,q})$ with positive semidefinite
covariance matrices. -/
def HasStatisticalCsiLaw {N M Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ)) : Prop :=
  ∀ q : Fin Q, (SigmaH q).PosSemidef ∧ (SigmaG q).PosSemidef ∧
    HasLaw (Δh q) (TauCeti.Probability.properComplexGaussianMeasure 0 (SigmaH q)) P ∧
    HasLaw (Δg q) (TauCeti.Probability.properComplexGaussianMeasure 0 (SigmaG q)) P

/-- Definitional equivalence for `HasStatisticalCsiLaw`. -/
theorem hasStatisticalCsiLaw_def {N M Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ)) :
    HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ↔ ∀ q,
      (SigmaH q).PosSemidef ∧ (SigmaG q).PosSemidef ∧
        HasLaw (Δh q) (TauCeti.Probability.properComplexGaussianMeasure 0 (SigmaH q)) P ∧
        HasLaw (Δg q) (TauCeti.Probability.properComplexGaussianMeasure 0 (SigmaG q)) P := Iff.rfl

/-- Constraint `C20`: SNR outage probability constraint
$\mathrm{Pr}\{\gamma_{e,q} \le \gamma_e\} \ge 1 - \rho_q$ for all $q \in \mathcal{Q}$. -/
def ConstraintC20 {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q,
    1 - ρ q ≤ P.real {ω | eveSnr ch nc (reflectionDiag v) w q (Δh q ω) (Δg q ω) ≤ pt.γe}

/-- Definitional equivalence for `ConstraintC20`. -/
theorem constraintC20_def {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC20 P ch nc pt ρ Δh Δg w v ↔ ∀ q,
      1 - ρ q ≤ P.real {ω | eveSnr ch nc (reflectionDiag v) w q (Δh q ω) (Δg q ω) ≤ pt.γe} :=
  Iff.rfl

/-- Feasibility predicate for Problem **P7** (statistical CSI error model). -/
def FeasibleP7 {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ∧ ConstraintC1 ch nc pt w v ∧
    ConstraintC20 P ch nc pt ρ Δh Δg w v ∧ ConstraintC3 ch nc pt w v ∧
    ConstraintC4 ch nc pt w v ∧ ConstraintC5 pt.η v

/-- Definitional equivalence for `FeasibleP7`. -/
theorem feasibleP7_def {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) : FeasibleP7 P ch nc pt SigmaH SigmaG ρ Δh Δg w v ↔
    HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ∧ ConstraintC1 ch nc pt w v ∧
      ConstraintC20 P ch nc pt ρ Δh Δg w v ∧ ConstraintC3 ch nc pt w v ∧
      ConstraintC4 ch nc pt w v ∧ ConstraintC5 pt.η v := Iff.rfl

/-- Global optimality predicate for Problem **P7**. -/
def IsOptimalP7 {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (wStar : Fin N → ℂ) (vStar : Fin M → ℂ) : Prop :=
  FeasibleP7 P ch nc pt SigmaH SigmaG ρ Δh Δg wStar vStar ∧
    ∀ w v, FeasibleP7 P ch nc pt SigmaH SigmaG ρ Δh Δg w v →
      totalPowerActive ch.G (reflectionDiag vStar) wStar nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC

/-- Definitional equivalence for `IsOptimalP7`. -/
theorem isOptimalP7_def {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (wStar : Fin N → ℂ) (vStar : Fin M → ℂ) : IsOptimalP7 P ch nc pt SigmaH SigmaG ρ Δh Δg wStar
      vStar ↔ FeasibleP7 P ch nc pt SigmaH SigmaG ρ Δh Δg wStar vStar ∧
    ∀ w v, FeasibleP7 P ch nc pt SigmaH SigmaG ρ Δh Δg w v →
      totalPowerActive ch.G (reflectionDiag vStar) wStar nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC := Iff.rfl

/-! ### 2. Shared SDR Lifted Matrices and Algebraic Bridge Lemmas -/

private lemma norm_star_dotProduct_comm {n : ℕ} (a b : Fin n → ℂ) :
    ‖star a ⬝ᵥ b‖ = ‖star b ⬝ᵥ a‖ := by
  have hconj : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
  rw [← hconj, norm_star]

/-- Direct-link outer product matrix $\bm{H} = \bm{h} \bm{h}^H$. -/
def hMat {N : ℕ} (h : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := outerProd h

/-- Definitional formula for `hMat`. -/
theorem hMat_def {N : ℕ} (h : Fin N → ℂ) : hMat h = outerProd h := rfl

/-- `hMat h` is Hermitian. -/
theorem hMat_isHermitian {N : ℕ} (h : Fin N → ℂ) : (hMat h).IsHermitian := outerProd_isHermitian h

/-- `hMat h` is positive semidefinite. -/
theorem hMat_posSemidef {N : ℕ} (h : Fin N → ℂ) : (hMat h).PosSemidef := outerProd_posSemidef h

/-- Cascaded reflecting-link matrix $\bm{G}_{\mathrm{mat}} =
(\bm{g}^H \bm{\Phi} \bm{G})^H (\bm{g}^H \bm{\Phi} \bm{G})$ for $\bm{\Phi}=\mathrm{diag}(\bm{v})$. -/
def gMat {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    Matrix (Fin N) (Fin N) ℂ := outerProd (Gᴴ *ᵥ ((reflectionDiag v)ᴴ *ᵥ g))

/-- Definitional formula for `gMat`. -/
theorem gMat_def {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    gMat g G v = outerProd (Gᴴ *ᵥ ((reflectionDiag v)ᴴ *ᵥ g)) := rfl

/-- `gMat g G v` is Hermitian. -/
theorem gMat_isHermitian {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    (gMat g G v).IsHermitian := outerProd_isHermitian _

/-- `gMat g G v` is positive semidefinite. -/
theorem gMat_posSemidef {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    (gMat g G v).PosSemidef := outerProd_posSemidef _

/-- Effective noise variance $\kappa = \sigma^2 + \sigma_I^2 \|\bm{g}^H \bm{\Phi}\|_2^2$. -/
def kappaTerm {M : ℕ} (g v : Fin M → ℂ) (σSq σISq : ℝ) : ℝ :=
  σSq + σISq * l2NormSq (star g ᵥ* reflectionDiag v)

/-- Definitional formula for `kappaTerm`. -/
theorem kappaTerm_def {M : ℕ} (g v : Fin M → ℂ) (σSq σISq : ℝ) :
    kappaTerm g v σSq σISq = σSq + σISq * l2NormSq (star g ᵥ* reflectionDiag v) := rfl

/-- Coordinate expansion for `kappaTerm`. -/
theorem kappaTerm_eq {M : ℕ} (g v : Fin M → ℂ) (σSq σISq : ℝ) :
    kappaTerm g v σSq σISq = σSq + σISq * ∑ m : Fin M, ‖g m‖ ^ 2 * ‖v m‖ ^ 2 := by
  rw [kappaTerm_def, l2NormSq_vecMul_reflectionDiag]

/-- Transmit-side RIS output-power matrix $\bm{\Upsilon}=\bm{G}^H \bm{\Phi}^H \bm{\Phi} \bm{G}$. -/
def upsilonMat {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Gᴴ * (reflectionDiag v)ᴴ * reflectionDiag v * G

/-- Definitional formula for `upsilonMat`. -/
theorem upsilonMat_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    upsilonMat G v = Gᴴ * (reflectionDiag v)ᴴ * reflectionDiag v * G := rfl

private theorem upsilonMat_eq_gram {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    upsilonMat G v = (reflectionDiag v * G)ᴴ * (reflectionDiag v * G) := by
  rw [upsilonMat_def]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- `upsilonMat G v` is Hermitian. -/
theorem upsilonMat_isHermitian {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    (upsilonMat G v).IsHermitian := by
  rw [upsilonMat_eq_gram]; exact Matrix.isHermitian_conjTranspose_mul_self _

/-- `upsilonMat G v` is positive semidefinite. -/
theorem upsilonMat_posSemidef {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    (upsilonMat G v).PosSemidef := by
  rw [upsilonMat_eq_gram]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Transmit-side Eve LMI matrix $\bm{J}_w = \bm{\Phi}\bm{G}\bm{W}\bm{G}^H\bm{\Phi}^H -
\gamma_e \sigma_I^2 \bm{\Phi}\bm{\Phi}^H$. -/
def jwMat {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (γe σISq : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  reflectionDiag v * G * W * Gᴴ * (reflectionDiag v)ᴴ -
    (γe * σISq : ℂ) • (reflectionDiag v * (reflectionDiag v)ᴴ)

/-- Definitional formula for `jwMat`. -/
theorem jwMat_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (γe σISq : ℝ) :
    jwMat G v W γe σISq = reflectionDiag v * G * W * Gᴴ * (reflectionDiag v)ᴴ -
      (γe * σISq : ℂ) • (reflectionDiag v * (reflectionDiag v)ᴴ) := rfl

/-- `jwMat` is Hermitian whenever `W` is Hermitian. -/
theorem jwMat_isHermitian {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) (γe σISq : ℝ) :
    (jwMat G v W γe σISq).IsHermitian := by
  rw [jwMat_def]
  have h1 : (reflectionDiag v * G * W * Gᴴ * (reflectionDiag v)ᴴ).IsHermitian := by
    have heq : reflectionDiag v * G * W * Gᴴ * (reflectionDiag v)ᴴ =
        (reflectionDiag v * G) * W * (reflectionDiag v * G)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]; exact Matrix.isHermitian_mul_mul_conjTranspose _ hW
  have h2 : ((γe * σISq : ℂ) • (reflectionDiag v * (reflectionDiag v)ᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_mul,
      Complex.conj_ofReal, (Matrix.isHermitian_mul_conjTranspose_self (reflectionDiag v)).eq]
  exact h1.sub h2

/-- Reflection-side cascaded channel matrix $\tilde{\bm{G}} =
\mathrm{diag}(\bm{G}\bm{w})^H \bm{g} \bm{g}^H \mathrm{diag}(\bm{G}\bm{w})$. -/
def gTildeMat {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  outerProd ((Matrix.diagonal (G *ᵥ w))ᴴ *ᵥ g)

/-- Definitional formula for `gTildeMat`. -/
theorem gTildeMat_def {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) :
    gTildeMat g G w = outerProd ((Matrix.diagonal (G *ᵥ w))ᴴ *ᵥ g) := rfl

/-- `gTildeMat g G w` is Hermitian. -/
theorem gTildeMat_isHermitian {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) : (gTildeMat g G w).IsHermitian := outerProd_isHermitian _

/-- `gTildeMat g G w` is positive semidefinite. -/
theorem gTildeMat_posSemidef {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) : (gTildeMat g G w).PosSemidef := outerProd_posSemidef _

/-- Reflection-side RIS output-power matrix $\bar{\bm{\Upsilon}} =
\mathrm{diag}(\bm{G}\bm{w}) \mathrm{diag}(\bm{G}\bm{w})^H$. -/
def upsilonBarMat {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (G *ᵥ w) * (Matrix.diagonal (G *ᵥ w))ᴴ

/-- Definitional formula for `upsilonBarMat`. -/
theorem upsilonBarMat_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) :
    upsilonBarMat G w = Matrix.diagonal (G *ᵥ w) * (Matrix.diagonal (G *ᵥ w))ᴴ := rfl

/-- `upsilonBarMat G w` is Hermitian. -/
theorem upsilonBarMat_isHermitian {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) :
    (upsilonBarMat G w).IsHermitian := by
  rw [upsilonBarMat_def]; exact Matrix.isHermitian_mul_conjTranspose_self _

/-- `upsilonBarMat G w` is positive semidefinite. -/
theorem upsilonBarMat_posSemidef {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) :
    (upsilonBarMat G w).PosSemidef := by
  rw [upsilonBarMat_def]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Paper formula for $\tilde{\kappa} = \sigma_I^2 \bm{g}^H \bm{V} \bm{g}$. -/
def kappaTildePaper {M : ℕ} (g : Fin M → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) (σISq : ℝ) : ℝ :=
  σISq * (star g ⬝ᵥ (V *ᵥ g)).re

/-- Definitional formula for `kappaTildePaper`. -/
theorem kappaTildePaper_def {M : ℕ} (g : Fin M → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) (σISq : ℝ) :
    kappaTildePaper g V σISq = σISq * (star g ⬝ᵥ (V *ᵥ g)).re := rfl

/-- Corrected linear functional $\tilde{\kappa}^{\mathrm{corr}} =
\sigma_I^2 \bm{g}^H \mathrm{diag}(\mathrm{diag}(\bm{V})) \bm{g}$. -/
def kappaTildeCorr {M : ℕ} (g : Fin M → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) (σISq : ℝ) : ℝ :=
  σISq * (star g ⬝ᵥ (Matrix.diagonal (Matrix.diag V) *ᵥ g)).re

/-- Definitional formula for `kappaTildeCorr`. -/
theorem kappaTildeCorr_def {M : ℕ} (g : Fin M → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) (σISq : ℝ) :
    kappaTildeCorr g V σISq =
      σISq * (star g ⬝ᵥ (Matrix.diagonal (Matrix.diag V) *ᵥ g)).re := rfl

private lemma diagonal_mul_conjTranspose {M : ℕ} (d : Fin M → ℂ) :
    Matrix.diagonal d * (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun m ↦ d m * star (d m)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]

/-- Trace-pairing expression for `kappaTildeCorr`. -/
theorem kappaTildeCorr_eq_re_trace {M : ℕ} (g : Fin M → ℂ) (V : Matrix (Fin M) (Fin M) ℂ)
    (σISq : ℝ) :
    kappaTildeCorr g V σISq =
      σISq * ((Matrix.diagonal g * (Matrix.diagonal g)ᴴ * V).trace).re := by
  rw [kappaTildeCorr_def, diagonal_mul_conjTranspose]; congr 2
  rw [dotProduct, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, Matrix.mulVec_diagonal, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Paper formula for $\bm{J}_v = \mathrm{diag}(\bm{G}\bm{w}) \bm{V} \mathrm{diag}(\bm{G}\bm{w})^H -
\sigma_I^2 \gamma_e \bm{V}$. -/
def jvPaper {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ)
    (V : Matrix (Fin M) (Fin M) ℂ) (γe σISq : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (G *ᵥ w) * V * (Matrix.diagonal (G *ᵥ w))ᴴ - (γe * σISq : ℂ) • V

/-- Definitional formula for `jvPaper`. -/
theorem jvPaper_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ)
    (V : Matrix (Fin M) (Fin M) ℂ) (γe σISq : ℝ) :
    jvPaper G w V γe σISq =
      Matrix.diagonal (G *ᵥ w) * V * (Matrix.diagonal (G *ᵥ w))ᴴ - (γe * σISq : ℂ) • V := rfl

/-- Corrected reflection-side matrix $\bm{J}_v^{\mathrm{corr}} =
\mathrm{diag}(\bm{G}\bm{w}) \bm{V} \mathrm{diag}(\bm{G}\bm{w})^H -
\sigma_I^2 \gamma_e \mathrm{diag}(\mathrm{diag}(\bm{V}))$. -/
def jvCorr {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ)
    (V : Matrix (Fin M) (Fin M) ℂ) (γe σISq : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (G *ᵥ w) * V * (Matrix.diagonal (G *ᵥ w))ᴴ -
    (γe * σISq : ℂ) • Matrix.diagonal (Matrix.diag V)

/-- Definitional formula for `jvCorr`. -/
theorem jvCorr_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ)
    (V : Matrix (Fin M) (Fin M) ℂ) (γe σISq : ℝ) :
    jvCorr G w V γe σISq =
      Matrix.diagonal (G *ᵥ w) * V * (Matrix.diagonal (G *ᵥ w))ᴴ -
        (γe * σISq : ℂ) • Matrix.diagonal (Matrix.diag V) := rfl

/-- `jvPaper` is Hermitian whenever `V` is Hermitian. -/
theorem jvPaper_isHermitian {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian) (γe σISq : ℝ) :
    (jvPaper G w V γe σISq).IsHermitian := by
  rw [jvPaper_def]
  refine (Matrix.isHermitian_mul_mul_conjTranspose _ hV).sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_mul,
    Complex.conj_ofReal, hV.eq]

/-- `jvCorr` is Hermitian whenever `V` is Hermitian. -/
theorem jvCorr_isHermitian {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian) (γe σISq : ℝ) :
    (jvCorr G w V γe σISq).IsHermitian := by
  rw [jvCorr_def]
  refine (Matrix.isHermitian_mul_mul_conjTranspose _ hV).sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_mul,
    Complex.conj_ofReal]
  congr 1; ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diag_apply]
  by_cases hij : i = j
  · subst hij
    simpa only [↓reduceIte, ← Matrix.conjTranspose_apply] using congrFun (congrFun hV.eq i) i
  · simp [hij, Ne.symm hij]

/-- Trace pairing `((hMat h * outerProd w).trace).re = ‖star h ⬝ᵥ w‖ ^ 2`. -/
theorem re_trace_mul_hMat_outerProd {N : ℕ} (h w : Fin N → ℂ) :
    ((hMat h * outerProd w).trace).re = ‖star h ⬝ᵥ w‖ ^ 2 := by
  rw [hMat_def, re_trace_mul_outerProd, re_dotProduct_outerProd_mulVec]

/-- Trace pairing `((gMat g G v * outerProd w).trace).re` equals
`‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2`. -/
theorem re_trace_mul_gMat_outerProd {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) :
    ((gMat g G v * outerProd w).trace).re = ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 := by
  rw [gMat_def, re_trace_mul_outerProd, re_dotProduct_outerProd_mulVec]
  congr 2
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]

/-- Trace pairing `((upsilonMat G v * outerProd w).trace).re` equals
`l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w))`. -/
theorem re_trace_mul_upsilonMat_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) :
    ((upsilonMat G v * outerProd w).trace).re = l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w)) := by
  rw [upsilonMat_def, re_trace_mul_outerProd, l2NormSq_eq_re_dotProduct]
  congr 1
  have hmv : (Gᴴ * (reflectionDiag v)ᴴ * reflectionDiag v * G) *ᵥ w =
      (reflectionDiag v * G)ᴴ *ᵥ (reflectionDiag v *ᵥ (G *ᵥ w)) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hmv, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (reflectionDiag v * G),
    ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]

/-- Quadratic form of `jwMat` on rank-one `W = outerProd w`. -/
theorem re_quad_jwMat_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) (g : Fin M → ℂ) (γe σISq : ℝ) :
    (star g ⬝ᵥ (jwMat G v (outerProd w) γe σISq *ᵥ g)).re =
      ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 -
        γe * σISq * l2NormSq (star g ᵥ* reflectionDiag v) := by
  rw [jwMat_def, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have h1 :
      (star g ⬝ᵥ ((reflectionDiag v * G * outerProd w * Gᴴ * (reflectionDiag v)ᴴ) *ᵥ g)).re =
        ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 := by
    have hmul :
        (reflectionDiag v * G * outerProd w * Gᴴ * (reflectionDiag v)ᴴ) *ᵥ g =
          (reflectionDiag v * G) *ᵥ (outerProd w *ᵥ (Gᴴ *ᵥ ((reflectionDiag v)ᴴ *ᵥ g))) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec,
      ← Matrix.conjTranspose_conjTranspose (reflectionDiag v * G), ← Matrix.star_mulVec]
    have heq : (reflectionDiag v * G)ᴴ *ᵥ g = Gᴴ *ᵥ ((reflectionDiag v)ᴴ *ᵥ g) := by
      rw [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]
    rw [heq, re_dotProduct_outerProd_mulVec, norm_star_dotProduct_comm]
    congr 2
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
  have h2 :
      (star g ⬝ᵥ (((γe * σISq : ℂ) • (reflectionDiag v * (reflectionDiag v)ᴴ)) *ᵥ g)).re =
        γe * σISq * l2NormSq (star g ᵥ* reflectionDiag v) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstar : (reflectionDiag v)ᴴ *ᵥ g = star (star g ᵥ* reflectionDiag v) := by
      ext m
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul, star_star]
    rw [hstar, dotProduct_comm, ← l2NormSq_eq_re_dotProduct, mul_assoc]
  rw [h1, h2]

/-- Trace pairing `((gTildeMat g G w * outerProd v).trace).re` equals
`‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2`. -/
theorem re_trace_mul_gTildeMat_outerProd {N M : ℕ} (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ((gTildeMat g G w * outerProd v).trace).re =
      ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 := by
  rw [gTildeMat_def, re_trace_mul_outerProd, re_dotProduct_outerProd_mulVec]
  congr 2
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    reflectionDiag_def, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, Pi.star_apply]
  ring

/-- Trace pairing `((upsilonBarMat G w * outerProd v).trace).re` equals
`l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w))`. -/
theorem re_trace_mul_upsilonBarMat_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ((upsilonBarMat G w * outerProd v).trace).re = l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w)) := by
  rw [upsilonBarMat_def, diagonal_mul_conjTranspose, re_trace_mul_outerProd,
    l2NormSq_eq_re_dotProduct]
  congr 1
  rw [reflectionDiag_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Evaluation of `kappaTildePaper` on rank-one `V = outerProd v`. -/
theorem kappaTildePaper_outerProd {M : ℕ} (g v : Fin M → ℂ) (σISq : ℝ) :
    kappaTildePaper g (outerProd v) σISq = σISq * ‖star g ⬝ᵥ v‖ ^ 2 := by
  rw [kappaTildePaper_def, re_dotProduct_outerProd_mulVec, norm_star_dotProduct_comm]

/-- Evaluation of `kappaTildeCorr` on rank-one `V = outerProd v` recovers the exact active-RIS
noise variance term `σISq * l2NormSq (star g ᵥ* reflectionDiag v)`. -/
theorem kappaTildeCorr_eq {M : ℕ} (g v : Fin M → ℂ) (σISq : ℝ) :
    kappaTildeCorr g (outerProd v) σISq = σISq * l2NormSq (star g ᵥ* reflectionDiag v) := by
  rw [kappaTildeCorr_def, l2NormSq_vecMul_reflectionDiag]
  congr 1; rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.star_apply, Matrix.mulVec_diagonal, Matrix.diag_apply, outerProd_apply]
  have hterm : star (g m) * (v m * star (v m) * g m) =
      ((‖g m‖ ^ 2 * ‖v m‖ ^ 2 : ℝ) : ℂ) := by
    calc
      star (g m) * (v m * star (v m) * g m)
          = (g m * star (g m)) * (v m * star (v m)) := by ring
      _ = ((‖g m‖ ^ 2 * ‖v m‖ ^ 2 : ℝ) : ℂ) := by
          simp only [RCLike.star_def, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hterm, Complex.ofReal_re]

private lemma re_quad_diag_outerProd_diag {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v g : Fin M → ℂ) :
    (star g ⬝ᵥ ((Matrix.diagonal (G *ᵥ w) * outerProd v *
        (Matrix.diagonal (G *ᵥ w))ᴴ) *ᵥ g)).re =
      ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 := by
  have hmul :
      (Matrix.diagonal (G *ᵥ w) * outerProd v * (Matrix.diagonal (G *ᵥ w))ᴴ) *ᵥ g =
        Matrix.diagonal (G *ᵥ w) *ᵥ (outerProd v *ᵥ ((Matrix.diagonal (G *ᵥ w))ᴴ *ᵥ g)) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hmul, Matrix.dotProduct_mulVec,
    ← Matrix.conjTranspose_conjTranspose (Matrix.diagonal (G *ᵥ w)),
    ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, re_dotProduct_outerProd_mulVec,
    norm_star_dotProduct_comm]
  congr 2
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    reflectionDiag_def, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, Pi.star_apply]
  ring

/-- Evaluation of `jvPaper` on rank-one `V = outerProd v`. -/
theorem re_quad_jvPaper_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v g : Fin M → ℂ) (γe σISq : ℝ) :
    (star g ⬝ᵥ (jvPaper G w (outerProd v) γe σISq *ᵥ g)).re =
      ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 - γe * σISq * ‖star g ⬝ᵥ v‖ ^ 2 := by
  rw [jvPaper_def, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
    re_quad_diag_outerProd_diag, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_dotProduct_outerProd_mulVec]
  nth_rw 2 [norm_star_dotProduct_comm]

/-- Evaluation of `jvCorr` on rank-one `V = outerProd v` recovers the exact Eve quadratic form. -/
theorem re_quad_jvCorr_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v g : Fin M → ℂ) (γe σISq : ℝ) :
    (star g ⬝ᵥ (jvCorr G w (outerProd v) γe σISq *ᵥ g)).re =
      ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 -
        γe * σISq * l2NormSq (star g ᵥ* reflectionDiag v) := by
  rw [jvCorr_def, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
    re_quad_diag_outerProd_diag, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hdiag :
      (star g ⬝ᵥ (Matrix.diagonal (Matrix.diag (outerProd v)) *ᵥ g)).re =
        l2NormSq (star g ᵥ* reflectionDiag v) := by
    have hk := kappaTildeCorr_eq g v 1
    rw [kappaTildeCorr_def, one_mul, one_mul] at hk
    exact hk
  rw [hdiag, mul_assoc]

/-- Total active power expressed via the lifted transmit matrix `W = outerProd w`. -/
theorem totalPowerActive_eq_trace_W {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) (σISq PSW PDC : ℝ) :
    totalPowerActive G (reflectionDiag v) w σISq PSW PDC =
      ((outerProd w).trace).re + ((upsilonMat G v * outerProd w).trace).re +
        risCircuitPower M PSW PDC + σISq * l2NormSq v := by
  rw [totalPowerActive_def, ptPower_def, risOutputPower_reflectionDiag, re_trace_outerProd,
    re_trace_mul_upsilonMat_outerProd]; ring

/-- Total active power expressed via the lifted reflection matrix `V = outerProd v`. -/
theorem totalPowerActive_eq_trace_V {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) (σISq PSW PDC : ℝ) :
    totalPowerActive G (reflectionDiag v) w σISq PSW PDC =
      ptPower w + risCircuitPower M PSW PDC +
        ((upsilonBarMat G w * outerProd v).trace).re + σISq * ((outerProd v).trace).re := by
  rw [totalPowerActive_def, risOutputPower_reflectionDiag, re_trace_outerProd,
    re_trace_mul_upsilonBarMat_outerProd]; ring

/-- Trace representation of `avgBpskSnr` in the transmit matrix `W = outerProd w`. -/
theorem avgBpskSnr_reflectionDiag_eq_trace_W {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w : Fin N → ℂ) (σSq σISq : ℝ) :
    avgBpskSnr h g G (reflectionDiag v) w σSq σISq =
      (((hMat h * outerProd w).trace).re + ((gMat g G v * outerProd w).trace).re) /
        kappaTerm g v σSq σISq := by
  rw [avgBpskSnr_eq_parallelogram, re_trace_mul_hMat_outerProd, re_trace_mul_gMat_outerProd,
    kappaTerm_def]

/-- Trace representation of `avgBpskSnr` in the reflection matrix `V = outerProd v`. -/
theorem avgBpskSnr_reflectionDiag_eq_trace_V {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w : Fin N → ℂ) (σSq σISq : ℝ) :
    avgBpskSnr h g G (reflectionDiag v) w σSq σISq =
      (((hMat h * outerProd w).trace).re + ((gTildeMat g G w * outerProd v).trace).re) /
        (σSq + kappaTildeCorr g (outerProd v) σISq) := by
  rw [avgBpskSnr_eq_parallelogram, re_trace_mul_hMat_outerProd, re_trace_mul_gTildeMat_outerProd,
    kappaTildeCorr_eq]

/-- Trace representation of `suSecondarySnr` in the transmit matrix `W = outerProd w`. -/
theorem suSecondarySnr_reflectionDiag_eq_trace_W {N M : ℕ} (L : ℕ) (gSU : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w : Fin N → ℂ) (σsSq σISq : ℝ) :
    suSecondarySnr L gSU G (reflectionDiag v) w σsSq σISq =
      ((L : ℝ) * ((gMat gSU G v * outerProd w).trace).re) / kappaTerm gSU v σsSq σISq := by
  rw [suSecondarySnr_def, re_trace_mul_gMat_outerProd, kappaTerm_def]

/-- Trace representation of `suSecondarySnr` in the reflection matrix `V = outerProd v`. -/
theorem suSecondarySnr_reflectionDiag_eq_trace_V {N M : ℕ} (L : ℕ) (gSU : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w : Fin N → ℂ) (σsSq σISq : ℝ) :
    suSecondarySnr L gSU G (reflectionDiag v) w σsSq σISq =
      ((L : ℝ) * ((gTildeMat gSU G w * outerProd v).trace).re) /
        (σsSq + kappaTildeCorr gSU (outerProd v) σISq) := by
  rw [suSecondarySnr_def, re_trace_mul_gTildeMat_outerProd, kappaTildeCorr_eq]

/-- Equivalence between `eveSnr ≤ γe` and the quadratic LMI condition using `jwMat`. -/
theorem eveSnr_le_iff_jwMat {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (v : Fin M → ℂ) (w : Fin N → ℂ) (q : Fin Q)
    (hσe : 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) :
    eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe ↔
      (star (ch.hEveHat q + Δh) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh))).re +
        (star (ch.gEveHat q + Δg) ⬝ᵥ
          (jwMat ch.G v (outerProd w) pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg))).re ≤
        pt.γe * nc.σeSq q := by
  rw [eveSnr_def, avgBpskSnr_eq_parallelogram]
  set d : ℝ := nc.σeSq q + nc.σISq * l2NormSq (star (ch.gEveHat q + Δg) ᵥ* reflectionDiag v)
  have hdpos : 0 < d := by
    have hnonneg : 0 ≤ nc.σISq * l2NormSq (star (ch.gEveHat q + Δg) ᵥ* reflectionDiag v) :=
      mul_nonneg hσI (l2NormSq_nonneg _)
    linarith
  rw [div_le_iff₀ hdpos, re_dotProduct_outerProd_mulVec, re_quad_jwMat_outerProd,
    norm_star_dotProduct_comm]
  dsimp only [d]; constructor <;> intro h <;> linarith

/-- Equivalence between `eveSnr ≤ γe` and the quadratic LMI condition using `jvCorr`. -/
theorem eveSnr_le_iff_jvCorr {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (pt : PowerThresholds) (v : Fin M → ℂ) (w : Fin N → ℂ) (q : Fin Q)
    (hσe : 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) :
    eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe ↔
      (star (ch.hEveHat q + Δh) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh))).re +
        (star (ch.gEveHat q + Δg) ⬝ᵥ
          (jvCorr ch.G w (outerProd v) pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg))).re ≤
        pt.γe * nc.σeSq q := by
  rw [eveSnr_le_iff_jwMat ch nc pt v w q hσe hσI Δh Δg, re_quad_jwMat_outerProd,
    re_quad_jvCorr_outerProd]

/-- `Matrix.hermTraceInner` form of `re_trace_mul_hMat_outerProd`. -/
theorem hermTraceInner_hMat_outerProd {N : ℕ} (h w : Fin N → ℂ) :
    Matrix.hermTraceInner (hMat h) (outerProd w) = ‖star h ⬝ᵥ w‖ ^ 2 := by
  rw [Matrix.hermTraceInner_def, re_trace_mul_hMat_outerProd]

/-- `Matrix.hermTraceInner` form of `re_trace_mul_gMat_outerProd`. -/
theorem hermTraceInner_gMat_outerProd {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) : Matrix.hermTraceInner (gMat g G v) (outerProd w) =
    ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 := by
  rw [Matrix.hermTraceInner_def, re_trace_mul_gMat_outerProd]

/-- `Matrix.hermTraceInner` form of `re_trace_mul_upsilonMat_outerProd`. -/
theorem hermTraceInner_upsilonMat_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) : Matrix.hermTraceInner (upsilonMat G v) (outerProd w) =
    l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w)) := by
  rw [Matrix.hermTraceInner_def, re_trace_mul_upsilonMat_outerProd]

/-- `Matrix.hermTraceInner` form of `re_trace_mul_gTildeMat_outerProd`. -/
theorem hermTraceInner_gTildeMat_outerProd {N M : ℕ} (g : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) : Matrix.hermTraceInner (gTildeMat g G w) (outerProd v) =
    ‖star g ⬝ᵥ (reflectionDiag v *ᵥ (G *ᵥ w))‖ ^ 2 := by
  rw [Matrix.hermTraceInner_def, re_trace_mul_gTildeMat_outerProd]

/-- `Matrix.hermTraceInner` form of `re_trace_mul_upsilonBarMat_outerProd`. -/
theorem hermTraceInner_upsilonBarMat_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) : Matrix.hermTraceInner (upsilonBarMat G w) (outerProd v) =
    l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w)) := by
  rw [Matrix.hermTraceInner_def, re_trace_mul_upsilonBarMat_outerProd]

/-! ### 3. Non-Vacuity and Erratum Witnesses -/

/-- Non-vacuity witness: `FeasibleP1` is jointly inhabited with strictly positive noise,
thresholds, active amplification ($\eta > 1$), and nontrivial CSI error radii for
$N = 2, M = 2, K = 1, Q = 1$. -/
theorem exists_feasibleP1_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v : Fin 2 → ℂ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ FeasibleP1 ch nc pt ξh ξg w v := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let e₁ : Fin 2 → ℂ := ![0, 1]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := (1 : Matrix (Fin 2) (Fin 2) ℂ), hPU := fun _ ↦ e₀, hSU := e₀,
      hEveHat := fun _ ↦ e₁, gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ e₁ }
  let nc : NoiseVariances 1 1 :=
    { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 1, σISq := 1 }
  let pt : PowerThresholds :=
    { γs := 1, γc := 4, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ξg : Fin 1 → ℝ := fun _ ↦ 1 / 2
  refine ⟨ch, nc, pt, ξh, ξg, e₀, e₀, fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num, ?_⟩
  have hge0 : star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀)) = 1 := by
    simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnorm0 : l2NormSq (star e₀ ᵥ* reflectionDiag e₀) = 1 := by
    rw [l2NormSq_vecMul_reflectionDiag]; simp [e₀, Fin.sum_univ_two]
  have hdot0 : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [puSnr_def, avgBpskSnr_eq_parallelogram]
    change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ e₀‖ ^ 2 +
      ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
      (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
    rw [hdot0, hge0, hnorm0]; norm_num
  · intro q Δh Δg hball; rw [eveSnr_def, avgBpskSnr_eq_parallelogram]
    have hball' := (boundedCsiBall_iff_l2NormSq (by norm_num) (by norm_num) Δh Δg).mp hball
    have hle0 : ∀ x : Fin 2 → ℂ, ‖x 0‖ ^ 2 ≤ l2NormSq x := fun x ↦ by
      rw [l2NormSq_eq_sum, Fin.sum_univ_two]; linarith [sq_nonneg ‖x 1‖]
    have hnum1 : ‖star (ch.hEveHat q + Δh) ⬝ᵥ e₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hd : star (ch.hEveHat q + Δh) ⬝ᵥ e₀ = star (Δh 0) := by
        simp [ch, e₀, e₁, dotProduct, Fin.sum_univ_two, Matrix.vecHead]
      rw [hd, norm_star]; exact (hle0 Δh).trans hball'.1
    have hnum2 : ‖star (ch.gEveHat q + Δg) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ e₀))‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 := by
      have hd : star (ch.gEveHat q + Δg) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ e₀)) = star (Δg 0) := by
        simp [ch, e₀, e₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.vecHead]
      rw [hd, norm_star]; exact (hle0 Δg).trans hball'.2
    have h0 := l2NormSq_nonneg (star (ch.gEveHat q + Δg) ᵥ* reflectionDiag e₀)
    have hnum_le : ‖star (ch.hEveHat q + Δh) ⬝ᵥ e₀‖ ^ 2 +
        ‖star (ch.gEveHat q + Δg) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ e₀))‖ ^ 2 ≤
        1 * (nc.σeSq q + nc.σISq * l2NormSq (star (ch.gEveHat q + Δg) ᵥ* reflectionDiag e₀)) := by
      change _ ≤ 1 * (1 + 1 * _); linarith
    exact (div_le_iff₀ (by change (0 : ℝ) < 1 + 1 * _; linarith)).mpr hnum_le
  · rw [constraintC3_def, suPrimarySnr_def, avgBpskSnr_eq_parallelogram]
    change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ e₀‖ ^ 2 +
      ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
      (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
    rw [hdot0, hge0, hnorm0]; norm_num
  · rw [constraintC4_def, suSecondarySnr_def]
    change (4 : ℝ) ≤ ((10 : ℝ) *
      ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
      (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
    rw [hge0, hnorm0]; norm_num
  · rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [e₀, pt]

/-- Explicit counterexample ($M = 2$) showing that the paper's `kappaTildePaper` and `jvPaper`
differ from `kappaTildeCorr` and `jvCorr` on rank-one `V = outerProd v`. -/
theorem exists_kappaTildePaper_ne_kappaTildeCorr :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (g v : Fin 2 → ℂ),
      kappaTildePaper g (outerProd v) 1 ≠ kappaTildeCorr g (outerProd v) 1 ∧
        (star g ⬝ᵥ (jvPaper G w (outerProd v) 1 1 *ᵥ g)).re ≠
          (star g ⬝ᵥ (jvCorr G w (outerProd v) 1 1 *ᵥ g)).re := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := 1
  let w : Fin 2 → ℂ := ![1, 0]
  let g : Fin 2 → ℂ := ![1, 1]
  let v : Fin 2 → ℂ := ![1, -1]
  refine ⟨G, w, g, v, ?_, ?_⟩
  · have hp : kappaTildePaper g (outerProd v) 1 = 0 := by
      rw [kappaTildePaper_outerProd]; simp [g, v, dotProduct, Fin.sum_univ_two]
    have hc : kappaTildeCorr g (outerProd v) 1 = 2 := by
      rw [kappaTildeCorr_eq, l2NormSq_vecMul_reflectionDiag]
      simp [g, v, Fin.sum_univ_two]; norm_num
    rw [hp, hc]; norm_num
  · rw [re_quad_jvPaper_outerProd, re_quad_jvCorr_outerProd]
    have hp : ‖star g ⬝ᵥ v‖ ^ 2 = 0 := by simp [g, v, dotProduct, Fin.sum_univ_two]
    have hc : l2NormSq (star g ᵥ* reflectionDiag v) = 2 := by
      rw [l2NormSq_vecMul_reflectionDiag]; simp [g, v, Fin.sum_univ_two]; norm_num
    rw [hp, hc]; intro heq; linarith

end Papers.arxiv_2304_02398
