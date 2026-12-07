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

public import Papers.arxiv_2304_02398.BoundedReflection
public import Papers.arxiv_2304_02398.StatisticalBti

/-!
# Statistical-CSI Reflection Beamforming Optimization (`P9`, `P10`)

Section 4.2 (lifted outage constraint `\eqref{inequav}` `(29)`, BTI second-order-cone and LMI
constraints `\eqref{C21First}`–`\eqref{C21Third}` `(30)`–`(32)`, Problem **P9**, slack-residual BTI
constraint `\eqref{C21Updated}` `(33)`, and SROCR sub-problem **P10**) of Bin Lyu, Chao Zhou,
Shimin Gong, Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS
Enabled Symbiotic Radio Multicast Communications*, `arXiv:2304.02398v2` (`FINAL_VERSION.tex`),
formalized under standard Lean axioms.

## Main declarations

- **Lifted outage and BTI constraints**: `inequavProb`, `constraintC20_iff_inequav_outerProd`,
  `bMatVPaper`/`Corr`, `bMatVPaper_isHermitian`/`Corr`, `bVecVPaper`/`Corr`, `bScalVPaper`/`Corr`,
  `ConstraintC21FirstPaper`/`Corr`, `ConstraintC21SecondPaper`/`Corr`,
  `ConstraintC21ThirdPaper`/`Corr`, `ConstraintC21UpdatedPaper`/`Corr`,
  `constraintC21SecondCorr_iff_sqrt`/`Paper`, `c21FirstCorr_of_c21UpdatedCorr`/`Paper`,
  `reflectionBeamStat_inequav_of_C21Corr`, `reflectionBeamStat_safe_of_C21Corr`.
- **Problems `P9` and `P10` & witnesses**: `FeasibleP9Paper`/`Corr`, `IsOptimalP9Paper`/`Corr`,
  `feasibleP7_of_feasibleP9Corr`, `objectiveP10`, `objectiveP10_eq_objectiveP5_add`,
  `objectiveP10_zero_eq_neg_objectiveP4`, `FeasibleP10Paper`/`Corr`, `IsOptimalP10Paper`/`Corr`,
  `feasibleP9Corr_of_feasibleP10Corr_one`, `feasibleP10Corr_zero_of_feasibleP9Corr`,
  `objectiveP4_le_of_isOptimalP9Corr`,
  `exists_feasibleP9Corr_nontrivial`, `exists_feasibleP10Paper_not_feasibleP9Paper`.

## Source correspondence

- Section 4.2 (`FINAL_VERSION.tex` lines 631–682): `\eqref{inequav}` `(29)`, `\eqref{C21First}`–
  `\eqref{C21Third}` `(30)`–`(32)`, **P9**, `\eqref{C21Updated}` `(33)`, and **P10**.

## Formalization Notes

- **Section 4.2 (`FINAL_VERSION.tex` lines 636–680)**: (1) `C12`–`C14` and `(30)`–`(33)` inherit
  $\tilde{\kappa}_{p,k}$, $\tilde{\kappa}_s$, and $\bm{J}_v$ omitting $\mathrm{diag}(\mathrm{diag}
  (\bm{V}))$; both `*Paper` and `*Corr` variants are formalized. (2) **P10** omits $\alpha_k \ge 0$
  and $\varsigma_q \ge 0$; `FeasibleP10Corr` enforces both, and
  `exists_feasibleP10Paper_not_feasibleP9Paper` shows `FeasibleP10Paper` holds at $\varsigma_0 < 0$
  while `ConstraintC21FirstPaper`/`Corr` and `FeasibleP9Paper`/`Corr` fail. (3) Recovering
  `ConstraintC16 V` from `ConstraintC19 ϑ 1 V` requires $\bm{V} \ne \bm{0}$.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ComplexConjugate Matrix MatrixOrder

namespace Papers.arxiv_2304_02398

/-! ### 1. Lifted Outage Probability and BTI Reflection Constraints -/

/-- Quadratic-lifted reflection-side eavesdropper outage probability constraint with `jvCorr`. -/
def inequavProb {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ∧
    ∀ q : Fin Q, 1 - ρ q ≤ P.real {ω | 0 ≤ pt.γe * nc.σeSq q -
      ((star (ch.hEveHat q + Δh q ω) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh q ω))).re +
        (star (ch.gEveHat q + Δg q ω) ⬝ᵥ
          (jvCorr ch.G w V pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg q ω))).re)}
/-- Definitional characterization of `inequavProb`. -/
theorem inequavProb_def {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) :
    inequavProb P ch nc pt SigmaH SigmaG ρ Δh Δg w V ↔
      HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg ∧
        ∀ q, 1 - ρ q ≤ P.real {ω | 0 ≤ pt.γe * nc.σeSq q -
          ((star (ch.hEveHat q + Δh q ω) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh q ω))).re +
            (star (ch.gEveHat q + Δg q ω) ⬝ᵥ
              (jvCorr ch.G w V pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg q ω))).re)} := Iff.rfl

/-- Exact equivalence between `ConstraintC20` and `inequavProb` on `V = outerProd v`. -/
theorem constraintC20_iff_inequav_outerProd {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    {SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ} {SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ}
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) (hstat : HasStatisticalCsiLaw P SigmaH SigmaG Δh Δg)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) :
    ConstraintC20 P ch nc pt ρ Δh Δg w v ↔
      inequavProb P ch nc pt SigmaH SigmaG ρ Δh Δg w (outerProd v) := by
  rw [constraintC20_def, inequavProb_def]
  have hset (q : Fin Q) : {ω | eveSnr ch nc (reflectionDiag v) w q (Δh q ω) (Δg q ω) ≤ pt.γe} =
      {ω | 0 ≤ pt.γe * nc.σeSq q -
        ((star (ch.hEveHat q + Δh q ω) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh q ω))).re +
          (star (ch.gEveHat q + Δg q ω) ⬝ᵥ
            (jvCorr ch.G w (outerProd v) pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg q ω))).re)} := by
    ext ω; simp only [Set.mem_ofPred_eq, eveSnr_le_iff_jvCorr ch nc pt v w q (hσe q) hσI,
      sub_nonneg]
  simp_rw [hset]; exact ⟨fun h ↦ ⟨hstat, h⟩, fun h ↦ h.2⟩

section BtiReflectionDefs
variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds)

section BtiMatVecDefs
variable (εg εh : Fin Q → ℝ) (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) (q : Fin Q)
/-- Literal reflection-side BTI matrix $\tilde{\bm{B}}_q$ using `jvPaper`. -/
def bMatVPaper : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  statBMat (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w) (εg q) (εh q)
/-- Definitional formula for `bMatVPaper`. -/
theorem bMatVPaper_def : bMatVPaper ch nc pt εg εh w V q =
    statBMat (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w) (εg q) (εh q) := rfl
/-- Corrected reflection-side BTI matrix $\tilde{\bm{B}}_q^{\mathrm{corr}}$ using `jvCorr`. -/
def bMatVCorr : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  statBMat (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w) (εg q) (εh q)
/-- Definitional formula for `bMatVCorr`. -/
theorem bMatVCorr_def : bMatVCorr ch nc pt εg εh w V q =
    statBMat (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w) (εg q) (εh q) := rfl
/-- Literal reflection-side BTI linear vector using `jvPaper`. -/
def bVecVPaper : Fin M ⊕ Fin N → ℂ :=
  statBVecCorr (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w)
    (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q)
/-- Definitional formula for `bVecVPaper`. -/
theorem bVecVPaper_def : bVecVPaper ch nc pt εg εh w V q = statBVecCorr
    (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
    (εg q) (εh q) := rfl
/-- Corrected reflection-side BTI linear vector using `jvCorr`. -/
def bVecVCorr : Fin M ⊕ Fin N → ℂ :=
  statBVecCorr (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w)
    (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q)
/-- Definitional formula for `bVecVCorr`. -/
theorem bVecVCorr_def : bVecVCorr ch nc pt εg εh w V q = statBVecCorr
    (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
    (εg q) (εh q) := rfl
end BtiMatVecDefs

/-- `bMatVPaper` is Hermitian whenever `V` is Hermitian. -/
theorem bMatVPaper_isHermitian (εg εh : Fin Q → ℝ) (w : Fin N → ℂ)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian) (q : Fin Q) :
    (bMatVPaper ch nc pt εg εh w V q).IsHermitian :=
  statBMat_isHermitian (jvPaper_isHermitian ch.G w hV pt.γe nc.σISq) (outerProd_isHermitian w)
    (εg q) (εh q)
/-- `bMatVCorr` is Hermitian whenever `V` is Hermitian. -/
theorem bMatVCorr_isHermitian (εg εh : Fin Q → ℝ) (w : Fin N → ℂ)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian) (q : Fin Q) :
    (bMatVCorr ch nc pt εg εh w V q).IsHermitian :=
  statBMat_isHermitian (jvCorr_isHermitian ch.G w hV pt.γe nc.σISq) (outerProd_isHermitian w)
    (εg q) (εh q)

section BtiScalDefs
variable (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) (q : Fin Q)
/-- Literal reflection-side BTI scalar term $\tilde{b}_q$ using `jvPaper`. -/
def bScalVPaper : ℝ := statBScal (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w)
  (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q)
/-- Definitional formula for `bScalVPaper`. -/
theorem bScalVPaper_def : bScalVPaper ch nc pt w V q =
    statBScal (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w)
      (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q) := rfl
/-- Corrected reflection-side BTI scalar term $\tilde{b}_q^{\mathrm{corr}}$ using `jvCorr`. -/
def bScalVCorr : ℝ := statBScal (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w)
  (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q)
/-- Definitional formula for `bScalVCorr`. -/
theorem bScalVCorr_def : bScalVCorr ch nc pt w V q =
    statBScal (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w)
      (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q) := rfl
end BtiScalDefs

section BtiConstraintDefs
variable (εg εh : Fin Q → ℝ)

section C21FirstDefs
variable (ρ eTilde fTilde : Fin Q → ℝ) (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ)
/-- Literal first reflection-side BTI linear constraint using `jvPaper`. -/
def ConstraintC21FirstPaper : Prop := ∀ q : Fin Q,
  0 ≤ (bMatVPaper ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) * eTilde q +
    Real.log (ρ q) * fTilde q + bScalVPaper ch nc pt w V q
/-- Definitional characterization of `ConstraintC21FirstPaper`. -/
theorem constraintC21FirstPaper_def : ConstraintC21FirstPaper ch nc pt εg εh ρ eTilde fTilde w V ↔
    ∀ q, 0 ≤ (bMatVPaper ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) *
      eTilde q + Real.log (ρ q) * fTilde q + bScalVPaper ch nc pt w V q := Iff.rfl
/-- Corrected first reflection-side BTI linear constraint using `jvCorr`. -/
def ConstraintC21FirstCorr : Prop := ∀ q : Fin Q,
  0 ≤ (bMatVCorr ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) * eTilde q +
    Real.log (ρ q) * fTilde q + bScalVCorr ch nc pt w V q
/-- Definitional characterization of `ConstraintC21FirstCorr`. -/
theorem constraintC21FirstCorr_def : ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w V ↔
    ∀ q, 0 ≤ (bMatVCorr ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) *
      eTilde q + Real.log (ρ q) * fTilde q + bScalVCorr ch nc pt w V q := Iff.rfl
end C21FirstDefs

section C21SecondDefs
variable (eTilde : Fin Q → ℝ) (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ)
/-- Literal second reflection-side BTI second-order-cone constraint using `jvPaper`. -/
def ConstraintC21SecondPaper : Prop := ∀ q : Fin Q,
  ‖WithLp.toLp 2 (statSocVec (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w)
    (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q))‖ ≤ eTilde q
/-- Definitional characterization of `ConstraintC21SecondPaper`. -/
theorem constraintC21SecondPaper_def : ConstraintC21SecondPaper ch nc pt εg εh eTilde w V ↔
    ∀ q, ‖WithLp.toLp 2 (statSocVec (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w)
      (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q))‖ ≤ eTilde q := Iff.rfl
/-- Corrected second reflection-side BTI second-order-cone constraint using `jvCorr`. -/
def ConstraintC21SecondCorr : Prop := ∀ q : Fin Q,
  ‖WithLp.toLp 2 (statSocVec (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w)
    (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q))‖ ≤ eTilde q
/-- Definitional characterization of `ConstraintC21SecondCorr`. -/
theorem constraintC21SecondCorr_def : ConstraintC21SecondCorr ch nc pt εg εh eTilde w V ↔
    ∀ q, ‖WithLp.toLp 2 (statSocVec (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w)
      (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q))‖ ≤ eTilde q := Iff.rfl
/-- Square-root Frobenius equivalence for `ConstraintC21SecondCorr`. -/
theorem constraintC21SecondCorr_iff_sqrt : ConstraintC21SecondCorr ch nc pt εg εh eTilde w V ↔
    ∀ q, √(∑ i, ∑ j, ‖bMatVCorr ch nc pt εg εh w V q i j‖ ^ 2 +
      2 * ‖WithLp.toLp 2 (bVecVCorr ch nc pt εg εh w V q)‖ ^ 2) ≤ eTilde q := by
  rw [constraintC21SecondCorr_def]; refine forall_congr' fun q ↦ ?_
  rw [bMatVCorr_def, bVecVCorr_def, norm_statSocVec_eq_sqrt]
/-- Square-root Frobenius equivalence for `ConstraintC21SecondPaper`. -/
theorem constraintC21SecondPaper_iff_sqrt : ConstraintC21SecondPaper ch nc pt εg εh eTilde w V ↔
    ∀ q, √(∑ i, ∑ j, ‖bMatVPaper ch nc pt εg εh w V q i j‖ ^ 2 +
      2 * ‖WithLp.toLp 2 (bVecVPaper ch nc pt εg εh w V q)‖ ^ 2) ≤ eTilde q := by
  rw [constraintC21SecondPaper_def]; refine forall_congr' fun q ↦ ?_
  rw [bMatVPaper_def, bVecVPaper_def, norm_statSocVec_eq_sqrt]
end C21SecondDefs

section C21ThirdDefs
variable (fTilde : Fin Q → ℝ) (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ)
/-- Literal third reflection-side BTI LMI constraint using `jvPaper`. -/
def ConstraintC21ThirdPaper : Prop := ∀ q : Fin Q,
  (fTilde q • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
    bMatVPaper ch nc pt εg εh w V q).PosSemidef ∧ 0 ≤ fTilde q
/-- Definitional characterization of `ConstraintC21ThirdPaper`. -/
theorem constraintC21ThirdPaper_def : ConstraintC21ThirdPaper ch nc pt εg εh fTilde w V ↔
    ∀ q, (fTilde q • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
      bMatVPaper ch nc pt εg εh w V q).PosSemidef ∧ 0 ≤ fTilde q := Iff.rfl
/-- Corrected third reflection-side BTI LMI constraint using `jvCorr`. -/
def ConstraintC21ThirdCorr : Prop := ∀ q : Fin Q,
  (fTilde q • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
    bMatVCorr ch nc pt εg εh w V q).PosSemidef ∧ 0 ≤ fTilde q
/-- Definitional characterization of `ConstraintC21ThirdCorr`. -/
theorem constraintC21ThirdCorr_def : ConstraintC21ThirdCorr ch nc pt εg εh fTilde w V ↔
    ∀ q, (fTilde q • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
      bMatVCorr ch nc pt εg εh w V q).PosSemidef ∧ 0 ≤ fTilde q := Iff.rfl
end C21ThirdDefs

section C21UpdatedDefs
variable (ρ eTilde fTilde ς : Fin Q → ℝ) (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ)
/-- Literal residual-augmented reflection-side BTI linear constraint using `jvPaper`. -/
def ConstraintC21UpdatedPaper : Prop := ∀ q : Fin Q,
  ς q ≤ (bMatVPaper ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) * eTilde q +
    Real.log (ρ q) * fTilde q + bScalVPaper ch nc pt w V q
/-- Definitional characterization of `ConstraintC21UpdatedPaper`. -/
theorem constraintC21UpdatedPaper_def :
    ConstraintC21UpdatedPaper ch nc pt εg εh ρ eTilde fTilde ς w V ↔
      ∀ q, ς q ≤ (bMatVPaper ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) *
        eTilde q + Real.log (ρ q) * fTilde q + bScalVPaper ch nc pt w V q := Iff.rfl
/-- Corrected residual-augmented reflection-side BTI linear constraint using `jvCorr`. -/
def ConstraintC21UpdatedCorr : Prop := ∀ q : Fin Q,
  ς q ≤ (bMatVCorr ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) * eTilde q +
    Real.log (ρ q) * fTilde q + bScalVCorr ch nc pt w V q
/-- Definitional characterization of `ConstraintC21UpdatedCorr`. -/
theorem constraintC21UpdatedCorr_def :
    ConstraintC21UpdatedCorr ch nc pt εg εh ρ eTilde fTilde ς w V ↔
      ∀ q, ς q ≤ (bMatVCorr ch nc pt εg εh w V q).trace.re - √(2 * Real.log (1 / ρ q)) *
        eTilde q + Real.log (ρ q) * fTilde q + bScalVCorr ch nc pt w V q := Iff.rfl
/-- Residual monotonicity for `ConstraintC21UpdatedCorr` under nonnegative slacks `0 ≤ ς q`. -/
theorem c21FirstCorr_of_c21UpdatedCorr (hς : ∀ q : Fin Q, 0 ≤ ς q)
    (hupd : ConstraintC21UpdatedCorr ch nc pt εg εh ρ eTilde fTilde ς w V) :
    ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w V := fun q ↦ (hς q).trans (hupd q)
/-- Residual monotonicity for `ConstraintC21UpdatedPaper` under nonnegative slacks `0 ≤ ς q`. -/
theorem c21FirstPaper_of_c21UpdatedPaper (hς : ∀ q : Fin Q, 0 ≤ ς q)
    (hupd : ConstraintC21UpdatedPaper ch nc pt εg εh ρ eTilde fTilde ς w V) :
    ConstraintC21FirstPaper ch nc pt εg εh ρ eTilde fTilde w V := fun q ↦ (hς q).trans (hupd q)
end C21UpdatedDefs
end BtiConstraintDefs
end BtiReflectionDefs

/-- Lifted reflection-beamforming BTI safety theorem implying `inequavProb` for Hermitian `V`. -/
theorem reflectionBeamStat_inequav_of_C21Corr {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ eTilde fTilde : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    (w : Fin N → ℂ) {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian)
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1)
    (hc1 : ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w V)
    (hc2 : ConstraintC21SecondCorr ch nc pt εg εh eTilde w V)
    (hc3 : ConstraintC21ThirdCorr ch nc pt εg εh fTilde w V) :
    inequavProb P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
      (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) w V :=
  ⟨hasStatisticalCsiLaw_isoErr εh εg iVec hi, fun q ↦
    statBti_socVec_implies_outage (hi q) (jvCorr_isHermitian ch.G w hV pt.γe nc.σISq)
      (outerProd_isHermitian w) (ch.gEveHat q) (ch.hEveHat q) (εg q) (εh q) pt.γe (nc.σeSq q)
      (ρ q) (eTilde q) (fTilde q) (hρ q).1 (hρ q).2 (hc1 q) (hc2 q) (hc3 q)⟩

/-- Safety theorem for reflection beamforming under statistical CSI on `V = outerProd v`. -/
theorem reflectionBeamStat_safe_of_C21Corr {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ eTilde fTilde : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ)
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hc1 : ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w (outerProd v))
    (hc2 : ConstraintC21SecondCorr ch nc pt εg εh eTilde w (outerProd v))
    (hc3 : ConstraintC21ThirdCorr ch nc pt εg εh fTilde w (outerProd v)) :
    ConstraintC20 P ch nc pt ρ (isoErrH εh iVec) (isoErrG εg iVec) w v :=
  (constraintC20_iff_inequav_outerProd ch nc pt ρ (isoErrH εh iVec) (isoErrG εg iVec) w v
    (hasStatisticalCsiLaw_isoErr εh εg iVec hi) hσe hσI).mpr
    (reflectionBeamStat_inequav_of_C21Corr ch nc pt εg εh ρ eTilde fTilde iVec w
      (outerProd_isHermitian v) hi hρ hc1 hc2 hc3)

/-! ### 2. Statistical-CSI Reflection Sub-Problem `P9` -/

section ProblemP9
variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds) (εg εh ρ : Fin Q → ℝ) (w : Fin N → ℂ)

section P9FeasDefs
variable (V : Matrix (Fin M) (Fin M) ℂ) (eTilde fTilde : Fin Q → ℝ)
/-- Feasibility predicate for literal Problem **P9** using `*Paper` reflection constraints. -/
def FeasibleP9Paper : Prop := ConstraintC12Paper ch nc pt w V ∧ ConstraintC13Paper ch nc pt w V ∧
  ConstraintC14Paper ch nc pt w V ∧ ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V ∧
  ConstraintC21FirstPaper ch nc pt εg εh ρ eTilde fTilde w V ∧
  ConstraintC21SecondPaper ch nc pt εg εh eTilde w V ∧
  ConstraintC21ThirdPaper ch nc pt εg εh fTilde w V
/-- Definitional equivalence for `FeasibleP9Paper`. -/
theorem feasibleP9Paper_def : FeasibleP9Paper ch nc pt εg εh ρ w V eTilde fTilde ↔
    ConstraintC12Paper ch nc pt w V ∧ ConstraintC13Paper ch nc pt w V ∧
      ConstraintC14Paper ch nc pt w V ∧ ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V ∧
      ConstraintC21FirstPaper ch nc pt εg εh ρ eTilde fTilde w V ∧
      ConstraintC21SecondPaper ch nc pt εg εh eTilde w V ∧
      ConstraintC21ThirdPaper ch nc pt εg εh fTilde w V := Iff.rfl
/-- Feasibility predicate for corrected Problem **P9** using `*Corr` reflection constraints. -/
def FeasibleP9Corr : Prop := ConstraintC12Corr ch nc pt w V ∧ ConstraintC13Corr ch nc pt w V ∧
  ConstraintC14Corr ch nc pt w V ∧ ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V ∧
  ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w V ∧
  ConstraintC21SecondCorr ch nc pt εg εh eTilde w V ∧
  ConstraintC21ThirdCorr ch nc pt εg εh fTilde w V
/-- Definitional equivalence for `FeasibleP9Corr`. -/
theorem feasibleP9Corr_def : FeasibleP9Corr ch nc pt εg εh ρ w V eTilde fTilde ↔
    ConstraintC12Corr ch nc pt w V ∧ ConstraintC13Corr ch nc pt w V ∧
      ConstraintC14Corr ch nc pt w V ∧ ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V ∧
      ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w V ∧
      ConstraintC21SecondCorr ch nc pt εg εh eTilde w V ∧
      ConstraintC21ThirdCorr ch nc pt εg εh fTilde w V := Iff.rfl
end P9FeasDefs

section P9OptDefs
variable (VStar : Matrix (Fin M) (Fin M) ℂ) (eTildeStar fTildeStar : Fin Q → ℝ)
/-- Global optimality predicate for literal Problem **P9** (minimizing `objectiveP4`). -/
def IsOptimalP9Paper : Prop := FeasibleP9Paper ch nc pt εg εh ρ w VStar eTildeStar fTildeStar ∧
  ∀ V eTilde fTilde, FeasibleP9Paper ch nc pt εg εh ρ w V eTilde fTilde →
    objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V
/-- Definitional equivalence for `IsOptimalP9Paper`. -/
theorem isOptimalP9Paper_def : IsOptimalP9Paper ch nc pt εg εh ρ w VStar eTildeStar fTildeStar ↔
    FeasibleP9Paper ch nc pt εg εh ρ w VStar eTildeStar fTildeStar ∧
      ∀ V eTilde fTilde, FeasibleP9Paper ch nc pt εg εh ρ w V eTilde fTilde →
        objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V := Iff.rfl
/-- Global optimality predicate for corrected Problem **P9** (minimizing `objectiveP4`). -/
def IsOptimalP9Corr : Prop := FeasibleP9Corr ch nc pt εg εh ρ w VStar eTildeStar fTildeStar ∧
  ∀ V eTilde fTilde, FeasibleP9Corr ch nc pt εg εh ρ w V eTilde fTilde →
    objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V
/-- Definitional equivalence for `IsOptimalP9Corr`. -/
theorem isOptimalP9Corr_def : IsOptimalP9Corr ch nc pt εg εh ρ w VStar eTildeStar fTildeStar ↔
    FeasibleP9Corr ch nc pt εg εh ρ w VStar eTildeStar fTildeStar ∧
      ∀ V eTilde fTilde, FeasibleP9Corr ch nc pt εg εh ρ w V eTilde fTilde →
        objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V := Iff.rfl
end P9OptDefs
end ProblemP9

/-- Any `FeasibleP9Corr` solution factors as `V = outerProd v` and satisfies `FeasibleP7` under
the isotropic complex Gaussian CSI error model. -/
theorem feasibleP7_of_feasibleP9Corr {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (w : Fin N → ℂ)
    {V : Matrix (Fin M) (Fin M) ℂ} {eTilde fTilde : Fin Q → ℝ}
    (hP9 : FeasibleP9Corr ch nc pt εg εh ρ w V eTilde fTilde) (hη : 0 ≤ pt.η)
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1) (hσp : ∀ k : Fin K, 0 < nc.σpSq k)
    (hσs : 0 < nc.σsSq) (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) :
    ∃ v : Fin M → ℂ, V = outerProd v ∧
      FeasibleP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
        (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) w v := by
  obtain ⟨h12, h13, h14, h16, h17, h18, h21_1, h21_2, h21_3⟩ := hP9
  obtain ⟨v, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one h17 h16.le
  exact ⟨v, rfl, hasStatisticalCsiLaw_isoErr εh εg iVec hi,
    (constraintC12Corr_outerProd_iff ch nc pt w v hσp hσI).mp h12,
    reflectionBeamStat_safe_of_C21Corr ch nc pt εg εh ρ eTilde fTilde iVec w v
      hi hρ hσe hσI h21_1 h21_2 h21_3,
    (constraintC13Corr_outerProd_iff ch nc pt w v hσs hσI).mp h13,
    (constraintC14Corr_outerProd_iff ch nc pt w v hσs hσI).mp h14,
    (constraintC18_outerProd_iff hη v).mp h18⟩

/-! ### 3. Slack-Augmented SROCR Sub-Problem `P10` -/

section ObjectiveP10
variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ)
/-- Objective $-\mathrm{Tr}(\bar{\bm{\Upsilon}}\bm{V}) - \sigma_I^2 \mathrm{Tr}(\bm{V}) +
\sum_k \alpha_k + \sum_q \varsigma_q$ of Problem **P10**. -/
def objectiveP10 (α : Fin (K + 2) → ℝ) (ς : Fin Q → ℝ) : ℝ :=
  -Matrix.hermTraceInner (upsilonBarMat ch.G w) V - nc.σISq * (V.trace).re +
    ∑ k : Fin (K + 2), α k + ∑ q : Fin Q, ς q
/-- Definitional formula for `objectiveP10`. -/
theorem objectiveP10_def (α : Fin (K + 2) → ℝ) (ς : Fin Q → ℝ) : objectiveP10 ch nc w V α ς =
    -Matrix.hermTraceInner (upsilonBarMat ch.G w) V - nc.σISq * (V.trace).re +
      ∑ k : Fin (K + 2), α k + ∑ q : Fin Q, ς q := rfl
/-- `objectiveP10` equals `objectiveP5` plus the sum of BTI residual slacks $\sum_q \varsigma_q$. -/
theorem objectiveP10_eq_objectiveP5_add (α : Fin (K + 2) → ℝ) (ς : Fin Q → ℝ) :
    objectiveP10 ch nc w V α ς = objectiveP5 ch nc w V α + ∑ q : Fin Q, ς q := rfl
/-- At zero slacks `α = 0` and `ς = 0`, `objectiveP10` equals `-objectiveP4`. -/
theorem objectiveP10_zero_eq_neg_objectiveP4 :
    objectiveP10 ch nc w V 0 0 = -objectiveP4 ch nc w V := by
  rw [objectiveP10_def, objectiveP4_def]; simp; ring
end ObjectiveP10

section ProblemP10
variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds) (εg εh ρ : Fin Q → ℝ) (w : Fin N → ℂ) (ϑ : Fin M → ℂ) (ω : ℝ)

section P10FeasDefs
variable (V : Matrix (Fin M) (Fin M) ℂ) (eTilde fTilde : Fin Q → ℝ)
  (α : Fin (K + 2) → ℝ) (ς : Fin Q → ℝ)
/-- Feasibility predicate for literal Problem **P10** (omitting `0 ≤ α_k` and `0 ≤ ς_q`). -/
def FeasibleP10Paper : Prop := ConstraintC12BarPaper ch nc pt w V α ∧
  ConstraintC13BarPaper ch nc pt w V α ∧ ConstraintC14BarPaper ch nc pt w V α ∧
  ConstraintC17 V ∧ ConstraintC18 pt.η V ∧ ConstraintC19 ϑ ω V ∧
  ConstraintC21SecondPaper ch nc pt εg εh eTilde w V ∧
  ConstraintC21ThirdPaper ch nc pt εg εh fTilde w V ∧
  ConstraintC21UpdatedPaper ch nc pt εg εh ρ eTilde fTilde ς w V
/-- Definitional equivalence for `FeasibleP10Paper`. -/
theorem feasibleP10Paper_def : FeasibleP10Paper ch nc pt εg εh ρ w ϑ ω V eTilde fTilde α ς ↔
    ConstraintC12BarPaper ch nc pt w V α ∧ ConstraintC13BarPaper ch nc pt w V α ∧
      ConstraintC14BarPaper ch nc pt w V α ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V ∧
      ConstraintC19 ϑ ω V ∧ ConstraintC21SecondPaper ch nc pt εg εh eTilde w V ∧
      ConstraintC21ThirdPaper ch nc pt εg εh fTilde w V ∧
      ConstraintC21UpdatedPaper ch nc pt εg εh ρ eTilde fTilde ς w V := Iff.rfl
/-- Feasibility predicate for corrected Problem **P10** (`*Corr`, `0 ≤ α_k`, and `0 ≤ ς_q`). -/
def FeasibleP10Corr : Prop := ConstraintC12BarCorr ch nc pt w V α ∧
  ConstraintC13BarCorr ch nc pt w V α ∧ ConstraintC14BarCorr ch nc pt w V α ∧
  ConstraintC17 V ∧ ConstraintC18 pt.η V ∧ ConstraintC19 ϑ ω V ∧
  ConstraintC21SecondCorr ch nc pt εg εh eTilde w V ∧
  ConstraintC21ThirdCorr ch nc pt εg εh fTilde w V ∧ (∀ q : Fin Q, 0 ≤ ς q) ∧
  ConstraintC21UpdatedCorr ch nc pt εg εh ρ eTilde fTilde ς w V
/-- Definitional equivalence for `FeasibleP10Corr`. -/
theorem feasibleP10Corr_def : FeasibleP10Corr ch nc pt εg εh ρ w ϑ ω V eTilde fTilde α ς ↔
    ConstraintC12BarCorr ch nc pt w V α ∧ ConstraintC13BarCorr ch nc pt w V α ∧
      ConstraintC14BarCorr ch nc pt w V α ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V ∧
      ConstraintC19 ϑ ω V ∧ ConstraintC21SecondCorr ch nc pt εg εh eTilde w V ∧
      ConstraintC21ThirdCorr ch nc pt εg εh fTilde w V ∧ (∀ q : Fin Q, 0 ≤ ς q) ∧
      ConstraintC21UpdatedCorr ch nc pt εg εh ρ eTilde fTilde ς w V := Iff.rfl
end P10FeasDefs

section P10OptDefs
variable (VStar : Matrix (Fin M) (Fin M) ℂ) (eTildeStar fTildeStar : Fin Q → ℝ)
  (αStar : Fin (K + 2) → ℝ) (ςStar : Fin Q → ℝ)
/-- Global optimality predicate for literal Problem **P10** (maximizing `objectiveP10`). -/
def IsOptimalP10Paper : Prop :=
  FeasibleP10Paper ch nc pt εg εh ρ w ϑ ω VStar eTildeStar fTildeStar αStar ςStar ∧
    ∀ V eTilde fTilde α ς, FeasibleP10Paper ch nc pt εg εh ρ w ϑ ω V eTilde fTilde α ς →
      objectiveP10 ch nc w V α ς ≤ objectiveP10 ch nc w VStar αStar ςStar
/-- Definitional equivalence for `IsOptimalP10Paper`. -/
theorem isOptimalP10Paper_def :
    IsOptimalP10Paper ch nc pt εg εh ρ w ϑ ω VStar eTildeStar fTildeStar αStar ςStar ↔
      FeasibleP10Paper ch nc pt εg εh ρ w ϑ ω VStar eTildeStar fTildeStar αStar ςStar ∧
        ∀ V eTilde fTilde α ς, FeasibleP10Paper ch nc pt εg εh ρ w ϑ ω V eTilde fTilde α ς →
          objectiveP10 ch nc w V α ς ≤ objectiveP10 ch nc w VStar αStar ςStar := Iff.rfl
/-- Global optimality predicate for corrected Problem **P10** (maximizing `objectiveP10`). -/
def IsOptimalP10Corr : Prop :=
  FeasibleP10Corr ch nc pt εg εh ρ w ϑ ω VStar eTildeStar fTildeStar αStar ςStar ∧
    ∀ V eTilde fTilde α ς, FeasibleP10Corr ch nc pt εg εh ρ w ϑ ω V eTilde fTilde α ς →
      objectiveP10 ch nc w V α ς ≤ objectiveP10 ch nc w VStar αStar ςStar
/-- Definitional equivalence for `IsOptimalP10Corr`. -/
theorem isOptimalP10Corr_def :
    IsOptimalP10Corr ch nc pt εg εh ρ w ϑ ω VStar eTildeStar fTildeStar αStar ςStar ↔
      FeasibleP10Corr ch nc pt εg εh ρ w ϑ ω VStar eTildeStar fTildeStar αStar ςStar ∧
        ∀ V eTilde fTilde α ς, FeasibleP10Corr ch nc pt εg εh ρ w ϑ ω V eTilde fTilde α ς →
          objectiveP10 ch nc w V α ς ≤ objectiveP10 ch nc w VStar αStar ςStar := Iff.rfl
end P10OptDefs
end ProblemP10

private lemma constraintC16_of_psd_rank_le_one_ne_zero {M : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V.PosSemidef) (hrank : V.rank ≤ 1) (hVne : V ≠ 0) : ConstraintC16 V := by
  obtain ⟨v, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hV hrank
  refine outerProd_rank_eq_one fun hv ↦ hVne ?_; subst hv; ext i j; simp

/-- At `ω = 1` and `l2NormSq ϑ ≤ 1`, any nonzero `FeasibleP10Corr` solution is `FeasibleP9Corr`
when primary and secondary AWGN variances are nonnegative. -/
theorem feasibleP9Corr_of_feasibleP10Corr_one {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (εg εh ρ : Fin Q → ℝ) (w : Fin N → ℂ)
    {ϑ : Fin M → ℂ} {V : Matrix (Fin M) (Fin M) ℂ} {eTilde fTilde : Fin Q → ℝ}
    {α : Fin (K + 2) → ℝ} {ς : Fin Q → ℝ} (hVne : V ≠ 0) (hϑ : l2NormSq ϑ ≤ 1)
    (hσp : ∀ k : Fin K, 0 ≤ nc.σpSq k) (hσs : 0 ≤ nc.σsSq)
    (hP10 : FeasibleP10Corr ch nc pt εg εh ρ w ϑ 1 V eTilde fTilde α ς) :
    FeasibleP9Corr ch nc pt εg εh ρ w V eTilde fTilde := by
  obtain ⟨h12, ⟨hα13, h13⟩, ⟨hα14, h14⟩, h17, h18, h19, h21_2, h21_3, hς, h21_upd⟩ := hP10
  exact ⟨fun k ↦ by obtain ⟨hα, hle⟩ := h12 k; nlinarith [hσp k],
    by rw [constraintC13Corr_def]; nlinarith, by rw [constraintC14Corr_def]; nlinarith,
    constraintC16_of_psd_rank_le_one_ne_zero h17 (rank_le_one_of_constraintC19_one h17 hϑ h19)
      hVne, h17, h18,
    c21FirstCorr_of_c21UpdatedCorr ch nc pt εg εh ρ eTilde fTilde ς w V hς h21_upd, h21_2, h21_3⟩

/-- For `0 < M`, every `FeasibleP9Corr` point admits a unit vector `ϑ` (`l2NormSq ϑ = 1`) making
`(V, eTilde, fTilde, 0, 0)` feasible for `FeasibleP10Corr` at `ω = 1`. -/
theorem feasibleP10Corr_zero_of_feasibleP9Corr {N M K Q : ℕ} (hM : 0 < M)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ : Fin Q → ℝ) (w : Fin N → ℂ) {V : Matrix (Fin M) (Fin M) ℂ}
    {eTilde fTilde : Fin Q → ℝ} (hP9 : FeasibleP9Corr ch nc pt εg εh ρ w V eTilde fTilde) :
    ∃ ϑ : Fin M → ℂ, l2NormSq ϑ = 1 ∧
      FeasibleP10Corr ch nc pt εg εh ρ w ϑ 1 V eTilde fTilde 0 0 := by
  obtain ⟨h12, h13, h14, h16, h17, h18, h21_1, h21_2, h21_3⟩ := hP9
  obtain ⟨ϑ, hunit, h19⟩ := (rank_le_one_iff_exists_unit_constraintC19_one hM h17).mp h16.le
  rw [constraintC13Corr_def] at h13; rw [constraintC14Corr_def] at h14
  exact ⟨ϑ, hunit,
    fun k ↦ ⟨le_rfl, by simpa only [Pi.zero_apply, add_zero, mul_comm pt.γs] using h12 k⟩,
    ⟨le_rfl, by simpa only [Pi.zero_apply, add_zero, mul_comm pt.γs] using h13⟩,
    ⟨le_rfl, by simpa only [Pi.zero_apply, add_zero, mul_comm pt.γc] using h14⟩,
    h17, h18, h19, h21_2, h21_3, fun _ ↦ le_rfl, h21_1⟩

/-! ### 4. Non-Vacuity Witness and Slack-Sign Erratum Counterexample -/

private def sampleVec0 : Fin 2 → ℂ := ![1, 0]
private def sampleVec1 : Fin 2 → ℂ := ![0, 1]
private abbrev sampleV : Matrix (Fin 2) (Fin 2) ℂ := outerProd sampleVec0
private def sampleChannels : ChannelWeights 2 2 1 1 :=
  { G := 1, hPU := fun _ ↦ sampleVec0, hSU := sampleVec0, hEveHat := fun _ ↦ sampleVec1,
    gPU := fun _ ↦ sampleVec0, gSU := sampleVec0, gEveHat := fun _ ↦ sampleVec1 }
private def sampleNoise (σe : ℝ) : NoiseVariances 1 1 :=
  { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ σe, σISq := 1 }
private def sampleThresholds : PowerThresholds :=
  { γs := 1, γc := 4, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
private def sampleHalf : Fin 1 → ℝ := fun _ ↦ 1 / 2
private def sampleETilde : Fin 1 → ℝ := fun _ ↦ 2
private def sampleFTilde : Fin 1 → ℝ := fun _ ↦ 1

private lemma sampleVec0_ne_zero : sampleVec0 ≠ 0 := by
  intro h0; have := congrFun h0 0; norm_num [sampleVec0] at this

private lemma sampleVec0_l2NormSq : l2NormSq sampleVec0 = 1 := by
  rw [l2NormSq_eq_sum]; simp [sampleVec0, Fin.sum_univ_two]

private lemma sample_base_constraints (σe : ℝ) :
    ConstraintC12BarPaper sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV 0 ∧
      ConstraintC13BarPaper sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV 0 ∧
      ConstraintC14BarPaper sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV 0 ∧
      ConstraintC12Corr sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV ∧
      ConstraintC13Corr sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV ∧
      ConstraintC14Corr sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV ∧
      ConstraintC16 sampleV ∧ ConstraintC17 sampleV ∧
      ConstraintC18 sampleThresholds.η sampleV ∧ ConstraintC19 sampleVec0 1 sampleV := by
  have hH : Matrix.hermTraceInner (hMat sampleVec0) sampleV = 1 := by
    rw [hermTraceInner_hMat_outerProd]; simp [sampleVec0, dotProduct, Fin.sum_univ_two]
  have hG : Matrix.hermTraceInner (gTildeMat sampleVec0 1 sampleVec0) sampleV = 1 := by
    rw [hermTraceInner_gTildeMat_outerProd]
    simp [sampleVec0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hkP : kappaTildePaper sampleVec0 sampleV 1 = 1 := by
    rw [kappaTildePaper_outerProd]; simp [sampleVec0, dotProduct, Fin.sum_univ_two]
  have hkC : kappaTildeCorr sampleVec0 sampleV 1 = 1 := by
    rw [kappaTildeCorr_eq, l2NormSq_vecMul_reflectionDiag]; simp [sampleVec0, Fin.sum_univ_two]
  refine ⟨fun _ ↦ ?_, ?_, ?_, fun _ ↦ ?_, ?_, ?_, outerProd_rank_eq_one sampleVec0_ne_zero,
    outerProd_posSemidef sampleVec0, fun m ↦ ?_, ?_⟩
  · dsimp [sampleChannels, sampleNoise, sampleThresholds]; rw [hH, hG, hkP]; norm_num
  · rw [constraintC13BarPaper_def]; dsimp [sampleChannels, sampleNoise, sampleThresholds]
    rw [hH, hG, hkP]; norm_num
  · rw [constraintC14BarPaper_def]; dsimp [sampleChannels, sampleNoise, sampleThresholds]
    rw [hG, hkP]; norm_num
  · dsimp [sampleChannels, sampleNoise, sampleThresholds]; rw [hH, hG, hkC]; norm_num
  · rw [constraintC13Corr_def]; dsimp [sampleChannels, sampleNoise, sampleThresholds]
    rw [hH, hG, hkC]; norm_num
  · rw [constraintC14Corr_def]; dsimp [sampleChannels, sampleNoise, sampleThresholds]
    rw [hG, hkC]; norm_num
  · fin_cases m <;> simp [sampleV, sampleVec0, sampleThresholds, outerProd_apply]
  · rw [constraintC19_def, re_trace_outerProd, re_dotProduct_outerProd_mulVec, sampleVec0_l2NormSq]
    simp [sampleVec0, dotProduct, Fin.sum_univ_two]

private lemma sample_bti_eval (σe : ℝ) :
    (bMatVPaper sampleChannels (sampleNoise σe) sampleThresholds sampleHalf sampleHalf
        sampleVec0 sampleV 0).trace.re = -(1 / 4) ∧
      (bMatVCorr sampleChannels (sampleNoise σe) sampleThresholds sampleHalf sampleHalf
        sampleVec0 sampleV 0).trace.re = -(1 / 4) ∧
      bScalVPaper sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV 0 = σe ∧
      bScalVCorr sampleChannels (sampleNoise σe) sampleThresholds sampleVec0 sampleV 0 = σe ∧
      ConstraintC21SecondPaper sampleChannels (sampleNoise σe) sampleThresholds sampleHalf
        sampleHalf sampleETilde sampleVec0 sampleV ∧
      ConstraintC21SecondCorr sampleChannels (sampleNoise σe) sampleThresholds sampleHalf
        sampleHalf sampleETilde sampleVec0 sampleV ∧
      ConstraintC21ThirdPaper sampleChannels (sampleNoise σe) sampleThresholds sampleHalf
        sampleHalf sampleFTilde sampleVec0 sampleV ∧
      ConstraintC21ThirdCorr sampleChannels (sampleNoise σe) sampleThresholds sampleHalf
        sampleHalf sampleFTilde sampleVec0 sampleV := by
  have hjvP : jvPaper sampleChannels.G sampleVec0 sampleV sampleThresholds.γe
      (sampleNoise σe).σISq = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jvPaper_def, sampleChannels, sampleVec0,
      sampleThresholds, sampleNoise, outerProd_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hjvC : jvCorr sampleChannels.G sampleVec0 sampleV sampleThresholds.γe
      (sampleNoise σe).σISq = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jvCorr_def, sampleChannels, sampleVec0,
      sampleThresholds, sampleNoise, outerProd_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have htr : (statBMat (0 : Matrix (Fin 2) (Fin 2) ℂ) sampleV (1 / 2) (1 / 2)).trace.re =
      -(1 / 4) := by
    rw [statBMat_trace_re, Matrix.trace_zero, Complex.zero_re, re_trace_outerProd,
      sampleVec0_l2NormSq]; norm_num
  have hmul0 : sampleV *ᵥ sampleVec1 = 0 := by
    ext i; fin_cases i <;>
      simp [outerProd_apply, sampleVec0, sampleVec1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hscal : statBScal (0 : Matrix (Fin 2) (Fin 2) ℂ) sampleV sampleVec1 sampleVec1 1 σe = σe :=
    by rw [statBScal_def, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, sub_zero, hmul0,
        dotProduct_zero, Complex.zero_re, sub_zero, one_mul]
  have hnorm : ‖WithLp.toLp 2 (statSocVec (0 : Matrix (Fin 2) (Fin 2) ℂ) sampleV
      sampleVec1 sampleVec1 (1 / 2) (1 / 2))‖ = 1 / 4 := by
    have hVf : ∑ i : Fin 2, ∑ j : Fin 2, ‖sampleV i j‖ ^ 2 = 1 := by
      simp [sampleVec0, outerProd_apply, Fin.sum_univ_two]
    rw [norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr,
      Matrix.zero_mulVec, hmul0, l2NormSq_zero, hVf]
    simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
    rw [show (1 / 2 : ℝ) ^ 4 * 1 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpsd : ((1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) +
      statBMat (0 : Matrix (Fin 2) (Fin 2) ℂ) sampleV (1 / 2) (1 / 2)).PosSemidef := by
    have hd : (1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) +
          statBMat (0 : Matrix (Fin 2) (Fin 2) ℂ) sampleV (1 / 2) (1 / 2) =
          Matrix.diagonal (Sum.elim (fun _ : Fin 2 ↦ (1 : ℂ)) ![3 / 4, 1]) := by
      ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [statBMat_apply_inl_inl]
      · simp
      · simp
      · fin_cases i <;> fin_cases j <;> simp [statBMat_apply_inr_inr, sampleVec0, outerProd_apply]
        norm_num
    rw [hd, Matrix.posSemidef_diagonal_iff]; rintro (i | i); · simp
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero]
        rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.zero_le_real]; norm_num
      · simp
  refine ⟨by rw [bMatVPaper_def, hjvP]; exact htr, by rw [bMatVCorr_def, hjvC]; exact htr,
    by rw [bScalVPaper_def, hjvP]; exact hscal, by rw [bScalVCorr_def, hjvC]; exact hscal,
    fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · fin_cases q; rw [hjvP]; dsimp [sampleChannels, sampleHalf, sampleETilde]; rw [hnorm]; norm_num
  · fin_cases q; rw [hjvC]; dsimp [sampleChannels, sampleHalf, sampleETilde]; rw [hnorm]; norm_num
  · fin_cases q; exact ⟨by simpa [bMatVPaper_def, hjvP, sampleHalf, sampleFTilde] using hpsd,
      by norm_num [sampleFTilde]⟩
  · fin_cases q; exact ⟨by simpa [bMatVCorr_def, hjvC, sampleHalf, sampleFTilde] using hpsd,
      by norm_num [sampleFTilde]⟩

/-- Counterexample showing that omitting `0 ≤ ς q` in literal Problem **P10** allows a negative
BTI slack `ς 0 < 0` on a non-degenerate active-RIS instance (`N = 2, M = 2, K = 1, Q = 1`) where
`FeasibleP10Paper` holds at `α = 0`, `ω = 1`, and unit `ϑ`, while both `ConstraintC21FirstPaper`
and `ConstraintC21FirstCorr` (and hence both `FeasibleP9Paper` and `FeasibleP9Corr`) fail. -/
theorem exists_feasibleP10Paper_not_feasibleP9Paper :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ eTilde fTilde ς : Fin 1 → ℝ) (w : Fin 2 → ℂ) (v ϑ : Fin 2 → ℂ),
      0 < εg 0 ∧ 0 < εh 0 ∧ 0 < ρ 0 ∧ ρ 0 < 1 ∧
        (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < pt.PSW ∧ 0 < pt.PDC ∧ 0 < pt.L ∧ w ≠ 0 ∧ v ≠ 0 ∧ l2NormSq ϑ = 1 ∧ ς 0 < 0 ∧
        FeasibleP10Paper ch nc pt εg εh ρ w ϑ 1 (outerProd v) eTilde fTilde 0 ς ∧
        ¬ ConstraintC21FirstPaper ch nc pt εg εh ρ eTilde fTilde w (outerProd v) ∧
        ¬ ConstraintC21FirstCorr ch nc pt εg εh ρ eTilde fTilde w (outerProd v) ∧
        ¬ FeasibleP9Paper ch nc pt εg εh ρ w (outerProd v) eTilde fTilde ∧
        ¬ FeasibleP9Corr ch nc pt εg εh ρ w (outerProd v) eTilde fTilde := by
  let ς : Fin 1 → ℝ := fun _ ↦ -10
  obtain ⟨h12P, h13P, h14P, _, _, _, _, h17, h18, h19⟩ := sample_base_constraints (1 / 8)
  obtain ⟨htrP, htrC, hscP, hscC, hs2P, _, hs3P, _⟩ := sample_bti_eval (1 / 8)
  have hlog_eq : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≤ 1 :=
    by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hupdP : ConstraintC21UpdatedPaper sampleChannels (sampleNoise (1 / 8)) sampleThresholds
      sampleHalf sampleHalf sampleHalf sampleETilde sampleFTilde ς sampleVec0 sampleV := fun q ↦ by
    fin_cases q; dsimp [ς, sampleHalf, sampleETilde, sampleFTilde]
    rw [htrP, hscP, one_div_one_div, hlog_eq]; linarith
  have hneg : -(1 / 4 : ℝ) - √(2 * Real.log (1 / (1 / 2 : ℝ))) * 2 +
      Real.log (1 / 2 : ℝ) * 1 + 1 / 8 < 0 := by
    rw [one_div_one_div, hlog_eq]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.sqrt_nonneg (2 * Real.log 2)]
  have hnot1P : ¬ ConstraintC21FirstPaper sampleChannels (sampleNoise (1 / 8)) sampleThresholds
      sampleHalf sampleHalf sampleHalf sampleETilde sampleFTilde sampleVec0 sampleV := fun hc1 ↦ by
    have h0 := hc1 0; dsimp [sampleHalf, sampleETilde, sampleFTilde] at h0; rw [htrP, hscP] at h0
    linarith
  have hnot1C : ¬ ConstraintC21FirstCorr sampleChannels (sampleNoise (1 / 8)) sampleThresholds
      sampleHalf sampleHalf sampleHalf sampleETilde sampleFTilde sampleVec0 sampleV := fun hc1 ↦ by
    have h0 := hc1 0; dsimp [sampleHalf, sampleETilde, sampleFTilde] at h0; rw [htrC, hscC] at h0
    linarith
  exact ⟨sampleChannels, sampleNoise (1 / 8), sampleThresholds, sampleHalf, sampleHalf, sampleHalf,
    sampleETilde, sampleFTilde, ς, sampleVec0, sampleVec0, sampleVec0, by norm_num [sampleHalf],
    by norm_num [sampleHalf], by norm_num [sampleHalf], by norm_num [sampleHalf],
    fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ by norm_num [sampleNoise], zero_lt_one,
    by norm_num [sampleThresholds], by norm_num [sampleThresholds], by norm_num [sampleThresholds],
    by norm_num [sampleThresholds], by norm_num [sampleThresholds], by norm_num [sampleThresholds],
    by decide, sampleVec0_ne_zero, sampleVec0_ne_zero, sampleVec0_l2NormSq, by norm_num [ς],
    ⟨h12P, h13P, h14P, h17, h18, h19, hs2P, hs3P, hupdP⟩, hnot1P, hnot1C,
    fun h ↦ hnot1P h.2.2.2.2.2.2.1, fun h ↦ hnot1C h.2.2.2.2.2.2.1⟩

/-- Non-vacuity witness: `FeasibleP9Corr` and `FeasibleP10Corr` are jointly inhabited on a
non-degenerate active-RIS configuration (`N = 2, M = 2, K = 1, Q = 1`) with `1 < η`, `w ≠ 0`,
`v ≠ 0`, `0 < εg 0, 0 < εh 0, 0 < ρ 0 < 1`, and strictly positive noise/threshold parameters. -/
theorem exists_feasibleP9Corr_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ eTilde fTilde : Fin 1 → ℝ) (w : Fin 2 → ℂ) (v ϑ : Fin 2 → ℂ),
      0 < εg 0 ∧ 0 < εh 0 ∧ 0 < ρ 0 ∧ ρ 0 < 1 ∧ (∀ k : Fin 1, 0 < nc.σpSq k) ∧
        0 < nc.σsSq ∧ 0 < nc.σeSq 0 ∧ 0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧
        1 < pt.η ∧ 0 < pt.PSW ∧ 0 < pt.PDC ∧ 0 < pt.L ∧ w ≠ 0 ∧ v ≠ 0 ∧ l2NormSq ϑ = 1 ∧
        FeasibleP9Corr ch nc pt εg εh ρ w (outerProd v) eTilde fTilde ∧
        FeasibleP10Corr ch nc pt εg εh ρ w ϑ 1 (outerProd v) eTilde fTilde 0 0 := by
  obtain ⟨_, _, _, h12C, h13C, h14C, h16, h17, h18, _⟩ := sample_base_constraints 100
  obtain ⟨_, htrC, _, hscC, _, hs2C, _, hs3C⟩ := sample_bti_eval 100
  have h21_1C : ConstraintC21FirstCorr sampleChannels (sampleNoise 100) sampleThresholds sampleHalf
      sampleHalf sampleHalf sampleETilde sampleFTilde sampleVec0 sampleV := fun q ↦ by
    fin_cases q; dsimp [sampleHalf, sampleETilde, sampleFTilde]; rw [htrC, hscC, one_div_one_div,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    have hlog2 : Real.log 2 ≤ 1 :=
      by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    linarith
  have hP9 : FeasibleP9Corr sampleChannels (sampleNoise 100) sampleThresholds sampleHalf sampleHalf
      sampleHalf sampleVec0 sampleV sampleETilde sampleFTilde :=
    ⟨h12C, h13C, h14C, h16, h17, h18, h21_1C, hs2C, hs3C⟩
  obtain ⟨ϑ, hϑ, hP10⟩ := feasibleP10Corr_zero_of_feasibleP9Corr (by decide)
    sampleChannels (sampleNoise 100) sampleThresholds sampleHalf sampleHalf sampleHalf
    sampleVec0 hP9
  exact ⟨sampleChannels, sampleNoise 100, sampleThresholds, sampleHalf, sampleHalf, sampleHalf,
    sampleETilde, sampleFTilde, sampleVec0, sampleVec0, ϑ, by norm_num [sampleHalf],
    by norm_num [sampleHalf], by norm_num [sampleHalf], by norm_num [sampleHalf],
    fun _ ↦ zero_lt_one, zero_lt_one, by norm_num [sampleNoise], zero_lt_one,
    by norm_num [sampleThresholds], by norm_num [sampleThresholds], by norm_num [sampleThresholds],
    by norm_num [sampleThresholds], by norm_num [sampleThresholds], by norm_num [sampleThresholds],
    by decide, sampleVec0_ne_zero, sampleVec0_ne_zero, hϑ, hP9, hP10⟩

/-- If `(w, v)` satisfies `ConstraintC1`, `ConstraintC3`, `ConstraintC4`, `ConstraintC5`, and
`ConstraintC21*Corr` at `(e₀, f₀)` with `0 < pt.γc`, then `v ≠ 0` and any `IsOptimalP9Corr`
reflection solution `V` achieves `objectiveP4` no larger than `outerProd v`. -/
theorem objectiveP4_le_of_isOptimalP9Corr {N M K Q : ℕ}
    {ch : ChannelWeights N M K Q} {nc : NoiseVariances K Q} {pt : PowerThresholds}
    {εg εh ρ e₀ f₀ : Fin Q → ℝ} {w : Fin N → ℂ} {v : Fin M → ℂ}
    {V : Matrix (Fin M) (Fin M) ℂ} {eTilde fTilde : Fin Q → ℝ}
    (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    (hC1 : ConstraintC1 ch nc pt w v) (hC3 : ConstraintC3 ch nc pt w v)
    (hC4 : ConstraintC4 ch nc pt w v) (hC5 : ConstraintC5 pt.η v)
    (hc21_1 : ConstraintC21FirstCorr ch nc pt εg εh ρ e₀ f₀ w (outerProd v))
    (hc21_2 : ConstraintC21SecondCorr ch nc pt εg εh e₀ w (outerProd v))
    (hc21_3 : ConstraintC21ThirdCorr ch nc pt εg εh f₀ w (outerProd v))
    (hP9_opt : IsOptimalP9Corr ch nc pt εg εh ρ w V eTilde fTilde) :
    objectiveP4 ch nc w V ≤ objectiveP4 ch nc w (outerProd v) := by
  have hv : v ≠ 0 := by
    intro hv0; subst hv0; rw [constraintC4_def, suSecondarySnr_def, reflectionDiag_def] at hC4
    have hd0 : Matrix.diagonal (0 : Fin M → ℂ) = 0 := Matrix.diagonal_zero
    rw [hd0, Matrix.zero_mulVec, dotProduct_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_div] at hC4
    linarith [hC4]
  have hfeas0 : FeasibleP9Corr ch nc pt εg εh ρ w (outerProd v) e₀ f₀ :=
    ⟨(constraintC12Corr_outerProd_iff ch nc pt w v hσp hσI).mpr hC1,
      (constraintC13Corr_outerProd_iff ch nc pt w v hσs hσI).mpr hC3,
      (constraintC14Corr_outerProd_iff ch nc pt w v hσs hσI).mpr hC4,
      outerProd_rank_eq_one hv, outerProd_posSemidef v,
      (constraintC18_outerProd_iff hη v).mpr hC5, hc21_1, hc21_2, hc21_3⟩
  exact hP9_opt.2 (outerProd v) e₀ f₀ hfeas0

end Papers.arxiv_2304_02398
