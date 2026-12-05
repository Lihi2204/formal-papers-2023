module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v1), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02398.BoundedTransmit

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bounded-CSI Reflection Beamforming SDR and SROCR Relaxation (`P4`, `P5`, `P6`)

Section 3.2 (`\label{PassiveBeamBounded}`: constraints `C12`–`C19`, `\bar{C12}`–`\bar{C14}`,
Problems **P4**–**P6**, spectral rank-one identity `\eqref{RankOneNew}` `(16)`, SROCR relaxation
`\eqref{RankOneRelaxation}` `(17)`, and penalty update `\eqref{StepSize}` `(18)`) of Bin Lyu,
Chao Zhou, Shimin Gong, Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for
Active RIS Enabled Symbiotic Radio Multicast Communications*, `arXiv:2304.02398v1`
(`FINAL_VERSION.tex`), formalized under standard Lean axioms.

## Main declarations

- **Lifted reflection constraints (`C12`–`C15`)**: `ConstraintC12Paper`/`Corr`,
  `ConstraintC13Paper`/`Corr`, `ConstraintC14Paper`/`Corr`, `constraintC12Corr_outerProd_iff`,
  `constraintC13Corr_outerProd_iff`, `constraintC14Corr_outerProd_iff`, `vHatMatPaper`/`Corr`,
  `ConstraintC15Paper`/`Corr`, `omega_nonneg_of_constraintC15Paper`/`Corr`,
  `constraintC15Corr_implies_constraintC2`, `constraintC2JointBall_iff_constraintC15Corr`.
- **Constraints `C16`–`C19` and Problems `P4`–`P6`**: `ConstraintC16`–`ConstraintC19`,
  `constraintC18_outerProd_iff`, `objectiveP4`, `totalPowerActive_eq_objectiveP4_add`,
  `FeasibleP4Paper`/`Corr`, `IsOptimalP4Paper`/`Corr`, `feasibleP1_of_feasibleP4Corr`,
  `ConstraintC12BarPaper`/`Corr`, `ConstraintC13BarPaper`/`Corr`, `ConstraintC14BarPaper`/`Corr`,
  `objectiveP5`, `FeasibleP5Paper`/`Corr`, `IsOptimalP5Paper`/`Corr`,
  `feasibleP4Corr_of_feasibleP5Corr`, `feasibleP5Corr_zero_of_feasibleP4Corr`,
  `FeasibleP6Paper`/`Corr`, `IsOptimalP6Paper`/`Corr`.
- **SROCR spectral theory**: `maxEigenvalue`, `rayleigh_le_maxEigenvalue_of_posSemidef`,
  `maxEigenvalue_le_trace_of_posSemidef`, `exists_unit_rayleigh_eq_maxEigenvalue`,
  `isGreatest_rayleigh_unitBall_eq_maxEigenvalue`, `rayleigh_le_trace_of_posSemidef`,
  `rank_le_one_of_constraintC19_one`, `rank_le_one_iff_exists_unit_constraintC19_one`,
  `constraintC16_iff_maxEigenvalue_eq_trace`, `constraintC16_iff_isGreatest_rayleigh_eq_trace`,
  `feasibleP5Corr_of_feasibleP6Corr_one`, `stepSizeUpdate`, `stepSizeUpdate_nonneg_and_le_one`,
  `objectiveP4_le_of_isOptimalP4Corr`.

## Source correspondence

- Section 3.2 (`\label{PassiveBeamBounded}`, `FINAL_VERSION.tex` lines 410–492): `C12`–`C19`,
  `\bar{C12}`–`\bar{C14}`, **P4**–**P6**, `\eqref{RankOneNew}` `(16)`, `\eqref{RankOneRelaxation}`
  `(17)`, `\eqref{StepSize}` `(18)`.

## Formalization Notes

- **Section 3.2 (`FINAL_VERSION.tex` lines 418, 423, 442–470)**: (1) $\tilde{\kappa}_{p,k}$,
  $\tilde{\kappa}_s$, and $\bm{J}_v$ omit $\mathrm{diag}(\mathrm{diag}(\bm{V}))$; both `*Paper`
  and `*Corr` variants are formalized. (2) Problem **P5** omits $\alpha_k \ge 0$ (`FeasibleP5Corr`
  and `FeasibleP6Corr` include $0 \le \alpha_k$). (3) Equivalence of $\mathrm{Rank}(\bm{V}) = 1$
  with $\rho_{\max}(\bm{V}) = \mathrm{Tr}(\bm{V})$ and `(16)` requires $\bm{V} \ne \bm{0}$.
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder ComplexConjugate Matrix MatrixOrder

namespace Papers.arxiv_2304_02398

/-! ### 1. Lifted Reflection Constraints `C12`–`C15` -/

section ReflectionBounded
variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds) (w : Fin N → ℂ)

section C12To14Defs
variable (V : Matrix (Fin M) (Fin M) ℂ)

/-- Literal paper Constraint `C12` using `kappaTildePaper`. -/
def ConstraintC12Paper : Prop := ∀ k : Fin K, nc.σpSq k * pt.γs ≤
  Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
    kappaTildePaper (ch.gPU k) V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC12Paper`. -/
theorem constraintC12Paper_def : ConstraintC12Paper ch nc pt w V ↔ ∀ k : Fin K,
    nc.σpSq k * pt.γs ≤ Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
      Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
      kappaTildePaper (ch.gPU k) V nc.σISq * pt.γs := Iff.rfl
/-- Literal paper Constraint `C13` using `kappaTildePaper`. -/
def ConstraintC13Paper : Prop := nc.σsSq * pt.γs ≤
  Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V - kappaTildePaper ch.gSU V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC13Paper`. -/
theorem constraintC13Paper_def : ConstraintC13Paper ch nc pt w V ↔ nc.σsSq * pt.γs ≤
    Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
      Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
      kappaTildePaper ch.gSU V nc.σISq * pt.γs := Iff.rfl
/-- Literal paper Constraint `C14` using `kappaTildePaper`. -/
def ConstraintC14Paper : Prop := nc.σsSq * pt.γc ≤
  (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
    kappaTildePaper ch.gSU V nc.σISq * pt.γc
/-- Definitional equivalence for `ConstraintC14Paper`. -/
theorem constraintC14Paper_def : ConstraintC14Paper ch nc pt w V ↔ nc.σsSq * pt.γc ≤
    (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
      kappaTildePaper ch.gSU V nc.σISq * pt.γc := Iff.rfl
/-- Corrected Constraint `C12` using `kappaTildeCorr`. -/
def ConstraintC12Corr : Prop := ∀ k : Fin K, nc.σpSq k * pt.γs ≤
  Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
    kappaTildeCorr (ch.gPU k) V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC12Corr`. -/
theorem constraintC12Corr_def : ConstraintC12Corr ch nc pt w V ↔ ∀ k : Fin K,
    nc.σpSq k * pt.γs ≤ Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
      Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
      kappaTildeCorr (ch.gPU k) V nc.σISq * pt.γs := Iff.rfl
/-- Corrected Constraint `C13` using `kappaTildeCorr`. -/
def ConstraintC13Corr : Prop := nc.σsSq * pt.γs ≤
  Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V - kappaTildeCorr ch.gSU V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC13Corr`. -/
theorem constraintC13Corr_def : ConstraintC13Corr ch nc pt w V ↔ nc.σsSq * pt.γs ≤
    Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
      Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
      kappaTildeCorr ch.gSU V nc.σISq * pt.γs := Iff.rfl
/-- Corrected Constraint `C14` using `kappaTildeCorr`. -/
def ConstraintC14Corr : Prop := nc.σsSq * pt.γc ≤
  (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
    kappaTildeCorr ch.gSU V nc.σISq * pt.γc
/-- Definitional equivalence for `ConstraintC14Corr`. -/
theorem constraintC14Corr_def : ConstraintC14Corr ch nc pt w V ↔ nc.σsSq * pt.γc ≤
    (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
      kappaTildeCorr ch.gSU V nc.σISq * pt.γc := Iff.rfl
end C12To14Defs

private lemma sigma_add_kappaTildeCorr_pos {g v : Fin M → ℂ} {σSq σISq : ℝ}
    (hσ : 0 < σSq) (hσI : 0 ≤ σISq) : 0 < σSq + kappaTildeCorr g (outerProd v) σISq := by
  rw [kappaTildeCorr_eq]; linarith [mul_nonneg hσI (l2NormSq_nonneg (star g ᵥ* reflectionDiag v))]

/-- For `V = outerProd v`, `ConstraintC12Corr` is equivalent to `ConstraintC1`. -/
theorem constraintC12Corr_outerProd_iff (v : Fin M → ℂ) (hσp : ∀ k : Fin K, 0 < nc.σpSq k)
    (hσI : 0 ≤ nc.σISq) :
    ConstraintC12Corr ch nc pt w (outerProd v) ↔ ConstraintC1 ch nc pt w v := by
  rw [constraintC12Corr_def, constraintC1_def]; refine forall_congr' fun k ↦ ?_
  rw [puSnr_def, avgBpskSnr_reflectionDiag_eq_trace_V, hermTraceInner_hMat_outerProd,
    hermTraceInner_gTildeMat_outerProd, re_trace_mul_hMat_outerProd,
    re_trace_mul_gTildeMat_outerProd, le_div_iff₀ (sigma_add_kappaTildeCorr_pos (hσp k) hσI)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `V = outerProd v`, `ConstraintC13Corr` is equivalent to `ConstraintC3`. -/
theorem constraintC13Corr_outerProd_iff (v : Fin M → ℂ) (hσs : 0 < nc.σsSq) (hσI : 0 ≤ nc.σISq) :
    ConstraintC13Corr ch nc pt w (outerProd v) ↔ ConstraintC3 ch nc pt w v := by
  rw [constraintC13Corr_def, constraintC3_def, suPrimarySnr_def,
    avgBpskSnr_reflectionDiag_eq_trace_V, hermTraceInner_hMat_outerProd,
    hermTraceInner_gTildeMat_outerProd, re_trace_mul_hMat_outerProd,
    re_trace_mul_gTildeMat_outerProd, le_div_iff₀ (sigma_add_kappaTildeCorr_pos hσs hσI)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `V = outerProd v`, `ConstraintC14Corr` is equivalent to `ConstraintC4`. -/
theorem constraintC14Corr_outerProd_iff (v : Fin M → ℂ) (hσs : 0 < nc.σsSq) (hσI : 0 ≤ nc.σISq) :
    ConstraintC14Corr ch nc pt w (outerProd v) ↔ ConstraintC4 ch nc pt w v := by
  rw [constraintC14Corr_def, constraintC4_def, suSecondarySnr_reflectionDiag_eq_trace_V,
    hermTraceInner_gTildeMat_outerProd, re_trace_mul_gTildeMat_outerProd,
    le_div_iff₀ (sigma_add_kappaTildeCorr_pos hσs hσI)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section EveReflectionLMI
variable (V : Matrix (Fin M) (Fin M) ℂ) (ξh ξg : Fin Q → ℝ)

/-- Literal paper reflection-side Eve LMI matrix $\hat{\bm{V}}_q^{\mathrm{paper}}$ via `jvPaper`. -/
def vHatMatPaper (q : Fin Q) (omegaq : ℝ) :
    Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ :=
  eveLmiBlock (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
    pt.γe (nc.σeSq q) (ξh q) (ξg q) omegaq
/-- Definitional formula for `vHatMatPaper`. -/
theorem vHatMatPaper_def (q : Fin Q) (omegaq : ℝ) : vHatMatPaper ch nc pt w V ξh ξg q omegaq =
    eveLmiBlock (jvPaper ch.G w V pt.γe nc.σISq) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
      pt.γe (nc.σeSq q) (ξh q) (ξg q) omegaq := rfl
/-- `vHatMatPaper` is Hermitian whenever `V` is Hermitian. -/
theorem vHatMatPaper_isHermitian (hV : V.IsHermitian) (q : Fin Q) (omegaq : ℝ) :
    (vHatMatPaper ch nc pt w V ξh ξg q omegaq).IsHermitian :=
  eveLmiBlock_isHermitian (jvPaper_isHermitian ch.G w hV pt.γe nc.σISq) (outerProd_isHermitian w)
    (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q) (ξh q) (ξg q) omegaq
/-- Corrected reflection-side Eve LMI matrix $\hat{\bm{V}}_q^{\mathrm{corr}}$ using `jvCorr`. -/
def vHatMatCorr (q : Fin Q) (omegaq : ℝ) :
    Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ :=
  eveLmiBlock (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
    pt.γe (nc.σeSq q) (ξh q) (ξg q) omegaq
/-- Definitional formula for `vHatMatCorr`. -/
theorem vHatMatCorr_def (q : Fin Q) (omegaq : ℝ) : vHatMatCorr ch nc pt w V ξh ξg q omegaq =
    eveLmiBlock (jvCorr ch.G w V pt.γe nc.σISq) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
      pt.γe (nc.σeSq q) (ξh q) (ξg q) omegaq := rfl
/-- `vHatMatCorr` is Hermitian whenever `V` is Hermitian. -/
theorem vHatMatCorr_isHermitian (hV : V.IsHermitian) (q : Fin Q) (omegaq : ℝ) :
    (vHatMatCorr ch nc pt w V ξh ξg q omegaq).IsHermitian :=
  eveLmiBlock_isHermitian (jvCorr_isHermitian ch.G w hV pt.γe nc.σISq) (outerProd_isHermitian w)
    (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q) (ξh q) (ξg q) omegaq
/-- Literal paper Constraint `C15` using `vHatMatPaper`. -/
def ConstraintC15Paper (omega : Fin Q → ℝ) : Prop :=
  ∀ q : Fin Q, (vHatMatPaper ch nc pt w V ξh ξg q (omega q)).PosSemidef
/-- Definitional equivalence for `ConstraintC15Paper`. -/
theorem constraintC15Paper_def (omega : Fin Q → ℝ) : ConstraintC15Paper ch nc pt w V ξh ξg omega ↔
    ∀ q : Fin Q, (vHatMatPaper ch nc pt w V ξh ξg q (omega q)).PosSemidef := Iff.rfl
/-- Corrected Constraint `C15` using `vHatMatCorr`. -/
def ConstraintC15Corr (omega : Fin Q → ℝ) : Prop :=
  ∀ q : Fin Q, (vHatMatCorr ch nc pt w V ξh ξg q (omega q)).PosSemidef
/-- Definitional equivalence for `ConstraintC15Corr`. -/
theorem constraintC15Corr_def (omega : Fin Q → ℝ) : ConstraintC15Corr ch nc pt w V ξh ξg omega ↔
    ∀ q : Fin Q, (vHatMatCorr ch nc pt w V ξh ξg q (omega q)).PosSemidef := Iff.rfl
/-- Nonnegativity of `omega q` follows from `ConstraintC15Paper` whenever `0 < N`. -/
theorem omega_nonneg_of_constraintC15Paper (hN : 0 < N) {omega : Fin Q → ℝ}
    (hC15 : ConstraintC15Paper ch nc pt w V ξh ξg omega) (q : Fin Q) : 0 ≤ omega q :=
  varpi_nonneg_of_eveLmiBlock_posSemidef hN (outerProd_posSemidef w) (hC15 q)
/-- Nonnegativity of `omega q` follows from `ConstraintC15Corr` whenever `0 < N`. -/
theorem omega_nonneg_of_constraintC15Corr (hN : 0 < N) {omega : Fin Q → ℝ}
    (hC15 : ConstraintC15Corr ch nc pt w V ξh ξg omega) (q : Fin Q) : 0 ≤ omega q :=
  varpi_nonneg_of_eveLmiBlock_posSemidef hN (outerProd_posSemidef w) (hC15 q)
end EveReflectionLMI

section EveReflectionLMIThms
variable (ξh ξg : Fin Q → ℝ)

/-- `ConstraintC15Corr` on `V = outerProd v` implies `ConstraintC2`. -/
theorem constraintC15Corr_implies_constraintC2 (hN : 0 < N) {v : Fin M → ℂ} {omega : Fin Q → ℝ}
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hC15 : ConstraintC15Corr ch nc pt w (outerProd v) ξh ξg omega) :
    ConstraintC2 ch nc pt ξh ξg w v := by
  intro q Δh Δg hball; rw [eveSnr_le_iff_jvCorr ch nc pt v w q (hσe q) hσI Δh Δg]
  exact eveLmiBlock_implies_quad_le (hC15 q)
    (omega_nonneg_of_constraintC15Corr ch nc pt w (outerProd v) ξh ξg hN hC15 q)
    (boundedCsiBall_sum_l2NormSq_le hball)

/-- S-Procedure equivalence between `ConstraintC2JointBall` and `ConstraintC15Corr` at rank one. -/
theorem constraintC2JointBall_iff_constraintC15Corr (hN : 0 < N) (v : Fin M → ℂ)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2) :
    ConstraintC2JointBall ch nc pt ξh ξg w v ↔
      ∃ omega : Fin Q → ℝ, ConstraintC15Corr ch nc pt w (outerProd v) ξh ξg omega :=
  jointBall_iff_exists_eveLmiBlock ch nc pt hN ξh ξg w v
    (fun _ ↦ jvCorr ch.G w (outerProd v) pt.γe nc.σISq)
    (fun _ ↦ jvCorr_isHermitian ch.G w (outerProd_isHermitian v) pt.γe nc.σISq) hξ
    (fun q Δh Δg ↦ eveSnr_le_iff_jvCorr ch nc pt v w q (hσe q) hσI Δh Δg)
end EveReflectionLMIThms
end ReflectionBounded

/-! ### 2. Constraints `C16`–`C19` and Reflection Sub-Problems `P4`, `P5`, `P6` -/

/-- Constraint `C16`: rank-one constraint on the reflection matrix `V`. -/
def ConstraintC16 {M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) : Prop := V.rank = 1
/-- Definitional equivalence for `ConstraintC16`. -/
theorem constraintC16_def {M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) : ConstraintC16 V ↔ V.rank = 1 :=
  Iff.rfl
/-- Constraint `C17`: positive semidefiniteness of the reflection matrix `V`. -/
def ConstraintC17 {M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) : Prop := V.PosSemidef
/-- Definitional equivalence for `ConstraintC17`. -/
theorem constraintC17_def {M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) : ConstraintC17 V ↔ V.PosSemidef :=
  Iff.rfl
/-- Constraint `C18`: diagonal entry bound `V(m,m).re ≤ η ^ 2` for all `m : Fin M`. -/
def ConstraintC18 {M : ℕ} (η : ℝ) (V : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ m : Fin M, (V m m).re ≤ η ^ 2
/-- Definitional equivalence for `ConstraintC18`. -/
theorem constraintC18_def {M : ℕ} (η : ℝ) (V : Matrix (Fin M) (Fin M) ℂ) :
    ConstraintC18 η V ↔ ∀ m : Fin M, (V m m).re ≤ η ^ 2 := Iff.rfl

/-- For `V = outerProd v` and `0 ≤ η`, `ConstraintC18 η V` is equivalent to `ConstraintC5 η v`. -/
theorem constraintC18_outerProd_iff {M : ℕ} {η : ℝ} (hη : 0 ≤ η) (v : Fin M → ℂ) :
    ConstraintC18 η (outerProd v) ↔ ConstraintC5 η v := by
  rw [constraintC18_def, constraintC5_iff_risNormBound, ← risNormSqBound_iff hη]
  refine forall_congr' fun m ↦ ?_
  rw [outerProd_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Constraint `C19`: SROCR partial rank-one relaxation `ω * Tr(V) ≤ ϑᴴ V ϑ`. -/
def ConstraintC19 {M : ℕ} (ϑ : Fin M → ℂ) (ω : ℝ) (V : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ω * (V.trace).re ≤ (star ϑ ⬝ᵥ (V *ᵥ ϑ)).re
/-- Definitional equivalence for `ConstraintC19`. -/
theorem constraintC19_def {M : ℕ} (ϑ : Fin M → ℂ) (ω : ℝ) (V : Matrix (Fin M) (Fin M) ℂ) :
    ConstraintC19 ϑ ω V ↔ ω * (V.trace).re ≤ (star ϑ ⬝ᵥ (V *ᵥ ϑ)).re := Iff.rfl

section ReflectionProblems
variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)

/-- Objective `Tr(\bar{Υ} V) + σ_I^2 Tr(V)` of Problem **P4**. -/
def objectiveP4 (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Matrix.hermTraceInner (upsilonBarMat ch.G w) V + nc.σISq * (V.trace).re
/-- Definitional formula for `objectiveP4`. -/
theorem objectiveP4_def (w : Fin N → ℂ) (V : Matrix (Fin M) (Fin M) ℂ) : objectiveP4 ch nc w V =
    Matrix.hermTraceInner (upsilonBarMat ch.G w) V + nc.σISq * (V.trace).re := rfl
/-- Total active power equals `objectiveP4` plus `w`-dependent PT and circuit power terms. -/
theorem totalPowerActive_eq_objectiveP4_add (pt : PowerThresholds) (w : Fin N → ℂ)
    (v : Fin M → ℂ) : totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC =
      ptPower w + risCircuitPower M pt.PSW pt.PDC + objectiveP4 ch nc w (outerProd v) := by
  rw [totalPowerActive_eq_trace_V, objectiveP4_def, Matrix.hermTraceInner_def, add_assoc]

variable (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ)

section P4Defs
variable (V : Matrix (Fin M) (Fin M) ℂ) (omega : Fin Q → ℝ)
/-- Feasibility predicate for literal paper Problem **P4**. -/
def FeasibleP4Paper : Prop := ConstraintC12Paper ch nc pt w V ∧ ConstraintC13Paper ch nc pt w V ∧
  ConstraintC14Paper ch nc pt w V ∧ ConstraintC15Paper ch nc pt w V ξh ξg omega ∧
  ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V
/-- Definitional equivalence for `FeasibleP4Paper`. -/
theorem feasibleP4Paper_def : FeasibleP4Paper ch nc pt ξh ξg w V omega ↔
    ConstraintC12Paper ch nc pt w V ∧ ConstraintC13Paper ch nc pt w V ∧
      ConstraintC14Paper ch nc pt w V ∧ ConstraintC15Paper ch nc pt w V ξh ξg omega ∧
      ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V := Iff.rfl
/-- Feasibility predicate for corrected Problem **P4**. -/
def FeasibleP4Corr : Prop := ConstraintC12Corr ch nc pt w V ∧ ConstraintC13Corr ch nc pt w V ∧
  ConstraintC14Corr ch nc pt w V ∧ ConstraintC15Corr ch nc pt w V ξh ξg omega ∧
  ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V
/-- Definitional equivalence for `FeasibleP4Corr`. -/
theorem feasibleP4Corr_def : FeasibleP4Corr ch nc pt ξh ξg w V omega ↔
    ConstraintC12Corr ch nc pt w V ∧ ConstraintC13Corr ch nc pt w V ∧
      ConstraintC14Corr ch nc pt w V ∧ ConstraintC15Corr ch nc pt w V ξh ξg omega ∧
      ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V := Iff.rfl
end P4Defs

section P4OptDefs
variable (VStar : Matrix (Fin M) (Fin M) ℂ) (omegaStar : Fin Q → ℝ)
/-- Global optimality predicate for literal paper Problem **P4**. -/
def IsOptimalP4Paper : Prop := FeasibleP4Paper ch nc pt ξh ξg w VStar omegaStar ∧ ∀ V om,
  FeasibleP4Paper ch nc pt ξh ξg w V om → objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V
/-- Definitional equivalence for `IsOptimalP4Paper`. -/
theorem isOptimalP4Paper_def : IsOptimalP4Paper ch nc pt ξh ξg w VStar omegaStar ↔
    FeasibleP4Paper ch nc pt ξh ξg w VStar omegaStar ∧ ∀ V om,
      FeasibleP4Paper ch nc pt ξh ξg w V om → objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V :=
  Iff.rfl
/-- Global optimality predicate for corrected Problem **P4**. -/
def IsOptimalP4Corr : Prop := FeasibleP4Corr ch nc pt ξh ξg w VStar omegaStar ∧ ∀ V om,
  FeasibleP4Corr ch nc pt ξh ξg w V om → objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V
/-- Definitional equivalence for `IsOptimalP4Corr`. -/
theorem isOptimalP4Corr_def : IsOptimalP4Corr ch nc pt ξh ξg w VStar omegaStar ↔
    FeasibleP4Corr ch nc pt ξh ξg w VStar omegaStar ∧ ∀ V om,
      FeasibleP4Corr ch nc pt ξh ξg w V om → objectiveP4 ch nc w VStar ≤ objectiveP4 ch nc w V :=
  Iff.rfl
end P4OptDefs

/-- Any `FeasibleP4Corr` solution yields a `P1`-feasible pair `(w, v)` with `V = outerProd v`. -/
theorem feasibleP1_of_feasibleP4Corr (hN : 0 < N) {V : Matrix (Fin M) (Fin M) ℂ}
    {omega : Fin Q → ℝ} (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k)
    (hσs : 0 < nc.σsSq) (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hP4 : FeasibleP4Corr ch nc pt ξh ξg w V omega) :
    ∃ v : Fin M → ℂ, V = outerProd v ∧ FeasibleP1 ch nc pt ξh ξg w v := by
  obtain ⟨hC12, hC13, hC14, hC15, hC16, hC17, hC18⟩ := hP4
  obtain ⟨v, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hC17 hC16.le
  exact ⟨v, rfl, (constraintC12Corr_outerProd_iff ch nc pt w v hσp hσI).mp hC12,
    constraintC15Corr_implies_constraintC2 ch nc pt w ξh ξg hN hσe hσI hC15,
    (constraintC13Corr_outerProd_iff ch nc pt w v hσs hσI).mp hC13,
    (constraintC14Corr_outerProd_iff ch nc pt w v hσs hσI).mp hC14,
    (constraintC18_outerProd_iff hη v).mp hC18⟩

section SlackBarDefs
variable (V : Matrix (Fin M) (Fin M) ℂ) (α : Fin (K + 2) → ℝ)
/-- Literal paper slack-residual constraint $\bar{\mathrm{C12}}$ using `kappaTildePaper`. -/
def ConstraintC12BarPaper : Prop := ∀ k : Fin K, (pt.γs + α (Fin.castAdd 2 k)) * nc.σpSq k ≤
  Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
    kappaTildePaper (ch.gPU k) V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC12BarPaper`. -/
theorem constraintC12BarPaper_def : ConstraintC12BarPaper ch nc pt w V α ↔ ∀ k : Fin K,
    (pt.γs + α (Fin.castAdd 2 k)) * nc.σpSq k ≤
      Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
        Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
        kappaTildePaper (ch.gPU k) V nc.σISq * pt.γs := Iff.rfl
/-- Literal paper slack-residual constraint $\bar{\mathrm{C13}}$ using `kappaTildePaper`. -/
def ConstraintC13BarPaper : Prop := (pt.γs + α ⟨K, by omega⟩) * nc.σsSq ≤
  Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V - kappaTildePaper ch.gSU V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC13BarPaper`. -/
theorem constraintC13BarPaper_def : ConstraintC13BarPaper ch nc pt w V α ↔
    (pt.γs + α ⟨K, by omega⟩) * nc.σsSq ≤ Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
      Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
      kappaTildePaper ch.gSU V nc.σISq * pt.γs := Iff.rfl
/-- Literal paper slack-residual constraint $\bar{\mathrm{C14}}$ using `kappaTildePaper`. -/
def ConstraintC14BarPaper : Prop := (pt.γc + α ⟨K + 1, by omega⟩) * nc.σsSq ≤
  (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
    kappaTildePaper ch.gSU V nc.σISq * pt.γc
/-- Definitional equivalence for `ConstraintC14BarPaper`. -/
theorem constraintC14BarPaper_def : ConstraintC14BarPaper ch nc pt w V α ↔
    (pt.γc + α ⟨K + 1, by omega⟩) * nc.σsSq ≤
      (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
        kappaTildePaper ch.gSU V nc.σISq * pt.γc := Iff.rfl
/-- Corrected slack-residual constraint $\bar{\mathrm{C12}}$ (`kappaTildeCorr`, `0 ≤ α_k`). -/
def ConstraintC12BarCorr : Prop := ∀ k : Fin K, 0 ≤ α (Fin.castAdd 2 k) ∧
  (pt.γs + α (Fin.castAdd 2 k)) * nc.σpSq k ≤
    Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
      Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
      kappaTildeCorr (ch.gPU k) V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC12BarCorr`. -/
theorem constraintC12BarCorr_def : ConstraintC12BarCorr ch nc pt w V α ↔ ∀ k : Fin K,
    0 ≤ α (Fin.castAdd 2 k) ∧ (pt.γs + α (Fin.castAdd 2 k)) * nc.σpSq k ≤
      Matrix.hermTraceInner (hMat (ch.hPU k)) (outerProd w) +
        Matrix.hermTraceInner (gTildeMat (ch.gPU k) ch.G w) V -
        kappaTildeCorr (ch.gPU k) V nc.σISq * pt.γs := Iff.rfl
/-- Corrected slack-residual constraint $\bar{\mathrm{C13}}$ (`kappaTildeCorr`, `0 ≤ α_{K+1}`). -/
def ConstraintC13BarCorr : Prop := 0 ≤ α ⟨K, by omega⟩ ∧
  (pt.γs + α ⟨K, by omega⟩) * nc.σsSq ≤ Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
    Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V - kappaTildeCorr ch.gSU V nc.σISq * pt.γs
/-- Definitional equivalence for `ConstraintC13BarCorr`. -/
theorem constraintC13BarCorr_def : ConstraintC13BarCorr ch nc pt w V α ↔
    0 ≤ α ⟨K, by omega⟩ ∧ (pt.γs + α ⟨K, by omega⟩) * nc.σsSq ≤
      Matrix.hermTraceInner (hMat ch.hSU) (outerProd w) +
        Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
        kappaTildeCorr ch.gSU V nc.σISq * pt.γs := Iff.rfl
/-- Corrected slack-residual constraint $\bar{\mathrm{C14}}$ (`kappaTildeCorr`, `0 ≤ α_{K+2}`). -/
def ConstraintC14BarCorr : Prop := 0 ≤ α ⟨K + 1, by omega⟩ ∧
  (pt.γc + α ⟨K + 1, by omega⟩) * nc.σsSq ≤
    (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
      kappaTildeCorr ch.gSU V nc.σISq * pt.γc
/-- Definitional equivalence for `ConstraintC14BarCorr`. -/
theorem constraintC14BarCorr_def : ConstraintC14BarCorr ch nc pt w V α ↔
    0 ≤ α ⟨K + 1, by omega⟩ ∧ (pt.γc + α ⟨K + 1, by omega⟩) * nc.σsSq ≤
      (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G w) V -
        kappaTildeCorr ch.gSU V nc.σISq * pt.γc := Iff.rfl
end SlackBarDefs

/-- Objective $-\mathrm{Tr}(\bar{\bm{\Upsilon}}\bm{V}) - \sigma_I^2 \mathrm{Tr}(\bm{V}) +
\sum \alpha_k$ of **P5** and **P6**. -/
def objectiveP5 (V : Matrix (Fin M) (Fin M) ℂ) (α : Fin (K + 2) → ℝ) : ℝ :=
  -Matrix.hermTraceInner (upsilonBarMat ch.G w) V - nc.σISq * (V.trace).re + ∑ i : Fin (K + 2), α i
/-- Definitional formula for `objectiveP5`. -/
theorem objectiveP5_def (V : Matrix (Fin M) (Fin M) ℂ) (α : Fin (K + 2) → ℝ) :
    objectiveP5 ch nc w V α = -Matrix.hermTraceInner (upsilonBarMat ch.G w) V -
      nc.σISq * (V.trace).re + ∑ i : Fin (K + 2), α i := rfl

section P5Defs
variable (V : Matrix (Fin M) (Fin M) ℂ) (omega : Fin Q → ℝ) (α : Fin (K + 2) → ℝ)
/-- Feasibility predicate for literal paper Problem **P5**. -/
def FeasibleP5Paper : Prop := ConstraintC12BarPaper ch nc pt w V α ∧
  ConstraintC13BarPaper ch nc pt w V α ∧ ConstraintC14BarPaper ch nc pt w V α ∧
  ConstraintC15Paper ch nc pt w V ξh ξg omega ∧ ConstraintC16 V ∧
  ConstraintC17 V ∧ ConstraintC18 pt.η V
/-- Definitional equivalence for `FeasibleP5Paper`. -/
theorem feasibleP5Paper_def : FeasibleP5Paper ch nc pt ξh ξg w V omega α ↔
    ConstraintC12BarPaper ch nc pt w V α ∧ ConstraintC13BarPaper ch nc pt w V α ∧
      ConstraintC14BarPaper ch nc pt w V α ∧ ConstraintC15Paper ch nc pt w V ξh ξg omega ∧
      ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V := Iff.rfl
/-- Feasibility predicate for corrected Problem **P5** (`kappaTildeCorr`, `jvCorr`, `0 ≤ α_k`). -/
def FeasibleP5Corr : Prop := ConstraintC12BarCorr ch nc pt w V α ∧
  ConstraintC13BarCorr ch nc pt w V α ∧ ConstraintC14BarCorr ch nc pt w V α ∧
  ConstraintC15Corr ch nc pt w V ξh ξg omega ∧ ConstraintC16 V ∧
  ConstraintC17 V ∧ ConstraintC18 pt.η V
/-- Definitional equivalence for `FeasibleP5Corr`. -/
theorem feasibleP5Corr_def : FeasibleP5Corr ch nc pt ξh ξg w V omega α ↔
    ConstraintC12BarCorr ch nc pt w V α ∧ ConstraintC13BarCorr ch nc pt w V α ∧
      ConstraintC14BarCorr ch nc pt w V α ∧ ConstraintC15Corr ch nc pt w V ξh ξg omega ∧
      ConstraintC16 V ∧ ConstraintC17 V ∧ ConstraintC18 pt.η V := Iff.rfl
end P5Defs

section P5OptDefs
variable (VStar : Matrix (Fin M) (Fin M) ℂ) (omegaStar : Fin Q → ℝ) (αStar : Fin (K + 2) → ℝ)
/-- Global optimality predicate for literal paper Problem **P5** (maximization). -/
def IsOptimalP5Paper : Prop := FeasibleP5Paper ch nc pt ξh ξg w VStar omegaStar αStar ∧ ∀ V om α,
  FeasibleP5Paper ch nc pt ξh ξg w V om α →
    objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar
/-- Definitional equivalence for `IsOptimalP5Paper`. -/
theorem isOptimalP5Paper_def : IsOptimalP5Paper ch nc pt ξh ξg w VStar omegaStar αStar ↔
    FeasibleP5Paper ch nc pt ξh ξg w VStar omegaStar αStar ∧ ∀ V om α,
      FeasibleP5Paper ch nc pt ξh ξg w V om α →
      objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar := Iff.rfl
/-- Global optimality predicate for corrected Problem **P5** (maximization). -/
def IsOptimalP5Corr : Prop := FeasibleP5Corr ch nc pt ξh ξg w VStar omegaStar αStar ∧ ∀ V om α,
  FeasibleP5Corr ch nc pt ξh ξg w V om α →
    objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar
/-- Definitional equivalence for `IsOptimalP5Corr`. -/
theorem isOptimalP5Corr_def : IsOptimalP5Corr ch nc pt ξh ξg w VStar omegaStar αStar ↔
    FeasibleP5Corr ch nc pt ξh ξg w VStar omegaStar αStar ∧ ∀ V om α,
      FeasibleP5Corr ch nc pt ξh ξg w V om α →
      objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar := Iff.rfl
end P5OptDefs

/-- Every `FeasibleP5Corr` point satisfies `FeasibleP4Corr` for nonnegative noise variances. -/
theorem feasibleP4Corr_of_feasibleP5Corr {V : Matrix (Fin M) (Fin M) ℂ} {omega : Fin Q → ℝ}
    {α : Fin (K + 2) → ℝ} (hσp : ∀ k : Fin K, 0 ≤ nc.σpSq k) (hσs : 0 ≤ nc.σsSq)
    (hP5 : FeasibleP5Corr ch nc pt ξh ξg w V omega α) :
    FeasibleP4Corr ch nc pt ξh ξg w V omega := by
  obtain ⟨h12, ⟨hα13, h13⟩, ⟨hα14, h14⟩, h15, h16, h17, h18⟩ := hP5
  exact ⟨fun k ↦ by obtain ⟨hα, hle⟩ := h12 k; nlinarith [hσp k],
    by rw [constraintC13Corr_def]; nlinarith, by rw [constraintC14Corr_def]; nlinarith,
    h15, h16, h17, h18⟩

/-- Any `FeasibleP4Corr` point embeds into `FeasibleP5Corr` with zero slack residuals `α = 0`. -/
theorem feasibleP5Corr_zero_of_feasibleP4Corr {V : Matrix (Fin M) (Fin M) ℂ} {omega : Fin Q → ℝ}
    (hP4 : FeasibleP4Corr ch nc pt ξh ξg w V omega) :
    FeasibleP5Corr ch nc pt ξh ξg w V omega 0 := by
  obtain ⟨h12, h13, h14, h15, h16, h17, h18⟩ := hP4
  rw [constraintC13Corr_def] at h13; rw [constraintC14Corr_def] at h14
  exact ⟨fun k ↦ ⟨le_rfl, by simpa only [Pi.zero_apply, add_zero, mul_comm pt.γs] using h12 k⟩,
    ⟨le_rfl, by simpa only [Pi.zero_apply, add_zero, mul_comm pt.γs] using h13⟩,
    ⟨le_rfl, by simpa only [Pi.zero_apply, add_zero, mul_comm pt.γc] using h14⟩,
    h15, h16, h17, h18⟩

section P6Defs
variable (ϑ : Fin M → ℂ) (ω : ℝ)
section P6FeasDefs
variable (V : Matrix (Fin M) (Fin M) ℂ) (omega : Fin Q → ℝ) (α : Fin (K + 2) → ℝ)
/-- Feasibility predicate for literal paper Problem **P6** (SROCR sub-problem). -/
def FeasibleP6Paper : Prop := ConstraintC12BarPaper ch nc pt w V α ∧
  ConstraintC13BarPaper ch nc pt w V α ∧ ConstraintC14BarPaper ch nc pt w V α ∧
  ConstraintC15Paper ch nc pt w V ξh ξg omega ∧ ConstraintC17 V ∧
  ConstraintC18 pt.η V ∧ ConstraintC19 ϑ ω V
/-- Definitional equivalence for `FeasibleP6Paper`. -/
theorem feasibleP6Paper_def : FeasibleP6Paper ch nc pt ξh ξg w ϑ ω V omega α ↔
    ConstraintC12BarPaper ch nc pt w V α ∧ ConstraintC13BarPaper ch nc pt w V α ∧
      ConstraintC14BarPaper ch nc pt w V α ∧ ConstraintC15Paper ch nc pt w V ξh ξg omega ∧
      ConstraintC17 V ∧ ConstraintC18 pt.η V ∧ ConstraintC19 ϑ ω V := Iff.rfl
/-- Feasibility predicate for corrected Problem **P6** (`kappaTildeCorr`, `jvCorr`, `0 ≤ α_k`). -/
def FeasibleP6Corr : Prop := ConstraintC12BarCorr ch nc pt w V α ∧
  ConstraintC13BarCorr ch nc pt w V α ∧ ConstraintC14BarCorr ch nc pt w V α ∧
  ConstraintC15Corr ch nc pt w V ξh ξg omega ∧ ConstraintC17 V ∧
  ConstraintC18 pt.η V ∧ ConstraintC19 ϑ ω V
/-- Definitional equivalence for `FeasibleP6Corr`. -/
theorem feasibleP6Corr_def : FeasibleP6Corr ch nc pt ξh ξg w ϑ ω V omega α ↔
    ConstraintC12BarCorr ch nc pt w V α ∧ ConstraintC13BarCorr ch nc pt w V α ∧
      ConstraintC14BarCorr ch nc pt w V α ∧ ConstraintC15Corr ch nc pt w V ξh ξg omega ∧
      ConstraintC17 V ∧ ConstraintC18 pt.η V ∧ ConstraintC19 ϑ ω V := Iff.rfl
end P6FeasDefs

section P6OptDefs
variable (VStar : Matrix (Fin M) (Fin M) ℂ) (omegaStar : Fin Q → ℝ) (αStar : Fin (K + 2) → ℝ)
/-- Global optimality predicate for literal paper Problem **P6** (maximization). -/
def IsOptimalP6Paper : Prop := FeasibleP6Paper ch nc pt ξh ξg w ϑ ω VStar omegaStar αStar ∧
  ∀ V om α, FeasibleP6Paper ch nc pt ξh ξg w ϑ ω V om α →
    objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar
/-- Definitional equivalence for `IsOptimalP6Paper`. -/
theorem isOptimalP6Paper_def : IsOptimalP6Paper ch nc pt ξh ξg w ϑ ω VStar omegaStar αStar ↔
    FeasibleP6Paper ch nc pt ξh ξg w ϑ ω VStar omegaStar αStar ∧ ∀ V om α,
      FeasibleP6Paper ch nc pt ξh ξg w ϑ ω V om α →
      objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar := Iff.rfl
/-- Global optimality predicate for corrected Problem **P6** (maximization). -/
def IsOptimalP6Corr : Prop := FeasibleP6Corr ch nc pt ξh ξg w ϑ ω VStar omegaStar αStar ∧
  ∀ V om α, FeasibleP6Corr ch nc pt ξh ξg w ϑ ω V om α →
    objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar
/-- Definitional equivalence for `IsOptimalP6Corr`. -/
theorem isOptimalP6Corr_def : IsOptimalP6Corr ch nc pt ξh ξg w ϑ ω VStar omegaStar αStar ↔
    FeasibleP6Corr ch nc pt ξh ξg w ϑ ω VStar omegaStar αStar ∧ ∀ V om α,
      FeasibleP6Corr ch nc pt ξh ξg w ϑ ω V om α →
      objectiveP5 ch nc w V α ≤ objectiveP5 ch nc w VStar αStar := Iff.rfl
end P6OptDefs
end P6Defs
end ReflectionProblems

/-! ### 3. SROCR Spectral Theory and Rank-One Equivalences -/

/-- Largest real eigenvalue $\rho_{\max}(\bm{V})$ of a Hermitian matrix `V` on `Fin M` (`0 < M`). -/
def maxEigenvalue {M : ℕ} (hM : 0 < M) (V : Matrix (Fin M) (Fin M) ℂ) (hV : V.IsHermitian) : ℝ :=
  hV.eigenvalues₀ ⟨0, by simpa using hM⟩
/-- Definitional formula for `maxEigenvalue`. -/
theorem maxEigenvalue_def {M : ℕ} (hM : 0 < M) (V : Matrix (Fin M) (Fin M) ℂ)
    (hV : V.IsHermitian) : maxEigenvalue hM V hV = hV.eigenvalues₀ ⟨0, by simpa using hM⟩ := rfl

private lemma spectral_rayleigh_expansion {M : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V.IsHermitian) (φ : Fin M → ℂ) :
    let b := hV.eigenvectorBasis; let c : Fin M → ℂ := fun j ↦ inner ℂ (b j) (WithLp.toLp 2 φ)
    (star φ ⬝ᵥ (V *ᵥ φ)).re = ∑ j : Fin M, hV.eigenvalues j * ‖c j‖ ^ 2 ∧
      ∑ j : Fin M, ‖c j‖ ^ 2 = l2NormSq φ := by
  let b := hV.eigenvectorBasis; let x : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 φ
  let c : Fin M → ℂ := fun j ↦ inner ℂ (b j) x
  have hinner : star φ ⬝ᵥ (V *ᵥ φ) = inner ℂ x (V.toEuclideanLin x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  refine ⟨?_, ?_⟩
  · rw [hinner]; conv_lhs => rw [(b.sum_repr' x).symm]
    rw [hV.inner_toEuclideanLin_sum_smul_eigenvectorBasis c, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [c, b, x, pow_two, Complex.mul_re]
  · have hnorm : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map]
    rw [PiLp.norm_sq_eq_of_L2] at hnorm
    have hc : ∀ j : Fin M, (b.repr x) j = c j := fun j ↦ b.repr_apply_apply x j
    simp only [hc] at hnorm; rw [hnorm, l2NormSq_def]

private lemma re_trace_eq_sum_eigenvalues {M : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V.IsHermitian) : (V.trace).re = ∑ j : Fin M, hV.eigenvalues j := by
  rw [hV.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _

private lemma maxEigenvalue_eq_eigenvalues_zero {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian) : maxEigenvalue hM V hV =
      hV.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, by simpa using hM⟩) := by
  simp [maxEigenvalue_def, Matrix.IsHermitian.eigenvalues]

/-- For `V.PosSemidef`, every Rayleigh quotient on `l2NormSq φ ≤ 1` is at most `maxEigenvalue`. -/
theorem rayleigh_le_maxEigenvalue_of_posSemidef {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) {φ : Fin M → ℂ} (hφ : l2NormSq φ ≤ 1) :
    (star φ ⬝ᵥ (V *ᵥ φ)).re ≤ maxEigenvalue hM V hV.isHermitian := by
  obtain ⟨hexp, hnorm⟩ := spectral_rayleigh_expansion hV.isHermitian φ
  set b := hV.isHermitian.eigenvectorBasis; set c : Fin M → ℂ := fun j ↦ inner ℂ (b j) _
  have hle_eig (j : Fin M) : hV.isHermitian.eigenvalues j ≤ maxEigenvalue hM V hV.isHermitian :=
    hV.isHermitian.eigenvalues₀_antitone (Nat.zero_le _)
  have hmax_nn : 0 ≤ maxEigenvalue hM V hV.isHermitian := by
    rw [maxEigenvalue_eq_eigenvalues_zero hM hV.isHermitian]; exact hV.eigenvalues_nonneg _
  rw [hexp]
  calc ∑ j : Fin M, hV.isHermitian.eigenvalues j * ‖c j‖ ^ 2
        ≤ ∑ j : Fin M, maxEigenvalue hM V hV.isHermitian * ‖c j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle_eig j) (sq_nonneg _)
    _ = maxEigenvalue hM V hV.isHermitian * l2NormSq φ := by rw [← Finset.mul_sum, hnorm]
    _ ≤ maxEigenvalue hM V hV.isHermitian := by simpa using mul_le_mul_of_nonneg_left hφ hmax_nn

/-- For `V.PosSemidef` (`0 < M`), the largest eigenvalue is bounded above by `(V.trace).re`. -/
theorem maxEigenvalue_le_trace_of_posSemidef {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) :
    maxEigenvalue hM V hV.isHermitian ≤ (V.trace).re := by
  rw [maxEigenvalue_eq_eigenvalues_zero hM hV.isHermitian,
    re_trace_eq_sum_eigenvalues hV.isHermitian]
  exact Finset.single_le_sum (fun j _ ↦ hV.eigenvalues_nonneg j) (Finset.mem_univ _)

/-- Every Hermitian matrix on `Fin M` (`0 < M`) admits a unit vector attaining `maxEigenvalue`. -/
theorem exists_unit_rayleigh_eq_maxEigenvalue {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.IsHermitian) :
    ∃ ϑ : Fin M → ℂ, l2NormSq ϑ = 1 ∧ (star ϑ ⬝ᵥ (V *ᵥ ϑ)).re = maxEigenvalue hM V hV := by
  let i₀ : Fin M := Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, by simpa using hM⟩
  exact ⟨⇑(hV.eigenvectorBasis i₀),
    by rw [l2NormSq_def, hV.eigenvectorBasis.orthonormal.norm_eq_one i₀, one_pow],
    by simpa [maxEigenvalue_eq_eigenvalues_zero hM hV] using (hV.eigenvalues_eq i₀).symm⟩

/-- `maxEigenvalue` is the greatest Rayleigh quotient `(star φ ⬝ᵥ V *ᵥ φ).re` on the unit ball. -/
theorem isGreatest_rayleigh_unitBall_eq_maxEigenvalue {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) :
    IsGreatest ((fun φ : Fin M → ℂ ↦ (star φ ⬝ᵥ (V *ᵥ φ)).re) '' {φ | l2NormSq φ ≤ 1})
      (maxEigenvalue hM V hV.isHermitian) := by
  obtain ⟨ϑ, hunit, hray⟩ := exists_unit_rayleigh_eq_maxEigenvalue hM hV.isHermitian
  exact ⟨⟨ϑ, hunit.le, hray⟩, fun _ ⟨_, hφ, heq⟩ ↦
    heq ▸ rayleigh_le_maxEigenvalue_of_posSemidef hM hV hφ⟩

/-- For any `V.PosSemidef` and `l2NormSq φ ≤ 1`, `(star φ ⬝ᵥ (V *ᵥ φ)).re ≤ (V.trace).re`. -/
theorem rayleigh_le_trace_of_posSemidef {M : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V.PosSemidef) {φ : Fin M → ℂ} (hφ : l2NormSq φ ≤ 1) :
    (star φ ⬝ᵥ (V *ᵥ φ)).re ≤ (V.trace).re := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Matrix.trace]
  · exact (rayleigh_le_maxEigenvalue_of_posSemidef hM hV hφ).trans
      (maxEigenvalue_le_trace_of_posSemidef hM hV)

/-- If `V.PosSemidef`, `l2NormSq ϑ ≤ 1`, and `ConstraintC19 ϑ 1 V` holds, then `V.rank ≤ 1`. -/
theorem rank_le_one_of_constraintC19_one {M : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V.PosSemidef) {ϑ : Fin M → ℂ} (hϑ : l2NormSq ϑ ≤ 1)
    (hC19 : ConstraintC19 ϑ 1 V) : V.rank ≤ 1 := by
  obtain ⟨hexp, hnorm⟩ := spectral_rayleigh_expansion hV.isHermitian ϑ
  set b := hV.isHermitian.eigenvectorBasis; set c : Fin M → ℂ := fun j ↦ inner ℂ (b j) _
  rw [constraintC19_def, one_mul, re_trace_eq_sum_eigenvalues hV.isHermitian, hexp] at hC19
  have hc_le (j : Fin M) : ‖c j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖c i‖) (Finset.mem_univ j)).trans (hnorm.trans_le hϑ)
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ hV.isHermitian.eigenvalues j * (1 - ‖c j‖ ^ 2) := fun j _ ↦
    mul_nonneg (hV.eigenvalues_nonneg j) (sub_nonneg.mpr (hc_le j))
  have hsum_le0 : ∑ j : Fin M, hV.isHermitian.eigenvalues j * (1 - ‖c j‖ ^ 2) ≤ 0 := by
    have hdiff : ∑ j : Fin M, hV.isHermitian.eigenvalues j * (1 - ‖c j‖ ^ 2) =
        ∑ j : Fin M, hV.isHermitian.eigenvalues j -
          ∑ j : Fin M, hV.isHermitian.eigenvalues j * ‖c j‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
    (le_antisymm hsum_le0 (Finset.sum_nonneg hterm_nn))
  rw [hV.isHermitian.rank_eq_card_non_zero_eigs]
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ↦ ?_⟩; by_contra hne
  have hjne : j₁ ≠ j₂ := fun h ↦ hne (Subtype.ext h)
  have hsq1 (j : Fin M) (hj : hV.isHermitian.eigenvalues j ≠ 0) : ‖c j‖ ^ 2 = 1 := by
    rcases mul_eq_zero.mp (hall j (Finset.mem_univ j)) with h0 | h0
    · exact False.elim (hj h0)
    · linarith
  have htwo : ‖c j₁‖ ^ 2 + ‖c j₂‖ ^ 2 ≤ ∑ j : Fin M, ‖c j‖ ^ 2 :=
    (Finset.sum_pair hjne).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖c j‖)
  linarith [hsq1 j₁ hj₁, hsq1 j₂ hj₂]

/-- For `0 < M` and `V.PosSemidef`, `V.rank ≤ 1` iff some unit `ϑ` satisfies `ConstraintC19`. -/
theorem rank_le_one_iff_exists_unit_constraintC19_one {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) :
    V.rank ≤ 1 ↔ ∃ ϑ : Fin M → ℂ, l2NormSq ϑ = 1 ∧ ConstraintC19 ϑ 1 V := by
  refine ⟨fun hrank ↦ ?_, fun ⟨ϑ, hunit, hC19⟩ ↦ rank_le_one_of_constraintC19_one hV hunit.le hC19⟩
  obtain ⟨v, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hV hrank
  by_cases hv : v = 0
  · subst hv; refine ⟨fun i ↦ if i = ⟨0, hM⟩ then 1 else 0, ?_, ?_⟩
    · rw [l2NormSq_eq_sum]
      have hs : ∀ x : Fin M, ‖if x = ⟨0, hM⟩ then (1 : ℂ) else 0‖ ^ 2 =
          if x = ⟨0, hM⟩ then (1 : ℝ) else 0 := fun x ↦ by by_cases hx : x = ⟨0, hM⟩ <;> simp [hx]
      simp [hs]
    · rw [constraintC19_def]; simp [outerProd_apply, Matrix.trace, Matrix.mulVec, dotProduct]
  · let r : ℝ := ‖WithLp.toLp 2 v‖
    have hrpos : 0 < r := norm_pos_iff.mpr (mt (congrArg WithLp.ofLp) hv)
    let ϑ : Fin M → ℂ := (r⁻¹ : ℂ) • v; have hr2 : l2NormSq v = r ^ 2 := rfl
    have hunit : l2NormSq ϑ = 1 := by
      rw [l2NormSq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hr2]
      field_simp [hrpos.ne']
    refine ⟨ϑ, hunit, ?_⟩
    rw [constraintC19_def, one_mul, re_trace_outerProd, re_dotProduct_outerProd_mulVec]
    have hdot : star v ⬝ᵥ ϑ = (r : ℂ) := by
      rw [dotProduct_smul, smul_eq_mul, ← ofReal_l2NormSq, hr2]; push_cast
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'; field_simp [hrc]
    rw [hdot, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hr2]

private lemma constraintC16_of_posSemidef_rank_le_one_ne_zero {M : ℕ}
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) (hrank : V.rank ≤ 1) (hVne : V ≠ 0) :
    ConstraintC16 V := by
  obtain ⟨v, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hV hrank
  refine outerProd_rank_eq_one fun hv ↦ hVne ?_; subst hv; ext i j; simp

/-- For `0 < M` and nonzero `V.PosSemidef`, `ConstraintC16 V` iff `maxEigenvalue = (V.trace).re`. -/
theorem constraintC16_iff_maxEigenvalue_eq_trace {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) (hVne : V ≠ 0) :
    ConstraintC16 V ↔ maxEigenvalue hM V hV.isHermitian = (V.trace).re := by
  constructor
  · intro hC16
    obtain ⟨ϑ, hunit, hC19⟩ := (rank_le_one_iff_exists_unit_constraintC19_one hM hV).mp hC16.le
    rw [constraintC19_def, one_mul] at hC19
    exact le_antisymm (maxEigenvalue_le_trace_of_posSemidef hM hV)
      (hC19.trans (rayleigh_le_maxEigenvalue_of_posSemidef hM hV hunit.le))
  · intro heq
    obtain ⟨ϑ, hunit, hray⟩ := exists_unit_rayleigh_eq_maxEigenvalue hM hV.isHermitian
    have hC19 : ConstraintC19 ϑ 1 V := by rw [constraintC19_def, one_mul, hray, heq]
    exact constraintC16_of_posSemidef_rank_le_one_ne_zero hV
      (rank_le_one_of_constraintC19_one hV hunit.le hC19) hVne

/-- For `0 < M` and nonzero `V.PosSemidef`, `ConstraintC16 V` iff `(V.trace).re` is the greatest
Rayleigh quotient `(star φ ⬝ᵥ (V *ᵥ φ)).re` on `{φ | l2NormSq φ ≤ 1}`. -/
theorem constraintC16_iff_isGreatest_rayleigh_eq_trace {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) (hVne : V ≠ 0) :
    ConstraintC16 V ↔
      IsGreatest ((fun φ : Fin M → ℂ ↦ (star φ ⬝ᵥ (V *ᵥ φ)).re) '' {φ | l2NormSq φ ≤ 1})
        (V.trace).re := by
  have hmax := isGreatest_rayleigh_unitBall_eq_maxEigenvalue hM hV
  rw [constraintC16_iff_maxEigenvalue_eq_trace hM hV hVne]
  exact ⟨fun h ↦ h ▸ hmax, fun h ↦ hmax.unique h⟩

/-- At `ω = 1` and `l2NormSq ϑ ≤ 1`, any nonzero `FeasibleP6Corr` matrix `V` is `FeasibleP5Corr`. -/
theorem feasibleP5Corr_of_feasibleP6Corr_one {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ)
    {ϑ : Fin M → ℂ} {V : Matrix (Fin M) (Fin M) ℂ} {omega : Fin Q → ℝ} {α : Fin (K + 2) → ℝ}
    (hVne : V ≠ 0) (hϑ : l2NormSq ϑ ≤ 1)
    (hP6 : FeasibleP6Corr ch nc pt ξh ξg w ϑ 1 V omega α) :
    FeasibleP5Corr ch nc pt ξh ξg w V omega α := by
  obtain ⟨h12, h13, h14, h15, h17, h18, h19⟩ := hP6
  exact ⟨h12, h13, h14, h15, constraintC16_of_posSemidef_rank_le_one_ne_zero h17
    (rank_le_one_of_constraintC19_one h17 hϑ h19) hVne, h17, h18⟩

/-- SROCR penalty-parameter update $\min(\varphi(\bm{V})/\mathrm{Tr}(\bm{V}) + \delta, 1)$. -/
def stepSizeUpdate {M : ℕ} (hM : 0 < M) (V : Matrix (Fin M) (Fin M) ℂ)
    (hV : V.IsHermitian) (δ : ℝ) : ℝ := min (maxEigenvalue hM V hV / (V.trace).re + δ) 1
/-- Definitional formula for `stepSizeUpdate`. -/
theorem stepSizeUpdate_def {M : ℕ} (hM : 0 < M) (V : Matrix (Fin M) (Fin M) ℂ)
    (hV : V.IsHermitian) (δ : ℝ) :
    stepSizeUpdate hM V hV δ = min (maxEigenvalue hM V hV / (V.trace).re + δ) 1 := rfl

/-- For `V.PosSemidef` and `0 ≤ δ`, `stepSizeUpdate` lies in `[0, 1]` and dominates
`maxEigenvalue / (V.trace).re`. -/
theorem stepSizeUpdate_nonneg_and_le_one {M : ℕ} (hM : 0 < M)
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ stepSizeUpdate hM V hV.isHermitian δ ∧ stepSizeUpdate hM V hV.isHermitian δ ≤ 1 ∧
      maxEigenvalue hM V hV.isHermitian / (V.trace).re ≤
        stepSizeUpdate hM V hV.isHermitian δ := by
  have hmax_nn : 0 ≤ maxEigenvalue hM V hV.isHermitian := by
    rw [maxEigenvalue_eq_eigenvalues_zero hM hV.isHermitian]; exact hV.eigenvalues_nonneg _
  have htr_nn : 0 ≤ (V.trace).re := (RCLike.nonneg_iff.mp hV.trace_nonneg).1
  have hdiv_le1 : maxEigenvalue hM V hV.isHermitian / (V.trace).re ≤ 1 := by
    rcases htr_nn.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr (maxEigenvalue_le_trace_of_posSemidef hM hV)
  rw [stepSizeUpdate_def]
  exact ⟨le_min (add_nonneg (div_nonneg hmax_nn htr_nn) hδ) zero_le_one, min_le_right _ _,
    le_min (le_add_of_nonneg_right hδ) hdiv_le1⟩

/-- If `(w, v)` satisfies `ConstraintC1`, `ConstraintC2JointBall`, `ConstraintC3`, `ConstraintC4`,
and `ConstraintC5` with `0 < pt.γc`, then `v ≠ 0` and any `IsOptimalP4Corr` reflection solution
`V` achieves `objectiveP4` no larger than `outerProd v`. -/
theorem objectiveP4_le_of_isOptimalP4Corr {N M K Q : ℕ} (hN : 0 < N)
    {ch : ChannelWeights N M K Q} {nc : NoiseVariances K Q} {pt : PowerThresholds}
    {ξh ξg : Fin Q → ℝ} {w : Fin N → ℂ} {v : Fin M → ℂ}
    {V : Matrix (Fin M) (Fin M) ℂ} {omega : Fin Q → ℝ}
    (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2)
    (hC1 : ConstraintC1 ch nc pt w v) (hC2J : ConstraintC2JointBall ch nc pt ξh ξg w v)
    (hC3 : ConstraintC3 ch nc pt w v) (hC4 : ConstraintC4 ch nc pt w v)
    (hC5 : ConstraintC5 pt.η v)
    (hP4_opt : IsOptimalP4Corr ch nc pt ξh ξg w V omega) :
    objectiveP4 ch nc w V ≤ objectiveP4 ch nc w (outerProd v) := by
  have hv : v ≠ 0 := by
    intro hv0; subst hv0; rw [constraintC4_def, suSecondarySnr_def, reflectionDiag_def] at hC4
    have hd0 : Matrix.diagonal (0 : Fin M → ℂ) = 0 := Matrix.diagonal_zero
    rw [hd0, Matrix.zero_mulVec, dotProduct_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_div] at hC4
    linarith [hC4]
  obtain ⟨om₀, hC15⟩ :=
    (constraintC2JointBall_iff_constraintC15Corr ch nc pt w ξh ξg hN v hσe hσI hξ).mp hC2J
  have hfeas0 : FeasibleP4Corr ch nc pt ξh ξg w (outerProd v) om₀ :=
    ⟨(constraintC12Corr_outerProd_iff ch nc pt w v hσp hσI).mpr hC1,
      (constraintC13Corr_outerProd_iff ch nc pt w v hσs hσI).mpr hC3,
      (constraintC14Corr_outerProd_iff ch nc pt w v hσs hσI).mpr hC4,
      hC15, outerProd_rank_eq_one hv, outerProd_posSemidef v,
      (constraintC18_outerProd_iff hη v).mpr hC5⟩
  exact hP4_opt.2 (outerProd v) om₀ hfeas0

end Papers.arxiv_2304_02398
