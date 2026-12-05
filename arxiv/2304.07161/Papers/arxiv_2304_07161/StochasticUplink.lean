module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.ComplexGaussian
public import Papers.arxiv_2304_07161.StochasticChannel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uplink LSFD SINR Derivations and Power Consumption Identities

Formalizes Section II-B4 (uplink two-layer LSFD use-and-then-forget SINR moment derivations) and
Section II-C (per-AP, backhaul, and total power consumption identities together with the mode
indicator swap counterexample for `\eqref{eq:Sx}`) of Mohammadi, Vu, Ngo, and Matthaiou,
*Network-Assisted Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies*
(`arXiv:2304.07161v1`).

## Main declarations

- **Uplink LSFD use-and-then-forget derivation**: `ULCoherenceBlock`, `canonicalULCoherenceBlock`,
  `ulCoherenceBlock_nonempty`, `ul_desired_signal_sq_eq`, `ul_bu_plus_mui_moment`,
  `ul_inter_ap_cli_moment`, `ul_effective_noise_moment`, `ul_use_and_forget_sinr_eq`.
- **Power consumption identities**: `apPowerPiecewise_eq_apPowerPoly`,
  `backhaulPower_eq_sum_repaired`, `backhaulRateSx_eq_repaired_iff`, `totalPower_eq_sum_components`,
  `exists_backhaulPowerFromSx_ne_backhaulPower`.

## Source correspondence & formalization notes

Section II-B4 (`\eqref{eq:SINRulell}`) and Section II-C (`\eqref{eq:Pm}`–`\eqref{PbhvFD}`) of
`arXiv:2304.07161v1` (`ArXiv.tex`). Proves an explicit
genuine-carrier counterexample (`exists_backhaulPowerFromSx_ne_backhaulPower`) for the swapped AP
mode indicators in `\eqref{eq:Sx}`, its exact agreement characterization
(`backhaulRateSx_eq_repaired_iff`), and the repaired total power identity; see
`Papers/arxiv_2304_07161/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_07161

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix

noncomputable section

/-! ### 1. Bilinear Gaussian `L^2` Helpers and Uplink LSFD Moment Derivation (Section II-B4) -/

section UplinkDerivation

private lemma holderTriple_6_6_3 : ENNReal.HolderTriple 6 6 3 := ⟨by
  rw [← two_mul, show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

private lemma holderTriple_3_6_2 : ENNReal.HolderTriple 3 6 2 := ⟨by
  have h3 : (3 : ℝ≥0∞)⁻¹ = 2 * 6⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [h3, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
    show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

private lemma memLp_two_bilinear_proper {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Ω → ι → ℂ} {Z : Ω → (ι × κ) → ℂ} {v : Ω → κ → ℂ} {γ₁ β γ₂ : ℝ}
    (hu : HasLaw u (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P)
    (hv : HasLaw v (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) :
    MemLp (fun ω ↦ ∑ i : ι, ∑ j : κ, star (u ω i) * Z ω (i, j) * star (v ω j)) 2 P := by
  have := holderTriple_6_6_3; have := holderTriple_3_6_2
  refine memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ ?_
  have hu' : MemLp (fun ω ↦ star (u ω i)) 6 P := (memLp_eval_proper 6 (by simp) hu i).star
  have hv' : MemLp (fun ω ↦ star (v ω j)) 6 P := (memLp_eval_proper 6 (by simp) hv j).star
  have h12 : MemLp (fun ω ↦ star (u ω i) * Z ω (i, j)) 3 P :=
    hu'.fun_mul (memLp_eval_proper 6 (by simp) hZ (i, j))
  exact h12.fun_mul hv'

/-- Concrete stochastic coherence-block channel ensemble for uplink user `\ell` (Section II-B4):
uplink estimates `\hat{g}_{m\ell}^{\ul}`, estimation errors `\tilde{g}_{m\ell}^{\ul}`,
interfering UL channels `g_{mq}^{\ul}`, inter-AP CLI matrices `Z_{mi}`, DL estimates
`\hat{g}_{ik}^{\dl}`, and receiver AWGN vectors `w_m^{\ul}`. -/
structure ULCoherenceBlock (d : CellFreeDimensions) (c : ChannelStatistics d)
    (l : Fin d.numULUsers) where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable space structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure `P`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  [isProb : IsProbabilityMeasure P]
  /-- Uplink MMSE channel estimate `\hat{g}_{m\ell}^{\ul} \in \mathbb{C}^N`. -/
  gHatUL : Fin d.numAPs → Ω → Fin d.numAntennas → ℂ
  /-- Uplink estimation error `\tilde{g}_{m\ell}^{\ul} \in \mathbb{C}^N`. -/
  gTildeUL : Fin d.numAPs → Ω → Fin d.numAntennas → ℂ
  /-- Other UL user channels `g_{mq}^{\ul} \in \mathbb{C}^N` (used for `q ≠ \ell`). -/
  gOtherUL : Fin d.numAPs → Fin d.numULUsers → Ω → Fin d.numAntennas → ℂ
  /-- Inter-AP CLI channel matrices `Z_{mi} \in \mathbb{C}^{N \times N}` (flattened). -/
  zAP : Fin d.numAPs → Fin d.numAPs → Ω → (Fin d.numAntennas × Fin d.numAntennas) → ℂ
  /-- DL MMSE channel estimates `\hat{g}_{ik}^{\dl} \in \mathbb{C}^N`. -/
  gHatDL : Fin d.numAPs → Fin d.numDLUsers → Ω → Fin d.numAntennas → ℂ
  /-- Receiver AWGN vector `w_m^{\ul} \in \mathbb{C}^N`. -/
  wUL : Fin d.numAPs → Ω → Fin d.numAntennas → ℂ
  /-- Marginal law `\hat{g}_{m\ell}^{\ul} ~ CN(0, \gamma_{m\ell}^{\ul} I_N)`. -/
  law_gHatUL : ∀ m, HasLaw (gHatUL m) (properComplexGaussianMeasure 0 ((gammaUL c m l : ℂ) • 1)) P
  /-- Marginal law
  `\tilde{g}_{m\ell}^{\ul} ~ CN(0, (\beta_{m\ell}^{\ul} - \gamma_{m\ell}^{\ul}) I_N)`. -/
  law_gTildeUL : ∀ m,
    HasLaw (gTildeUL m)
      (properComplexGaussianMeasure 0 (((c.betaUL m l - gammaUL c m l : ℝ) : ℂ) • 1)) P
  /-- Marginal law `g_{mq}^{\ul} ~ CN(0, \beta_{mq}^{\ul} I_N)`. -/
  law_gOtherUL : ∀ m q,
    HasLaw (gOtherUL m q) (properComplexGaussianMeasure 0 ((c.betaUL m q : ℂ) • 1)) P
  /-- Marginal law `Z_{mi} ~ CN(0, \beta_{mi} I_{N^2})`. -/
  law_zAP : ∀ m i,
    HasLaw (zAP m i) (properComplexGaussianMeasure 0 ((c.betaAP m i : ℂ) • 1)) P
  /-- Marginal law `\hat{g}_{ik}^{\dl} ~ CN(0, \gamma_{ik}^{\dl} I_N)`. -/
  law_gHatDL : ∀ i k,
    HasLaw (gHatDL i k) (properComplexGaussianMeasure 0 ((gammaDL c i k : ℂ) • 1)) P
  /-- Marginal law `w_m^{\ul} ~ CN(0, I_N)`. -/
  law_wUL : ∀ m, HasLaw (wUL m) (properComplexGaussianMeasure 0 (((1 : ℝ) : ℂ) • 1)) P
  /-- Independence of `\hat{g}_{m\ell}^{\ul}` and `\tilde{g}_{m\ell}^{\ul}`. -/
  indep_hat_tilde : ∀ m, IndepFun (gHatUL m) (gTildeUL m) P
  /-- Independence of `\hat{g}_{m\ell}^{\ul}` and `g_{mq}^{\ul}` for `q ≠ \ell`. -/
  indep_hat_other : ∀ m q, q ≠ l → IndepFun (gHatUL m) (gOtherUL m q) P
  /-- Independence of `\hat{g}_{m\ell}^{\ul}` and `w_m^{\ul}`. -/
  indep_hat_noise : ∀ m, IndepFun (gHatUL m) (wUL m) P
  /-- Independence of `\hat{g}_{m\ell}^{\ul}` and `\hat{g}_{ik}^{\dl}`. -/
  indep_hatUL_hatDL : ∀ m i k, IndepFun (gHatUL m) (gHatDL i k) P
  /-- Independence of `(\hat{g}_{m\ell}^{\ul}, \hat{g}_{ik}^{\dl})` and `Z_{mi}`. -/
  indep_hats_zAP : ∀ m i k, IndepFun (fun ω ↦ (gHatUL m ω, gHatDL i k ω)) (zAP m i) P
  /-- Mutual independence across APs `m` of the UL local channel and noise block. -/
  indep_AP_ul :
    iIndepFun (fun m ω ↦ ((gHatUL m ω, gTildeUL m ω), (fun q ↦ gOtherUL m q ω, wUL m ω))) P
  /-- Mutual independence across `(m, i)` of the inter-AP CLI matrices `Z_{mi}`. -/
  indep_zAP_block : iIndepFun (fun p : Fin d.numAPs × Fin d.numAPs ↦ zAP p.1 p.2) P
  /-- Independence of the full `Z` matrix family from `(gHatUL, gHatDL)`. -/
  indep_zAP_from_hats :
    IndepFun (fun ω ↦ (fun m ↦ gHatUL m ω, fun i k ↦ gHatDL i k ω)) (fun ω m i ↦ zAP m i ω) P

attribute [local instance] ULCoherenceBlock.mΩ ULCoherenceBlock.isProb

/-- Canonical product proper-complex-Gaussian probability space instantiating `ULCoherenceBlock`
for arbitrary network dimensions and channel statistics. -/
def canonicalULCoherenceBlock (d : CellFreeDimensions) (c : ChannelStatistics d)
    (l : Fin d.numULUsers) : ULCoherenceBlock d c l := by
  let Vec := Fin d.numAntennas → ℂ
  let Mat := (Fin d.numAntennas × Fin d.numAntennas) → ℂ
  let APBlock := (Vec × Vec) × ((Fin d.numULUsers → Vec) × Vec)
  let DLBlock := Fin d.numAPs × Fin d.numDLUsers → Vec
  let ZBlock := Fin d.numAPs × Fin d.numAPs → Mat
  let Sample := ((Fin d.numAPs → APBlock) × DLBlock) × ZBlock
  let μHatUL (m : Fin d.numAPs) : Measure Vec :=
    properComplexGaussianMeasure 0 ((gammaUL c m l : ℂ) • 1)
  let μTildeUL (m : Fin d.numAPs) : Measure Vec :=
    properComplexGaussianMeasure 0 (((c.betaUL m l - gammaUL c m l : ℝ) : ℂ) • 1)
  let μOtherUL (m : Fin d.numAPs) (q : Fin d.numULUsers) : Measure Vec :=
    properComplexGaussianMeasure 0 ((c.betaUL m q : ℂ) • 1)
  let μW (_ : Fin d.numAPs) : Measure Vec := properComplexGaussianMeasure 0 (((1 : ℝ) : ℂ) • 1)
  let μAP (m : Fin d.numAPs) : Measure APBlock :=
    ((μHatUL m).prod (μTildeUL m)).prod ((Measure.pi (μOtherUL m)).prod (μW m))
  let μDL (p : Fin d.numAPs × Fin d.numDLUsers) : Measure Vec :=
    properComplexGaussianMeasure 0 ((gammaDL c p.1 p.2 : ℂ) • 1)
  let μZ (p : Fin d.numAPs × Fin d.numAPs) : Measure Mat :=
    properComplexGaussianMeasure 0 ((c.betaAP p.1 p.2 : ℂ) • 1)
  let P : Measure Sample := ((Measure.pi μAP).prod (Measure.pi μDL)).prod (Measure.pi μZ)
  have hmp11 : MeasurePreserving (fun ω : Sample ↦ ω.1.1) P (Measure.pi μAP) :=
    MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_fst
  have hmp12 : MeasurePreserving (fun ω : Sample ↦ ω.1.2) P (Measure.pi μDL) :=
    MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_fst
  have hmpAP (m : Fin d.numAPs) : MeasurePreserving (fun ω : Sample ↦ ω.1.1 m) P (μAP m) :=
    (measurePreserving_eval μAP m).comp hmp11
  refine
    { Ω := Sample, P := P
      gHatUL := fun m ω ↦ (ω.1.1 m).1.1
      gTildeUL := fun m ω ↦ (ω.1.1 m).1.2
      gOtherUL := fun m q ω ↦ (ω.1.1 m).2.1 q
      zAP := fun m i ω ↦ ω.2 (m, i)
      gHatDL := fun i k ω ↦ ω.1.2 (i, k)
      wUL := fun m ω ↦ (ω.1.1 m).2.2
      law_gHatUL := fun m ↦ MeasureTheory.measurePreserving_fst.hasLaw.fun_comp
        (MeasureTheory.measurePreserving_fst.hasLaw.fun_comp (hmpAP m).hasLaw)
      law_gTildeUL := fun m ↦ MeasureTheory.measurePreserving_snd.hasLaw.fun_comp
        (MeasureTheory.measurePreserving_fst.hasLaw.fun_comp (hmpAP m).hasLaw)
      law_gOtherUL := fun m q ↦ (hasLaw_eval_pi_measure (μOtherUL m) q).fun_comp
        (MeasureTheory.measurePreserving_fst.hasLaw.fun_comp
          (MeasureTheory.measurePreserving_snd.hasLaw.fun_comp (hmpAP m).hasLaw))
      law_zAP := fun m i ↦
        (hasLaw_eval_pi_measure μZ (m, i)).fun_comp MeasureTheory.measurePreserving_snd.hasLaw
      law_gHatDL := fun i k ↦ (hasLaw_eval_pi_measure μDL (i, k)).fun_comp hmp12.hasLaw
      law_wUL := fun m ↦ MeasureTheory.measurePreserving_snd.hasLaw.fun_comp
        (MeasureTheory.measurePreserving_snd.hasLaw.fun_comp (hmpAP m).hasLaw)
      indep_hat_tilde := fun m ↦ indepFun_of_measurePreserving
        (MeasureTheory.measurePreserving_fst.comp (hmpAP m)) measurable_fst measurable_snd
        (indepFun_prod measurable_id measurable_id)
      indep_hat_other := fun m q _ ↦ indepFun_of_measurePreserving (hmpAP m)
        (measurable_fst.comp measurable_fst)
        ((measurable_pi_apply q).comp (measurable_fst.comp measurable_snd))
        (indepFun_prod measurable_fst ((measurable_pi_apply q).comp measurable_fst))
      indep_hat_noise := fun m ↦ indepFun_of_measurePreserving (hmpAP m)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_snd)
        (indepFun_prod measurable_fst measurable_snd)
      indep_hatUL_hatDL := fun m i k ↦ indepFun_of_measurePreserving
        MeasureTheory.measurePreserving_fst
        (f := fun x : (Fin d.numAPs → APBlock) × DLBlock ↦ (x.1 m).1.1)
        (g := fun x : (Fin d.numAPs → APBlock) × DLBlock ↦ x.2 (i, k))
        (by dsimp only [APBlock, DLBlock, Vec]; fun_prop)
        (by dsimp only [APBlock, DLBlock, Vec]; fun_prop)
        (indepFun_prod
          (X := fun a : Fin d.numAPs → APBlock ↦ (a m).1.1)
          (Y := fun b : DLBlock ↦ b (i, k))
          (by dsimp only [APBlock, Vec]; fun_prop)
          (by dsimp only [DLBlock, Vec]; fun_prop))
      indep_hats_zAP := fun m i k ↦ indepFun_prod
        (X := fun x : (Fin d.numAPs → APBlock) × DLBlock ↦ ((x.1 m).1.1, x.2 (i, k)))
        (Y := fun z : ZBlock ↦ z (m, i))
        (by dsimp only [APBlock, DLBlock, Vec]; fun_prop)
        (by dsimp only [ZBlock, Mat]; fun_prop)
      indep_AP_ul := iIndepFun_of_measurePreserving hmp11 (fun m ↦ measurable_pi_apply m)
        (iIndepFun_pi fun _ ↦ aemeasurable_id)
      indep_zAP_block := iIndepFun_of_measurePreserving MeasureTheory.measurePreserving_snd
        (fun p ↦ measurable_pi_apply p) (iIndepFun_pi fun _ ↦ aemeasurable_id)
      indep_zAP_from_hats := indepFun_prod
        (X := fun x : (Fin d.numAPs → APBlock) × DLBlock ↦
          (fun m ↦ (x.1 m).1.1, fun i k ↦ x.2 (i, k)))
        (Y := fun z : ZBlock ↦ fun m i ↦ z (m, i))
        (by dsimp only [APBlock, DLBlock, Vec]; fun_prop)
        (by dsimp only [ZBlock, Mat]; fun_prop) }

/-- Every uplink coherence-block channel ensemble is inhabited by the canonical product
proper-complex-Gaussian probability space. -/
theorem ulCoherenceBlock_nonempty (d : CellFreeDimensions) (c : ChannelStatistics d)
    (l : Fin d.numULUsers) : Nonempty (ULCoherenceBlock d c l) :=
  ⟨canonicalULCoherenceBlock d c l⟩

/-- Uplink desired signal squared mean equals `N \cdot ulSignalNum c x l`
(`\eqref{eq:SINRulell}`). -/
theorem ul_desired_signal_sq_eq {d : CellFreeDimensions} {c : ChannelStatistics d}
    {l : Fin d.numULUsers} (B : ULCoherenceBlock d c l) (x : NAFDVariables d) :
    ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
        ∫ ω, (∑ m : Fin d.numAPs,
          ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
            ∑ n : Fin d.numAntennas, (B.gHatUL m ω n + B.gTildeUL m ω n) *
              star (B.gHatUL m ω n)) ∂B.P‖ ^ 2 =
      (d.numAntennas : ℝ) * ulSignalNum c x l := by
  have hm (m : Fin d.numAPs) := integral_inner_self_plus_indep (B.law_gHatUL m) (B.law_gTildeUL m)
    (B.indep_hat_tilde m) (gammaUL_nonneg c m l)
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hm m).1.const_mul _]
  have hper (m : Fin d.numAPs) :
      ∫ ω, ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
          ∑ n, (B.gHatUL m ω n + B.gTildeUL m ω n) * star (B.gHatUL m ω n) ∂B.P =
        ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l *
          (d.numAntennas : ℝ) * gammaUL c m l : ℝ) : ℂ) := by
    rw [integral_const_mul, (hm m).2, Fintype.card_fin]; push_cast; ring
  simp_rw [hper]
  have hcast :
      ((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
        ∑ m, ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l *
          (d.numAntennas : ℝ) * gammaUL c m l : ℝ) : ℂ) =
        (((d.numAntennas : ℝ) * Real.sqrt c.ulMaxPower *
          ∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    Real.sq_sqrt c.ulMaxPower_pos.le, ulSignalNum_def]; ring

/-- Uplink beamforming uncertainty plus multi-UL-user interference second moment equals
`N \rho_u \sum_m \sum_q b_m \varsigma_q \alpha_{m\ell}^2 \beta_{mq}^{\ul} \gamma_{m\ell}^{\ul}`
(`\eqref{eq:SINRulell}`). -/
theorem ul_bu_plus_mui_moment {d : CellFreeDimensions} {c : ChannelStatistics d}
    {l : Fin d.numULUsers} (B : ULCoherenceBlock d c l) (x : NAFDVariables d)
    (hb : ∀ m, 0 ≤ x.b m) (hvar : ∀ q, 0 ≤ x.varsigma q) :
    (∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
        ∑ m : Fin d.numAPs, ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
          ((∑ n : Fin d.numAntennas, (B.gHatUL m ω n + B.gTildeUL m ω n) *
              star (B.gHatUL m ω n)) - ((d.numAntennas : ℝ) * gammaUL c m l : ℂ))‖ ^ 2 ∂B.P) +
      ∑ q ∈ Finset.univ.erase l,
        ∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
          ∑ m : Fin d.numAPs, ((Real.sqrt (x.b m * x.varsigma q) * x.alpha m l : ℝ) : ℂ) *
            ∑ n : Fin d.numAntennas, B.gOtherUL m q ω n * star (B.gHatUL m ω n)‖ ^ 2 ∂B.P =
      (d.numAntennas : ℝ) * c.ulMaxPower *
        ∑ m : Fin d.numAPs, ∑ q : Fin d.numULUsers,
          x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l := by
  let APDom := ((Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ)) ×
    ((Fin d.numULUsers → Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ))
  have hbu :
      ∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
          ∑ m, ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
            ((∑ n, (B.gHatUL m ω n + B.gTildeUL m ω n) * star (B.gHatUL m ω n)) -
              ((d.numAntennas : ℝ) * gammaUL c m l : ℂ))‖ ^ 2 ∂B.P =
        (d.numAntennas : ℝ) * c.ulMaxPower *
          ∑ m, x.b m * x.varsigma l * (x.alpha m l) ^ 2 * c.betaUL m l * gammaUL c m l := by
    let X (m : Fin d.numAPs) (ω : B.Ω) : ℂ :=
      ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
        ((∑ n, (B.gHatUL m ω n + B.gTildeUL m ω n) * star (B.gHatUL m ω n)) -
          ((d.numAntennas : ℝ) * gammaUL c m l : ℂ))
    have hmemX (m : Fin d.numAPs) : MemLp (X m) 2 B.P := by
      have h12 : MemLp (fun ω ↦ (∑ n, B.gHatUL m ω n * star (B.gHatUL m ω n)) +
          ∑ n, B.gTildeUL m ω n * star (B.gHatUL m ω n)) 2 B.P :=
        (memLp_two_inner_proper (B.law_gHatUL m) (B.law_gHatUL m)).add
          (memLp_two_inner_proper (B.law_gTildeUL m) (B.law_gHatUL m))
      have heq : (fun ω ↦ ∑ n, (B.gHatUL m ω n + B.gTildeUL m ω n) * star (B.gHatUL m ω n)) =
          fun ω ↦ (∑ n, B.gHatUL m ω n * star (B.gHatUL m ω n)) +
            ∑ n, B.gTildeUL m ω n * star (B.gHatUL m ω n) :=
        funext fun _ ↦ by simp_rw [add_mul, Finset.sum_add_distrib]
      have hsub : MemLp (fun ω ↦ (∑ n, (B.gHatUL m ω n + B.gTildeUL m ω n) *
          star (B.gHatUL m ω n)) - ((d.numAntennas : ℝ) * gammaUL c m l : ℂ)) 2 B.P :=
        (heq ▸ h12).sub (memLp_const _)
      exact hsub.const_mul _
    have hmeanX (m : Fin d.numAPs) : ∫ ω, X m ω ∂B.P = 0 := by
      have hm := integral_inner_self_plus_indep (B.law_gHatUL m) (B.law_gTildeUL m)
        (B.indep_hat_tilde m) (gammaUL_nonneg c m l)
      simp only [X]; rw [integral_const_mul, integral_sub hm.1 (integrable_const _), hm.2,
        integral_const, probReal_univ, one_smul, Fintype.card_fin, sub_self, mul_zero]
    have hindX (m₁ m₂ : Fin d.numAPs) (hm : m₁ ≠ m₂) : IndepFun (X m₁) (X m₂) B.P :=
      (B.indep_AP_ul.indepFun hm).comp
        (φ := fun p : APDom ↦ ((Real.sqrt (x.b m₁ * x.varsigma l) * x.alpha m₁ l : ℝ) : ℂ) *
          ((∑ n, (p.1.1 n + p.1.2 n) * star (p.1.1 n)) -
            ((d.numAntennas : ℝ) * gammaUL c m₁ l : ℂ)))
        (ψ := fun p : APDom ↦ ((Real.sqrt (x.b m₂ * x.varsigma l) * x.alpha m₂ l : ℝ) : ℂ) *
          ((∑ n, (p.1.1 n + p.1.2 n) * star (p.1.1 n)) -
            ((d.numAntennas : ℝ) * gammaUL c m₂ l : ℂ)))
        (measurable_const.mul ((Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop).sub
          measurable_const))
        (measurable_const.mul ((Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop).sub
          measurable_const))
    have hscale (ω : B.Ω) : ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 =
        c.ulMaxPower * ‖∑ m, X m ω‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt c.ulMaxPower_pos.le]
    change ∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 ∂B.P = _
    simp_rw [hscale]
    rw [integral_const_mul, integral_normSq_sum_of_indep_zero_mean hmemX hmeanX hindX]
    have hper (m : Fin d.numAPs) : ∫ ω, ‖X m ω‖ ^ 2 ∂B.P =
        (d.numAntennas : ℝ) *
          (x.b m * x.varsigma l * (x.alpha m l) ^ 2 * c.betaUL m l * gammaUL c m l) := by
      have hnorm (ω : B.Ω) : ‖X m ω‖ ^ 2 = (x.b m * x.varsigma l * (x.alpha m l) ^ 2) *
          ‖(∑ n, (B.gHatUL m ω n + B.gTildeUL m ω n) * star (B.gHatUL m ω n)) -
            ((d.numAntennas : ℝ) * gammaUL c m l : ℂ)‖ ^ 2 := by
        simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (mul_nonneg (hb m) (hvar l))]
      simp_rw [hnorm]; rw [integral_const_mul]
      have hm := integral_normSq_centered_self_plus_indep (B.law_gHatUL m) (B.law_gTildeUL m)
        (B.indep_hat_tilde m) (gammaUL_nonneg c m l) (gammaUL_le_betaUL c m l)
      simp only [Fintype.card_fin] at hm; rw [hm]; ring
    simp_rw [hper, ← Finset.mul_sum]; ring
  have hmui (q : Fin d.numULUsers) (hq : q ≠ l) :
      ∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
          ∑ m, ((Real.sqrt (x.b m * x.varsigma q) * x.alpha m l : ℝ) : ℂ) *
            ∑ n, B.gOtherUL m q ω n * star (B.gHatUL m ω n)‖ ^ 2 ∂B.P =
        (d.numAntennas : ℝ) * c.ulMaxPower *
          ∑ m, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l := by
    let X (m : Fin d.numAPs) (ω : B.Ω) : ℂ :=
      ((Real.sqrt (x.b m * x.varsigma q) * x.alpha m l : ℝ) : ℂ) *
        ∑ n, B.gOtherUL m q ω n * star (B.gHatUL m ω n)
    have hmemX (m : Fin d.numAPs) : MemLp (X m) 2 B.P :=
      (memLp_two_inner_proper (B.law_gOtherUL m q) (B.law_gHatUL m)).const_mul _
    have hmeanX (m : Fin d.numAPs) : ∫ ω, X m ω ∂B.P = 0 := by
      simp only [X]; rw [integral_const_mul,
        integral_inner_properComplexGaussianMeasure_of_indep (B.indep_hat_other m q hq).symm
          (B.law_gOtherUL m q) (B.law_gHatUL m), mul_zero]
    have hindX (m₁ m₂ : Fin d.numAPs) (hm : m₁ ≠ m₂) : IndepFun (X m₁) (X m₂) B.P :=
      (B.indep_AP_ul.indepFun hm).comp
        (φ := fun p : APDom ↦ ((Real.sqrt (x.b m₁ * x.varsigma q) * x.alpha m₁ l : ℝ) : ℂ) *
          ∑ n, p.2.1 q n * star (p.1.1 n))
        (ψ := fun p : APDom ↦ ((Real.sqrt (x.b m₂ * x.varsigma q) * x.alpha m₂ l : ℝ) : ℂ) *
          ∑ n, p.2.1 q n * star (p.1.1 n))
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop))
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop))
    have hscale (ω : B.Ω) : ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 =
        c.ulMaxPower * ‖∑ m, X m ω‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt c.ulMaxPower_pos.le]
    change ∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 ∂B.P = _
    simp_rw [hscale]
    rw [integral_const_mul, integral_normSq_sum_of_indep_zero_mean hmemX hmeanX hindX]
    have hper (m : Fin d.numAPs) : ∫ ω, ‖X m ω‖ ^ 2 ∂B.P =
        (d.numAntennas : ℝ) *
          (x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) := by
      have hnorm (ω : B.Ω) : ‖X m ω‖ ^ 2 = (x.b m * x.varsigma q * (x.alpha m l) ^ 2) *
          ‖∑ n, B.gOtherUL m q ω n * star (B.gHatUL m ω n)‖ ^ 2 := by
        simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (mul_nonneg (hb m) (hvar q))]
      simp_rw [hnorm]
      rw [integral_const_mul,
        integral_normSq_inner_properComplexGaussianMeasure_of_indep (B.indep_hat_other m q hq).symm
          (B.law_gOtherUL m q) (c.betaUL_nonneg m q) (B.law_gHatUL m) (gammaUL_nonneg c m l),
        Fintype.card_fin]; ring
    simp_rw [hper, ← Finset.mul_sum]; ring
  rw [hbu, Finset.sum_congr rfl fun q hq ↦ hmui q (Finset.mem_erase.mp hq).1,
    Finset.add_sum_erase (s := Finset.univ)
      (f := fun q ↦ (d.numAntennas : ℝ) * c.ulMaxPower *
        ∑ m, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l)
      (Finset.mem_univ l), ← Finset.mul_sum, Finset.sum_comm]

/-- Inter-AP cross-link interference second moment for DL user `k` equals
`\rho_d N^2 \sum_m \sum_i b_m \theta_{ik}^2 \alpha_{m\ell}^2 \gamma_{m\ell}^{\ul}
\beta_{mi} \gamma_{ik}^{\dl}` (`\eqref{eq:SINRulell}`). -/
theorem ul_inter_ap_cli_moment {d : CellFreeDimensions} {c : ChannelStatistics d}
    {l : Fin d.numULUsers} (B : ULCoherenceBlock d c l) (x : NAFDVariables d)
    (hb : ∀ m, 0 ≤ x.b m) (k : Fin d.numDLUsers) :
    ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
        ∑ p : Fin d.numAPs × Fin d.numAPs,
          ((Real.sqrt (x.b p.1) * x.theta p.2 k * x.alpha p.1 l : ℝ) : ℂ) *
            ∑ n₁ : Fin d.numAntennas, ∑ n₂ : Fin d.numAntennas,
              star (B.gHatUL p.1 ω n₁) * B.zAP p.1 p.2 ω (n₁, n₂) *
                star (B.gHatDL p.2 k ω n₂)‖ ^ 2 ∂B.P =
      c.dlMaxPower * (d.numAntennas : ℝ) ^ 2 *
        ∑ m : Fin d.numAPs, ∑ i : Fin d.numAPs,
          x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
            gammaUL c m l * c.betaAP m i * gammaDL c i k := by
  let X (p : Fin d.numAPs × Fin d.numAPs) (ω : B.Ω) : ℂ :=
    ((Real.sqrt (x.b p.1) * x.theta p.2 k * x.alpha p.1 l : ℝ) : ℂ) *
      ∑ n₁, ∑ n₂, star (B.gHatUL p.1 ω n₁) * B.zAP p.1 p.2 ω (n₁, n₂) * star (B.gHatDL p.2 k ω n₂)
  have hmemX (p : Fin d.numAPs × Fin d.numAPs) : MemLp (X p) 2 B.P :=
    (memLp_two_bilinear_proper (B.law_gHatUL p.1) (B.law_zAP p.1 p.2)
      (B.law_gHatDL p.2 k)).const_mul _
  have hcross (p q : Fin d.numAPs × Fin d.numAPs) (hpq : p ≠ q) :
      ∫ ω, X p ω * star (X q ω) ∂B.P = 0 := by
    have hcoeff (ω : B.Ω) : X p ω * star (X q ω) =
        (((Real.sqrt (x.b p.1) * x.theta p.2 k * x.alpha p.1 l) *
          (Real.sqrt (x.b q.1) * x.theta q.2 k * x.alpha q.1 l) : ℝ) : ℂ) *
          ∑ n₁, ∑ n₂, ∑ n₁', ∑ n₂',
            (star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂) *
              B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂') *
              (B.zAP p.1 p.2 ω (n₁, n₂) * star (B.zAP q.1 q.2 ω (n₁', n₂'))) := by
      have hstar_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      simp only [X, star_mul, star_sum, star_star, hstar_real]
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    simp_rw [hcoeff]; rw [integral_const_mul]
    have hterm (n₁ n₂ n₁' n₂' : Fin d.numAntennas) :
        Integrable (fun ω ↦ (star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂) *
            B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂') *
            (B.zAP p.1 p.2 ω (n₁, n₂) * star (B.zAP q.1 q.2 ω (n₁', n₂')))) B.P ∧
        ∫ ω, (star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂) *
            B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂') *
            (B.zAP p.1 p.2 ω (n₁, n₂) * star (B.zAP q.1 q.2 ω (n₁', n₂'))) ∂B.P = 0 := by
      have := holderTriple_4_4_2
      have hind_hz : IndepFun
          (fun ω ↦ star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂) *
            B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂')
          (fun ω ↦ B.zAP p.1 p.2 ω (n₁, n₂) * star (B.zAP q.1 q.2 ω (n₁', n₂'))) B.P :=
        B.indep_zAP_from_hats.comp
          (φ := fun a : (Fin d.numAPs → Fin d.numAntennas → ℂ) ×
              (Fin d.numAPs → Fin d.numDLUsers → Fin d.numAntennas → ℂ) ↦
            star (a.1 p.1 n₁) * star (a.2 p.2 k n₂) * a.1 q.1 n₁' * a.2 q.2 k n₂')
          (ψ := fun z : Fin d.numAPs → Fin d.numAPs →
              (Fin d.numAntennas × Fin d.numAntennas) → ℂ ↦
            z p.1 p.2 (n₁, n₂) * star (z q.1 q.2 (n₁', n₂')))
          (by fun_prop) (by fun_prop)
      have hu1 : MemLp (fun ω ↦ star (B.gHatUL p.1 ω n₁)) 4 B.P :=
        (memLp_eval_proper 4 (by simp) (B.law_gHatUL p.1) n₁).star
      have hd1 : MemLp (fun ω ↦ star (B.gHatDL p.2 k ω n₂)) 4 B.P :=
        (memLp_eval_proper 4 (by simp) (B.law_gHatDL p.2 k) n₂).star
      have h12 : MemLp (fun ω ↦ star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂)) 2 B.P :=
        hu1.fun_mul hd1
      have h34 : MemLp (fun ω ↦ B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂') 2 B.P :=
        (memLp_eval_proper 4 (by simp) (B.law_gHatUL q.1) n₁').fun_mul
          (memLp_eval_proper 4 (by simp) (B.law_gHatDL q.2 k) n₂')
      have hint_h : Integrable (fun ω ↦ star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂) *
          B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂') B.P := by
        have hmul := h12.integrable_mul h34
        dsimp only [Pi.mul_def] at hmul
        simpa only [mul_assoc] using hmul
      have hind_z : IndepFun (fun ω ↦ B.zAP p.1 p.2 ω (n₁, n₂))
          (fun ω ↦ star (B.zAP q.1 q.2 ω (n₁', n₂'))) B.P :=
        (B.indep_zAP_block.indepFun hpq).comp
          (φ := fun z : (Fin d.numAntennas × Fin d.numAntennas) → ℂ ↦ z (n₁, n₂))
          (ψ := fun z : (Fin d.numAntennas × Fin d.numAntennas) → ℂ ↦ star (z (n₁', n₂')))
          (by fun_prop) (by fun_prop)
      have hint_zp : Integrable (fun ω ↦ B.zAP p.1 p.2 ω (n₁, n₂)) B.P :=
        (memLp_eval_proper 2 (by simp) (B.law_zAP p.1 p.2) (n₁, n₂)).integrable one_le_two
      have hint_zq : Integrable (fun ω ↦ star (B.zAP q.1 q.2 ω (n₁', n₂'))) B.P :=
        (memLp_eval_proper 2 (by simp) (B.law_zAP q.1 q.2) (n₁', n₂')).star.integrable one_le_two
      have hint_z : Integrable (fun ω ↦ B.zAP p.1 p.2 ω (n₁, n₂) *
          star (B.zAP q.1 q.2 ω (n₁', n₂'))) B.P := hind_z.integrable_mul hint_zp hint_zq
      refine ⟨hind_hz.integrable_mul hint_h hint_z, ?_⟩
      rw [hind_hz.integral_fun_mul_eq_mul_integral hint_h.aestronglyMeasurable
          hint_z.aestronglyMeasurable,
        hind_z.integral_fun_mul_eq_mul_integral hint_zp.aestronglyMeasurable
          hint_zq.aestronglyMeasurable,
        integral_eval_proper_zero (B.law_zAP p.1 p.2) (n₁, n₂), zero_mul, mul_zero]
    rw [integral_finsetSum Finset.univ fun n₁ _ ↦ integrable_finsetSum Finset.univ fun n₂ _ ↦
      integrable_finsetSum Finset.univ fun n₁' _ ↦ integrable_finsetSum Finset.univ fun n₂' _ ↦
        (hterm n₁ n₂ n₁' n₂').1]
    have hzero : (∑ n₁, ∫ ω, (∑ n₂, ∑ n₁', ∑ n₂',
        (star (B.gHatUL p.1 ω n₁) * star (B.gHatDL p.2 k ω n₂) *
          B.gHatUL q.1 ω n₁' * B.gHatDL q.2 k ω n₂') *
          (B.zAP p.1 p.2 ω (n₁, n₂) * star (B.zAP q.1 q.2 ω (n₁', n₂')))) ∂B.P) = 0 := by
      refine Finset.sum_eq_zero fun n₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun n₂ _ ↦ integrable_finsetSum Finset.univ fun n₁' _ ↦
        integrable_finsetSum Finset.univ fun n₂' _ ↦ (hterm n₁ n₂ n₁' n₂').1]
      refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun n₁' _ ↦ integrable_finsetSum Finset.univ fun n₂' _ ↦
        (hterm n₁ n₂ n₁' n₂').1]
      refine Finset.sum_eq_zero fun n₁' _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun n₂' _ ↦ (hterm n₁ n₂ n₁' n₂').1]
      exact Finset.sum_eq_zero fun n₂' _ ↦ (hterm n₁ n₂ n₁' n₂').2
    rw [hzero, mul_zero]
  have hscale (ω : B.Ω) : ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) * ∑ p, X p ω‖ ^ 2 =
      c.dlMaxPower * ‖∑ p, X p ω‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt c.dlMaxPower_pos.le]
  change ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) * ∑ p, X p ω‖ ^ 2 ∂B.P = _
  simp_rw [hscale]
  rw [integral_const_mul, integral_normSq_sum_of_uncorrelated hmemX hcross, Fintype.sum_prod_type]
  have hper (m i : Fin d.numAPs) : ∫ ω, ‖X (m, i) ω‖ ^ 2 ∂B.P =
      (d.numAntennas : ℝ) ^ 2 * (x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k) := by
    have hnorm (ω : B.Ω) : ‖X (m, i) ω‖ ^ 2 = (x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2) *
        ‖∑ n₁, ∑ n₂, star (B.gHatUL m ω n₁) * B.zAP m i ω (n₁, n₂) *
          star (B.gHatDL i k ω n₂)‖ ^ 2 := by
      simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hb m)]
    simp_rw [hnorm]
    rw [integral_const_mul,
      integral_normSq_bilinear_properComplexGaussianMeasure_of_indep
        (B.indep_hatUL_hatDL m i k) (B.indep_hats_zAP m i k)
        (B.law_gHatUL m) (gammaUL_nonneg c m l) (B.law_zAP m i) (c.betaAP_nonneg m i)
        (B.law_gHatDL i k) (gammaDL_nonneg c i k), Fintype.card_fin]; ring
  simp_rw [hper, ← Finset.mul_sum]; ring

/-- Uplink effective post-combining noise variance equals
`N \sum_m b_m \alpha_{m\ell}^2 \gamma_{m\ell}^{\ul}` (`\eqref{eq:SINRulell}`). -/
theorem ul_effective_noise_moment {d : CellFreeDimensions} {c : ChannelStatistics d}
    {l : Fin d.numULUsers} (B : ULCoherenceBlock d c l) (x : NAFDVariables d)
    (hb : ∀ m, 0 ≤ x.b m) :
    ∫ ω, ‖∑ m : Fin d.numAPs,
        ((Real.sqrt (x.b m) * x.alpha m l : ℝ) : ℂ) *
          ∑ n : Fin d.numAntennas, B.wUL m ω n * star (B.gHatUL m ω n)‖ ^ 2 ∂B.P =
      (d.numAntennas : ℝ) * ∑ m : Fin d.numAPs, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l := by
  let APDom := ((Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ)) ×
    ((Fin d.numULUsers → Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ))
  let X (m : Fin d.numAPs) (ω : B.Ω) : ℂ := ((Real.sqrt (x.b m) * x.alpha m l : ℝ) : ℂ) *
    ∑ n : Fin d.numAntennas, B.wUL m ω n * star (B.gHatUL m ω n)
  have hmemX (m : Fin d.numAPs) : MemLp (X m) 2 B.P :=
    (memLp_two_inner_proper (B.law_wUL m) (B.law_gHatUL m)).const_mul _
  have hmeanX (m : Fin d.numAPs) : ∫ ω, X m ω ∂B.P = 0 := by
    simp only [X]; rw [integral_const_mul,
      integral_inner_properComplexGaussianMeasure_of_indep (B.indep_hat_noise m).symm
        (B.law_wUL m) (B.law_gHatUL m), mul_zero]
  have hindX (m₁ m₂ : Fin d.numAPs) (hm : m₁ ≠ m₂) : IndepFun (X m₁) (X m₂) B.P :=
    (B.indep_AP_ul.indepFun hm).comp
      (φ := fun p : APDom ↦ ((Real.sqrt (x.b m₁) * x.alpha m₁ l : ℝ) : ℂ) *
        ∑ n, p.2.2 n * star (p.1.1 n))
      (ψ := fun p : APDom ↦ ((Real.sqrt (x.b m₂) * x.alpha m₂ l : ℝ) : ℂ) *
        ∑ n, p.2.2 n * star (p.1.1 n))
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop))
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop))
  change ∫ ω, ‖∑ m, X m ω‖ ^ 2 ∂B.P = _
  rw [integral_normSq_sum_of_indep_zero_mean hmemX hmeanX hindX]
  have hper (m : Fin d.numAPs) : ∫ ω, ‖X m ω‖ ^ 2 ∂B.P =
      (d.numAntennas : ℝ) * (x.b m * (x.alpha m l) ^ 2 * gammaUL c m l) := by
    have hnorm (ω : B.Ω) : ‖X m ω‖ ^ 2 = (x.b m * (x.alpha m l) ^ 2) *
        ‖∑ n, B.wUL m ω n * star (B.gHatUL m ω n)‖ ^ 2 := by
      simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hb m)]
    simp_rw [hnorm]
    rw [integral_const_mul,
      integral_normSq_inner_properComplexGaussianMeasure_of_indep (B.indep_hat_noise m).symm
        (B.law_wUL m) (by norm_num) (B.law_gHatUL m) (gammaUL_nonneg c m l), Fintype.card_fin]
    ring
  simp_rw [hper, ← Finset.mul_sum]

/-- Uplink use-and-then-forget SINR identity recovering `ulSINR c x l` (`\eqref{eq:SINRulell}`). -/
theorem ul_use_and_forget_sinr_eq {d : CellFreeDimensions} {c : ChannelStatistics d}
    {l : Fin d.numULUsers} (B : ULCoherenceBlock d c l) (x : NAFDVariables d)
    (hb : ∀ m, 0 ≤ x.b m) (hvar : ∀ q, 0 ≤ x.varsigma q) :
    let dsSq : ℝ := ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
      ∫ ω, (∑ m : Fin d.numAPs,
        ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
          ∑ n : Fin d.numAntennas, (B.gHatUL m ω n + B.gTildeUL m ω n) *
            star (B.gHatUL m ω n)) ∂B.P‖ ^ 2
    let buMui : ℝ :=
      (∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
        ∑ m : Fin d.numAPs, ((Real.sqrt (x.b m * x.varsigma l) * x.alpha m l : ℝ) : ℂ) *
          ((∑ n : Fin d.numAntennas, (B.gHatUL m ω n + B.gTildeUL m ω n) *
              star (B.gHatUL m ω n)) - ((d.numAntennas : ℝ) * gammaUL c m l : ℂ))‖ ^ 2 ∂B.P) +
      ∑ q ∈ Finset.univ.erase l,
        ∫ ω, ‖((Real.sqrt c.ulMaxPower : ℝ) : ℂ) *
          ∑ m : Fin d.numAPs, ((Real.sqrt (x.b m * x.varsigma q) * x.alpha m l : ℝ) : ℂ) *
            ∑ n : Fin d.numAntennas, B.gOtherUL m q ω n * star (B.gHatUL m ω n)‖ ^ 2 ∂B.P
    let cli : ℝ := ∑ k : Fin d.numDLUsers,
      ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
        ∑ p : Fin d.numAPs × Fin d.numAPs,
          ((Real.sqrt (x.b p.1) * x.theta p.2 k * x.alpha p.1 l : ℝ) : ℂ) *
            ∑ n₁ : Fin d.numAntennas, ∑ n₂ : Fin d.numAntennas,
              star (B.gHatUL p.1 ω n₁) * B.zAP p.1 p.2 ω (n₁, n₂) *
                star (B.gHatDL p.2 k ω n₂)‖ ^ 2 ∂B.P
    let an : ℝ := ∫ ω, ‖∑ m : Fin d.numAPs,
      ((Real.sqrt (x.b m) * x.alpha m l : ℝ) : ℂ) *
        ∑ n : Fin d.numAntennas, B.wUL m ω n * star (B.gHatUL m ω n)‖ ^ 2 ∂B.P
    dsSq / (buMui + cli + an) = ulSINR c x l := by
  intro dsSq buMui cli an
  have hN : (d.numAntennas : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt d.numAntennas_pos)
  have hds : dsSq = (d.numAntennas : ℝ) * ulSignalNum c x l := ul_desired_signal_sq_eq B x
  have hbm : buMui = (d.numAntennas : ℝ) * (c.ulMaxPower *
      ∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) := by
    dsimp only [buMui]; rw [ul_bu_plus_mui_moment B x hb hvar]; ring
  have hcli : cli = (d.numAntennas : ℝ) * (c.dlMaxPower * (d.numAntennas : ℝ) *
      ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k) := by
    dsimp only [cli]
    simp_rw [ul_inter_ap_cli_moment B x hb, ← Finset.mul_sum]
    have hswap :
        (∑ k, ∑ m, ∑ i, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
            gammaUL c m l * c.betaAP m i * gammaDL c i k) =
          ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
            gammaUL c m l * c.betaAP m i * gammaDL c i k := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]; ring
  have han : an = (d.numAntennas : ℝ) * ∑ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l :=
    ul_effective_noise_moment B x hb
  rw [hds, hbm, hcli, han, ← mul_add, ← mul_add, mul_div_mul_left _ _ hN, ulSINR_def,
    ulInterferencePlusNoise_def]

end UplinkDerivation

/-! ### 2. Power Consumption Model Identities & `\eqref{eq:Sx}` Discrepancy (Section II-C) -/

section PowerIdentities
variable {d : CellFreeDimensions}

/-- Under binary AP modes and base feasibility, the piecewise AP power consumption `\eqref{eq:Pm}`
coincides with its polynomial reformulation `apPowerPoly`. -/
theorem apPowerPiecewise_eq_apPowerPoly (c : ChannelStatistics d) (p : CircuitPowerRates d)
    (x : NAFDVariables d) (hbin : IsBinaryMode x) (hbase : IsFeasibleBase c x)
    (m : Fin d.numAPs) :
    apPowerPiecewise d c p x m = apPowerPoly d c p x m := by
  obtain ⟨hsum, _, hzero, _, _, _⟩ := (isFeasibleBase_iff c x).1 hbase
  rcases ((isBinaryMode_iff x).1 hbin m).1 with ha0 | ha1
  · have hb1 : x.b m = 1 := by linarith [hsum m]
    have hth : ∑ k : Fin d.numDLUsers, gammaDL c m k * (x.theta m k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hzero m ha0 k]; ring
    rw [apPowerPiecewise_of_ne_one d c p x m (by linarith), apPowerPoly_def, ha0, hb1, hth]; ring
  · have hb0 : x.b m = 0 := by linarith [hsum m]
    rw [apPowerPiecewise_of_eq_one d c p x m ha1, apPowerPoly_def, ha1, hb0]; ring

/-- The rate-dependent backhaul power `backhaulPower` (`\eqref{PbhvFD}`) equals the AP sum of
`backhaulRateRepaired * P_{\mathtt{bt},m}`. -/
theorem backhaulPower_eq_sum_repaired (c : ChannelStatistics d) (p : CircuitPowerRates d)
    (x : NAFDVariables d) :
    ∑ m : Fin d.numAPs, backhaulRateRepaired d c x m * p.backhaulTraffic m =
      backhaulPower d c p x := by
  rw [backhaulPower_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [backhaulRateRepaired_def]; ring

/-- Exact equality characterization between the printed backhaul rate `\eqref{eq:Sx}` and its
repaired form: they agree at AP `m` iff `(a_m - b_m) * (∑_l S_{ul,l} - ∑_k S_{dl,k}) = 0`. -/
theorem backhaulRateSx_eq_repaired_iff (c : ChannelStatistics d) (x : NAFDVariables d)
    (m : Fin d.numAPs) :
    backhaulRateSx d c x m = backhaulRateRepaired d c x m ↔
      (x.a m - x.b m) * ((∑ l, ulSE d c x l) - (∑ k, dlSE d c x k)) = 0 := by
  rw [backhaulRateSx_def, backhaulRateRepaired_def]
  have hB : d.bandwidth ≠ 0 := ne_of_gt d.bandwidth_pos
  exact ⟨fun h ↦ by have h' := mul_left_cancel₀ hB h; linarith, fun h ↦ by congr 1; linarith⟩

/-- Total NAFD power consumption `totalPower` (`\eqref{eq:Ptotal:final}`) equals the component sum
(`\eqref{eq:Ptotal}` + `\eqref{eq:Pbhm}` with repaired `R_m^{\vFD}`). -/
theorem totalPower_eq_sum_components (c : ChannelStatistics d) (p : CircuitPowerRates d)
    (x : NAFDVariables d) (hbin : IsBinaryMode x) (hbase : IsFeasibleBase c x) :
    (∑ l : Fin d.numULUsers, (ulTransmitPower d c p x l + p.ueCircuitUL l)) +
      (∑ m : Fin d.numAPs, apPowerPiecewise d c p x m) +
      (∑ k : Fin d.numDLUsers, p.ueCircuitDL k) +
      (∑ m : Fin d.numAPs,
        (x.a m * p.backhaulFixedDL m + x.b m * p.backhaulFixedUL m +
          backhaulRateRepaired d c x m * p.backhaulTraffic m)) =
      totalPower d c p x := by
  have hap (m : Fin d.numAPs) : apPowerPiecewise d c p x m = apPowerPoly d c p x m :=
    apPowerPiecewise_eq_apPowerPoly c p x hbin hbase m
  simp_rw [hap, apPowerPoly_def, ulTransmitPower_def, Finset.sum_add_distrib]
  rw [backhaulPower_eq_sum_repaired c p x, totalPower_def, effectiveCircuitAndTxPower_def,
    fixedUEPower_def]
  have h1 : (∑ m, (1 / p.paEffAP m) * c.dlMaxPower * d.noiseVar *
        ((d.numAntennas : ℝ) * ∑ k, gammaDL c m k * (x.theta m k) ^ 2)) =
      ∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
        (∑ k, gammaDL c m k * (x.theta m k) ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ l, (1 / p.paEffUE) * c.ulMaxPower * d.noiseVar * x.varsigma l) =
      ∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ m, x.a m * (d.numAntennas : ℝ) * p.circuitDL m) +
      (∑ m, x.a m * p.backhaulFixedDL m) =
      ∑ m, x.a m * ((d.numAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (∑ m, x.b m * (d.numAntennas : ℝ) * p.circuitUL m) +
      (∑ m, x.b m * p.backhaulFixedUL m) =
      ∑ m, x.b m * ((d.numAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Counterexample to the printed backhaul rate formula `\eqref{eq:Sx}` on a concrete feasible
binary NAFD network (`IsFeasibleSE`). -/
theorem exists_backhaulPowerFromSx_ne_backhaulPower :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (p : CircuitPowerRates d)
      (x : NAFDVariables d) (m : Fin d.numAPs),
      IsFeasibleSE d c (fun _ ↦ 0) (fun _ ↦ 0) x ∧
      backhaulRateSx d c x m ≠ backhaulRateRepaired d c x m ∧
      backhaulPowerFromSx d c p x ≠ backhaulPower d c p x := by
  let d : CellFreeDimensions :=
    { numAPs := 1, numDLUsers := 1, numULUsers := 1, numAntennas := 1
      coherenceLen := 4, pilotLen := 2, bandwidth := 1, noiseVar := 1
      numAPs_pos := by omega, numDLUsers_pos := by omega, numULUsers_pos := by omega
      numAntennas_pos := by omega, pilotLen_pos := by omega, pilotLen_lt_coherenceLen := by omega
      pilotLen_ge_users := by omega, bandwidth_pos := by norm_num, noiseVar_pos := by norm_num }
  let c : ChannelStatistics d :=
    { pilotPower := 1, dlMaxPower := 1, ulMaxPower := 1
      betaDL := fun _ _ ↦ 1, betaUL := fun _ _ ↦ 1, betaDU := fun _ _ ↦ 0, betaAP := fun _ _ ↦ 0
      pilotPower_pos := by norm_num, dlMaxPower_pos := by norm_num, ulMaxPower_pos := by norm_num
      betaDL_nonneg := fun _ _ ↦ by norm_num, betaUL_nonneg := fun _ _ ↦ by norm_num
      betaDU_nonneg := fun _ _ ↦ by norm_num, betaAP_nonneg := fun _ _ ↦ by norm_num
      betaAP_diag := fun _ ↦ rfl }
  let p : CircuitPowerRates d :=
    { paEffAP := fun _ ↦ 1, paEffUE := 1, circuitDL := fun _ ↦ 0, circuitUL := fun _ ↦ 0
      backhaulFixedDL := fun _ ↦ 0, backhaulFixedUL := fun _ ↦ 0, backhaulTraffic := fun _ ↦ 1
      ueCircuitUL := fun _ ↦ 0, ueCircuitDL := fun _ ↦ 0
      paEffAP_pos := fun _ ↦ by norm_num, paEffAP_le_one := fun _ ↦ by norm_num
      paEffUE_pos := by norm_num, paEffUE_le_one := by norm_num
      circuitDL_nonneg := fun _ ↦ by norm_num, circuitUL_nonneg := fun _ ↦ by norm_num
      backhaulFixedDL_nonneg := fun _ ↦ by norm_num, backhaulFixedUL_nonneg := fun _ ↦ by norm_num
      backhaulTraffic_nonneg := fun _ ↦ by norm_num, ueCircuitUL_nonneg := fun _ ↦ by norm_num
      ueCircuitDL_nonneg := fun _ ↦ by norm_num }
  let x : NAFDVariables d :=
    { a := fun _ ↦ 1, b := fun _ ↦ 0, theta := fun _ _ ↦ 1
      varsigma := fun _ ↦ 0, alpha := fun _ _ ↦ 0 }
  have hul0 : ulSE d c x 0 = 0 := by simp [ulSE_def, ulSINR_def, ulSignalNum_def, x]
  have hdl_pos : 0 < dlSE d c x 0 := by
    rw [dlSE_def]
    refine mul_pos (prelogFactor_pos d) (Real.logb_pos (by norm_num) ?_)
    rw [dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def]
    simp only [Fin.sum_univ_one, gammaDL_def, d, c, x]
    norm_num
  refine ⟨d, c, p, x, 0, ?_, ?_, ?_⟩
  · rw [isFeasibleSE_iff, isBinaryMode_iff, isFeasibleBase_iff]
    refine ⟨fun _ ↦ ⟨Or.inr rfl, Or.inl rfl⟩,
      ⟨fun _ ↦ by norm_num [x], fun _ _ ↦ by norm_num [x], fun _ h ↦ by norm_num [x] at h,
        fun _ ↦ by simp only [Fin.sum_univ_one, gammaDL_def, d, c, x]; norm_num,
        fun _ ↦ by norm_num [x], fun _ _ ↦ by norm_num [x]⟩,
      fun l ↦ by rw [Fin.eq_zero l, hul0], fun k ↦ by rw [Fin.eq_zero k]; exact hdl_pos.le⟩
  · rw [ne_eq, backhaulRateSx_eq_repaired_iff]
    have hsU : (∑ l, ulSE d c x l) = 0 := by
      change (∑ l : Fin 1, ulSE d c x l) = 0; rw [Fin.sum_univ_one]; exact hul0
    have hsD : (∑ k, dlSE d c x k) = dlSE d c x 0 := Fin.sum_univ_one _
    rw [hsU, hsD]; dsimp [x]; linarith
  · rw [backhaulPowerFromSx_def, backhaulPower_def]
    have hsU : (∑ l, ulSE d c x l) = 0 := by
      change (∑ l : Fin 1, ulSE d c x l) = 0; rw [Fin.sum_univ_one]; exact hul0
    have hsD : (∑ k, dlSE d c x k) = dlSE d c x 0 := Fin.sum_univ_one _
    change (∑ m : Fin 1, backhaulRateSx d c x m * p.backhaulTraffic m) ≠
      d.bandwidth * ∑ m : Fin 1,
        (x.b m * (∑ l, ulSE d c x l) + x.a m * (∑ k, dlSE d c x k)) * p.backhaulTraffic m
    rw [Fin.sum_univ_one, Fin.sum_univ_one, backhaulRateSx_def, hsU, hsD]
    dsimp [d, p, x]; linarith

end PowerIdentities

end

end Papers.arxiv_2304_07161
