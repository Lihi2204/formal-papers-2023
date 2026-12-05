module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v1), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_06679.FisherBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Theory, Structure, and Two-Level Realizations of Lossless Compression Channels

Formalizes the main theorems on lossless compression channels (LCCs) in pure-state postselected
quantum metrology, the parameter sensitivity of postselected states, the binary Jenne–Arvidsson–
Shukur channel, and the exact two-level phase-estimation channel from Jing Yang,
*Theory of Compression Channels for Postselected Quantum Metrology* (`arXiv:2311.06679v1`).

## Main declarations

- General LCC conditions (`thm: LCC-general`, Eqs. (4)–(5)): `lcc_general_theorem`,
  `isEfficientLCC_iff_conditions`, `IsEfficientLCC.clOutcomeQFI_eq_zero`,
  `IsEfficientLCC.sum_discarded_outcomeProb_pos`.
- LCC structure theorem (`thm: LCC-structure`, Eqs. (6)–(7), Supp. Sec. III):
  `lccWeight`, `lccGauge`, `lccLeakage`, `lccGauge_isSelfAdjoint`, `lcc_structure_theorem`,
  `lcc_uniform_leakage`, `lcc_structure_converse`, `outcomeProb_smul_orthProj_eq_zero`,
  `tendsto_clOutcomeQFI_smul_orthProj`.
- Postselected state sensitivity (Eq. (8), Eq. (S24)): `postStateDeriv_eq_of_orth_re_zero`,
  `canonicalLCCKraus`, `krausPOVM_canonicalLCCKraus`, `postState_canonicalLCCKraus`,
  `postStateDeriv_canonicalLCCKraus`.
- Binary post-selection, Jenne–Arvidsson–Shukur channel, and two-level LCC (`L317-L346`, sharp
  repair of Eq. (9) `eq:E-cm-2-level`): `lcc_binary_retained`, `jasBinaryPOVM`,
  `jasBinaryPOVM_isOperatorPOVM`, `jasBinaryPOVM_true_eq_orthProj_add`,
  `jasBinaryPOVM_isMinRetainedEfficientLCC`, `twoLevel_gauge_unique`,
  `twoLevel_lcc_eq_orthProj_add_smul_pureDensity`, `twoLevelState`, `twoLevelStateDeriv`,
  `hasDerivAt_twoLevelState`, `pureQFI_twoLevelState`, `twoLevelLCCMatrix`,
  `toEuclideanCLM_twoLevelLCCMatrix`, `twoLevelLCCPOVM`,
  `twoLevelLCCPOVM_isMinRetainedEfficientLCC`, `toEuclideanCLM_twoLevelLCCMatrix_zero`.

## Source correspondence

Formalizes `LCC-main-v3.tex` (`L242-L346`, `L705-L791`), repairing
the omitted factor of `1/2` in the off-diagonal entries of Eq. (9) (`eq:E-cm-2-level`, `L337-L339`).

## Formalization notes

See `Papers/arxiv-2311.06679/README.md` (`## Formalization Notes`) for the factor-of-`1/2`
discrepancy in Eq. (9); `toEuclideanCLM_twoLevelLCCMatrix` verifies the exact matrix formula for
all parameter values.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace Filter
open scoped ComplexOrder Topology

section Helpers

private lemma smul_ofReal_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : ℝ} (hc : 0 ≤ c) {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ (c : ℂ) • T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hpos := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  intro x
  obtain ⟨hre, hnonneg⟩ := hpos x
  have hinner : ⟪((c : ℂ) • T) x, x⟫_ℂ = ((c * (⟪T x, x⟫_ℂ).re : ℝ) : ℂ) := by
    simp only [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [← hre, Complex.ofReal_re]
  rw [hinner]
  exact ⟨rfl, mul_nonneg hc hnonneg⟩

private lemma inner_orthDeriv_eq_sqrt_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ ψ' : H) (T : H →L[ℂ] H) :
    ⟪orthDeriv ψ ψ', T (orthDeriv ψ ψ')⟫_ℂ =
      (fubiniStudyMetric ψ ψ' : ℂ) * ⟪normOrthDeriv ψ ψ', T (normOrthDeriv ψ ψ')⟫_ℂ := by
  conv_lhs => rw [orthDeriv_eq_smul_normOrthDeriv ψ ψ']
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (fubiniStudyMetric_nonneg ψ ψ')]

private lemma outcomeQFI_eq_pureQFI_mul_re {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    outcomeQFI ψ ψ' E ω =
      pureQFI ψ ψ' * (⟪normOrthDeriv ψ ψ', E ω (normOrthDeriv ψ ψ')⟫_ℂ).re := by
  rw [outcomeQFI_def, inner_orthDeriv_eq_sqrt_mul, Complex.re_ofReal_mul, pureQFI_def]
  ring

private lemma sum_outcomeQFI_eq_pureQFI_mul_re {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) :
    ∑ ω ∈ S, outcomeQFI ψ ψ' E ω =
      pureQFI ψ ψ' * (⟪normOrthDeriv ψ ψ', (∑ ω ∈ S, E ω) (normOrthDeriv ψ ψ')⟫_ℂ).re := by
  simp_rw [outcomeQFI_eq_pureQFI_mul_re, ← Finset.mul_sum, sum_apply, inner_sum, Complex.re_sum]

private lemma inner_sum_normOrthDeriv_eq_one_iff {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ ψ' : H} (hI : 0 < pureQFI ψ ψ')
    {E : Ω → (H →L[ℂ] H)} (hE : ∀ ω, 0 ≤ E ω) (S : Finset Ω) :
    ∑ ω ∈ S, outcomeQFI ψ ψ' E ω = pureQFI ψ ψ' ↔
      ⟪normOrthDeriv ψ ψ', (∑ ω ∈ S, E ω) (normOrthDeriv ψ ψ')⟫_ℂ = 1 := by
  have hreal := inner_self_apply_of_nonneg (normOrthDeriv ψ ψ')
    (Finset.sum_nonneg (s := S) fun ω _ ↦ hE ω)
  rw [sum_outcomeQFI_eq_pureQFI_mul_re]
  constructor
  · intro heq
    have hre : (⟪normOrthDeriv ψ ψ', (∑ ω ∈ S, E ω) (normOrthDeriv ψ ψ')⟫_ℂ).re = 1 := by
      have hp0 : pureQFI ψ ψ' ≠ 0 := hI.ne'
      nlinarith
    rw [hreal, hre, Complex.ofReal_one]
  · intro h1
    rw [h1, Complex.one_re, mul_one]

end Helpers

section GeneralLCC

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]

/-- Necessary conditions for an efficient lossless compression channel: total unit weight on
`normOrthDeriv`, vanishing cross inner products `⟨∂_x^⊥ ψ | E_ω | ψ⟩ = 0` on `S`, positive
retained probabilities summing below `1`, and zero outcome QFI outside `S`. -/
theorem lcc_general_theorem {ψ ψ' : H} {E : Ω → (H →L[ℂ] H)} {S : Finset Ω}
    (h : IsEfficientLCC ψ ψ' E S) :
    ⟪normOrthDeriv ψ ψ', (∑ ω ∈ S, E ω) (normOrthDeriv ψ ψ')⟫_ℂ = 1 ∧
      (∀ ω ∈ S, ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ = 0) ∧
      (∀ ω ∈ S, 0 < outcomeProb ψ E ω) ∧
      (∑ ω ∈ S, outcomeProb ψ E ω < 1) ∧
      (∀ ω ∉ S, outcomeQFI ψ ψ' E ω = 0) := by
  have hlt := h.sum_prob_lt_one
  rw [isEfficientLCC_iff] at h
  rcases h with ⟨hE, hI, hp, hγ, _⟩
  have hsum_ave : ∑ ω ∈ S, outcomeProb ψ E ω * postStateQFI ψ ψ' E ω = pureQFI ψ ψ' := by
    rw [compressionLoss_def, sub_eq_zero] at hγ
    exact (div_eq_one_iff_eq hI.ne').mp hγ.symm
  have hle_per : ∀ ω ∈ S, outcomeProb ψ E ω * postStateQFI ψ ψ' E ω ≤ outcomeQFI ψ ψ' E ω :=
    fun ω _ ↦ outcomeProb_mul_postStateQFI_le_outcomeQFI ψ ψ' ω (hE.nonneg ω)
  have hsum_le1 : ∑ ω ∈ S, outcomeProb ψ E ω * postStateQFI ψ ψ' E ω ≤
      ∑ ω ∈ S, outcomeQFI ψ ψ' E ω := Finset.sum_le_sum hle_per
  have hsum_le2 : ∑ ω ∈ S, outcomeQFI ψ ψ' E ω ≤ ∑ ω : Ω, outcomeQFI ψ ψ' E ω :=
    Finset.sum_le_univ_sum_of_nonneg fun ω ↦ outcomeQFI_nonneg ψ ψ' ω (hE.nonneg ω)
  have htot := sum_outcomeQFI ψ ψ' hE
  have hsum_qfi : ∑ ω ∈ S, outcomeQFI ψ ψ' E ω = pureQFI ψ ψ' := by linarith
  have hperp := (inner_sum_normOrthDeriv_eq_one_iff hI hE.nonneg S).mp hsum_qfi
  have hsat_each : ∀ ω ∈ S,
      outcomeProb ψ E ω * postStateQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω := by
    have hdiff : ∑ ω ∈ S,
        (outcomeQFI ψ ψ' E ω - outcomeProb ψ E ω * postStateQFI ψ ψ' E ω) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_qfi, hsum_ave, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun ω hω ↦ sub_nonneg.mpr (hle_per ω hω))] at hdiff
    exact fun ω hω ↦ (sub_eq_zero.mp (hdiff ω hω)).symm
  have hcross : ∀ ω ∈ S, ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ = 0 := fun ω hω ↦
    (sat_avePostStateQFI_iff_inner ψ ψ' (hE.nonneg ω) (hp ω hω)).mp (hsat_each ω hω)
  have hout : ∀ ω ∉ S, outcomeQFI ψ ψ' E ω = 0 := by
    classical
    have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun ω ↦ outcomeQFI ψ ψ' E ω)
    rw [htot, hsum_qfi] at hsplit
    have hcomp : ∑ ω ∈ Finset.univ \ S, outcomeQFI ψ ψ' E ω = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun ω _ ↦ outcomeQFI_nonneg ψ ψ' ω (hE.nonneg ω))] at hcomp
    exact fun ω hω ↦ hcomp ω (Finset.mem_sdiff.mpr ⟨Finset.mem_univ ω, hω⟩)
  exact ⟨hperp, hcross, hp, hlt, hout⟩

/-- Necessary and sufficient characterization of an efficient lossless compression channel under
regularity and total retention probability below `1`. -/
theorem isEfficientLCC_iff_conditions {ψ ψ' : H} {E : Ω → (H →L[ℂ] H)} {S : Finset Ω}
    (hE : IsOperatorPOVM E) (hI : 0 < pureQFI ψ ψ') (hp : ∀ ω ∈ S, 0 < outcomeProb ψ E ω)
    (hlt : ∑ ω ∈ S, outcomeProb ψ E ω < 1) :
    IsEfficientLCC ψ ψ' E S ↔
      ⟪normOrthDeriv ψ ψ', (∑ ω ∈ S, E ω) (normOrthDeriv ψ ψ')⟫_ℂ = 1 ∧
        ∀ ω ∈ S, ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ = 0 := by
  constructor
  · intro h; exact ⟨(lcc_general_theorem h).1, (lcc_general_theorem h).2.1⟩
  · rintro ⟨hperp, hcross⟩
    have hS_ne : S.Nonempty := by
      rcases Finset.eq_empty_or_nonempty S with rfl | hne
      · simp at hperp
      · exact hne
    obtain ⟨ω₀, hω₀⟩ := hS_ne
    have hsum_pos : 0 < ∑ ω ∈ S, outcomeProb ψ E ω :=
      Finset.sum_pos' (fun ω hω ↦ (hp ω hω).le) ⟨ω₀, hω₀, hp ω₀ hω₀⟩
    have hcap : 1 < compressionCapacity ψ E S := by
      rw [compressionCapacity_def, one_lt_inv₀ hsum_pos]; exact hlt
    have hsum_qfi := (inner_sum_normOrthDeriv_eq_one_iff hI hE.nonneg S).mpr hperp
    have hsat_each : ∀ ω ∈ S,
        outcomeProb ψ E ω * postStateQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω := fun ω hω ↦
      (sat_avePostStateQFI_iff_inner ψ ψ' (hE.nonneg ω) (hp ω hω)).mpr (hcross ω hω)
    have hloss : compressionLoss ψ ψ' E S = 0 := by
      rw [compressionLoss_def, sub_eq_zero, Finset.sum_congr rfl hsat_each, hsum_qfi,
        div_self hI.ne']
    exact isEfficientLCC_iff.mpr ⟨hE, hI, hp, hloss, hcap⟩

/-- Classical outcome Fisher information vanishes on every retained outcome of an efficient LCC
when `(⟪ψ, ψ'⟫_ℂ).re = 0`. -/
theorem IsEfficientLCC.clOutcomeQFI_eq_zero {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (h : IsEfficientLCC ψ ψ' E S) {ω : Ω}
    (hω : ω ∈ S) : clOutcomeQFI ψ ψ' E ω = 0 := by
  have hcross := (lcc_general_theorem h).2.1 ω hω
  rw [isEfficientLCC_iff] at h
  exact (clOutcomeQFI_eq_zero_iff hre (h.1.nonneg ω) (h.2.2.1 ω hω)).mpr
    (by rw [hcross, Complex.zero_re])

omit [CompleteSpace H] in
/-- For a unit-norm state `ψ`, the discarded outcomes of an efficient LCC carry strictly positive
total probability. -/
theorem IsEfficientLCC.sum_discarded_outcomeProb_pos [DecidableEq Ω] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (h : IsEfficientLCC ψ ψ' E S) :
    0 < ∑ ω ∈ Finset.univ \ S, outcomeProb ψ E ω := by
  have hlt := h.sum_prob_lt_one
  rw [isEfficientLCC_iff] at h
  have htot := sum_outcomeProb hψ h.1
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun ω ↦ outcomeProb ψ E ω)
  linarith

end GeneralLCC

section StructureTheorem

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonal-derivative weight `q_ω = Re ⟨ψ^⊥ | E_ω | ψ^⊥⟩` of an LCC outcome. -/
def lccWeight (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  (⟪normOrthDeriv ψ ψ', E ω (normOrthDeriv ψ ψ')⟫_ℂ).re

/-- Definitional expansion of `lccWeight`. -/
theorem lccWeight_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    lccWeight ψ ψ' E ω = (⟪normOrthDeriv ψ ψ', E ω (normOrthDeriv ψ ψ')⟫_ℂ).re := by rfl

/-- Gauge operator `Λ_ω = E_ω - q_ω |ψ^⊥⟩⟨ψ^⊥|` of an LCC outcome. -/
def lccGauge (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : H →L[ℂ] H :=
  E ω - (lccWeight ψ ψ' E ω : ℂ) • orthProj ψ ψ'

/-- Definitional expansion of `lccGauge`. -/
theorem lccGauge_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    lccGauge ψ ψ' E ω = E ω - (lccWeight ψ ψ' E ω : ℂ) • orthProj ψ ψ' := by rfl

/-- Pointwise evaluation of `lccGauge`. -/
@[simp]
theorem lccGauge_apply (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) (x : H) :
    lccGauge ψ ψ' E ω x = E ω x - (lccWeight ψ ψ' E ω : ℂ) • orthProj ψ ψ' x := by rfl

/-- Leakage probability `λ_ω = p(ω | x) = Re ⟨ψ | E_ω | ψ⟩` of an LCC outcome. -/
def lccLeakage (ψ : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  outcomeProb ψ E ω

/-- Definitional expansion of `lccLeakage`. -/
theorem lccLeakage_def (ψ : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    lccLeakage ψ E ω = outcomeProb ψ E ω := by rfl

/-- Self-adjointness of `lccGauge` for a POVM operator on a complete Hilbert space. -/
theorem lccGauge_isSelfAdjoint [CompleteSpace H] [Fintype Ω] {E : Ω → (H →L[ℂ] H)}
    (hE : IsOperatorPOVM E) (ψ ψ' : H) (ω : Ω) : IsSelfAdjoint (lccGauge ψ ψ' E ω) := by
  rw [lccGauge_def]
  refine (hE.isSelfAdjoint ω).sub ?_
  have hproj : IsSelfAdjoint (orthProj ψ ψ') := (orthProj_isPositive ψ ψ').isSelfAdjoint
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hproj.star_eq]

/-- Structure theorem for minimum-retained efficient LCCs: every retained POVM operator
decomposes as `E_ω = q_ω |ψ^⊥⟩⟨ψ^⊥| + Λ_ω` with `q_ω ∈ (0, 1]`, `∑_{ω ∈ S} q_ω = 1`,
vanishing `Λ_ω` cross/orthogonal expectations, `Re ⟨ψ | Λ_ω | ψ⟩ = λ_ω ∈ (0, 1)`,
`c = (∑_{ω ∈ S} λ_ω)⁻¹`, and `η = ∑_{ω ∈ S} q_ω / λ_ω`. -/
theorem lcc_structure_theorem [CompleteSpace H] [Fintype Ω] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (h : IsMinRetainedEfficientLCC ψ ψ' E S) :
    (∀ ω, E ω = (lccWeight ψ ψ' E ω : ℂ) • orthProj ψ ψ' + lccGauge ψ ψ' E ω) ∧
      (∀ ω ∈ S, 0 < lccWeight ψ ψ' E ω ∧ lccWeight ψ ψ' E ω ≤ 1) ∧
      (∑ ω ∈ S, lccWeight ψ ψ' E ω = 1) ∧
      (∀ ω ∈ S, ⟪normOrthDeriv ψ ψ', lccGauge ψ ψ' E ω (normOrthDeriv ψ ψ')⟫_ℂ = 0 ∧
        ⟪normOrthDeriv ψ ψ', lccGauge ψ ψ' E ω ψ⟫_ℂ = 0) ∧
      (∀ ω ∈ S, (⟪ψ, lccGauge ψ ψ' E ω ψ⟫_ℂ).re = lccLeakage ψ E ω ∧
        0 < lccLeakage ψ E ω ∧ lccLeakage ψ E ω < 1) ∧
      compressionCapacity ψ E S = (∑ ω ∈ S, lccLeakage ψ E ω)⁻¹ ∧
      compressionGain ψ ψ' E S = ∑ ω ∈ S, lccWeight ψ ψ' E ω / lccLeakage ψ E ω := by
  rw [isMinRetainedEfficientLCC_iff] at h
  rcases h with ⟨hEff, hret⟩
  rcases lcc_general_theorem hEff with ⟨hperp, hcross, hp, hlt, _⟩
  rw [isEfficientLCC_iff] at hEff
  rcases hEff with ⟨hE, hI, _, _, _⟩
  have hne : orthDeriv ψ ψ' ≠ 0 := (pureQFI_pos_iff ψ ψ').mp hI
  have hdecomp : ∀ ω, E ω = (lccWeight ψ ψ' E ω : ℂ) • orthProj ψ ψ' + lccGauge ψ ψ' E ω :=
    fun ω ↦ by rw [lccGauge_def]; abel
  have hq_nonneg : ∀ ω, 0 ≤ lccWeight ψ ψ' E ω := fun ω ↦ by
    rw [lccWeight_def, ← outcomeProb_def]
    exact outcomeProb_nonneg (normOrthDeriv ψ ψ') ω (hE.nonneg ω)
  have hq_sum : ∑ ω ∈ S, lccWeight ψ ψ' E ω = 1 := by
    have hre := congrArg Complex.re hperp
    simp only [sum_apply, inner_sum, Complex.re_sum, Complex.one_re] at hre
    simpa only [lccWeight_def] using hre
  have hq_bounds : ∀ ω ∈ S, 0 < lccWeight ψ ψ' E ω ∧ lccWeight ψ ψ' E ω ≤ 1 := by
    intro ω hω
    have hqfi_pos := (outcomeQFI_pos_iff ψ ψ' ω (hE.nonneg ω)).mpr (hret ω hω)
    rw [outcomeQFI_eq_pureQFI_mul_re, ← lccWeight_def] at hqfi_pos
    exact ⟨(mul_pos_iff_of_pos_left hI).mp hqfi_pos,
      (Finset.single_le_sum (fun ω' _ ↦ hq_nonneg ω') hω).trans_eq hq_sum⟩
  have hgauge_orth : ∀ ω ∈ S,
      ⟪normOrthDeriv ψ ψ', lccGauge ψ ψ' E ω (normOrthDeriv ψ ψ')⟫_ℂ = 0 ∧
        ⟪normOrthDeriv ψ ψ', lccGauge ψ ψ' E ω ψ⟫_ℂ = 0 := by
    intro ω hω
    refine ⟨?_, ?_⟩
    · have hreal : ⟪normOrthDeriv ψ ψ', E ω (normOrthDeriv ψ ψ')⟫_ℂ =
          (lccWeight ψ ψ' E ω : ℂ) := by
        rw [lccWeight_def]; exact inner_self_apply_of_nonneg (normOrthDeriv ψ ψ') (hE.nonneg ω)
      rw [lccGauge_apply, inner_sub_right, inner_smul_right, hreal, orthProj_apply_self hne,
        inner_self_eq_norm_sq_to_K, norm_normOrthDeriv hne]
      simp
    · have hcross_norm : ⟪normOrthDeriv ψ ψ', E ω ψ⟫_ℂ = 0 := by
        rw [normOrthDeriv_def, inner_smul_left, hcross ω hω, mul_zero]
      rw [lccGauge_apply, inner_sub_right, inner_smul_right, orthProj_apply_state hψ,
        inner_zero_right, mul_zero, sub_zero, hcross_norm]
  have hgauge_leak : ∀ ω ∈ S, (⟪ψ, lccGauge ψ ψ' E ω ψ⟫_ℂ).re = lccLeakage ψ E ω ∧
      0 < lccLeakage ψ E ω ∧ lccLeakage ψ E ω < 1 := fun ω hω ↦
    ⟨by rw [lccGauge_apply, orthProj_apply_state hψ, smul_zero, sub_zero, lccLeakage_def,
      outcomeProb_def], hp ω hω, (Finset.single_le_sum (fun ω' _ ↦
        outcomeProb_nonneg ψ ω' (hE.nonneg ω')) hω).trans_lt hlt⟩
  have hcap : compressionCapacity ψ E S = (∑ ω ∈ S, lccLeakage ψ E ω)⁻¹ := by
    simp only [compressionCapacity_def, lccLeakage_def]
  have hgain : compressionGain ψ ψ' E S = ∑ ω ∈ S, lccWeight ψ ψ' E ω / lccLeakage ψ E ω := by
    rw [compressionGain_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hpω := hp ω hω
    have hsat := (sat_avePostStateQFI_iff_inner ψ ψ' (hE.nonneg ω) hpω).mpr (hcross ω hω)
    rw [outcomeQFI_eq_pureQFI_mul_re, ← lccWeight_def] at hsat
    have hp0 := hpω.ne'
    have hI0 := hI.ne'
    have hpost : postStateQFI ψ ψ' E ω =
        pureQFI ψ ψ' * lccWeight ψ ψ' E ω / outcomeProb ψ E ω := by
      field_simp at hsat ⊢; linarith
    rw [lccLeakage_def, hpost]; field_simp
  exact ⟨hdecomp, hq_bounds, hq_sum, hgauge_orth, hgauge_leak, hcap, hgain⟩

/-- Uniform-leakage specialization: when `λ_ω = ε` for all `ω ∈ S`, `c = (|S| ε)⁻¹` and
`η = |S| c = ε⁻¹`. -/
theorem lcc_uniform_leakage [CompleteSpace H] [Fintype Ω] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (h : IsMinRetainedEfficientLCC ψ ψ' E S)
    {ε : ℝ} (hε : ∀ ω ∈ S, lccLeakage ψ E ω = ε) :
    compressionCapacity ψ E S = ((S.card : ℝ) * ε)⁻¹ ∧
      compressionGain ψ ψ' E S = (S.card : ℝ) * compressionCapacity ψ E S ∧
      compressionGain ψ ψ' E S = ε⁻¹ := by
  rcases lcc_structure_theorem hψ h with ⟨_, _, hq_sum, _, hleak, hcap, hgain⟩
  rw [isMinRetainedEfficientLCC_iff] at h
  obtain ⟨ω₀, hω₀⟩ := h.1.nonempty_retained
  have hε_pos : 0 < ε := by rw [← hε ω₀ hω₀]; exact (hleak ω₀ hω₀).2.1
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω₀, hω₀⟩)
  have hsum_lam : ∑ ω ∈ S, lccLeakage ψ E ω = (S.card : ℝ) * ε := by
    rw [Finset.sum_congr rfl fun ω hω ↦ hε ω hω, Finset.sum_const, nsmul_eq_mul]
  have hcap_eq : compressionCapacity ψ E S = ((S.card : ℝ) * ε)⁻¹ := by rw [hcap, hsum_lam]
  have hgain_eq : compressionGain ψ ψ' E S = ε⁻¹ := by
    rw [hgain, Finset.sum_congr rfl fun ω hω ↦ by rw [hε ω hω], ← Finset.sum_div, hq_sum, one_div]
  have hprod : compressionGain ψ ψ' E S = (S.card : ℝ) * compressionCapacity ψ E S := by
    rw [hgain_eq, hcap_eq, mul_inv]; field_simp [hcard_pos.ne', hε_pos.ne']
  exact ⟨hcap_eq, hprod, hgain_eq⟩

/-- Converse of the LCC structure theorem: any POVM satisfying the structural decomposition and
positivity/sum constraints on `S` is a minimum-retained efficient LCC with the exact `c` and `η`
formulas. -/
theorem lcc_structure_converse [CompleteSpace H] [Fintype Ω] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (hE : IsOperatorPOVM E) (hI : 0 < pureQFI ψ ψ')
    {q : Ω → ℝ} {Λ : Ω → (H →L[ℂ] H)} {lam : Ω → ℝ}
    (hdecomp : ∀ ω ∈ S, E ω = (q ω : ℂ) • orthProj ψ ψ' + Λ ω)
    (hq_pos : ∀ ω ∈ S, 0 < q ω) (hq_sum : ∑ ω ∈ S, q ω = 1)
    (hΛ_perp : ∀ ω ∈ S, ⟪normOrthDeriv ψ ψ', Λ ω (normOrthDeriv ψ ψ')⟫_ℂ = 0)
    (hΛ_cross : ∀ ω ∈ S, ⟪normOrthDeriv ψ ψ', Λ ω ψ⟫_ℂ = 0)
    (hΛ_diag : ∀ ω ∈ S, (⟪ψ, Λ ω ψ⟫_ℂ).re = lam ω)
    (hlam_pos : ∀ ω ∈ S, 0 < lam ω) (hlam_sum : ∑ ω ∈ S, lam ω < 1) :
    IsMinRetainedEfficientLCC ψ ψ' E S ∧
      compressionCapacity ψ E S = (∑ ω ∈ S, lam ω)⁻¹ ∧
      compressionGain ψ ψ' E S = ∑ ω ∈ S, q ω / lam ω := by
  have hne : orthDeriv ψ ψ' ≠ 0 := (pureQFI_pos_iff ψ ψ').mp hI
  have hp_eq : ∀ ω ∈ S, outcomeProb ψ E ω = lam ω := fun ω hω ↦ by
    rw [outcomeProb_def, hdecomp ω hω, add_apply, smul_apply, orthProj_apply_state hψ,
      smul_zero, zero_add, hΛ_diag ω hω]
  have hp_pos : ∀ ω ∈ S, 0 < outcomeProb ψ E ω := fun ω hω ↦ by
    rw [hp_eq ω hω]; exact hlam_pos ω hω
  have hp_lt : ∑ ω ∈ S, outcomeProb ψ E ω < 1 := by rwa [Finset.sum_congr rfl hp_eq]
  have hperp_each : ∀ ω ∈ S, ⟪normOrthDeriv ψ ψ', E ω (normOrthDeriv ψ ψ')⟫_ℂ = (q ω : ℂ) := by
    intro ω hω
    rw [hdecomp ω hω, add_apply, smul_apply, inner_add_right, inner_smul_right,
      orthProj_apply_self hne, inner_self_eq_norm_sq_to_K, norm_normOrthDeriv hne, hΛ_perp ω hω]
    simp
  have hperp : ⟪normOrthDeriv ψ ψ', (∑ ω ∈ S, E ω) (normOrthDeriv ψ ψ')⟫_ℂ = 1 := by
    simp only [sum_apply, inner_sum]
    rw [Finset.sum_congr rfl hperp_each, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
  have hcross : ∀ ω ∈ S, ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ = 0 := fun ω hω ↦ by
    rw [orthDeriv_eq_smul_normOrthDeriv, inner_smul_left, hdecomp ω hω, add_apply, smul_apply,
      orthProj_apply_state hψ, smul_zero, zero_add, hΛ_cross ω hω, mul_zero]
  have hEff := (isEfficientLCC_iff_conditions hE hI hp_pos hp_lt).mpr ⟨hperp, hcross⟩
  have hret : ∀ ω ∈ S, CFC.sqrt (E ω) (orthDeriv ψ ψ') ≠ 0 := fun ω hω ↦ by
    rw [← outcomeQFI_pos_iff ψ ψ' ω (hE.nonneg ω), outcomeQFI_eq_pureQFI_mul_re,
      hperp_each ω hω, Complex.ofReal_re]
    exact mul_pos hI (hq_pos ω hω)
  have hMin : IsMinRetainedEfficientLCC ψ ψ' E S :=
    isMinRetainedEfficientLCC_iff.mpr ⟨hEff, hret⟩
  have hstr := lcc_structure_theorem hψ hMin
  have hq_eq : ∀ ω ∈ S, lccWeight ψ ψ' E ω = q ω := fun ω hω ↦ by
    rw [lccWeight_def, hperp_each ω hω, Complex.ofReal_re]
  have hlam_eq : ∀ ω ∈ S, lccLeakage ψ E ω = lam ω := fun ω hω ↦ by
    rw [lccLeakage_def, hp_eq ω hω]
  refine ⟨hMin, ?_, ?_⟩
  · rw [hstr.2.2.2.2.2.1, Finset.sum_congr rfl hlam_eq]
  · rw [hstr.2.2.2.2.2.2]
    exact Finset.sum_congr rfl fun ω hω ↦ by rw [hq_eq ω hω, hlam_eq ω hω]

/-- When the gauge vanishes (`Λ_ω = 0`), `E_ω = q_ω |ψ^⊥⟩⟨ψ^⊥|` has zero outcome probability at
`ψ` (`‖ψ‖ = 1`), realizing a null POVM element. -/
theorem outcomeProb_smul_orthProj_eq_zero {ψ ψ' : H} (hψ : ‖ψ‖ = 1) (q : ℝ)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : E ω = (q : ℂ) • orthProj ψ ψ') :
    outcomeProb ψ E ω = 0 := by
  rw [outcomeProb_def, hE, smul_apply, orthProj_apply_state hψ, smul_zero, inner_zero_right,
    Complex.zero_re]

/-- Along a differentiable curve `ψ` with continuous derivative `ψ'`, a null operator
`E_ω = q |ψ_x^⊥⟩⟨ψ_x^⊥|` (`0 < q`) asymptotically achieves classical Fisher information `q I(ρ_x)`
as `y → x`. -/
theorem tendsto_clOutcomeQFI_smul_orthProj [CompleteSpace H] {ψ ψ' : ℝ → H} {x : ℝ}
    (hderiv : HasDerivAt ψ (ψ' x) x) (hcont : ContinuousAt ψ' x) (hψ : ‖ψ x‖ = 1)
    (hne : orthDeriv (ψ x) (ψ' x) ≠ 0) {q : ℝ} (hq : 0 < q)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : E ω = (q : ℂ) • orthProj (ψ x) (ψ' x)) :
    Filter.Tendsto (fun y ↦ clOutcomeQFI (ψ y) (ψ' y) E ω) (𝓝[≠] x)
      (𝓝 (q * pureQFI (ψ x) (ψ' x))) := by
  have hpos : 0 ≤ E ω := by rw [hE]; exact smul_ofReal_nonneg hq.le (orthProj_nonneg _ _)
  have hnull : E ω (ψ x) = 0 := by rw [hE, smul_apply, orthProj_apply_state hψ, smul_zero]
  have hnonzero : E ω (orthDeriv (ψ x) (ψ' x)) ≠ 0 := by
    rw [hE, smul_apply, orthDeriv_eq_smul_normOrthDeriv, map_smul, orthProj_apply_self hne,
      ← orthDeriv_eq_smul_normOrthDeriv]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') hne
  have hval : outcomeQFI (ψ x) (ψ' x) E ω = q * pureQFI (ψ x) (ψ' x) := by
    rw [outcomeQFI_eq_pureQFI_mul_re, hE, smul_apply, orthProj_apply_self hne, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_normOrthDeriv hne]
    simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    ring
  rw [← hval]
  exact tendsto_clOutcomeQFI_nullPOVM hderiv hcont hpos hnull hnonzero

end StructureTheorem

section PostselectedStateSensitivity

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Simplified parameter derivative of the normalized postselected state when
`Re ⟨ψ | ψ'⟩ = 0` and `Re ⟨∂_x^⊥ ψ | E_ω | ψ⟩ = 0`. -/
theorem postStateDeriv_eq_of_orth_re_zero [CompleteSpace H] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {K : Ω → (H →L[ℂ] H)} {ω : Ω}
    (hp : 0 < outcomeProb ψ (krausPOVM K) ω)
    (horth : (⟪orthDeriv ψ ψ', krausPOVM K ω ψ⟫_ℂ).re = 0) :
    postStateDeriv ψ ψ' K ω =
      ((outcomeProb ψ (krausPOVM K) ω ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • K ω ψ' := by
  have hp_norm := outcomeProb_krausPOVM ψ K ω
  have hnorm_pos : 0 < ‖K ω ψ‖ := by
    rw [hp_norm] at hp; exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hp
  have hprob_deriv : (⟪ψ', (K ω).adjoint (K ω ψ)⟫_ℂ).re = 0 := by
    have h1 := outcomeProbDeriv_eq_orthDeriv hre ω (krausPOVM_nonneg K ω)
    rw [outcomeProbDeriv_def, horth, mul_zero] at h1
    have h2 : (⟪ψ', krausPOVM K ω ψ⟫_ℂ).re = 0 := by linarith
    simpa only [krausPOVM_apply] using h2
  have hpow : outcomeProb ψ (krausPOVM K) ω ^ (-(1 / 2 : ℝ)) = ‖K ω ψ‖⁻¹ := by
    rw [hp_norm, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hnorm_pos.le]
  rw [postStateDeriv_def, hprob_deriv, Complex.ofReal_zero, zero_div, zero_smul, sub_zero, hpow,
    Complex.ofReal_inv]

/-- Canonical square-root Kraus operator `K_ω = √q_ω |ψ^⊥⟩⟨ψ^⊥| + √λ_ω |ψ⟩⟨ψ|` for an LCC with
gauge `Λ_ω = λ_ω |ψ⟩⟨ψ|`. -/
def canonicalLCCKraus (ψ ψ' : H) (q lam : Ω → ℝ) (ω : Ω) : H →L[ℂ] H :=
  (Real.sqrt (q ω) : ℂ) • orthProj ψ ψ' + (Real.sqrt (lam ω) : ℂ) • pureDensity ψ

/-- Definitional expansion of `canonicalLCCKraus`. -/
theorem canonicalLCCKraus_def (ψ ψ' : H) (q lam : Ω → ℝ) (ω : Ω) :
    canonicalLCCKraus ψ ψ' q lam ω =
      (Real.sqrt (q ω) : ℂ) • orthProj ψ ψ' + (Real.sqrt (lam ω) : ℂ) • pureDensity ψ := by
  rfl

/-- Pointwise evaluation of `canonicalLCCKraus`. -/
@[simp]
theorem canonicalLCCKraus_apply (ψ ψ' : H) (q lam : Ω → ℝ) (ω : Ω) (x : H) :
    canonicalLCCKraus ψ ψ' q lam ω x =
      (Real.sqrt (q ω) : ℂ) • orthProj ψ ψ' x + (Real.sqrt (lam ω) : ℂ) • pureDensity ψ x := by
  rfl

/-- The Kraus POVM element of `canonicalLCCKraus` equals `q_ω |ψ^⊥⟩⟨ψ^⊥| + λ_ω |ψ⟩⟨ψ|`. -/
theorem krausPOVM_canonicalLCCKraus [CompleteSpace H] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    (hne : orthDeriv ψ ψ' ≠ 0) {q lam : Ω → ℝ} {ω : Ω} (hq : 0 ≤ q ω) (hlam : 0 ≤ lam ω) :
    krausPOVM (canonicalLCCKraus ψ ψ' q lam) ω =
      (q ω : ℂ) • orthProj ψ ψ' + (lam ω : ℂ) • pureDensity ψ := by
  have hsa : IsSelfAdjoint (canonicalLCCKraus ψ ψ' q lam ω) := by
    rw [canonicalLCCKraus_def]
    refine IsSelfAdjoint.add ?_ ?_
    · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
        (orthProj_isPositive ψ ψ').isSelfAdjoint.star_eq]
    · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
        (pureDensity_isPositive ψ).isSelfAdjoint.star_eq]
  rw [krausPOVM_def, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq, canonicalLCCKraus_def,
    add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, orthProj_mul_self hne,
    orthProj_comp_pureDensity hψ, pureDensity_comp_orthProj hψ, pureDensity_mul_self hψ,
    smul_zero, add_zero, zero_add]
  have hsq_q : (Real.sqrt (q ω) : ℂ) * (Real.sqrt (q ω) : ℂ) = (q ω : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq
  have hsq_lam : (Real.sqrt (lam ω) : ℂ) * (Real.sqrt (lam ω) : ℂ) = (lam ω : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hlam
  rw [hsq_q, hsq_lam]

/-- Under `canonicalLCCKraus`, the normalized postselected state equals `ψ`. -/
theorem postState_canonicalLCCKraus {ψ ψ' : H} (hψ : ‖ψ‖ = 1) {q lam : Ω → ℝ} {ω : Ω}
    (hlam : 0 < lam ω) :
    postState ψ (canonicalLCCKraus ψ ψ' q lam) ω = ψ := by
  have hKψ : canonicalLCCKraus ψ ψ' q lam ω ψ = (Real.sqrt (lam ω) : ℂ) • ψ := by
    rw [canonicalLCCKraus_apply, orthProj_apply_state hψ, smul_zero, zero_add, pureDensity_apply,
      inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hnorm : ‖canonicalLCCKraus ψ ψ' q lam ω ψ‖ = Real.sqrt (lam ω) := by
    rw [hKψ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hψ, mul_one]
  have hsqrt_pos : (Real.sqrt (lam ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlam).ne'
  rw [postState_def, hnorm, hKψ, smul_smul, inv_mul_cancel₀ hsqrt_pos, one_smul]

/-- Parameter derivative of the postselected state under `canonicalLCCKraus` when
`Re ⟨ψ | ψ'⟩ = 0`: `∂_x |ψ_{x|ω}⟩ = |∂_x ψ⟩ + (√(q_ω / λ_ω) - 1) √g |ψ^⊥⟩`. -/
theorem postStateDeriv_canonicalLCCKraus [CompleteSpace H] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) (hne : orthDeriv ψ ψ' ≠ 0) {q lam : Ω → ℝ} {ω : Ω}
    (hq : 0 ≤ q ω) (hlam : 0 < lam ω) :
    postStateDeriv ψ ψ' (canonicalLCCKraus ψ ψ' q lam) ω =
      ψ' + ((Real.sqrt (q ω / lam ω) - 1) * Real.sqrt (fubiniStudyMetric ψ ψ') : ℂ) •
        normOrthDeriv ψ ψ' := by
  let K := canonicalLCCKraus ψ ψ' q lam
  have hE := krausPOVM_canonicalLCCKraus hψ hne hq hlam.le
  have hp_eq : outcomeProb ψ (krausPOVM K) ω = lam ω := by
    rw [outcomeProb_def, hE, add_apply, smul_apply, smul_apply, orthProj_apply_state hψ, smul_zero,
      zero_add, pureDensity_apply, inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow,
      one_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow,
      mul_one, Complex.ofReal_re]
  have horth : (⟪orthDeriv ψ ψ', krausPOVM K ω ψ⟫_ℂ).re = 0 := by
    rw [hE, add_apply, smul_apply, smul_apply, orthProj_apply_state hψ, smul_zero, zero_add,
      pureDensity_apply, inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow, one_smul,
      inner_smul_right, inner_right_orthDeriv hψ, mul_zero, Complex.zero_re]
  have hp_pos : 0 < outcomeProb ψ (krausPOVM K) ω := by rwa [hp_eq]
  have hderiv := postStateDeriv_eq_of_orth_re_zero hre hp_pos horth
  have hpow : outcomeProb ψ (krausPOVM K) ω ^ (-(1 / 2 : ℝ)) = (Real.sqrt (lam ω))⁻¹ := by
    rw [hp_eq, Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow]
  have hproj_ψ' : orthProj ψ ψ' ψ' = orthDeriv ψ ψ' := by
    have hsplit : ψ' = orthDeriv ψ ψ' + ⟪ψ, ψ'⟫_ℂ • ψ := by simp [orthDeriv_def]
    nth_rw 2 [hsplit]
    rw [map_add, map_smul, orthProj_apply_state hψ, smul_zero, add_zero,
      orthDeriv_eq_smul_normOrthDeriv, map_smul, orthProj_apply_self hne]
  have hKψ' : K ω ψ' = (Real.sqrt (q ω) : ℂ) • orthDeriv ψ ψ' +
      (Real.sqrt (lam ω) : ℂ) • (⟪ψ, ψ'⟫_ℂ • ψ) := by
    rw [canonicalLCCKraus_apply, hproj_ψ', pureDensity_apply]
  have hsqrt_pos : (Real.sqrt (lam ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlam).ne'
  have hdiv : ((Real.sqrt (lam ω))⁻¹ : ℂ) * (Real.sqrt (q ω) : ℂ) =
      (Real.sqrt (q ω / lam ω) : ℂ) := by
    rw [Real.sqrt_div hq]; push_cast; ring
  rw [hderiv, hpow, hKψ', smul_add, smul_smul, Complex.ofReal_inv, hdiv, smul_smul,
    inv_mul_cancel₀ hsqrt_pos, one_smul]
  have hdecomp : ψ' = (Real.sqrt (fubiniStudyMetric ψ ψ') : ℂ) • normOrthDeriv ψ ψ' +
      ⟪ψ, ψ'⟫_ℂ • ψ := by
    rw [← orthDeriv_eq_smul_normOrthDeriv]; simp [orthDeriv_def]
  rw [orthDeriv_eq_smul_normOrthDeriv]
  conv_rhs => arg 1; rw [hdecomp]
  module

end PostselectedStateSensitivity

section BinaryAndTwoLevelLCC

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Single-outcome postselection specialization: when `S = {ω₀}`, `q_{ω₀} = 1` and
`c = η = p(ω₀ | x)⁻¹`. -/
theorem lcc_binary_retained [CompleteSpace H] [Fintype Ω] {ψ ψ' : H}
    {E : Ω → (H →L[ℂ] H)} {ω₀ : Ω} (h : IsEfficientLCC ψ ψ' E {ω₀}) :
    lccWeight ψ ψ' E ω₀ = 1 ∧
      compressionCapacity ψ E {ω₀} = (outcomeProb ψ E ω₀)⁻¹ ∧
      compressionGain ψ ψ' E {ω₀} = (outcomeProb ψ E ω₀)⁻¹ := by
  have hgen := lcc_general_theorem h
  have hq : lccWeight ψ ψ' E ω₀ = 1 := by
    have hre := congrArg Complex.re hgen.1
    simp only [Finset.sum_singleton, Complex.one_re] at hre
    simpa only [lccWeight_def] using hre
  have hcap : compressionCapacity ψ E {ω₀} = (outcomeProb ψ E ω₀)⁻¹ := by
    rw [compressionCapacity_def, Finset.sum_singleton]
  rw [isEfficientLCC_iff] at h
  rcases h with ⟨_, hI, hp, hloss, _⟩
  rw [compressionLoss_def, Finset.sum_singleton, sub_eq_zero] at hloss
  have hI0 : pureQFI ψ ψ' ≠ 0 := hI.ne'
  have hp0 : outcomeProb ψ E ω₀ ≠ 0 := (hp ω₀ (Finset.mem_singleton_self ω₀)).ne'
  have hpost : postStateQFI ψ ψ' E ω₀ = pureQFI ψ ψ' / outcomeProb ψ E ω₀ := by
    have hmul := (div_eq_one_iff_eq hI0).mp hloss.symm
    field_simp; linarith
  have hgain : compressionGain ψ ψ' E {ω₀} = (outcomeProb ψ E ω₀)⁻¹ := by
    rw [compressionGain_def, Finset.sum_singleton, hpost]; field_simp
  exact ⟨hq, hcap, hgain⟩

/-- Jenne–Arvidsson–Shukur binary compression POVM `(E_✓, 1 - E_✓)` where
`E_✓ = (λ - 1) |ψ⟩⟨ψ| + I` and `E_× = (1 - λ) |ψ⟩⟨ψ|`. -/
def jasBinaryPOVM (ψ : H) (lam : ℝ) : Bool → (H →L[ℂ] H)
  | true => (lam - 1 : ℂ) • pureDensity ψ + 1
  | false => (1 - lam : ℂ) • pureDensity ψ

/-- Definitional expansion of `jasBinaryPOVM`. -/
theorem jasBinaryPOVM_def (ψ : H) (lam : ℝ) (b : Bool) :
    jasBinaryPOVM ψ lam b =
      if b then (lam - 1 : ℂ) • pureDensity ψ + 1 else (1 - lam : ℂ) • pureDensity ψ := by
  cases b <;> rfl

/-- Evaluation of `jasBinaryPOVM` on `true`. -/
@[simp]
theorem jasBinaryPOVM_true (ψ : H) (lam : ℝ) :
    jasBinaryPOVM ψ lam true = (lam - 1 : ℂ) • pureDensity ψ + 1 := by rfl

/-- Evaluation of `jasBinaryPOVM` on `false`. -/
@[simp]
theorem jasBinaryPOVM_false (ψ : H) (lam : ℝ) :
    jasBinaryPOVM ψ lam false = (1 - lam : ℂ) • pureDensity ψ := by rfl

/-- For a unit vector `ψ` and `0 ≤ λ ≤ 1`, `jasBinaryPOVM ψ λ` is a valid operator POVM. -/
theorem jasBinaryPOVM_isOperatorPOVM {ψ : H} (hψ : ‖ψ‖ = 1) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : IsOperatorPOVM (jasBinaryPOVM ψ lam) := by
  rw [isOperatorPOVM_iff]
  refine ⟨?_, ?_⟩
  · intro b
    cases b
    · rw [jasBinaryPOVM_false, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact smul_ofReal_nonneg (sub_nonneg.mpr h1) (pureDensity_nonneg ψ)
    · rw [jasBinaryPOVM_true, ContinuousLinearMap.nonneg_iff_isPositive,
        ContinuousLinearMap.isPositive_iff_complex]
      intro x
      have hinner : ⟪((lam - 1 : ℂ) • pureDensity ψ + 1) x, x⟫_ℂ =
          ((‖x‖ ^ 2 - (1 - lam) * ‖⟪ψ, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [add_apply, smul_apply, one_apply_eq_self, pureDensity_apply, inner_add_left,
          inner_smul_left, map_sub, map_one, Complex.conj_ofReal]
        have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have hpx : (starRingEnd ℂ) ⟪ψ, x⟫_ℂ * ⟪ψ, x⟫_ℂ = ((‖⟪ψ, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hxx, hpx]; push_cast; ring
      have hcs : ‖⟪ψ, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h := norm_inner_le_norm (𝕜 := ℂ) ψ x; rw [hψ, one_mul] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      have hnonneg : 0 ≤ ‖x‖ ^ 2 - (1 - lam) * ‖⟪ψ, x⟫_ℂ‖ ^ 2 := by
        have hmul := mul_le_mul (sub_le_self 1 h0) hcs (sq_nonneg _) zero_le_one
        linarith
      rw [hinner]
      exact ⟨rfl, hnonneg⟩
  · rw [Fintype.sum_bool, jasBinaryPOVM_true, jasBinaryPOVM_false]
    ext x
    simp only [add_apply, smul_apply, one_apply_eq_self]
    module

/-- Decomposition of `jasBinaryPOVM ψ λ true` into `|ψ^⊥⟩⟨ψ^⊥| + (λ |ψ⟩⟨ψ| + P₀)`. -/
theorem jasBinaryPOVM_true_eq_orthProj_add (ψ ψ' : H) (lam : ℝ) :
    jasBinaryPOVM ψ lam true =
      orthProj ψ ψ' + ((lam : ℂ) • pureDensity ψ + (1 - pureDensity ψ - orthProj ψ ψ')) := by
  rw [jasBinaryPOVM_true]
  ext x
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
  module

/-- The Jenne–Arvidsson–Shukur channel is a minimum-retained efficient LCC with `c = η = λ⁻¹`. -/
theorem jasBinaryPOVM_isMinRetainedEfficientLCC [CompleteSpace H] {ψ ψ' : H} (hψ : ‖ψ‖ = 1)
    (hne : orthDeriv ψ ψ' ≠ 0) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsMinRetainedEfficientLCC ψ ψ' (jasBinaryPOVM ψ lam) {true} ∧
      compressionCapacity ψ (jasBinaryPOVM ψ lam) {true} = lam⁻¹ ∧
      compressionGain ψ ψ' (jasBinaryPOVM ψ lam) {true} = lam⁻¹ := by
  let q : Bool → ℝ := fun _ ↦ 1
  let Λ : Bool → (H →L[ℂ] H) :=
    fun _ ↦ (lam : ℂ) • pureDensity ψ + (1 - pureDensity ψ - orthProj ψ ψ')
  let lamFn : Bool → ℝ := fun _ ↦ lam
  have hpψ : pureDensity ψ ψ = ψ := by
    rw [pureDensity_apply, inner_self_eq_norm_sq_to_K, hψ]; simp
  have hdecomp : ∀ ω ∈ ({true} : Finset Bool),
      jasBinaryPOVM ψ lam ω = (q ω : ℂ) • orthProj ψ ψ' + Λ ω := fun ω hω ↦ by
    rw [Finset.mem_singleton.mp hω, jasBinaryPOVM_true_eq_orthProj_add ψ ψ' lam]; simp [q, Λ]
  have hΛ_perp : ∀ ω ∈ ({true} : Finset Bool),
      ⟪normOrthDeriv ψ ψ', Λ ω (normOrthDeriv ψ ψ')⟫_ℂ = 0 := fun ω _ ↦ by
    simp only [Λ, add_apply, sub_apply, smul_apply, one_apply_eq_self,
      pureDensity_apply_normOrthDeriv hψ, orthProj_apply_self hne, smul_zero, sub_zero, sub_self,
      zero_add, inner_zero_right]
  have hΛ_cross : ∀ ω ∈ ({true} : Finset Bool), ⟪normOrthDeriv ψ ψ', Λ ω ψ⟫_ℂ = 0 := fun ω _ ↦ by
    simp only [Λ, add_apply, sub_apply, smul_apply, one_apply_eq_self, hpψ,
      orthProj_apply_state hψ, sub_self, add_zero, inner_smul_right,
      inner_right_normOrthDeriv hψ, mul_zero]
  have hΛ_diag : ∀ ω ∈ ({true} : Finset Bool), (⟪ψ, Λ ω ψ⟫_ℂ).re = lamFn ω := fun ω _ ↦ by
    simp only [Λ, lamFn, add_apply, sub_apply, smul_apply, one_apply_eq_self, hpψ,
      orthProj_apply_state hψ, sub_self, add_zero, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hψ]
    simp
  have hconv := lcc_structure_converse hψ (jasBinaryPOVM_isOperatorPOVM hψ h0.le h1.le)
    ((pureQFI_pos_iff ψ ψ').mpr hne) hdecomp (fun _ _ ↦ zero_lt_one) (by simp [q]) hΛ_perp
    hΛ_cross hΛ_diag (fun _ _ ↦ h0) (by simpa [lamFn] using h1)
  simpa [lamFn, q] using hconv

private lemma euclideanTwo_orthonormal_expansion {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (x : EuclideanSpace ℂ (Fin 2)) :
    x = ⟪u, x⟫_ℂ • u + ⟪v, x⟫_ℂ • v := by
  let w : EuclideanSpace ℂ (Fin 2) := x - ⟪u, x⟫_ℂ • u - ⟪v, x⟫_ℂ • v
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have huw : ⟪u, w⟫_ℂ = 0 := by
    simp [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, huv]
  have hvw : ⟪v, w⟫_ℂ = 0 := by
    simp [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv, hvu]
  have hw0 : w = 0 := by
    by_contra hw_ne
    let wn : EuclideanSpace ℂ (Fin 2) := (‖w‖ : ℂ)⁻¹ • w
    have hwn : ‖wn‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have huwn : ⟪u, wn⟫_ℂ = 0 := by rw [inner_smul_right, huw, mul_zero]
    have hvwn : ⟪v, wn⟫_ℂ = 0 := by rw [inner_smul_right, hvw, mul_zero]
    let f : Fin 3 → EuclideanSpace ℂ (Fin 2) := ![u, v, wn]
    have horth : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, inner_self_eq_norm_sq_to_K, hu, hv, hwn, huv, hvu, huwn, hvwn, ← inner_conj_symm]
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
    omega
  have hsub : x - (⟪u, x⟫_ℂ • u + ⟪v, x⟫_ℂ • v) = 0 := by
    rw [← hw0]; dsimp only [w]; abel
  exact sub_eq_zero.mp hsub

/-- In a two-level system `EuclideanSpace ℂ (Fin 2)`, any self-adjoint gauge operator `Λ`
satisfying `⟨ψ^⊥ | Λ | ψ^⊥⟩ = 0`, `⟨ψ^⊥ | Λ | ψ⟩ = 0`, and `⟨ψ | Λ | ψ⟩ = λ` equals `λ |ψ⟩⟨ψ|`. -/
theorem twoLevel_gauge_unique {ψ ψ' : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1)
    (hne : orthDeriv ψ ψ' ≠ 0)
    {Λ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hsa : IsSelfAdjoint Λ)
    (hvv : ⟪normOrthDeriv ψ ψ', Λ (normOrthDeriv ψ ψ')⟫_ℂ = 0)
    (hvu : ⟪normOrthDeriv ψ ψ', Λ ψ⟫_ℂ = 0)
    {lam : ℝ} (huu : ⟪ψ, Λ ψ⟫_ℂ = (lam : ℂ)) :
    Λ = (lam : ℂ) • pureDensity ψ := by
  let v := normOrthDeriv ψ ψ'
  have hv : ‖v‖ = 1 := norm_normOrthDeriv hne
  have huv : ⟪ψ, v⟫_ℂ = 0 := inner_left_normOrthDeriv hψ
  have hsym : (Λ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric :=
    hsa.isSymmetric
  have hΛv_proj_u : ⟪ψ, Λ v⟫_ℂ = 0 := by
    have h1 : ⟪Λ ψ, v⟫_ℂ = ⟪ψ, Λ v⟫_ℂ := hsym ψ v
    rw [← h1, ← inner_conj_symm, hvu, map_zero]
  have hΛu : Λ ψ = (lam : ℂ) • ψ := by
    rw [euclideanTwo_orthonormal_expansion hψ hv huv (Λ ψ), huu, hvu, zero_smul, add_zero]
  have hΛv : Λ v = 0 := by
    rw [euclideanTwo_orthonormal_expansion hψ hv huv (Λ v), hΛv_proj_u, hvv]; simp
  ext x
  conv_lhs => rw [euclideanTwo_orthonormal_expansion hψ hv huv x]
  simp only [map_add, map_smul, hΛu, hΛv, smul_zero, add_zero, smul_apply, pureDensity_apply,
    smul_smul, mul_comm]

/-- For a two-level minimum-retained efficient LCC, every retained POVM element has the forced
form `E_ω = q_ω |ψ^⊥⟩⟨ψ^⊥| + λ_ω |ψ⟩⟨ψ|`. -/
theorem twoLevel_lcc_eq_orthProj_add_smul_pureDensity [Fintype Ω]
    {ψ ψ' : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1)
    {E : Ω → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))} {S : Finset Ω}
    (h : IsMinRetainedEfficientLCC ψ ψ' E S) {ω : Ω} (hω : ω ∈ S) :
    lccGauge ψ ψ' E ω = (lccLeakage ψ E ω : ℂ) • pureDensity ψ ∧
      E ω = (lccWeight ψ ψ' E ω : ℂ) • orthProj ψ ψ' +
        (lccLeakage ψ E ω : ℂ) • pureDensity ψ := by
  have hstr := lcc_structure_theorem hψ h
  rw [isMinRetainedEfficientLCC_iff, isEfficientLCC_iff] at h
  have hne : orthDeriv ψ ψ' ≠ 0 := (pureQFI_pos_iff ψ ψ').mp h.1.2.1
  have huu : ⟪ψ, lccGauge ψ ψ' E ω ψ⟫_ℂ = (lccLeakage ψ E ω : ℂ) := by
    rw [lccGauge_apply, orthProj_apply_state hψ, smul_zero, sub_zero,
      inner_self_apply_of_nonneg ψ (h.1.1.nonneg ω), lccLeakage_def, outcomeProb_def]
  have hgauge := twoLevel_gauge_unique hψ hne (lccGauge_isSelfAdjoint h.1.1 ψ ψ' ω)
    (hstr.2.2.2.1 ω hω).1 (hstr.2.2.2.1 ω hω).2 huu
  refine ⟨hgauge, ?_⟩
  have heq := hstr.1 ω
  rwa [hgauge] at heq

/-- Two-level state `|ψ_x⟩ = cos(x Δ / 2) |0⟩ + i sin(x Δ / 2) |1⟩`. -/
def twoLevelState (Δ x : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![Complex.cos (x * Δ / 2), Complex.I * Complex.sin (x * Δ / 2)]

/-- Definitional expansion of `twoLevelState`. -/
theorem twoLevelState_def (Δ x : ℝ) :
    twoLevelState Δ x =
      WithLp.toLp 2 ![Complex.cos (x * Δ / 2), Complex.I * Complex.sin (x * Δ / 2)] := by rfl

/-- Coordinate evaluation of `twoLevelState`. -/
@[simp]
theorem twoLevelState_apply (Δ x : ℝ) (i : Fin 2) :
    twoLevelState Δ x i = ![Complex.cos (x * Δ / 2), Complex.I * Complex.sin (x * Δ / 2)] i := by
  rfl

/-- Derivative `|∂_x ψ_x⟩ = -(Δ / 2) sin(x Δ / 2) |0⟩ + i (Δ / 2) cos(x Δ / 2) |1⟩`. -/
def twoLevelStateDeriv (Δ x : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2
    ![-(Δ / 2 : ℂ) * Complex.sin (x * Δ / 2), Complex.I * (Δ / 2 : ℂ) * Complex.cos (x * Δ / 2)]

/-- Definitional expansion of `twoLevelStateDeriv`. -/
theorem twoLevelStateDeriv_def (Δ x : ℝ) :
    twoLevelStateDeriv Δ x =
      WithLp.toLp 2
        ![-(Δ / 2 : ℂ) * Complex.sin (x * Δ / 2),
          Complex.I * (Δ / 2 : ℂ) * Complex.cos (x * Δ / 2)] := by rfl

/-- Coordinate evaluation of `twoLevelStateDeriv`. -/
@[simp]
theorem twoLevelStateDeriv_apply (Δ x : ℝ) (i : Fin 2) :
    twoLevelStateDeriv Δ x i =
      ![-(Δ / 2 : ℂ) * Complex.sin (x * Δ / 2),
        Complex.I * (Δ / 2 : ℂ) * Complex.cos (x * Δ / 2)] i := by rfl

/-- Differentiability of `twoLevelState Δ` at `x : ℝ`. -/
theorem hasDerivAt_twoLevelState (Δ x : ℝ) :
    HasDerivAt (twoLevelState Δ) (twoLevelStateDeriv Δ x) x := by
  have harg : HasDerivAt (fun z : ℂ ↦ z * (Δ : ℂ) / 2) ((Δ : ℂ) / 2) (x : ℂ) := by
    simpa [one_mul] using ((hasDerivAt_id (x : ℂ)).mul_const (Δ : ℂ)).div_const 2
  have hcos : HasDerivAt (fun t : ℝ ↦ Complex.cos ((t : ℂ) * (Δ : ℂ) / 2))
      (-(Δ / 2 : ℂ) * Complex.sin ((x : ℂ) * (Δ : ℂ) / 2)) x := by
    have h1 := ((Complex.hasDerivAt_cos ((x : ℂ) * (Δ : ℂ) / 2)).comp (x : ℂ) harg).comp_ofReal
    exact h1.congr_deriv (by ring)
  have hsin : HasDerivAt (fun t : ℝ ↦ Complex.I * Complex.sin ((t : ℂ) * (Δ : ℂ) / 2))
      (Complex.I * (Δ / 2 : ℂ) * Complex.cos ((x : ℂ) * (Δ : ℂ) / 2)) x := by
    have h1 :=
      (((Complex.hasDerivAt_sin ((x : ℂ) * (Δ : ℂ) / 2)).comp (x : ℂ) harg).comp_ofReal).const_mul
        Complex.I
    exact h1.congr_deriv (by ring)
  have hsum : HasDerivAt (fun t : ℝ ↦
      Complex.cos ((t : ℂ) * (Δ : ℂ) / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        (Complex.I * Complex.sin ((t : ℂ) * (Δ : ℂ) / 2)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      ((-(Δ / 2 : ℂ) * Complex.sin ((x : ℂ) * (Δ : ℂ) / 2)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        (Complex.I * (Δ / 2 : ℂ) * Complex.cos ((x : ℂ) * (Δ : ℂ) / 2)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) x :=
    (hcos.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).add
      (hsin.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
  have hfn : (fun t : ℝ ↦
      Complex.cos ((t : ℂ) * (Δ : ℂ) / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        (Complex.I * Complex.sin ((t : ℂ) * (Δ : ℂ) / 2)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      twoLevelState Δ := by
    ext t i; fin_cases i <;> simp
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  ext i
  fin_cases i <;> simp

/-- Unit normalization `‖twoLevelState Δ x‖ = 1` for all `Δ, x : ℝ`. -/
@[simp]
theorem norm_twoLevelState (Δ x : ℝ) : ‖twoLevelState Δ x‖ = 1 := by
  have hinner : ⟪twoLevelState Δ x, twoLevelState Δ x⟫_ℂ = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
      twoLevelState_apply, Matrix.cons_val_zero, Matrix.cons_val_one, starRingEnd_apply]
    rw [show (x : ℂ) * (Δ : ℂ) / 2 = ((x * Δ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have htrig : (Real.cos (x * Δ / 2) : ℂ) ^ 2 + (Real.sin (x * Δ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (x * Δ / 2)
    calc
      _ = (Real.cos (x * Δ / 2) : ℂ) ^ 2 + (Real.sin (x * Δ / 2) : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      _ = 1 := htrig
  have hre : ‖twoLevelState Δ x‖ ^ 2 = 1 :=
    Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      simpa [inner_self_eq_norm_sq_to_K] using hinner
  nlinarith [norm_nonneg (twoLevelState Δ x)]

/-- Vanishing inner product `⟨ψ_x | ∂_x ψ_x⟩ = 0` for `twoLevelState`. -/
@[simp]
theorem inner_twoLevelState_deriv (Δ x : ℝ) :
    ⟪twoLevelState Δ x, twoLevelStateDeriv Δ x⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    twoLevelState_apply, twoLevelStateDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    starRingEnd_apply]
  rw [show (x : ℂ) * (Δ : ℂ) / 2 = ((x * Δ / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring_nf; rw [Complex.I_sq]; ring

/-- The orthogonal derivative of `twoLevelState Δ x` equals `twoLevelStateDeriv Δ x`. -/
@[simp]
theorem orthDeriv_twoLevelState (Δ x : ℝ) :
    orthDeriv (twoLevelState Δ x) (twoLevelStateDeriv Δ x) = twoLevelStateDeriv Δ x := by
  rw [orthDeriv_def, inner_twoLevelState_deriv, zero_smul, sub_zero]

/-- Exact pure-state QFI `I(ρ_x) = Δ²` for `twoLevelState Δ x`. -/
theorem pureQFI_twoLevelState (Δ x : ℝ) :
    pureQFI (twoLevelState Δ x) (twoLevelStateDeriv Δ x) = Δ ^ 2 := by
  have hinner : ⟪twoLevelStateDeriv Δ x, twoLevelStateDeriv Δ x⟫_ℂ = ((Δ ^ 2 / 4 : ℝ) : ℂ) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
      twoLevelStateDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, starRingEnd_apply]
    rw [show (x : ℂ) * (Δ : ℂ) / 2 = ((x * Δ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [star_mul', star_neg, star_div₀, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat]
    have htrig : (Real.cos (x * Δ / 2) : ℂ) ^ 2 + (Real.sin (x * Δ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (x * Δ / 2)
    calc
      _ = ((Δ : ℂ) ^ 2 / 4) *
            ((Real.cos (x * Δ / 2) : ℂ) ^ 2 + (Real.sin (x * Δ / 2) : ℂ) ^ 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      _ = ((Δ ^ 2 / 4 : ℝ) : ℂ) := by rw [htrig, mul_one]; push_cast; ring
  have hre : ‖twoLevelStateDeriv Δ x‖ ^ 2 = Δ ^ 2 / 4 :=
    Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow]
      simpa [inner_self_eq_norm_sq_to_K] using hinner
  rw [pureQFI_def, fubiniStudyMetric_def, orthDeriv_twoLevelState, hre]
  ring

/-- Normalized orthogonal derivative `|ψ_x^⊥⟩` of `twoLevelState Δ x` when `Δ ≠ 0`. -/
theorem normOrthDeriv_twoLevelState {Δ : ℝ} (hΔ : Δ ≠ 0) (x : ℝ) :
    normOrthDeriv (twoLevelState Δ x) (twoLevelStateDeriv Δ x) =
      (Δ / |Δ| : ℂ) •
        WithLp.toLp 2 ![-Complex.sin (x * Δ / 2), Complex.I * Complex.cos (x * Δ / 2)] := by
  have hnorm : ‖orthDeriv (twoLevelState Δ x) (twoLevelStateDeriv Δ x)‖ = |Δ| / 2 := by
    have hsq : ‖orthDeriv (twoLevelState Δ x) (twoLevelStateDeriv Δ x)‖ ^ 2 = (|Δ| / 2) ^ 2 := by
      have hq := pureQFI_twoLevelState Δ x
      rw [pureQFI_def, fubiniStudyMetric_def] at hq
      rw [div_pow, sq_abs]; linarith
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  rw [normOrthDeriv_def, hnorm, orthDeriv_twoLevelState]
  have habs : ((|Δ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hΔ)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, twoLevelStateDeriv_apply,
      Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, twoLevelStateDeriv_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp

/-- Exact `2 × 2` matrix of the two-level lossless compression channel operator
`E_✓ = |ψ_x^⊥⟩⟨ψ_x^⊥| + λ |ψ_x⟩⟨ψ_x|` for `twoLevelState`, including the factor `1/2` in the
off-diagonal entries. -/
def twoLevelLCCMatrix (Δ lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(lam : ℂ) * Complex.cos (x * Δ / 2) ^ 2 + Complex.sin (x * Δ / 2) ^ 2,
      (Complex.I / 2) * (1 - (lam : ℂ)) * Complex.sin (x * Δ)],
    ![-(Complex.I / 2) * (1 - (lam : ℂ)) * Complex.sin (x * Δ),
      Complex.cos (x * Δ / 2) ^ 2 + (lam : ℂ) * Complex.sin (x * Δ / 2) ^ 2]]

/-- Definitional expansion of `twoLevelLCCMatrix`. -/
theorem twoLevelLCCMatrix_def (Δ lam x : ℝ) :
    twoLevelLCCMatrix Δ lam x =
      ![![(lam : ℂ) * Complex.cos (x * Δ / 2) ^ 2 + Complex.sin (x * Δ / 2) ^ 2,
          (Complex.I / 2) * (1 - (lam : ℂ)) * Complex.sin (x * Δ)],
        ![-(Complex.I / 2) * (1 - (lam : ℂ)) * Complex.sin (x * Δ),
          Complex.cos (x * Δ / 2) ^ 2 + (lam : ℂ) * Complex.sin (x * Δ / 2) ^ 2]] := by rfl

/-- The linear operator induced by `twoLevelLCCMatrix Δ λ x` equals
`|ψ_x^⊥⟩⟨ψ_x^⊥| + λ |ψ_x⟩⟨ψ_x|` whenever `Δ ≠ 0`. -/
theorem toEuclideanCLM_twoLevelLCCMatrix {Δ : ℝ} (hΔ : Δ ≠ 0) (lam x : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x) =
      orthProj (twoLevelState Δ x) (twoLevelStateDeriv Δ x) +
        (lam : ℂ) • pureDensity (twoLevelState Δ x) := by
  have hsgn : ((Δ / |Δ| : ℝ) : ℂ) ^ 2 = 1 := by
    have h1 : (Δ / |Δ| : ℝ) ^ 2 = 1 := by
      rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hΔ)]
    exact_mod_cast h1
  have h2sin : Complex.sin ((x : ℂ) * (Δ : ℂ)) =
      2 * Complex.sin ((x : ℂ) * (Δ : ℂ) / 2) * Complex.cos ((x : ℂ) * (Δ : ℂ) / 2) := by
    rw [show (x : ℂ) * (Δ : ℂ) = 2 * ((x : ℂ) * (Δ : ℂ) / 2) by ring, Complex.sin_two_mul]
    ring
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, twoLevelLCCMatrix_def, add_apply, smul_apply,
    orthProj_apply, normOrthDeriv_twoLevelState hΔ x, pureDensity_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, twoLevelState_apply,
    starRingEnd_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h2sin, show (x : ℂ) * (Δ : ℂ) / 2 = ((x * Δ / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div]
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (v 0 * (Real.sin (x * Δ / 2) : ℂ) ^ 2 +
            v 1 * (Complex.I * (Real.cos (x * Δ / 2) : ℂ) * (Real.sin (x * Δ / 2) : ℂ))) *
              ((Δ / |Δ| : ℝ) : ℂ) ^ 2 +
            (lam : ℂ) * (v 0 * (Real.cos (x * Δ / 2) : ℂ) ^ 2 +
              v 1 * (-(Complex.I * (Real.sin (x * Δ / 2) : ℂ)) *
                (Real.cos (x * Δ / 2) : ℂ))) := by
        rw [hsgn, mul_one]; ring
      _ = _ := by ring
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (v 0 * (-(Complex.I * (Real.sin (x * Δ / 2) : ℂ)) * (Real.cos (x * Δ / 2) : ℂ)) +
            v 1 * (Real.cos (x * Δ / 2) : ℂ) ^ 2) * ((Δ / |Δ| : ℝ) : ℂ) ^ 2 +
            (lam : ℂ) * (v 0 * (Complex.I * (Real.cos (x * Δ / 2) : ℂ) *
                (Real.sin (x * Δ / 2) : ℂ)) +
              v 1 * (Real.sin (x * Δ / 2) : ℂ) ^ 2) := by
        rw [hsgn, mul_one]; ring
      _ = _ := by ring_nf; rw [Complex.I_sq]; ring

/-- Binary POVM formed by `twoLevelLCCMatrix Δ λ x` and its complement. -/
def twoLevelLCCPOVM (Δ lam x : ℝ) : Bool →
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | true => Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x)
  | false => 1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x)

/-- Definitional expansion of `twoLevelLCCPOVM`. -/
theorem twoLevelLCCPOVM_def (Δ lam x : ℝ) (b : Bool) :
    twoLevelLCCPOVM Δ lam x b =
      if b then Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x)
      else 1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x) := by
  cases b <;> rfl

/-- Evaluation of `twoLevelLCCPOVM` on `true`. -/
@[simp]
theorem twoLevelLCCPOVM_true (Δ lam x : ℝ) :
    twoLevelLCCPOVM Δ lam x true = Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x) := by
  rfl

/-- Evaluation of `twoLevelLCCPOVM` on `false`. -/
@[simp]
theorem twoLevelLCCPOVM_false (Δ lam x : ℝ) :
    twoLevelLCCPOVM Δ lam x false =
      1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam x) := by rfl

/-- The exact two-level phase-estimation channel `twoLevelLCCPOVM` is a minimum-retained
efficient LCC for all `x : ℝ`, whenever `Δ ≠ 0` and `0 < λ < 1`. -/
theorem twoLevelLCCPOVM_isMinRetainedEfficientLCC {Δ : ℝ} (hΔ : Δ ≠ 0) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (x : ℝ) :
    IsMinRetainedEfficientLCC (twoLevelState Δ x) (twoLevelStateDeriv Δ x)
        (twoLevelLCCPOVM Δ lam x) {true} ∧
      compressionCapacity (twoLevelState Δ x) (twoLevelLCCPOVM Δ lam x) {true} = lam⁻¹ ∧
      compressionGain (twoLevelState Δ x) (twoLevelStateDeriv Δ x)
        (twoLevelLCCPOVM Δ lam x) {true} = lam⁻¹ := by
  have hnorm : ‖twoLevelState Δ x‖ = 1 := norm_twoLevelState Δ x
  have hne : orthDeriv (twoLevelState Δ x) (twoLevelStateDeriv Δ x) ≠ 0 := by
    rw [← pureQFI_pos_iff, pureQFI_twoLevelState]; exact sq_pos_of_ne_zero hΔ
  have hres : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      pureDensity (twoLevelState Δ x) + orthProj (twoLevelState Δ x) (twoLevelStateDeriv Δ x) :=
    ContinuousLinearMap.ext fun y ↦ by
      rw [one_apply_eq_self, add_apply, pureDensity_apply, orthProj_apply]
      exact euclideanTwo_orthonormal_expansion hnorm (norm_normOrthDeriv hne)
        (inner_left_normOrthDeriv hnorm) y
  have hjas_eq : twoLevelLCCPOVM Δ lam x = jasBinaryPOVM (twoLevelState Δ x) lam := by
    funext b
    cases b
    · rw [twoLevelLCCPOVM_false, jasBinaryPOVM_false, toEuclideanCLM_twoLevelLCCMatrix hΔ]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      conv_lhs => rw [hres]
      simp only [sub_apply, add_apply, smul_apply]
      module
    · rw [twoLevelLCCPOVM_true, jasBinaryPOVM_true, toEuclideanCLM_twoLevelLCCMatrix hΔ]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      conv_rhs => rw [hres]
      simp only [add_apply, smul_apply]
      module
  rw [hjas_eq]
  exact jasBinaryPOVM_isMinRetainedEfficientLCC hnorm hne h0 h1

/-- At `x = 0`, `twoLevelLCCMatrix Δ λ 0` reduces to `diag(λ, 1)`, i.e., `λ |0⟩⟨0| + |1⟩⟨1|`. -/
theorem toEuclideanCLM_twoLevelLCCMatrix_zero (Δ lam : ℝ) :
    twoLevelLCCMatrix Δ lam 0 = ![![(lam : ℂ), 0], ![0, 1]] ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) (twoLevelLCCMatrix Δ lam 0) =
        (lam : ℂ) • pureDensity (EuclideanSpace.single 0 (1 : ℂ)) +
          pureDensity (EuclideanSpace.single 1 (1 : ℂ)) := by
  have hmat : twoLevelLCCMatrix Δ lam 0 = ![![(lam : ℂ), 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelLCCMatrix_def]
  refine ⟨hmat, ?_⟩
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply, hmat]
  fin_cases i <;>
    simp [Fin.sum_univ_two, pureDensity_apply, EuclideanSpace.inner_single_left, mul_comm]

end BinaryAndTwoLevelLCC

end Papers.arxiv_2311_06679
