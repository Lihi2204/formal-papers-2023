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

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mobile-UAV Hybrid RIS Decoupling and Closed-Form Passive Phase Optimization

Formalization of the first part of Section IV-D (`\label{subprob_ris_tra}`, lines 748–806 of
`arXiv:2306.14008v1`) from Nhan Thanh Nguyen,
Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and Markku
Juntti, *"Fairness Enhancement of UAV Systems with Hybrid Active-Passive RIS"*:

1. **Active/Passive RIS Decoupling**: direct scalar channel `mobileDirectScalar`, cascaded RIS
   link vector `mobileCascadeVec`, inner-product decomposition `inner_effectiveChannel_eq_cascade`,
   and decoupled SINR identity `mobileSlotSinr_eq_decoupled`.
2. **Closed-Form Passive RIS Reflection Coefficients**: `optimalPassiveCoeff` with unit modulus
`norm_optimalPassiveCoeff`, coherent
   phase alignment `mul_optimalPassiveCoeff`, complex exponential representation
   `optimalPassiveCoeff_eq_exp_arg`, triangle-inequality upper bound `abs_add_sum_passive_le`,
   exact attainment `optimalPassiveCoeff_achieves_bound`, and slot rate maximization
   `optimalPassiveCoeff_maximizes_slotRate`.
3. **Remark 1**: global optimality of `optimalPassiveCoeff`
   when the RIS is purely passive (`passiveRis_phase_globally_optimal`) and explicit
   non-optimality witness `hybridRis_maxGain_not_globally_optimal` showing that full active
   amplification `aMax` is suboptimal under positive active RIS noise `0 < sigmaR2`.

## Main declarations

- `Papers.arxiv_2306_14008.mobileDirectScalar`,
  `Papers.arxiv_2306_14008.mobileCascadeVec`,
  `Papers.arxiv_2306_14008.inner_effectiveChannel_eq_cascade`,
  `Papers.arxiv_2306_14008.mobileSlotSinr_eq_decoupled`.
- `Papers.arxiv_2306_14008.optimalPassiveCoeff`,
  `Papers.arxiv_2306_14008.norm_optimalPassiveCoeff`,
  `Papers.arxiv_2306_14008.mul_optimalPassiveCoeff`,
  `Papers.arxiv_2306_14008.optimalPassiveCoeff_eq_exp_arg`,
  `Papers.arxiv_2306_14008.abs_add_sum_passive_le`,
  `Papers.arxiv_2306_14008.optimalPassiveCoeff_achieves_bound`,
  `Papers.arxiv_2306_14008.optimalPassiveCoeff_maximizes_slotRate`.
- `Papers.arxiv_2306_14008.passiveRis_phase_globally_optimal`,
  `Papers.arxiv_2306_14008.hybridRis_maxGain_not_globally_optimal`.

## Source correspondence

Corresponds to Section IV-D (`\label{subprob_ris_tra}`, lines 748–806) of
`main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2306_14008

section PassiveRisSubproblem

/-- Direct scalar channel `h̄_{0,k}[t] = ⟪h_{0,k}[t], w[t]⟫_ℂ`. -/
noncomputable def mobileDirectScalar (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) : ℂ :=
  ⟪directChannel net.zeta0 net.eps0 v_t (net.ueLoc k) (net.g0 t k), w_t⟫_ℂ

theorem mobileDirectScalar_def (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    mobileDirectScalar net t k v_t w_t =
      ⟪directChannel net.zeta0 net.eps0 v_t (net.ueLoc k) (net.g0 t k), w_t⟫_ℂ := rfl

/-- Cascaded RIS link vector `h̃_{12,k}[t] = diag(h_{2,k}ᴴ) H₁[t] w[t]`. -/
noncomputable def mobileCascadeVec (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    EuclideanSpace ℂ (Fin net.N) :=
  WithLp.toLp 2 fun n ↦
    (starRingEnd ℂ) (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n) *
      ∑ j, uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j * w_t j

@[simp, grind =]
theorem mobileCascadeVec_apply (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) (n : Fin net.N) :
    mobileCascadeVec net t k v_t w_t n =
      (starRingEnd ℂ) (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n) *
        ∑ j, uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j * w_t j := rfl

/-- Decoupled effective channel inner product identity:
`⟪h_k[t], w[t]⟫_ℂ = h̄_{0,k}[t] + ∑ n, α_n[t] * h̃_{12,kn}[t]`. -/
theorem inner_effectiveChannel_eq_cascade (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (α_t : Fin net.N → ℂ) :
    ⟪effectiveChannel
        (directChannel net.zeta0 net.eps0 v_t (net.ueLoc k) (net.g0 t k))
        (uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t))
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) α_t,
      w_t⟫_ℂ =
      mobileDirectScalar net t k v_t w_t +
        ∑ n : Fin net.N, α_t n * mobileCascadeVec net t k v_t w_t n := by
  rw [inner_effectiveChannel_eq_linear_ris]; rfl

/-- Decoupled SINR identity separating passive coefficients `φ`
(numerator only) and active coefficients `ψ` (numerator and active RIS noise variance). -/
theorem mobileSlotSinr_eq_decoupled (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ : Fin net.T → Fin net.N → ℂ) (hφ : ∀ t n, n ∈ net.activeSet → φ t n = 0)
    (t : Fin net.T) (k : Fin net.K) :
    mobileSlotSinr net ⟨b, v, w, fun s n ↦ ψ s n + φ s n⟩ t k =
      ‖mobileDirectScalar net t k (v t) (w t) +
        ∑ n : Fin net.N, (ψ t n + φ t n) * mobileCascadeVec net t k (v t) (w t) n‖ ^ 2 /
        (net.sigmaR2 * ∑ n ∈ net.activeSet, ‖ψ t n‖ ^ 2 *
          ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 +
          net.sigmaU2) := by
  rw [mobileSlotSinr_def]; dsimp only
  rw [inner_effectiveChannel_eq_cascade, mobileNoiseVar_def]
  congr 1; congr 1; congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by
    change ‖ψ t n + φ t n‖ ^ 2 * _ = _
    rw [hφ t n hn, add_zero]

/-- Closed-form optimal passive RIS reflection coefficient `φ_n[t]⋆ = exp (j (∠z - ∠h_n))`. -/
noncomputable def optimalPassiveCoeff (z h : ℂ) : ℂ :=
  (if z = 0 then 1 else z / (‖z‖ : ℂ)) *
    (if h = 0 then 1 else (starRingEnd ℂ) h / (‖h‖ : ℂ))

theorem optimalPassiveCoeff_def (z h : ℂ) :
    optimalPassiveCoeff z h =
      (if z = 0 then 1 else z / (‖z‖ : ℂ)) *
        (if h = 0 then 1 else (starRingEnd ℂ) h / (‖h‖ : ℂ)) := rfl

private lemma norm_unit_factor (z : ℂ) :
    ‖(if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ))‖ = 1 := by
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma unit_factor_mul_norm (z : ℂ) :
    (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) * (‖z‖ : ℂ) = z := by
  split_ifs with hz
  · subst hz; simp
  · exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

/-- Unit-modulus property `‖optimalPassiveCoeff z h‖ = 1` for `\label{eq_opt_phase_passive}`. -/
theorem norm_optimalPassiveCoeff (z h : ℂ) : ‖optimalPassiveCoeff z h‖ = 1 := by
  have h2 : ‖(if h = 0 then (1 : ℂ) else (starRingEnd ℂ) h / (‖h‖ : ℂ))‖ = 1 := by
    split_ifs with hh
    · exact norm_one
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hh)]
  rw [optimalPassiveCoeff_def, norm_mul, norm_unit_factor, h2, mul_one]

/-- Coherent phase-alignment product `optimalPassiveCoeff z h * h = unitPhase z * ‖h‖`. -/
theorem mul_optimalPassiveCoeff (z h : ℂ) :
    optimalPassiveCoeff z h * h = (if z = 0 then 1 else z / (‖z‖ : ℂ)) * (‖h‖ : ℂ) := by
  rw [optimalPassiveCoeff_def]
  by_cases hh : h = 0
  · subst hh; simp
  · have hnorm : (‖h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh)
    rw [ite_eq_right (fun h0 ↦ absurd h0 hh)]
    have hconj : (starRingEnd ℂ) h * h = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc ((if z = 0 then (1 : ℂ) else z / ↑‖z‖) * ((starRingEnd ℂ) h / ↑‖h‖)) * h
        = (if z = 0 then 1 else z / ↑‖z‖) * (((starRingEnd ℂ) h * h) / ↑‖h‖) := by ring
      _ = (if z = 0 then 1 else z / ↑‖z‖) * (((‖h‖ ^ 2 : ℝ) : ℂ) / ↑‖h‖) := by rw [hconj]
      _ = (if z = 0 then 1 else z / ↑‖z‖) * ↑‖h‖ := by
          congr 1; push_cast; rw [sq, mul_div_cancel_right₀ _ hnorm]

/-- Exact complex exponential form `exp (j (∠z - ∠h))` of `optimalPassiveCoeff z h` for nonzero
`z` and `h`. -/
theorem optimalPassiveCoeff_eq_exp_arg {z h : ℂ} (hz : z ≠ 0) (hh : h ≠ 0) :
    optimalPassiveCoeff z h =
      Complex.exp (((Complex.arg z - Complex.arg h : ℝ) : ℂ) * Complex.I) := by
  have hdiv : ∀ {w : ℂ}, w ≠ 0 → w / (‖w‖ : ℂ) = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    intro w hw
    have hnorm : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    calc w / (‖w‖ : ℂ) = ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) /
          (‖w‖ : ℂ) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := mul_div_cancel_left₀ _ hnorm
  have hc_exp : (starRingEnd ℂ) h / (‖h‖ : ℂ) =
      Complex.exp ((-(Complex.arg h : ℝ) : ℂ) * Complex.I) := by
    have hconj := congrArg (starRingEnd ℂ) (hdiv hh)
    rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at hconj
    simpa [neg_mul] using hconj
  rw [optimalPassiveCoeff_def, ite_eq_right (fun h0 ↦ absurd h0 hz),
    ite_eq_right (fun h0 ↦ absurd h0 hh), hdiv hz, hc_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Triangle-inequality upper bound for passive RIS phase alignment:
for any `φ` with `‖φ i‖ ≤ 1` on `s`,
`‖z + ∑ i ∈ s, φ i * h i‖ ≤ ‖z‖ + ∑ i ∈ s, ‖h i‖`. -/
theorem abs_add_sum_passive_le {ι : Type*} (s : Finset ι) (z : ℂ) (φ h : ι → ℂ)
    (hφ : ∀ i ∈ s, ‖φ i‖ ≤ 1) :
    ‖z + ∑ i ∈ s, φ i * h i‖ ≤ ‖z‖ + ∑ i ∈ s, ‖h i‖ := by
  have hsum : ‖∑ i ∈ s, φ i * h i‖ ≤ ∑ i ∈ s, ‖h i‖ := by
    calc ‖∑ i ∈ s, φ i * h i‖ ≤ ∑ i ∈ s, ‖φ i * h i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, ‖φ i‖ * ‖h i‖ := Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
      _ ≤ ∑ i ∈ s, 1 * ‖h i‖ :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hφ i hi) (norm_nonneg _)
      _ = ∑ i ∈ s, ‖h i‖ := by simp
  exact (norm_add_le _ _).trans (add_le_add le_rfl hsum)

/-- Exact triangle-inequality attainment by `optimalPassiveCoeff`:
`‖z + ∑ i ∈ s, optimalPassiveCoeff z (h i) * h i‖ = ‖z‖ + ∑ i ∈ s, ‖h i‖`. -/
theorem optimalPassiveCoeff_achieves_bound {ι : Type*} (s : Finset ι) (z : ℂ) (h : ι → ℂ) :
    ‖z + ∑ i ∈ s, optimalPassiveCoeff z (h i) * h i‖ = ‖z‖ + ∑ i ∈ s, ‖h i‖ := by
  have heq : z + ∑ i ∈ s, optimalPassiveCoeff z (h i) * h i =
      (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) * ((‖z‖ + ∑ i ∈ s, ‖h i‖ : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ mul_optimalPassiveCoeff z (h i), ← Finset.mul_sum]
    nth_rw 1 [← unit_factor_mul_norm z]; push_cast; ring
  rw [heq, norm_mul, norm_unit_factor, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg z) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]

/-- Closed-form optimality of `optimalPassiveCoeff` for subproblem `\label{problem_phi}`:
for any slot `t`, UE `k`, and fixed active RIS coefficients, replacing the passive RIS
coefficients (`n ∉ net.activeSet`) by `optimalPassiveCoeff` preserves unit-modulus feasibility,
active RIS power, and noise variance while maximizing `mobileSlotRate net · t k`. -/
theorem optimalPassiveCoeff_maximizes_slotRate (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hU : 0 < net.sigmaU2)
    (hR : 0 ≤ net.sigmaR2) (t : Fin net.T) (k : Fin net.K)
    (hPass : ∀ n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) :
    let z := mobileDirectScalar net t k (dec.uavTraj t) (dec.beamformer t) +
      ∑ n ∈ net.activeSet, dec.risCoeff t n *
        mobileCascadeVec net t k (dec.uavTraj t) (dec.beamformer t) n
    let decStar : MobileDecision net.K net.N net.Nt net.T :=
      { dec with risCoeff := fun s n ↦ if s = t ∧ n ∉ net.activeSet then
          optimalPassiveCoeff z (mobileCascadeVec net t k (dec.uavTraj t) (dec.beamformer t) n)
        else dec.risCoeff s n }
    (∀ n, n ∉ net.activeSet → ‖decStar.risCoeff t n‖ = 1) ∧
      (∀ n, n ∈ net.activeSet → decStar.risCoeff t n = dec.risCoeff t n) ∧
      mobileSlotRisPower net decStar t = mobileSlotRisPower net dec t ∧
      mobileNoiseVar net decStar t k = mobileNoiseVar net dec t k ∧
      mobileSlotRate net dec t k ≤ mobileSlotRate net decStar t k := by
  intro z decStar
  have hPassEq : ∀ n, n ∉ net.activeSet → ‖decStar.risCoeff t n‖ = 1 := fun n hn ↦ by
    simp only [decStar, hn]; exact norm_optimalPassiveCoeff z _
  have hActEq : ∀ n, n ∈ net.activeSet → decStar.risCoeff t n = dec.risCoeff t n := fun n hn ↦ by
    simp only [decStar, hn, not_true_eq_false, and_false, ↓reduceIte]
  have hRisEq : mobileSlotRisPower net decStar t = mobileSlotRisPower net dec t := by
    rw [mobileSlotRisPower_def, mobileSlotRisPower_def]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hActEq n hn]
  have hNoiseEq : mobileNoiseVar net decStar t k = mobileNoiseVar net dec t k := by
    rw [mobileNoiseVar_def, mobileNoiseVar_def]
    refine congrArg (· + net.sigmaU2) (congrArg (net.sigmaR2 * ·)
      (Finset.sum_congr rfl fun n hn ↦ by rw [hActEq n hn]))
  refine ⟨hPassEq, hActEq, hRisEq, hNoiseEq, ?_⟩
  let h₁₂ := mobileCascadeVec net t k (dec.uavTraj t) (dec.beamformer t)
  let eff := effectiveChannel
    (directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k) (net.g0 t k))
    (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
  have hNumDec : ‖⟪eff (dec.risCoeff t), dec.beamformer t⟫_ℂ‖ ≤
      ‖z‖ + ∑ n ∈ net.activeSetᶜ, ‖h₁₂ n‖ := by
    dsimp only [eff]; rw [inner_effectiveChannel_eq_cascade,
      ← Finset.sum_add_sum_compl net.activeSet, ← add_assoc]
    exact abs_add_sum_passive_le net.activeSetᶜ z (dec.risCoeff t) h₁₂
      (fun n hn ↦ hPass n (Finset.mem_compl.mp hn))
  have hNumStar : ‖⟪eff (decStar.risCoeff t), decStar.beamformer t⟫_ℂ‖ =
      ‖z‖ + ∑ n ∈ net.activeSetᶜ, ‖h₁₂ n‖ := by
    change ‖⟪eff (decStar.risCoeff t), dec.beamformer t⟫_ℂ‖ = _
    dsimp only [eff]; rw [inner_effectiveChannel_eq_cascade,
      ← Finset.sum_add_sum_compl net.activeSet, ← add_assoc]
    have hactSum : ∑ n ∈ net.activeSet, decStar.risCoeff t n * h₁₂ n =
        ∑ n ∈ net.activeSet, dec.risCoeff t n * h₁₂ n :=
      Finset.sum_congr rfl fun n hn ↦ by rw [hActEq n hn]
    have hpassSum : ∑ n ∈ net.activeSetᶜ, decStar.risCoeff t n * h₁₂ n =
        ∑ n ∈ net.activeSetᶜ, optimalPassiveCoeff z (h₁₂ n) * h₁₂ n :=
      Finset.sum_congr rfl fun n hn ↦ by simp only [decStar, Finset.mem_compl.mp hn]; rfl
    rw [hactSum, hpassSum]; exact optimalPassiveCoeff_achieves_bound net.activeSetᶜ z h₁₂
  have hNoisePos : 0 < mobileNoiseVar net dec t k := mobileNoiseVar_pos net dec hU hR t k
  have hSinr : mobileSlotSinr net dec t k ≤ mobileSlotSinr net decStar t k := by
    rw [mobileSlotSinr_def, mobileSlotSinr_def, hNoiseEq]
    have hle : ‖⟪eff (dec.risCoeff t), dec.beamformer t⟫_ℂ‖ ≤
        ‖⟪eff (decStar.risCoeff t), decStar.beamformer t⟫_ℂ‖ := hNumDec.trans_eq hNumStar.symm
    have hsq : ‖⟪eff (dec.risCoeff t), dec.beamformer t⟫_ℂ‖ ^ 2 ≤
        ‖⟪eff (decStar.risCoeff t), decStar.beamformer t⟫_ℂ‖ ^ 2 := by
      nlinarith [norm_nonneg ⟪eff (dec.risCoeff t), dec.beamformer t⟫_ℂ,
        norm_nonneg ⟪eff (decStar.risCoeff t), decStar.beamformer t⟫_ℂ]
    exact div_le_div_of_nonneg_right hsq hNoisePos.le
  rw [mobileSlotRate_def, mobileSlotRate_def]
  have hpos₁ : 0 < 1 + mobileSlotSinr net dec t k := by
    rw [mobileSlotSinr_def]
    linarith [div_nonneg (sq_nonneg ‖⟪eff (dec.risCoeff t), dec.beamformer t⟫_ℂ‖) hNoisePos.le]
  exact Real.log_le_log hpos₁ (by linarith)

/-- Remark 1 (`\label{rm_passive_coefficient}`, part 1): when `net.activeSet = ∅`
(conventional passive RIS), `optimalPassiveCoeff (h̄_{0,k}[t]) (h̃_{12,kn}[t])` globally
maximizes `mobileSlotRate net · t k` over all unit-modulus RIS vectors with zero RIS power. -/
theorem passiveRis_phase_globally_optimal (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hA : net.activeSet = ∅)
    (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2) (t : Fin net.T) (k : Fin net.K)
    (hPass : ∀ n, ‖dec.risCoeff t n‖ ≤ 1) :
    let h₀ := mobileDirectScalar net t k (dec.uavTraj t) (dec.beamformer t)
    let decStar : MobileDecision net.K net.N net.Nt net.T :=
      { dec with risCoeff := fun s n ↦ if s = t then
          optimalPassiveCoeff h₀ (mobileCascadeVec net t k (dec.uavTraj t) (dec.beamformer t) n)
        else dec.risCoeff s n }
    (∀ n, ‖decStar.risCoeff t n‖ = 1) ∧
      mobileSlotRisPower net decStar t = 0 ∧
      mobileSlotRate net dec t k ≤ mobileSlotRate net decStar t k := by
  intro h₀ decStar
  have hopt := optimalPassiveCoeff_maximizes_slotRate net dec hU hR t k (fun n _ ↦ hPass n)
  dsimp only at hopt
  simp only [hA, Finset.notMem_empty, not_false_eq_true, and_true, Finset.sum_empty,
    add_zero] at hopt
  refine ⟨fun n ↦ by simpa [decStar] using hopt.1 n, ?_, by simpa [decStar] using hopt.2.2.2.2⟩
  rw [mobileSlotRisPower_def, hA, Finset.sum_empty]

private lemma norm_sq_euc3_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 1) : ‖x - y‖ = 1 := by
  have hsq : ‖x - y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith
  nlinarith [norm_nonneg (x - y)]

/-- Remark 1 (`\label{rm_passive_coefficient}`, part 2): for a hybrid RIS (`activeSet ≠ ∅`)
with positive active RIS noise (`0 < sigmaR2`), aligning active phases to `h̄_{0,k}[t]` at
maximum gain `aMax` is not globally optimal even among feasible active-RIS configurations. -/
theorem hybridRis_maxGain_not_globally_optimal :
    ∃ (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
      (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)),
      IsMobileWellPosed net ∧ net.activeSet.Nonempty ∧ 0 < net.sigmaR2 ∧
      ∀ (hK : 0 < net.K) (hT : 0 < net.T),
      let decMax : MobileDecision net.K net.N net.Nt net.T :=
        { sched := b, uavTraj := v, beamformer := w,
          risCoeff := fun t n ↦ (net.aMax : ℂ) * optimalPassiveCoeff
            (mobileDirectScalar net t ⟨0, hK⟩ (v t) (w t))
            (mobileCascadeVec net t ⟨0, hK⟩ (v t) (w t) n) }
      ∃ decAlt : MobileDecision net.K net.N net.Nt net.T,
        decAlt.sched = b ∧ decAlt.uavTraj = v ∧ decAlt.beamformer = w ∧
        IsMobileFeasible net decMax ∧ IsMobileFeasible net decAlt ∧
        mobileSlotRate net decMax ⟨0, hT⟩ ⟨0, hK⟩ <
          mobileSlotRate net decAlt ⟨0, hT⟩ ⟨0, hK⟩ := by
  let net : MobileNetwork :=
    ⟨1, 1, 1, 1, {0}, !₂[0, 0, 0], fun _ ↦ !₂[1, 0, 0], fun _ _ ↦ EuclideanSpace.single 0 1,
      fun _ ↦ Matrix.of fun _ _ ↦ 1, fun _ ↦ EuclideanSpace.single 0 1,
      1, 2, 2, 2, 10, 500, 2, 1, 100, 1⟩
  let v : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
  let w : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  have hRisUeNe : ∀ k : Fin 1, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; norm_num [net] at h0
  have hWP : IsMobileWellPosed net :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], hRisUeNe⟩
  have hSep : IsMobileSeparated net v :=
    ⟨fun _ _ h ↦ by
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v, net] at h2,
     fun _ h ↦ by
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v, net] at h2,
     hRisUeNe⟩
  refine ⟨net, fun _ _ ↦ 1, v, w, hWP, ⟨0, Finset.mem_singleton_self 0⟩, by norm_num, ?_⟩
  intro _ _ decMax
  let decAlt : MobileDecision net.K net.N net.Nt net.T :=
    { sched := fun _ _ ↦ 1, uavTraj := v, beamformer := w, risCoeff := fun _ _ ↦ 0 }
  have hNur : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ = 1 :=
    norm_sq_euc3_eq (by norm_num)
  have hNru : ‖(!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖ = 1 :=
    norm_sq_euc3_eq (by norm_num)
  have hNueSq : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; norm_num
  have hNuePos : 0 < ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖ :=
    norm_pos_iff.mpr fun h ↦ by
      rw [h, norm_zero, zero_pow two_ne_zero] at hNueSq; norm_num at hNueSq
  have hNueGe1 : 1 ≤ ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖ := by
    nlinarith [hNuePos]
  have hDirect : mobileDirectScalar net 0 0 (v 0) (w 0) =
      ((‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖⁻¹ : ℝ) : ℂ) := by
    dsimp only [net, v, w]; rw [mobileDirectScalar_def, directChannel_def]
    simp only [Real.one_rpow, one_mul, neg_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [Real.rpow_neg_one]
  have hDirectNorm : ‖mobileDirectScalar net 0 0 (v 0) (w 0)‖ =
      ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖⁻¹ := by
    rw [hDirect, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hNuePos.le)]
  have hDirectNormLe : ‖mobileDirectScalar net 0 0 (v 0) (w 0)‖ ≤ 1 := by
    rw [hDirectNorm]; exact inv_le_one_of_one_le₀ hNueGe1
  have hDirectNormSq : ‖mobileDirectScalar net 0 0 (v 0) (w 0)‖ ^ 2 = 1 / 2 := by
    rw [hDirectNorm, inv_pow, hNueSq]; norm_num
  have hCasc : mobileCascadeVec net 0 0 (v 0) (w 0) 0 = 1 := by
    dsimp only [net, v, w]
    simp only [mobileCascadeVec_apply, risUeChannel_apply, uavRisChannel_apply]
    rw [hNru, hNur]; simp
  have hMaxCoeff : decMax.risCoeff 0 0 = 2 := by
    change (2 : ℂ) * optimalPassiveCoeff
      (mobileDirectScalar net 0 0 (v 0) (w 0)) (mobileCascadeVec net 0 0 (v 0) (w 0) 0) = 2
    rw [hDirect, hCasc, optimalPassiveCoeff_def]
    have hinv_ne : ((‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero hNuePos.ne')
    rw [ite_eq_right (fun h ↦ absurd h hinv_ne)]
    simp only [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hNuePos.le),
      one_ne_zero, ↓reduceIte, map_one, norm_one, Complex.ofReal_one, div_one, mul_one]
    rw [div_self hinv_ne, mul_one]
  have hRisMax : mobileSlotRisPower net decMax 0 = 404 := by
    rw [mobileSlotRisPower_def]
    have hA : net.activeSet = {0} := rfl
    rw [hA, Finset.sum_singleton, hMaxCoeff]
    have hv : decMax.uavTraj 0 = v 0 := rfl
    have hw : decMax.beamformer 0 = w 0 := rfl
    rw [hv, hw]; dsimp only [net, w]
    simp only [Complex.norm_ofNat, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      uavRisChannel_apply, Real.one_rpow, Complex.ofReal_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_inv_cancel₀, Matrix.of_apply, mul_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_singleton, one_smul, PiLp.norm_single,
      norm_one, one_pow]
    rw [hNur]; norm_num
  have hFeasMax : IsMobileFeasible net decMax := by
    refine ⟨hSep, fun _ ↦ rfl, fun t ↦ Fin.elim0 t, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [decMax],
      fun t ↦ by dsimp only [decMax, w, net]; fin_cases t; simp,
      fun s n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun s n _ ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [decMax, net]; fin_cases s; fin_cases n
      change ‖decMax.risCoeff 0 0‖ ≤ 2; rw [hMaxCoeff]; norm_num
    · dsimp only [decMax, net]; fin_cases t
      change mobileSlotRisPower net decMax 0 ≤ 500; rw [hRisMax]; norm_num
  have hFeasAlt : IsMobileFeasible net decAlt :=
    ⟨hSep, fun _ ↦ rfl, fun t ↦ Fin.elim0 t, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [decAlt],
      fun t ↦ by dsimp only [decAlt, w, net]; fin_cases t; simp,
      fun s n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun s n _ ↦ by dsimp only [decAlt, net]; simp,
      fun t ↦ by dsimp only [decAlt, net]; fin_cases t; rw [mobileSlotRisPower_def]; simp⟩
  have hSinrMaxLe : mobileSlotSinr net decMax 0 0 ≤ 9 / 401 := by
    rw [mobileSlotSinr_def]; dsimp only
    rw [inner_effectiveChannel_eq_cascade net 0 0, mobileNoiseVar_def]
    have hv : decMax.uavTraj 0 = v 0 := rfl
    have hw : decMax.beamformer 0 = w 0 := rfl
    rw [hv, hw]
    have hsum : ∑ n : Fin net.N,
        decMax.risCoeff 0 n * mobileCascadeVec net 0 0 (v 0) (w 0) n = 2 := by
      rw [show (∑ n : Fin net.N, decMax.risCoeff 0 n * mobileCascadeVec net 0 0 (v 0) (w 0) n) =
        decMax.risCoeff 0 0 * mobileCascadeVec net 0 0 (v 0) (w 0) 0 from Fin.sum_univ_one _]
      rw [hMaxCoeff, hCasc]; norm_num
    rw [hsum]
    have hnum : ‖mobileDirectScalar net 0 0 (v 0) (w 0) + 2‖ ^ 2 ≤ 9 := by
      have htri : ‖mobileDirectScalar net 0 0 (v 0) (w 0) + (2 : ℂ)‖ ≤ 3 := by
        calc ‖mobileDirectScalar net 0 0 (v 0) (w 0) + (2 : ℂ)‖
            ≤ ‖mobileDirectScalar net 0 0 (v 0) (w 0)‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + 2 := add_le_add hDirectNormLe (by norm_num)
          _ = 3 := by norm_num
      nlinarith [norm_nonneg (mobileDirectScalar net 0 0 (v 0) (w 0) + (2 : ℂ))]
    have hnoise : net.sigmaR2 * ∑ n ∈ net.activeSet, ‖decMax.risCoeff 0 n‖ ^ 2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc 0) (net.g2 0) n‖ ^ 2 +
        net.sigmaU2 = 401 := by
      have hA : net.activeSet = {0} := rfl
      rw [hA, Finset.sum_singleton, hMaxCoeff]
      dsimp only [net]
      simp only [Complex.norm_ofNat, Fin.isValue, risUeChannel_apply, Real.one_rpow,
        Complex.ofReal_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀,
        PiLp.single_eq_same, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hNru]; norm_num
    rw [hnoise]; exact div_le_div_of_nonneg_right hnum (by norm_num)
  have hSinrAlt : mobileSlotSinr net decAlt 0 0 = 1 / 2 := by
    rw [mobileSlotSinr_def]; dsimp only
    rw [inner_effectiveChannel_eq_cascade net 0 0, mobileNoiseVar_def]
    simp only [decAlt, net, w, Finset.sum_const_zero, add_zero, zero_mul, mul_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hDirectNormSq]; norm_num
  refine ⟨decAlt, rfl, rfl, rfl, hFeasMax, hFeasAlt, ?_⟩
  change mobileSlotRate net decMax 0 0 < mobileSlotRate net decAlt 0 0
  rw [mobileSlotRate_def, mobileSlotRate_def]
  have hposMax : 0 < 1 + mobileSlotSinr net decMax 0 0 :=
    add_pos_of_pos_of_nonneg one_pos (by
      rw [mobileSlotSinr_def]
      exact div_nonneg (sq_nonneg _) (mobileNoiseVar_pos net decMax (by norm_num [net])
        (by norm_num [net]) 0 0).le)
  exact Real.log_lt_log hposMax (by linarith [hSinrMaxLe, hSinrAlt])

end PassiveRisSubproblem

end Papers.arxiv_2306_14008

end
