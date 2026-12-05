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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Max-Min Rate Problem Formulations `(P_loc)` and `(P_tra)`

Formalization of the static-UAV max-min fairness problem `(P_loc)`, the mobile-UAV TDMA network
and max-min fairness problem `(P_tra)`, their epigraph reformulations, passive-RIS specializations,
and explicit multi-user, multi-antenna, hybrid active-passive RIS feasibility witnesses from
Section II of `arXiv:2306.14008v1`:

1. **Static-UAV Problem `(P_loc)`**: standing network
   well-posedness `IsStaticWellPosed`, geometric link separation `IsStaticSeparated`, constraint
   feasibility `IsStaticFeasible`, minimum achievable rate `staticMinRate` with epigraph equivalence
   `staticMinRate_ge_iff`, strict noise positivity `staticNoiseVar_pos`, rate nonnegativity
   `staticRate_nonneg`, and passive-RIS reductions (`staticNoiseVar_passive`,
   `staticRisPower_passive`).
2. **Mobile-UAV TDMA Network and Problem `(P_tra)`**:
   network parameters `MobileNetwork`, trajectory/scheduling/beamforming/RIS decision variables
   `MobileDecision`, slot noise variance `mobileNoiseVar` with Frobenius identity
   `mobileNoiseVar_eq_frobenius`, slot SNR `mobileSlotSinr`, slot rate `mobileSlotRate`, average
   rate `mobileAvgRate`, slot active RIS power `mobileSlotRisPower` with Frobenius identity
   `mobileSlotRisPower_eq_frobenius`, well-posedness `IsMobileWellPosed`, trajectory separation
   `IsMobileSeparated`, binary and relaxed feasibility predicates `IsMobileFeasible` and
   `IsMobileRelaxedFeasible` (`mobileFeasible_implies_relaxed`), minimum average rate
   `mobileMinRate`, and epigraph equivalence `mobileMinRate_ge_iff`.
3. **Non-Degenerate Feasibility Witnesses**: explicit 2-UE, 2-antenna, 4-element hybrid RIS
   configurations `exists_nondegenerate_static_feasible` and `exists_nondegenerate_mobile_feasible`
   achieving strictly positive minimum rates.

## Main declarations

- `Papers.arxiv_2306_14008.IsStaticWellPosed`, `Papers.arxiv_2306_14008.IsStaticSeparated`,
  `Papers.arxiv_2306_14008.IsStaticFeasible`, `Papers.arxiv_2306_14008.staticMinRate`,
  `Papers.arxiv_2306_14008.staticMinRate_ge_iff`, `Papers.arxiv_2306_14008.staticMinRate_le`,
  `Papers.arxiv_2306_14008.staticNoiseVar_pos`, `Papers.arxiv_2306_14008.staticRate_nonneg`,
  `Papers.arxiv_2306_14008.staticNoiseVar_passive`,
  `Papers.arxiv_2306_14008.staticRisPower_passive`.
- `Papers.arxiv_2306_14008.MobileNetwork`, `Papers.arxiv_2306_14008.MobileDecision`,
  `Papers.arxiv_2306_14008.mobileNoiseVar`,
  `Papers.arxiv_2306_14008.mobileNoiseVar_eq_frobenius`,
  `Papers.arxiv_2306_14008.mobileSlotSinr`, `Papers.arxiv_2306_14008.mobileSlotRate`,
  `Papers.arxiv_2306_14008.mobileAvgRate`, `Papers.arxiv_2306_14008.mobileSlotRisPower`,
  `Papers.arxiv_2306_14008.mobileSlotRisPower_eq_frobenius`,
  `Papers.arxiv_2306_14008.IsMobileWellPosed`, `Papers.arxiv_2306_14008.IsMobileSeparated`,
  `Papers.arxiv_2306_14008.IsMobileFeasible`,
  `Papers.arxiv_2306_14008.IsMobileRelaxedFeasible`,
  `Papers.arxiv_2306_14008.mobileFeasible_implies_relaxed`,
  `Papers.arxiv_2306_14008.mobileMinRate`, `Papers.arxiv_2306_14008.mobileMinRate_ge_iff`,
  `Papers.arxiv_2306_14008.mobileMinRate_le`,
  `Papers.arxiv_2306_14008.mobileNoiseVar_pos`,
  `Papers.arxiv_2306_14008.mobileSlotRate_nonneg`,
  `Papers.arxiv_2306_14008.mobileAvgRate_nonneg`.
- `Papers.arxiv_2306_14008.exists_nondegenerate_static_feasible`,
  `Papers.arxiv_2306_14008.exists_nondegenerate_mobile_feasible`.

## Source correspondence

Corresponds to Section II, equations `\eqref{eq_eff_chan_tra}`,
`\eqref{eq_signal_model_tra}`, `\eqref{eq_bar_Rk}`, `\eqref{def_Rtra_k_t}`, and problems
`(P_loc)` and `(P_tra)` of `main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2306_14008

/-! ### 1. Static-UAV Max-Min Problem `(P_loc)` -/

section StaticProblem

/-- Standing well-posedness conditions on the parameters of a `StaticNetwork`. -/
def IsStaticWellPosed (net : StaticNetwork) : Prop :=
  0 < net.K ∧ 0 < net.N ∧ 0 < net.Nt ∧ 0 < net.zeta0 ∧ 0 < net.eps0 ∧ 0 < net.eps1 ∧
    0 < net.eps2 ∧ 0 ≤ net.pMaxUav ∧ 0 ≤ net.pMaxRis ∧ 0 ≤ net.aMax ∧
    0 < net.sigmaU2 ∧ 0 ≤ net.sigmaR2 ∧ ∀ k, net.risLoc ≠ net.ueLoc k

/-- Definitional equality for `IsStaticWellPosed`. -/
theorem isStaticWellPosed_def (net : StaticNetwork) :
    IsStaticWellPosed net =
      (0 < net.K ∧ 0 < net.N ∧ 0 < net.Nt ∧ 0 < net.zeta0 ∧ 0 < net.eps0 ∧ 0 < net.eps1 ∧
        0 < net.eps2 ∧ 0 ≤ net.pMaxUav ∧ 0 ≤ net.pMaxRis ∧ 0 ≤ net.aMax ∧
        0 < net.sigmaU2 ∧ 0 ≤ net.sigmaR2 ∧ ∀ k, net.risLoc ≠ net.ueLoc k) := rfl

/-- Unfolding characterization of `IsStaticWellPosed`. -/
@[simp, grind =]
theorem isStaticWellPosed_iff (net : StaticNetwork) :
    IsStaticWellPosed net ↔
      0 < net.K ∧ 0 < net.N ∧ 0 < net.Nt ∧ 0 < net.zeta0 ∧ 0 < net.eps0 ∧ 0 < net.eps1 ∧
        0 < net.eps2 ∧ 0 ≤ net.pMaxUav ∧ 0 ≤ net.pMaxRis ∧ 0 ≤ net.aMax ∧
        0 < net.sigmaU2 ∧ 0 ≤ net.sigmaR2 ∧ ∀ k, net.risLoc ≠ net.ueLoc k := Iff.rfl

/-- Geometric separation of the UAV, RIS, and UE positions so all link distances are nonzero. -/
def IsStaticSeparated (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ k, v ≠ net.ueLoc k) ∧ v ≠ net.risLoc ∧ (∀ k, net.risLoc ≠ net.ueLoc k)

/-- Definitional equality for `IsStaticSeparated`. -/
theorem isStaticSeparated_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3)) :
    IsStaticSeparated net v =
      ((∀ k, v ≠ net.ueLoc k) ∧ v ≠ net.risLoc ∧ (∀ k, net.risLoc ≠ net.ueLoc k)) := rfl

/-- Unfolding characterization of `IsStaticSeparated`. -/
@[simp, grind =]
theorem isStaticSeparated_iff (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3)) :
    IsStaticSeparated net v ↔
      (∀ k, v ≠ net.ueLoc k) ∧ v ≠ net.risLoc ∧ (∀ k, net.risLoc ≠ net.ueLoc k) := Iff.rfl

/-- Equivalence between `IsStaticSeparated` and strict positivity of all three link distances. -/
theorem isStaticSeparated_iff_norm_pos (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3)) :
    IsStaticSeparated net v ↔
      (∀ k, 0 < ‖v - net.ueLoc k‖) ∧ 0 < ‖v - net.risLoc‖ ∧
        (∀ k, 0 < ‖net.risLoc - net.ueLoc k‖) := by
  simp [IsStaticSeparated, norm_pos_iff, sub_ne_zero]

/-- Feasibility predicate for problem `(P_loc)`. -/
def IsStaticFeasible (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) : Prop :=
  IsStaticSeparated net dec.uavLoc ∧ ∑ k, ‖dec.beamformer k‖ ^ 2 ≤ net.pMaxUav ∧
    (∀ n, n ∉ net.activeSet → ‖dec.risCoeff n‖ ≤ 1) ∧
    (∀ n, n ∈ net.activeSet → ‖dec.risCoeff n‖ ≤ net.aMax) ∧
    staticRisPower net dec ≤ net.pMaxRis

/-- Definitional equality for `IsStaticFeasible`. -/
theorem isStaticFeasible_def (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) :
    IsStaticFeasible net dec =
      (IsStaticSeparated net dec.uavLoc ∧ ∑ k, ‖dec.beamformer k‖ ^ 2 ≤ net.pMaxUav ∧
        (∀ n, n ∉ net.activeSet → ‖dec.risCoeff n‖ ≤ 1) ∧
        (∀ n, n ∈ net.activeSet → ‖dec.risCoeff n‖ ≤ net.aMax) ∧
        staticRisPower net dec ≤ net.pMaxRis) := rfl

/-- Unfolding characterization of `IsStaticFeasible`. -/
@[simp, grind =]
theorem isStaticFeasible_iff (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) :
    IsStaticFeasible net dec ↔
      ((∀ k, dec.uavLoc ≠ net.ueLoc k) ∧ dec.uavLoc ≠ net.risLoc ∧
        (∀ k, net.risLoc ≠ net.ueLoc k)) ∧ ∑ k, ‖dec.beamformer k‖ ^ 2 ≤ net.pMaxUav ∧
        (∀ n, n ∉ net.activeSet → ‖dec.risCoeff n‖ ≤ 1) ∧
        (∀ n, n ∈ net.activeSet → ‖dec.risCoeff n‖ ≤ net.aMax) ∧
        staticRisPower net dec ≤ net.pMaxRis := by
  rw [isStaticFeasible_def, isStaticSeparated_def]

/-- Minimum achievable rate `min_{k ∈ K} R_k^{loc}` across all UEs in the static-UAV network. -/
noncomputable def staticMinRate (net : StaticNetwork)
    (dec : StaticDecision net.K net.N net.Nt) : ℝ :=
  ⨅ k, staticRate net dec k

/-- Definitional equality for `staticMinRate`. -/
theorem staticMinRate_def (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) :
    staticMinRate net dec = ⨅ k, staticRate net dec k := rfl

/-- Evaluation of `staticMinRate`. -/
@[simp, grind =]
theorem staticMinRate_apply (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) :
    staticMinRate net dec = ⨅ k, staticRate net dec k := rfl

/-- Epigraph equivalence for `staticMinRate`: `staticMinRate net dec ≥ τ` iff every UE achieves
rate at least `τ` (for `0 < net.K`). -/
theorem staticMinRate_ge_iff (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (hK : 0 < net.K) (τ : ℝ) :
    staticMinRate net dec ≥ τ ↔ ∀ k, staticRate net dec k ≥ τ := by
  have : Nonempty (Fin net.K) := ⟨⟨0, hK⟩⟩
  rw [staticMinRate_def]
  exact le_ciInf_iff (Set.Finite.bddBelow (Set.finite_range _))

/-- Upper bound `staticMinRate net dec ≤ staticRate net dec k` for every UE `k`. -/
theorem staticMinRate_le (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticMinRate net dec ≤ staticRate net dec k := by
  rw [staticMinRate_def]
  exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k

/-- Positivity of `staticNoiseVar` when `0 < net.sigmaU2` and `0 ≤ net.sigmaR2`. -/
theorem staticNoiseVar_pos (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2) (k : Fin net.K) :
    0 < staticNoiseVar net dec k := by
  rw [staticNoiseVar_def]
  have hsum : 0 ≤ ∑ n ∈ net.activeSet, ‖dec.risCoeff n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [mul_nonneg hR hsum]

/-- Nonnegativity of `staticRate` when `0 < net.sigmaU2` and `0 ≤ net.sigmaR2`. -/
theorem staticRate_nonneg (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2) (k : Fin net.K) :
    0 ≤ staticRate net dec k := by
  rw [staticRate_def, staticSinr_def]
  have hden : 0 ≤ (∑ j ∈ Finset.univ.erase k,
      ‖⟪effectiveChannel
        (directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k) (net.g0 k))
        (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
        dec.risCoeff, dec.beamformer j⟫_ℂ‖ ^ 2) + staticNoiseVar net dec k :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (staticNoiseVar_pos net dec hU hR k).le
  exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden))

/-- When `net.activeSet = ∅` (fully passive RIS), `staticNoiseVar` reduces to `net.sigmaU2`. -/
theorem staticNoiseVar_passive (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (hA : net.activeSet = ∅) (k : Fin net.K) :
    staticNoiseVar net dec k = net.sigmaU2 := by
  rw [staticNoiseVar_def, hA]; simp

/-- When `net.activeSet = ∅` (fully passive RIS), `staticRisPower` vanishes. -/
theorem staticRisPower_passive (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (hA : net.activeSet = ∅) :
    staticRisPower net dec = 0 := by
  rw [staticRisPower_def, hA]; simp

end StaticProblem

/-! ### 2. Mobile-UAV TDMA Network and Max-Min Problem `(P_tra)` -/

section MobileProblem

/-- Mobile-UAV TDMA hybrid RIS-assisted multi-user network parameters. -/
structure MobileNetwork where
  /-- Number of single-antenna ground UEs. -/
  K : ℕ
  /-- Total number of hybrid RIS elements. -/
  N : ℕ
  /-- Number of UAV transmit antennas. -/
  Nt : ℕ
  /-- Number of equal TDMA time slots. -/
  T : ℕ
  /-- Index set of active RIS elements. -/
  activeSet : Finset (Fin N)
  /-- Fixed 3D position of the RIS. -/
  risLoc : EuclideanSpace ℝ (Fin 3)
  /-- Fixed 3D positions of the `K` UEs. -/
  ueLoc : Fin K → EuclideanSpace ℝ (Fin 3)
  /-- Small-scale direct fading channels between the UAV and UE `k` at time slot `t`. -/
  g0 : Fin T → Fin K → EuclideanSpace ℂ (Fin Nt)
  /-- Small-scale fading channel matrix between the UAV and the RIS at time slot `t`. -/
  G1 : Fin T → Matrix (Fin N) (Fin Nt) ℂ
  /-- Small-scale fading channels between the RIS and UE `k` (static across slots). -/
  g2 : Fin K → EuclideanSpace ℂ (Fin N)
  /-- Reference path loss at 1 m. -/
  zeta0 : ℝ
  /-- Path-loss exponent of the UAV-UE direct links. -/
  eps0 : ℝ
  /-- Path-loss exponent of the UAV-RIS link. -/
  eps1 : ℝ
  /-- Path-loss exponent of the RIS-UE links. -/
  eps2 : ℝ
  /-- Maximum UAV transmit power budget per slot. -/
  pMaxUav : ℝ
  /-- Maximum active RIS transmit power budget per slot. -/
  pMaxRis : ℝ
  /-- Maximum amplitude gain of active RIS elements. -/
  aMax : ℝ
  /-- AWGN variance at each UE. -/
  sigmaU2 : ℝ
  /-- Effective noise and residual self-interference variance at each active RIS element. -/
  sigmaR2 : ℝ
  /-- Maximum UAV flight distance per time slot. -/
  dMax : ℝ

/-- Extensionality theorem for `MobileNetwork`. -/
@[ext]
theorem MobileNetwork.ext {m₁ m₂ : MobileNetwork}
    (hK : m₁.K = m₂.K) (hN : m₁.N = m₂.N) (hNt : m₁.Nt = m₂.Nt) (hT : m₁.T = m₂.T)
    (hActive : HEq m₁.activeSet m₂.activeSet) (hRis : m₁.risLoc = m₂.risLoc)
    (hUe : HEq m₁.ueLoc m₂.ueLoc) (hg0 : HEq m₁.g0 m₂.g0) (hG1 : HEq m₁.G1 m₂.G1)
    (hg2 : HEq m₁.g2 m₂.g2) (hZeta0 : m₁.zeta0 = m₂.zeta0) (hEps0 : m₁.eps0 = m₂.eps0)
    (hEps1 : m₁.eps1 = m₂.eps1) (hEps2 : m₁.eps2 = m₂.eps2) (hPUav : m₁.pMaxUav = m₂.pMaxUav)
    (hPRis : m₁.pMaxRis = m₂.pMaxRis) (hAMax : m₁.aMax = m₂.aMax)
    (hSigmaU2 : m₁.sigmaU2 = m₂.sigmaU2) (hSigmaR2 : m₁.sigmaR2 = m₂.sigmaR2)
    (hDMax : m₁.dMax = m₂.dMax) : m₁ = m₂ := by
  cases m₁; cases m₂; dsimp only at *; subst hK hN hNt hT; simp only [heq_eq_eq] at *
  subst_vars; rfl

/-- Optimization variables `({b_k[t]}, {v[t]}, {w[t]}, {α_n[t]})` for the mobile-UAV TDMA
max-min problem `(P_tra)`. -/
@[ext]
structure MobileDecision (K N Nt T : ℕ) where
  /-- TDMA user scheduling indicators `b_k[t]` at slot `t` for UE `k`. -/
  sched : Fin T → Fin K → ℝ
  /-- UAV 3D trajectory positions `v[t]` across slots `t`. -/
  uavTraj : Fin T → EuclideanSpace ℝ (Fin 3)
  /-- UAV transmit beamforming vector `w[t]` at slot `t`. -/
  beamformer : Fin T → EuclideanSpace ℂ (Fin Nt)
  /-- Hybrid RIS coefficients `α_n[t]` at slot `t`. -/
  risCoeff : Fin T → Fin N → ℂ

/-- Aggregated noise variance `σ_k^2[t] = σ_r^2 ‖h_{2,k}ᴴ Ψ[t]‖^2 + σ_u^2` at UE `k` and time
slot `t` in the mobile-UAV network. -/
noncomputable def mobileNoiseVar (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) : ℝ :=
  net.sigmaR2 * ∑ n ∈ net.activeSet,
    ‖dec.risCoeff t n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 +
    net.sigmaU2

/-- Definitional equality for `mobileNoiseVar`. -/
theorem mobileNoiseVar_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileNoiseVar net dec t k =
      net.sigmaR2 * ∑ n ∈ net.activeSet,
        ‖dec.risCoeff t n‖ ^ 2 *
          ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 +
        net.sigmaU2 := rfl

/-- Evaluation of `mobileNoiseVar`. -/
@[simp, grind =]
theorem mobileNoiseVar_apply (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileNoiseVar net dec t k =
      net.sigmaR2 * ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
        (|net.zeta0 ^ (2⁻¹ : ℝ)| *
          (|‖net.risLoc - net.ueLoc k‖ ^ (-(net.eps2 * 2⁻¹))| * ‖net.g2 k n‖)) ^ 2 +
        net.sigmaU2 := by
  rw [mobileNoiseVar_def]; simp

/-- Frobenius-norm formula `σ_k^2[t] = σ_r^2 ‖h_{2,k}ᴴ Ψ[t]‖_F^2 + σ_u^2` for
`mobileNoiseVar`. -/
theorem mobileNoiseVar_eq_frobenius (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileNoiseVar net dec t k =
      net.sigmaR2 *
        ‖(Matrix.of fun n (_ : Fin 1) ↦
          risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n)ᴴ *
          activeRisMatrix net.activeSet (dec.risCoeff t)‖ ^ 2 +
        net.sigmaU2 :=
  activeRis_noise_frobenius_sq net.activeSet (dec.risCoeff t)
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
    net.sigmaR2 net.sigmaU2

/-- Achievable SNR of UE `k` when scheduled at time slot `t` in the mobile-UAV TDMA network. -/
noncomputable def mobileSlotSinr (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) : ℝ :=
  let h := effectiveChannel
    (directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k) (net.g0 t k))
    (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
    (dec.risCoeff t)
  ‖⟪h, dec.beamformer t⟫_ℂ‖ ^ 2 / mobileNoiseVar net dec t k

/-- Definitional equality for `mobileSlotSinr`. -/
theorem mobileSlotSinr_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileSlotSinr net dec t k =
      let h := effectiveChannel
        (directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k) (net.g0 t k))
        (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
        (dec.risCoeff t)
      ‖⟪h, dec.beamformer t⟫_ℂ‖ ^ 2 / mobileNoiseVar net dec t k := rfl

/-- Evaluation of `mobileSlotSinr`. -/
@[simp, grind =]
theorem mobileSlotSinr_apply (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileSlotSinr net dec t k =
      ‖⟪effectiveChannel
        (directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k) (net.g0 t k))
        (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
        (dec.risCoeff t), dec.beamformer t⟫_ℂ‖ ^ 2 /
        (net.sigmaR2 * ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
          (|net.zeta0 ^ (2⁻¹ : ℝ)| *
            (|‖net.risLoc - net.ueLoc k‖ ^ (-(net.eps2 * 2⁻¹))| * ‖net.g2 k n‖)) ^ 2 +
          net.sigmaU2) := by
  rw [mobileSlotSinr_def, mobileNoiseVar_apply]

/-- Instantaneous achievable rate `R_k^{tra}[t] = log (1 + SINR_k^{tra}[t])` of UE `k` at slot
`t` in the mobile-UAV TDMA network. -/
noncomputable def mobileSlotRate (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) : ℝ :=
  Real.log (1 + mobileSlotSinr net dec t k)

/-- Definitional equality for `mobileSlotRate`. -/
theorem mobileSlotRate_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileSlotRate net dec t k = Real.log (1 + mobileSlotSinr net dec t k) := rfl

/-- Evaluation of `mobileSlotRate`. -/
@[simp, grind =]
theorem mobileSlotRate_apply (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) (k : Fin net.K) :
    mobileSlotRate net dec t k = Real.log (1 + mobileSlotSinr net dec t k) := rfl

/-- Average achievable rate `R_k^{tra} = (1 / T) ∑_t b_k[t] R_k^{tra}[t]` of UE `k` over all
`T` time slots in the mobile-UAV TDMA network. -/
noncomputable def mobileAvgRate (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (k : Fin net.K) : ℝ :=
  (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, dec.sched t k * mobileSlotRate net dec t k

/-- Definitional equality for `mobileAvgRate`. -/
theorem mobileAvgRate_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (k : Fin net.K) :
    mobileAvgRate net dec k =
      (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, dec.sched t k * mobileSlotRate net dec t k := rfl

/-- Evaluation of `mobileAvgRate`. -/
@[simp, grind =]
theorem mobileAvgRate_apply (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (k : Fin net.K) :
    mobileAvgRate net dec k =
      (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, dec.sched t k * mobileSlotRate net dec t k := rfl

/-- Active RIS transmit power `p^{ris}[t]` at time slot `t` in the mobile-UAV network. -/
noncomputable def mobileSlotRisPower (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) : ℝ :=
  ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
    (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t) n j‖ ^ 2) *
        ‖dec.beamformer t‖ ^ 2)

/-- Definitional equality for `mobileSlotRisPower`. -/
theorem mobileSlotRisPower_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) :
    mobileSlotRisPower net dec t =
      ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
        (net.sigmaR2 +
          (∑ j, ‖uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t) n j‖ ^ 2) *
            ‖dec.beamformer t‖ ^ 2) := rfl

/-- Evaluation of `mobileSlotRisPower`. -/
@[simp, grind =]
theorem mobileSlotRisPower_apply (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) :
    mobileSlotRisPower net dec t =
      ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
        (net.sigmaR2 +
          (∑ j, (|net.zeta0 ^ (2⁻¹ : ℝ)| *
            (|‖dec.uavTraj t - net.risLoc‖ ^ (-(net.eps1 * 2⁻¹))| * ‖net.G1 t n j‖)) ^ 2) *
            ‖dec.beamformer t‖ ^ 2) := by
  rw [mobileSlotRisPower_def]; simp

/-- Exact Frobenius-norm identity
`p^{ris}[t] = σ_r^2 ‖Ψ[t]‖_F^2 + ‖Ψ[t] H₁[t]‖_F^2 ‖w[t]‖^2` for `mobileSlotRisPower`. -/
theorem mobileSlotRisPower_eq_frobenius (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T) :
    mobileSlotRisPower net dec t =
      net.sigmaR2 * ‖activeRisMatrix net.activeSet (dec.risCoeff t)‖ ^ 2 +
        ‖activeRisMatrix net.activeSet (dec.risCoeff t) *
          uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t)‖ ^ 2 *
          ‖dec.beamformer t‖ ^ 2 :=
  activeRis_power_frobenius_sq net.activeSet (dec.risCoeff t)
    (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
    net.sigmaR2 (‖dec.beamformer t‖ ^ 2)

/-- Standing well-posedness conditions on the parameters of a `MobileNetwork`. -/
def IsMobileWellPosed (net : MobileNetwork) : Prop :=
  0 < net.K ∧ 0 < net.N ∧ 0 < net.Nt ∧ 0 < net.T ∧ 0 < net.zeta0 ∧ 0 < net.eps0 ∧
    0 < net.eps1 ∧ 0 < net.eps2 ∧ 0 ≤ net.pMaxUav ∧ 0 ≤ net.pMaxRis ∧ 0 ≤ net.aMax ∧
    0 < net.sigmaU2 ∧ 0 ≤ net.sigmaR2 ∧ 0 ≤ net.dMax ∧ ∀ k, net.risLoc ≠ net.ueLoc k

/-- Definitional equality for `IsMobileWellPosed`. -/
theorem isMobileWellPosed_def (net : MobileNetwork) :
    IsMobileWellPosed net =
      (0 < net.K ∧ 0 < net.N ∧ 0 < net.Nt ∧ 0 < net.T ∧ 0 < net.zeta0 ∧ 0 < net.eps0 ∧
        0 < net.eps1 ∧ 0 < net.eps2 ∧ 0 ≤ net.pMaxUav ∧ 0 ≤ net.pMaxRis ∧ 0 ≤ net.aMax ∧
        0 < net.sigmaU2 ∧ 0 ≤ net.sigmaR2 ∧ 0 ≤ net.dMax ∧ ∀ k, net.risLoc ≠ net.ueLoc k) := rfl

/-- Unfolding characterization of `IsMobileWellPosed`. -/
@[simp, grind =]
theorem isMobileWellPosed_iff (net : MobileNetwork) :
    IsMobileWellPosed net ↔
      0 < net.K ∧ 0 < net.N ∧ 0 < net.Nt ∧ 0 < net.T ∧ 0 < net.zeta0 ∧ 0 < net.eps0 ∧
        0 < net.eps1 ∧ 0 < net.eps2 ∧ 0 ≤ net.pMaxUav ∧ 0 ≤ net.pMaxRis ∧ 0 ≤ net.aMax ∧
        0 < net.sigmaU2 ∧ 0 ≤ net.sigmaR2 ∧ 0 ≤ net.dMax ∧ ∀ k, net.risLoc ≠ net.ueLoc k :=
  Iff.rfl

/-- Geometric separation across all trajectory slots so all link distances are nonzero. -/
def IsMobileSeparated (net : MobileNetwork)
    (traj : Fin net.T → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t k, traj t ≠ net.ueLoc k) ∧ (∀ t, traj t ≠ net.risLoc) ∧
    (∀ k, net.risLoc ≠ net.ueLoc k)

/-- Definitional equality for `IsMobileSeparated`. -/
theorem isMobileSeparated_def (net : MobileNetwork)
    (traj : Fin net.T → EuclideanSpace ℝ (Fin 3)) :
    IsMobileSeparated net traj =
      ((∀ t k, traj t ≠ net.ueLoc k) ∧ (∀ t, traj t ≠ net.risLoc) ∧
        (∀ k, net.risLoc ≠ net.ueLoc k)) := rfl

/-- Unfolding characterization of `IsMobileSeparated`. -/
@[simp, grind =]
theorem isMobileSeparated_iff (net : MobileNetwork)
    (traj : Fin net.T → EuclideanSpace ℝ (Fin 3)) :
    IsMobileSeparated net traj ↔
      (∀ t k, traj t ≠ net.ueLoc k) ∧ (∀ t, traj t ≠ net.risLoc) ∧
        (∀ k, net.risLoc ≠ net.ueLoc k) := Iff.rfl

/-- Binary-scheduling feasibility predicate for the mobile-UAV TDMA problem `(P_tra)`. -/
def IsMobileFeasible (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) : Prop :=
  IsMobileSeparated net dec.uavTraj ∧
    (∀ hT : 0 < net.T,
      dec.uavTraj ⟨0, hT⟩ = dec.uavTraj ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
    (∀ t : Fin (net.T - 1),
      ‖dec.uavTraj ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
        dec.uavTraj ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
    (∀ t k, dec.sched t k = 0 ∨ dec.sched t k = 1) ∧ (∀ t, ∑ k, dec.sched t k ≤ 1) ∧
    (∀ t, ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav) ∧
    (∀ t n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) ∧
    (∀ t n, n ∈ net.activeSet → ‖dec.risCoeff t n‖ ≤ net.aMax) ∧
    (∀ t, mobileSlotRisPower net dec t ≤ net.pMaxRis)

/-- Definitional equality for `IsMobileFeasible`. -/
theorem isMobileFeasible_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) :
    IsMobileFeasible net dec =
      (IsMobileSeparated net dec.uavTraj ∧
        (∀ hT : 0 < net.T,
          dec.uavTraj ⟨0, hT⟩ = dec.uavTraj ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1),
          ‖dec.uavTraj ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
            dec.uavTraj ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, dec.sched t k = 0 ∨ dec.sched t k = 1) ∧ (∀ t, ∑ k, dec.sched t k ≤ 1) ∧
        (∀ t, ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav) ∧
        (∀ t n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) ∧
        (∀ t n, n ∈ net.activeSet → ‖dec.risCoeff t n‖ ≤ net.aMax) ∧
        (∀ t, mobileSlotRisPower net dec t ≤ net.pMaxRis)) := rfl

/-- Unfolding characterization of `IsMobileFeasible`. -/
@[simp, grind =]
theorem isMobileFeasible_iff (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) :
    IsMobileFeasible net dec ↔
      ((∀ t k, dec.uavTraj t ≠ net.ueLoc k) ∧ (∀ t, dec.uavTraj t ≠ net.risLoc) ∧
        (∀ k, net.risLoc ≠ net.ueLoc k)) ∧
        (∀ hT : 0 < net.T,
          dec.uavTraj ⟨0, hT⟩ = dec.uavTraj ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1),
          ‖dec.uavTraj ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
            dec.uavTraj ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, dec.sched t k = 0 ∨ dec.sched t k = 1) ∧ (∀ t, ∑ k, dec.sched t k ≤ 1) ∧
        (∀ t, ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav) ∧
        (∀ t n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) ∧
        (∀ t n, n ∈ net.activeSet → ‖dec.risCoeff t n‖ ≤ net.aMax) ∧
        (∀ t, mobileSlotRisPower net dec t ≤ net.pMaxRis) := by
  rw [isMobileFeasible_def, isMobileSeparated_def]

/-- Continuous-scheduling relaxation feasibility predicate for `(P_tra)`, replacing binary
scheduling `b_k[t] ∈ {0, 1}` with `0 ≤ b_k[t] ≤ 1`. -/
def IsMobileRelaxedFeasible (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) : Prop :=
  IsMobileSeparated net dec.uavTraj ∧
    (∀ hT : 0 < net.T,
      dec.uavTraj ⟨0, hT⟩ = dec.uavTraj ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
    (∀ t : Fin (net.T - 1),
      ‖dec.uavTraj ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
        dec.uavTraj ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
    (∀ t k, 0 ≤ dec.sched t k ∧ dec.sched t k ≤ 1) ∧ (∀ t, ∑ k, dec.sched t k ≤ 1) ∧
    (∀ t, ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav) ∧
    (∀ t n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) ∧
    (∀ t n, n ∈ net.activeSet → ‖dec.risCoeff t n‖ ≤ net.aMax) ∧
    (∀ t, mobileSlotRisPower net dec t ≤ net.pMaxRis)

/-- Definitional equality for `IsMobileRelaxedFeasible`. -/
theorem isMobileRelaxedFeasible_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) :
    IsMobileRelaxedFeasible net dec =
      (IsMobileSeparated net dec.uavTraj ∧
        (∀ hT : 0 < net.T,
          dec.uavTraj ⟨0, hT⟩ = dec.uavTraj ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1),
          ‖dec.uavTraj ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
            dec.uavTraj ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, 0 ≤ dec.sched t k ∧ dec.sched t k ≤ 1) ∧ (∀ t, ∑ k, dec.sched t k ≤ 1) ∧
        (∀ t, ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav) ∧
        (∀ t n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) ∧
        (∀ t n, n ∈ net.activeSet → ‖dec.risCoeff t n‖ ≤ net.aMax) ∧
        (∀ t, mobileSlotRisPower net dec t ≤ net.pMaxRis)) := rfl

/-- Unfolding characterization of `IsMobileRelaxedFeasible`. -/
@[simp, grind =]
theorem isMobileRelaxedFeasible_iff (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) :
    IsMobileRelaxedFeasible net dec ↔
      ((∀ t k, dec.uavTraj t ≠ net.ueLoc k) ∧ (∀ t, dec.uavTraj t ≠ net.risLoc) ∧
        (∀ k, net.risLoc ≠ net.ueLoc k)) ∧
        (∀ hT : 0 < net.T,
          dec.uavTraj ⟨0, hT⟩ = dec.uavTraj ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1),
          ‖dec.uavTraj ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
            dec.uavTraj ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, 0 ≤ dec.sched t k ∧ dec.sched t k ≤ 1) ∧ (∀ t, ∑ k, dec.sched t k ≤ 1) ∧
        (∀ t, ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav) ∧
        (∀ t n, n ∉ net.activeSet → ‖dec.risCoeff t n‖ ≤ 1) ∧
        (∀ t n, n ∈ net.activeSet → ‖dec.risCoeff t n‖ ≤ net.aMax) ∧
        (∀ t, mobileSlotRisPower net dec t ≤ net.pMaxRis) := by
  rw [isMobileRelaxedFeasible_def, isMobileSeparated_def]

/-- Every binary-feasible mobile-UAV decision is relaxed-feasible. -/
theorem mobileFeasible_implies_relaxed (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T)
    (h : IsMobileFeasible net dec) :
    IsMobileRelaxedFeasible net dec := by
  rcases h with ⟨hSep, hInit, hVel, hBin, hSum, hUav, hPass, hAct, hRis⟩
  refine ⟨hSep, hInit, hVel, fun t k ↦ ?_, hSum, hUav, hPass, hAct, hRis⟩
  rcases hBin t k with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Minimum average achievable rate `min_{k ∈ K} R_k^{tra}` across all UEs in the mobile-UAV
TDMA network. -/
noncomputable def mobileMinRate (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) : ℝ :=
  ⨅ k, mobileAvgRate net dec k

/-- Definitional equality for `mobileMinRate`. -/
theorem mobileMinRate_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) :
    mobileMinRate net dec = ⨅ k, mobileAvgRate net dec k := rfl

/-- Evaluation of `mobileMinRate`. -/
@[simp, grind =]
theorem mobileMinRate_apply (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) :
    mobileMinRate net dec = ⨅ k, mobileAvgRate net dec k := rfl

/-- Epigraph equivalence for `mobileMinRate`: `mobileMinRate net dec ≥ τ` iff every UE achieves
average rate at least `τ` (for `0 < net.K`). -/
theorem mobileMinRate_ge_iff (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hK : 0 < net.K) (τ : ℝ) :
    mobileMinRate net dec ≥ τ ↔ ∀ k, mobileAvgRate net dec k ≥ τ := by
  have : Nonempty (Fin net.K) := ⟨⟨0, hK⟩⟩
  rw [mobileMinRate_def]
  exact le_ciInf_iff (Set.Finite.bddBelow (Set.finite_range _))

/-- Upper bound `mobileMinRate net dec ≤ mobileAvgRate net dec k` for every UE `k`. -/
theorem mobileMinRate_le (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (k : Fin net.K) :
    mobileMinRate net dec ≤ mobileAvgRate net dec k := by
  rw [mobileMinRate_def]
  exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k

/-- Positivity of `mobileNoiseVar` when `0 < net.sigmaU2` and `0 ≤ net.sigmaR2`. -/
theorem mobileNoiseVar_pos (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (t : Fin net.T) (k : Fin net.K) :
    0 < mobileNoiseVar net dec t k := by
  rw [mobileNoiseVar_def]
  have hsum : 0 ≤ ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [mul_nonneg hR hsum]

/-- Nonnegativity of `mobileSlotRate` when `0 < net.sigmaU2` and `0 ≤ net.sigmaR2`. -/
theorem mobileSlotRate_nonneg (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (t : Fin net.T) (k : Fin net.K) :
    0 ≤ mobileSlotRate net dec t k := by
  rw [mobileSlotRate_def, mobileSlotSinr_def]
  exact Real.log_nonneg (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (mobileNoiseVar_pos net dec hU hR t k).le))

/-- Nonnegativity of `mobileAvgRate` when `0 < net.sigmaU2`, `0 ≤ net.sigmaR2`, and
`0 ≤ dec.sched t k` for all `t`. -/
theorem mobileAvgRate_nonneg (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (k : Fin net.K) (hSched : ∀ t, 0 ≤ dec.sched t k) :
    0 ≤ mobileAvgRate net dec k := by
  rw [mobileAvgRate_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hSched t) (mobileSlotRate_nonneg net dec hU hR t k))

end MobileProblem

/-! ### 3. Non-Degenerate Feasibility Witnesses -/

section Witnesses

private def witnessUavLoc : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 20]
private def witnessRisLoc : EuclideanSpace ℝ (Fin 3) := !₂[0, 10, 5]
private def witnessUeLoc (k : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then !₂[-10, 0, 0] else !₂[10, 0, 0]
private def witnessG1 : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun n j ↦ if n.1 = j.1 then 1 else 0
private def witnessAlpha (n : Fin 4) : ℂ := if n.1 < 2 then 2 else 1

private lemma witness_uav_ne_ue (k : Fin 2) : witnessUavLoc ≠ witnessUeLoc k := by
  intro h; have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
  fin_cases k <;> norm_num [witnessUavLoc, witnessUeLoc] at h2

private lemma witness_uav_ne_ris : witnessUavLoc ≠ witnessRisLoc := by
  intro h; have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
  norm_num [witnessUavLoc, witnessRisLoc] at h2

private lemma witness_ris_ne_ue (k : Fin 2) : witnessRisLoc ≠ witnessUeLoc k := by
  intro h; have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
  fin_cases k <;> norm_num [witnessRisLoc, witnessUeLoc] at h2

private lemma witness_ris_power_le (pUav : ℝ) (hp : 0 ≤ pUav) (hp2 : pUav ≤ 2) :
    ∑ n ∈ ({0, 1} : Finset (Fin 4)), ‖witnessAlpha n‖ ^ 2 *
      ((1 : ℝ) + (∑ j : Fin 2, ‖uavRisChannel 1 2 witnessUavLoc witnessRisLoc witnessG1 n j‖ ^ 2) *
        pUav) ≤ 25 := by
  have hd1 : 1 ≤ ‖witnessUavLoc - witnessRisLoc‖ := by
    have hcomp : |(witnessUavLoc - witnessRisLoc) (2 : Fin 3)| ≤ ‖witnessUavLoc - witnessRisLoc‖ :=
      PiLp.norm_apply_le (witnessUavLoc - witnessRisLoc) (2 : Fin 3)
    have hval : (witnessUavLoc - witnessRisLoc) (2 : Fin 3) = 15 := by
      rw [PiLp.sub_apply]; change (20 : ℝ) - 5 = 15; norm_num
    rw [hval, abs_of_pos (by norm_num)] at hcomp; linarith
  have hrpow : ‖witnessUavLoc - witnessRisLoc‖ ^ (-(2 * 2⁻¹ : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hterm : ∀ n ∈ ({0, 1} : Finset (Fin 4)), ‖witnessAlpha n‖ ^ 2 *
      ((1 : ℝ) + (∑ j : Fin 2, ‖uavRisChannel 1 2 witnessUavLoc witnessRisLoc witnessG1 n j‖ ^ 2) *
        pUav) ≤ 12 := by
    intro n hn
    have hn2 : n.1 < 2 := by fin_cases n <;> simp_all
    have hα : ‖witnessAlpha n‖ ^ 2 = 4 := by simp [witnessAlpha, hn2]; norm_num
    have hG : ∑ j : Fin 2, ‖witnessG1 n j‖ ^ 2 ≤ 1 := by fin_cases n <;> norm_num [witnessG1]
    have hH : ∑ j : Fin 2,
        ‖uavRisChannel 1 2 witnessUavLoc witnessRisLoc witnessG1 n j‖ ^ 2 ≤ 1 := by
      simp only [uavRisChannel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(1 : ℝ) ^ (2⁻¹ : ℝ)| = 1 := by norm_num
      have h2 : |‖witnessUavLoc - witnessRisLoc‖ ^ (-(2 * 2⁻¹ : ℝ))| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hrpow
      calc ∑ j : Fin 2, (|(1 : ℝ) ^ (2⁻¹ : ℝ)| *
            (|‖witnessUavLoc - witnessRisLoc‖ ^ (-(2 * 2⁻¹ : ℝ))| * ‖witnessG1 n j‖)) ^ 2
          ≤ ∑ j : Fin 2, (1 * (1 * ‖witnessG1 n j‖)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_; rw [h1]; gcongr
        _ = ∑ j : Fin 2, ‖witnessG1 n j‖ ^ 2 := by simp
        _ ≤ 1 := hG
    rw [hα]; nlinarith
  calc ∑ n ∈ ({0, 1} : Finset (Fin 4)), ‖witnessAlpha n‖ ^ 2 *
        ((1 : ℝ) +
          (∑ j : Fin 2, ‖uavRisChannel 1 2 witnessUavLoc witnessRisLoc witnessG1 n j‖ ^ 2) * pUav)
      ≤ ∑ _n ∈ ({0, 1} : Finset (Fin 4)), (12 : ℝ) := Finset.sum_le_sum hterm
    _ = 24 := by norm_num
    _ ≤ 25 := by norm_num

private lemma witness_inner_ne_zero (k : Fin 2) :
    ⟪effectiveChannel
      (directChannel 1 2 witnessUavLoc (witnessUeLoc k) (EuclideanSpace.single k 1))
      (uavRisChannel 1 2 witnessUavLoc witnessRisLoc witnessG1)
      (risUeChannel 1 2 witnessRisLoc (witnessUeLoc k) (EuclideanSpace.single ⟨k.1, by omega⟩ 1))
      witnessAlpha, EuclideanSpace.single k (1 : ℂ)⟫_ℂ ≠ 0 := by
  rw [inner_effectiveChannel_eq_sum]
  have hd0 : 0 < ‖witnessUavLoc - witnessUeLoc k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (witness_uav_ne_ue k))
  have hd1 : 0 < ‖witnessUavLoc - witnessRisLoc‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr witness_uav_ne_ris)
  have hd2 : 0 < ‖witnessRisLoc - witnessUeLoc k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (witness_ris_ne_ue k))
  have hval :
      (∑ j : Fin 2, (starRingEnd ℂ)
          (directChannel 1 2 witnessUavLoc (witnessUeLoc k) (EuclideanSpace.single k 1) j) *
          EuclideanSpace.single k (1 : ℂ) j +
        ∑ n : Fin 4, ∑ j : Fin 2, (starRingEnd ℂ) (risUeChannel 1 2 witnessRisLoc (witnessUeLoc k)
            (EuclideanSpace.single ⟨k.1, by omega⟩ 1) n) *
          witnessAlpha n * uavRisChannel 1 2 witnessUavLoc witnessRisLoc witnessG1 n j *
          EuclideanSpace.single k (1 : ℂ) j) =
        ((‖witnessUavLoc - witnessUeLoc k‖ ^ (-2 * 2⁻¹ : ℝ) +
          2 * (‖witnessRisLoc - witnessUeLoc k‖ ^ (-2 * 2⁻¹ : ℝ) *
            ‖witnessUavLoc - witnessRisLoc‖ ^ (-2 * 2⁻¹ : ℝ)) : ℝ) : ℂ) := by
    fin_cases k <;> simp [Fin.sum_univ_four, witnessG1, witnessAlpha] <;> ring
  rw [hval, Complex.ofReal_ne_zero]
  positivity

private noncomputable abbrev witnessStaticNetwork : StaticNetwork where
  K := 2; N := 4; Nt := 2; activeSet := {0, 1}; risLoc := witnessRisLoc; ueLoc := witnessUeLoc
  g0 := fun k ↦ EuclideanSpace.single k 1; G1 := witnessG1
  g2 := fun k ↦ EuclideanSpace.single ⟨k.1, by omega⟩ 1
  zeta0 := 1; eps0 := 2; eps1 := 2; eps2 := 2
  pMaxUav := 4; pMaxRis := 25; aMax := 4; sigmaU2 := 1; sigmaR2 := 1

private noncomputable abbrev witnessStaticDecision : StaticDecision 2 4 2 where
  uavLoc := witnessUavLoc; beamformer := fun k ↦ EuclideanSpace.single k 1
  risCoeff := witnessAlpha

private noncomputable abbrev witnessMobileNetwork : MobileNetwork where
  K := 2; N := 4; Nt := 2; T := 2; activeSet := {0, 1}; risLoc := witnessRisLoc
  ueLoc := witnessUeLoc; g0 := fun _ k ↦ EuclideanSpace.single k 1; G1 := fun _ ↦ witnessG1
  g2 := fun k ↦ EuclideanSpace.single ⟨k.1, by omega⟩ 1
  zeta0 := 1; eps0 := 2; eps1 := 2; eps2 := 2
  pMaxUav := 4; pMaxRis := 25; aMax := 4; sigmaU2 := 1; sigmaR2 := 1; dMax := 1

private noncomputable abbrev witnessMobileDecision : MobileDecision 2 4 2 2 where
  sched := fun t k ↦ if t.1 = k.1 then 1 else 0; uavTraj := fun _ ↦ witnessUavLoc
  beamformer := fun t ↦ EuclideanSpace.single t 1; risCoeff := fun _ ↦ witnessAlpha

/-- Non-vacuity witness: there exists a well-posed multi-user, multi-antenna, hybrid
active-passive static-UAV network and feasible decision achieving strictly positive minimum rate. -/
theorem exists_nondegenerate_static_feasible :
    ∃ (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt),
      IsStaticWellPosed net ∧ IsStaticFeasible net dec ∧ 0 < staticMinRate net dec := by
  refine ⟨witnessStaticNetwork, witnessStaticDecision, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, witness_ris_ne_ue⟩
  · refine ⟨⟨witness_uav_ne_ue, witness_uav_ne_ris, witness_ris_ne_ue⟩,
      by norm_num [Fin.sum_univ_two], ?_, ?_, ?_⟩
    · intro n hn; fin_cases n <;> simp_all [witnessAlpha]
    · intro n hn; fin_cases n <;> simp_all [witnessAlpha] <;> norm_num
    · rw [staticRisPower_def]
      have hw : ∑ k : Fin 2, ‖witnessStaticDecision.beamformer k‖ ^ 2 = 2 := by
        norm_num [Fin.sum_univ_two]
      rw [hw]; exact witness_ris_power_le 2 (by norm_num) (le_refl 2)
  · have hU : (0 : ℝ) < witnessStaticNetwork.sigmaU2 := by norm_num
    have hR : (0 : ℝ) ≤ witnessStaticNetwork.sigmaR2 := by norm_num
    have hpos : ∀ k : Fin 2, 0 < staticRate witnessStaticNetwork witnessStaticDecision k := by
      intro k
      rw [staticRate_def]
      refine Real.log_pos ?_
      rw [lt_add_iff_pos_right, staticSinr_def]
      refine div_pos ?_ ?_
      · rw [sq_pos_iff, norm_ne_zero_iff]; exact witness_inner_ne_zero k
      · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (staticNoiseVar_pos witnessStaticNetwork witnessStaticDecision hU hR k)
    rcases exists_eq_ciInf_of_finite (f := staticRate witnessStaticNetwork witnessStaticDecision)
      with ⟨k, hk⟩
    rw [staticMinRate_def, ← hk]; exact hpos k

/-- Non-vacuity witness: there exists a well-posed multi-user, multi-antenna, hybrid
active-passive mobile-UAV TDMA network and feasible decision achieving strictly positive minimum
average rate. -/
theorem exists_nondegenerate_mobile_feasible :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T),
      IsMobileWellPosed net ∧ IsMobileFeasible net dec ∧ 0 < mobileMinRate net dec := by
  refine ⟨witnessMobileNetwork, witnessMobileDecision, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      witness_ris_ne_ue⟩
  · refine ⟨⟨fun _ k ↦ witness_uav_ne_ue k, fun _ ↦ witness_uav_ne_ris, witness_ris_ne_ue⟩,
      fun _ ↦ rfl, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t k; fin_cases t <;> fin_cases k <;> simp
    · intro t; rw [Fin.sum_univ_two]; fin_cases t <;> norm_num
    · intro t; fin_cases t <;> norm_num
    · intro _ n hn; fin_cases n <;> simp_all [witnessAlpha]
    · intro _ n hn; fin_cases n <;> simp_all [witnessAlpha] <;> norm_num
    · intro t; rw [mobileSlotRisPower_def]
      have hw : ‖witnessMobileDecision.beamformer t‖ ^ 2 = 1 := by fin_cases t <;> norm_num
      rw [hw]; exact witness_ris_power_le 1 (by norm_num) (by norm_num)
  · have hU : (0 : ℝ) < witnessMobileNetwork.sigmaU2 := by norm_num
    have hR : (0 : ℝ) ≤ witnessMobileNetwork.sigmaR2 := by norm_num
    have hT : (0 : ℝ) < (witnessMobileNetwork.T : ℝ)⁻¹ := by norm_num
    have hpos : ∀ k : Fin 2, 0 < mobileAvgRate witnessMobileNetwork witnessMobileDecision k := by
      intro k
      have hslot : 0 < mobileSlotRate witnessMobileNetwork witnessMobileDecision k k := by
        rw [mobileSlotRate_def]; refine Real.log_pos ?_
        rw [lt_add_iff_pos_right, mobileSlotSinr_def]
        refine div_pos ?_ ?_
        · rw [sq_pos_iff, norm_ne_zero_iff]; exact witness_inner_ne_zero k
        · exact mobileNoiseVar_pos witnessMobileNetwork witnessMobileDecision hU hR k k
      rw [mobileAvgRate_def, Fin.sum_univ_two]
      fin_cases k <;> dsimp only <;> norm_num <;> simpa using mul_pos hT hslot
    rcases exists_eq_ciInf_of_finite (f := mobileAvgRate witnessMobileNetwork witnessMobileDecision)
      with ⟨k, hk⟩
    rw [mobileMinRate_def, ← hk]; exact hpos k

end Witnesses

end Papers.arxiv_2306_14008

end
