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

public import PaperLib.Optimization.SuccessiveConvex.InnerApprox
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Papers.arxiv_2306_14008.MobileActiveRisSubproblem
public import Papers.arxiv_2306_14008.MobileBeamformingSubproblem
public import Papers.arxiv_2306_14008.MobilePassiveRisSubproblem
public import Papers.arxiv_2306_14008.MobileTrajectoryConvexity
public import Papers.arxiv_2306_14008.MobileTrajectorySlacks
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall BCA--SCA Algorithm and Convergence for Mobile-UAV Max-Min Fairness `(P_tra)`

Formalization of Section IV-E (Algorithm 2 `\label{alg_opt_tra}`, lines 854–888 of
`arXiv:2306.14008v1`) from Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu,
Antti Tolli, Symeon Chatzinotas, and Markku Juntti, *"Fairness Enhancement of UAV Systems with
Hybrid Active-Passive RIS"*:

1. **Algorithm 2 State, Initialization, and Closed-Form Operators (Step 1 & Steps 4, 6)**:
   `MobileIterate` bundling `(b^{(i)}, v^{(i)}, w^{(i)}, \phi^{(i)}, \psi^{(i)}, \alpha^{(i)},
   \mathcal{V}^{(i)}, \vartheta^{(i)})`, projection `MobileIterate.toDecision`, canonical active
   RIS slack `canonicalMobileActiveSlacks`, initialization `initMobileIterate`, closed-form MRT
   beamformer operator `mobileOptBeamformer` (`\eqref{eq_w_sol}`, `\eqref{eq_p_sol}`), closed-form
   passive RIS operator `mobileOptPassiveRis` (`\eqref{eq_opt_phase_passive}`), and unique TDMA
   slot extraction `exists_slotUe_of_binary`.
2. **4-Block Cyclic SCA/Closed-Form Steps and Anchor Tightness (Steps 3–8)**:
   `IsMobileSchedStep`, `IsMobileBfStep`, `IsMobileTrajStep`, `IsMobilePassiveRisStep`,
   `IsMobileActiveRisStep`, and combined `IsMobileRisStep`, with anchor tightness
   (`mobileSchedStep_self`, `mobileBfStep_self`, `mobileTrajStep_self`,
   `mobileActiveRisStep_self`, `mobileRisStep_self`), closed-form optimality
   (`mobileOptBeamformer_isBfStep`, `mobileOptPassiveRis_isStep`), and per-block ascent.
3. **4-Block Sweep Ascent, Finite Rate Bound, and Convergence (line 862)**:
   `IsMobileAlgSweep`, 4-block monotonicity and strict ascent (`mobileAlgSweep_ascent`,
   `mobileAlgSweep_strict_ascent`) via `Optimization.bca_four_block_ascent` and
   `Optimization.bca_four_block_strict_ascent`, uniform Shannon--Hartley bound
   `mobileMinRate_le_of_minSeparated`, sequence convergence `mobileAlg_convergence` via
   `Optimization.bca_seq_tendsto_of_step`, and non-degenerate multi-user hybrid-RIS witnesses.

## Main declarations

- `Papers.arxiv_2306_14008.MobileIterate`,
  `Papers.arxiv_2306_14008.canonicalMobileActiveSlacks`,
  `Papers.arxiv_2306_14008.initMobileIterate`,
  `Papers.arxiv_2306_14008.mobileOptBeamformer`,
  `Papers.arxiv_2306_14008.mobileOptPassiveRis`,
  `Papers.arxiv_2306_14008.exists_slotUe_of_binary`.
- `Papers.arxiv_2306_14008.IsMobileSchedStep`,
  `Papers.arxiv_2306_14008.IsMobileBfStep`,
  `Papers.arxiv_2306_14008.IsMobileTrajStep`,
  `Papers.arxiv_2306_14008.IsMobileRisStep`,
  `Papers.arxiv_2306_14008.IsMobileAlgSweep`,
  `Papers.arxiv_2306_14008.mobileOptBeamformer_isBfStep`,
  `Papers.arxiv_2306_14008.mobileOptPassiveRis_isStep`,
  `Papers.arxiv_2306_14008.mobileAlgSweep_ascent`,
  `Papers.arxiv_2306_14008.mobileAlgSweep_strict_ascent`.
- `Papers.arxiv_2306_14008.IsMobileMinSeparated`,
  `Papers.arxiv_2306_14008.mobileMinRate_le_of_minSeparated`,
  `Papers.arxiv_2306_14008.mobileAlg_convergence`,
  `Papers.arxiv_2306_14008.mobileAlg_convergence_witness`,
  `Papers.arxiv_2306_14008.mobileAlg_strict_ascent_witness`.

## Source correspondence

Corresponds to Section IV-E (`\label{alg_opt_tra}`, Algorithm 2, lines 854–888) of
`main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

None in Section IV-E directly; closed-form power allocation `mobileOptBeamformer` uses the
repaired `optimalSlotPower` (line 594), active-RIS step uses the repaired
`mobileActiveNoiseMatrix` and TDMA-averaged rate constraint (lines 813–827), and the
closed-form beamforming and passive-RIS operators (`mobileOptBeamformer_isBfStep`,
`mobileOptPassiveRis_isStep`) apply whenever `it₁.sched` satisfies the single-UE-per-slot
support condition `hSlot : ∀ t k, k ≠ schedUe t → it₁.sched t k = 0` (automatically satisfied
for binary TDMA schedules via `exists_slotUe_of_binary`, whereas fractional time-sharing
iterates from the LP relaxation `IsMobileSchedStep` do not designate a unique active UE per
slot). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter
open scoped ComplexConjugate InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2306_14008

/-! ### 1. Algorithm 2 State, Initialization, and Closed-Form Operators -/

section StateAndOperators

/-- Complete iterate state `(b^{(i)}, v^{(i)}, w^{(i)}, \phi^{(i)}, \psi^{(i)}, \alpha^{(i)},
\mathcal{V}^{(i)}, \vartheta^{(i)})` maintained at iteration `i` of Algorithm 2. -/
@[ext]
structure MobileIterate (net : MobileNetwork) where
  /-- Current TDMA user scheduling weights `b_k^{(i)}[t]`. -/
  sched : Fin net.T → Fin net.K → ℝ
  /-- Current UAV 3D trajectory `v^{(i)}[t]`. -/
  uavTraj : Fin net.T → EuclideanSpace ℝ (Fin 3)
  /-- Current UAV transmit beamforming vectors `w^{(i)}[t]`. -/
  beamformer : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)
  /-- Current passive RIS reflection coefficients `\phi^{(i)}[t]`. -/
  passiveCoeff : Fin net.T → Fin net.N → ℂ
  /-- Current active RIS amplification coefficients `\psi^{(i)}[t]`. -/
  activeCoeff : Fin net.T → Fin net.N → ℂ
  /-- Current combined hybrid RIS coefficients `\alpha^{(i)}[t] = \phi^{(i)}[t] + \psi^{(i)}[t]`. -/
  risCoeff : Fin net.T → Fin net.N → ℂ
  /-- Current trajectory slack bundle `\mathcal{V}^{(i)}` for `\eqref{prob_trajectory_1}`. -/
  trajSlacks : MobileTrajSlacks net.K net.T
  /-- Current active RIS denominator slacks `\vartheta_k^{(i)}[t]` for
  `\eqref{problem_psi_1}`. -/
  risDenSlack : Fin net.T → Fin net.K → ℝ

/-- Forgetful projection from `MobileIterate net` to the primal decision `MobileDecision`. -/
def MobileIterate.toDecision {net : MobileNetwork} (it : MobileIterate net) :
    MobileDecision net.K net.N net.Nt net.T where
  sched := it.sched
  uavTraj := it.uavTraj
  beamformer := it.beamformer
  risCoeff := it.risCoeff

theorem MobileIterate.toDecision_def {net : MobileNetwork} (it : MobileIterate net) :
    it.toDecision =
      { sched := it.sched, uavTraj := it.uavTraj, beamformer := it.beamformer,
        risCoeff := it.risCoeff } := rfl

/-- Canonical active-RIS noise quadratic slack `\vartheta_k[t] = (\psi[t]^H \tilde{D}_k \psi[t]).re`
achieving equality in `\eqref{cons_min_rate_2b}`. -/
noncomputable def canonicalMobileActiveSlacks (net : MobileNetwork)
    (ψ : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) (k : Fin net.K) : ℝ :=
  (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ
    (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ t)).ofLp)).re

theorem canonicalMobileActiveSlacks_def (net : MobileNetwork)
    (ψ : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) (k : Fin net.K) :
    canonicalMobileActiveSlacks net ψ t k =
      (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ
        (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ t)).ofLp)).re := rfl

/-- Closed-form passive RIS update operator (`\label{eq_opt_phase_passive}`, Step 6): aligns each
passive element `n ∉ activeSet` to the composite direct-plus-active channel of the scheduled UE
`schedUe t` and vanishes on `activeSet`. -/
noncomputable def mobileOptPassiveRis (net : MobileNetwork) (schedUe : Fin net.T → Fin net.K)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (ψ : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) (n : Fin net.N) : ℂ :=
  if n ∈ net.activeSet then 0 else
    let k := schedUe t
    let z := mobileDirectScalar net t k (v t) (w t) +
      ∑ m ∈ net.activeSet, ψ t m * mobileCascadeVec net t k (v t) (w t) m
    optimalPassiveCoeff z (mobileCascadeVec net t k (v t) (w t) n)

theorem mobileOptPassiveRis_supp (net : MobileNetwork) (schedUe : Fin net.T → Fin net.K)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (ψ : Fin net.T → Fin net.N → ℂ)
    (t : Fin net.T) (n : Fin net.N) (hn : n ∈ net.activeSet) :
    mobileOptPassiveRis net schedUe v w ψ t n = 0 := by
  rw [mobileOptPassiveRis]; simp only [hn, ↓reduceIte]

theorem mobileOptPassiveRis_norm (net : MobileNetwork) (schedUe : Fin net.T → Fin net.K)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (ψ : Fin net.T → Fin net.N → ℂ)
    (t : Fin net.T) (n : Fin net.N) (hn : n ∉ net.activeSet) :
    ‖mobileOptPassiveRis net schedUe v w ψ t n‖ = 1 := by
  rw [mobileOptPassiveRis]; simp only [hn, ↓reduceIte]
  exact norm_optimalPassiveCoeff _ _

/-- Closed-form MRT beamforming and active-RIS-constrained power allocation operator
(`\label{eq_w_sol}`, Step 4) for scheduled slot UEs `schedUe`. -/
noncomputable def mobileOptBeamformer (net : MobileNetwork) (schedUe : Fin net.T → Fin net.K)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (α : Fin net.T → Fin net.N → ℂ)
    (t : Fin net.T) : EuclideanSpace ℂ (Fin net.Nt) :=
  let k := schedUe t
  let h := effectiveChannel
    (directChannel net.zeta0 net.eps0 (v t) (net.ueLoc k) (net.g0 t k))
    (uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t))
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
    (α t)
  mrtBeamformer (optimalSlotPower net t (v t) (α t)) h

/-- Step 1 initialization of Algorithm 2 (`\label{alg_opt_tra}`, line 869): from initial
`(b^{(0)}, v^{(0)}, w^{(0)}, \psi^{(0)})` and slot UE map `schedUe`, sets `\phi^{(0)}` via
`\eqref{eq_opt_phase_passive}`, `\alpha^{(0)} = \phi^{(0)} + \psi^{(0)}` via `\eqref{eq_sol_alpha}`,
and equality slacks `\mathcal{V}^{(0)}` and `\vartheta^{(0)}`. -/
noncomputable def initMobileIterate (net : MobileNetwork) (schedUe : Fin net.T → Fin net.K)
    (b₀ : Fin net.T → Fin net.K → ℝ) (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w₀ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (ψ₀ : Fin net.T → Fin net.N → ℂ) :
    MobileIterate net :=
  let φ₀ := mobileOptPassiveRis net schedUe v₀ w₀ ψ₀
  let α₀ := fun t n ↦ φ₀ t n + ψ₀ t n
  { sched := b₀
    uavTraj := v₀
    beamformer := w₀
    passiveCoeff := φ₀
    activeCoeff := ψ₀
    risCoeff := α₀
    trajSlacks := canonicalMobileTrajSlacks net v₀ w₀ α₀
    risDenSlack := canonicalMobileActiveSlacks net ψ₀ }

@[simp, grind =]
theorem initMobileIterate_toDecision (net : MobileNetwork) (schedUe : Fin net.T → Fin net.K)
    (b₀ : Fin net.T → Fin net.K → ℝ) (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w₀ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (ψ₀ : Fin net.T → Fin net.N → ℂ) :
    (initMobileIterate net schedUe b₀ v₀ w₀ ψ₀).toDecision =
      { sched := b₀, uavTraj := v₀, beamformer := w₀,
        risCoeff := fun t n ↦ mobileOptPassiveRis net schedUe v₀ w₀ ψ₀ t n + ψ₀ t n } := rfl

/-- Extraction of a unique per-slot UE index `schedUe : Fin net.T → Fin net.K` from any binary
TDMA schedule `b_k[t] ∈ {0, 1}` with `∑_k b_k[t] ≤ 1`. -/
theorem exists_slotUe_of_binary {T K : ℕ} (hK : 0 < K) (b : Fin T → Fin K → ℝ)
    (hBin : ∀ t k, b t k = 0 ∨ b t k = 1) (hSum : ∀ t, ∑ k, b t k ≤ 1) :
    ∃ schedUe : Fin T → Fin K, ∀ t k, k ≠ schedUe t → b t k = 0 := by
  classical
  have hAtSlot : ∀ t, ∃ k₀ : Fin K, ∀ k, k ≠ k₀ → b t k = 0 := fun t ↦ by
    by_cases hex : ∃ k₀ : Fin K, b t k₀ = 1
    · rcases hex with ⟨k₀, hk₀⟩
      refine ⟨k₀, fun k hne ↦ ?_⟩
      rcases hBin t k with hz | ho
      · exact hz
      · exfalso
        have hnonneg : ∀ m : Fin K, 0 ≤ b t m := fun m ↦ by
          rcases hBin t m with hm | hm <;> linarith
        have hpair : b t k + b t k₀ ≤ ∑ m : Fin K, b t m :=
          Finset.add_le_sum (fun m _ ↦ hnonneg m) (Finset.mem_univ k) (Finset.mem_univ k₀) hne
        linarith [hSum t]
    · push Not at hex
      refine ⟨⟨0, hK⟩, fun k _ ↦ ?_⟩
      rcases hBin t k with hz | ho
      · exact hz
      · exact absurd ho (hex k)
  exact ⟨fun t ↦ Classical.choose (hAtSlot t), fun t ↦ Classical.choose_spec (hAtSlot t)⟩

end StateAndOperators

/-! ### 2. Block Update Predicates, Anchor Tightness, Closed-Form Steps, and Ascent -/

section BlockUpdates

/-- Block 1 update step (Algorithm 2 Step 3, line 873): relaxed TDMA scheduling update solving
`\eqref{prob_scheduling}` anchored at objective at least `mobileMinRate net ⟨b₀, v, w, α⟩`. -/
def IsMobileSchedStep (net : MobileNetwork) (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (b₀ b₁ : Fin net.T → Fin net.K → ℝ) (τ₁ : ℝ) : Prop :=
  IsMobileSchedApproxFeasible net ⟨b₁, v, w, α⟩ τ₁ ∧ mobileMinRate net ⟨b₀, v, w, α⟩ ≤ τ₁

@[simp, grind =]
theorem isMobileSchedStep_iff (net : MobileNetwork) (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (b₀ b₁ : Fin net.T → Fin net.K → ℝ) (τ₁ : ℝ) :
    IsMobileSchedStep net v w α b₀ b₁ τ₁ ↔
      IsMobileSchedApproxFeasible net ⟨b₁, v, w, α⟩ τ₁ ∧
        mobileMinRate net ⟨b₀, v, w, α⟩ ≤ τ₁ := Iff.rfl

/-- Block 2 update step (Algorithm 2 Step 4, line 875): UAV transmit beamforming update solving
`\eqref{problem_power}` subject to UAV power and slot active RIS power budgets. -/
def IsMobileBfStep (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (α : Fin net.T → Fin net.N → ℂ)
    (w₀ w₁ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (τ₂ : ℝ) : Prop :=
  (∀ t, ‖w₁ t‖ ^ 2 ≤ net.pMaxUav) ∧
    (∀ t, mobileSlotRisPower net ⟨b, v, w₁, α⟩ t ≤ net.pMaxRis) ∧
    (∀ k, τ₂ ≤ mobileAvgRate net ⟨b, v, w₁, α⟩ k) ∧
    mobileMinRate net ⟨b, v, w₀, α⟩ ≤ τ₂

@[simp, grind =]
theorem isMobileBfStep_iff (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (α : Fin net.T → Fin net.N → ℂ)
    (w₀ w₁ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (τ₂ : ℝ) :
    IsMobileBfStep net b v α w₀ w₁ τ₂ ↔
      (∀ t, ‖w₁ t‖ ^ 2 ≤ net.pMaxUav) ∧
        (∀ t, mobileSlotRisPower net ⟨b, v, w₁, α⟩ t ≤ net.pMaxRis) ∧
        (∀ k, τ₂ ≤ mobileAvgRate net ⟨b, v, w₁, α⟩ k) ∧
        mobileMinRate net ⟨b, v, w₀, α⟩ ≤ τ₂ := Iff.rfl

/-- Block 3 update step (Algorithm 2 Step 5, line 877): separated UAV trajectory SCA update
solving `\eqref{prob_trajectory_1}` anchored at `(v₀, sl₀)`. -/
def IsMobileTrajStep (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₀ : MobileTrajSlacks net.K net.T)
    (v₁ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₁ : MobileTrajSlacks net.K net.T)
    (τ₃ : ℝ) : Prop :=
  IsMobileSeparated net v₁ ∧
    IsMobileTrajApproxFeasible net b w α v₀ sl₀ v₁ sl₁ τ₃ ∧
    mobileMinRate net ⟨b, v₀, w, α⟩ ≤ τ₃

@[simp, grind =]
theorem isMobileTrajStep_iff (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₀ : MobileTrajSlacks net.K net.T)
    (v₁ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₁ : MobileTrajSlacks net.K net.T)
    (τ₃ : ℝ) :
    IsMobileTrajStep net b w α v₀ sl₀ v₁ sl₁ τ₃ ↔
      IsMobileSeparated net v₁ ∧
        IsMobileTrajApproxFeasible net b w α v₀ sl₀ v₁ sl₁ τ₃ ∧
        mobileMinRate net ⟨b, v₀, w, α⟩ ≤ τ₃ := Iff.rfl

/-- Block 4 first sub-step (Algorithm 2 Step 6, line 879): passive RIS coefficient update solving
`\eqref{problem_phi}` while preserving active RIS coefficients `\psi₀`. -/
def IsMobilePassiveRisStep (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α₀ ψ₀ : Fin net.T → Fin net.N → ℂ)
    (φ₁ : Fin net.T → Fin net.N → ℂ) : Prop :=
  (∀ t n, n ∈ net.activeSet → φ₁ t n = 0) ∧
    (∀ t n, n ∉ net.activeSet → ‖φ₁ t n‖ ≤ 1) ∧
    (∀ t, mobileSlotRisPower net ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩ t ≤ net.pMaxRis) ∧
    mobileMinRate net ⟨b, v, w, α₀⟩ ≤
      mobileMinRate net ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩

/-- Block 4 second sub-step (Algorithm 2 Step 7, line 881): active RIS SCA update solving
`\eqref{problem_psi_1}` anchored at `(\psi₀, \vartheta₀)` for fixed passive `\phi₁`. -/
def IsMobileActiveRisStep (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (φ₁ ψ₀ : Fin net.T → Fin net.N → ℂ)
    (ϑ₀ : Fin net.T → Fin net.K → ℝ) (ψ₁ : Fin net.T → Fin net.N → ℂ)
    (ϑ₁ : Fin net.T → Fin net.K → ℝ) (τ₄ : ℝ) : Prop :=
  IsMobileActiveRisApproxFeasible net b v w φ₁ ψ₀ ϑ₀ τ₄ ψ₁ ϑ₁ ∧
    mobileMinRate net ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩ ≤ τ₄

/-- Combined Block 4 RIS update (Algorithm 2 Steps 6–8, lines 879–883): passive update
`\phi₀ ↦ \phi₁`, active SCA update `(\psi₀, \vartheta₀) ↦ (\psi₁, \vartheta₁)`, and hybrid
recombination `\alpha₁ = \phi₁ + \psi₁` (`\eqref{eq_sol_alpha}`). -/
def IsMobileRisStep (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α₀ φ₀ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ)
    (φ₁ ψ₁ : Fin net.T → Fin net.N → ℂ) (ϑ₁ : Fin net.T → Fin net.K → ℝ)
    (α₁ : Fin net.T → Fin net.N → ℂ) (τ₄ : ℝ) : Prop :=
  (∀ t n, n ∈ net.activeSet → φ₀ t n = 0) ∧
    (∀ t n, n ∉ net.activeSet → ψ₀ t n = 0) ∧
    (∀ t n, α₀ t n = φ₀ t n + ψ₀ t n) ∧
    IsMobilePassiveRisStep net b v w α₀ ψ₀ φ₁ ∧
    IsMobileActiveRisStep net b v w φ₁ ψ₀ ϑ₀ ψ₁ ϑ₁ τ₄ ∧
    (∀ t n, α₁ t n = φ₁ t n + ψ₁ t n)

@[simp, grind =]
theorem isMobileRisStep_iff (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α₀ φ₀ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ)
    (φ₁ ψ₁ : Fin net.T → Fin net.N → ℂ) (ϑ₁ : Fin net.T → Fin net.K → ℝ)
    (α₁ : Fin net.T → Fin net.N → ℂ) (τ₄ : ℝ) :
    IsMobileRisStep net b v w α₀ φ₀ ψ₀ ϑ₀ φ₁ ψ₁ ϑ₁ α₁ τ₄ ↔
      (∀ t n, n ∈ net.activeSet → φ₀ t n = 0) ∧
        (∀ t n, n ∉ net.activeSet → ψ₀ t n = 0) ∧
        (∀ t n, α₀ t n = φ₀ t n + ψ₀ t n) ∧
        IsMobilePassiveRisStep net b v w α₀ ψ₀ φ₁ ∧
        IsMobileActiveRisStep net b v w φ₁ ψ₀ ϑ₀ ψ₁ ϑ₁ τ₄ ∧
        (∀ t n, α₁ t n = φ₁ t n + ψ₁ t n) := Iff.rfl

theorem mobileSchedStep_self {net : MobileNetwork} {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.T → Fin net.N → ℂ}
    {b₀ : Fin net.T → Fin net.K → ℝ}
    (hRel : IsMobileRelaxedFeasible net ⟨b₀, v, w, α⟩) :
    IsMobileSchedStep net v w α b₀ b₀ (mobileMinRate net ⟨b₀, v, w, α⟩) :=
  ⟨⟨hRel.2.2.2.1, hRel.2.2.2.2.1, fun k ↦ mobileMinRate_le net ⟨b₀, v, w, α⟩ k⟩, le_rfl⟩

theorem mobileBfStep_self {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {v : Fin net.T → EuclideanSpace ℝ (Fin 3)} {α : Fin net.T → Fin net.N → ℂ}
    {w₀ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)}
    (hRel : IsMobileRelaxedFeasible net ⟨b, v, w₀, α⟩) :
    IsMobileBfStep net b v α w₀ w₀ (mobileMinRate net ⟨b, v, w₀, α⟩) :=
  ⟨hRel.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.2, fun k ↦ mobileMinRate_le net ⟨b, v, w₀, α⟩ k, le_rfl⟩

/-- Closed-form MRT beamforming and repaired slot power allocation satisfy `IsMobileBfStep`
whenever `b` schedules at most `schedUe t` per slot. -/
theorem mobileOptBeamformer_isBfStep {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {schedUe : Fin net.T → Fin net.K} {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {α : Fin net.T → Fin net.N → ℂ} {w₀ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b, v, w₀, α⟩)
    (hSlot : ∀ t k, k ≠ schedUe t → b t k = 0) :
    let w₁ := mobileOptBeamformer net schedUe v α
    IsMobileBfStep net b v α w₀ w₁ (mobileMinRate net ⟨b, v, w₁, α⟩) := by
  intro w₁
  have hWell' := hWell
  rw [isMobileWellPosed_iff] at hWell'
  rcases hWell' with ⟨hK, _, _, _, _, _, _, _, hpUav, _, _, hU, hR, _, _⟩
  have hbNonneg : ∀ t k, 0 ≤ b t k := fun t k ↦ (hRel.2.2.2.1 t k).1
  have hwUav : ∀ t, ‖w₀ t‖ ^ 2 ≤ net.pMaxUav := hRel.2.2.2.2.2.1
  have hwRis : ∀ t, mobileSlotRisPower net ⟨b, v, w₀, α⟩ t ≤ net.pMaxRis :=
    hRel.2.2.2.2.2.2.2.2
  have hSlotProp : ∀ t, ‖w₁ t‖ ^ 2 ≤ net.pMaxUav ∧
      mobileSlotRisPower net ⟨b, v, w₁, α⟩ t ≤ net.pMaxRis ∧
      mobileSlotRate net ⟨b, v, w₀, α⟩ t (schedUe t) ≤
        mobileSlotRate net ⟨b, v, w₁, α⟩ t (schedUe t) := fun t ↦ by
    have hmax := mrtBeamformer_optimalSlotPower_maximizes_rate net ⟨b, v, w₀, α⟩ hU hR hpUav t
      (schedUe t) (hwUav t) (hwRis t)
    dsimp only at hmax
    let bfTmp : Fin net.T → EuclideanSpace ℂ (Fin net.Nt) := fun s ↦
      if s = t then mrtBeamformer (optimalSlotPower net t (v t) (α t))
        (effectiveChannel
          (directChannel net.zeta0 net.eps0 (v t) (net.ueLoc (schedUe t)) (net.g0 t (schedUe t)))
          (uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t))
          (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc (schedUe t))
            (net.g2 (schedUe t)))
          (α t))
      else w₀ s
    have hbf : bfTmp t = w₁ t := by simp [bfTmp, w₁, mobileOptBeamformer]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hmax.1
      change ‖bfTmp t‖ ^ 2 ≤ net.pMaxUav at h1
      rwa [hbf] at h1
    · refine hmax.2.1.trans_eq' ?_
      rw [mobileSlotRisPower_def, mobileSlotRisPower_def]
      dsimp only; simp only [↓reduceIte, w₁, mobileOptBeamformer]
    · have h3 := hmax.2.2
      rw [mobileSlotRate_def, mobileSlotRate_def, mobileSlotSinr_def, mobileSlotSinr_def,
        mobileNoiseVar_def, mobileNoiseVar_def] at h3 ⊢
      dsimp only at h3 ⊢
      simpa only [↓reduceIte, w₁, mobileOptBeamformer] using h3
  have hAvg : ∀ k, mobileAvgRate net ⟨b, v, w₀, α⟩ k ≤ mobileAvgRate net ⟨b, v, w₁, α⟩ k := by
    intro k
    rw [mobileAvgRate_def, mobileAvgRate_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    dsimp only
    by_cases hk : k = schedUe t
    · subst hk; exact mul_le_mul_of_nonneg_left (hSlotProp t).2.2 (hbNonneg t _)
    · rw [hSlot t k hk, zero_mul, zero_mul]
  refine ⟨fun t ↦ (hSlotProp t).1, fun t ↦ (hSlotProp t).2.1,
    fun k ↦ mobileMinRate_le net ⟨b, v, w₁, α⟩ k, ?_⟩
  exact (mobileMinRate_ge_iff net ⟨b, v, w₁, α⟩ hK _).mpr
    fun k ↦ (mobileMinRate_le net ⟨b, v, w₀, α⟩ k).trans (hAvg k)

theorem mobileTrajStep_self {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.T → Fin net.N → ℂ}
    {v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b, v₀, w, α⟩) :
    let sl₀ := canonicalMobileTrajSlacks net v₀ w α
    IsMobileTrajStep net b w α v₀ sl₀ v₀ sl₀ (mobileMinRate net ⟨b, v₀, w, α⟩) := by
  have hWell' := hWell
  rw [isMobileWellPosed_iff] at hWell'
  rcases hWell' with ⟨_, _, _, _, hZeta, hEps0, hEps1, _, _, _, _, _, _, _, _⟩
  exact ⟨hRel.1, mobileTrajApprox_tight net b v₀ w α (mobileMinRate net ⟨b, v₀, w, α⟩)
    hZeta.le hEps0 hEps1 hRel.1 hRel.2.1 hRel.2.2.1 hRel.2.2.2.2.2.2.2.2
    (fun k ↦ mobileMinRate_le net ⟨b, v₀, w, α⟩ k), le_rfl⟩

/-- Closed-form passive RIS phase update (`\label{eq_opt_phase_passive}`, Step 6) satisfies
`IsMobilePassiveRisStep` whenever `b` schedules at most `schedUe t` per slot. -/
theorem mobileOptPassiveRis_isStep {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {schedUe : Fin net.T → Fin net.K} {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)}
    {α₀ φ₀ ψ₀ : Fin net.T → Fin net.N → ℂ}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b, v, w, α₀⟩)
    (hφ₀ : ∀ t n, n ∈ net.activeSet → φ₀ t n = 0)
    (hψ₀ : ∀ t n, n ∉ net.activeSet → ψ₀ t n = 0)
    (hα₀ : ∀ t n, α₀ t n = φ₀ t n + ψ₀ t n)
    (hSlot : ∀ t k, k ≠ schedUe t → b t k = 0) :
    IsMobilePassiveRisStep net b v w α₀ ψ₀ (mobileOptPassiveRis net schedUe v w ψ₀) := by
  have hWell' := hWell
  rw [isMobileWellPosed_iff] at hWell'
  rcases hWell' with ⟨hK, _, _, _, _, _, _, _, _, _, _, hU, hR, _, _⟩
  let φ₁ := mobileOptPassiveRis net schedUe v w ψ₀
  let dec₀ : MobileDecision net.K net.N net.Nt net.T := ⟨b, v, w, α₀⟩
  let dec₁ : MobileDecision net.K net.N net.Nt net.T := ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩
  have hPass₀ : ∀ t n, n ∉ net.activeSet → ‖dec₀.risCoeff t n‖ ≤ 1 := hRel.2.2.2.2.2.2.1
  have hPass₁ : ∀ t n, n ∉ net.activeSet → ‖φ₁ t n‖ ≤ 1 := fun t n hn ↦
    (mobileOptPassiveRis_norm net schedUe v w ψ₀ t n hn).le
  have hRisEq : ∀ t, mobileSlotRisPower net dec₁ t = mobileSlotRisPower net dec₀ t := fun t ↦ by
    rw [mobileSlotRisPower_def, mobileSlotRisPower_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h1 : φ₁ t n + ψ₀ t n = α₀ t n := by
      dsimp only [φ₁]
      rw [mobileOptPassiveRis_supp net schedUe v w ψ₀ t n hn, zero_add, hα₀ t n, hφ₀ t n hn,
        zero_add]
    change ‖φ₁ t n + ψ₀ t n‖ ^ 2 * _ = ‖α₀ t n‖ ^ 2 * _
    rw [h1]
  have hSlotRate : ∀ t, mobileSlotRate net dec₀ t (schedUe t) ≤
      mobileSlotRate net dec₁ t (schedUe t) := fun t ↦ by
    have hopt := optimalPassiveCoeff_maximizes_slotRate net dec₀ hU hR t (schedUe t) (hPass₀ t)
    dsimp only at hopt
    have hcoeff : ∀ n, (if n ∈ net.activeSet then dec₀.risCoeff t n else
        optimalPassiveCoeff (mobileDirectScalar net t (schedUe t) (v t) (w t) +
          ∑ m ∈ net.activeSet, dec₀.risCoeff t m *
            mobileCascadeVec net t (schedUe t) (v t) (w t) m)
          (mobileCascadeVec net t (schedUe t) (v t) (w t) n)) = dec₁.risCoeff t n := by
      intro n
      have hactZ : ∑ m ∈ net.activeSet, dec₀.risCoeff t m *
            mobileCascadeVec net t (schedUe t) (v t) (w t) m =
          ∑ m ∈ net.activeSet, ψ₀ t m * mobileCascadeVec net t (schedUe t) (v t) (w t) m :=
        Finset.sum_congr rfl fun m hm ↦ by
          change α₀ t m * _ = _; rw [hα₀ t m, hφ₀ t m hm, zero_add]
      by_cases hn : n ∈ net.activeSet
      · simp only [hn, ↓reduceIte]
        change α₀ t n = φ₁ t n + ψ₀ t n
        dsimp only [φ₁]
        rw [hα₀ t n, hφ₀ t n hn, mobileOptPassiveRis_supp net schedUe v w ψ₀ t n hn]
      · simp only [hn, ↓reduceIte]
        change optimalPassiveCoeff _ _ = φ₁ t n + ψ₀ t n
        rw [hψ₀ t n hn, add_zero, hactZ]; simp [φ₁, mobileOptPassiveRis, hn]
    let αopt : Fin net.T → Fin net.N → ℂ := fun s n ↦
      if s = t ∧ n ∉ net.activeSet then
        optimalPassiveCoeff (mobileDirectScalar net t (schedUe t) (v t) (w t) +
          ∑ m ∈ net.activeSet, dec₀.risCoeff t m *
            mobileCascadeVec net t (schedUe t) (v t) (w t) m)
          (mobileCascadeVec net t (schedUe t) (v t) (w t) n)
      else dec₀.risCoeff s n
    have heqDec : mobileSlotRate net dec₁ t (schedUe t) =
        mobileSlotRate net { dec₀ with risCoeff := αopt } t (schedUe t) := by
      rw [mobileSlotRate_def, mobileSlotRate_def, mobileSlotSinr_def, mobileSlotSinr_def,
        mobileNoiseVar_def, mobileNoiseVar_def]
      dsimp only
      have hvec : dec₁.risCoeff t = αopt t := by
        ext n; dsimp only [αopt]; rw [← hcoeff n]
        by_cases hn : n ∈ net.activeSet <;> simp [hn]
      rw [hvec]
    rw [heqDec]; exact hopt.2.2.2.2
  have hAvg : ∀ k, mobileAvgRate net dec₀ k ≤ mobileAvgRate net dec₁ k := fun k ↦ by
    rw [mobileAvgRate_def, mobileAvgRate_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    dsimp only [dec₀, dec₁]
    by_cases hk : k = schedUe t
    · subst hk; exact mul_le_mul_of_nonneg_left (hSlotRate t) (hRel.2.2.2.1 t _).1
    · rw [hSlot t k hk, zero_mul, zero_mul]
  exact ⟨fun t n hn ↦ mobileOptPassiveRis_supp net schedUe v w ψ₀ t n hn, hPass₁,
    fun t ↦ (hRisEq t).symm ▸ hRel.2.2.2.2.2.2.2.2 t,
    (mobileMinRate_ge_iff net dec₁ hK _).mpr fun k ↦ (mobileMinRate_le net dec₀ k).trans (hAvg k)⟩

theorem mobileActiveRisStep_self {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)}
    {φ₁ ψ₀ : Fin net.T → Fin net.N → ℂ}
    (hWell : IsMobileWellPosed net)
    (hφ₁Supp : ∀ t n, n ∈ net.activeSet → φ₁ t n = 0)
    (hψ₀Supp : ∀ t n, n ∉ net.activeSet → ψ₀ t n = 0)
    (hψ₀Act : ∀ t n, n ∈ net.activeSet → ‖ψ₀ t n‖ ≤ net.aMax)
    (hRis : ∀ t, mobileSlotRisPower net ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩ t ≤ net.pMaxRis) :
    let ϑ₀ := canonicalMobileActiveSlacks net ψ₀
    IsMobileActiveRisStep net b v w φ₁ ψ₀ ϑ₀ ψ₀ ϑ₀
      (mobileMinRate net ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩) := by
  have hWell' := hWell
  rw [isMobileWellPosed_iff] at hWell'
  rcases hWell' with ⟨_, _, _, _, hZeta, _, _, _, _, _, _, hU, hR, _, _⟩
  exact ⟨mobileActiveRisApprox_tight net b v w φ₁ ψ₀ _ hZeta.le hU hR hφ₁Supp hψ₀Supp hψ₀Act hRis
    (fun k ↦ mobileMinRate_le net ⟨b, v, w, fun s n ↦ φ₁ s n + ψ₀ s n⟩ k), le_rfl⟩

theorem mobileRisStep_self {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)}
    {α₀ φ₀ ψ₀ : Fin net.T → Fin net.N → ℂ}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b, v, w, α₀⟩)
    (hφ₀ : ∀ t n, n ∈ net.activeSet → φ₀ t n = 0)
    (hψ₀ : ∀ t n, n ∉ net.activeSet → ψ₀ t n = 0)
    (hα₀ : ∀ t n, α₀ t n = φ₀ t n + ψ₀ t n) :
    let ϑ₀ := canonicalMobileActiveSlacks net ψ₀
    IsMobileRisStep net b v w α₀ φ₀ ψ₀ ϑ₀ φ₀ ψ₀ ϑ₀ α₀
      (mobileMinRate net ⟨b, v, w, α₀⟩) := by
  have hEq : (fun s n ↦ φ₀ s n + ψ₀ s n) = α₀ := by ext s n; exact (hα₀ s n).symm
  have hPass₀ : ∀ t n, n ∉ net.activeSet → ‖φ₀ t n‖ ≤ 1 := fun t n hn ↦ by
    have h := hRel.2.2.2.2.2.2.1 t n hn
    dsimp only at h
    rwa [hα₀ t n, hψ₀ t n hn, add_zero] at h
  have hAct₀ : ∀ t n, n ∈ net.activeSet → ‖ψ₀ t n‖ ≤ net.aMax := fun t n hn ↦ by
    have h := hRel.2.2.2.2.2.2.2.1 t n hn
    dsimp only at h
    rwa [hα₀ t n, hφ₀ t n hn, zero_add] at h
  have hPassStep : IsMobilePassiveRisStep net b v w α₀ ψ₀ φ₀ :=
    ⟨hφ₀, hPass₀, fun t ↦ hEq ▸ hRel.2.2.2.2.2.2.2.2 t, hEq ▸ le_rfl⟩
  have hActStep := mobileActiveRisStep_self hWell hφ₀ hψ₀ hAct₀
    (fun t ↦ hEq ▸ hRel.2.2.2.2.2.2.2.2 t)
  rw [hEq] at hActStep
  exact ⟨hφ₀, hψ₀, hα₀, hPassStep, hActStep, hα₀⟩

theorem mobileSchedStep_ascent {net : MobileNetwork} {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.T → Fin net.N → ℂ}
    {b₀ b₁ : Fin net.T → Fin net.K → ℝ} {τ₁ : ℝ}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b₀, v, w, α⟩)
    (hStep : IsMobileSchedStep net v w α b₀ b₁ τ₁) :
    IsMobileRelaxedFeasible net ⟨b₁, v, w, α⟩ ∧
      mobileMinRate net ⟨b₀, v, w, α⟩ ≤ mobileMinRate net ⟨b₁, v, w, α⟩ := by
  refine ⟨⟨hRel.1, hRel.2.1, hRel.2.2.1, hStep.1.1, hStep.1.2.1, hRel.2.2.2.2.2.1,
    hRel.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.2⟩, ?_⟩
  exact hStep.2.trans ((mobileMinRate_ge_iff net ⟨b₁, v, w, α⟩ hWell.1 τ₁).mpr hStep.1.2.2)

theorem mobileBfStep_ascent {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {v : Fin net.T → EuclideanSpace ℝ (Fin 3)} {α : Fin net.T → Fin net.N → ℂ}
    {w₀ w₁ : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)} {τ₂ : ℝ}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b, v, w₀, α⟩)
    (hStep : IsMobileBfStep net b v α w₀ w₁ τ₂) :
    IsMobileRelaxedFeasible net ⟨b, v, w₁, α⟩ ∧
      mobileMinRate net ⟨b, v, w₀, α⟩ ≤ mobileMinRate net ⟨b, v, w₁, α⟩ := by
  refine ⟨⟨hRel.1, hRel.2.1, hRel.2.2.1, hRel.2.2.2.1, hRel.2.2.2.2.1, hStep.1,
    hRel.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.1, hStep.2.1⟩, ?_⟩
  exact hStep.2.2.2.trans ((mobileMinRate_ge_iff net ⟨b, v, w₁, α⟩ hWell.1 τ₂).mpr hStep.2.2.1)

theorem mobileTrajStep_ascent {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.T → Fin net.N → ℂ}
    {v₀ v₁ : Fin net.T → EuclideanSpace ℝ (Fin 3)} {sl₁ : MobileTrajSlacks net.K net.T} {τ₃ : ℝ}
    (hWell : IsMobileWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hRel : IsMobileRelaxedFeasible net ⟨b, v₀, w, α⟩)
    (hStep : IsMobileTrajStep net b w α v₀ (canonicalMobileTrajSlacks net v₀ w α) v₁ sl₁ τ₃) :
    IsMobileRelaxedFeasible net ⟨b, v₁, w, α⟩ ∧
      mobileMinRate net ⟨b, v₀, w, α⟩ ≤ mobileMinRate net ⟨b, v₁, w, α⟩ := by
  have hWell' := hWell
  rw [isMobileWellPosed_iff] at hWell'
  rcases hWell' with ⟨hK, _, _, _, hZeta, hEps0Pos, hEps1Pos, _, _, _, _, hU, hR, _, _⟩
  have hTight := mobileTrajSlacks_tight net b v₀ w α (mobileMinRate net ⟨b, v₀, w, α⟩)
    hZeta.le hRel.1 hRel.2.1 hRel.2.2.1 hRel.2.2.2.2.2.2.2.2
    (fun k ↦ mobileMinRate_le net ⟨b, v₀, w, α⟩ k)
  obtain ⟨_, hRis, hRate⟩ := mobileTrajApprox_sound net b w α v₀
    (canonicalMobileTrajSlacks net v₀ w α) v₁ sl₁ τ₃ hZeta.le hEps0Pos hEps0 hEps1Pos hEps1 hU hR
    (fun t k ↦ (hRel.2.2.2.1 t k).1) hK hStep.1 hTight.2.2.2.1 hTight.2.2.2.2.1
    hTight.2.2.2.2.2.1 hTight.2.2.2.2.2.2.1 hTight.2.2.2.2.2.2.2.1 hStep.2.1
  refine ⟨⟨hStep.1, hStep.2.1.1, hStep.2.1.2.1, hRel.2.2.2.1, hRel.2.2.2.2.1,
    hRel.2.2.2.2.2.1, hRel.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.1, hRis⟩, ?_⟩
  exact hStep.2.2.trans ((mobileMinRate_ge_iff net ⟨b, v₁, w, α⟩ hK τ₃).mpr hRate)

theorem mobileRisStep_ascent {net : MobileNetwork} {b : Fin net.T → Fin net.K → ℝ}
    {v : Fin net.T → EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)}
    {α₀ φ₀ ψ₀ φ₁ ψ₁ α₁ : Fin net.T → Fin net.N → ℂ}
    {ϑ₁ : Fin net.T → Fin net.K → ℝ} {τ₄ : ℝ}
    (hWell : IsMobileWellPosed net) (hRel : IsMobileRelaxedFeasible net ⟨b, v, w, α₀⟩)
    (hStep : IsMobileRisStep net b v w α₀ φ₀ ψ₀
      (canonicalMobileActiveSlacks net ψ₀) φ₁ ψ₁ ϑ₁ α₁ τ₄) :
    IsMobileRelaxedFeasible net ⟨b, v, w, α₁⟩ ∧
      mobileMinRate net ⟨b, v, w, α₀⟩ ≤ mobileMinRate net ⟨b, v, w, α₁⟩ := by
  have hWell' := hWell
  rw [isMobileWellPosed_iff] at hWell'
  rcases hWell' with ⟨hK, _, _, _, hZeta, _, _, _, _, _, _, hU, hR, _, _⟩
  rcases hStep with ⟨_, _, _, hPassStep, hActStep, hα₁⟩
  have hαEq : α₁ = fun t n ↦ φ₁ t n + ψ₁ t n := by ext t n; exact hα₁ t n
  obtain ⟨hPass, hAct, hRis, hRate⟩ := mobileActiveRisApprox_sound net b v w φ₁ ψ₀
    (canonicalMobileActiveSlacks net ψ₀) τ₄ ψ₁ ϑ₁ hZeta.le hU hR
    (fun t k ↦ (hRel.2.2.2.1 t k).1) hPassStep.1 hPassStep.2.1
    (fun _ _ ↦ (canonicalMobileActiveSlacks_def _ _ _ _).ge) hActStep.1
  rw [← hαEq] at hPass hAct hRis hRate
  refine ⟨⟨hRel.1, hRel.2.1, hRel.2.2.1, hRel.2.2.2.1, hRel.2.2.2.2.1,
    hRel.2.2.2.2.2.1, hPass, hAct, hRis⟩, ?_⟩
  exact hPassStep.2.2.2.trans (hActStep.2.trans
    ((mobileMinRate_ge_iff net ⟨b, v, w, α₁⟩ hK τ₄).mpr hRate))

/-- One complete 4-block cyclic iteration `i ↦ i + 1` of Algorithm 2 (`\label{alg_opt_tra}`,
Steps 3–8): scheduling LP `\eqref{prob_scheduling}`, closed-form beamforming `\eqref{eq_w_sol}` +
`\eqref{eq_p_sol}`, trajectory SCA `\eqref{prob_trajectory_1}`, closed-form passive RIS
`\eqref{eq_opt_phase_passive}`, active RIS SCA `\eqref{problem_psi_1}`, and hybrid recombination
`\eqref{eq_sol_alpha}`. -/
def IsMobileAlgSweep (net : MobileNetwork) (it₀ it₁ : MobileIterate net)
    (τ₁ τ₂ τ₃ τ₄ : ℝ) : Prop :=
  IsMobileSchedStep net it₀.uavTraj it₀.beamformer it₀.risCoeff it₀.sched it₁.sched τ₁ ∧
    IsMobileBfStep net it₁.sched it₀.uavTraj it₀.risCoeff it₀.beamformer it₁.beamformer τ₂ ∧
    IsMobileTrajStep net it₁.sched it₁.beamformer it₀.risCoeff it₀.uavTraj
      (canonicalMobileTrajSlacks net it₀.uavTraj it₁.beamformer it₀.risCoeff)
      it₁.uavTraj it₁.trajSlacks τ₃ ∧
    IsMobileRisStep net it₁.sched it₁.uavTraj it₁.beamformer it₀.risCoeff it₀.passiveCoeff
      it₀.activeCoeff (canonicalMobileActiveSlacks net it₀.activeCoeff)
      it₁.passiveCoeff it₁.activeCoeff it₁.risDenSlack it₁.risCoeff τ₄

@[simp, grind =]
theorem isMobileAlgSweep_iff (net : MobileNetwork) (it₀ it₁ : MobileIterate net)
    (τ₁ τ₂ τ₃ τ₄ : ℝ) :
    IsMobileAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ τ₄ ↔
      IsMobileSchedStep net it₀.uavTraj it₀.beamformer it₀.risCoeff it₀.sched it₁.sched τ₁ ∧
        IsMobileBfStep net it₁.sched it₀.uavTraj it₀.risCoeff it₀.beamformer it₁.beamformer τ₂ ∧
        IsMobileTrajStep net it₁.sched it₁.beamformer it₀.risCoeff it₀.uavTraj
          (canonicalMobileTrajSlacks net it₀.uavTraj it₁.beamformer it₀.risCoeff)
          it₁.uavTraj it₁.trajSlacks τ₃ ∧
        IsMobileRisStep net it₁.sched it₁.uavTraj it₁.beamformer it₀.risCoeff it₀.passiveCoeff
          it₀.activeCoeff (canonicalMobileActiveSlacks net it₀.activeCoeff)
          it₁.passiveCoeff it₁.activeCoeff it₁.risDenSlack it₁.risCoeff τ₄ := Iff.rfl

/-- Per-iteration feasibility preservation and monotonic objective ascent for Algorithm 2
(`\label{alg_opt_tra}`, line 862) proved via `Optimization.bca_four_block_ascent`. -/
theorem mobileAlgSweep_ascent {net : MobileNetwork} {it₀ it₁ : MobileIterate net}
    {τ₁ τ₂ τ₃ τ₄ : ℝ} (hWell : IsMobileWellPosed net)
    (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hRel : IsMobileRelaxedFeasible net it₀.toDecision)
    (hSweep : IsMobileAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ τ₄) :
    IsMobileRelaxedFeasible net it₁.toDecision ∧
      mobileMinRate net it₀.toDecision ≤ mobileMinRate net it₁.toDecision ∧
      (∀ t n, n ∈ net.activeSet → it₁.passiveCoeff t n = 0) ∧
      (∀ t n, n ∉ net.activeSet → it₁.activeCoeff t n = 0) ∧
      (∀ t n, it₁.risCoeff t n = it₁.passiveCoeff t n + it₁.activeCoeff t n) := by
  let P : (Fin net.T → Fin net.K → ℝ) → (Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) →
      (Fin net.T → EuclideanSpace ℝ (Fin 3)) → (Fin net.T → Fin net.N → ℂ) → Prop :=
    fun b w v α ↦ IsMobileRelaxedFeasible net ⟨b, v, w, α⟩
  let obj : (Fin net.T → Fin net.K → ℝ) → (Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) →
      (Fin net.T → EuclideanSpace ℝ (Fin 3)) → (Fin net.T → Fin net.N → ℂ) → ℝ :=
    fun b w v α ↦ mobileMinRate net ⟨b, v, w, α⟩
  obtain ⟨hRel₁, hAscent⟩ := Optimization.bca_four_block_ascent P obj
    (b₀ := it₀.sched) (w₀ := it₀.beamformer) (v₀ := it₀.uavTraj) (α₀ := it₀.risCoeff)
    (b₁ := it₁.sched) (w₁ := it₁.beamformer) (v₁ := it₁.uavTraj) (α₁ := it₁.risCoeff)
    hRel
    (fun hb ↦ mobileSchedStep_ascent hWell hb hSweep.1)
    (fun hw ↦ mobileBfStep_ascent hWell hw hSweep.2.1)
    (fun hv ↦ mobileTrajStep_ascent hWell hEps0 hEps1 hv hSweep.2.2.1)
    (fun hα ↦ mobileRisStep_ascent hWell hα hSweep.2.2.2)
  exact ⟨hRel₁, hAscent, hSweep.2.2.2.2.2.2.1.1, hSweep.2.2.2.2.2.2.2.1.1.1,
    hSweep.2.2.2.2.2.2.2.2⟩

/-- Strict objective ascent across one iteration of Algorithm 2 (line 862) whenever at least one of
the four blocks strictly improves the objective, proved via
`Optimization.bca_four_block_strict_ascent`. -/
theorem mobileAlgSweep_strict_ascent {net : MobileNetwork} {it₀ it₁ : MobileIterate net}
    {τ₁ τ₂ τ₃ τ₄ : ℝ} (hWell : IsMobileWellPosed net)
    (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hRel : IsMobileRelaxedFeasible net it₀.toDecision)
    (hSweep : IsMobileAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ τ₄)
    (hStrict :
      mobileMinRate net ⟨it₀.sched, it₀.uavTraj, it₀.beamformer, it₀.risCoeff⟩ <
          mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₀.beamformer, it₀.risCoeff⟩ ∨
        mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₀.beamformer, it₀.risCoeff⟩ <
          mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₁.beamformer, it₀.risCoeff⟩ ∨
        mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₁.beamformer, it₀.risCoeff⟩ <
          mobileMinRate net ⟨it₁.sched, it₁.uavTraj, it₁.beamformer, it₀.risCoeff⟩ ∨
        mobileMinRate net ⟨it₁.sched, it₁.uavTraj, it₁.beamformer, it₀.risCoeff⟩ <
          mobileMinRate net ⟨it₁.sched, it₁.uavTraj, it₁.beamformer, it₁.risCoeff⟩) :
    IsMobileRelaxedFeasible net it₁.toDecision ∧
      mobileMinRate net it₀.toDecision < mobileMinRate net it₁.toDecision := by
  let P : (Fin net.T → Fin net.K → ℝ) → (Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) →
      (Fin net.T → EuclideanSpace ℝ (Fin 3)) → (Fin net.T → Fin net.N → ℂ) → Prop :=
    fun b w v α ↦ IsMobileRelaxedFeasible net ⟨b, v, w, α⟩
  let obj : (Fin net.T → Fin net.K → ℝ) → (Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) →
      (Fin net.T → EuclideanSpace ℝ (Fin 3)) → (Fin net.T → Fin net.N → ℂ) → ℝ :=
    fun b w v α ↦ mobileMinRate net ⟨b, v, w, α⟩
  exact Optimization.bca_four_block_strict_ascent P obj hRel
    (fun hb ↦ mobileSchedStep_ascent hWell hb hSweep.1)
    (fun hw ↦ mobileBfStep_ascent hWell hw hSweep.2.1)
    (fun hv ↦ mobileTrajStep_ascent hWell hEps0 hEps1 hv hSweep.2.2.1)
    (fun hα ↦ mobileRisStep_ascent hWell hα hSweep.2.2.2) hStrict

end BlockUpdates

/-! ### 3. Finite Upper Bound and Convergence of Algorithm 2 -/

section Convergence

/-- Uniform link distance lower bound `dMin` across all slots for a mobile UAV trajectory `traj`. -/
def IsMobileMinSeparated (net : MobileNetwork) (dMin : ℝ)
    (traj : Fin net.T → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t k, dMin ≤ ‖traj t - net.ueLoc k‖) ∧ (∀ t, dMin ≤ ‖traj t - net.risLoc‖) ∧
    (∀ k, dMin ≤ ‖net.risLoc - net.ueLoc k‖)

@[simp, grind =]
theorem isMobileMinSeparated_iff (net : MobileNetwork) (dMin : ℝ)
    (traj : Fin net.T → EuclideanSpace ℝ (Fin 3)) :
    IsMobileMinSeparated net dMin traj ↔
      (∀ t k, dMin ≤ ‖traj t - net.ueLoc k‖) ∧ (∀ t, dMin ≤ ‖traj t - net.risLoc‖) ∧
        (∀ k, dMin ≤ ‖net.risLoc - net.ueLoc k‖) := Iff.rfl

/-- Shannon--Hartley signal amplitude upper bound `B_k[t]` on `‖⟪h_k[t], w[t]⟫_ℂ‖` over all
relaxed-feasible mobile decisions with link separation `dMin`. -/
noncomputable def mobileSignalNormBound (net : MobileNetwork) (dMin : ℝ)
    (t : Fin net.T) (k : Fin net.K) : ℝ :=
  (∑ j : Fin net.Nt, (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps0 / 2) *
      ‖net.g0 t k j‖) * Real.sqrt net.pMaxUav) +
    ∑ n : Fin net.N, ∑ j : Fin net.Nt,
      (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) *
        max 1 net.aMax *
        (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) * ‖net.G1 t n j‖) *
        Real.sqrt net.pMaxUav

/-- Finite Shannon--Hartley upper bound on slot achievable rate `mobileSlotRate net dec t k`. -/
theorem mobileSlotRate_le_of_minSeparated {net : MobileNetwork}
    {dec : MobileDecision net.K net.N net.Nt net.T} {dMin : ℝ}
    (hWell : IsMobileWellPosed net) (hdMin : 0 < dMin)
    (hSepMin : IsMobileMinSeparated net dMin dec.uavTraj)
    (hRel : IsMobileRelaxedFeasible net dec) (t : Fin net.T) (k : Fin net.K) :
    mobileSlotRate net dec t k ≤
      Real.log (1 + mobileSignalNormBound net dMin t k ^ 2 / net.sigmaU2) := by
  rw [isMobileWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, _, hZeta, _, _, _, _, _, _, hU, hR, _, _⟩
  rw [isMobileRelaxedFeasible_iff] at hRel
  rcases hRel with ⟨_, _, _, _, _, hUav, hPass, hAct, _⟩
  rw [isMobileMinSeparated_iff] at hSepMin
  rcases hSepMin with ⟨hd0, hd1, hd2⟩
  have hBeamNorm : ∀ j, ‖dec.beamformer t j‖ ≤ Real.sqrt net.pMaxUav := fun j ↦
    (PiLp.norm_apply_le (dec.beamformer t) j).trans (Real.le_sqrt_of_sq_le (hUav t))
  have hRisNorm : ∀ n, ‖dec.risCoeff t n‖ ≤ max 1 net.aMax := fun n ↦ by
    by_cases hn : n ∈ net.activeSet
    · exact (hAct t n hn).trans (le_max_right _ _)
    · exact (hPass t n hn).trans (le_max_left _ _)
  have hZetaSqrt : 0 ≤ net.zeta0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hZeta.le _
  have hZetaHalf : net.zeta0 ^ (2⁻¹ : ℝ) = net.zeta0 ^ (1 / 2 : ℝ) := by norm_num
  have hDirBnd : ∀ j, ‖directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k)
      (net.g0 t k) j‖ ≤ net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps0 / 2) *
        ‖net.g0 t k j‖ := fun j ↦ by
    rw [directChannel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZeta.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show -(net.eps0 * 2⁻¹) = -net.eps0 / 2 by ring, hZetaHalf, mul_assoc]
    have hrpow : ‖dec.uavTraj t - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ dMin ^ (-net.eps0 / 2) :=
      Real.rpow_le_rpow_of_nonpos hdMin (hd0 t k) (by linarith)
    gcongr
  have hUavRisBnd : ∀ n j, ‖uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc
      (net.G1 t) n j‖ ≤ net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) *
        ‖net.G1 t n j‖ := fun n j ↦ by
    rw [uavRisChannel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZeta.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show -(net.eps1 * 2⁻¹) = -net.eps1 / 2 by ring, hZetaHalf, mul_assoc]
    have hrpow : ‖dec.uavTraj t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ dMin ^ (-net.eps1 / 2) :=
      Real.rpow_le_rpow_of_nonpos hdMin (hd1 t) (by linarith)
    gcongr
  have hRisUeBnd : ∀ n, ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k)
      (net.g2 k) n‖ ≤ net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) *
        ‖net.g2 k n‖ := fun n ↦ by
    rw [risUeChannel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZeta.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show -(net.eps2 * 2⁻¹) = -net.eps2 / 2 by ring, hZetaHalf, mul_assoc]
    have hrpow : ‖net.risLoc - net.ueLoc k‖ ^ (-net.eps2 / 2) ≤ dMin ^ (-net.eps2 / 2) :=
      Real.rpow_le_rpow_of_nonpos hdMin (hd2 k) (by linarith)
    gcongr
  let eff := effectiveChannel
    (directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k) (net.g0 t k))
    (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) (dec.risCoeff t)
  have hSigLe : ‖⟪eff, dec.beamformer t⟫_ℂ‖ ≤ mobileSignalNormBound net dMin t k := by
    dsimp only [eff]; rw [inner_effectiveChannel_eq_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hDirBnd j) (hBeamNorm j) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _)) (norm_nonneg _))
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have h1 : ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ *
          ‖dec.risCoeff t n‖ ≤
          (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) * max 1 net.aMax :=
        mul_le_mul (hRisUeBnd n) (hRisNorm n) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _)) (norm_nonneg _))
      have h2 : ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ *
          ‖dec.risCoeff t n‖ *
          ‖uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t) n j‖ ≤
          (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) *
            max 1 net.aMax *
            (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) * ‖net.G1 t n j‖) :=
        mul_le_mul h1 (hUavRisBnd n j) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _))
            (norm_nonneg _)) (le_max_of_le_left zero_le_one))
      exact mul_le_mul h2 (hBeamNorm j) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _))
          (norm_nonneg _)) (le_max_of_le_left zero_le_one))
          (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _)) (norm_nonneg _)))
  have hSigSq : ‖⟪eff, dec.beamformer t⟫_ℂ‖ ^ 2 ≤ mobileSignalNormBound net dMin t k ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hSigLe 2
  have hdenGe : net.sigmaU2 ≤ mobileNoiseVar net dec t k := by
    rw [mobileNoiseVar_def]
    linarith [mul_nonneg hR (Finset.sum_nonneg (s := net.activeSet) fun n _ ↦
      mul_nonneg (sq_nonneg ‖dec.risCoeff t n‖)
        (sq_nonneg ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖))]
  have hSinrLe : mobileSlotSinr net dec t k ≤
      mobileSignalNormBound net dMin t k ^ 2 / net.sigmaU2 := by
    rw [mobileSlotSinr_def]; exact div_le_div₀ (sq_nonneg _) hSigSq hU hdenGe
  rw [mobileSlotRate_def]
  have hPos1 : 0 < 1 + mobileSlotSinr net dec t k := by
    rw [mobileSlotSinr_def]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hU.trans_le hdenGe).le)
  exact Real.log_le_log hPos1 (by linarith)

/-- Finite Shannon--Hartley upper bound on the average rate `mobileAvgRate net dec k` over all
relaxed-feasible decisions with link separation `0 < dMin`. -/
theorem mobileAvgRate_le_of_minSeparated {net : MobileNetwork}
    {dec : MobileDecision net.K net.N net.Nt net.T} {dMin : ℝ}
    (hWell : IsMobileWellPosed net) (hdMin : 0 < dMin)
    (hSepMin : IsMobileMinSeparated net dMin dec.uavTraj)
    (hRel : IsMobileRelaxedFeasible net dec) (k : Fin net.K) :
    mobileAvgRate net dec k ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
      Real.log (1 + mobileSignalNormBound net dMin t k ^ 2 / net.sigmaU2) := by
  rw [mobileAvgRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hb0 : 0 ≤ dec.sched t k := (hRel.2.2.2.1 t k).1
  have hb1 : dec.sched t k ≤ 1 := (hRel.2.2.2.1 t k).2
  have hr := mobileSlotRate_le_of_minSeparated hWell hdMin hSepMin hRel t k
  have hrNonneg : 0 ≤ Real.log (1 + mobileSignalNormBound net dMin t k ^ 2 / net.sigmaU2) :=
    (mobileSlotRate_nonneg net dec hWell.2.2.2.2.2.2.2.2.2.2.2.1
      hWell.2.2.2.2.2.2.2.2.2.2.2.2.1 t k).trans hr
  calc dec.sched t k * mobileSlotRate net dec t k
      ≤ dec.sched t k * Real.log (1 + mobileSignalNormBound net dMin t k ^ 2 / net.sigmaU2) :=
        mul_le_mul_of_nonneg_left hr hb0
    _ ≤ 1 * Real.log (1 + mobileSignalNormBound net dMin t k ^ 2 / net.sigmaU2) :=
        mul_le_mul_of_nonneg_right hb1 hrNonneg
    _ = _ := one_mul _

/-- Finite Shannon--Hartley upper bound on `mobileMinRate net dec`. -/
theorem mobileMinRate_le_of_minSeparated {net : MobileNetwork}
    {dec : MobileDecision net.K net.N net.Nt net.T} {dMin : ℝ}
    (hWell : IsMobileWellPosed net) (hdMin : 0 < dMin)
    (hSepMin : IsMobileMinSeparated net dMin dec.uavTraj)
    (hRel : IsMobileRelaxedFeasible net dec) :
    mobileMinRate net dec ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
      Real.log (1 + mobileSignalNormBound net dMin t ⟨0, hWell.1⟩ ^ 2 / net.sigmaU2) :=
  (mobileMinRate_le net dec ⟨0, hWell.1⟩).trans
    (mobileAvgRate_le_of_minSeparated hWell hdMin hSepMin hRel ⟨0, hWell.1⟩)

/-- End-to-end convergence theorem for Algorithm 2 (`\label{alg_opt_tra}`, Section IV-E,
line 862): any sequence `seq : ℕ → MobileIterate net` generated by 4-block sweeps
`IsMobileAlgSweep` from a relaxed-feasible initial iterate `seq 0` with uniform link separation
`0 < dMin` satisfies:
1. every iterate `(seq i).toDecision` is relaxed-feasible for `(P_tra)`,
2. `i ↦ mobileMinRate net (seq i).toDecision` converges to its finite supremum, and
3. for every stopping tolerance `ε > 0`, there exists `N` such that
   `mobileMinRate net (seq (i + 1)).toDecision - mobileMinRate net (seq i).toDecision < ε` for all
   `i ≥ N`. -/
theorem mobileAlg_convergence {net : MobileNetwork} (seq : ℕ → MobileIterate net)
    (τ₁ τ₂ τ₃ τ₄ : ℕ → ℝ) {dMin : ℝ}
    (hWell : IsMobileWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hdMin : 0 < dMin) (hSepMin : ∀ i, IsMobileMinSeparated net dMin (seq i).uavTraj)
    (hRel₀ : IsMobileRelaxedFeasible net (seq 0).toDecision)
    (hSweep : ∀ i, IsMobileAlgSweep net (seq i) (seq (i + 1)) (τ₁ i) (τ₂ i) (τ₃ i) (τ₄ i)) :
    (∀ i, IsMobileRelaxedFeasible net (seq i).toDecision) ∧
      Filter.Tendsto (fun i ↦ mobileMinRate net (seq i).toDecision)
        Filter.atTop (nhds (⨆ i, mobileMinRate net (seq i).toDecision)) ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N,
        mobileMinRate net (seq (i + 1)).toDecision -
          mobileMinRate net (seq i).toDecision < ε := by
  let P : MobileIterate net → Prop := fun it ↦ IsMobileRelaxedFeasible net it.toDecision
  let obj : MobileIterate net → ℝ := fun it ↦ mobileMinRate net it.toDecision
  have hStep : ∀ i, P (seq i) → P (seq (i + 1)) ∧ obj (seq i) ≤ obj (seq (i + 1)) := by
    intro i hPi
    obtain ⟨hPi1, hObj, _, _, _⟩ := mobileAlgSweep_ascent hWell hEps0 hEps1 hPi (hSweep i)
    exact ⟨hPi1, hObj⟩
  have hFeasAll : ∀ i, P (seq i) :=
    (Optimization.bca_seq_feasible_and_monotone P obj seq hRel₀ hStep).1
  have hBdd : BddAbove (Set.range (fun i ↦ obj (seq i))) := by
    refine ⟨(net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
      Real.log (1 + mobileSignalNormBound net dMin t ⟨0, hWell.1⟩ ^ 2 / net.sigmaU2), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact mobileMinRate_le_of_minSeparated hWell hdMin (hSepMin i) (hFeasAll i)
  exact Optimization.bca_seq_tendsto_of_step P obj seq hRel₀ hStep hBdd

end Convergence

/-! ### 4. Non-Degenerate Multi-User Hybrid-RIS Algorithm 2 Witnesses -/

section Witnesses

private def alg2WitnessUav : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 20]
private def alg2WitnessRis : EuclideanSpace ℝ (Fin 3) := !₂[0, 10, 5]
private def alg2WitnessUe (k : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then !₂[-10, 0, 0] else !₂[10, 0, 0]
private noncomputable def alg2WitnessG0 (_ : Fin 2) (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single k 1
private def alg2WitnessG1 : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun n j ↦ if n.1 = j.1 then 1 else 0
private noncomputable def alg2WitnessG2 (k : Fin 2) : EuclideanSpace ℂ (Fin 4) :=
  EuclideanSpace.single ⟨k.1, by omega⟩ 1
private def alg2WitnessAlpha (n : Fin 4) : ℂ := if n.1 < 2 then 2 else 1
private def alg2WitnessSched (t k : Fin 2) : ℝ := if t.1 = k.1 then 1 else 0
private def alg2WitnessUavTraj (_ : Fin 2) : EuclideanSpace ℝ (Fin 3) := alg2WitnessUav
private noncomputable def alg2WitnessW (t : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single t 1
private def alg2WitnessRisFn (_ : Fin 2) (n : Fin 4) : ℂ := alg2WitnessAlpha n
private def alg2WitnessActive : Finset (Fin 4) := {0, 1}

private noncomputable abbrev alg2WitnessNet : MobileNetwork where
  K := 2; N := 4; Nt := 2; T := 2; activeSet := alg2WitnessActive; risLoc := alg2WitnessRis
  ueLoc := alg2WitnessUe; g0 := alg2WitnessG0; G1 := fun _ ↦ alg2WitnessG1
  g2 := alg2WitnessG2; zeta0 := 1; eps0 := 2; eps1 := 2; eps2 := 2
  pMaxUav := 4; pMaxRis := 25; aMax := 4; sigmaU2 := 1; sigmaR2 := 1; dMax := 1

private noncomputable abbrev alg2WitnessDec : MobileDecision 2 4 2 2 where
  sched := alg2WitnessSched; uavTraj := alg2WitnessUavTraj
  beamformer := alg2WitnessW; risCoeff := alg2WitnessRisFn

private def alg2WitnessPhi0 (_ : Fin 2) (n : Fin 4) : ℂ :=
  if n ∈ alg2WitnessActive then 0 else 1

private def alg2WitnessPsi0 (_ : Fin 2) (n : Fin 4) : ℂ :=
  if n ∈ alg2WitnessActive then 2 else 0

private noncomputable def alg2WitnessIt₀ : MobileIterate alg2WitnessNet where
  sched := alg2WitnessSched
  uavTraj := alg2WitnessUavTraj
  beamformer := alg2WitnessW
  passiveCoeff := alg2WitnessPhi0
  activeCoeff := alg2WitnessPsi0
  risCoeff := alg2WitnessRisFn
  trajSlacks := canonicalMobileTrajSlacks alg2WitnessNet alg2WitnessUavTraj
    alg2WitnessW alg2WitnessRisFn
  risDenSlack := canonicalMobileActiveSlacks alg2WitnessNet alg2WitnessPsi0

private lemma alg2Witness_minSep :
    IsMobileMinSeparated alg2WitnessNet 1 alg2WitnessUavTraj := by
  rw [isMobileMinSeparated_iff]
  refine ⟨fun _ k ↦ ?_, fun _ ↦ ?_, fun k ↦ ?_⟩
  · have hcomp := PiLp.norm_apply_le (alg2WitnessUav - alg2WitnessUe k) (2 : Fin 3)
    have hval : (alg2WitnessUav - alg2WitnessUe k) (2 : Fin 3) = 20 := by
      fin_cases k <;> rw [PiLp.sub_apply] <;> norm_num [alg2WitnessUav, alg2WitnessUe]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp
    simpa only [alg2WitnessUavTraj] using hcomp.trans' (by norm_num)
  · have hcomp := PiLp.norm_apply_le (alg2WitnessUav - alg2WitnessRis) (2 : Fin 3)
    have hval : (alg2WitnessUav - alg2WitnessRis) (2 : Fin 3) = 15 := by
      rw [PiLp.sub_apply]; norm_num [alg2WitnessUav, alg2WitnessRis]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp
    simpa only [alg2WitnessUavTraj] using hcomp.trans' (by norm_num)
  · have hcomp := PiLp.norm_apply_le (alg2WitnessRis - alg2WitnessUe k) (2 : Fin 3)
    have hval : (alg2WitnessRis - alg2WitnessUe k) (2 : Fin 3) = 5 := by
      fin_cases k <;> rw [PiLp.sub_apply] <;> norm_num [alg2WitnessRis, alg2WitnessUe]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp; linarith

private lemma alg2Witness_ris_ne_ue (k : Fin 2) : alg2WitnessRis ≠ alg2WitnessUe k :=
  sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le (alg2Witness_minSep.2.2 k)))

private lemma alg2Witness_ris_power_le (t : Fin 2) :
    mobileSlotRisPower alg2WitnessNet alg2WitnessDec t ≤ alg2WitnessNet.pMaxRis := by
  rw [mobileSlotRisPower_def]
  have hrpow : ‖alg2WitnessUav - alg2WitnessRis‖ ^ (-(2 * 2⁻¹ : ℝ)) ≤ 1 := by
    have hsep := alg2Witness_minSep.2.1 t
    simp only [alg2WitnessUavTraj] at hsep
    exact Real.rpow_le_one_of_one_le_of_nonpos hsep (by norm_num)
  have hterm : ∀ n ∈ ({0, 1} : Finset (Fin 4)), ‖alg2WitnessAlpha n‖ ^ 2 * ((1 : ℝ) +
      (∑ j : Fin 2, ‖uavRisChannel 1 2 alg2WitnessUav alg2WitnessRis alg2WitnessG1 n j‖ ^ 2) *
        ‖alg2WitnessW t‖ ^ 2) ≤ 12 := fun n hn ↦ by
    have hn2 : n.1 < 2 := by fin_cases n <;> simp at hn ⊢
    have hα : ‖alg2WitnessAlpha n‖ ^ 2 = 4 := by simp [alg2WitnessAlpha, hn2]; norm_num
    have hG : ∑ j : Fin 2, ‖alg2WitnessG1 n j‖ ^ 2 ≤ 1 := by
      fin_cases n <;> norm_num [alg2WitnessG1]
    have hH : ∑ j : Fin 2,
        ‖uavRisChannel 1 2 alg2WitnessUav alg2WitnessRis alg2WitnessG1 n j‖ ^ 2 ≤ 1 := by
      simp only [uavRisChannel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(1 : ℝ) ^ (2⁻¹ : ℝ)| = 1 := by norm_num
      have h2 : |‖alg2WitnessUav - alg2WitnessRis‖ ^ (-(2 * 2⁻¹ : ℝ))| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hrpow
      calc ∑ j : Fin 2, (|(1 : ℝ) ^ (2⁻¹ : ℝ)| *
            (|‖alg2WitnessUav - alg2WitnessRis‖ ^ (-(2 * 2⁻¹ : ℝ))| * ‖alg2WitnessG1 n j‖)) ^ 2
          ≤ ∑ j : Fin 2, (1 * (1 * ‖alg2WitnessG1 n j‖)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by rw [h1]; gcongr
        _ = ∑ j : Fin 2, ‖alg2WitnessG1 n j‖ ^ 2 := by simp
        _ ≤ 1 := hG
    have hw : ‖alg2WitnessW t‖ ^ 2 = 1 := by
      fin_cases t <;> norm_num [alg2WitnessW]
    rw [hα, hw]; nlinarith
  have hsum := Finset.sum_le_sum hterm
  change ∑ n ∈ alg2WitnessActive, ‖alg2WitnessAlpha n‖ ^ 2 * _ ≤ 25
  rw [alg2WitnessActive]
  simpa only [alg2WitnessUavTraj] using
    hsum.trans (by norm_num : (∑ _n ∈ ({0, 1} : Finset (Fin 4)), (12 : ℝ)) ≤ 25)

private lemma alg2Witness_inner_ne_zero (k : Fin 2) :
    ⟪effectiveChannel
      (directChannel 1 2 alg2WitnessUav (alg2WitnessUe k) (alg2WitnessG0 k k))
      (uavRisChannel 1 2 alg2WitnessUav alg2WitnessRis alg2WitnessG1)
      (risUeChannel 1 2 alg2WitnessRis (alg2WitnessUe k) (alg2WitnessG2 k))
      alg2WitnessAlpha, alg2WitnessW k⟫_ℂ ≠ 0 := by
  rw [inner_effectiveChannel_eq_sum]
  have hd0 : 0 < ‖alg2WitnessUav - alg2WitnessUe k‖ := by
    have h := alg2Witness_minSep.1 0 k; simp only [alg2WitnessUavTraj] at h
    exact zero_lt_one.trans_le h
  have hd1 : 0 < ‖alg2WitnessUav - alg2WitnessRis‖ := by
    have h := alg2Witness_minSep.2.1 0; simp only [alg2WitnessUavTraj] at h
    exact zero_lt_one.trans_le h
  have hd2 : 0 < ‖alg2WitnessRis - alg2WitnessUe k‖ :=
    zero_lt_one.trans_le (alg2Witness_minSep.2.2 k)
  have hval :
      (∑ j : Fin 2, (starRingEnd ℂ) (directChannel 1 2 alg2WitnessUav (alg2WitnessUe k)
            (alg2WitnessG0 k k) j) * alg2WitnessW k j +
        ∑ n : Fin 4, ∑ j : Fin 2, (starRingEnd ℂ) (risUeChannel 1 2 alg2WitnessRis
            (alg2WitnessUe k) (alg2WitnessG2 k) n) *
          alg2WitnessAlpha n * uavRisChannel 1 2 alg2WitnessUav alg2WitnessRis alg2WitnessG1 n j *
          alg2WitnessW k j) =
        ((‖alg2WitnessUav - alg2WitnessUe k‖ ^ (-2 * 2⁻¹ : ℝ) +
          2 * (‖alg2WitnessRis - alg2WitnessUe k‖ ^ (-2 * 2⁻¹ : ℝ) *
            ‖alg2WitnessUav - alg2WitnessRis‖ ^ (-2 * 2⁻¹ : ℝ)) : ℝ) : ℂ) := by
    fin_cases k <;>
      simp [Fin.sum_univ_four, alg2WitnessG0, alg2WitnessG1, alg2WitnessG2,
        alg2WitnessW, alg2WitnessAlpha] <;> ring
  rw [hval, Complex.ofReal_ne_zero]; positivity

/-- Non-vacuity witness for `mobileAlg_convergence`: exhibits a well-posed 2-UE, 2-antenna,
4-element hybrid active-passive mobile-UAV TDMA network (`activeSet = {0, 1}`, `T = 2`), a
binary-feasible initial schedule achieving `0 < mobileMinRate`, and a convergent 4-block Algorithm 2
iterate sequence preserving feasibility across all iterations. -/
theorem mobileAlg_convergence_witness :
    ∃ (net : MobileNetwork) (seq : ℕ → MobileIterate net) (τ : ℝ),
      IsMobileWellPosed net ∧ net.eps0 < 4 ∧ net.eps1 < 4 ∧ net.K = 2 ∧
      net.Nt = 2 ∧ net.N = 4 ∧ net.T = 2 ∧ net.activeSet.Nonempty ∧
      IsMobileFeasible net (seq 0).toDecision ∧
      0 < mobileMinRate net (seq 0).toDecision ∧
      (∀ i, IsMobileAlgSweep net (seq i) (seq (i + 1)) τ τ τ τ) ∧
      (∀ i, IsMobileRelaxedFeasible net (seq i).toDecision) ∧
      Filter.Tendsto (fun i ↦ mobileMinRate net (seq i).toDecision)
        Filter.atTop (nhds (⨆ i, mobileMinRate net (seq i).toDecision)) ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N,
        mobileMinRate net (seq (i + 1)).toDecision -
          mobileMinRate net (seq i).toDecision < ε := by
  have hWell : IsMobileWellPosed alg2WitnessNet :=
    ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      alg2Witness_ris_ne_ue⟩
  have hFeas : IsMobileFeasible alg2WitnessNet alg2WitnessDec := by
    refine ⟨⟨fun t k ↦ sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le
        (alg2Witness_minSep.1 t k))),
      fun t ↦ sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le (alg2Witness_minSep.2.1 t))),
      alg2Witness_ris_ne_ue⟩, fun _ ↦ rfl,
      fun _ ↦ by norm_num [alg2WitnessDec, alg2WitnessUavTraj],
      ?_, ?_, ?_, ?_, ?_, alg2Witness_ris_power_le⟩
    · intro t k; fin_cases t <;> fin_cases k <;> simp [alg2WitnessSched]
    · intro t
      fin_cases t <;>
        simp only [Fin.sum_univ_two, alg2WitnessSched, Fin.val_zero, Fin.val_one] <;> norm_num
    · intro t; fin_cases t <;> norm_num [alg2WitnessDec, alg2WitnessW]
    · intro _ n hn; fin_cases n <;> simp [alg2WitnessActive] at hn <;>
        norm_num [alg2WitnessDec, alg2WitnessRisFn, alg2WitnessAlpha]
    · intro _ n hn; fin_cases n <;> simp [alg2WitnessActive] at hn <;>
        norm_num [alg2WitnessDec, alg2WitnessRisFn, alg2WitnessAlpha]
  have hRel := mobileFeasible_implies_relaxed alg2WitnessNet alg2WitnessDec hFeas
  have hPos : 0 < mobileMinRate alg2WitnessNet alg2WitnessDec := by
    have hpos : ∀ k : Fin 2, 0 < mobileAvgRate alg2WitnessNet alg2WitnessDec k := fun k ↦ by
      have hslot : 0 < mobileSlotRate alg2WitnessNet alg2WitnessDec k k := by
        rw [mobileSlotRate_def]; refine Real.log_pos ?_
        rw [lt_add_iff_pos_right, mobileSlotSinr_def]
        refine div_pos ?_ ?_
        · rw [sq_pos_iff, norm_ne_zero_iff]
          exact alg2Witness_inner_ne_zero k
        · exact mobileNoiseVar_pos alg2WitnessNet alg2WitnessDec (by norm_num) zero_le_one k k
      rw [mobileAvgRate_def, Fin.sum_univ_two]
      have hT : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
      fin_cases k <;>
        simp only [alg2WitnessDec, alg2WitnessSched, Fin.val_zero, Fin.val_one, ↓reduceIte,
          zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add, one_mul] <;>
        exact mul_pos hT hslot
    rcases exists_eq_ciInf_of_finite (f := mobileAvgRate alg2WitnessNet alg2WitnessDec)
      with ⟨k, hk⟩
    rw [mobileMinRate_def, ← hk]; exact hpos k
  have hφ₀ : ∀ t n, n ∈ alg2WitnessNet.activeSet → alg2WitnessPhi0 t n = 0 := fun _ n hn ↦ by
    dsimp only [alg2WitnessPhi0]; simp only [hn, ↓reduceIte]
  have hψ₀ : ∀ t n, n ∉ alg2WitnessNet.activeSet → alg2WitnessPsi0 t n = 0 := fun _ n hn ↦ by
    dsimp only [alg2WitnessPsi0]; simp only [hn, ↓reduceIte]
  have hα₀ : ∀ t n, alg2WitnessDec.risCoeff t n =
      alg2WitnessPhi0 t n + alg2WitnessPsi0 t n := fun _ n ↦ by
    fin_cases n <;> simp [alg2WitnessRisFn, alg2WitnessAlpha,
      alg2WitnessPhi0, alg2WitnessPsi0, alg2WitnessActive]
  have hItDec : alg2WitnessIt₀.toDecision = alg2WitnessDec := rfl
  have hItSched : alg2WitnessIt₀.sched = alg2WitnessSched := rfl
  have hItTraj : alg2WitnessIt₀.uavTraj = alg2WitnessUavTraj := rfl
  have hItBf : alg2WitnessIt₀.beamformer = alg2WitnessW := rfl
  have hItPhi : alg2WitnessIt₀.passiveCoeff = alg2WitnessPhi0 := rfl
  have hItPsi : alg2WitnessIt₀.activeCoeff = alg2WitnessPsi0 := rfl
  have hItRis : alg2WitnessIt₀.risCoeff = alg2WitnessRisFn := rfl
  have hItSl : alg2WitnessIt₀.trajSlacks = canonicalMobileTrajSlacks alg2WitnessNet
      alg2WitnessUavTraj alg2WitnessW alg2WitnessRisFn := rfl
  have hItDen : alg2WitnessIt₀.risDenSlack =
      canonicalMobileActiveSlacks alg2WitnessNet alg2WitnessPsi0 := rfl
  let τ : ℝ := mobileMinRate alg2WitnessNet alg2WitnessDec
  have hSweep : ∀ i,
      IsMobileAlgSweep alg2WitnessNet ((fun _ ↦ alg2WitnessIt₀) i)
        ((fun _ ↦ alg2WitnessIt₀) (i + 1)) τ τ τ τ := by
    intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hItTraj, hItBf, hItRis, hItSched] using mobileSchedStep_self hRel
    · simpa only [hItSched, hItTraj, hItRis, hItBf] using mobileBfStep_self hRel
    · simpa only [hItSched, hItBf, hItRis, hItTraj, hItSl] using
        mobileTrajStep_self hWell hRel
    · simpa only [hItSched, hItTraj, hItBf, hItRis, hItPhi, hItPsi, hItDen] using
        mobileRisStep_self hWell hRel hφ₀ hψ₀ hα₀
  have hRelIt : IsMobileRelaxedFeasible alg2WitnessNet alg2WitnessIt₀.toDecision := hItDec ▸ hRel
  obtain ⟨hRelAll, hLim, hDiff⟩ := mobileAlg_convergence (fun _ ↦ alg2WitnessIt₀)
    (fun _ ↦ τ) (fun _ ↦ τ) (fun _ ↦ τ) (fun _ ↦ τ) hWell (by norm_num) (by norm_num)
    zero_lt_one (fun _ ↦ alg2Witness_minSep) hRelIt hSweep
  have hFeasIt : IsMobileFeasible alg2WitnessNet alg2WitnessIt₀.toDecision := by
    rw [hItDec]; exact hFeas
  have hPosIt : 0 < mobileMinRate alg2WitnessNet alg2WitnessIt₀.toDecision := by
    rw [hItDec]; exact hPos
  exact ⟨alg2WitnessNet, fun _ ↦ alg2WitnessIt₀, τ, hWell, by norm_num, by norm_num, rfl, rfl,
    rfl, rfl, ⟨0, Finset.mem_insert_self _ _⟩, hFeasIt, hPosIt, hSweep,
    hRelAll, hLim, hDiff⟩

private lemma euc3_norm_sq_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 1) : ‖x - y‖ = 1 := by
  have hsq : ‖x - y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith
  nlinarith [norm_nonneg (x - y)]

/-- Strict-ascent witness for `mobileAlgSweep_strict_ascent`: starting from `w₀ = 0` on a
well-posed mobile-UAV network, applying the closed-form MRT beamforming update
`mobileOptBeamformer` (and closed-form passive phase update `mobileOptPassiveRis`) produces a
valid 4-block Algorithm 2 sweep that strictly increases `mobileMinRate`. -/
theorem mobileAlg_strict_ascent_witness :
    ∃ (net : MobileNetwork) (it₀ it₁ : MobileIterate net) (τ₁ τ₂ τ₃ τ₄ : ℝ),
      IsMobileWellPosed net ∧ net.eps0 < 4 ∧ net.eps1 < 4 ∧
      IsMobileRelaxedFeasible net it₀.toDecision ∧
      IsMobileAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ τ₄ ∧
      IsMobileRelaxedFeasible net it₁.toDecision ∧
      mobileMinRate net it₀.toDecision < mobileMinRate net it₁.toDecision := by
  let net : MobileNetwork :=
    { K := 1, N := 1, Nt := 1, T := 1, activeSet := {0}, risLoc := !₂[0, 0, 2],
      ueLoc := fun _ ↦ !₂[0, 0, 0], g0 := fun _ _ ↦ EuclideanSpace.single 0 1,
      G1 := fun _ ↦ 1, g2 := fun _ ↦ EuclideanSpace.single 0 1,
      zeta0 := 1, eps0 := 2, eps1 := 2, eps2 := 2,
      pMaxUav := 1, pMaxRis := 2, aMax := 1, sigmaU2 := 1, sigmaR2 := 0, dMax := 1 }
  let v₀ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
  have hRisUe : ∀ k : Fin 1, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [net] at h2
  have hWell : IsMobileWellPosed net :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net],
      by norm_num [net], by norm_num [net], le_rfl, by norm_num [net], hRisUe⟩
  have hSep : IsMobileSeparated net v₀ :=
    ⟨fun _ _ h ↦ by
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v₀, net] at h2,
     fun _ h ↦ by
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v₀, net] at h2,
     hRisUe⟩
  let b₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let w₀ : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
  let φ₀ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 0
  let ψ₀ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 0
  let α₀ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 0
  let schedUe : Fin 1 → Fin 1 := fun _ ↦ 0
  let w₁ : Fin 1 → EuclideanSpace ℂ (Fin 1) := mobileOptBeamformer net schedUe v₀ α₀
  let it₀ : MobileIterate net :=
    { sched := b₀, uavTraj := v₀, beamformer := w₀, passiveCoeff := φ₀, activeCoeff := ψ₀,
      risCoeff := α₀, trajSlacks := canonicalMobileTrajSlacks net v₀ w₀ α₀,
      risDenSlack := canonicalMobileActiveSlacks net ψ₀ }
  let it₁ : MobileIterate net :=
    { sched := b₀, uavTraj := v₀, beamformer := w₁, passiveCoeff := φ₀, activeCoeff := ψ₀,
      risCoeff := α₀, trajSlacks := canonicalMobileTrajSlacks net v₀ w₁ α₀,
      risDenSlack := canonicalMobileActiveSlacks net ψ₀ }
  have hRel₀ : IsMobileRelaxedFeasible net it₀.toDecision :=
    ⟨hSep, fun _ ↦ rfl, fun t ↦ Fin.elim0 t,
      fun _ _ ↦ by dsimp only [it₀, MobileIterate.toDecision, b₀]; exact ⟨zero_le_one, le_rfl⟩,
      fun _ ↦ by norm_num [it₀, MobileIterate.toDecision, b₀, net],
      fun _ ↦ by norm_num [it₀, MobileIterate.toDecision, w₀, net],
      fun s n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ _ ↦ by norm_num [it₀, MobileIterate.toDecision, α₀, net],
      fun t ↦ by
        rw [mobileSlotRisPower_def]; simp only [it₀, MobileIterate.toDecision, α₀, net]; norm_num⟩
  have hMin₀ : mobileMinRate net ⟨b₀, v₀, w₀, α₀⟩ = 0 := by
    have h0 : mobileAvgRate net ⟨b₀, v₀, w₀, α₀⟩ 0 = 0 := by
      rw [mobileAvgRate_def, Fin.sum_univ_one]
      simp [b₀, w₀, net]
    refine le_antisymm ((mobileMinRate_le net ⟨b₀, v₀, w₀, α₀⟩ 0).trans_eq h0) ?_
    exact (mobileMinRate_ge_iff net ⟨b₀, v₀, w₀, α₀⟩ Nat.zero_lt_one 0).mpr
      fun k ↦ by fin_cases k; exact h0.ge
  have hSlot : ∀ t (k : Fin net.K), k ≠ schedUe t → b₀ t k = 0 := fun t k hne ↦ by
    fin_cases k; exact absurd rfl hne
  have hBfStep : IsMobileBfStep net b₀ v₀ α₀ w₀ w₁ (mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩) :=
    mobileOptBeamformer_isBfStep hWell hRel₀ hSlot
  have hRelMid : IsMobileRelaxedFeasible net ⟨b₀, v₀, w₁, α₀⟩ :=
    (mobileBfStep_ascent hWell hRel₀ hBfStep).1
  have hSweep : IsMobileAlgSweep net it₀ it₁ (mobileMinRate net ⟨b₀, v₀, w₀, α₀⟩)
      (mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩) (mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩)
      (mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩) :=
    ⟨mobileSchedStep_self hRel₀, hBfStep, mobileTrajStep_self hWell hRelMid,
      mobileRisStep_self hWell hRelMid (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        (fun _ _ ↦ by dsimp only [it₀, φ₀, ψ₀, α₀]; ring)⟩
  have hv0Ue : ‖v₀ 0 - net.ueLoc 0‖ = 1 := euc3_norm_sq_eq (by norm_num [v₀, net])
  have hDir0 : directChannel net.zeta0 net.eps0 (v₀ 0) (net.ueLoc 0) (net.g0 0 0) =
      EuclideanSpace.single 0 (1 : ℂ) := by
    ext j; fin_cases j; simp [directChannel_apply, net, hv0Ue]
  have hEff0 : effectiveChannel
      (directChannel net.zeta0 net.eps0 (v₀ 0) (net.ueLoc 0) (net.g0 0 0))
      (uavRisChannel net.zeta0 net.eps1 (v₀ 0) net.risLoc (net.G1 0))
      (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc 0) (net.g2 0)) (α₀ 0) =
      EuclideanSpace.single 0 (1 : ℂ) := by
    ext j; fin_cases j; simp [effectiveChannel_apply, hDir0, α₀, net]
  have hP0 : optimalSlotPower net 0 (v₀ 0) (α₀ 0) = 1 := by
    rw [optimalSlotPower_def]; simp [net, α₀]
  have hw₁0 : w₁ 0 = EuclideanSpace.single 0 (1 : ℂ) := by
    dsimp only [w₁, mobileOptBeamformer]
    rw [hP0, hEff0, mrtBeamformer_def]
    have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℂ) ≠ 0 := by
      intro h; have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) h; norm_num at h0
    simp only [hne, ↓reduceIte]; ext j; fin_cases j; simp
  have hMin₁ : mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩ = Real.log 2 := by
    have h1 : mobileAvgRate net ⟨b₀, v₀, w₁, α₀⟩ 0 = Real.log 2 := by
      rw [mobileAvgRate_def, Fin.sum_univ_one]
      have hrate : mobileSlotRate net ⟨b₀, v₀, w₁, α₀⟩ 0 0 = Real.log 2 := by
        rw [mobileSlotRate_def, mobileSlotSinr_def, mobileNoiseVar_def]
        change Real.log (1 + ‖⟪_, w₁ 0⟫_ℂ‖ ^ 2 / _) = Real.log 2
        rw [hEff0, hw₁0]
        simp [net, α₀]; norm_num
      change (net.T : ℝ)⁻¹ *
          (b₀ 0 0 * mobileSlotRate net ⟨b₀, v₀, w₁, α₀⟩ 0 0) = Real.log 2
      rw [hrate]; simp [b₀, net]
    refine le_antisymm ((mobileMinRate_le net ⟨b₀, v₀, w₁, α₀⟩ 0).trans_eq h1) ?_
    exact (mobileMinRate_ge_iff net ⟨b₀, v₀, w₁, α₀⟩ Nat.zero_lt_one (Real.log 2)).mpr
      fun k ↦ by fin_cases k; exact h1.ge
  have hStrict : mobileMinRate net ⟨it₀.sched, it₀.uavTraj, it₀.beamformer, it₀.risCoeff⟩ <
        mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₀.beamformer, it₀.risCoeff⟩ ∨
      mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₀.beamformer, it₀.risCoeff⟩ <
        mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₁.beamformer, it₀.risCoeff⟩ ∨
      mobileMinRate net ⟨it₁.sched, it₀.uavTraj, it₁.beamformer, it₀.risCoeff⟩ <
        mobileMinRate net ⟨it₁.sched, it₁.uavTraj, it₁.beamformer, it₀.risCoeff⟩ ∨
      mobileMinRate net ⟨it₁.sched, it₁.uavTraj, it₁.beamformer, it₀.risCoeff⟩ <
        mobileMinRate net ⟨it₁.sched, it₁.uavTraj, it₁.beamformer, it₁.risCoeff⟩ := by
    refine Or.inr (Or.inl ?_)
    change mobileMinRate net ⟨b₀, v₀, w₀, α₀⟩ < mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩
    rw [hMin₀, hMin₁]
    exact Real.log_pos one_lt_two
  obtain ⟨hRel₁, hLt⟩ := mobileAlgSweep_strict_ascent hWell (by norm_num [net])
    (by norm_num [net]) hRel₀ hSweep hStrict
  exact ⟨net, it₀, it₁, mobileMinRate net ⟨b₀, v₀, w₀, α₀⟩,
    mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩, mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩,
    mobileMinRate net ⟨b₀, v₀, w₁, α₀⟩, hWell, by norm_num [net], by norm_num [net],
    hRel₀, hSweep, hRel₁, hLt⟩

end Witnesses

end Papers.arxiv_2306_14008

end
