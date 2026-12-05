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
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.StaticBeamformingSubproblem
public import Papers.arxiv_2306_14008.StaticLocationConvexity
public import Papers.arxiv_2306_14008.StaticLocationSlacks
public import Papers.arxiv_2306_14008.StaticRisSubproblem
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall BCA--SCA Algorithm and Convergence for Static-UAV Max-Min Fairness `(P_loc)`

Formalization of Section III-D (`\label{sec_opt_loc_alg}`, Algorithm 1 `\label{alg_opt_loc}`,
lines 494–535 of `arXiv:2306.14008v1`) from Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen,
Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and Markku Juntti, *"Fairness Enhancement of UAV
Systems with Hybrid Active-Passive RIS"*:

1. **Algorithm 1 State and Initialization (`\label{alg_opt_loc}`, Step 1)**:
   `StaticIterate` bundling `(v^{(i)}, w^{(i)}, \alpha^{(i)}, \gamma^{(i)}, \mathcal{V}^{(i)},
   \vartheta^{(i)})`, projection `StaticIterate.toDecision`, and canonical equality initialization
   `initStaticIterate`.
2. **Cyclic SCA Subproblem Steps and Anchor Self-Feasibility (Steps 3–5)**:
   block update steps `IsStaticBfStep`, `IsStaticLocStep`, and `IsStaticRisStep`, together with
   anchor self-feasibility theorems `staticBfStep_self`, `staticLocStep_self`, and
   `staticRisStep_self`.
3. **Block Soundness, Sweep Ascent, and Strict Ascent (lines 523–534)**:
   per-block feasibility preservation and min-rate monotonicity (`staticBfStep_ascent`,
   `staticLocStep_ascent`, `staticRisStep_ascent`) and 3-block BCA sweep ascent and strict ascent
   (`IsStaticAlgSweep`, `staticAlgSweep_ascent`, `staticAlgSweep_strict_ascent`) via
   `Optimization.bca_three_block_ascent` and `Optimization.bca_three_block_strict_ascent`.
4. **Finite Shannon--Hartley Rate Bound and Algorithm 1 Convergence (line 534)**:
   uniform rate upper bound `staticRate_le_of_minSeparated` and `staticMinRate_le_of_minSeparated`
   under minimum link separation `IsStaticMinSeparated`, sequence convergence
   `staticAlg_convergence` (including `\tau^{(i+1)} - \tau^{(i)} < \varepsilon`) via
   `Optimization.bca_seq_tendsto_of_step`, and non-degenerate 2-UE, 2-antenna, 4-element
   hybrid RIS witnesses `staticAlg_convergence_witness`, `staticAlg_strict_ascent_witness`, and
   `staticAlg_step5_typo_counterexample`.

## Main declarations

- `Papers.arxiv_2306_14008.StaticIterate`, `Papers.arxiv_2306_14008.StaticIterate.toDecision`,
  `Papers.arxiv_2306_14008.initStaticIterate`.
- `Papers.arxiv_2306_14008.IsStaticBfStep`, `Papers.arxiv_2306_14008.IsStaticLocStep`,
  `Papers.arxiv_2306_14008.IsStaticRisStep`, `Papers.arxiv_2306_14008.IsStaticAlgSweep`.
- `Papers.arxiv_2306_14008.staticBfStep_self`, `Papers.arxiv_2306_14008.staticLocStep_self`,
  `Papers.arxiv_2306_14008.staticRisStep_self`.
- `Papers.arxiv_2306_14008.staticBfStep_ascent`,
  `Papers.arxiv_2306_14008.staticLocStep_ascent`,
  `Papers.arxiv_2306_14008.staticRisStep_ascent`,
  `Papers.arxiv_2306_14008.staticAlgSweep_ascent`,
  `Papers.arxiv_2306_14008.staticAlgSweep_strict_ascent`.
- `Papers.arxiv_2306_14008.IsStaticMinSeparated`,
  `Papers.arxiv_2306_14008.staticRate_le_of_minSeparated`,
  `Papers.arxiv_2306_14008.staticMinRate_le_of_minSeparated`,
  `Papers.arxiv_2306_14008.staticAlg_convergence`,
  `Papers.arxiv_2306_14008.staticAlg_convergence_witness`,
  `Papers.arxiv_2306_14008.staticAlg_strict_ascent_witness`,
  `Papers.arxiv_2306_14008.staticAlg_step5_typo_counterexample`.

## Source correspondence

Corresponds to Section III-D (`\label{sec_opt_loc_alg}`, Algorithm 1 `\label{alg_opt_loc}`,
lines 494–535) of `main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

See `README.md#formalization-notes` (Step 5 of Algorithm 1 on line 516 prints
`\gamma_k^{(i+1)} = \gamma_k^\star` instead of `\vartheta_k^{(i+1)} = \vartheta_k^\star`;
counterexample in `staticAlg_step5_typo_counterexample`).
-/

@[expose] public section

open Filter
open scoped ComplexConjugate InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2306_14008

/-! ### 1. Algorithm 1 State and Initialization -/

section StateAndInit

/-- Complete iterate state `(v^{(i)}, w^{(i)}, \alpha^{(i)}, \gamma^{(i)}, \mathcal{V}^{(i)},
\vartheta^{(i)})` maintained at iteration `i` of Algorithm 1. -/
@[ext]
structure StaticIterate (net : StaticNetwork) where
  /-- Current UAV 3D position `v^{(i)}`. -/
  uavLoc : EuclideanSpace ℝ (Fin 3)
  /-- Current UAV transmit beamforming vectors `w_k^{(i)}`. -/
  beamformer : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)
  /-- Current hybrid RIS reflection/amplification coefficients `\alpha_n^{(i)}`. -/
  risCoeff : Fin net.N → ℂ
  /-- Current SINR lower-bound slacks `\gamma_k^{(i)}` for `\eqref{subprob_BF_loc_1}`. -/
  sinrSlack : Fin net.K → ℝ
  /-- Current location slack bundle `\mathcal{V}^{(i)}` for `\eqref{subprob_loc_1}`. -/
  locSlacks : StaticLocSlacks net.K
  /-- Current RIS denominator slacks `\vartheta_k^{(i)}` for `\eqref{subprob_ris_loc_1}`. -/
  risDenSlack : Fin net.K → ℝ

/-- Forgetful projection from `StaticIterate net` to the primal decision `StaticDecision`. -/
def StaticIterate.toDecision {net : StaticNetwork} (it : StaticIterate net) :
    StaticDecision net.K net.N net.Nt where
  uavLoc := it.uavLoc
  beamformer := it.beamformer
  risCoeff := it.risCoeff

/-- Definitional equality for `StaticIterate.toDecision`. -/
theorem StaticIterate.toDecision_def {net : StaticNetwork} (it : StaticIterate net) :
    it.toDecision =
      { uavLoc := it.uavLoc, beamformer := it.beamformer, risCoeff := it.risCoeff } := rfl

/-- Step 1 initialization of Algorithm 1 (`\label{alg_opt_loc}`, line 508): given initial primal
variables `(v^{(0)}, w^{(0)}, \alpha^{(0)})`, sets `\gamma_k^{(0)}`, `\mathcal{V}^{(0)}`, and
`\vartheta_k^{(0)}` to equality in `\eqref{cons_min_rate_BF2}`, `\eqref{cons_v1bar}`, and
`\eqref{cons_min_rate_loc_2b}`. -/
noncomputable def initStaticIterate (net : StaticNetwork)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (α₀ : Fin net.N → ℂ) : StaticIterate net where
  uavLoc := v₀
  beamformer := w₀
  risCoeff := α₀
  sinrSlack := fun k ↦ staticSinr net ⟨v₀, w₀, α₀⟩ k
  locSlacks := canonicalStaticLocSlacks net w₀ α₀ v₀
  risDenSlack := canonicalStaticRisSlacks net v₀ w₀ α₀

/-- Definitional equality for `initStaticIterate`. -/
theorem initStaticIterate_def (net : StaticNetwork)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (α₀ : Fin net.N → ℂ) :
    initStaticIterate net v₀ w₀ α₀ =
      { uavLoc := v₀
        beamformer := w₀
        risCoeff := α₀
        sinrSlack := fun k ↦ staticSinr net ⟨v₀, w₀, α₀⟩ k
        locSlacks := canonicalStaticLocSlacks net w₀ α₀ v₀
        risDenSlack := canonicalStaticRisSlacks net v₀ w₀ α₀ } := rfl

/-- Projection of `initStaticIterate` recovers the primal initial decision `⟨v₀, w₀, α₀⟩`. -/
@[simp, grind =]
theorem initStaticIterate_toDecision (net : StaticNetwork)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (α₀ : Fin net.N → ℂ) :
    (initStaticIterate net v₀ w₀ α₀).toDecision = ⟨v₀, w₀, α₀⟩ := rfl

/-- Strict positivity of `staticMinRate` implies strict positivity of `staticSinr` for all UEs. -/
theorem staticSinr_pos_of_minRate_pos {net : StaticNetwork}
    (dec : StaticDecision net.K net.N net.Nt) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (hPos : 0 < staticMinRate net dec) (k : Fin net.K) :
    0 < staticSinr net dec k := by
  have hkRate : 0 < staticRate net dec k := hPos.trans_le (staticMinRate_le net dec k)
  rw [staticRate_def] at hkRate
  by_contra hle
  have hnonpos : staticSinr net dec k ≤ 0 := not_lt.mp hle
  have h1 : 0 < 1 + staticSinr net dec k := by
    rw [staticSinr_def]
    exact add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (staticNoiseVar_pos net dec hU hR k).le))
  have hlog : Real.log (1 + staticSinr net dec k) ≤ 0 :=
    Real.log_nonpos h1.le (by linarith)
  linarith

end StateAndInit

/-! ### 2. Block Update Predicates, Anchor Tightness, and Ascent -/

section BlockUpdates

/-- Block 1 update step (Algorithm 1 Step 3, line 512): `(w₁, \gamma₁, \tau₁)` is feasible for
the convex beamforming subproblem `\eqref{subprob_BF_loc_1}` anchored at `(w₀, \gamma₀)` and
achieves epigraph objective `\tau₁` at least `staticMinRate net ⟨v, w₀, \alpha⟩`. -/
def IsStaticBfStep (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3)) (α : Fin net.N → ℂ)
    (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (γ₀ : Fin net.K → ℝ)
    (w₁ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (γ₁ : Fin net.K → ℝ)
    (τ₁ : ℝ) : Prop :=
  IsStaticBfApproxFeasible net v α w₀ γ₀ τ₁ w₁ γ₁ ∧ staticMinRate net ⟨v, w₀, α⟩ ≤ τ₁

/-- Definitional equality for `IsStaticBfStep`. -/
theorem isStaticBfStep_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (γ₀ : Fin net.K → ℝ)
    (w₁ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (γ₁ : Fin net.K → ℝ) (τ₁ : ℝ) :
    IsStaticBfStep net v α w₀ γ₀ w₁ γ₁ τ₁ =
      (IsStaticBfApproxFeasible net v α w₀ γ₀ τ₁ w₁ γ₁ ∧
        staticMinRate net ⟨v, w₀, α⟩ ≤ τ₁) := rfl

/-- Unfolding characterization of `IsStaticBfStep`. -/
@[simp, grind =]
theorem isStaticBfStep_iff (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (γ₀ : Fin net.K → ℝ)
    (w₁ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (γ₁ : Fin net.K → ℝ) (τ₁ : ℝ) :
    IsStaticBfStep net v α w₀ γ₀ w₁ γ₁ τ₁ ↔
      IsStaticBfApproxFeasible net v α w₀ γ₀ τ₁ w₁ γ₁ ∧
        staticMinRate net ⟨v, w₀, α⟩ ≤ τ₁ := Iff.rfl

/-- Block 2 update step (Algorithm 1 Step 4, line 514): `(v₁, s₁, \tau₂)` is feasible for the
convex UAV location subproblem `\eqref{subprob_loc_1}` anchored at `(v₀, s₀)` and achieves epigraph
objective `\tau₂` at least the current minimum rate `staticMinRate net ⟨v₀, w, \alpha⟩`. -/
def IsStaticLocStep (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.N → ℂ) (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K)
    (v₁ : EuclideanSpace ℝ (Fin 3)) (s₁ : StaticLocSlacks net.K) (τ₂ : ℝ) : Prop :=
  IsStaticLocApproxFeasible net w α v₀ s₀ τ₂ v₁ s₁ ∧ staticMinRate net ⟨v₀, w, α⟩ ≤ τ₂

/-- Definitional equality for `IsStaticLocStep`. -/
theorem isStaticLocStep_def (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K)
    (v₁ : EuclideanSpace ℝ (Fin 3)) (s₁ : StaticLocSlacks net.K) (τ₂ : ℝ) :
    IsStaticLocStep net w α v₀ s₀ v₁ s₁ τ₂ =
      (IsStaticLocApproxFeasible net w α v₀ s₀ τ₂ v₁ s₁ ∧
        staticMinRate net ⟨v₀, w, α⟩ ≤ τ₂) := rfl

/-- Unfolding characterization of `IsStaticLocStep`. -/
@[simp, grind =]
theorem isStaticLocStep_iff (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K)
    (v₁ : EuclideanSpace ℝ (Fin 3)) (s₁ : StaticLocSlacks net.K) (τ₂ : ℝ) :
    IsStaticLocStep net w α v₀ s₀ v₁ s₁ τ₂ ↔
      IsStaticLocApproxFeasible net w α v₀ s₀ τ₂ v₁ s₁ ∧
        staticMinRate net ⟨v₀, w, α⟩ ≤ τ₂ := Iff.rfl

/-- Block 3 update step (Algorithm 1 Step 5, line 516): `(\alpha₁, \vartheta₁, \tau₃)` is feasible
for the convex RIS beamforming subproblem `\eqref{subprob_ris_loc_1}` anchored at
`(\alpha₀, \vartheta₀)` and achieves epigraph objective `\tau₃` at least
`staticMinRate net ⟨v, w, \alpha₀⟩`. -/
def IsStaticRisStep (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ) (ϑ₀ : Fin net.K → ℝ)
    (α₁ : Fin net.N → ℂ) (ϑ₁ : Fin net.K → ℝ) (τ₃ : ℝ) : Prop :=
  IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ₃ α₁ ϑ₁ ∧ staticMinRate net ⟨v, w, α₀⟩ ≤ τ₃

/-- Definitional equality for `IsStaticRisStep`. -/
theorem isStaticRisStep_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ) (ϑ₀ : Fin net.K → ℝ)
    (α₁ : Fin net.N → ℂ) (ϑ₁ : Fin net.K → ℝ) (τ₃ : ℝ) :
    IsStaticRisStep net v w α₀ ϑ₀ α₁ ϑ₁ τ₃ =
      (IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ₃ α₁ ϑ₁ ∧
        staticMinRate net ⟨v, w, α₀⟩ ≤ τ₃) := rfl

/-- Unfolding characterization of `IsStaticRisStep`. -/
@[simp, grind =]
theorem isStaticRisStep_iff (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ) (ϑ₀ : Fin net.K → ℝ)
    (α₁ : Fin net.N → ℂ) (ϑ₁ : Fin net.K → ℝ) (τ₃ : ℝ) :
    IsStaticRisStep net v w α₀ ϑ₀ α₁ ϑ₁ τ₃ ↔
      IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ₃ α₁ ϑ₁ ∧
        staticMinRate net ⟨v, w, α₀⟩ ≤ τ₃ := Iff.rfl

/-- Anchor existence for Block 1: whenever `(v, w₀, \alpha)` is feasible with strictly positive
minimum rate, `(w₀, staticSinr net ⟨v, w₀, \alpha⟩)` satisfies `IsStaticBfStep` at the current
minimum rate. -/
theorem staticBfStep_self {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {α : Fin net.N → ℂ} {w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)}
    (hWell : IsStaticWellPosed net) (hFeas : IsStaticFeasible net ⟨v, w₀, α⟩)
    (hPos : 0 < staticMinRate net ⟨v, w₀, α⟩) :
    let γ₀ : Fin net.K → ℝ := fun k ↦ staticSinr net ⟨v, w₀, α⟩ k
    IsStaticBfStep net v α w₀ γ₀ w₀ γ₀ (staticMinRate net ⟨v, w₀, α⟩) := by
  intro γ₀
  have hWell' := hWell
  rw [isStaticWellPosed_iff] at hWell'
  rcases hWell' with ⟨_, _, _, _, _, _, _, _, _, _, hU, hR, _⟩
  exact ⟨staticBfApprox_tight hFeas (fun _ ↦ rfl)
    (staticSinr_pos_of_minRate_pos ⟨v, w₀, α⟩ hU hR hPos)
    (fun k ↦ staticMinRate_le net ⟨v, w₀, α⟩ k), le_rfl⟩

/-- Anchor existence for Block 2: for any feasible `(v₀, w, \alpha)`, the canonical location slack
bundle `canonicalStaticLocSlacks net w \alpha v₀` satisfies `IsStaticLocStep` at the current
minimum rate. -/
theorem staticLocStep_self {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hWell : IsStaticWellPosed net) (hFeas : IsStaticFeasible net ⟨v₀, w, α⟩) :
    let s₀ := canonicalStaticLocSlacks net w α v₀
    IsStaticLocStep net w α v₀ s₀ v₀ s₀ (staticMinRate net ⟨v₀, w, α⟩) := by
  intro s₀
  exact ⟨staticLocApprox_tight hWell
    (staticLocSlacks_tight hWell hFeas (fun k ↦ staticMinRate_le net ⟨v₀, w, α⟩ k)), le_rfl⟩

/-- Anchor existence for Block 3: for any feasible `(v, w, \alpha₀)`, the canonical RIS denominator
slack `canonicalStaticRisSlacks net v w \alpha₀` satisfies `IsStaticRisStep` at the current
minimum rate. -/
theorem staticRisStep_self {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α₀ : Fin net.N → ℂ}
    (hWell : IsStaticWellPosed net) (hFeas : IsStaticFeasible net ⟨v, w, α₀⟩) :
    let ϑ₀ := canonicalStaticRisSlacks net v w α₀
    IsStaticRisStep net v w α₀ ϑ₀ α₀ ϑ₀ (staticMinRate net ⟨v, w, α₀⟩) := by
  intro ϑ₀
  exact ⟨staticRisApprox_tight hWell hFeas (fun k ↦ staticMinRate_le net ⟨v, w, α₀⟩ k), le_rfl⟩

/-- Block 1 soundness and objective ascent: a feasible `IsStaticBfStep` preserves `IsStaticFeasible`
and guarantees `staticMinRate net ⟨v, w₀, \alpha⟩ \le staticMinRate net ⟨v, w₁, \alpha⟩`. -/
theorem staticBfStep_ascent {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {α : Fin net.N → ℂ} {w₀ w₁ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)}
    {γ₀ γ₁ : Fin net.K → ℝ} {τ₁ : ℝ}
    (hWell : IsStaticWellPosed net) (hγ₀ : ∀ k, 0 < γ₀ k)
    (hFeas : IsStaticFeasible net ⟨v, w₀, α⟩)
    (hStep : IsStaticBfStep net v α w₀ γ₀ w₁ γ₁ τ₁) :
    IsStaticFeasible net ⟨v, w₁, α⟩ ∧
      staticMinRate net ⟨v, w₀, α⟩ ≤ staticMinRate net ⟨v, w₁, α⟩ := by
  have hK : 0 < net.K := hWell.1
  obtain ⟨hFeas₁, hRate₁⟩ := staticBfApprox_sound hWell hFeas hγ₀ hStep.1
  exact ⟨hFeas₁, hStep.2.trans ((staticMinRate_ge_iff net ⟨v, w₁, α⟩ hK τ₁).mpr hRate₁)⟩

/-- Block 2 soundness and objective ascent (for `0 < \varepsilon_0 < 4` and
`0 < \varepsilon_1 < 4`): a feasible `IsStaticLocStep` anchored at
`(v₀, canonicalStaticLocSlacks net w \alpha v₀)` preserves `IsStaticFeasible` and guarantees
`staticMinRate` ascent. -/
theorem staticLocStep_ascent {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {v₀ v₁ : EuclideanSpace ℝ (Fin 3)} {s₁ : StaticLocSlacks net.K} {τ₂ : ℝ}
    (hWell : IsStaticWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hFeas : IsStaticFeasible net ⟨v₀, w, α⟩)
    (hStep : IsStaticLocStep net w α v₀ (canonicalStaticLocSlacks net w α v₀) v₁ s₁ τ₂) :
    IsStaticFeasible net ⟨v₁, w, α⟩ ∧
      staticMinRate net ⟨v₀, w, α⟩ ≤ staticMinRate net ⟨v₁, w, α⟩ := by
  have hK : 0 < net.K := hWell.1
  have hAnchor : IsStaticLocSlackFeasible net w α (staticMinRate net ⟨v₀, w, α⟩) v₀
      (canonicalStaticLocSlacks net w α v₀) :=
    staticLocSlacks_tight hWell hFeas (fun k ↦ staticMinRate_le net ⟨v₀, w, α⟩ k)
  obtain ⟨_, hUav, hPass, hAct, _⟩ := hFeas
  obtain ⟨hFeas₁, hRate₁⟩ :=
    staticLocApprox_sound hWell hEps0 hEps1 hUav hPass hAct hAnchor hStep.1
  exact ⟨hFeas₁, hStep.2.trans ((staticMinRate_ge_iff net ⟨v₁, w, α⟩ hK τ₂).mpr hRate₁)⟩

/-- Block 3 soundness and objective ascent: a feasible `IsStaticRisStep` anchored at
`(\alpha₀, canonicalStaticRisSlacks net v w \alpha₀)` preserves `IsStaticFeasible` and guarantees
`staticMinRate net ⟨v, w, \alpha₀⟩ \le staticMinRate net ⟨v, w, \alpha₁⟩`. -/
theorem staticRisStep_ascent {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α₀ α₁ : Fin net.N → ℂ}
    {ϑ₁ : Fin net.K → ℝ} {τ₃ : ℝ}
    (hWell : IsStaticWellPosed net) (hFeas : IsStaticFeasible net ⟨v, w, α₀⟩)
    (hStep : IsStaticRisStep net v w α₀ (canonicalStaticRisSlacks net v w α₀) α₁ ϑ₁ τ₃) :
    IsStaticFeasible net ⟨v, w, α₁⟩ ∧
      staticMinRate net ⟨v, w, α₀⟩ ≤ staticMinRate net ⟨v, w, α₁⟩ := by
  have hK : 0 < net.K := hWell.1
  obtain ⟨hSep, hUav, _, _, _⟩ := hFeas
  obtain ⟨hFeas₁, hRate₁⟩ :=
    staticRisApprox_sound hWell hSep hUav (fun _ ↦ le_rfl) hStep.1
  exact ⟨hFeas₁, hStep.2.trans ((staticMinRate_ge_iff net ⟨v, w, α₁⟩ hK τ₃).mpr hRate₁)⟩

/-- One complete 3-block cyclic iteration `i \to i + 1` of Algorithm 1 (`\label{alg_opt_loc}`,
Steps 3–5): sequential updates of UAV transmit beamformers `(w, \gamma)`, UAV location
`(v, \mathcal{V})`, and hybrid RIS coefficients `(\alpha, \vartheta)`. -/
def IsStaticAlgSweep (net : StaticNetwork) (it₀ it₁ : StaticIterate net)
    (τ₁ τ₂ τ₃ : ℝ) : Prop :=
  IsStaticBfStep net it₀.uavLoc it₀.risCoeff it₀.beamformer it₀.sinrSlack
      it₁.beamformer it₁.sinrSlack τ₁ ∧
    IsStaticLocStep net it₁.beamformer it₀.risCoeff it₀.uavLoc
      (canonicalStaticLocSlacks net it₁.beamformer it₀.risCoeff it₀.uavLoc)
      it₁.uavLoc it₁.locSlacks τ₂ ∧
    IsStaticRisStep net it₁.uavLoc it₁.beamformer it₀.risCoeff
      (canonicalStaticRisSlacks net it₁.uavLoc it₁.beamformer it₀.risCoeff)
      it₁.risCoeff it₁.risDenSlack τ₃

/-- Definitional equality for `IsStaticAlgSweep`. -/
theorem isStaticAlgSweep_def (net : StaticNetwork) (it₀ it₁ : StaticIterate net)
    (τ₁ τ₂ τ₃ : ℝ) :
    IsStaticAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ =
      (IsStaticBfStep net it₀.uavLoc it₀.risCoeff it₀.beamformer it₀.sinrSlack
          it₁.beamformer it₁.sinrSlack τ₁ ∧
        IsStaticLocStep net it₁.beamformer it₀.risCoeff it₀.uavLoc
          (canonicalStaticLocSlacks net it₁.beamformer it₀.risCoeff it₀.uavLoc)
          it₁.uavLoc it₁.locSlacks τ₂ ∧
        IsStaticRisStep net it₁.uavLoc it₁.beamformer it₀.risCoeff
          (canonicalStaticRisSlacks net it₁.uavLoc it₁.beamformer it₀.risCoeff)
          it₁.risCoeff it₁.risDenSlack τ₃) := rfl

/-- Unfolding characterization of `IsStaticAlgSweep`. -/
@[simp, grind =]
theorem isStaticAlgSweep_iff (net : StaticNetwork) (it₀ it₁ : StaticIterate net)
    (τ₁ τ₂ τ₃ : ℝ) :
    IsStaticAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ ↔
      IsStaticBfStep net it₀.uavLoc it₀.risCoeff it₀.beamformer it₀.sinrSlack
          it₁.beamformer it₁.sinrSlack τ₁ ∧
        IsStaticLocStep net it₁.beamformer it₀.risCoeff it₀.uavLoc
          (canonicalStaticLocSlacks net it₁.beamformer it₀.risCoeff it₀.uavLoc)
          it₁.uavLoc it₁.locSlacks τ₂ ∧
        IsStaticRisStep net it₁.uavLoc it₁.beamformer it₀.risCoeff
          (canonicalStaticRisSlacks net it₁.uavLoc it₁.beamformer it₀.risCoeff)
          it₁.risCoeff it₁.risDenSlack τ₃ := Iff.rfl

/-- Per-iteration feasibility preservation and monotonic objective ascent for Algorithm 1
(`\label{alg_opt_loc}`, line 534) proved via `Optimization.bca_three_block_ascent`. -/
theorem staticAlgSweep_ascent {net : StaticNetwork} {it₀ it₁ : StaticIterate net} {τ₁ τ₂ τ₃ : ℝ}
    (hWell : IsStaticWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hFeas : IsStaticFeasible net it₀.toDecision) (hγ₀ : ∀ k, 0 < it₀.sinrSlack k)
    (hSweep : IsStaticAlgSweep net it₀ it₁ τ₁ τ₂ τ₃) :
    IsStaticFeasible net it₁.toDecision ∧
      staticMinRate net it₀.toDecision ≤ staticMinRate net it₁.toDecision ∧
      (∀ k, 0 < it₁.sinrSlack k) := by
  let P : (Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) → EuclideanSpace ℝ (Fin 3) →
      (Fin net.N → ℂ) → Prop := fun w v α ↦ IsStaticFeasible net ⟨v, w, α⟩
  let obj : (Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) → EuclideanSpace ℝ (Fin 3) →
      (Fin net.N → ℂ) → ℝ := fun w v α ↦ staticMinRate net ⟨v, w, α⟩
  obtain ⟨hFeas₁, hAscent⟩ := Optimization.bca_three_block_ascent P obj
    (x₀ := it₀.beamformer) (y₀ := it₀.uavLoc) (z₀ := it₀.risCoeff)
    (x₁ := it₁.beamformer) (y₁ := it₁.uavLoc) (z₁ := it₁.risCoeff)
    hFeas
    (fun hw ↦ staticBfStep_ascent hWell hγ₀ hw hSweep.1)
    (fun hv ↦ staticLocStep_ascent hWell hEps0 hEps1 hv hSweep.2.1)
    (fun hα ↦ staticRisStep_ascent hWell hα hSweep.2.2)
  exact ⟨hFeas₁, hAscent, fun k ↦ (hSweep.1.1.1 k).1⟩

/-- Strict objective ascent across one iteration of Algorithm 1 (Section III-D, lines 528–534)
whenever at least one of the three convex SCA subproblems strictly improves its objective value,
proved via `Optimization.bca_three_block_strict_ascent`. -/
theorem staticAlgSweep_strict_ascent {net : StaticNetwork} {it₀ it₁ : StaticIterate net}
    {τ₁ τ₂ τ₃ : ℝ}
    (hWell : IsStaticWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hFeas : IsStaticFeasible net it₀.toDecision) (hγ₀ : ∀ k, 0 < it₀.sinrSlack k)
    (hSweep : IsStaticAlgSweep net it₀ it₁ τ₁ τ₂ τ₃)
    (hStrict : staticMinRate net ⟨it₀.uavLoc, it₀.beamformer, it₀.risCoeff⟩ < τ₁ ∨
      staticMinRate net ⟨it₀.uavLoc, it₁.beamformer, it₀.risCoeff⟩ < τ₂ ∨
      staticMinRate net ⟨it₁.uavLoc, it₁.beamformer, it₀.risCoeff⟩ < τ₃) :
    IsStaticFeasible net it₁.toDecision ∧
      staticMinRate net it₀.toDecision < staticMinRate net it₁.toDecision := by
  have hK : 0 < net.K := hWell.1
  let P : (Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) → EuclideanSpace ℝ (Fin 3) →
      (Fin net.N → ℂ) → Prop := fun w v α ↦ IsStaticFeasible net ⟨v, w, α⟩
  let obj : (Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) → EuclideanSpace ℝ (Fin 3) →
      (Fin net.N → ℂ) → ℝ := fun w v α ↦ staticMinRate net ⟨v, w, α⟩
  have hStrictObj : obj it₀.beamformer it₀.uavLoc it₀.risCoeff <
        obj it₁.beamformer it₀.uavLoc it₀.risCoeff ∨
      obj it₁.beamformer it₀.uavLoc it₀.risCoeff <
        obj it₁.beamformer it₁.uavLoc it₀.risCoeff ∨
      obj it₁.beamformer it₁.uavLoc it₀.risCoeff <
        obj it₁.beamformer it₁.uavLoc it₁.risCoeff := by
    rcases hStrict with h1 | h2 | h3
    · exact Or.inl (h1.trans_le ((staticMinRate_ge_iff net
        ⟨it₀.uavLoc, it₁.beamformer, it₀.risCoeff⟩ hK τ₁).mpr
        (staticBfApprox_sound hWell hFeas hγ₀ hSweep.1.1).2))
    · have hw1 := (staticBfStep_ascent hWell hγ₀ hFeas hSweep.1).1
      have hAnchor := staticLocSlacks_tight hWell hw1
        (fun k ↦ staticMinRate_le net ⟨it₀.uavLoc, it₁.beamformer, it₀.risCoeff⟩ k)
      obtain ⟨_, hUav, hPass, hAct, _⟩ := hw1
      exact Or.inr (Or.inl (h2.trans_le ((staticMinRate_ge_iff net
        ⟨it₁.uavLoc, it₁.beamformer, it₀.risCoeff⟩ hK τ₂).mpr
        (staticLocApprox_sound hWell hEps0 hEps1 hUav hPass hAct hAnchor hSweep.2.1.1).2)))
    · have hw1 := (staticBfStep_ascent hWell hγ₀ hFeas hSweep.1).1
      have hv1 := (staticLocStep_ascent hWell hEps0 hEps1 hw1 hSweep.2.1).1
      obtain ⟨hSep, hUav, _, _, _⟩ := hv1
      exact Or.inr (Or.inr (h3.trans_le ((staticMinRate_ge_iff net
        ⟨it₁.uavLoc, it₁.beamformer, it₁.risCoeff⟩ hK τ₃).mpr
        (staticRisApprox_sound hWell hSep hUav (fun _ ↦ le_rfl) hSweep.2.2.1).2)))
  exact Optimization.bca_three_block_strict_ascent P obj hFeas
    (fun hw ↦ staticBfStep_ascent hWell hγ₀ hw hSweep.1)
    (fun hv ↦ staticLocStep_ascent hWell hEps0 hEps1 hv hSweep.2.1)
    (fun hα ↦ staticRisStep_ascent hWell hα hSweep.2.2) hStrictObj

end BlockUpdates

/-! ### 3. Finite Upper Bound and Convergence of Algorithm 1 -/

section Convergence

/-- Uniform link distance lower bound `dMin` for a static UAV position `v`: all three physical
propagation links (`UAV--UE`, `UAV--RIS`, `RIS--UE`) have length at least `dMin`. -/
def IsStaticMinSeparated (net : StaticNetwork) (dMin : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ k, dMin ≤ ‖v - net.ueLoc k‖) ∧ dMin ≤ ‖v - net.risLoc‖ ∧
    (∀ k, dMin ≤ ‖net.risLoc - net.ueLoc k‖)

/-- Definitional equality for `IsStaticMinSeparated`. -/
theorem isStaticMinSeparated_def (net : StaticNetwork) (dMin : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsStaticMinSeparated net dMin v =
      ((∀ k, dMin ≤ ‖v - net.ueLoc k‖) ∧ dMin ≤ ‖v - net.risLoc‖ ∧
        (∀ k, dMin ≤ ‖net.risLoc - net.ueLoc k‖)) := rfl

/-- Unfolding characterization of `IsStaticMinSeparated`. -/
@[simp, grind =]
theorem isStaticMinSeparated_iff (net : StaticNetwork) (dMin : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsStaticMinSeparated net dMin v ↔
      (∀ k, dMin ≤ ‖v - net.ueLoc k‖) ∧ dMin ≤ ‖v - net.risLoc‖ ∧
        (∀ k, dMin ≤ ‖net.risLoc - net.ueLoc k‖) := Iff.rfl

/-- Shannon--Hartley signal amplitude upper bound `B_k(net, dMin)` on `‖⟪h_k, w_k⟫_ℂ‖` over all
feasible decisions with link separation `dMin`. -/
noncomputable def staticSignalNormBound (net : StaticNetwork) (dMin : ℝ)
    (k : Fin net.K) : ℝ :=
  (∑ j : Fin net.Nt, (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps0 / 2) *
      ‖net.g0 k j‖) * Real.sqrt net.pMaxUav) +
    ∑ n : Fin net.N, ∑ j : Fin net.Nt,
      (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) *
        max 1 net.aMax *
        (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) * ‖net.G1 n j‖) *
        Real.sqrt net.pMaxUav

/-- Definitional equality for `staticSignalNormBound`. -/
theorem staticSignalNormBound_def (net : StaticNetwork) (dMin : ℝ) (k : Fin net.K) :
    staticSignalNormBound net dMin k =
      (∑ j : Fin net.Nt, (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps0 / 2) *
          ‖net.g0 k j‖) * Real.sqrt net.pMaxUav) +
        ∑ n : Fin net.N, ∑ j : Fin net.Nt,
          (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) *
            max 1 net.aMax *
            (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) * ‖net.G1 n j‖) *
            Real.sqrt net.pMaxUav := rfl

/-- Finite Shannon--Hartley upper bound on the achievable rate `staticRate net dec k` of UE `k`
over all feasible decisions `dec` with link separation `0 < dMin`. -/
theorem staticRate_le_of_minSeparated {net : StaticNetwork}
    {dec : StaticDecision net.K net.N net.Nt} {dMin : ℝ}
    (hWell : IsStaticWellPosed net) (hdMin : 0 < dMin)
    (hSepMin : IsStaticMinSeparated net dMin dec.uavLoc)
    (hFeas : IsStaticFeasible net dec) (k : Fin net.K) :
    staticRate net dec k ≤
      Real.log (1 + staticSignalNormBound net dMin k ^ 2 / net.sigmaU2) := by
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, hEps0, hEps1, hEps2, _, _, _, hU, hR, _⟩
  rw [isStaticFeasible_iff] at hFeas
  rcases hFeas with ⟨_, hUav, hPass, hAct, _⟩
  rw [isStaticMinSeparated_iff] at hSepMin
  rcases hSepMin with ⟨hd0, hd1, hd2⟩
  have hBeamNorm : ∀ m j, ‖dec.beamformer m j‖ ≤ Real.sqrt net.pMaxUav := fun m j ↦ by
    have hcomp : ‖dec.beamformer m j‖ ≤ ‖dec.beamformer m‖ :=
      PiLp.norm_apply_le (dec.beamformer m) j
    have hterm : ‖dec.beamformer m‖ ^ 2 ≤ ∑ i, ‖dec.beamformer i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖dec.beamformer i‖) (Finset.mem_univ m)
    exact hcomp.trans (Real.le_sqrt_of_sq_le (hterm.trans hUav))
  have hRisNorm : ∀ n, ‖dec.risCoeff n‖ ≤ max 1 net.aMax := fun n ↦ by
    by_cases hn : n ∈ net.activeSet
    · exact (hAct n hn).trans (le_max_right _ _)
    · exact (hPass n hn).trans (le_max_left _ _)
  have hZetaSqrt : 0 ≤ net.zeta0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hZeta.le _
  have hZetaHalf : net.zeta0 ^ (2⁻¹ : ℝ) = net.zeta0 ^ (1 / 2 : ℝ) := by norm_num
  have hDirBnd : ∀ j, ‖directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k)
      (net.g0 k) j‖ ≤ net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps0 / 2) * ‖net.g0 k j‖ := by
    intro j
    rw [directChannel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZeta.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show -(net.eps0 * 2⁻¹) = -net.eps0 / 2 by ring, hZetaHalf, mul_assoc]
    have hrpow : ‖dec.uavLoc - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ dMin ^ (-net.eps0 / 2) :=
      Real.rpow_le_rpow_of_nonpos hdMin (hd0 k) (by linarith)
    gcongr
  have hUavRisBnd : ∀ n j, ‖uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc
      net.G1 n j‖ ≤ net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) * ‖net.G1 n j‖ := by
    intro n j
    rw [uavRisChannel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZeta.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show -(net.eps1 * 2⁻¹) = -net.eps1 / 2 by ring, hZetaHalf, mul_assoc]
    have hrpow : ‖dec.uavLoc - net.risLoc‖ ^ (-net.eps1 / 2) ≤ dMin ^ (-net.eps1 / 2) :=
      Real.rpow_le_rpow_of_nonpos hdMin hd1 (by linarith)
    gcongr
  have hRisUeBnd : ∀ n, ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k)
      (net.g2 k) n‖ ≤ net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖ := by
    intro n
    rw [risUeChannel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZeta.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show -(net.eps2 * 2⁻¹) = -net.eps2 / 2 by ring, hZetaHalf, mul_assoc]
    have hrpow : ‖net.risLoc - net.ueLoc k‖ ^ (-net.eps2 / 2) ≤ dMin ^ (-net.eps2 / 2) :=
      Real.rpow_le_rpow_of_nonpos hdMin (hd2 k) (by linarith)
    gcongr
  let eff := effectiveChannel
    (directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k) (net.g0 k))
    (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) dec.risCoeff
  have hSigLe : ‖⟪eff, dec.beamformer k⟫_ℂ‖ ≤ staticSignalNormBound net dMin k := by
    dsimp only [eff]
    rw [inner_effectiveChannel_eq_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hDirBnd j) (hBeamNorm k j) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _)) (norm_nonneg _))
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have h1 : ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ *
          ‖dec.risCoeff n‖ ≤
          (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) *
            max 1 net.aMax :=
        mul_le_mul (hRisUeBnd n) (hRisNorm n) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _)) (norm_nonneg _))
      have h2 : ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ *
          ‖dec.risCoeff n‖ *
          ‖uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1 n j‖ ≤
          (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps2 / 2) * ‖net.g2 k n‖) *
            max 1 net.aMax *
            (net.zeta0 ^ (1 / 2 : ℝ) * dMin ^ (-net.eps1 / 2) * ‖net.G1 n j‖) :=
        mul_le_mul h1 (hUavRisBnd n j) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _))
            (norm_nonneg _)) (le_max_of_le_left zero_le_one))
      exact mul_le_mul h2 (hBeamNorm k j) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _))
          (norm_nonneg _)) (le_max_of_le_left zero_le_one))
          (mul_nonneg (mul_nonneg hZetaSqrt (Real.rpow_nonneg hdMin.le _)) (norm_nonneg _)))
  have hSigSq : ‖⟪eff, dec.beamformer k⟫_ℂ‖ ^ 2 ≤ staticSignalNormBound net dMin k ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hSigLe 2
  let den : ℝ := (∑ j ∈ Finset.univ.erase k, ‖⟪eff, dec.beamformer j⟫_ℂ‖ ^ 2) +
    staticNoiseVar net dec k
  have hdenGe : net.sigmaU2 ≤ den := by
    have hnv : net.sigmaU2 ≤ staticNoiseVar net dec k := by
      rw [staticNoiseVar_def]
      linarith [mul_nonneg hR (Finset.sum_nonneg (s := net.activeSet) fun n _ ↦
        mul_nonneg (sq_nonneg ‖dec.risCoeff n‖)
          (sq_nonneg ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖))]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase k) fun j _ ↦
      sq_nonneg ‖⟪eff, dec.beamformer j⟫_ℂ‖]
  have hSinrLe : staticSinr net dec k ≤ staticSignalNormBound net dMin k ^ 2 / net.sigmaU2 := by
    rw [staticSinr_def]
    exact div_le_div₀ (sq_nonneg _) hSigSq hU hdenGe
  rw [staticRate_def]
  have hPos1 : 0 < 1 + staticSinr net dec k := by
    rw [staticSinr_def]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hU.trans_le hdenGe).le)
  exact Real.log_le_log hPos1 (by linarith)

/-- Finite Shannon--Hartley upper bound on the minimum achievable rate `staticMinRate net dec` over
all feasible decisions `dec` with link separation `0 < dMin`. -/
theorem staticMinRate_le_of_minSeparated {net : StaticNetwork}
    {dec : StaticDecision net.K net.N net.Nt} {dMin : ℝ}
    (hWell : IsStaticWellPosed net) (hdMin : 0 < dMin)
    (hSepMin : IsStaticMinSeparated net dMin dec.uavLoc)
    (hFeas : IsStaticFeasible net dec) :
    staticMinRate net dec ≤
      Real.log (1 + staticSignalNormBound net dMin ⟨0, hWell.1⟩ ^ 2 / net.sigmaU2) :=
  (staticMinRate_le net dec ⟨0, hWell.1⟩).trans
    (staticRate_le_of_minSeparated hWell hdMin hSepMin hFeas ⟨0, hWell.1⟩)

/-- End-to-end convergence theorem for Algorithm 1 (`\label{alg_opt_loc}`, Section III-D,
line 534): any sequence of iterates `seq : \mathbb{N} \to StaticIterate net` generated by cyclic SCA
sweeps `IsStaticAlgSweep` from a feasible initial iterate `seq 0` with `0 < (seq 0).sinrSlack k`
and uniform link separation `0 < dMin` satisfies:
1. every iterate `(seq i).toDecision` is feasible for `(P_loc)`,
2. the minimum rate sequence `i \mapsto staticMinRate net (seq i).toDecision` converges to its
   finite supremum `\bigsqcup_i staticMinRate net (seq i).toDecision`, and
3. for every stopping tolerance `\varepsilon > 0`, there exists `N` such that
   `\tau^{(i+1)} - \tau^{(i)} < \varepsilon` for all `i \ge N`. -/
theorem staticAlg_convergence {net : StaticNetwork} (seq : ℕ → StaticIterate net)
    (τ₁ τ₂ τ₃ : ℕ → ℝ) {dMin : ℝ}
    (hWell : IsStaticWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hdMin : 0 < dMin) (hSepMin : ∀ i, IsStaticMinSeparated net dMin (seq i).uavLoc)
    (hFeas₀ : IsStaticFeasible net (seq 0).toDecision)
    (hγ₀ : ∀ k, 0 < (seq 0).sinrSlack k)
    (hSweep : ∀ i, IsStaticAlgSweep net (seq i) (seq (i + 1)) (τ₁ i) (τ₂ i) (τ₃ i)) :
    (∀ i, IsStaticFeasible net (seq i).toDecision) ∧
      Filter.Tendsto (fun i ↦ staticMinRate net (seq i).toDecision)
        Filter.atTop (nhds (⨆ i, staticMinRate net (seq i).toDecision)) ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N,
        staticMinRate net (seq (i + 1)).toDecision -
          staticMinRate net (seq i).toDecision < ε := by
  let P : StaticIterate net → Prop := fun it ↦
    IsStaticFeasible net it.toDecision ∧ ∀ k, 0 < it.sinrSlack k
  let obj : StaticIterate net → ℝ := fun it ↦ staticMinRate net it.toDecision
  have hStep : ∀ i, P (seq i) → P (seq (i + 1)) ∧ obj (seq i) ≤ obj (seq (i + 1)) := by
    rintro i ⟨hFi, hγi⟩
    obtain ⟨hFi1, hObj, hγi1⟩ :=
      staticAlgSweep_ascent hWell hEps0 hEps1 hFi hγi (hSweep i)
    exact ⟨⟨hFi1, hγi1⟩, hObj⟩
  have hFeasAll : ∀ i, P (seq i) :=
    (Optimization.bca_seq_feasible_and_monotone P obj seq ⟨hFeas₀, hγ₀⟩ hStep).1
  have hBdd : BddAbove (Set.range (fun i ↦ obj (seq i))) := by
    refine ⟨Real.log (1 + staticSignalNormBound net dMin ⟨0, hWell.1⟩ ^ 2 / net.sigmaU2), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact staticMinRate_le_of_minSeparated hWell hdMin (hSepMin i) (hFeasAll i).1
  obtain ⟨hP, hLim, hDiff⟩ :=
    Optimization.bca_seq_tendsto_of_step P obj seq ⟨hFeas₀, hγ₀⟩ hStep hBdd
  exact ⟨fun i ↦ (hP i).1, hLim, hDiff⟩

end Convergence

/-! ### 4. Non-Degenerate Multi-User Hybrid-RIS Algorithm 1 Witnesses -/

section Witnesses

private def alg1WitnessUav : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 20]
private def alg1WitnessRis : EuclideanSpace ℝ (Fin 3) := !₂[0, 10, 5]
private def alg1WitnessUe (k : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then !₂[-10, 0, 0] else !₂[10, 0, 0]
private noncomputable def alg1WitnessG0 (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single k 1
private def alg1WitnessG1 : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun n j ↦ if n.1 = j.1 then 1 else 0
private noncomputable def alg1WitnessG2 (k : Fin 2) : EuclideanSpace ℂ (Fin 4) :=
  EuclideanSpace.single ⟨k.1, by omega⟩ 1
private def alg1WitnessAlpha (n : Fin 4) : ℂ := if n.1 < 2 then 2 else 1
private noncomputable def alg1WitnessW (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single k 1
private def alg1WitnessActive : Finset (Fin 4) := {0, 1}

private noncomputable abbrev alg1WitnessNet : StaticNetwork where
  K := 2; N := 4; Nt := 2; activeSet := alg1WitnessActive; risLoc := alg1WitnessRis
  ueLoc := alg1WitnessUe; g0 := alg1WitnessG0; G1 := alg1WitnessG1; g2 := alg1WitnessG2
  zeta0 := 1; eps0 := 2; eps1 := 2; eps2 := 2
  pMaxUav := 4; pMaxRis := 25; aMax := 4; sigmaU2 := 1; sigmaR2 := 1

private noncomputable abbrev alg1WitnessDec : StaticDecision 2 4 2 where
  uavLoc := alg1WitnessUav; beamformer := alg1WitnessW; risCoeff := alg1WitnessAlpha

private noncomputable def alg1WitnessIt₀ : StaticIterate alg1WitnessNet where
  uavLoc := alg1WitnessUav
  beamformer := alg1WitnessW
  risCoeff := alg1WitnessAlpha
  sinrSlack := fun k ↦ staticSinr alg1WitnessNet alg1WitnessDec k
  locSlacks := canonicalStaticLocSlacks alg1WitnessNet alg1WitnessW alg1WitnessAlpha alg1WitnessUav
  risDenSlack :=
    canonicalStaticRisSlacks alg1WitnessNet alg1WitnessUav alg1WitnessW alg1WitnessAlpha

private lemma alg1Witness_minSep :
    IsStaticMinSeparated alg1WitnessNet 1 alg1WitnessUav := by
  rw [isStaticMinSeparated_iff]
  refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hcomp := PiLp.norm_apply_le (alg1WitnessUav - alg1WitnessUe k) (2 : Fin 3)
    have hval : (alg1WitnessUav - alg1WitnessUe k) (2 : Fin 3) = 20 := by
      fin_cases k <;> rw [PiLp.sub_apply] <;> norm_num [alg1WitnessUav, alg1WitnessUe]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp
    linarith
  · have hcomp := PiLp.norm_apply_le (alg1WitnessUav - alg1WitnessRis) (2 : Fin 3)
    have hval : (alg1WitnessUav - alg1WitnessRis) (2 : Fin 3) = 15 := by
      rw [PiLp.sub_apply]; norm_num [alg1WitnessUav, alg1WitnessRis]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp
    linarith
  · have hcomp := PiLp.norm_apply_le (alg1WitnessRis - alg1WitnessUe k) (2 : Fin 3)
    have hval : (alg1WitnessRis - alg1WitnessUe k) (2 : Fin 3) = 5 := by
      fin_cases k <;> rw [PiLp.sub_apply] <;> norm_num [alg1WitnessRis, alg1WitnessUe]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp
    linarith

private lemma alg1Witness_uav_ne_ue (k : Fin 2) : alg1WitnessUav ≠ alg1WitnessUe k :=
  sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le (alg1Witness_minSep.1 k)))

private lemma alg1Witness_uav_ne_ris : alg1WitnessUav ≠ alg1WitnessRis :=
  sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le alg1Witness_minSep.2.1))

private lemma alg1Witness_ris_ne_ue (k : Fin 2) : alg1WitnessRis ≠ alg1WitnessUe k :=
  sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le (alg1Witness_minSep.2.2 k)))

private lemma alg1Witness_inner_ne_zero (k : Fin 2) :
    ⟪staticEffChannel alg1WitnessNet alg1WitnessUav alg1WitnessAlpha k,
      alg1WitnessW k⟫_ℂ ≠ 0 := by
  rw [staticEffChannel_def, inner_effectiveChannel_eq_sum]
  have hd0 : 0 < ‖alg1WitnessUav - alg1WitnessUe k‖ :=
    zero_lt_one.trans_le (alg1Witness_minSep.1 k)
  have hd1 : 0 < ‖alg1WitnessUav - alg1WitnessRis‖ :=
    zero_lt_one.trans_le alg1Witness_minSep.2.1
  have hd2 : 0 < ‖alg1WitnessRis - alg1WitnessUe k‖ :=
    zero_lt_one.trans_le (alg1Witness_minSep.2.2 k)
  have hval :
      (∑ j : Fin 2, (starRingEnd ℂ) (directChannel 1 2 alg1WitnessUav (alg1WitnessUe k)
            (alg1WitnessG0 k) j) * alg1WitnessW k j +
        ∑ n : Fin 4, ∑ j : Fin 2, (starRingEnd ℂ) (risUeChannel 1 2 alg1WitnessRis
            (alg1WitnessUe k) (alg1WitnessG2 k) n) *
          alg1WitnessAlpha n * uavRisChannel 1 2 alg1WitnessUav alg1WitnessRis alg1WitnessG1 n j *
          alg1WitnessW k j) =
        ((‖alg1WitnessUav - alg1WitnessUe k‖ ^ (-2 * 2⁻¹ : ℝ) +
          2 * (‖alg1WitnessRis - alg1WitnessUe k‖ ^ (-2 * 2⁻¹ : ℝ) *
            ‖alg1WitnessUav - alg1WitnessRis‖ ^ (-2 * 2⁻¹ : ℝ)) : ℝ) : ℂ) := by
    fin_cases k <;>
      simp [Fin.sum_univ_four, alg1WitnessG0, alg1WitnessG1, alg1WitnessG2,
        alg1WitnessW, alg1WitnessAlpha] <;> ring
  dsimp only [alg1WitnessNet]
  rw [hval, Complex.ofReal_ne_zero]
  positivity

private lemma alg1Witness_ris_power_le :
    staticRisPower alg1WitnessNet alg1WitnessDec ≤ alg1WitnessNet.pMaxRis := by
  rw [staticRisPower_def]
  have hrpow : ‖alg1WitnessUav - alg1WitnessRis‖ ^ (-(2 * 2⁻¹ : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos alg1Witness_minSep.2.1 (by norm_num)
  have hterm : ∀ n ∈ ({0, 1} : Finset (Fin 4)), ‖alg1WitnessAlpha n‖ ^ 2 * ((1 : ℝ) +
      (∑ j : Fin 2, ‖uavRisChannel 1 2 alg1WitnessUav alg1WitnessRis alg1WitnessG1 n j‖ ^ 2) *
        (∑ k : Fin 2, ‖alg1WitnessW k‖ ^ 2)) ≤ 12 := fun n hn ↦ by
    have hn2 : n.1 < 2 := by fin_cases n <;> simp at hn ⊢
    have hα : ‖alg1WitnessAlpha n‖ ^ 2 = 4 := by simp [alg1WitnessAlpha, hn2]; norm_num
    have hG : ∑ j : Fin 2, ‖alg1WitnessG1 n j‖ ^ 2 ≤ 1 := by
      fin_cases n <;> norm_num [alg1WitnessG1]
    have hH : ∑ j : Fin 2,
        ‖uavRisChannel 1 2 alg1WitnessUav alg1WitnessRis alg1WitnessG1 n j‖ ^ 2 ≤ 1 := by
      simp only [uavRisChannel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(1 : ℝ) ^ (2⁻¹ : ℝ)| = 1 := by norm_num
      have h2 : |‖alg1WitnessUav - alg1WitnessRis‖ ^ (-(2 * 2⁻¹ : ℝ))| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hrpow
      calc ∑ j : Fin 2, (|(1 : ℝ) ^ (2⁻¹ : ℝ)| *
            (|‖alg1WitnessUav - alg1WitnessRis‖ ^ (-(2 * 2⁻¹ : ℝ))| * ‖alg1WitnessG1 n j‖)) ^ 2
          ≤ ∑ j : Fin 2, (1 * (1 * ‖alg1WitnessG1 n j‖)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by rw [h1]; gcongr
        _ = ∑ j : Fin 2, ‖alg1WitnessG1 n j‖ ^ 2 := by simp
        _ ≤ 1 := hG
    have hw : ∑ k : Fin 2, ‖alg1WitnessW k‖ ^ 2 = 2 := by
      norm_num [Fin.sum_univ_two, alg1WitnessW]
    rw [hα, hw]; nlinarith
  have hsum := Finset.sum_le_sum hterm
  change ∑ n ∈ alg1WitnessActive, _ ≤ 25
  rw [alg1WitnessActive]
  linarith [show ∑ _n ∈ ({0, 1} : Finset (Fin 4)), (12 : ℝ) = 24 by norm_num]

/-- Non-vacuity witness for `staticAlg_convergence`: exhibits a well-posed 2-UE, 2-antenna,
4-element hybrid active-passive static-UAV network (`activeSet = {0, 1}`) and a complete
Algorithm 1 iterate sequence achieving strictly positive minimum rate `0 < staticMinRate`,
remaining feasible at every iteration, and converging with vanishing step improvements. -/
theorem staticAlg_convergence_witness :
    ∃ (net : StaticNetwork) (seq : ℕ → StaticIterate net) (τ : ℝ),
      IsStaticWellPosed net ∧ net.eps0 < 4 ∧ net.eps1 < 4 ∧ net.K = 2 ∧
      net.Nt = 2 ∧ net.N = 4 ∧ net.activeSet.Nonempty ∧
      0 < staticMinRate net (seq 0).toDecision ∧
      (∀ i, IsStaticAlgSweep net (seq i) (seq (i + 1)) τ τ τ) ∧
      (∀ i, IsStaticFeasible net (seq i).toDecision) ∧
      Filter.Tendsto (fun i ↦ staticMinRate net (seq i).toDecision)
        Filter.atTop (nhds (⨆ i, staticMinRate net (seq i).toDecision)) ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N,
        staticMinRate net (seq (i + 1)).toDecision -
          staticMinRate net (seq i).toDecision < ε := by
  have hWell : IsStaticWellPosed alg1WitnessNet :=
    ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, alg1Witness_ris_ne_ue⟩
  have hFeas : IsStaticFeasible alg1WitnessNet alg1WitnessDec := by
    refine ⟨⟨alg1Witness_uav_ne_ue, alg1Witness_uav_ne_ris, alg1Witness_ris_ne_ue⟩,
      by simp [alg1WitnessW]; norm_num, ?_, ?_, alg1Witness_ris_power_le⟩
    · intro n hn; fin_cases n <;> simp [alg1WitnessActive] at hn <;>
        norm_num [alg1WitnessAlpha]
    · intro n hn; fin_cases n <;> simp [alg1WitnessActive] at hn <;>
        norm_num [alg1WitnessAlpha]
  have hPos : 0 < staticMinRate alg1WitnessNet alg1WitnessDec := by
    have hpos : ∀ k : Fin 2, 0 < staticRate alg1WitnessNet alg1WitnessDec k := fun k ↦ by
      rw [staticRate_def]
      refine Real.log_pos ?_
      rw [lt_add_iff_pos_right, staticSinr_def]
      refine div_pos ?_ ?_
      · rw [sq_pos_iff, norm_ne_zero_iff]; exact alg1Witness_inner_ne_zero k
      · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (staticNoiseVar_pos alg1WitnessNet alg1WitnessDec (by norm_num) zero_le_one k)
    rcases exists_eq_ciInf_of_finite (f := staticRate alg1WitnessNet alg1WitnessDec) with ⟨k, hk⟩
    rw [staticMinRate_def, ← hk]; exact hpos k
  have hItDec : alg1WitnessIt₀.toDecision = alg1WitnessDec := rfl
  have hItUav : alg1WitnessIt₀.uavLoc = alg1WitnessUav := rfl
  have hItBf : alg1WitnessIt₀.beamformer = alg1WitnessW := rfl
  have hItRis : alg1WitnessIt₀.risCoeff = alg1WitnessAlpha := rfl
  have hItSinr : alg1WitnessIt₀.sinrSlack = fun k ↦ staticSinr alg1WitnessNet alg1WitnessDec k :=
    rfl
  have hItLoc : alg1WitnessIt₀.locSlacks =
      canonicalStaticLocSlacks alg1WitnessNet alg1WitnessW alg1WitnessAlpha alg1WitnessUav := rfl
  have hItDen : alg1WitnessIt₀.risDenSlack =
      canonicalStaticRisSlacks alg1WitnessNet alg1WitnessUav alg1WitnessW alg1WitnessAlpha := rfl
  let τ : ℝ := staticMinRate alg1WitnessNet alg1WitnessDec
  have hSweep : ∀ i,
      IsStaticAlgSweep alg1WitnessNet ((fun _ ↦ alg1WitnessIt₀) i)
        ((fun _ ↦ alg1WitnessIt₀) (i + 1)) τ τ τ := by
    intro _
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hItUav, hItBf, hItRis, hItSinr] using staticBfStep_self hWell hFeas hPos
    · simpa only [hItUav, hItBf, hItRis, hItLoc] using staticLocStep_self hWell hFeas
    · simpa only [hItUav, hItBf, hItRis, hItDen] using staticRisStep_self hWell hFeas
  have hFeasIt : IsStaticFeasible alg1WitnessNet alg1WitnessIt₀.toDecision := by
    rw [hItDec]; exact hFeas
  have hγ₀ : ∀ k, 0 < alg1WitnessIt₀.sinrSlack k := fun k ↦ by
    rw [hItSinr]
    exact staticSinr_pos_of_minRate_pos (net := alg1WitnessNet) alg1WitnessDec
      (by norm_num) zero_le_one hPos k
  obtain ⟨hFeasAll, hLim, hDiff⟩ := staticAlg_convergence (fun _ ↦ alg1WitnessIt₀)
    (fun _ ↦ τ) (fun _ ↦ τ) (fun _ ↦ τ) hWell (by norm_num) (by norm_num)
    zero_lt_one (fun _ ↦ alg1Witness_minSep) hFeasIt hγ₀ hSweep
  have hPosIt : 0 < staticMinRate alg1WitnessNet alg1WitnessIt₀.toDecision := by
    rw [hItDec]; exact hPos
  exact ⟨alg1WitnessNet, fun _ ↦ alg1WitnessIt₀, τ, hWell, by norm_num, by norm_num, rfl, rfl, rfl,
    ⟨0, Finset.mem_insert_self _ _⟩, hPosIt, hSweep, hFeasAll, hLim, hDiff⟩

private lemma euc3_norm_sq_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 1) : ‖x - y‖ = 1 := by
  have hsq : ‖x - y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith
  nlinarith [norm_nonneg (x - y)]

/-- Strict-ascent witness for `staticAlgSweep_strict_ascent`: starting from zero RIS coefficients
`\alpha^{(0)} = 0` with nonzero direct link, updating the active RIS coefficient `\alpha^{(1)} = 1`
yields strictly positive epigraph ascent and strictly increases `staticMinRate` across one sweep. -/
theorem staticAlg_strict_ascent_witness :
    ∃ (net : StaticNetwork) (it₀ it₁ : StaticIterate net) (τ₁ τ₂ τ₃ : ℝ),
      IsStaticWellPosed net ∧ net.eps0 < 4 ∧ net.eps1 < 4 ∧
      IsStaticFeasible net it₀.toDecision ∧ (∀ k, 0 < it₀.sinrSlack k) ∧
      IsStaticAlgSweep net it₀ it₁ τ₁ τ₂ τ₃ ∧
      IsStaticFeasible net it₁.toDecision ∧
      staticMinRate net it₀.toDecision < staticMinRate net it₁.toDecision := by
  let net : StaticNetwork :=
    { K := 1, N := 1, Nt := 1, activeSet := {0}, risLoc := !₂[0, 0, 2],
      ueLoc := fun _ ↦ !₂[0, 0, 0], g0 := fun _ ↦ EuclideanSpace.single 0 1, G1 := 1,
      g2 := fun _ ↦ EuclideanSpace.single 0 1, zeta0 := 1, eps0 := 2, eps1 := 2, eps2 := 2,
      pMaxUav := 1, pMaxRis := 2, aMax := 1, sigmaU2 := 1, sigmaR2 := 0 }
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  have hRisUe : ∀ k : Fin 1, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [net] at h2
  have hWell : IsStaticWellPosed net :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num [net], by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net],
      by norm_num [net], le_rfl, hRisUe⟩
  have hv0Ue : ‖v₀ - net.ueLoc 0‖ = 1 := euc3_norm_sq_eq (by norm_num [v₀, net])
  have hv0Ris : ‖v₀ - net.risLoc‖ = 1 := euc3_norm_sq_eq (by norm_num [v₀, net])
  have hRisUeNorm : ‖net.risLoc - net.ueLoc 0‖ = 2 := by
    have hsq : ‖net.risLoc - net.ueLoc 0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, net]; norm_num
    nlinarith [norm_nonneg (net.risLoc - net.ueLoc 0)]
  have hSep : IsStaticSeparated net v₀ := by
    refine ⟨fun _ h ↦ ?_, fun h ↦ ?_, hRisUe⟩
    · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v₀, net] at h2
    · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v₀, net] at h2
  let w₀ : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  let α₀ : Fin 1 → ℂ := fun _ ↦ 0
  let α₁ : Fin 1 → ℂ := fun _ ↦ 1
  let it₀ : StaticIterate net := initStaticIterate net v₀ w₀ α₀
  let it₁ : StaticIterate net :=
    { uavLoc := v₀
      beamformer := w₀
      risCoeff := α₁
      sinrSlack := it₀.sinrSlack
      locSlacks := it₀.locSlacks
      risDenSlack := fun _ ↦ 0 }
  have hFeas₀ : IsStaticFeasible net it₀.toDecision :=
    ⟨hSep, by rw [Fin.sum_univ_one]; simp [it₀, w₀, net],
      fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ ↦ by norm_num [it₀, α₀, net], by rw [staticRisPower_def]; simp [it₀, α₀, net]⟩
  have hDir0 : directChannel net.zeta0 net.eps0 v₀ (net.ueLoc 0) (net.g0 0) =
      EuclideanSpace.single 0 (1 : ℂ) := by
    ext j; fin_cases j; simp [directChannel_apply, net, hv0Ue]
  have hEff0 : staticEffChannel net v₀ α₀ 0 = EuclideanSpace.single 0 (1 : ℂ) := by
    ext j; fin_cases j
    simp [staticEffChannel_def, effectiveChannel_apply, hDir0, α₀, net]
  have hSinr0 : staticSinr net ⟨v₀, w₀, α₀⟩ 0 = 1 := by
    rw [staticSinr_def]; dsimp only
    change ‖⟪staticEffChannel net v₀ α₀ 0, w₀ 0⟫_ℂ‖ ^ 2 / _ = 1
    rw [hEff0, staticNoiseVar_def]
    simp [w₀, net, α₀]
  have hMin0 : staticMinRate net ⟨v₀, w₀, α₀⟩ = Real.log 2 := by
    have h0 : staticRate net ⟨v₀, w₀, α₀⟩ 0 = Real.log 2 := by
      rw [staticRate_def, hSinr0]; norm_num
    refine le_antisymm ((staticMinRate_le net ⟨v₀, w₀, α₀⟩ 0).trans_eq h0) ?_
    exact (staticMinRate_ge_iff net ⟨v₀, w₀, α₀⟩ Nat.zero_lt_one (Real.log 2)).mpr
      fun k ↦ by fin_cases k; exact h0.ge
  have hPos₀ : 0 < staticMinRate net ⟨v₀, w₀, α₀⟩ := by
    rw [hMin0]; exact Real.log_pos one_lt_two
  have hStep1 : IsStaticBfStep net v₀ α₀ w₀ it₀.sinrSlack it₁.beamformer it₁.sinrSlack
      (Real.log 2) := by
    simpa only [it₁, it₀, initStaticIterate, hMin0] using staticBfStep_self hWell hFeas₀ hPos₀
  have hStep2 : IsStaticLocStep net w₀ α₀ v₀ (canonicalStaticLocSlacks net w₀ α₀ v₀)
      it₁.uavLoc it₁.locSlacks (Real.log 2) := by
    simpa only [it₁, it₀, initStaticIterate, hMin0] using staticLocStep_self hWell hFeas₀
  have hErase0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hDen0 : ∀ k, risDenMatrix net v₀ w₀ k = 0 ∧ risDenVec net v₀ w₀ k = 0 ∧
      risDenConst net v₀ w₀ k = 1 := fun k ↦ by
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    rw [hk]
    refine ⟨?_, ?_, ?_⟩
    · rw [risDenMatrix_def, hErase0, Finset.sum_empty, zero_add]
      ext i j; simp [net]
    · rw [risDenVec_def, hErase0, Finset.sum_empty]
    · rw [risDenConst_def, hErase0, Finset.sum_empty, zero_add]
  have hNumVec0 : risNumVec net v₀ w₀ 0 = WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℂ)) := by
    ext n; fin_cases n
    change ⟪directChannel net.zeta0 net.eps0 v₀ (net.ueLoc 0) (net.g0 0), w₀ 0⟫_ℂ *
      risLinkVec net v₀ w₀ 0 0 0 = 1 / 2
    rw [hDir0]
    simp [risLinkVec_def, risUeChannel_apply, uavRisChannel_apply, w₀, net, hv0Ris, hRisUeNorm]
    norm_num
  have hNumConst0 : risNumConst net v₀ w₀ 0 = 1 := by
    rw [risNumConst_def, hDir0]; simp [w₀]
  have hStep3 : IsStaticRisStep net v₀ w₀ α₀ (canonicalStaticRisSlacks net v₀ w₀ α₀)
      α₁ it₁.risDenSlack (Real.log 3) := by
    have hSl0 : canonicalStaticRisSlacks net v₀ w₀ α₀ = fun _ ↦ 0 := by
      ext k
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk, canonicalStaticRisSlacks_def, (hDen0 0).1, (hDen0 0).2.1]
      simp
    rw [hSl0, isStaticRisStep_iff]
    refine ⟨?_, by rw [hMin0]; exact (Real.log_lt_log zero_lt_two (by norm_num)).le⟩
    rw [isStaticRisApproxFeasible_iff]
    have hfq : FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v₀ w₀ 0))
        (WithLp.toLp 2 α₁)) 0 (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v₀ w₀ 0))
        (WithLp.toLp 2 α₀)) = 0 := by
      have hzero : WithLp.toLp 2 α₀ = 0 := by ext i; rfl
      rw [hzero, map_zero]
      simp [FQua_apply, Optimization.negNormSqMajorant_apply]
    refine ⟨fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ ↦ by norm_num [α₁, net],
      fun k ↦ by
        have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
        rw [hk, (hDen0 0).2.2]; norm_num [it₁],
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]; dsimp only
      rw [hfq, (hDen0 0).2.1, (hDen0 0).2.2, hNumVec0, hNumConst0, add_zero]
      simp only [α₁, PiLp.inner_apply, RCLike.inner_apply']
      norm_num
    · have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]; dsimp only
      rw [hfq, (hDen0 0).2.1, (hDen0 0).2.2, hNumVec0, hNumConst0, add_zero]
      simp only [it₁, α₁, Optimization.logLinearMajorant_apply, PiLp.inner_apply,
        RCLike.inner_apply']
      norm_num
    · have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]; dsimp only
      rw [(hDen0 0).1, (hDen0 0).2.1]
      simp [it₁]
    · rw [← staticRisPower_eq_quad net v₀ w₀ α₁ (by norm_num [net]), staticRisPower_def]
      simp only [net, Finset.sum_singleton, α₁, norm_one, one_pow, one_mul, Fin.sum_univ_one,
        uavRisChannel_apply, Real.one_rpow, Complex.ofReal_one, Matrix.one_apply_eq,
        w₀, PiLp.norm_single, hv0Ris]
      norm_num
  have hSweep : IsStaticAlgSweep net it₀ it₁ (Real.log 2) (Real.log 2) (Real.log 3) :=
    ⟨hStep1, hStep2, hStep3⟩
  have hStrict : staticMinRate net ⟨it₀.uavLoc, it₀.beamformer, it₀.risCoeff⟩ < Real.log 2 ∨
      staticMinRate net ⟨it₀.uavLoc, it₁.beamformer, it₀.risCoeff⟩ < Real.log 2 ∨
      staticMinRate net ⟨it₁.uavLoc, it₁.beamformer, it₀.risCoeff⟩ < Real.log 3 :=
    Or.inr (Or.inr (by
      change staticMinRate net ⟨v₀, w₀, α₀⟩ < Real.log 3
      rw [hMin0]; exact Real.log_lt_log zero_lt_two (by norm_num)))
  have hγ₀ : ∀ k, 0 < it₀.sinrSlack k := fun k ↦ by
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    rw [hk]; change 0 < staticSinr net ⟨v₀, w₀, α₀⟩ 0; rw [hSinr0]; exact zero_lt_one
  obtain ⟨hFeas₁, hLt⟩ := staticAlgSweep_strict_ascent hWell (by norm_num [net])
    (by norm_num [net]) hFeas₀ hγ₀ hSweep hStrict
  exact ⟨net, it₀, it₁, Real.log 2, Real.log 2, Real.log 3, hWell, by norm_num [net],
    by norm_num [net], hFeas₀, hγ₀, hSweep, hFeas₁, hLt⟩

/-- Counterexample showing that the Step 5 typographical assignment `\gamma_k^{(i+1)} =
\gamma_k^\star` printed on line 516 of `arXiv:2306.14008v1` (instead of updating the RIS
denominator slack `\vartheta_k^{(i+1)} = \vartheta_k^\star`) violates `IsStaticRisStep` both
at the current Step 5 update and as anchor slack at the next iterate `(α₁, γStar)` when
`0 < σ_r^2`, whereas `ϑ₁ = canonicalStaticRisSlacks net v₀ w₀ α₁` satisfies both. -/
theorem staticAlg_step5_typo_counterexample :
    ∃ (net : StaticNetwork) (v₀ : EuclideanSpace ℝ (Fin 3))
      (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ α₁ : Fin net.N → ℂ)
      (γStar ϑ₀ ϑ₁ : Fin net.K → ℝ) (τ : ℝ),
      IsStaticWellPosed net ∧ IsStaticFeasible net ⟨v₀, w₀, α₀⟩ ∧
      IsStaticFeasible net ⟨v₀, w₀, α₁⟩ ∧
      γStar = (fun k ↦ staticSinr net ⟨v₀, w₀, α₀⟩ k) ∧
      ϑ₀ = canonicalStaticRisSlacks net v₀ w₀ α₀ ∧
      ϑ₁ = canonicalStaticRisSlacks net v₀ w₀ α₁ ∧
      staticMinRate net ⟨v₀, w₀, α₀⟩ < τ ∧
      ¬ IsStaticRisStep net v₀ w₀ α₀ ϑ₀ α₁ γStar τ ∧
      IsStaticRisStep net v₀ w₀ α₀ ϑ₀ α₁ ϑ₁ τ ∧
      ¬ IsStaticRisStep net v₀ w₀ α₁ γStar α₁ γStar (staticMinRate net ⟨v₀, w₀, α₁⟩) ∧
      IsStaticRisStep net v₀ w₀ α₁ ϑ₁ α₁ ϑ₁ (staticMinRate net ⟨v₀, w₀, α₁⟩) := by
  let net : StaticNetwork :=
    { K := 1, N := 1, Nt := 1, activeSet := {0}, risLoc := !₂[0, 0, 1],
      ueLoc := fun _ ↦ !₂[0, 0, 0], g0 := fun _ ↦ EuclideanSpace.single 0 (2⁻¹ : ℂ),
      G1 := Matrix.diagonal fun _ ↦ (4 : ℂ),
      g2 := fun _ ↦ EuclideanSpace.single 0 (1 : ℂ), zeta0 := 1, eps0 := 2, eps1 := 2,
      eps2 := 2, pMaxUav := 1, pMaxRis := 10, aMax := 2, sigmaU2 := 1, sigmaR2 := 1 }
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]
  let w₀ : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  let α₀ : Fin 1 → ℂ := fun _ ↦ 0
  let α₁ : Fin 1 → ℂ := fun _ ↦ 2⁻¹
  let γStar : Fin 1 → ℝ := fun k ↦ staticSinr net ⟨v₀, w₀, α₀⟩ k
  let ϑ₀ : Fin 1 → ℝ := canonicalStaticRisSlacks net v₀ w₀ α₀
  let ϑ₁ : Fin 1 → ℝ := canonicalStaticRisSlacks net v₀ w₀ α₁
  have hRisUe : ∀ k : Fin 1, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [net] at h2
  have hWell : IsStaticWellPosed net :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num [net], by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net],
      by norm_num [net], by norm_num [net], hRisUe⟩
  have hSep : IsStaticSeparated net v₀ := by
    refine ⟨fun _ h ↦ ?_, fun h ↦ ?_, hRisUe⟩
    · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v₀, net] at h2
    · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v₀, net] at h2
  have hv0Ris : ‖v₀ - net.risLoc‖ = 1 := euc3_norm_sq_eq (by norm_num [v₀, net])
  have hRisUeNorm : ‖net.risLoc - net.ueLoc 0‖ = 1 := euc3_norm_sq_eq (by norm_num [net])
  have hv0Ue : ‖v₀ - net.ueLoc 0‖ = 2 := by
    have hsq : ‖v₀ - net.ueLoc 0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, v₀, net]; norm_num
    nlinarith [norm_nonneg (v₀ - net.ueLoc 0)]
  have hFeas₀ : IsStaticFeasible net ⟨v₀, w₀, α₀⟩ :=
    ⟨hSep, by rw [Fin.sum_univ_one]; simp [w₀, net],
      fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ ↦ by norm_num [α₀, net], by rw [staticRisPower_def]; simp [net, α₀]⟩
  have hFeas₁ : IsStaticFeasible net ⟨v₀, w₀, α₁⟩ := by
    refine ⟨hSep, by rw [Fin.sum_univ_one]; simp [w₀, net],
      fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ ↦ by norm_num [α₁, net], ?_⟩
    rw [staticRisPower_def]
    simp [net, α₁, w₀, uavRisChannel_apply, hv0Ris]; norm_num
  have hDir0 : directChannel net.zeta0 net.eps0 v₀ (net.ueLoc 0) (net.g0 0) =
      EuclideanSpace.single 0 (4⁻¹ : ℂ) := by
    ext j; fin_cases j
    rw [directChannel_apply, hv0Ue]
    simp only [Fin.isValue, Fin.zero_eta, PiLp.single_eq_same, net]
    rw [show -(2 * (2⁻¹ : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hSinr0 : staticSinr net ⟨v₀, w₀, α₀⟩ 0 = 16⁻¹ := by
    rw [staticSinr_def, staticNoiseVar_def]; dsimp only; rw [hDir0]
    simp [α₀, w₀, net, PiLp.inner_apply]; norm_num
  have hMin0 : staticMinRate net ⟨v₀, w₀, α₀⟩ = Real.log (1 + 16⁻¹) := by
    have h0 : staticRate net ⟨v₀, w₀, α₀⟩ 0 = Real.log (1 + 16⁻¹) := by
      rw [staticRate_def, hSinr0]
    exact le_antisymm ((staticMinRate_le net ⟨v₀, w₀, α₀⟩ 0).trans_eq h0)
      ((staticMinRate_ge_iff net ⟨v₀, w₀, α₀⟩ Nat.zero_lt_one _).mpr
        fun k ↦ by fin_cases k; exact h0.ge)
  have hErase0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hDen0 : risDenMatrix net v₀ w₀ 0 = Matrix.diagonal (fun _ ↦ (1 : ℂ)) ∧
      risDenVec net v₀ w₀ 0 = 0 ∧ risDenConst net v₀ w₀ 0 = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [risDenMatrix_def, hErase0, Finset.sum_empty, zero_add]
      ext i j; fin_cases i; fin_cases j; simp [net, risUeChannel_apply, hRisUeNorm]
    · rw [risDenVec_def, hErase0, Finset.sum_empty]
    · rw [risDenConst_def, hErase0, Finset.sum_empty, zero_add]
  have hQuad1 : (star (WithLp.toLp 2 α₁).ofLp ⬝ᵥ
        (risDenMatrix net v₀ w₀ 0 *ᵥ (WithLp.toLp 2 α₁).ofLp)).re +
      2 * (⟪risDenVec net v₀ w₀ 0, WithLp.toLp 2 α₁⟫_ℂ).re = 4⁻¹ := by
    rw [hDen0.1, hDen0.2.1]; simp [α₁, dotProduct]; norm_num
  have hϑ0 : ϑ₀ = fun _ ↦ 0 := by
    ext k; have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    rw [hk]; simp [ϑ₀, canonicalStaticRisSlacks_def, α₀, hDen0.2.1, dotProduct]
  have hϑ1 : ϑ₁ = fun _ ↦ 4⁻¹ := by
    ext k; have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    rw [hk]; exact hQuad1
  have hNumVec0 : risNumVec net v₀ w₀ 0 = WithLp.toLp 2 (fun _ ↦ (1 : ℂ)) := by
    ext n; fin_cases n
    change ⟪directChannel net.zeta0 net.eps0 v₀ (net.ueLoc 0) (net.g0 0), w₀ 0⟫_ℂ *
      risLinkVec net v₀ w₀ 0 0 0 = 1
    rw [hDir0]
    simp [risLinkVec_def, risUeChannel_apply, uavRisChannel_apply, w₀, net, hv0Ris, hRisUeNorm,
      PiLp.inner_apply]
  have hNumConst0 : risNumConst net v₀ w₀ 0 = 16⁻¹ := by
    rw [risNumConst_def, hDir0]; simp [w₀, PiLp.inner_apply]; norm_num
  have hFq1 : FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v₀ w₀ 0))
        (WithLp.toLp 2 α₁)) 0
      (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v₀ w₀ 0))
        (WithLp.toLp 2 α₀)) = 0 := by
    have hzero : WithLp.toLp 2 α₀ = 0 := by ext i; rfl
    rw [hzero, map_zero]; simp [FQua_apply, Optimization.negNormSqMajorant_apply]
  let τ : ℝ := Real.log (33 / 16) - 4⁻¹
  have hTauGt : staticMinRate net ⟨v₀, w₀, α₀⟩ < τ := by
    rw [hMin0]
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 33 / 17)
    have hdiv : Real.log (33 / 16) - Real.log (1 + 16⁻¹) = Real.log (33 / 17) := by
      rw [show (1 + 16⁻¹ : ℝ) = 17 / 16 by norm_num, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    dsimp only [τ]; linarith
  have hBad1 : ¬ IsStaticRisStep net v₀ w₀ α₀ ϑ₀ α₁ γStar τ := by
    intro hStep
    rw [isStaticRisStep_iff, isStaticRisApproxFeasible_iff] at hStep
    have hle := hStep.1.2.2.2.2.2.1 0
    rw [hQuad1] at hle
    have hγ : γStar 0 = 16⁻¹ := hSinr0
    linarith
  have hBad2 : ¬ IsStaticRisStep net v₀ w₀ α₁ γStar α₁ γStar (staticMinRate net ⟨v₀, w₀, α₁⟩) := by
    intro hStep
    rw [isStaticRisStep_iff, isStaticRisApproxFeasible_iff] at hStep
    have hle := hStep.1.2.2.2.2.2.1 0
    rw [hQuad1] at hle
    have hγ : γStar 0 = 16⁻¹ := hSinr0
    linarith
  have hGood : IsStaticRisStep net v₀ w₀ α₀ ϑ₀ α₁ ϑ₁ τ := by
    rw [isStaticRisStep_iff, isStaticRisApproxFeasible_iff]
    refine ⟨⟨fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ _ ↦ by norm_num [α₁, net],
      fun k ↦ by have hk := Fin.eq_zero k; rw [hk, hDen0.2.2, hϑ1]; norm_num,
      fun k ↦ by
        have hk := Fin.eq_zero k; rw [hk]; dsimp only
        rw [hFq1, hDen0.2.1, hDen0.2.2, hNumVec0, hNumConst0, add_zero]
        simp only [α₁, PiLp.inner_apply, RCLike.inner_apply']
        norm_num,
      fun k ↦ by
        have hk := Fin.eq_zero k; rw [hk]; dsimp only [τ]
        rw [hFq1, hDen0.2.1, hDen0.2.2, hNumVec0, hNumConst0, hϑ0, hϑ1, add_zero]
        simp only [α₁, Optimization.logLinearMajorant_apply, PiLp.inner_apply, RCLike.inner_apply']
        norm_num,
      fun k ↦ by
        have hk := Fin.eq_zero k; rw [hk, hQuad1, hϑ1],
      by rw [← staticRisPower_eq_quad net v₀ w₀ α₁ (by norm_num [net]), staticRisPower_def]
         simp [net, α₁, w₀, uavRisChannel_apply, hv0Ris]; norm_num⟩, hTauGt.le⟩
  have hSelf : IsStaticRisStep net v₀ w₀ α₁ ϑ₁ α₁ ϑ₁ (staticMinRate net ⟨v₀, w₀, α₁⟩) :=
    staticRisStep_self hWell hFeas₁
  exact ⟨net, v₀, w₀, α₀, α₁, γStar, ϑ₀, ϑ₁, τ, hWell, hFeas₀, hFeas₁, rfl, rfl, rfl,
    hTauGt, hBad1, hGood, hBad2, hSelf⟩

end Witnesses

end Papers.arxiv_2306_14008

end
