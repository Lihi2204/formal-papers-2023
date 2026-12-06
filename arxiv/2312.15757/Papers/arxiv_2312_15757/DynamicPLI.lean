module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15757.DiscretePLI

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamically Resized Algorithm 3 (`PLI`) Driver (`L518`–`574`)

This module formalizes the natively dynamically-dimensioned Algorithm 3 (`PLI`) state and loop
from Sections 4.B.3–4.C (`L518`–`574`) of Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture
Design for Near-Field Communications"* (`arXiv:2312.15757v1`), in which the analog precoder
`P ∈ ℂ^{M_t × T_s}` and baseband beamformers `W_k ∈ ℂ^{T_s × M_r}` explicitly resize their matrix
dimensions to `T_s = activeStreamCount sel` at every inner iteration, together with exact
bisimulation against the ambient `PliState` driver in `DiscretePLI.lean`.

## Main declarations

- **Dynamic state & prefix resizing**: `DynamicPliState`, `resizeAnalogPrefix`,
  `resizeBasebandPrefix`.
- **Dynamic Algorithm 3 updates**: `pliDynZStep`, `pliDynGammaStep`, `pliDynBeamformerStep`,
  `pliDynBisectionBeamformerStep`, `pliDynAnalogStep`, `pliDynBasebandStep`, `pliDynInnerStep`,
  `pliDynInnerStepBisection`, `pliDynInnerLoop`, `pliDynOuterStep`, `runDynPli`.
- **Invariants, penalty schedule & extraction**: `pliDynInnerStep_invariants`,
  `pliDynInnerStepBisection_invariants`, `runDynPli_invariants`, `runDynPli_penalty_iterate`,
  `extractDynDiscreteHybrid`, `extractDynDiscreteHybrid_of_residual_zero`.
- **Exact ambient bisimulation**: `DynamicPliState.toPliState`,
  `toPliState_pliDynInnerStep`, `toPliState_pliDynInnerStepBisection`,
  `toPliState_pliDynInnerLoop`, `toPliState_runDynPli`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Dynamically Dimensioned State and Prefix Resizing (`L518`–`546`) -/

section DynamicStateAndSteps

/-- Dynamically sized iterates of Algorithm 3 (`PLI`, `L518`–`573`), where the analog precoder
`P ∈ ℂ^{M_t × T_s}` and baseband beamformers `W_k ∈ ℂ^{T_s × M_r}` are dimensioned directly at
the active RF-chain count `T_s = activeStreamCount sel`. -/
@[nolint defsWithUnderscore]
structure DynamicPliState (K mr mt : ℕ) where
  /-- Auxiliary fully-digital beamformer matrices `Wbar_k ∈ ℂ^{M_t × M_r}`. -/
  Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ
  /-- Auxiliary weight matrices `Γ_k ∈ ℂ^{M_r × M_r}`. -/
  Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ
  /-- Linear receive combiner matrices `Z_k ∈ ℂ^{M_r × M_r}`. -/
  Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ
  /-- Binary stream-selection profiles `T_k = diag(sel k)`. -/
  sel : Fin K → Fin mr → Fin 2
  /-- Discrete double-phase analog beamformer `P ∈ ℂ^{M_t × activeStreamCount sel}`. -/
  P : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ
  /-- Baseband digital beamformer matrices `W_k ∈ ℂ^{activeStreamCount sel × M_r}`. -/
  W : Fin K → Matrix (Fin (activeStreamCount sel)) (Fin mr) ℂ
  /-- Penalty scaling parameter `ϱ`. -/
  rho : ℝ

attribute [nolint defsWithUnderscore] DynamicPliState.Wbar DynamicPliState.Γ DynamicPliState.Z
  DynamicPliState.sel DynamicPliState.P DynamicPliState.W DynamicPliState.rho

/-- Resizes an `M_t × T_old` analog matrix to `M_t × T_new`, preserving the leading columns and
padding any newly added columns with `2 = 1 + 1 ∈ Φ_3(D)`. -/
@[nolint defsWithUnderscore]
def resizeAnalogPrefix {mt Ts_old Ts_new : ℕ} (P : Matrix (Fin mt) (Fin Ts_old) ℂ) :
    Matrix (Fin mt) (Fin Ts_new) ℂ :=
  Matrix.of fun m r ↦ if h : r.1 < Ts_old then P m ⟨r.1, h⟩ else 2

theorem resizeAnalogPrefix_def {mt Ts_old Ts_new : ℕ} (P : Matrix (Fin mt) (Fin Ts_old) ℂ) :
    resizeAnalogPrefix P =
      (Matrix.of fun m (r : Fin Ts_new) ↦
        if h : r.1 < Ts_old then P m ⟨r.1, h⟩ else 2) := by rfl

/-- Resizes a `T_old × M_r` baseband matrix to `T_new × M_r`, forming `\tilde{w}_{j,k,T_s}`
(`L527`): truncates to the leading `T_new` rows when `T_new ≤ T_old` and zero-pads otherwise. -/
@[nolint defsWithUnderscore]
def resizeBasebandPrefix {Ts_old Ts_new mr : ℕ} (W : Matrix (Fin Ts_old) (Fin mr) ℂ) :
    Matrix (Fin Ts_new) (Fin mr) ℂ :=
  Matrix.of fun r j ↦ if h : r.1 < Ts_old then W ⟨r.1, h⟩ j else 0

theorem resizeBasebandPrefix_def {Ts_old Ts_new mr : ℕ}
    (W : Matrix (Fin Ts_old) (Fin mr) ℂ) :
    resizeBasebandPrefix W =
      (Matrix.of fun (r : Fin Ts_new) j ↦
        if h : r.1 < Ts_old then W ⟨r.1, h⟩ j else 0) := by rfl

/-- Step 4 of Algorithm 3 (`L565`) on `DynamicPliState`: MMSE combiner `Z_k` via Eq. `(35)`. -/
@[nolint defsWithUnderscore]
def pliDynZStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq : ℝ) (st : DynamicPliState K mr mt) : DynamicPliState K mr mt :=
  { st with Z := fun k ↦ optimalCombiner H st.Wbar st.sel σSq k }

/-- Step 5 of Algorithm 3 (`L566`) on `DynamicPliState`: weight matrix `Γ_k` via Eq. `(36)`. -/
@[nolint defsWithUnderscore]
def pliDynGammaStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq μ : ℝ) (st : DynamicPliState K mr mt) : DynamicPliState K mr mt :=
  { st with Γ := fun k ↦ optimalWeightMatrix μ (mseMatrix H st.Wbar st.sel σSq k (st.Z k)) }

/-- Step 6 of Algorithm 3 (`L567`) on `DynamicPliState` at fixed multiplier `ξ`: updates
`(Wbar, sel)` via Eqs. `(39)`–`(41)` and resizes `(P, W)` to `T_s = activeStreamCount selNext`.
-/
@[nolint defsWithUnderscore]
def pliDynBeamformerStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : DynamicPliState K mr mt) : DynamicPliState K mr mt :=
  let A_W := ∑ i : Fin K, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i
  let Wnext : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦ Matrix.of fun m j ↦
    pliOptimalStreamBeamformer A_W (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) st.rho ξ m
  let selNext : Fin K → Fin mr → Fin 2 := fun k j ↦
    let w :=
      pliOptimalStreamBeamformer A_W (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) st.rho ξ
    pliOptimalStreamSelection mt β μ pRF pA
      ((star w ⬝ᵥ (pliPenaltyGram A_W st.rho *ᵥ w)).re -
        2 * (star w ⬝ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j).re)
  { Wbar := Wnext
    Γ := st.Γ
    Z := st.Z
    sel := selNext
    P := resizeAnalogPrefix st.P
    W := fun k ↦ resizeBasebandPrefix (st.W k)
    rho := st.rho }

/-- Step 6 of Algorithm 3 (`L567`) on `DynamicPliState` driven by `nBis` iterations of Algorithm 1
(`runBisection`). -/
@[nolint defsWithUnderscore]
def pliDynBisectionBeamformerStep {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (μ β pRF pA pMax : ℝ)
    (nBis : ℕ) (stBis : BisectionState) (st : DynamicPliState K mr mt)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef) (hρ : 0 < st.rho) : DynamicPliState K mr mt :=
  let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
  let hP := pliPenaltyGram_posDef hA hρ
  let G : Matrix (Fin mt) (Fin mt) ℂ := hP.isHermitian.eigenvectorUnitary
  let J_eff : Fin mt → ℝ := hP.isHermitian.eigenvalues
  let y : Fin K → Fin mr → Fin mt → ℝ :=
    fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) i‖ ^ 2
  let ξ := (runBisection J_eff y β μ pRF pA pMax nBis stBis).midpoint
  pliDynBeamformerStep H μ β pRF pA ξ st

/-- Step 7 of Algorithm 3 (`L518`–`530`, `L568`) on `DynamicPliState`: solves continuous `(P3.5)`
and quantizes entrywise onto `Φ_3(D)` at exact dimension `M_t × activeStreamCount st.sel`. -/
@[nolint defsWithUnderscore]
def pliDynAnalogStep {K mr mt : ℕ} (D : ℕ)
    (st : DynamicPliState K mr mt) : DynamicPliState K mr mt :=
  { st with P := quantizeAnalogMatrix D (pliContinuousAnalogMinimizer st.Wbar st.sel st.W) }

/-- Step 8 of Algorithm 3 (`L537`–`546`, `L569`) on `DynamicPliState`: baseband pseudoinverse
update `W_k ∈ ℂ^{activeStreamCount st.sel × M_r}` via Eq. `(46)`. -/
@[nolint defsWithUnderscore]
def pliDynBasebandStep {K mr mt : ℕ}
    (st : DynamicPliState K mr mt) : DynamicPliState K mr mt :=
  { st with W := fun k ↦ pliOptimalBasebandMatrix st.P st.sel st.Wbar k }

/-- Complete dynamically resized inner-layer sweep of Algorithm 3 (`L565`–`569`) at fixed `ξ`. -/
@[nolint defsWithUnderscore]
def pliDynInnerStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : DynamicPliState K mr mt) : DynamicPliState K mr mt :=
  pliDynBasebandStep (pliDynAnalogStep D
    (pliDynBeamformerStep H μ β pRF pA ξ (pliDynGammaStep H σSq μ (pliDynZStep H σSq st))))

/-- Complete dynamically resized inner-layer sweep of Algorithm 3 (`L565`–`569`) using
Algorithm 1 (`runBisection`). -/
@[nolint defsWithUnderscore]
def pliDynInnerStepBisection {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : DynamicPliState K mr mt) (hρ : 0 < st.rho) :
    DynamicPliState K mr mt :=
  let st₂ := pliDynGammaStep H σSq μ (pliDynZStep H σSq st)
  have hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  pliDynBasebandStep (pliDynAnalogStep D
    (pliDynBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ hρ))

/-- `nInner` dynamically resized inner iterations of Algorithm 3 (`L564`–`570`). -/
@[nolint defsWithUnderscore]
def pliDynInnerLoop {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) : ℕ → DynamicPliState K mr mt → DynamicPliState K mr mt
  | 0, st => st
  | n + 1, st => pliDynInnerLoop H D σSq μ β pRF pA ξ n (pliDynInnerStep H D σSq μ β pRF pA ξ st)

theorem pliDynInnerLoop_zero {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : DynamicPliState K mr mt) :
    pliDynInnerLoop H D σSq μ β pRF pA ξ 0 st = st := by rfl

theorem pliDynInnerLoop_succ {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (n : ℕ) (st : DynamicPliState K mr mt) :
    pliDynInnerLoop H D σSq μ β pRF pA ξ (n + 1) st =
      pliDynInnerLoop H D σSq μ β pRF pA ξ n
        (pliDynInnerStep H D σSq μ β pRF pA ξ st) := by rfl

/-- Outer-layer penalty scaling update `ϱ ↦ c̄ ϱ` in Eq. `(47)` (`L571`) on `DynamicPliState`. -/
@[nolint defsWithUnderscore]
def pliDynOuterStep {K mr mt : ℕ} (cBar : ℝ) (st : DynamicPliState K mr mt) :
    DynamicPliState K mr mt :=
  { st with rho := cBar * st.rho }

theorem pliDynOuterStep_def {K mr mt : ℕ} (cBar : ℝ) (st : DynamicPliState K mr mt) :
    pliDynOuterStep cBar st = { st with rho := cBar * st.rho } := by rfl

/-- Full two-layer dynamically resized Algorithm 3 (`PLI`, `L562`–`574`). -/
@[nolint defsWithUnderscore]
def runDynPli {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner : ℕ) :
    ℕ → DynamicPliState K mr mt → DynamicPliState K mr mt
  | 0, st => st
  | n + 1, st =>
      runDynPli H D σSq μ β pRF pA ξ cBar nInner n
        (pliDynOuterStep cBar (pliDynInnerLoop H D σSq μ β pRF pA ξ nInner st))

theorem runDynPli_zero {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner : ℕ) (st : DynamicPliState K mr mt) :
    runDynPli H D σSq μ β pRF pA ξ cBar nInner 0 st = st := by rw [runDynPli]

theorem runDynPli_succ {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner n : ℕ) (st : DynamicPliState K mr mt) :
    runDynPli H D σSq μ β pRF pA ξ cBar nInner (n + 1) st =
      runDynPli H D σSq μ β pRF pA ξ cBar nInner n
        (pliDynOuterStep cBar (pliDynInnerLoop H D σSq μ β pRF pA ξ nInner st)) := by
  rw [runDynPli]

end DynamicStateAndSteps

/-! ### 2. Invariants, Penalty Schedule, and Direct `(P1)` Extraction -/

section DynamicInvariantsAndExtraction

private lemma pliDynInnerLoop_rho_eq {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (nInner : ℕ) (st : DynamicPliState K mr mt) :
    (pliDynInnerLoop H D σSq μ β pRF pA ξ nInner st).rho = st.rho := by
  induction nInner generalizing st with
  | zero => rfl
  | succ n ih => exact ih _

/-- **Outer penalty schedule across `runDynPli` (Eq. `(47)`)**: after `nOuter` outer iterations,
`ϱ_n = c̄^n ϱ_0 > 0`. -/
theorem runDynPli_penalty_iterate {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (hc0 : 0 < cBar)
    (nInner nOuter : ℕ) (st : DynamicPliState K mr mt) (hρ : 0 < st.rho) :
    (runDynPli H D σSq μ β pRF pA ξ cBar nInner nOuter st).rho = cBar ^ nOuter * st.rho ∧
      0 < (runDynPli H D σSq μ β pRF pA ξ cBar nInner nOuter st).rho := by
  induction nOuter generalizing st with
  | zero => rw [runDynPli_zero]; simp [hρ]
  | succ n ih =>
      rw [runDynPli_succ]
      let st1 := pliDynOuterStep cBar (pliDynInnerLoop H D σSq μ β pRF pA ξ nInner st)
      have hρ1_eq : st1.rho = cBar * st.rho := by
        dsimp only [st1, pliDynOuterStep]; rw [pliDynInnerLoop_rho_eq]
      obtain ⟨heq, hpos⟩ := ih st1 (by rw [hρ1_eq]; exact mul_pos hc0 hρ)
      refine ⟨?_, hpos⟩
      rw [heq, hρ1_eq, pow_succ']; ring

/-- **Inner-layer structural invariants of `pliDynInnerStep`**: yields `IsDiscreteDoublePhase D P`
and column masking `W_k T_k = W_k` at exact dynamic dimension `activeStreamCount sel`. -/
theorem pliDynInnerStep_invariants {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : DynamicPliState K mr mt) :
    let st' := pliDynInnerStep H D σSq μ β pRF pA ξ st
    IsDiscreteDoublePhase D st'.P ∧
      ∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k := by
  dsimp only [pliDynInnerStep, pliDynBasebandStep, pliDynAnalogStep]
  exact ⟨isDiscreteDoublePhase_quantizeAnalogMatrix D _,
    fun k ↦ pliOptimalBasebandMatrix_mul_binaryDiagMatrix _ _ _ k⟩

/-- **Inner-layer structural and weight-positivity invariants of `pliDynInnerStepBisection`**. -/
theorem pliDynInnerStepBisection_invariants {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (D : ℕ) {σSq μ : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : DynamicPliState K mr mt) (hρ : 0 < st.rho) :
    let st' := pliDynInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ
    IsDiscreteDoublePhase D st'.P ∧
      (∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k) ∧
      (∀ k : Fin K, (st'.Γ k).PosDef) := by
  dsimp only [pliDynInnerStepBisection, pliDynBasebandStep, pliDynAnalogStep,
    pliDynBisectionBeamformerStep, pliDynBeamformerStep, pliDynGammaStep, pliDynZStep]
  refine ⟨isDiscreteDoublePhase_quantizeAnalogMatrix D _,
    fun k ↦ pliOptimalBasebandMatrix_mul_binaryDiagMatrix _ _ _ k, fun k ↦ ?_⟩
  exact optimalWeightMatrix_posDef hμ
    (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))

/-- **Full-algorithm invariants of `runDynPli` for `1 ≤ nInner, 1 ≤ nOuter`**. -/
theorem runDynPli_invariants {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) {nInner : ℕ} (hnI : 1 ≤ nInner) :
    ∀ {nOuter : ℕ}, 1 ≤ nOuter → ∀ st : DynamicPliState K mr mt,
      let st' := runDynPli H D σSq μ β pRF pA ξ cBar nInner nOuter st
      IsDiscreteDoublePhase D st'.P ∧
        ∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k := by
  have hloop : ∀ {m : ℕ}, 1 ≤ m → ∀ s : DynamicPliState K mr mt,
      let s' := pliDynInnerLoop H D σSq μ β pRF pA ξ m s
      IsDiscreteDoublePhase D s'.P ∧
        ∀ k : Fin K, s'.W k * binaryDiagMatrix (s'.sel k) = s'.W k := by
    intro m hm s
    induction m generalizing s with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero =>
            rw [pliDynInnerLoop_succ, pliDynInnerLoop_zero]
            exact pliDynInnerStep_invariants H D σSq μ β pRF pA ξ s
        | succ k' =>
            rw [pliDynInnerLoop_succ]
            exact ih (by omega) _
  intro nOuter hnO st
  induction nOuter generalizing st with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero =>
          rw [runDynPli_succ, runDynPli_zero]
          exact hloop hnI st
      | succ n' =>
          rw [runDynPli_succ]
          exact ih (by omega) _

/-- **Direct `(P1)` discrete hybrid extraction from `DynamicPliState`**: since `st.P` and `st.W`
are already dimensioned at `activeStreamCount st.sel`, scalar power normalization yields a
`HybridFeasible mtRF pMax true D st.sel st.P W_feas` tuple with no prefix truncation needed. -/
theorem extractDynDiscreteHybrid {K mr mt : ℕ} (mtRF : ℕ) (pMax : ℝ) (D : ℕ)
    (st : DynamicPliState K mr mt) (hTs_rf : activeStreamCount st.sel ≤ mtRF)
    (hdisc : IsDiscreteDoublePhase D st.P) (hpMax : 0 ≤ pMax) :
    let P_hyb := totalTransmitPower (fun k ↦ st.P * st.W k * binaryDiagMatrix (st.sel k))
    let α : ℝ := if P_hyb ≤ pMax then 1 else Real.sqrt (pMax / P_hyb)
    let W_feas : Fin K → Matrix (Fin (activeStreamCount st.sel)) (Fin mr) ℂ :=
      fun k ↦ (α : ℂ) • st.W k
    HybridFeasible mtRF pMax true D st.sel st.P W_feas ∧
      (P_hyb ≤ pMax → ∀ k : Fin K, W_feas k = st.W k) := by
  dsimp only
  let P_hyb := totalTransmitPower (fun k ↦ st.P * st.W k * binaryDiagMatrix (st.sel k))
  let α : ℝ := if P_hyb ≤ pMax then 1 else Real.sqrt (pMax / P_hyb)
  let W_feas : Fin K → Matrix (Fin (activeStreamCount st.sel)) (Fin mr) ℂ :=
    fun k ↦ (α : ℂ) • st.W k
  have hpow :
      totalTransmitPower (fun k ↦ st.P * W_feas k * binaryDiagMatrix (st.sel k)) ≤ pMax := by
    by_cases hleP : P_hyb ≤ pMax
    · have hα : α = 1 := by simp [α, hleP]
      have hW : W_feas = st.W := by
        funext k; dsimp only [W_feas]; rw [hα]; simp
      rw [hW]
      exact hleP
    · have hα : α = Real.sqrt (pMax / P_hyb) := by simp [α, hleP]
      have hgt : pMax < P_hyb := lt_of_not_ge hleP
      have hhyb_pos : 0 < P_hyb := lt_of_le_of_lt hpMax hgt
      have hdiv_nn : 0 ≤ pMax / P_hyb := div_nonneg hpMax hhyb_pos.le
      have hα_nn : 0 ≤ α := by rw [hα]; exact Real.sqrt_nonneg _
      have hα_sq : α ^ 2 = pMax / P_hyb := by rw [hα]; exact Real.sq_sqrt hdiv_nn
      have hsum : totalTransmitPower (fun k ↦ st.P * W_feas k * binaryDiagMatrix (st.sel k)) =
          α ^ 2 * P_hyb := by
        dsimp only [P_hyb]
        rw [totalTransmitPower_def, totalTransmitPower_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsm : st.P * W_feas k * binaryDiagMatrix (st.sel k) =
            (α : ℂ) • (st.P * st.W k * binaryDiagMatrix (st.sel k)) := by
          dsimp only [W_feas]
          rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_nn, mul_pow]
      rw [hsum, hα_sq, div_mul_cancel₀ _ hhyb_pos.ne']
  refine ⟨⟨hTs_rf, hpow, ?_⟩, fun hleP k ↦ ?_⟩
  · simp [hdisc]
  · change (α : ℂ) • st.W k = st.W k
    dsimp only [α]
    split_ifs with h
    · simp
    · exact absurd hleP h

/-- **Exact `(P1)`-objective preservation for `DynamicPliState` at zero penalty residual**. -/
theorem extractDynDiscreteHybrid_of_residual_zero {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (mtRF : ℕ) {pMax : ℝ} (σSq β pRF pA : ℝ)
    (D : ℕ) (st : DynamicPliState K mr mt) (hTs_rf : activeStreamCount st.sel ≤ mtRF)
    (hdisc : IsDiscreteDoublePhase D st.P)
    (hmask : ∀ k : Fin K, st.W k * binaryDiagMatrix (st.sel k) = st.W k)
    (hzero : ∑ k : Fin K, ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 = 0)
    (hpow : totalTransmitPower (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) ≤ pMax) :
    HybridFeasible mtRF pMax true D st.sel st.P st.W ∧
      (∀ k : Fin K, st.P * st.W k * binaryDiagMatrix (st.sel k) =
        st.Wbar k * binaryDiagMatrix (st.sel k)) ∧
      hybridObjective H (fun k ↦ st.P * st.W k * binaryDiagMatrix (st.sel k)) σSq β pRF pA
          (activeStreamCount st.sel) =
        hybridObjective H (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) σSq β pRF pA
          (activeStreamCount st.sel) := by
  have hmatch : ∀ k : Fin K, st.P * st.W k * binaryDiagMatrix (st.sel k) =
      st.Wbar k * binaryDiagMatrix (st.sel k) := by
    intro k
    have hk0 : ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 = 0 := by
      have hle_sum : ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg
          ‖st.Wbar i * binaryDiagMatrix (st.sel i) - st.P * st.W i‖) (Finset.mem_univ k)).trans
          hzero.le
      exact le_antisymm hle_sum (sq_nonneg _)
    have hsub0 : st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
    rw [Matrix.mul_assoc, hmask k]
    exact (sub_eq_zero.mp hsub0).symm
  have hfun : (fun k ↦ st.P * st.W k * binaryDiagMatrix (st.sel k)) =
      (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) := funext hmatch
  have hpow_hyb :
      totalTransmitPower (fun k ↦ st.P * st.W k * binaryDiagMatrix (st.sel k)) ≤ pMax := by
    rw [hfun]; exact hpow
  refine ⟨⟨hTs_rf, hpow_hyb, by simpa using hdisc⟩, hmatch, ?_⟩
  rw [hfun]

end DynamicInvariantsAndExtraction

/-! ### 3. Exact Bisimulation with Ambient `PliState` Driver -/

section AmbientBisimulation

/-- Embeds a `DynamicPliState K mr mt` into an ambient `PliState K mr mt Ts` whenever
`activeStreamCount st.sel ≤ Ts`. -/
@[expose, nolint defsWithUnderscore]
def DynamicPliState.toPliState {K mr mt Ts : ℕ} (st : DynamicPliState K mr mt) :
    PliState K mr mt Ts :=
  { Wbar := st.Wbar
    Γ := st.Γ
    Z := st.Z
    sel := st.sel
    P := pliAnalogExtend st.P
    W := fun k ↦ pliBasebandExtend (st.W k)
    rho := st.rho }

private lemma pliAnalogExtend_mul_pliBasebandExtend {mt Ts_act Ts mr : ℕ}
    (hle : Ts_act ≤ Ts) (P : Matrix (Fin mt) (Fin Ts_act) ℂ)
    (W : Matrix (Fin Ts_act) (Fin mr) ℂ) :
    (pliAnalogExtend P : Matrix (Fin mt) (Fin Ts) ℂ) *
      (pliBasebandExtend W : Matrix (Fin Ts) (Fin mr) ℂ) = P * W := by
  have htrail : ∀ (_ : Fin 1) (r : Fin Ts), Ts_act ≤ r.1 → ∀ j : Fin mr,
      (pliBasebandExtend W : Matrix (Fin Ts) (Fin mr) ℂ) r j = 0 :=
    fun _ r hr j ↦ pliBasebandExtend_trailing_zero W r hr j
  have hm := pliAnalogPrefix_mul_pliBasebandPrefix (K := 1) hle
    (pliAnalogExtend P) (fun _ ↦ pliBasebandExtend W) htrail 0
  have hP : pliAnalogPrefix hle (pliAnalogExtend P : Matrix (Fin mt) (Fin Ts) ℂ) = P :=
    pliAnalogPrefix_pliAnalogExtend hle P
  have hW : pliBasebandPrefix hle
      (fun (_ : Fin 1) ↦ (pliBasebandExtend W : Matrix (Fin Ts) (Fin mr) ℂ)) 0 = W := by
    ext r j
    simp [pliBasebandPrefix_apply, pliBasebandExtend_apply]
  rw [hP, hW] at hm
  exact hm.symm

private lemma pliBasebandPrefix_pliBasebandExtend {K Ts_old Ts_new Ts mr : ℕ}
    (hle : Ts_new ≤ Ts) (W : Fin K → Matrix (Fin Ts_old) (Fin mr) ℂ) (k : Fin K) :
    pliBasebandPrefix hle (fun i ↦ (pliBasebandExtend (W i) : Matrix (Fin Ts) (Fin mr) ℂ)) k =
      (resizeBasebandPrefix (W k) : Matrix (Fin Ts_new) (Fin mr) ℂ) := by
  ext r j
  rw [pliBasebandPrefix_apply, pliBasebandExtend_apply, resizeBasebandPrefix_def, Matrix.of_apply]
  rfl

private lemma pliMatchedVec_toPliState {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (st : DynamicPliState K mr mt)
    (hle : activeStreamCount st.sel ≤ Ts)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (rho : ℝ) (k : Fin K) (j : Fin mr) :
    pliMatchedVec H Z Γ (st.toPliState : PliState K mr mt Ts).P
        (st.toPliState : PliState K mr mt Ts).W rho k j =
      pliMatchedVec H Z Γ st.P st.W rho k j := by
  have hmul := pliAnalogExtend_mul_pliBasebandExtend hle st.P (st.W k)
  ext m
  rw [pliMatchedVec_apply, pliMatchedVec_apply]
  dsimp only [DynamicPliState.toPliState]
  rw [hmul]

/-- Whenever `K * mr ≤ Ts`, `pliInnerStep` guarantees vanishing trailing baseband rows beyond
`activeStreamCount st'.sel`. -/
theorem pliInnerStep_trailing_zero {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) (hTs : K * mr ≤ Ts) :
    let st' := pliInnerStep H D σSq μ β pRF pA ξ st
    ∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st'.sel ≤ r.1 →
      ∀ j : Fin mr, st'.W k r j = 0 := by
  let st₃ := pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))
  have hle : activeStreamCount st₃.sel ≤ Ts := (activeStreamCount_le st₃.sel).trans hTs
  dsimp only
  rw [pliInnerStep_eq_dynamic H D σSq μ β pRF pA ξ st hle]
  obtain ⟨hsel, _, _, htrail⟩ := pliDynamicStep_invariants D st₃ hle
  intro k r hr j
  rw [hsel] at hr
  exact htrail k r hr j

/-- Whenever `K * mr ≤ Ts`, `pliInnerStepBisection` guarantees vanishing trailing baseband rows
beyond `activeStreamCount st'.sel`. -/
theorem pliInnerStepBisection_trailing_zero {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (D : ℕ) {σSq μ : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : PliState K mr mt Ts) (hρ : 0 < st.rho)
    (hTs : K * mr ≤ Ts) :
    let st' := pliInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ
    ∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st'.sel ≤ r.1 →
      ∀ j : Fin mr, st'.W k r j = 0 := by
  let st₂ := pliGammaStep H σSq μ (pliZStep H σSq st)
  have hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  let st₃ := pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ hρ
  have hle : activeStreamCount st₃.sel ≤ Ts := (activeStreamCount_le st₃.sel).trans hTs
  dsimp only
  rw [pliInnerStepBisection_eq_dynamic H D hσ hμ β pRF pA pMax nBis stBis st hρ hle]
  obtain ⟨hsel, _, _, htrail⟩ := pliDynamicStep_invariants D st₃ hle
  intro k r hr j
  rw [hsel] at hr
  exact htrail k r hr j

/-- **Structural invariants of `pliInnerLoop` for `1 ≤ nInner`**: maintains
`IsDiscreteDoublePhase D P`, column masking `W_k T_k = W_k`, and (when `K * mr ≤ Ts`) vanishing
trailing rows beyond `activeStreamCount sel`. -/
theorem pliInnerLoop_invariants {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (hTs : K * mr ≤ Ts) :
    ∀ {nInner : ℕ}, 1 ≤ nInner → ∀ st : PliState K mr mt Ts,
      let st' := pliInnerLoop H D σSq μ β pRF pA ξ nInner st
      IsDiscreteDoublePhase D st'.P ∧
        (∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k) ∧
        (∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st'.sel ≤ r.1 →
          ∀ j : Fin mr, st'.W k r j = 0)
  | 0, h, _ => absurd h (by omega)
  | 1, _, st => by
      rw [pliInnerLoop_succ, pliInnerLoop_zero]
      exact ⟨(pliInnerStep_invariants H D σSq μ β pRF pA ξ st).1,
        (pliInnerStep_invariants H D σSq μ β pRF pA ξ st).2,
        pliInnerStep_trailing_zero H D σSq μ β pRF pA ξ st hTs⟩
  | n + 2, _, st => by
      rw [pliInnerLoop_succ]
      exact pliInnerLoop_invariants H D σSq μ β pRF pA ξ hTs (by omega : 1 ≤ n + 1) _

/-- **Full-algorithm structural invariants of `runPli` for `1 ≤ nInner, 1 ≤ nOuter`**: when
`K * mr ≤ Ts`, the output of `runPli` satisfies `IsDiscreteDoublePhase D P`, `W_k T_k = W_k`, and
vanishing trailing rows beyond `activeStreamCount sel`, ready for `extractDiscreteHybrid`. -/
theorem runPli_invariants {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) {nInner : ℕ} (hnI : 1 ≤ nInner) (hTs : K * mr ≤ Ts) :
    ∀ {nOuter : ℕ}, 1 ≤ nOuter → ∀ st : PliState K mr mt Ts,
      let st' := runPli H D σSq μ β pRF pA ξ cBar nInner nOuter st
      IsDiscreteDoublePhase D st'.P ∧
        (∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k) ∧
        (∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st'.sel ≤ r.1 →
          ∀ j : Fin mr, st'.W k r j = 0)
  | 0, h, _ => absurd h (by omega)
  | 1, _, st => by
      rw [runPli_succ, runPli_zero]
      exact pliInnerLoop_invariants H D σSq μ β pRF pA ξ hTs hnI st
  | n + 2, _, st => by
      rw [runPli_succ]
      exact runPli_invariants H D σSq μ β pRF pA ξ cBar hnI hTs (by omega : 1 ≤ n + 1) _

/-- Exact bisimulation of a single fixed-`ξ` inner sweep: when `K * mr ≤ Ts`, running
`pliDynInnerStep` on `st` and embedding via `toPliState` yields the exact same `PliState` as
running `pliInnerStep` on `st.toPliState`. -/
theorem toPliState_pliDynInnerStep {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : DynamicPliState K mr mt)
    (hle : activeStreamCount st.sel ≤ Ts) (hTs : K * mr ≤ Ts) :
    (pliDynInnerStep H D σSq μ β pRF pA ξ st).toPliState =
      pliInnerStep H D σSq μ β pRF pA ξ (st.toPliState : PliState K mr mt Ts) := by
  let st₂d := pliDynGammaStep H σSq μ (pliDynZStep H σSq st)
  let st₂a : PliState K mr mt Ts :=
    pliGammaStep H σSq μ (pliZStep H σSq (st.toPliState : PliState K mr mt Ts))
  have hst₂_Z : st₂a.Z = st₂d.Z := rfl
  have hst₂_Γ : st₂a.Γ = st₂d.Γ := rfl
  have hst₂_rho : st₂a.rho = st₂d.rho := rfl
  have hmatch : ∀ k j,
      pliMatchedVec H st₂d.Z st₂d.Γ st₂a.P st₂a.W st₂d.rho k j =
        pliMatchedVec H st₂d.Z st₂d.Γ st₂d.P st₂d.W st₂d.rho k j :=
    fun k j ↦ pliMatchedVec_toPliState H st hle st₂d.Z st₂d.Γ st₂d.rho k j
  let st₃d := pliDynBeamformerStep H μ β pRF pA ξ st₂d
  let st₃a : PliState K mr mt Ts := pliBeamformerStep H μ β pRF pA ξ st₂a
  have hWbar₃ : st₃a.Wbar = st₃d.Wbar := by
    funext k; ext m j
    simp only [st₃a, st₃d, pliBeamformerStep_Wbar, pliDynBeamformerStep, Matrix.of_apply,
      hst₂_Z, hst₂_Γ, hst₂_rho]
    rw [hmatch k j]
  have hsel₃ : st₃a.sel = st₃d.sel := by
    funext k j
    simp only [st₃a, st₃d, pliBeamformerStep_sel, pliDynBeamformerStep,
      hst₂_Z, hst₂_Γ, hst₂_rho]
    rw [hmatch k j]
  have hle₃ : activeStreamCount st₃a.sel ≤ Ts := (activeStreamCount_le st₃a.sel).trans hTs
  have hrhs : pliInnerStep H D σSq μ β pRF pA ξ (st.toPliState : PliState K mr mt Ts) =
      pliDynamicBasebandStep (pliDynamicAnalogStep D st₃a hle₃) hle₃ :=
    pliInnerStep_eq_dynamic H D σSq μ β pRF pA ξ st.toPliState hle₃
  rw [hrhs]
  have hP_dyn :
      (pliDynamicAnalogStep D st₃a hle₃).P =
        (pliAnalogExtend (pliDynAnalogStep D st₃d).P : Matrix (Fin mt) (Fin Ts) ℂ) := by
    rw [pliDynamicAnalogStep_P, pliDynamicAnalogMatrix_def]
    dsimp only [pliDynAnalogStep]
    have aux : ∀ (sel₁ sel₂ : Fin K → Fin mr → Fin 2)
        (hle₁ : activeStreamCount sel₁ ≤ Ts)
        (Wbar₁ Wbar₂ : Fin K → Matrix (Fin mt) (Fin mr) ℂ),
        sel₁ = sel₂ → Wbar₁ = Wbar₂ →
        (pliAnalogExtend (quantizeAnalogMatrix D (pliContinuousAnalogMinimizer Wbar₁ sel₁
          (pliBasebandPrefix hle₁
            (fun k ↦ (pliBasebandExtend (st.W k) : Matrix (Fin Ts) (Fin mr) ℂ))))) :
          Matrix (Fin mt) (Fin Ts) ℂ) =
        (pliAnalogExtend (quantizeAnalogMatrix D (pliContinuousAnalogMinimizer Wbar₂ sel₂
          (fun k ↦ (resizeBasebandPrefix (st.W k) :
            Matrix (Fin (activeStreamCount sel₂)) (Fin mr) ℂ)))) :
          Matrix (Fin mt) (Fin Ts) ℂ) := by
      rintro sel₁ _ hle₁ Wbar₁ _ rfl rfl
      have hW_eq : pliBasebandPrefix hle₁
          (fun k ↦ (pliBasebandExtend (st.W k) : Matrix (Fin Ts) (Fin mr) ℂ)) =
          fun k ↦ resizeBasebandPrefix (st.W k) :=
        funext fun k ↦ pliBasebandPrefix_pliBasebandExtend hle₁ st.W k
      rw [hW_eq]
    exact aux st₃a.sel st₃d.sel hle₃ st₃a.Wbar st₃d.Wbar hsel₃ hWbar₃
  ext k m j
  · exact (congrFun (congrFun (congrFun hWbar₃ k) m) j).symm
  · rfl
  · rfl
  · exact congrArg Fin.val (congrFun (congrFun hsel₃ k) m).symm
  · dsimp only [DynamicPliState.toPliState, pliDynInnerStep, pliDynBasebandStep]
    change (pliAnalogExtend (pliDynAnalogStep D st₃d).P : Matrix (Fin mt) (Fin Ts) ℂ) k m = _
    rw [← hP_dyn]
    rfl
  · have hW_rhs := pliDynamicBasebandStep_W (pliDynamicAnalogStep D st₃a hle₃) hle₃ k
    dsimp only [DynamicPliState.toPliState, pliDynInnerStep, pliDynBasebandStep]
    rw [hW_rhs, pliDynamicBasebandMatrix_def, hP_dyn]
    have auxW2 : ∀ (sel₁ sel₂ : Fin K → Fin mr → Fin 2)
        (hle₁ : activeStreamCount sel₁ ≤ Ts)
        (P₂ : Matrix (Fin mt) (Fin (activeStreamCount sel₂)) ℂ)
        (Wbar₁ Wbar₂ : Fin K → Matrix (Fin mt) (Fin mr) ℂ),
        sel₁ = sel₂ → Wbar₁ = Wbar₂ →
        (pliBasebandExtend (pliOptimalBasebandMatrix
          (pliAnalogPrefix hle₁ (pliAnalogExtend P₂ : Matrix (Fin mt) (Fin Ts) ℂ))
          sel₁ Wbar₁ k) : Matrix (Fin Ts) (Fin mr) ℂ) m j =
        (pliBasebandExtend (pliOptimalBasebandMatrix P₂ sel₂ Wbar₂ k) :
          Matrix (Fin Ts) (Fin mr) ℂ) m j := by
      rintro sel₁ _ hle₁ P₂ Wbar₁ _ rfl rfl
      rw [pliAnalogPrefix_pliAnalogExtend hle₁ P₂]
    exact (auxW2 st₃a.sel st₃d.sel hle₃ (pliDynAnalogStep D st₃d).P st₃a.Wbar st₃d.Wbar
      hsel₃ hWbar₃).symm
  · rfl

/-- Exact bisimulation of the Bisection-driven inner sweep when `K * mr ≤ Ts`. -/
theorem toPliState_pliDynInnerStepBisection {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (D : ℕ) {σSq μ : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : DynamicPliState K mr mt) (hρ : 0 < st.rho)
    (hle : activeStreamCount st.sel ≤ Ts) (hTs : K * mr ≤ Ts) :
    (pliDynInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ).toPliState =
      pliInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis
        (st.toPliState : PliState K mr mt Ts) hρ := by
  let st₂d := pliDynGammaStep H σSq μ (pliDynZStep H σSq st)
  let st₂a : PliState K mr mt Ts :=
    pliGammaStep H σSq μ (pliZStep H σSq (st.toPliState : PliState K mr mt Ts))
  have hΓ₂d : ∀ k : Fin K, (st₂d.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  have hΓ₂a : ∀ k : Fin K, (st₂a.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  have hmatch : ∀ k j,
      pliMatchedVec H st₂a.Z st₂a.Γ st₂a.P st₂a.W st₂a.rho k j =
        pliMatchedVec H st₂d.Z st₂d.Γ st₂d.P st₂d.W st₂d.rho k j :=
    fun k j ↦ pliMatchedVec_toPliState H st hle st₂d.Z st₂d.Γ st₂d.rho k j
  have hξ :
      (let hA := channelWeightGram_posSemidef H st₂a.Z st₂a.Γ hΓ₂a
       let hP := pliPenaltyGram_posDef hA hρ
       let G : Matrix (Fin mt) (Fin mt) ℂ := hP.isHermitian.eigenvectorUnitary
       let J_eff : Fin mt → ℝ := hP.isHermitian.eigenvalues
       let y : Fin K → Fin mr → Fin mt → ℝ :=
         fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st₂a.Z st₂a.Γ st₂a.P st₂a.W st₂a.rho k j) i‖ ^ 2
       (runBisection J_eff y β μ pRF pA pMax nBis stBis).midpoint) =
      (let hA := channelWeightGram_posSemidef H st₂d.Z st₂d.Γ hΓ₂d
       let hP := pliPenaltyGram_posDef hA hρ
       let G : Matrix (Fin mt) (Fin mt) ℂ := hP.isHermitian.eigenvectorUnitary
       let J_eff : Fin mt → ℝ := hP.isHermitian.eigenvalues
       let y : Fin K → Fin mr → Fin mt → ℝ :=
         fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st₂d.Z st₂d.Γ st₂d.P st₂d.W st₂d.rho k j) i‖ ^ 2
       (runBisection J_eff y β μ pRF pA pMax nBis stBis).midpoint) := by
    simp only [hmatch]
    rfl
  let ξ :=
    (let hA := channelWeightGram_posSemidef H st₂d.Z st₂d.Γ hΓ₂d
     let hP := pliPenaltyGram_posDef hA hρ
     let G : Matrix (Fin mt) (Fin mt) ℂ := hP.isHermitian.eigenvectorUnitary
     let J_eff : Fin mt → ℝ := hP.isHermitian.eigenvalues
     let y : Fin K → Fin mr → Fin mt → ℝ :=
       fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st₂d.Z st₂d.Γ st₂d.P st₂d.W st₂d.rho k j) i‖ ^ 2
     (runBisection J_eff y β μ pRF pA pMax nBis stBis).midpoint)
  have hlhs : pliDynInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ =
      pliDynInnerStep H D σSq μ β pRF pA ξ st := rfl
  have hρ₂a : 0 < st₂a.rho := hρ
  have hst₃_eq :
      pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂a hΓ₂a hρ₂a =
        pliBeamformerStep H μ β pRF pA ξ st₂a := by
    rw [pliBisectionBeamformerStep_def]
    dsimp only
    congr 1
  have hρ_a : 0 < (st.toPliState : PliState K mr mt Ts).rho := hρ
  have hrhs : pliInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis
        (st.toPliState : PliState K mr mt Ts) hρ_a =
      pliInnerStep H D σSq μ β pRF pA ξ (st.toPliState : PliState K mr mt Ts) := by
    rw [pliInnerStepBisection_def, pliInnerStep_def]
    dsimp only
    have hcongr : ∀ a b : PliState K mr mt Ts, a = b →
        (if hle : activeStreamCount a.sel ≤ Ts then
          pliDynamicBasebandStep (pliDynamicAnalogStep D a hle) hle
        else pliBasebandStep (pliAnalogStep D a)) =
        (if hle : activeStreamCount b.sel ≤ Ts then
          pliDynamicBasebandStep (pliDynamicAnalogStep D b hle) hle
        else pliBasebandStep (pliAnalogStep D b)) := by
      rintro a _ rfl; rfl
    exact hcongr _ _ hst₃_eq
  rw [hlhs]
  exact (toPliState_pliDynInnerStep H D σSq μ β pRF pA ξ st hle hTs).trans hrhs.symm

/-- Exact bisimulation of `pliDynInnerLoop` with `pliInnerLoop` whenever `K * mr ≤ Ts`. -/
theorem toPliState_pliDynInnerLoop {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (hTs : K * mr ≤ Ts) :
    ∀ (nInner : ℕ) (st : DynamicPliState K mr mt),
      activeStreamCount st.sel ≤ Ts →
      (pliDynInnerLoop H D σSq μ β pRF pA ξ nInner st).toPliState =
        pliInnerLoop H D σSq μ β pRF pA ξ nInner (st.toPliState : PliState K mr mt Ts) := by
  intro nInner
  induction nInner with
  | zero =>
      intro st _
      rw [pliDynInnerLoop_zero, pliInnerLoop_zero]
  | succ n ih =>
      intro st hle
      rw [pliDynInnerLoop_succ, pliInnerLoop_succ,
        ← toPliState_pliDynInnerStep H D σSq μ β pRF pA ξ st hle hTs]
      exact ih _ ((activeStreamCount_le _).trans hTs)

/-- Exact bisimulation of the full dynamically resized `runDynPli` with `runPli` whenever
`K * mr ≤ Ts`. -/
theorem toPliState_runDynPli {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner : ℕ) (hTs : K * mr ≤ Ts) :
    ∀ (nOuter : ℕ) (st : DynamicPliState K mr mt),
      activeStreamCount st.sel ≤ Ts →
      (runDynPli H D σSq μ β pRF pA ξ cBar nInner nOuter st).toPliState =
        runPli H D σSq μ β pRF pA ξ cBar nInner nOuter (st.toPliState : PliState K mr mt Ts)
  | 0, _, _ => by rw [runDynPli_zero, runPli_zero]
  | n + 1, st, hle => by
      rw [runDynPli_succ, runPli_succ]
      have hloop := toPliState_pliDynInnerLoop H D σSq μ β pRF pA ξ hTs nInner st hle
      have houter :
          (pliDynOuterStep cBar (pliDynInnerLoop H D σSq μ β pRF pA ξ nInner st)).toPliState =
            pliOuterStep cBar (pliInnerLoop H D σSq μ β pRF pA ξ nInner
              (st.toPliState : PliState K mr mt Ts)) := by
        rw [← hloop]
        rfl
      rw [← houter]
      exact toPliState_runDynPli H D σSq μ β pRF pA ξ cBar nInner hTs n _
        ((activeStreamCount_le _).trans hTs)

end AmbientBisimulation

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness instantiating `DynamicPliState`, `runDynPli_invariants`, and
`extractDynDiscreteHybrid_of_residual_zero` for `K = 2, M_r = 2, M_t = 4, M_t^{RF} = 2, D = 1`,
showing `activeStreamCount sel = 2` directly in the type of `P` and `W`. -/
theorem dynamicPliState_witness :
    let sel : Fin 2 → Fin 2 → Fin 2 := fun k j ↦ if k.1 = j.1 then 1 else 0
    let P : Matrix (Fin 4) (Fin (activeStreamCount sel)) ℂ :=
      Matrix.of fun m r ↦ if m.1 = r.1 then 2 else 0
    let W : Fin 2 → Matrix (Fin (activeStreamCount sel)) (Fin 2) ℂ := fun k ↦
      Matrix.of fun r j ↦ if k.1 = r.1 ∧ r.1 = j.1 then 1 else 0
    let Wbar : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun k ↦ P * W k
    let st : DynamicPliState 2 2 4 := ⟨Wbar, fun _ ↦ 1, fun _ ↦ 0, sel, P, W, 1⟩
    activeStreamCount st.sel = 2 ∧
      IsDiscreteDoublePhase 1 st.P ∧
      (∀ k, st.W k * binaryDiagMatrix (st.sel k) = st.W k) ∧
      HybridFeasible 2 8 true 1 st.sel st.P st.W := by
  dsimp only
  let sel : Fin 2 → Fin 2 → Fin 2 := fun k j ↦ if k.1 = j.1 then 1 else 0
  have hTs : activeStreamCount sel = 2 := by
    rw [activeStreamCount_def]
    simp [sel, Fin.sum_univ_two]
  let P : Matrix (Fin 4) (Fin (activeStreamCount sel)) ℂ :=
    Matrix.of fun m r ↦ if m.1 = r.1 then 2 else 0
  let W : Fin 2 → Matrix (Fin (activeStreamCount sel)) (Fin 2) ℂ := fun k ↦
    Matrix.of fun r j ↦ if k.1 = r.1 ∧ r.1 = j.1 then 1 else 0
  let Wbar : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun k ↦ P * W k
  let st : DynamicPliState 2 2 4 := ⟨Wbar, fun _ ↦ 1, fun _ ↦ 0, sel, P, W, 1⟩
  have hdisc : IsDiscreteDoublePhase 1 st.P := by
    refine ⟨Matrix.of fun _ _ ↦ 1,
      Matrix.of fun m r ↦ if m.1 = r.1 then 1 else -1, ?_, ?_, ?_⟩
    · intro m r
      exact ⟨⟨0, by decide⟩, by simp⟩
    · intro m r
      dsimp only [Matrix.of_apply]
      split_ifs
      · exact ⟨⟨0, by decide⟩, by simp⟩
      · exact ⟨⟨1, by decide⟩, by simp [Complex.exp_pi_mul_I]⟩
    · ext m r
      dsimp only [Matrix.add_apply, Matrix.of_apply, st, P]
      split_ifs <;> norm_num
  have hmask : ∀ k : Fin 2, st.W k * binaryDiagMatrix (st.sel k) = st.W k := by
    intro k
    ext r j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [binaryDiagMatrix_apply_same, st, W, sel, Matrix.of_apply]
      split_ifs with h1 h2
      · simp
      · exact False.elim (h2 (h1.1.trans h1.2))
      · simp
      · simp
    · intro c _ hcj
      rw [binaryDiagMatrix_apply_ne _ hcj, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hzero : ∑ k : Fin 2, ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmul : st.Wbar k * binaryDiagMatrix (st.sel k) = st.P * st.W k := by
      dsimp only [st, Wbar]
      rw [Matrix.mul_assoc, hmask k]
    simp [hmul]
  have hpow : totalTransmitPower (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) ≤ 8 := by
    rw [totalTransmitPower_def]
    have hk_le : ∀ k : Fin 2, ‖st.Wbar k * binaryDiagMatrix (st.sel k)‖ ^ 2 ≤ 4 := by
      intro k
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      have hnormsq : ∀ (m : Fin 4) (j : Fin 2),
          Complex.normSq ((st.Wbar k * binaryDiagMatrix (st.sel k)) m j) ≤
            if m.1 = k.1 ∧ j.1 = k.1 then (4 : ℝ) else 0 := by
        intro m j
        have heq : (st.Wbar k * binaryDiagMatrix (st.sel k)) m j =
            if m.1 = k.1 ∧ j.1 = k.1 then 2 else 0 := by
          have hmul : st.Wbar k * binaryDiagMatrix (st.sel k) = st.P * st.W k := by
            dsimp only [st, Wbar]; rw [Matrix.mul_assoc, hmask k]
          rw [hmul]
          simp only [st, P, W, Matrix.mul_apply, Matrix.of_apply]
          have hk : k.1 < activeStreamCount sel := by rw [hTs]; exact k.isLt
          rw [Finset.sum_eq_single ⟨k.1, hk⟩]
          · by_cases hm : m.1 = k.1 <;> by_cases hj : j.1 = k.1
            · simp [hm, hj]
            · have hkneq : k.1 ≠ j.1 := fun h ↦ hj h.symm
              simp [hm, hj, hkneq]
            · simp [hm, hj]
            · simp [hm, hj]
          · intro r _ hr
            have hne : k.1 ≠ r.1 := fun heq_r ↦ hr (Fin.ext heq_r.symm)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [heq]
        split_ifs
        · norm_num [Complex.normSq]
        · simp
      calc ∑ m : Fin 4, ∑ j : Fin 2,
              Complex.normSq ((st.Wbar k * binaryDiagMatrix (st.sel k)) m j)
          ≤ ∑ m : Fin 4, ∑ j : Fin 2, if m.1 = k.1 ∧ j.1 = k.1 then (4 : ℝ) else 0 :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ hnormsq m j
        _ = 4 := by
            fin_cases k <;> simp [Fin.sum_univ_four, Fin.sum_univ_two]
    rw [Fin.sum_univ_two]
    linarith [hk_le 0, hk_le 1]
  have hfeas := (extractDynDiscreteHybrid_of_residual_zero
    (fun _ ↦ (0 : Matrix (Fin 2) (Fin 4) ℂ)) 2 1 (1 / 2) 1 0 1 st
    (by rw [show st.sel = sel from rfl, hTs]) hdisc hmask hzero hpow).1
  exact ⟨hTs, hdisc, hmask, hfeas⟩

end Witness

end Papers.arxiv_2312_15757
