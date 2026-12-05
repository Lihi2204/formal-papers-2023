module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.Prop1WitnessMeasure
public import Papers.arxiv_2303_08164.StepErrorDecomposition

/-!
# Witness Process Dynamics, Box Invariance, and Headroom for Proposition 1

Constructs the concrete two-bus, two-DER (`n = 2, m = 2, d = 2`) closed-loop stochastic witness
process (`witSφ`, `witShat`, `witNu`, `witXi`, `witEtaLo`, `witEtaHi`, `witPe`, `witB`, `witAlpha`,
`witQ`) on `ℕ → WitTriple` from `Papers.arxiv_2303_08164.Prop1WitnessMeasure`, and establishes
its invariant box bounds, pre-measurement adaptedness, and Modification M3 headroom.

## Main declarations

- `Papers.arxiv_2303_08164.witSφ` (`witSφ_def`, `witSφ_apply`),
  `Papers.arxiv_2303_08164.witShatFun` (`witShatFun_def`, `witShatFun_true`,
  `witShatFun_false`), `Papers.arxiv_2303_08164.witNuFun` (`witNuFun_def`, `witNuFun_true`,
  `witNuFun_false`), `Papers.arxiv_2303_08164.witXiFun` (`witXiFun_def`, `witXiFun_true`,
  `witXiFun_false`): two-bus sensitivity matrix and branch realizations.
- `Papers.arxiv_2303_08164.witL` (`witL_def`, `witL_apply`),
  `Papers.arxiv_2303_08164.witU` (`witU_def`, `witU_apply`),
  `Papers.arxiv_2303_08164.witMu` (`witMu_def`, `witMu_apply`),
  `Papers.arxiv_2303_08164.witVStar` (`witVStar_def`, `witVStar_apply`),
  `Papers.arxiv_2303_08164.witQ₀` (`witQ₀_def`, `witQ₀_apply`),
  `Papers.arxiv_2303_08164.witGamma` (`witGamma_def`, `witGamma_apply`):
  box limits, operating-point parameters, initial setpoint, and Robbins–Monro step sizes.
- `Papers.arxiv_2303_08164.witEtaLo` (`witEtaLo_def`, `witEtaLo_apply`),
  `Papers.arxiv_2303_08164.witEtaHi` (`witEtaHi_def`, `witEtaHi_apply`),
  `Papers.arxiv_2303_08164.witNu` (`witNu_def`, `witNu_zero`, `witNu_succ`),
  `Papers.arxiv_2303_08164.witXi` (`witXi_def`, `witXi_apply`),
  `Papers.arxiv_2303_08164.witShat` (`witShat_def`, `witShat_apply`),
  `Papers.arxiv_2303_08164.witPe` (`witPe_def`, `witPe_zero`, `witPe_succ`),
  `Papers.arxiv_2303_08164.witB` (`witB_def`, `witB_zero`, `witB_succ`),
  `Papers.arxiv_2303_08164.witAlpha` (`witAlpha_def`, `witAlpha_zero`, `witAlpha_succ`),
  `Papers.arxiv_2303_08164.witStep` (`witStep_def`),
  `Papers.arxiv_2303_08164.witQ` (`witQ_zero`, `witQ_succ`):
  closed-loop stochastic controller iterates and auxiliary processes.
- `Papers.arxiv_2303_08164.wit_eta_bounds`, `Papers.arxiv_2303_08164.witNu_mem_nullSpace`,
  `Papers.arxiv_2303_08164.witNu_ne_zero`, `Papers.arxiv_2303_08164.witStep_eq_succ`,
  `Papers.arxiv_2303_08164.wit_m3_headroom`,
  `Papers.arxiv_2303_08164.witQ_abs_le_five_fourths`,
  `Papers.arxiv_2303_08164.witQ_mem_box`, `Papers.arxiv_2303_08164.witQ_stronglyAdapted`:
  Modification M2 shrink bounds, null-space excitation properties, Modification M3 headroom,
  invariant `[-5/4, 5/4]^2 ⊆ [-2, 2]^2` box bounds, and `witPreFiltration`-adaptedness.

## Source correspondence

Supporting closed-loop process construction and deterministic invariants for the non-vacuity
witness of repaired Proposition 1 (`\label{prop:convergence_results}`, lines 465–540) in
`ACC_2023_Extended_Voltage_control.tex` (`v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Two-Bus System Parameters and Closed-Loop Process Definitions -/

/-- True non-diagonal voltage sensitivity matrix `S_φ = !![1, 1 / 4; 0, 1]`. -/
@[expose] noncomputable def witSφ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 4], ![0, 1]]

/-- Definitional unfolding of `witSφ`. -/
theorem witSφ_def : witSφ = Matrix.of ![![1, 1 / 4], ![0, 1]] := by rfl

/-- Entrywise evaluation of `witSφ`. -/
@[simp, grind =]
theorem witSφ_apply (i j : Fin 2) :
    witSφ i j = (![![1, 1 / 4], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Rank-one sensitivity estimator realizations `Ŝ(true) = !![2, 0; 0, 0]` and
`Ŝ(false) = !![0, 1 / 2; 0, 2]`. -/
@[expose] noncomputable def witShatFun (b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if b then Matrix.of ![![2, 0], ![0, 0]] else Matrix.of ![![0, 1 / 2], ![0, 2]]

/-- Definitional unfolding of `witShatFun`. -/
theorem witShatFun_def :
    witShatFun = fun b : Bool ↦
      if b then Matrix.of ![![2, 0], ![0, 0]] else Matrix.of ![![0, 1 / 2], ![0, 2]] := by rfl

/-- Evaluation of `witShatFun` on `true`. -/
@[simp, grind =]
theorem witShatFun_true : witShatFun true = Matrix.of ![![2, 0], ![0, 0]] := by rfl

/-- Evaluation of `witShatFun` on `false`. -/
@[simp, grind =]
theorem witShatFun_false : witShatFun false = Matrix.of ![![0, 1 / 2], ![0, 2]] := by rfl

/-- Null-space excitation vectors `ν(true) = !₂[0, 1]` and `ν(false) = !₂[1, 0]`. -/
@[expose] noncomputable def witNuFun (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[0, 1] else !₂[1, 0]

/-- Definitional unfolding of `witNuFun`. -/
theorem witNuFun_def :
    witNuFun = fun b : Bool ↦ if b then !₂[0, 1] else !₂[1, 0] := by rfl

/-- Evaluation of `witNuFun` on `true`. -/
@[simp, grind =]
theorem witNuFun_true : witNuFun true = !₂[0, 1] := by rfl

/-- Evaluation of `witNuFun` on `false`. -/
@[simp, grind =]
theorem witNuFun_false : witNuFun false = !₂[1, 0] := by rfl

/-- Bounded zero-mean disturbance realizations `ξ(true) = !₂[1 / 4, 1 / 4]` and
`ξ(false) = !₂[-1 / 4, -1 / 4]`. -/
@[expose] noncomputable def witXiFun (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[1 / 4, 1 / 4] else !₂[-1 / 4, -1 / 4]

/-- Definitional unfolding of `witXiFun`. -/
theorem witXiFun_def :
    witXiFun = fun b : Bool ↦ if b then !₂[1 / 4, 1 / 4] else !₂[-1 / 4, -1 / 4] := by rfl

/-- Evaluation of `witXiFun` on `true`. -/
@[simp, grind =]
theorem witXiFun_true : witXiFun true = !₂[1 / 4, 1 / 4] := by rfl

/-- Evaluation of `witXiFun` on `false`. -/
@[simp, grind =]
theorem witXiFun_false : witXiFun false = !₂[-1 / 4, -1 / 4] := by rfl

/-- Lower reactive-power box bound `l = !₂[-2, -2]`. -/
@[expose] noncomputable def witL : EuclideanSpace ℝ (Fin 2) := !₂[-2, -2]

/-- Definitional unfolding of `witL`. -/
theorem witL_def : witL = !₂[-2, -2] := by rfl

/-- Coordinatewise evaluation of `witL`. -/
@[simp, grind =]
theorem witL_apply (i : Fin 2) : witL i = -2 := by fin_cases i <;> rfl

/-- Upper reactive-power box bound `u = !₂[2, 2]`. -/
@[expose] noncomputable def witU : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]

/-- Definitional unfolding of `witU`. -/
theorem witU_def : witU = !₂[2, 2] := by rfl

/-- Coordinatewise evaluation of `witU`. -/
@[simp, grind =]
theorem witU_apply (i : Fin 2) : witU i = 2 := by fin_cases i <;> rfl

/-- Constant operating-point voltage offset `μ = !₂[1, 1]`. -/
@[expose] noncomputable def witMu : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Definitional unfolding of `witMu`. -/
theorem witMu_def : witMu = !₂[1, 1] := by rfl

/-- Coordinatewise evaluation of `witMu`. -/
@[simp, grind =]
theorem witMu_apply (i : Fin 2) : witMu i = 1 := by fin_cases i <;> rfl

/-- Target voltage setpoint `v^* = !₂[1, 1]`. -/
@[expose] noncomputable def witVStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Definitional unfolding of `witVStar`. -/
theorem witVStar_def : witVStar = !₂[1, 1] := by rfl

/-- Coordinatewise evaluation of `witVStar`. -/
@[simp, grind =]
theorem witVStar_apply (i : Fin 2) : witVStar i = 1 := by fin_cases i <;> rfl

/-- Deterministic initial reactive-power setpoint `q₀ = !₂[-1 / 2, -1 / 2]`. -/
@[expose] noncomputable def witQ₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -1 / 2]

/-- Definitional unfolding of `witQ₀`. -/
theorem witQ₀_def : witQ₀ = !₂[-1 / 2, -1 / 2] := by rfl

/-- Coordinatewise evaluation of `witQ₀`. -/
@[simp, grind =]
theorem witQ₀_apply (i : Fin 2) : witQ₀ i = -1 / 2 := by fin_cases i <;> rfl

/-- Robbins–Monro step-size schedule `γ_k = 1 / (64 * (k + 1))`. -/
@[expose] noncomputable def witGamma (k : ℕ) : ℝ := 1 / (64 * ((k : ℝ) + 1))

/-- Definitional unfolding of `witGamma`. -/
theorem witGamma_def : witGamma = fun k : ℕ ↦ 1 / (64 * ((k : ℝ) + 1)) := by rfl

/-- Evaluation formula for `witGamma`. -/
@[simp, grind =]
theorem witGamma_apply (k : ℕ) : witGamma k = 1 / (64 * ((k : ℝ) + 1)) := by rfl

/-- Lower Modification M2 box-shrink perturbation `(1 / 4) * |witL i - q i|`. -/
@[expose] noncomputable def witEtaLo (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (1 / 4 : ℝ) * |witL i - q i|

/-- Definitional unfolding of `witEtaLo`. -/
theorem witEtaLo_def :
    witEtaLo = fun q : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i ↦ (1 / 4 : ℝ) * |witL i - q i| := by rfl

/-- Coordinatewise evaluation of `witEtaLo`. -/
@[simp, grind =]
theorem witEtaLo_apply (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    witEtaLo q i = (1 / 4 : ℝ) * |-2 - q i| := by
  simp [witEtaLo]

/-- Upper Modification M2 box-shrink perturbation `(1 / 4) * |witU i - q i|`. -/
@[expose] noncomputable def witEtaHi (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (1 / 4 : ℝ) * |witU i - q i|

/-- Definitional unfolding of `witEtaHi`. -/
theorem witEtaHi_def :
    witEtaHi = fun q : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i ↦ (1 / 4 : ℝ) * |witU i - q i| := by rfl

/-- Coordinatewise evaluation of `witEtaHi`. -/
@[simp, grind =]
theorem witEtaHi_apply (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    witEtaHi q i = (1 / 4 : ℝ) * |2 - q i| := by
  simp [witEtaHi]

/-- Null-space excitation direction process `ν_k(ω)`. -/
@[expose] noncomputable def witNu (k : ℕ) (ω : ℕ → WitTriple) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then !₂[0, 1] else witNuFun (ω (k - 1)).2.1

/-- Definitional unfolding of `witNu`. -/
theorem witNu_def :
    witNu = fun (k : ℕ) (ω : ℕ → WitTriple) ↦
      if k = 0 then !₂[0, 1] else witNuFun (ω (k - 1)).2.1 := by rfl

/-- Evaluation of `witNu` at step `0`. -/
@[simp, grind =]
theorem witNu_zero (ω : ℕ → WitTriple) : witNu 0 ω = !₂[0, 1] := by rfl

/-- Evaluation of `witNu` at step `k + 1`. -/
@[simp, grind =]
theorem witNu_succ (k : ℕ) (ω : ℕ → WitTriple) : witNu (k + 1) ω = witNuFun (ω k).2.1 := by rfl

/-- Step-`k` disturbance process `ξ_k(ω) = witXiFun (ω k).1`. -/
@[expose] noncomputable def witXi (k : ℕ) (ω : ℕ → WitTriple) : EuclideanSpace ℝ (Fin 2) :=
  witXiFun (ω k).1

/-- Definitional unfolding of `witXi`. -/
theorem witXi_def : witXi = fun (k : ℕ) (ω : ℕ → WitTriple) ↦ witXiFun (ω k).1 := by rfl

/-- Evaluation formula for `witXi`. -/
@[simp, grind =]
theorem witXi_apply (k : ℕ) (ω : ℕ → WitTriple) : witXi k ω = witXiFun (ω k).1 := by rfl

/-- Step-`k` sensitivity estimate process `Ŝ_k(ω) = witShatFun (ω k).2.1`. -/
@[expose] noncomputable def witShat (k : ℕ) (ω : ℕ → WitTriple) : Matrix (Fin 2) (Fin 2) ℝ :=
  witShatFun (ω k).2.1

/-- Definitional unfolding of `witShat`. -/
theorem witShat_def : witShat = fun (k : ℕ) (ω : ℕ → WitTriple) ↦ witShatFun (ω k).2.1 := by rfl

/-- Evaluation formula for `witShat`. -/
@[simp, grind =]
theorem witShat_apply (k : ℕ) (ω : ℕ → WitTriple) : witShat k ω = witShatFun (ω k).2.1 := by rfl

/-- Persistent-excitation toggle schedule `pe_k`: active (`false`) on odd steps `k ≥ 1`. -/
@[expose] noncomputable def witPe (k : ℕ) (_ω : ℕ → WitTriple) : Bool :=
  if k = 0 then true else k % 2 = 0

/-- Definitional unfolding of `witPe`. -/
theorem witPe_def :
    witPe = fun (k : ℕ) (_ω : ℕ → WitTriple) ↦ if k = 0 then true else decide (k % 2 = 0) := by rfl

/-- Evaluation of `witPe` at step `0`. -/
@[simp, grind =]
theorem witPe_zero (ω : ℕ → WitTriple) : witPe 0 ω = true := by rfl

/-- Evaluation of `witPe` at step `k + 1`. -/
@[simp, grind =]
theorem witPe_succ (k : ℕ) (ω : ℕ → WitTriple) :
    witPe (k + 1) ω = decide ((k + 1) % 2 = 0) := by rfl

/-- Deterministic null-space excitation amplitude bound `b_k(ω)`. -/
@[expose] noncomputable def witB (k : ℕ) (ω : ℕ → WitTriple) : ℝ :=
  if k = 0 then 0 else if witPe k ω then 0 else 1 / ((k : ℝ) + 1)

/-- Definitional unfolding of `witB`. -/
theorem witB_def :
    witB = fun (k : ℕ) (ω : ℕ → WitTriple) ↦
      if k = 0 then 0 else if witPe k ω then 0 else 1 / ((k : ℝ) + 1) := by rfl

/-- Evaluation of `witB` at step `0`. -/
@[simp, grind =]
theorem witB_zero (ω : ℕ → WitTriple) : witB 0 ω = 0 := by rfl

/-- Evaluation of `witB` at step `k + 1`. -/
@[simp, grind =]
theorem witB_succ (k : ℕ) (ω : ℕ → WitTriple) :
    witB (k + 1) ω =
      if (k + 1) % 2 = 0 then 0 else 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
  simp [witB]

/-- Random null-space excitation amplitude `α_k(ω)`. -/
@[expose] noncomputable def witAlpha (k : ℕ) (ω : ℕ → WitTriple) : ℝ :=
  if k = 0 then 0
  else if witPe k ω then 0
  else (if (ω (k - 1)).2.2 then (1 : ℝ) else -1) * (1 / ((k : ℝ) + 1))

/-- Definitional unfolding of `witAlpha`. -/
theorem witAlpha_def :
    witAlpha = fun (k : ℕ) (ω : ℕ → WitTriple) ↦
      if k = 0 then 0
      else if witPe k ω then 0
      else (if (ω (k - 1)).2.2 then (1 : ℝ) else -1) * (1 / ((k : ℝ) + 1)) := by rfl

/-- Evaluation of `witAlpha` at step `0`. -/
@[simp, grind =]
theorem witAlpha_zero (ω : ℕ → WitTriple) : witAlpha 0 ω = 0 := by rfl

/-- Evaluation of `witAlpha` at step `k + 1`. -/
@[simp, grind =]
theorem witAlpha_succ (k : ℕ) (ω : ℕ → WitTriple) :
    witAlpha (k + 1) ω =
      if (k + 1) % 2 = 0 then 0
      else (if (ω k).2.2 then (1 : ℝ) else -1) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
  simp [witAlpha]

/-- One-step transition map for the closed-loop witness trajectory `witQ`. -/
@[expose] noncomputable def witStep (k : ℕ) (p : WitTriple) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let v := linearVoltageMap witSφ (1 : Matrix (Fin 2) (Fin 2) ℝ) witMu q (witXiFun p.1)
  let α : ℝ :=
    if decide ((k + 1) % 2 = 0) then 0
    else (if p.2.2 then (1 : ℝ) else -1) * (1 / ((k + 1 : ℕ) + 1 : ℝ))
  onlineFeedbackNext (decide ((k + 1) % 2 = 0)) (witGamma (k + 1)) 0
    (witShatFun p.2.1) (witVStar - v) 0 q witL witU (witEtaLo q) (witEtaHi q) α (witNuFun p.2.1)

/-- Definitional unfolding of `witStep`. -/
theorem witStep_def :
    witStep = fun (k : ℕ) (p : WitTriple) (q : EuclideanSpace ℝ (Fin 2)) ↦
      let v := linearVoltageMap witSφ (1 : Matrix (Fin 2) (Fin 2) ℝ) witMu q (witXiFun p.1)
      let α : ℝ :=
        if decide ((k + 1) % 2 = 0) then 0
        else (if p.2.2 then (1 : ℝ) else -1) * (1 / ((k + 1 : ℕ) + 1 : ℝ))
      onlineFeedbackNext (decide ((k + 1) % 2 = 0)) (witGamma (k + 1)) 0
        (witShatFun p.2.1) (witVStar - v) 0 q witL witU (witEtaLo q) (witEtaHi q) α
        (witNuFun p.2.1) := by rfl

/-- Closed-loop reactive-power iterate sequence `q_k(ω)` for the Proposition 1 witness. -/
@[expose] noncomputable def witQ : ℕ → (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => witQ₀
  | k + 1, ω => witStep k (ω k) (witQ k ω)

/-- Initial value `witQ 0 ω = witQ₀`. -/
@[simp]
theorem witQ_zero (ω : ℕ → WitTriple) : witQ 0 ω = witQ₀ := by rfl

/-- Recursive update formula for `witQ (k + 1) ω`. -/
theorem witQ_succ (k : ℕ) (ω : ℕ → WitTriple) :
    witQ (k + 1) ω = witStep k (ω k) (witQ k ω) := by rfl

/-! ### 2. Box Bounds, Adaptedness, and Modification M3 Headroom -/

/-- Modification M2 shrink bounds `0 ≤ η ≤ (1 / 2) * |boundary - q|` for `witEtaLo` and
`witEtaHi`. -/
theorem wit_eta_bounds (q : EuclideanSpace ℝ (Fin 2)) :
    (∀ i, 0 ≤ witEtaLo q i ∧ witEtaLo q i ≤ (1 / 2 : ℝ) * |witL i - q i|) ∧
    (∀ i, 0 ≤ witEtaHi q i ∧ witEtaHi q i ≤ (1 / 2 : ℝ) * |witU i - q i|) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [witEtaLo_apply, witL_apply]
    exact ⟨by positivity, by nlinarith [abs_nonneg (-2 - q i)]⟩
  · simp only [witEtaHi_apply, witU_apply]
    exact ⟨by positivity, by nlinarith [abs_nonneg (2 - q i)]⟩

/-- Each excitation direction `witNuFun b` lies in `nullSpace (witShatFun b)`. -/
theorem witNu_mem_nullSpace (b : Bool) : witNuFun b ∈ nullSpace (witShatFun b) := by
  rw [mem_nullSpace_iff]
  ext i
  cases b <;> fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Each excitation direction `witNuFun b` is nonzero. -/
theorem witNu_ne_zero (b : Bool) : witNuFun b ≠ 0 := by
  cases b
  · intro h0; exact absurd (congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0) (by simp)
  · intro h0; exact absurd (congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0) (by simp)

/-- Controller recursion identity expressing `witQ (k + 1) ω` via `onlineFeedbackNext`. -/
theorem witStep_eq_succ (k : ℕ) (ω : ℕ → WitTriple) :
    witQ (k + 1) ω =
      onlineFeedbackNext (witPe (k + 1) ω) (witGamma (k + 1)) 0 (witShat k ω)
        (witVStar - linearVoltageMap witSφ (1 : Matrix (Fin 2) (Fin 2) ℝ) witMu
          (witQ k ω) (witXi k ω))
        0 (witQ k ω) witL witU (witEtaLo (witQ k ω)) (witEtaHi (witQ k ω))
        (witAlpha (k + 1) ω) (witNu (k + 1) ω) := by
  simp [witQ_succ, witStep]

private lemma witNuFun_abs_le (b : Bool) (i : Fin 2) : |witNuFun b i| ≤ 1 := by
  cases b <;> fin_cases i <;> norm_num

private lemma witGamma_succ_le (k : ℕ) : witGamma (k + 1) ≤ 1 / 128 := by
  rw [witGamma_apply]; push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Modification M3 headroom: whenever `‖q‖_∞ ≤ 5 / 4`, the perturbed increments
`modifiedStepTilde ± (γ_{k+1} * b_{k+1}) • ν_{k+1}` remain inside `[witL - q, witU - q]`. -/
theorem wit_m3_headroom (k : ℕ) (q : EuclideanSpace ℝ (Fin 2)) (p : WitTriple)
    (hq_abs : ∀ i : Fin 2, |q i| ≤ 5 / 4) :
    0 ≤ witB (k + 1) (fun _ ↦ p) ∧
    |witAlpha (k + 1) (fun _ ↦ p)| ≤ witB (k + 1) (fun _ ↦ p) ∧
    modifiedStepTilde (witGamma (k + 1)) 0 (witShatFun p.2.1)
      (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1)) 0 q witL witU
      (witEtaLo q) (witEtaHi q) +
      (witGamma (k + 1) * witB (k + 1) (fun _ ↦ p)) • witNuFun p.2.1 ∈
        reactivePowerBox (witL - q) (witU - q) ∧
    modifiedStepTilde (witGamma (k + 1)) 0 (witShatFun p.2.1)
      (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1)) 0 q witL witU
      (witEtaLo q) (witEtaHi q) -
      (witGamma (k + 1) * witB (k + 1) (fun _ ↦ p)) • witNuFun p.2.1 ∈
        reactivePowerBox (witL - q) (witU - q) := by
  have hq : q ∈ reactivePowerBox witL witU := by
    rw [mem_reactivePowerBox_iff]
    intro i; have hi := abs_le.mp (hq_abs i); simp; constructor <;> linarith
  have hb_nn : 0 ≤ witB (k + 1) (fun _ ↦ p) := by
    simp only [witB_succ]; split_ifs <;> positivity
  have hα_le : |witAlpha (k + 1) (fun _ ↦ p)| ≤ witB (k + 1) (fun _ ↦ p) := by
    simp only [witAlpha_succ, witB_succ]
    split_ifs
    · simp
    · rw [one_mul, abs_of_pos (by positivity)]
    · rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (by positivity)]
  have hw_shrunk := modifiedStepTilde_mem_shrunkBox (witGamma (k + 1)) 0 (witShatFun p.2.1)
    (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1)) 0 hq
    (by norm_num : (1 / 2 : ℝ) < 1) (wit_eta_bounds q).1 (wit_eta_bounds q).2
  have hpm : ∀ s ∈ ({1, -1} : Set ℝ),
      modifiedStepTilde (witGamma (k + 1)) 0 (witShatFun p.2.1)
        (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1)) 0 q witL witU
        (witEtaLo q) (witEtaHi q) +
        s • ((witGamma (k + 1) * witB (k + 1) (fun _ ↦ p)) • witNuFun p.2.1) ∈
          reactivePowerBox (witL - q) (witU - q) := by
    intro s hs
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hb_le : witB (k + 1) (fun _ ↦ p) ≤ 1 := by
      simp only [witB_succ]; split_ifs
      · norm_num
      · push_cast
        exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
    have hpert_le : ∀ i : Fin 2,
        |s * (witGamma (k + 1) * witB (k + 1) (fun _ ↦ p) * witNuFun p.2.1 i)| ≤ 1 / 128 :=
      fun i ↦ by
      have hγ_pos : 0 ≤ witGamma (k + 1) := by rw [witGamma_apply]; positivity
      calc |s * (witGamma (k + 1) * witB (k + 1) (fun _ ↦ p) * witNuFun p.2.1 i)|
          = |s| * (|witGamma (k + 1)| * |witB (k + 1) (fun _ ↦ p)| * |witNuFun p.2.1 i|) := by
              simp only [abs_mul, mul_assoc]
        _ ≤ 1 * ((1 / 128) * 1 * 1) := by
              rw [hs1, abs_of_nonneg hγ_pos, abs_of_nonneg hb_nn]
              gcongr
              · exact witGamma_succ_le k
              · exact witNuFun_abs_le p.2.1 i
        _ = 1 / 128 := by norm_num
    rw [mem_reactivePowerBox_iff]
    intro i
    have hw_i := (mem_reactivePowerBox_iff.mp hw_shrunk) i
    have hq_i := abs_le.mp (hq_abs i)
    have hηLo_ge : (3 / 16 : ℝ) ≤ witEtaLo q i := by
      rw [witEtaLo_apply, abs_of_nonpos (by linarith)]; linarith
    have hηHi_ge : (3 / 16 : ℝ) ≤ witEtaHi q i := by
      rw [witEtaHi_apply, abs_of_nonneg (by linarith)]; linarith
    have hp_i := abs_le.mp (hpert_le i)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hw_i ⊢
    constructor <;> linarith [hw_i.1, hw_i.2, hηLo_ge, hηHi_ge, hp_i.1, hp_i.2]
  refine ⟨hb_nn, hα_le, ?_, ?_⟩
  · simpa only [one_smul] using hpm 1 (by simp)
  · have hneg := hpm (-1) (by simp)
    rwa [neg_one_smul, ← sub_eq_add_neg] at hneg

private lemma witGradStep_bounds (q : EuclideanSpace ℝ (Fin 2)) (p : WitTriple)
    (hq_abs : ∀ j : Fin 2, |q j| ≤ 5 / 4) (i : Fin 2) :
    let g := (witShatFun p.2.1)ᵀ.toEuclideanLin
      (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1))
    |g i| ≤ 4 ∧ (q i ≤ -(7 / 8 : ℝ) → 0 ≤ g i) ∧ ((7 / 8 : ℝ) ≤ q i → g i ≤ 0) := by
  intro g
  have hq : ∀ j : Fin 2, -(5 / 4 : ℝ) ≤ q j ∧ q j ≤ 5 / 4 := fun j ↦ abs_le.mp (hq_abs j)
  have hxi : ∀ j : Fin 2, -(1 / 4 : ℝ) ≤ witXiFun p.1 j ∧ witXiFun p.1 j ≤ 1 / 4 :=
    fun j ↦ by cases p.1 <;> fin_cases j <;> norm_num
  cases h21 : p.2.1
  · fin_cases i
    · have heq : g 0 = 0 := by
        simp [g, h21, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      change |g 0| ≤ 4 ∧ (q 0 ≤ -(7 / 8 : ℝ) → 0 ≤ g 0) ∧ ((7 / 8 : ℝ) ≤ q 0 → g 0 ≤ 0)
      rw [heq]; norm_num
    · have heq : g 1 = -((1 / 2 : ℝ) * q 0 + (17 / 8 : ℝ) * q 1 +
          (1 / 2 : ℝ) * witXiFun p.1 0 + 2 * witXiFun p.1 1) := by
        simp [g, h21, linearVoltageMap_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      change |g 1| ≤ 4 ∧ (q 1 ≤ -(7 / 8 : ℝ) → 0 ≤ g 1) ∧ ((7 / 8 : ℝ) ≤ q 1 → g 1 ≤ 0)
      rw [heq, abs_neg, abs_le]
      refine ⟨⟨by linarith [(hq 0).1, (hq 1).1, (hxi 0).1, (hxi 1).1],
        by linarith [(hq 0).2, (hq 1).2, (hxi 0).2, (hxi 1).2]⟩,
        fun hlo ↦ by linarith [(hq 0).2, hlo, (hxi 0).2, (hxi 1).2],
        fun hhi ↦ by linarith [(hq 0).1, hhi, (hxi 0).1, (hxi 1).1]⟩
  · fin_cases i
    · have heq : g 0 = -2 * (q 0 + (1 / 4 : ℝ) * q 1 + witXiFun p.1 0) := by
        simp [g, h21, linearVoltageMap_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      change |g 0| ≤ 4 ∧ (q 0 ≤ -(7 / 8 : ℝ) → 0 ≤ g 0) ∧ ((7 / 8 : ℝ) ≤ q 0 → g 0 ≤ 0)
      rw [heq, abs_le]
      refine ⟨⟨by linarith [(hq 0).2, (hq 1).2, (hxi 0).2],
        by linarith [(hq 0).1, (hq 1).1, (hxi 0).1]⟩,
        fun hlo ↦ by linarith [hlo, (hq 1).2, (hxi 0).2],
        fun hhi ↦ by linarith [hhi, (hq 1).1, (hxi 0).1]⟩
    · have heq : g 1 = 0 := by
        simp [g, h21, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      change |g 1| ≤ 4 ∧ (q 1 ≤ -(7 / 8 : ℝ) → 0 ≤ g 1) ∧ ((7 / 8 : ℝ) ≤ q 1 → g 1 ≤ 0)
      rw [heq]; norm_num

private lemma witQ_abs_le (k : ℕ) (ω : ℕ → WitTriple) (i : Fin 2) :
    |witQ k ω i| ≤ 1 + (1 / 64 : ℝ) * (1 - 1 / ((k : ℝ) + 1)) := by
  induction k generalizing i with
  | zero => fin_cases i <;> norm_num [witQ_zero]
  | succ k ih =>
    let q := witQ k ω
    let p := ω k
    have hq_abs : ∀ j : Fin 2, |q j| ≤ 5 / 4 := fun j ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      exact (ih j).trans (by linarith)
    have hq_bds : ∀ j : Fin 2, -(5 / 4 : ℝ) ≤ q j ∧ q j ≤ 5 / 4 := fun j ↦ abs_le.mp (hq_abs j)
    obtain ⟨hg_abs, hg_lo, hg_hi⟩ := witGradStep_bounds q p hq_abs i
    set raw := witGamma (k + 1) * ((witShatFun p.2.1)ᵀ.toEuclideanLin
      (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1))) i
    have hγ_pos : 0 < witGamma (k + 1) := by rw [witGamma_apply]; positivity
    have hraw_bd : |raw| ≤ 1 / 32 := by
      rw [show raw = witGamma (k + 1) * _ from rfl, abs_mul, abs_of_pos hγ_pos]
      calc witGamma (k + 1) * _ ≤ (1 / 128) * 4 := by gcongr; exact witGamma_succ_le k
        _ = 1 / 32 := by norm_num
    have hraw_bds := abs_le.mp hraw_bd
    have hsh_lo : witL i - q i + witEtaLo q i ≤ -(1 / 32 : ℝ) := by
      rw [witEtaLo_apply, witL_apply, abs_of_nonpos (by linarith [(hq_bds i).1])]
      linarith [(hq_bds i).1]
    have hsh_hi : (1 / 32 : ℝ) ≤ witU i - q i - witEtaHi q i := by
      rw [witEtaHi_apply, witU_apply, abs_of_nonneg (by linarith [(hq_bds i).2])]
      linarith [(hq_bds i).2]
    have htilde_eq : modifiedStepTilde (witGamma (k + 1)) 0 (witShatFun p.2.1)
        (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1)) 0 q witL witU
        (witEtaLo q) (witEtaHi q) i = raw := by
      rw [modifiedStepTilde_apply]; simp only [zero_smul, add_zero]
      rw [min_eq_left (hraw_bds.2.trans hsh_hi), max_eq_left (hsh_lo.trans hraw_bds.1)]
    have hqraw : |q i + raw| ≤ 1 + (1 / 64 : ℝ) * (1 - 1 / ((k : ℝ) + 1)) := by
      have hk_bd := ih i
      have hk_nonneg : 0 ≤ (1 / 64 : ℝ) * (1 - 1 / ((k : ℝ) + 1)) := by
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
        linarith
      rcases le_total (q i) (7 / 8) with hle78 | hgt78
      · rcases le_total (-(7 / 8 : ℝ)) (q i) with hge78 | hlt78
        · rw [abs_le]; constructor <;> linarith [hraw_bds.1, hraw_bds.2, hk_nonneg]
        · have hraw_nn : 0 ≤ raw := mul_nonneg hγ_pos.le (hg_lo hlt78)
          have hq_neg := (abs_le.mp hk_bd).1
          rw [abs_le]; constructor <;> linarith [hraw_bds.2]
      · have hraw_np : raw ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ_pos.le (hg_hi hgt78)
        have hq_pos := (abs_le.mp hk_bd).2
        rw [abs_le]; constructor <;> linarith [hraw_bds.1]
    let α : ℝ := if decide ((k + 1) % 2 = 0) then 0
      else (if p.2.2 then (1 : ℝ) else -1) * (1 / ((k + 1 : ℕ) + 1 : ℝ))
    have htail_eq : witQ (k + 1) ω i = (q i + raw) + (witGamma (k + 1) * α) * witNuFun p.2.1 i := by
      by_cases hpe : (k + 1) % 2 = 0
      · simp only [witQ_succ, witStep, onlineFeedbackNext_def, q, p, α, hpe, decide_true,
        ↓reduceIte,
          PiLp.add_apply, add_zero]
        rw [htilde_eq]; ring
      · simp only [witQ_succ, witStep, onlineFeedbackNext_def, q, p, α,
          decide_eq_false_iff_not.mpr hpe, Bool.false_eq_true, ↓reduceIte,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [htilde_eq]
    have hα_bd : |α| ≤ 1 / ((k : ℝ) + 2) := by
      dsimp only [α]; split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, abs_one, one_mul, abs_of_pos (by positivity)]
        push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 from by ring]
      · rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (by positivity)]
        push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 from by ring]
    have htail_bd : |(witGamma (k + 1) * α) * witNuFun p.2.1 i| ≤
        (1 / 64 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have htele : 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        have hid : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
            1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
        rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc |(witGamma (k + 1) * α) * witNuFun p.2.1 i|
          = witGamma (k + 1) * |α| * |witNuFun p.2.1 i| := by
              rw [abs_mul, abs_mul, abs_of_pos hγ_pos]
        _ ≤ (1 / (64 * ((k : ℝ) + 2))) * (1 / ((k : ℝ) + 2)) * 1 := by
              gcongr
              · rw [witGamma_apply]; push_cast
                rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 from by ring]
              · exact witNuFun_abs_le p.2.1 i
        _ = (1 / 64 : ℝ) * (1 / ((k : ℝ) + 2) ^ 2) := by field_simp
        _ ≤ (1 / 64 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by gcongr
    rw [htail_eq]
    calc |(q i + raw) + (witGamma (k + 1) * α) * witNuFun p.2.1 i|
        ≤ |q i + raw| + |(witGamma (k + 1) * α) * witNuFun p.2.1 i| := abs_add_le _ _
      _ ≤ (1 + (1 / 64 : ℝ) * (1 - 1 / ((k : ℝ) + 1))) +
            (1 / 64 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := add_le_add hqraw htail_bd
      _ = 1 + (1 / 64 : ℝ) * (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by push_cast; ring

/-- Uniform coordinate bound `|witQ k ω i| ≤ 5 / 4` for all `k`, `ω`, `i`. -/
theorem witQ_abs_le_five_fourths (k : ℕ) (ω : ℕ → WitTriple) (i : Fin 2) :
    |witQ k ω i| ≤ 5 / 4 := by
  have hk1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  exact (witQ_abs_le k ω i).trans (by linarith)

/-- Box invariance `witQ k ω ∈ reactivePowerBox witL witU` for all `k` and `ω`. -/
theorem witQ_mem_box (k : ℕ) (ω : ℕ → WitTriple) :
    witQ k ω ∈ reactivePowerBox witL witU := by
  rw [mem_reactivePowerBox_iff]
  intro i; have hi := abs_le.mp (witQ_abs_le_five_fourths k ω i)
  simp; constructor <;> linarith

private lemma continuous_witStep_fixed (k : ℕ) (p : WitTriple) :
    Continuous (witStep k p) := by
  let lin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (witShatFun p.2.1)ᵀ.toEuclideanLin.toContinuousLinearMap.comp
      (-witSφ.toEuclideanLin.toContinuousLinearMap)
  let c : EuclideanSpace ℝ (Fin 2) :=
    (witShatFun p.2.1)ᵀ.toEuclideanLin
      (witVStar - ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (witXiFun p.1) + witMu))
  let tail : EuclideanSpace ℝ (Fin 2) :=
    if decide ((k + 1) % 2 = 0) then 0
    else (witGamma (k + 1) * ((if p.2.2 then (1 : ℝ) else -1) *
      (1 / ((k + 1 : ℕ) + 1 : ℝ)))) • witNuFun p.2.1
  have heq : witStep k p = fun q ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦
        max (min (q i + witGamma (k + 1) * (lin q i + c i)) (2 - (1 / 4 : ℝ) * |2 - q i|))
          (-2 + (1 / 4 : ℝ) * |-2 - q i|)) + tail := by
    ext q i
    have hgrad : ((witShatFun p.2.1)ᵀ.toEuclideanLin
        (witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1))) i = lin q i + c i := by
      have hsplit : witVStar - linearVoltageMap witSφ 1 witMu q (witXiFun p.1) =
          (-witSφ.toEuclideanLin q) +
            (witVStar - ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (witXiFun p.1) +
              witMu)) := by
        simp only [linearVoltageMap_apply]; abel
      rw [hsplit, map_add]; rfl
    simp only [witStep, onlineFeedbackNext_def, modifiedStepTilde_eq_sub, zero_smul, add_zero,
      boxClamp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      witEtaLo_apply, witEtaHi_apply, witL_apply, witU_apply, hgrad, tail]
    by_cases hpe : (k + 1) % 2 = 0 <;> simp [hpe]
  rw [heq]
  have hcoord : ∀ i : Fin 2, Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦
      max (min (q i + witGamma (k + 1) * (lin q i + c i)) (2 - (1 / 4 : ℝ) * |2 - q i|))
        (-2 + (1 / 4 : ℝ) * |-2 - q i|)) := fun i ↦ by
    have hqi : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
    have hlin : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ lin q i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp lin.continuous
    fun_prop
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi hcoord)).add
    continuous_const

private lemma stronglyMeasurable_bool_branch {m : MeasurableSpace (ℕ → WitTriple)}
    (f : (ℕ → WitTriple) → Bool) (hmf : Measurable[m] f)
    (gT gF : (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2))
    (hgT : StronglyMeasurable[m] gT) (hgF : StronglyMeasurable[m] gF) :
    StronglyMeasurable[m] (fun ω ↦ if f ω then gT ω else gF ω) := by
  have hm_set : MeasurableSet[m] {ω | f ω = true} := hmf (measurableSet_singleton true)
  have heq : (fun ω ↦ if f ω then gT ω else gF ω) =
      fun ω ↦ if f ω = true then gT ω else gF ω := by ext ω; cases f ω <;> simp
  rw [heq]
  exact StronglyMeasurable.ite hm_set hgT hgF

/-- The closed-loop trajectory `witQ` is strongly adapted to `witPreFiltration`. -/
theorem witQ_stronglyAdapted : StronglyAdapted witPreFiltration witQ := by
  intro k
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hm_pre : StronglyMeasurable[Filtration.piLE k] (witQ k) :=
      ih.mono (wit_pre_le_piLE k)
    have hm_eval : Measurable[Filtration.piLE k] (fun ω : ℕ → WitTriple ↦ ω k) :=
      wit_measurable_eval_piLE le_rfl
    have hsplit_pair : ∀ (b₁ b₂ : Bool),
        StronglyMeasurable[Filtration.piLE k] (fun ω : ℕ → WitTriple ↦
          witStep k (b₁, b₂, (ω k).2.2) (witQ k ω)) := fun b₁ b₂ ↦ by
      have heq : (fun ω : ℕ → WitTriple ↦ witStep k (b₁, b₂, (ω k).2.2) (witQ k ω)) =
          fun ω ↦ if (ω k).2.2 then witStep k (b₁, b₂, true) (witQ k ω)
            else witStep k (b₁, b₂, false) (witQ k ω) := by
        funext ω; cases (ω k).2.2 <;> simp
      rw [heq]
      exact stronglyMeasurable_bool_branch (fun ω ↦ (ω k).2.2)
        ((measurable_of_countable (fun p : WitTriple ↦ p.2.2)).comp hm_eval)
        (fun ω ↦ witStep k (b₁, b₂, true) (witQ k ω))
        (fun ω ↦ witStep k (b₁, b₂, false) (witQ k ω))
        ((continuous_witStep_fixed k (b₁, b₂, true)).comp_stronglyMeasurable hm_pre)
        ((continuous_witStep_fixed k (b₁, b₂, false)).comp_stronglyMeasurable hm_pre)
    have hsplit_b2 : ∀ (b₁ : Bool),
        StronglyMeasurable[Filtration.piLE k] (fun ω : ℕ → WitTriple ↦
          witStep k (b₁, (ω k).2) (witQ k ω)) := fun b₁ ↦ by
      have heq : (fun ω : ℕ → WitTriple ↦ witStep k (b₁, (ω k).2) (witQ k ω)) =
          fun ω ↦ if (ω k).2.1 then witStep k (b₁, true, (ω k).2.2) (witQ k ω)
            else witStep k (b₁, false, (ω k).2.2) (witQ k ω) := by
        funext ω
        cases h : (ω k).2.1
        · have hpair : (ω k).2 = (false, (ω k).2.2) := Prod.ext h rfl
          conv_lhs => rw [hpair]
          simp
        · have hpair : (ω k).2 = (true, (ω k).2.2) := Prod.ext h rfl
          conv_lhs => rw [hpair]
          simp
      rw [heq]
      exact stronglyMeasurable_bool_branch (fun ω ↦ (ω k).2.1)
        ((measurable_of_countable (fun p : WitTriple ↦ p.2.1)).comp hm_eval)
        _ _ (hsplit_pair b₁ true) (hsplit_pair b₁ false)
    have heq : witQ (k + 1) = fun ω ↦
        if (ω k).1 then witStep k (true, (ω k).2) (witQ k ω)
        else witStep k (false, (ω k).2) (witQ k ω) := by
      funext ω; rw [witQ_succ]
      cases h : (ω k).1
      · have htriple : ω k = (false, (ω k).2) := Prod.ext h rfl
        conv_lhs => rw [htriple]
        simp
      · have htriple : ω k = (true, (ω k).2) := Prod.ext h rfl
        conv_lhs => rw [htriple]
        simp
    rw [witPreFiltration_succ, heq]
    exact stronglyMeasurable_bool_branch (fun ω ↦ (ω k).1)
      ((measurable_of_countable (fun p : WitTriple ↦ p.1)).comp hm_eval)
      _ _ (hsplit_b2 true) (hsplit_b2 false)

end Papers.arxiv_2303_08164

end
