module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Nokhwal, Manoj Chandrasekharan, Ankit
   Chaudhary, "Secure Information Embedding in Images with Hybrid Firefly Algorithm",
   arXiv:2312.13519, https://arxiv.org/abs/2312.13519. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Firefly Algorithm Equations, Parameter Schedule, and Pseudocode (§3.1, Table 1, §5)

Formalizes the Firefly Algorithm (FA) equations (Eqs. 1–4, `main.tex:290-311`), Algorithm 1
(`alg:FA_algo`, `main.tex:315-342`), and the parameter schedules from Table 1 and Section 5
(`main.tex:498, 620`) of Sahil Nokhwal, Manoj Chandrasekharan, and Ankit Chaudhary,
*"Secure Information Embedding in Images with Hybrid Firefly Algorithm"* (`arXiv:2312.13519`),
strictly under standard Lean axioms.

## Main definitions

- `FireflyParams`: algorithm parameters `(β₀, γ, η)`.
- `lightIntensity`, `attractiveness`: Eqs. (1)–(2) (`main.tex:291, 297`).
- `fireflyDist`: Euclidean distance on `EuclideanSpace ℝ (Fin d)` matching Eq. (3) (`main.tex:304`).
- `fireflyMove`, `fireflyMoveDet`: noisy and deterministic movement rules from Eq. (4)
  (`main.tex:310`).
- `stepSizeSchedule`, `absorptionCoeff`: parameter schedules `η = η₀ * 0.95^iter` and `γ = 1 / S^2`
  from Table 1 and Section 5 (`main.tex:498, 620`).
- `fireflyPairStep`, `fireflyInnerLoop`, `fireflyGeneration`, `fireflyComparisonCount`:
  Algorithm 1 (`main.tex:315-342`).

## Main results

- `lightIntensity_strictAnti_dist`, `lightIntensity_strictAnti_absorption`: exponential monotonic
  decay of light intensity in distance and absorption (`main.tex:289`).
- `attractiveness_proportional`, `attractiveness_strictAnti_dist`: proportionality to light
  intensity and monotonic decay in distance (`main.tex:285, 294`).
- `fireflyDist_eq_sqrt_sum`: 1-to-1 coordinate formula matching Eq. (3) (`main.tex:304`).
- `dist_fireflyMoveDet_target`, `dist_fireflyMoveDet_lt`, `dist_fireflyMove_target_le`: exact
  contraction factor `|1 - β(r)|` and strict movement toward brighter fireflies for `0 < β₀ < 2`.
- `stepSizeSchedule_strictAnti`, `tendsto_stepSizeSchedule_zero`: strict monotonic decrease and
  convergence to `0` of the randomization step size (`main.tex:620`).
- `fireflyInnerLoop_eq_self_of_max`: any firefly already attaining maximum brightness remains fixed
  during its Algorithm 1 inner sweep.
-/

public section

namespace Papers.arxiv_2312_13519

/-- Control parameters for the Firefly Algorithm (§3.1, `main.tex:290-313`). -/
@[ext]
structure FireflyParams where
  /-- Initial attractiveness `β₀` at distance `r = 0` (Eq. 2, `main.tex:297`). -/
  β₀ : ℝ
  /-- Light absorption coefficient `γ` (Eqs. 1–2, `main.tex:291, 297`). -/
  γ : ℝ
  /-- Randomization step-size scaling factor `η` (Eq. 4, `main.tex:310`). -/
  η : ℝ

section Equations

/-- Light intensity Eq. (1) (`main.tex:291`): `I = I₀ * exp(-γ r^2)`. -/
noncomputable def lightIntensity (I₀ γ r : ℝ) : ℝ :=
  I₀ * Real.exp (-γ * r ^ 2)

/-- Attractiveness coefficient Eq. (2) (`main.tex:297`): `β = β₀ * exp(-γ r^2)`. -/
noncomputable def attractiveness (β₀ γ r : ℝ) : ℝ :=
  β₀ * Real.exp (-γ * r ^ 2)

/-- Euclidean distance between two fireflies Eq. (3) (`main.tex:304`) on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fireflyDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dist x y

/-- Firefly movement update Eq. (4) (`main.tex:310`):
`x = xᵢ + β₀ exp(-γ c^2) (xⱼ - xᵢ) + η εᵢ`. -/
noncomputable def fireflyMove {d : ℕ} (β₀ γ η : ℝ)
    (xᵢ xⱼ εᵢ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  xᵢ + attractiveness β₀ γ (fireflyDist xᵢ xⱼ) • (xⱼ - xᵢ) + η • εᵢ

/-- Deterministic attraction update (Eq. 4 with `η = 0`). -/
noncomputable def fireflyMoveDet {d : ℕ} (β₀ γ : ℝ)
    (xᵢ xⱼ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  xᵢ + attractiveness β₀ γ (fireflyDist xᵢ xⱼ) • (xⱼ - xᵢ)

/-- At distance `r = 0`, light intensity equals `I₀` (`main.tex:294`). -/
@[simp]
theorem lightIntensity_zero (I₀ γ : ℝ) : lightIntensity I₀ γ 0 = I₀ := by
  unfold lightIntensity
  simp

/-- At zero absorption `γ = 0`, light intensity is constant and equals `I₀`. -/
@[simp]
theorem lightIntensity_zero_absorption (I₀ r : ℝ) : lightIntensity I₀ 0 r = I₀ := by
  unfold lightIntensity
  simp

/-- Light intensity is strictly positive whenever `I₀ > 0`. -/
theorem lightIntensity_pos {I₀ : ℝ} (hI : 0 < I₀) (γ r : ℝ) : 0 < lightIntensity I₀ γ r :=
  mul_pos hI (Real.exp_pos _)

/-- For `I₀ ≥ 0` and `γ ≥ 0`, light intensity never exceeds `I₀`. -/
theorem lightIntensity_le {I₀ γ : ℝ} (hI : 0 ≤ I₀) (hγ : 0 ≤ γ) (r : ℝ) :
    lightIntensity I₀ γ r ≤ I₀ := by
  unfold lightIntensity
  have hexp : Real.exp (-γ * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  nlinarith

/-- Light intensity strictly decreases with non-negative distance `r` when `I₀ > 0` and `γ > 0`
(`main.tex:289`). -/
theorem lightIntensity_strictAnti_dist {I₀ γ r₁ r₂ : ℝ}
    (hI : 0 < I₀) (hγ : 0 < γ) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    lightIntensity I₀ γ r₂ < lightIntensity I₀ γ r₁ := by
  unfold lightIntensity
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hexp : Real.exp (-γ * r₂ ^ 2) < Real.exp (-γ * r₁ ^ 2) :=
    Real.exp_strictMono (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hI

/-- Light intensity strictly decreases with absorption coefficient `γ` when `I₀ > 0` and `r ≠ 0`
(`main.tex:289`). -/
theorem lightIntensity_strictAnti_absorption {I₀ γ₁ γ₂ r : ℝ}
    (hI : 0 < I₀) (hr : r ≠ 0) (hlt : γ₁ < γ₂) :
    lightIntensity I₀ γ₂ r < lightIntensity I₀ γ₁ r := by
  unfold lightIntensity
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hexp : Real.exp (-γ₂ * r ^ 2) < Real.exp (-γ₁ * r ^ 2) :=
    Real.exp_strictMono (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hI

/-- At distance `r = 0`, attractiveness equals `β₀` (`main.tex:300`). -/
@[simp]
theorem attractiveness_zero (β₀ γ : ℝ) : attractiveness β₀ γ 0 = β₀ := by
  unfold attractiveness
  simp

/-- At zero absorption `γ = 0`, attractiveness is constant and equals `β₀`. -/
@[simp]
theorem attractiveness_zero_absorption (β₀ r : ℝ) : attractiveness β₀ 0 r = β₀ := by
  unfold attractiveness
  simp

/-- Attractiveness is strictly positive whenever `β₀ > 0`. -/
theorem attractiveness_pos {β₀ : ℝ} (hβ : 0 < β₀) (γ r : ℝ) : 0 < attractiveness β₀ γ r :=
  mul_pos hβ (Real.exp_pos _)

/-- For `β₀ ≥ 0` and `γ ≥ 0`, attractiveness never exceeds `β₀`. -/
theorem attractiveness_le {β₀ γ : ℝ} (hβ : 0 ≤ β₀) (hγ : 0 ≤ γ) (r : ℝ) :
    attractiveness β₀ γ r ≤ β₀ := by
  unfold attractiveness
  have hexp : Real.exp (-γ * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  nlinarith

/-- Attractiveness is directly proportional to light intensity (`main.tex:294`):
`β(r) * I₀ = β₀ * I(r)`. -/
theorem attractiveness_proportional (I₀ β₀ γ r : ℝ) :
    attractiveness β₀ γ r * I₀ = β₀ * lightIntensity I₀ γ r := by
  unfold attractiveness lightIntensity
  ring

/-- Attractiveness strictly diminishes as non-negative distance increases when `β₀ > 0` and
`γ > 0` (`main.tex:285`). -/
theorem attractiveness_strictAnti_dist {β₀ γ r₁ r₂ : ℝ}
    (hβ : 0 < β₀) (hγ : 0 < γ) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    attractiveness β₀ γ r₂ < attractiveness β₀ γ r₁ := by
  unfold attractiveness
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hexp : Real.exp (-γ * r₂ ^ 2) < Real.exp (-γ * r₁ ^ 2) :=
    Real.exp_strictMono (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hβ

/-- Eq. (3) (`main.tex:304`): Euclidean distance between fireflies equals
`√(∑ m : Fin d, (x m - y m)^2)`. -/
theorem fireflyDist_eq_sqrt_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    fireflyDist x y = Real.sqrt (∑ m : Fin d, (x m - y m) ^ 2) := by
  unfold fireflyDist
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Squared Euclidean distance equals the sum of squared coordinate differences. -/
theorem fireflyDist_sq_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    fireflyDist x y ^ 2 = ∑ m : Fin d, (x m - y m) ^ 2 := by
  rw [fireflyDist_eq_sqrt_sum]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- With `η = 0`, Eq. (4) reduces to the deterministic attraction step `fireflyMoveDet`. -/
@[simp]
theorem fireflyMove_zero_noise {d : ℕ} (β₀ γ : ℝ) (xᵢ xⱼ εᵢ : EuclideanSpace ℝ (Fin d)) :
    fireflyMove β₀ γ 0 xᵢ xⱼ εᵢ = fireflyMoveDet β₀ γ xᵢ xⱼ := by
  unfold fireflyMove fireflyMoveDet
  simp

/-- Displacement of the deterministic attraction step relative to the brighter target `xⱼ`. -/
theorem fireflyMoveDet_sub_target {d : ℕ} (β₀ γ : ℝ) (xᵢ xⱼ : EuclideanSpace ℝ (Fin d)) :
    fireflyMoveDet β₀ γ xᵢ xⱼ - xⱼ =
      (1 - attractiveness β₀ γ (fireflyDist xᵢ xⱼ)) • (xᵢ - xⱼ) := by
  unfold fireflyMoveDet
  module

/-- Exact post-move distance to the brighter firefly `xⱼ` under deterministic attraction:
`‖x' - xⱼ‖₂ = |1 - β(cᵢⱼ)| * ‖xᵢ - xⱼ‖₂`. -/
theorem dist_fireflyMoveDet_target {d : ℕ} (β₀ γ : ℝ) (xᵢ xⱼ : EuclideanSpace ℝ (Fin d)) :
    fireflyDist (fireflyMoveDet β₀ γ xᵢ xⱼ) xⱼ =
      |1 - attractiveness β₀ γ (fireflyDist xᵢ xⱼ)| * fireflyDist xᵢ xⱼ := by
  simp only [fireflyDist]
  rw [dist_eq_norm, fireflyMoveDet_sub_target, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  rfl

/-- Deterministic firefly attraction strictly contracts distance to the brighter target `xⱼ`
whenever `0 < β₀ < 2`, `γ ≥ 0`, and `xᵢ ≠ xⱼ` (covering Table 1's `β₀ = 2 * rand ∈ (0, 2)`). -/
theorem dist_fireflyMoveDet_lt {d : ℕ} {β₀ γ : ℝ} (hβ0 : 0 < β₀) (hβ2 : β₀ < 2)
    (hγ : 0 ≤ γ) {xᵢ xⱼ : EuclideanSpace ℝ (Fin d)} (hne : xᵢ ≠ xⱼ) :
    fireflyDist (fireflyMoveDet β₀ γ xᵢ xⱼ) xⱼ < fireflyDist xᵢ xⱼ := by
  rw [dist_fireflyMoveDet_target]
  have hβpos : 0 < attractiveness β₀ γ (fireflyDist xᵢ xⱼ) :=
    attractiveness_pos hβ0 γ _
  have hβlt : attractiveness β₀ γ (fireflyDist xᵢ xⱼ) < 2 :=
    lt_of_le_of_lt (attractiveness_le hβ0.le hγ _) hβ2
  have habs : |1 - attractiveness β₀ γ (fireflyDist xᵢ xⱼ)| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hd : 0 < fireflyDist xᵢ xⱼ := dist_pos.mpr hne
  nlinarith

/-- Triangle-inequality distance bound for the full noisy movement rule Eq. (4) (`main.tex:310`). -/
theorem dist_fireflyMove_target_le {d : ℕ} (β₀ γ η : ℝ)
    (xᵢ xⱼ εᵢ : EuclideanSpace ℝ (Fin d)) :
    fireflyDist (fireflyMove β₀ γ η xᵢ xⱼ εᵢ) xⱼ ≤
      |1 - attractiveness β₀ γ (fireflyDist xᵢ xⱼ)| * fireflyDist xᵢ xⱼ + |η| * ‖εᵢ‖ := by
  unfold fireflyMove fireflyDist
  have hsub :
      xᵢ + attractiveness β₀ γ (dist xᵢ xⱼ) • (xⱼ - xᵢ) + η • εᵢ - xⱼ =
        (fireflyMoveDet β₀ γ xᵢ xⱼ - xⱼ) + η • εᵢ := by
    unfold fireflyMoveDet fireflyDist
    abel
  rw [dist_eq_norm, hsub]
  calc
    ‖(fireflyMoveDet β₀ γ xᵢ xⱼ - xⱼ) + η • εᵢ‖
      ≤ ‖fireflyMoveDet β₀ γ xᵢ xⱼ - xⱼ‖ + ‖η • εᵢ‖ := norm_add_le _ _
    _ = |1 - attractiveness β₀ γ (dist xᵢ xⱼ)| * dist xᵢ xⱼ + |η| * ‖εᵢ‖ := by
      rw [← dist_eq_norm, show dist (fireflyMoveDet β₀ γ xᵢ xⱼ) xⱼ =
        fireflyDist (fireflyMoveDet β₀ γ xᵢ xⱼ) xⱼ from rfl,
        dist_fireflyMoveDet_target, norm_smul, Real.norm_eq_abs]
      rfl

end Equations

section ParameterSchedule

/-- Step-size annealing schedule from Table 1 and Section 5 (`main.tex:498, 620`):
`η(iter) = η₀ * 0.95^iter`. -/
noncomputable def stepSizeSchedule (η₀ : ℝ) (iter : ℕ) : ℝ :=
  η₀ * ((95 : ℝ) / 100) ^ iter

/-- Light absorption schedule from Table 1 and Section 5 (`main.tex:498, 620`):
`γ(S) = 1 / S^2`. -/
noncomputable def absorptionCoeff (S : ℝ) : ℝ :=
  1 / S ^ 2

/-- At iteration `0`, `stepSizeSchedule` equals `η₀`. -/
@[simp]
theorem stepSizeSchedule_zero (η₀ : ℝ) : stepSizeSchedule η₀ 0 = η₀ := by
  unfold stepSizeSchedule
  simp

/-- `stepSizeSchedule` stays strictly positive for `η₀ > 0`. -/
theorem stepSizeSchedule_pos {η₀ : ℝ} (hη : 0 < η₀) (iter : ℕ) :
    0 < stepSizeSchedule η₀ iter := by
  unfold stepSizeSchedule
  positivity

/-- Exact per-iteration decay ratio `η(iter + 1) = 0.95 * η(iter)`. -/
theorem stepSizeSchedule_succ (η₀ : ℝ) (iter : ℕ) :
    stepSizeSchedule η₀ (iter + 1) = ((95 : ℝ) / 100) * stepSizeSchedule η₀ iter := by
  unfold stepSizeSchedule
  rw [pow_succ]
  ring

/-- `stepSizeSchedule` is strictly monotonically decreasing for `η₀ > 0` (`main.tex:620`). -/
theorem stepSizeSchedule_strictAnti {η₀ : ℝ} (hη : 0 < η₀) :
    StrictAnti (stepSizeSchedule η₀) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [stepSizeSchedule_succ]
  have hpos := stepSizeSchedule_pos hη k
  linarith

/-- `stepSizeSchedule` converges to `0` as `iter → ∞`. -/
theorem tendsto_stepSizeSchedule_zero (η₀ : ℝ) :
    Filter.Tendsto (stepSizeSchedule η₀) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ((95 : ℝ) / 100) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun n : ℕ ↦ η₀ * ((95 : ℝ) / 100) ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul η₀
  exact hmul

/-- `absorptionCoeff S = 1 / S^2` is strictly positive whenever `S ≠ 0`. -/
theorem absorptionCoeff_pos {S : ℝ} (hS : S ≠ 0) : 0 < absorptionCoeff S := by
  unfold absorptionCoeff
  exact div_pos one_pos (sq_pos_of_ne_zero hS)

/-- `absorptionCoeff` strictly decreases on `(0, ∞)`. -/
theorem absorptionCoeff_strictAnti {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (hlt : S₁ < S₂) :
    absorptionCoeff S₂ < absorptionCoeff S₁ := by
  unfold absorptionCoeff
  have hsq : S₁ ^ 2 < S₂ ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hS₁) hsq

end ParameterSchedule

section Algorithm1

/-- Single pairwise comparison/move step of Algorithm 1 (`main.tex:330-334`): move `xᵢ` toward `xⱼ`
if `g(xⱼ) > g(xᵢ)`, otherwise leave `xᵢ` unchanged. -/
noncomputable def fireflyPairStep {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (xᵢ xⱼ ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if g xᵢ < g xⱼ then fireflyMove p.β₀ p.γ p.η xᵢ xⱼ ε else xᵢ

/-- Inner loop `for j = 1 : n` of Algorithm 1 (`main.tex:326-336`) updating firefly `i`. -/
noncomputable def fireflyInnerLoop {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  (List.finRange n).foldl
    (fun cur j ↦ Function.update cur i (fireflyPairStep g p (cur i) (cur j) (noise j)))
    pop

/-- Full outer+inner loop generation of Algorithm 1 (`alg:FA_algo`, `main.tex:324-337`). -/
noncomputable def fireflyGeneration {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  (List.finRange n).foldl (fun cur i ↦ fireflyInnerLoop g p (noise i) i cur) pop

/-- Equation lemma exposing the `foldl` definition of `fireflyInnerLoop`. -/
theorem fireflyInnerLoop_eq {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    fireflyInnerLoop g p noise i pop =
      (List.finRange n).foldl
        (fun cur j ↦ Function.update cur i (fireflyPairStep g p (cur i) (cur j) (noise j)))
        pop := by
  unfold fireflyInnerLoop
  rfl

/-- Equation lemma exposing the `foldl` definition of `fireflyGeneration`. -/
theorem fireflyGeneration_eq {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    fireflyGeneration g p noise pop =
      (List.finRange n).foldl (fun cur i ↦ fireflyInnerLoop g p (noise i) i cur) pop := by
  unfold fireflyGeneration
  rfl

/-- Exact pairwise comparison count of Algorithm 1 across `T` generations of `n` fireflies
(`main.tex:322-337`): `T * n^2`. -/
def fireflyComparisonCount (n T : ℕ) : ℕ :=
  T * n ^ 2

/-- Comparing a firefly with itself never moves it (`I_i > I_i` is false). -/
@[simp]
theorem fireflyPairStep_self {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (x ε : EuclideanSpace ℝ (Fin d)) :
    fireflyPairStep g p x x ε = x := by
  unfold fireflyPairStep
  simp

/-- A dimmer or equally bright firefly `xⱼ` never moves `xᵢ`. -/
theorem fireflyPairStep_of_not_lt {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : FireflyParams} {xᵢ xⱼ ε : EuclideanSpace ℝ (Fin d)} (h : ¬ g xᵢ < g xⱼ) :
    fireflyPairStep g p xᵢ xⱼ ε = xᵢ := by
  unfold fireflyPairStep
  simp [h]

private theorem foldl_update_other {α : Type*} {n : ℕ} {i k : Fin n} (hki : k ≠ i)
    (step : (Fin n → α) → Fin n → α) :
    ∀ (l : List (Fin n)) (pop : Fin n → α),
      (l.foldl (fun cur j ↦ Function.update cur i (step cur j)) pop) k = pop k
  | [], _ => rfl
  | j :: js, pop => by
    simp only [List.foldl_cons]
    rw [foldl_update_other hki step js, Function.update_of_ne hki]

/-- The `i`-th inner loop of Algorithm 1 modifies only index `i`. -/
theorem fireflyInnerLoop_other {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d))
    {i k : Fin n} (hki : k ≠ i) (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    fireflyInnerLoop g p noise i pop k = pop k :=
  foldl_update_other hki _ (List.finRange n) pop

private theorem foldl_firefly_max_fixed {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) (hmax : ∀ j, g (pop j) ≤ g (pop i)) :
    ∀ l : List (Fin n),
      l.foldl
        (fun cur j ↦ Function.update cur i (fireflyPairStep g p (cur i) (cur j) (noise j)))
        pop = pop
  | [] => rfl
  | j :: js => by
    simp only [List.foldl_cons]
    have hnot : ¬ g (pop i) < g (pop j) := not_lt.mpr (hmax j)
    rw [fireflyPairStep_of_not_lt hnot, Function.update_eq_self]
    exact foldl_firefly_max_fixed g p noise i pop hmax js

/-- Any firefly `i` already attaining the population maximum brightness remains stationary during
its Algorithm 1 inner sweep (`main.tex:326-336`). -/
theorem fireflyInnerLoop_eq_self_of_max {n d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : FireflyParams) (noise : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) (hmax : ∀ j, g (pop j) ≤ g (pop i)) :
    fireflyInnerLoop g p noise i pop = pop :=
  foldl_firefly_max_fixed g p noise i pop hmax (List.finRange n)

/-- Each generation of Algorithm 1 executes `n^2` pairwise comparisons (matching the
`n × n` nested loop `List.finRange n`). -/
theorem fireflyComparisonCount_one (n : ℕ) :
    fireflyComparisonCount n 1 = (List.finRange n).length * (List.finRange n).length := by
  unfold fireflyComparisonCount
  simp [sq]

end Algorithm1

end Papers.arxiv_2312_13519

end
