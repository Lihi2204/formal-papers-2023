module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Terpin, Nicolas Lanzetti, Florian
   Dörfler, "Dynamic Programming in Probability Spaces via Optimal Transport", arXiv:2302.13550
   (v1), https://arxiv.org/abs/2302.13550, DOI: https://doi.org/10.1137/23M1560902. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13550.Lifting
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Constraint

/-!
# Counterexamples: Multi-Marginality and Local Noise

Formalizes the two counterexamples of Terpin, Lanzetti, and Dörfler (*Dynamic Programming in
Probability Spaces via Optimal Transport*), demonstrating sharpness of the multi-marginal
separation principle and of deterministic dynamics (numbered Counterexample 5.3 and
Counterexample 5.4 in `sections/5_Examples.tex`, where an earlier linear-dynamics example is
commented out; Lean declaration names retain `54`/`55` suffixes):

- **Multi-marginal necessity (`Counterexample 5.3`)**: When stage costs depend on the current
  reference `y_k`, two marginals are insufficient even if the target distribution `ρ_k = ρ` is
  constant across the horizon. On `State54 = {-1, 0, 1}`, `Input54 = {-1, 0}`, `N = 2`,
  `f(x, u) = x * u`, `g((x, u), y) = |x - y|²`, `V(x, y) = |x - y|²`, and
  `μ₀ = ρ = (1/2)(δ₋₁ + δ₁)`, the naive two-marginal problem attains `2`, whereas the
  multi-marginal optimal control value is `0`.
- **Stochastic local noise (`Counterexample 5.4`)**: Naive application of the two-marginal
  reduction to the stochastic ground dynamic programming recursion `stochGroundCostToGo` is
  strictly suboptimal relative to `stochProbCostToGo`. On `State55 = {-2, -1, 1, 2}`,
  `Noise55 = {1, 2}`, `N = 2`, `μ₀ = ρ₂ = (1/2)(δ₋₂ + δ₋₁)`, the naive two-marginal transport
  cost evaluates to `1`, whereas `stochProbCostToGo` at stage `0` achieves `0`.

## Main declarations

- `Papers.arxiv_2302_13550.State54`, `Papers.arxiv_2302_13550.Input54`,
  `Papers.arxiv_2302_13550.m1`, `Papers.arxiv_2302_13550.z0`, `Papers.arxiv_2302_13550.p1`,
  `Papers.arxiv_2302_13550.uNeg`, `Papers.arxiv_2302_13550.uZero`,
  `Papers.arxiv_2302_13550.flipState`, `Papers.arxiv_2302_13550.dyn54`,
  `Papers.arxiv_2302_13550.stageCost54`, `Papers.arxiv_2302_13550.termCost54`,
  `Papers.arxiv_2302_13550.rho54`, `Papers.arxiv_2302_13550.mu54`,
  `Papers.arxiv_2302_13550.tildeGroundCost54`:
  data for the multi-marginal necessity counterexample.
- `Papers.arxiv_2302_13550.tildeGroundCost54_self`,
  `Papers.arxiv_2302_13550.tildeGroundCost54_flip`,
  `Papers.arxiv_2302_13550.tildeGroundCost54_flip_ne_six`,
  `Papers.arxiv_2302_13550.dpaStepCost_uZero_flip_eq_six`,
  `Papers.arxiv_2302_13550.trajCost_uZero_flip_eq_six`,
  `Papers.arxiv_2302_13550.twoMarginal_transportCost_counterexample54`,
  `Papers.arxiv_2302_13550.groundCostToGo_switching_counterexample54`,
  `Papers.arxiv_2302_13550.probCostToGo_counterexample54`,
  `Papers.arxiv_2302_13550.probOptimalCost_counterexample54`,
  `Papers.arxiv_2302_13550.probOptimalCost_counterexample54_lt_twoMarginal`,
  `Papers.arxiv_2302_13550.probCostToGo_counterexample54_lt_twoMarginal`:
  exact ground/probability-space evaluations and strict separation (`0 < 2`).
- `Papers.arxiv_2302_13550.State55`, `Papers.arxiv_2302_13550.Noise55`,
  `Papers.arxiv_2302_13550.sm2`, `Papers.arxiv_2302_13550.sm1`,
  `Papers.arxiv_2302_13550.sp1`, `Papers.arxiv_2302_13550.sp2`,
  `Papers.arxiv_2302_13550.w1`, `Papers.arxiv_2302_13550.w2`,
  `Papers.arxiv_2302_13550.negState55`, `Papers.arxiv_2302_13550.noiseToState55`,
  `Papers.arxiv_2302_13550.dyn55`, `Papers.arxiv_2302_13550.stageCost55`,
  `Papers.arxiv_2302_13550.termCost55`, `Papers.arxiv_2302_13550.xi55`,
  `Papers.arxiv_2302_13550.mu55`, `Papers.arxiv_2302_13550.rho55`,
  `Papers.arxiv_2302_13550.midMu55`:
  data for the stochastic local-noise counterexample.
- `Papers.arxiv_2302_13550.stochGroundCostToGo_stage1_pos`,
  `Papers.arxiv_2302_13550.stochGroundCostToGo_stage0_neg`,
  `Papers.arxiv_2302_13550.twoMarginal_stochTransportCost_counterexample55`,
  `Papers.arxiv_2302_13550.twoMarginal_stochTransportCost_stage1_counterexample55`,
  `Papers.arxiv_2302_13550.stochProbCostToGo_stage1_counterexample55`,
  `Papers.arxiv_2302_13550.stochProbCostToGo_stage0_counterexample55`,
  `Papers.arxiv_2302_13550.stochProbCostToGo_counterexample55_lt_twoMarginal`:
  exact stochastic ground/probability-space evaluations and strict separation (`0 < 1`).

## Source correspondence

- `sections/5_Examples.tex`:
  - Counterexample 5.3 (`sections/5_Examples.tex:158`): multi-marginal necessity counterexample.
  - Counterexample 5.4 (`sections/5_Examples.tex:349`): stochastic local-noise counterexample.

## Formalization notes

- `sections/5_Examples.tex:161` (Counterexample 5.3):
  the paper states `\tilde{j}_0(\pm 1, \mp 1) = 6`, obtained by applying `u_0 = 0` at stage `0`.
  However, applying `u_0 = -1` (sending `x_0 = \pm 1` to `x_1 = \mp 1`) and then `u_1 = 0`
  (sending `x_1 = \mp 1` to `x_2 = 0`) yields total cost `|\pm 1 - (\mp 1)|^2 + |\mp 1 - (\mp 1)|^2
  + |0 - (\mp 1)|^2 = 4 + 0 + 1 = 5 < 6`. We formalize the exact minimum `5`, refute `6`, and
  verify that choosing `u_0 = 0` yields `6`; the strict gap `0 < 2` remains valid unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2302_13550

namespace Papers.arxiv_2302_13550

private lemma isProbabilityMeasure_half_dirac_add_half_dirac {α : Type*} [MeasurableSpace α]
    (a b : α) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

private lemma map_half_add_half {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) (μ ν : Measure α) :
    ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν).map f =
      (2⁻¹ : ℝ≥0∞) • μ.map f + (2⁻¹ : ℝ≥0∞) • ν.map f := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable]

private lemma map_half_dirac_add_half_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (f : α → β) (a b : α) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b).map f =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (f a) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (f b) := by
  have hf : Measurable f := measurable_of_countable f
  rw [map_half_add_half f hf, Measure.map_dirac' hf, Measure.map_dirac' hf]

/-! ### Multi-marginal necessity counterexample -/

section MultiMarginalCounterexample

/-- Finite state and reference space `{-1, 0, 1}` for the multi-marginal necessity example. -/
abbrev State54 : Type := ↥({(-1 : ℝ), 0, 1} : Set ℝ)

/-- Finite input space `{-1, 0}` for the multi-marginal necessity example. -/
abbrev Input54 : Type := ↥({(-1 : ℝ), 0} : Set ℝ)

/-- Fintype instance on `State54`. -/
scoped instance instFintypeState54 : Fintype State54 :=
  (by simp : ({(-1 : ℝ), 0, 1} : Set ℝ).Finite).fintype

/-- Fintype instance on `Input54`. -/
scoped instance instFintypeInput54 : Fintype Input54 :=
  (by simp : ({(-1 : ℝ), 0} : Set ℝ).Finite).fintype

/-- Polish space instance on `State54`. -/
scoped instance instPolishSpaceState54 : PolishSpace State54 :=
  (by simp : ({(-1 : ℝ), 0, 1} : Set ℝ).Finite).isClosed.isClosedEmbedding_subtypeVal.polishSpace

/-- Polish space instance on `Input54`. -/
scoped instance instPolishSpaceInput54 : PolishSpace Input54 :=
  (by simp : ({(-1 : ℝ), 0} : Set ℝ).Finite).isClosed.isClosedEmbedding_subtypeVal.polishSpace

/-- State `-1` in `State54`. -/
def m1 : State54 := ⟨-1, by simp⟩

/-- State `0` in `State54`. -/
def z0 : State54 := ⟨0, by simp⟩

/-- State `1` in `State54`. -/
def p1 : State54 := ⟨1, by simp⟩

/-- Input `-1` in `Input54`. -/
def uNeg : Input54 := ⟨-1, by simp⟩

/-- Input `0` in `Input54`. -/
def uZero : Input54 := ⟨0, by simp⟩

@[simp] theorem m1_coe : (m1 : ℝ) = -1 := rfl
@[simp] theorem z0_coe : (z0 : ℝ) = 0 := rfl
@[simp] theorem p1_coe : (p1 : ℝ) = 1 := rfl
@[simp] theorem uNeg_coe : (uNeg : ℝ) = -1 := rfl
@[simp] theorem uZero_coe : (uZero : ℝ) = 0 := rfl

/-- Exhaustive case split on `State54`. -/
theorem state54_cases (x : State54) : x = m1 ∨ x = z0 ∨ x = p1 := by
  rcases x with ⟨x, hx⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Exhaustive case split on `Input54`. -/
theorem input54_cases (u : Input54) : u = uNeg ∨ u = uZero := by
  rcases u with ⟨u, hu⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Negation involution on `State54`. -/
def flipState (x : State54) : State54 :=
  ⟨-(x : ℝ), by
    rcases state54_cases x with rfl | rfl | rfl <;> simp⟩

/-- Definitional unfolding of `Papers.arxiv_2302_13550.flipState`. -/
theorem flipState_def (x : State54) : (flipState x : ℝ) = -(x : ℝ) := rfl

@[simp, grind =] theorem flipState_coe (x : State54) : (flipState x : ℝ) = -(x : ℝ) := rfl
@[simp] theorem flipState_m1 : flipState m1 = p1 := Subtype.ext (by norm_num)
@[simp] theorem flipState_z0 : flipState z0 = z0 := Subtype.ext (by norm_num)
@[simp] theorem flipState_p1 : flipState p1 = m1 := Subtype.ext (by norm_num)
@[simp] theorem flipState_flipState (x : State54) : flipState (flipState x) = x :=
  Subtype.ext (by simp)

/-- Multiplicative dynamics `x * u` for the multi-marginal necessity example. -/
def dyn54 (_ : Fin 2) (p : State54 × Input54) : State54 :=
  ⟨(p.1 : ℝ) * (p.2 : ℝ), by
    rcases p with ⟨x, u⟩
    rcases state54_cases x with rfl | rfl | rfl <;>
      rcases input54_cases u with rfl | rfl <;> simp⟩

/-- Definitional unfolding of `Papers.arxiv_2302_13550.dyn54`. -/
theorem dyn54_def (k : Fin 2) (p : State54 × Input54) :
    (dyn54 k p : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := rfl

@[simp, grind =] theorem dyn54_uNeg (k : Fin 2) (x : State54) :
    dyn54 k (x, uNeg) = flipState x := Subtype.ext (by simp [dyn54])

@[simp, grind =] theorem dyn54_uZero (k : Fin 2) (x : State54) :
    dyn54 k (x, uZero) = z0 := Subtype.ext (by simp [dyn54])

/-- Stage cost `edist x y ^ 2` for the multi-marginal necessity example. -/
def stageCost54 (_ : Fin 2) (q : (State54 × Input54) × State54) : ℝ≥0∞ :=
  edist q.1.1 q.2 ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_13550.stageCost54`. -/
theorem stageCost54_def (k : Fin 2) (q : (State54 × Input54) × State54) :
    stageCost54 k q = edist q.1.1 q.2 ^ 2 := rfl

@[simp, grind =] theorem stageCost54_apply (k : Fin 2) (x : State54) (u : Input54) (y : State54) :
    stageCost54 k ((x, u), y) = edist x y ^ 2 := rfl

/-- Terminal cost `edist x y ^ 2` for the multi-marginal necessity example. -/
def termCost54 (p : State54 × State54) : ℝ≥0∞ :=
  edist p.1 p.2 ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_13550.termCost54`. -/
theorem termCost54_def (p : State54 × State54) : termCost54 p = edist p.1 p.2 ^ 2 := rfl

@[simp, grind =] theorem termCost54_apply (x y : State54) :
    termCost54 (x, y) = edist x y ^ 2 := rfl

/-- Reference marginal `(1/2)(δ₋₁ + δ₁)` on `State54`. -/
def rho54 : Measure State54 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac m1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac p1

/-- Definitional unfolding of `Papers.arxiv_2302_13550.rho54`. -/
theorem rho54_def :
    rho54 = (2⁻¹ : ℝ≥0∞) • Measure.dirac m1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac p1 := rfl

/-- Initial state marginal `mu54 = rho54` on `State54`. -/
def mu54 : Measure State54 := rho54

/-- Definitional unfolding of `Papers.arxiv_2302_13550.mu54`. -/
theorem mu54_def : mu54 = rho54 := rfl

/-- Probability measure instance for `rho54`. -/
scoped instance instIsProbabilityMeasureRho54 : IsProbabilityMeasure rho54 :=
  isProbabilityMeasure_half_dirac_add_half_dirac m1 p1

/-- Probability measure instance for `mu54`. -/
scoped instance instIsProbabilityMeasureMu54 : IsProbabilityMeasure mu54 := by
  rw [mu54_def]
  infer_instance

/-- Naive constant-reference ground cost-to-go at stage `0`. -/
def tildeGroundCost54 (p : State54 × State54) : ℝ≥0∞ :=
  groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
    dyn54 stageCost54 termCost54 0 (p.1, fun _ ↦ p.2)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.tildeGroundCost54`. -/
theorem tildeGroundCost54_def (p : State54 × State54) :
    tildeGroundCost54 p =
      groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
        dyn54 stageCost54 termCost54 0 (p.1, fun _ ↦ p.2) := rfl

private lemma edist_sq_state54 (a b : State54) :
    edist a b ^ 2 = ENNReal.ofReal (((a : ℝ) - (b : ℝ)) ^ 2) := by
  rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma edist_sq_self_zero (a : State54) : edist a a ^ 2 = 0 := by simp

private lemma edist_sq_z0_pm {y : State54} (hy : y = m1 ∨ y = p1) :
    edist z0 y ^ 2 = 1 := by
  rw [edist_sq_state54]
  rcases hy with rfl | rfl <;> norm_num

private lemma edist_sq_flip_self {x : State54} (hx : x = m1 ∨ x = p1) :
    edist (flipState x) x ^ 2 = 4 := by
  rw [edist_sq_state54]
  rcases hx with rfl | rfl <;> norm_num

private lemma edist_sq_self_flip {x : State54} (hx : x = m1 ∨ x = p1) :
    edist x (flipState x) ^ 2 = 4 := by
  rw [edist_sq_state54]
  rcases hx with rfl | rfl <;> norm_num

private lemma groundCostToGo54_succ_zero
    (p : State54 × (TailIdx 2 (0 : Fin 2).succ → State54)) :
    groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      dyn54 stageCost54 termCost54 (0 : Fin 2).succ p =
      ⨅ u : Input54, stageCost54 1 ((p.1, u), p.2 ⟨1, by decide⟩) +
        termCost54 (dyn54 1 (p.1, u), p.2 ⟨2, by decide⟩) := by
  let p' : State54 × (∀ t : TailIdx 2 (1 : Fin 2).castSucc, State54) := (p.1, p.2)
  change groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
    dyn54 stageCost54 termCost54 (1 : Fin 2).castSucc p' = _
  rw [groundCostToGo_castSucc]
  refine iInf_congr fun u ↦ ?_
  have hlast := groundCostToGo_last (X := fun _ ↦ State54) (R := fun _ ↦ State54)
    (U := fun _ ↦ Input54) dyn54 stageCost54 termCost54
    (dyn54 1 (p'.1, u), fun t ↦ p'.2 (tailCastSucc t))
  exact congrArg₂ (· + ·) rfl hlast

private lemma groundCostToGo54_stage1_z0 {y : State54} (hy : y = m1 ∨ y = p1) :
    groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      dyn54 stageCost54 termCost54 (0 : Fin 2).succ (z0, fun _ ↦ y) = 2 := by
  rw [groundCostToGo54_succ_zero]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ uZero).trans_eq ?_
    simp only [stageCost54_apply, edist_sq_z0_pm hy, dyn54_uZero, termCost54_apply]
    norm_num
  · rcases input54_cases u with rfl | rfl
    · simp only [stageCost54_apply, edist_sq_z0_pm hy, dyn54_uNeg, flipState_z0, termCost54_apply]
      norm_num
    · simp only [stageCost54_apply, edist_sq_z0_pm hy, dyn54_uZero, termCost54_apply]
      norm_num

/-- Diagonal value of the naive constant-reference ground cost-to-go: for `x ∈ {-1, 1}`,
`tildeGroundCost54 (x, x) = 2`. -/
theorem tildeGroundCost54_self {x : State54} (hx : x = m1 ∨ x = p1) :
    tildeGroundCost54 (x, x) = 2 := by
  rw [tildeGroundCost54_def]
  change groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
    dyn54 stageCost54 termCost54 (0 : Fin 2).castSucc (x, fun _ ↦ x) = 2
  rw [groundCostToGo_castSucc]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ uZero).trans_eq ?_
    dsimp only
    rw [stageCost54_apply, edist_sq_self_zero, zero_add, dyn54_uZero]
    exact groundCostToGo54_stage1_z0 hx
  · rcases input54_cases u with rfl | rfl
    · dsimp only
      rw [stageCost54_apply, edist_sq_self_zero, zero_add, dyn54_uNeg,
        groundCostToGo54_succ_zero]
      refine le_iInf fun u1 ↦ ?_
      dsimp only
      rcases input54_cases u1 with rfl | rfl
      · simp only [stageCost54_apply, edist_sq_flip_self hx, dyn54_uNeg, flipState_flipState,
          termCost54_apply, edist_sq_self_zero, add_zero]
        norm_num
      · simp only [stageCost54_apply, edist_sq_flip_self hx, dyn54_uZero, termCost54_apply,
          edist_sq_z0_pm hx]
        norm_num
    · dsimp only
      rw [stageCost54_apply, edist_sq_self_zero, zero_add, dyn54_uZero]
      exact (groundCostToGo54_stage1_z0 hx).symm.le

/-- Off-diagonal value of the naive constant-reference ground cost-to-go: for `x ∈ {-1, 1}`,
`tildeGroundCost54 (x, flipState x) = 5`. -/
theorem tildeGroundCost54_flip {x : State54} (hx : x = m1 ∨ x = p1) :
    tildeGroundCost54 (x, flipState x) = 5 := by
  have hfx : flipState x = m1 ∨ flipState x = p1 := by
    rcases hx with rfl | rfl <;> simp
  have h1_ge : (1 : ℝ≥0∞) ≤ ⨅ u1 : Input54,
      stageCost54 1 ((flipState x, u1), flipState x) +
        termCost54 (dyn54 1 (flipState x, u1), flipState x) := by
    refine le_iInf fun u1 ↦ ?_
    rcases input54_cases u1 with rfl | rfl
    · simp [edist_sq_self_flip hx]
    · simp [edist_sq_z0_pm hfx]
  rw [tildeGroundCost54_def]
  change groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
    dyn54 stageCost54 termCost54 (0 : Fin 2).castSucc (x, fun _ ↦ flipState x) = 5
  rw [groundCostToGo_castSucc]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ uNeg).trans_eq ?_
    dsimp only
    rw [stageCost54_apply, edist_sq_self_flip hx, dyn54_uNeg, groundCostToGo54_succ_zero]
    have h1 : (⨅ u1 : Input54,
        stageCost54 1 ((flipState x, u1), flipState x) +
          termCost54 (dyn54 1 (flipState x, u1), flipState x)) = 1 :=
      le_antisymm ((iInf_le _ uZero).trans_eq (by simp [edist_sq_z0_pm hfx])) h1_ge
    dsimp only at h1 ⊢
    rw [h1]
    norm_num
  · rcases input54_cases u with rfl | rfl
    · dsimp only
      rw [stageCost54_apply, edist_sq_self_flip hx, dyn54_uNeg, groundCostToGo54_succ_zero]
      dsimp only at h1_ge ⊢
      calc (5 : ℝ≥0∞) = 4 + 1 := by norm_num
        _ ≤ 4 + ⨅ u1 : Input54,
            stageCost54 1 ((flipState x, u1), flipState x) +
              termCost54 (dyn54 1 (flipState x, u1), flipState x) := add_le_add le_rfl h1_ge
    · dsimp only
      rw [stageCost54_apply, edist_sq_self_flip hx, dyn54_uZero, groundCostToGo54_stage1_z0 hfx]
      norm_num

/-- Explicit refutation of the source claim that `tildeGroundCost54 (±1, ∓1) = 6`. -/
theorem tildeGroundCost54_flip_ne_six {x : State54} (hx : x = m1 ∨ x = p1) :
    tildeGroundCost54 (x, flipState x) ≠ 6 := by
  rw [tildeGroundCost54_flip hx]
  norm_num

/-- Applying `u₀ = 0` at the first stage against constant reference `flipState x` yields `6`,
explaining the suboptimal value reported in the source. -/
theorem dpaStepCost_uZero_flip_eq_six {x : State54} (hx : x = m1 ∨ x = p1) :
    dpaStepCost (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      dyn54 stageCost54 termCost54 0 x uZero (fun _ ↦ flipState x) = 6 := by
  have hfx : flipState x = m1 ∨ flipState x = p1 := by
    rcases hx with rfl | rfl <;> simp
  rw [dpaStepCost_apply, stageCost54_apply, edist_sq_self_flip hx, dyn54_uZero,
    groundCostToGo54_stage1_z0 hfx]
  norm_num

/-- Any ground control sequence starting with `u 0 = uZero` from `x ∈ {-1, 1}` against constant
reference `flipState x` incurs total trajectory cost `6`. -/
theorem trajCost_uZero_flip_eq_six {x : State54} (hx : x = m1 ∨ x = p1)
    {u : Fin 2 → Input54} (hu0 : u 0 = uZero) :
    termCost54 (groundStateTraj (X := fun _ ↦ State54) (U := fun _ ↦ Input54) dyn54 x u
        (Fin.last 2), flipState x) +
      ∑ k : Fin 2, stageCost54 k ((groundStateTraj (X := fun _ ↦ State54) (U := fun _ ↦ Input54)
        dyn54 x u k.castSucc, u k), flipState x) = 6 := by
  have hfx : flipState x = m1 ∨ flipState x = p1 := by
    rcases hx with rfl | rfl <;> simp
  have hx1 : groundStateTraj (X := fun _ ↦ State54) (U := fun _ ↦ Input54) dyn54 x u
      (1 : Fin 2).castSucc = z0 := by
    change groundStateTraj (X := fun _ ↦ State54) (U := fun _ ↦ Input54) dyn54 x u
      (0 : Fin 2).succ = z0
    rw [groundStateTraj_succ, show (0 : Fin 2).castSucc = 0 from rfl, groundStateTraj_zero, hu0,
      dyn54_uZero]
  have hx2 : groundStateTraj (X := fun _ ↦ State54) (U := fun _ ↦ Input54) dyn54 x u
      (Fin.last 2) = z0 := by
    change groundStateTraj (X := fun _ ↦ State54) (U := fun _ ↦ Input54) dyn54 x u
      (1 : Fin 2).succ = z0
    rw [groundStateTraj_succ, hx1]
    rcases input54_cases (u 1) with hu1 | hu1 <;> rw [hu1] <;> simp
  rw [Fin.sum_univ_two, hx2, hx1,
    show (0 : Fin 2).castSucc = 0 from rfl, groundStateTraj_zero,
    termCost54_apply, stageCost54_apply, stageCost54_apply,
    edist_sq_z0_pm hfx, edist_sq_self_flip hx]
  norm_num

private lemma ae_mem_pm_rho54 : ∀ᵐ x ∂rho54, x = m1 ∨ x = p1 := by
  rw [ae_iff, rho54_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' m1 (MeasurableSet.of_discrete),
    Measure.dirac_apply' p1 (MeasurableSet.of_discrete)]
  simp

/-- Naive two-marginal transport value for the multi-marginal necessity counterexample equals `2`.
-/
theorem twoMarginal_transportCost_counterexample54 :
    TauCeti.transportCost tildeGroundCost54 mu54 rho54 = 2 := by
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · have hcoup : TauCeti.IsCoupling mu54.diagonalCoupling mu54 rho54 := by
      simpa only [mu54_def] using rho54.isCoupling_diagonalCoupling
    have hint : ∫⁻ p, tildeGroundCost54 p ∂mu54.diagonalCoupling = 2 := by
      rw [← (mu54.measurePreserving_diagonal).map_eq, lintegral_map (measurable_of_countable _)
        (measurable_id'.prodMk measurable_id')]
      have hae : ∀ᵐ x ∂mu54, tildeGroundCost54 (x, x) = 2 :=
        (show ∀ᵐ x ∂mu54, x = m1 ∨ x = p1 by rw [mu54_def]; exact ae_mem_pm_rho54).mono
          fun x hx ↦ tildeGroundCost54_self hx
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    exact (TauCeti.transportCost_le_lintegral hcoup tildeGroundCost54).trans_eq hint
  · have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have h1 : ∀ᵐ p ∂π, p.1 = m1 ∨ p.1 = p1 :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae (by rw [mu54_def]; exact ae_mem_pm_rho54)
    have h2 : ∀ᵐ p ∂π, p.2 = m1 ∨ p.2 = p1 :=
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_pm_rho54
    have hge : ∀ᵐ p ∂π, (2 : ℝ≥0∞) ≤ tildeGroundCost54 p := by
      filter_upwards [h1, h2] with p hp1 hp2
      rcases p with ⟨x, y⟩
      dsimp only at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · rw [tildeGroundCost54_self (Or.inl rfl)]
      · rw [show p1 = flipState m1 from flipState_m1.symm,
          tildeGroundCost54_flip (Or.inl rfl)]; norm_num
      · rw [show m1 = flipState p1 from flipState_p1.symm,
          tildeGroundCost54_flip (Or.inr rfl)]; norm_num
      · rw [tildeGroundCost54_self (Or.inr rfl)]
    calc (2 : ℝ≥0∞) = ∫⁻ _, (2 : ℝ≥0∞) ∂π := by simp
      _ ≤ ∫⁻ p, tildeGroundCost54 p ∂π := lintegral_mono_ae hge

/-- On the switching reference trajectory `(x, flipState x, x)`, the ground cost-to-go at stage
`0` is `0` for every `x : State54`. -/
theorem groundCostToGo_switching_counterexample54 (x : State54) :
    groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      dyn54 stageCost54 termCost54 0
      (x, fun t ↦ if t.1 = 1 then flipState x else x) = 0 := by
  refine le_antisymm ?_ zero_le
  let rTail : ∀ t : TailIdx 2 (0 : Fin 2).castSucc, State54 :=
    fun t ↦ if t.1 = 1 then flipState x else x
  change groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
    dyn54 stageCost54 termCost54 (0 : Fin 2).castSucc (x, rTail) ≤ 0
  rw [groundCostToGo_castSucc]
  refine (iInf_le _ uNeg).trans_eq ?_
  dsimp only
  rw [stageCost54_apply, dyn54_uNeg, groundCostToGo54_succ_zero]
  dsimp only [rTail]
  have h0 : ((tailHead (0 : Fin 2).castSucc).1 : Fin 3) ≠ 1 := by decide
  have h2 : ((⟨2, by decide⟩ : TailIdx 2 (0 : Fin 2).succ).1 : Fin 3) ≠ 1 := by decide
  rw [ite_eq_right_iff.2 (fun h ↦ absurd h h0), edist_sq_self_zero, zero_add]
  refine le_antisymm ((iInf_le _ uNeg).trans_eq ?_) zero_le
  simp [h2]

/-- The multi-marginal probability-space optimal control problem for the counterexample achieves
exact cost `0`. -/
theorem probOptimalCost_counterexample54 :
    probOptimalCost (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      dyn54 stageCost54 termCost54 mu54 (fun _ ↦ rho54) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [probOptimalCost_eq_multiTransportCost_of_measurable
    (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
    (fun _ ↦ measurable_of_countable _) (fun _ ↦ measurable_of_countable _)
    (measurable_of_countable _) mu54 (fun _ ↦ rho54)]
  let Φ : State54 → ∀ j : Option (Fin 3), Option.elim' State54 (fun _ : Fin 3 ↦ State54) j :=
    fun x j ↦ match j with
      | none => x
      | some i => if i = 1 then flipState x else x
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun
    | none => measurable_id
    | some i => by
      dsimp only [Φ]
      split_ifs <;> exact measurable_of_countable _
  have hmap_flip : rho54.map flipState = rho54 := by
    rw [rho54_def, map_half_dirac_add_half_dirac, flipState_m1, flipState_p1, add_comm]
  have hmc : TauCeti.Measure.IsMultiCoupling (mu54.map Φ)
      (Option.rec (motive := fun j ↦
        Measure (Option.elim' State54 (fun _ : Fin 3 ↦ State54) j)) mu54 (fun _ ↦ rho54)) :=
    ⟨fun
      | none => by
        rw [Measure.map_map (measurable_pi_apply none) hΦ]
        exact Measure.map_id
      | some i => by
        rw [Measure.map_map (measurable_pi_apply (some i)) hΦ]
        have heq : (Function.eval (some i) ∘ Φ) = if i = 1 then flipState else id := by
          funext x
          dsimp only [Function.comp_apply, Function.eval, Φ]
          by_cases hi : i = 1 <;> simp [hi]
        rw [heq, mu54_def]
        split_ifs
        · exact hmap_flip
        · exact Measure.map_id⟩
  refine (multiTransportCost_le_lintegral hmc _).trans_eq ?_
  let ψ : (∀ j : Option (Fin 3), Option.elim' State54 (fun _ : Fin 3 ↦ State54) j) →
      State54 × (∀ t : TailIdx 2 0, State54) := fun q ↦ (q none, fun t ↦ q (some t.1))
  have hψ : Measurable ψ := (measurable_pi_apply none).prodMk
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (some t.1))
  have haem : AEMeasurable (fun q ↦
      groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
        dyn54 stageCost54 termCost54 0 (q none, fun t ↦ q (some t.1))) (mu54.map Φ) :=
    (aemeasurable_groundCostToGo_of_measurable
      (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      (fun _ ↦ measurable_of_countable _) (fun _ ↦ measurable_of_countable _)
      (measurable_of_countable _) 0 ((mu54.map Φ).map ψ)).comp_measurable hψ
  rw [lintegral_map' haem hΦ.aemeasurable]
  have hae : ∀ᵐ x ∂mu54,
      groundCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
        dyn54 stageCost54 termCost54 0 (Φ x none, fun t ↦ Φ x (some t.1)) = 0 :=
    ae_of_all _ fun x ↦ groundCostToGo_switching_counterexample54 x
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- The probability-space DP cost-to-go at stage `0` for the multi-marginal necessity
counterexample equals `0`. -/
theorem probCostToGo_counterexample54 :
    probCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
      dyn54 stageCost54 termCost54 0 mu54 (fun _ ↦ rho54) = 0 := by
  rw [← probOptimalCost_eq_probCostToGo_zero (X := fun _ ↦ State54) (R := fun _ ↦ State54)
    (U := fun _ ↦ Input54) dyn54 stageCost54 termCost54 mu54 (fun _ ↦ rho54)]
  exact probOptimalCost_counterexample54

/-- Strict separation in the multi-marginal necessity counterexample: the true probability-space
optimal cost (`0`) is strictly smaller than the naive two-marginal transport cost (`2`). -/
theorem probOptimalCost_counterexample54_lt_twoMarginal :
    probOptimalCost (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
        dyn54 stageCost54 termCost54 mu54 (fun _ ↦ rho54) <
      TauCeti.transportCost tildeGroundCost54 mu54 rho54 := by
  rw [probOptimalCost_counterexample54, twoMarginal_transportCost_counterexample54]
  norm_num

/-- Strict separation in probability-space DP form for the multi-marginal necessity
counterexample (`0 < 2`). -/
theorem probCostToGo_counterexample54_lt_twoMarginal :
    probCostToGo (X := fun _ ↦ State54) (R := fun _ ↦ State54) (U := fun _ ↦ Input54)
        dyn54 stageCost54 termCost54 0 mu54 (fun _ ↦ rho54) <
      TauCeti.transportCost tildeGroundCost54 mu54 rho54 := by
  rw [probCostToGo_counterexample54, twoMarginal_transportCost_counterexample54]
  norm_num

end MultiMarginalCounterexample

/-! ### Stochastic local-noise counterexample -/

section StochasticLocalNoiseCounterexample

/-- Finite state, input, and reference space `{-2, -1, 1, 2}` for the stochastic local-noise
counterexample. -/
abbrev State55 : Type := ↥({(-2 : ℝ), -1, 1, 2} : Set ℝ)

/-- Finite noise space `{1, 2}` for the stochastic local-noise counterexample. -/
abbrev Noise55 : Type := ↥({(1 : ℝ), 2} : Set ℝ)

/-- Fintype instance on `State55`. -/
scoped instance instFintypeState55 : Fintype State55 :=
  (by simp : ({(-2 : ℝ), -1, 1, 2} : Set ℝ).Finite).fintype

/-- Fintype instance on `Noise55`. -/
scoped instance instFintypeNoise55 : Fintype Noise55 :=
  (by simp : ({(1 : ℝ), 2} : Set ℝ).Finite).fintype

/-- Polish space instance on `State55`. -/
scoped instance instPolishSpaceState55 : PolishSpace State55 :=
  (by
    simp : ({(-2 : ℝ), -1, 1, 2} : Set ℝ).Finite).isClosed.isClosedEmbedding_subtypeVal.polishSpace

/-- Polish space instance on `Noise55`. -/
scoped instance instPolishSpaceNoise55 : PolishSpace Noise55 :=
  (by simp : ({(1 : ℝ), 2} : Set ℝ).Finite).isClosed.isClosedEmbedding_subtypeVal.polishSpace

/-- State `-2` in `State55`. -/
def sm2 : State55 := ⟨-2, by simp⟩

/-- State `-1` in `State55`. -/
def sm1 : State55 := ⟨-1, by simp⟩

/-- State `1` in `State55`. -/
def sp1 : State55 := ⟨1, by simp⟩

/-- State `2` in `State55`. -/
def sp2 : State55 := ⟨2, by simp⟩

/-- Noise `1` in `Noise55`. -/
def w1 : Noise55 := ⟨1, by simp⟩

/-- Noise `2` in `Noise55`. -/
def w2 : Noise55 := ⟨2, by simp⟩

@[simp] theorem sm2_coe : (sm2 : ℝ) = -2 := rfl
@[simp] theorem sm1_coe : (sm1 : ℝ) = -1 := rfl
@[simp] theorem sp1_coe : (sp1 : ℝ) = 1 := rfl
@[simp] theorem sp2_coe : (sp2 : ℝ) = 2 := rfl
@[simp] theorem w1_coe : (w1 : ℝ) = 1 := rfl
@[simp] theorem w2_coe : (w2 : ℝ) = 2 := rfl

private lemma sm1_ne_sm2 : sm1 ≠ sm2 := by
  intro h
  have hcoe := congrArg Subtype.val h
  norm_num at hcoe

/-- Exhaustive case split on `State55`. -/
theorem state55_cases (x : State55) : x = sm2 ∨ x = sm1 ∨ x = sp1 ∨ x = sp2 := by
  rcases x with ⟨x, hx⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Exhaustive case split on `Noise55`. -/
theorem noise55_cases (w : Noise55) : w = w1 ∨ w = w2 := by
  rcases w with ⟨w, hw⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Negation map `x ↦ -x` on `State55`. -/
def negState55 (x : State55) : State55 :=
  ⟨-(x : ℝ), by
    rcases state55_cases x with rfl | rfl | rfl | rfl <;> simp⟩

/-- Definitional unfolding of `Papers.arxiv_2302_13550.negState55`. -/
theorem negState55_def (x : State55) : (negState55 x : ℝ) = -(x : ℝ) := rfl

@[simp, grind =] theorem negState55_coe (x : State55) : (negState55 x : ℝ) = -(x : ℝ) := rfl
@[simp] theorem negState55_sm2 : negState55 sm2 = sp2 := Subtype.ext (by norm_num)
@[simp] theorem negState55_sm1 : negState55 sm1 = sp1 := Subtype.ext (by norm_num)
@[simp] theorem negState55_sp1 : negState55 sp1 = sm1 := Subtype.ext (by norm_num)
@[simp] theorem negState55_sp2 : negState55 sp2 = sm2 := Subtype.ext (by norm_num)

/-- Canonical inclusion `Noise55 → State55`. -/
def noiseToState55 (w : Noise55) : State55 :=
  ⟨(w : ℝ), by
    rcases noise55_cases w with rfl | rfl <;> simp⟩

/-- Definitional unfolding of `Papers.arxiv_2302_13550.noiseToState55`. -/
theorem noiseToState55_def (w : Noise55) : (noiseToState55 w : ℝ) = (w : ℝ) := rfl

@[simp, grind =] theorem noiseToState55_coe (w : Noise55) :
    (noiseToState55 w : ℝ) = (w : ℝ) := rfl
@[simp] theorem noiseToState55_w1 : noiseToState55 w1 = sp1 := Subtype.ext (by norm_num)
@[simp] theorem noiseToState55_w2 : noiseToState55 w2 = sp2 := Subtype.ext (by norm_num)

/-- Stochastic dynamics: if `x < 0` then move to noise `w`, otherwise move to input `u`. -/
def dyn55 (_ : Fin 2) (q : State55 × State55 × Noise55) : State55 :=
  if (q.1 : ℝ) < 0 then noiseToState55 q.2.2 else q.2.1

/-- Definitional unfolding of `Papers.arxiv_2302_13550.dyn55`. -/
theorem dyn55_def (k : Fin 2) (q : State55 × State55 × Noise55) :
    dyn55 k q = if (q.1 : ℝ) < 0 then noiseToState55 q.2.2 else q.2.1 := rfl

@[simp, grind =] theorem dyn55_apply (k : Fin 2) (x u : State55) (w : Noise55) :
    dyn55 k (x, u, w) = if (x : ℝ) < 0 then noiseToState55 w else u := rfl

/-- Stage cost: `2` when `x > 0` and `u = -x`, and `0` otherwise. -/
def stageCost55 (_ : Fin 2) (q : State55 × State55 × Noise55) : ℝ≥0∞ :=
  if 0 < (q.1 : ℝ) ∧ q.2.1 = negState55 q.1 then (2 : ℝ≥0∞) else 0

/-- Definitional unfolding of `Papers.arxiv_2302_13550.stageCost55`. -/
theorem stageCost55_def (k : Fin 2) (q : State55 × State55 × Noise55) :
    stageCost55 k q = if 0 < (q.1 : ℝ) ∧ q.2.1 = negState55 q.1 then (2 : ℝ≥0∞) else 0 := rfl

@[simp, grind =] theorem stageCost55_apply (k : Fin 2) (x u : State55) (w : Noise55) :
    stageCost55 k (x, u, w) = if 0 < (x : ℝ) ∧ u = negState55 x then (2 : ℝ≥0∞) else 0 := rfl

/-- Terminal diagonal constraint cost: `0` on `x = y` and `∞` otherwise. -/
def termCost55 : State55 × State55 → ℝ≥0∞ :=
  TauCeti.transportConstraintCost {p : State55 × State55 | p.1 = p.2}

/-- Definitional unfolding of `Papers.arxiv_2302_13550.termCost55`. -/
theorem termCost55_def :
    termCost55 = TauCeti.transportConstraintCost {p : State55 × State55 | p.1 = p.2} := rfl

@[simp] theorem termCost55_self (x : State55) : termCost55 (x, x) = 0 :=
  TauCeti.transportConstraintCost_of_mem rfl

/-- Off-diagonal terminal constraint cost is `∞`. -/
theorem termCost55_of_ne {x y : State55} (h : x ≠ y) : termCost55 (x, y) = ∞ :=
  TauCeti.transportConstraintCost_of_not_mem h

/-- Uniform noise distribution `(1/2)(δ₁ + δ₂)` on `Noise55`. -/
def xi55 (_ : Fin 2) : Measure Noise55 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac w1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac w2

/-- Definitional unfolding of `Papers.arxiv_2302_13550.xi55`. -/
theorem xi55_def (k : Fin 2) :
    xi55 k = (2⁻¹ : ℝ≥0∞) • Measure.dirac w1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac w2 := rfl

/-- Initial state distribution `(1/2)(δ₋₂ + δ₋₁)` on `State55`. -/
def mu55 : Measure State55 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac sm2 + (2⁻¹ : ℝ≥0∞) • Measure.dirac sm1

/-- Definitional unfolding of `Papers.arxiv_2302_13550.mu55`. -/
theorem mu55_def :
    mu55 = (2⁻¹ : ℝ≥0∞) • Measure.dirac sm2 + (2⁻¹ : ℝ≥0∞) • Measure.dirac sm1 := rfl

/-- Terminal reference distribution `rho55 = mu55` on `State55`. -/
def rho55 : Measure State55 := mu55

/-- Definitional unfolding of `Papers.arxiv_2302_13550.rho55`. -/
theorem rho55_def : rho55 = mu55 := rfl

/-- Intermediate positive state distribution `(1/2)(δ₁ + δ₂)` on `State55`. -/
def midMu55 : Measure State55 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac sp1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac sp2

/-- Definitional unfolding of `Papers.arxiv_2302_13550.midMu55`. -/
theorem midMu55_def :
    midMu55 = (2⁻¹ : ℝ≥0∞) • Measure.dirac sp1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac sp2 := rfl

/-- Probability measure instance for `xi55`. -/
scoped instance instIsProbabilityMeasureXi55 (k : Fin 2) : IsProbabilityMeasure (xi55 k) :=
  isProbabilityMeasure_half_dirac_add_half_dirac w1 w2

/-- Probability measure instance for `mu55`. -/
scoped instance instIsProbabilityMeasureMu55 : IsProbabilityMeasure mu55 :=
  isProbabilityMeasure_half_dirac_add_half_dirac sm2 sm1

/-- Probability measure instance for `rho55`. -/
scoped instance instIsProbabilityMeasureRho55 : IsProbabilityMeasure rho55 := by
  rw [rho55_def]
  infer_instance

/-- Probability measure instance for `midMu55`. -/
scoped instance instIsProbabilityMeasureMidMu55 : IsProbabilityMeasure midMu55 :=
  isProbabilityMeasure_half_dirac_add_half_dirac sp1 sp2

/-- Stage-1 stochastic ground cost-to-go for positive states: equals `2` if `y = -x`, else `0`. -/
theorem stochGroundCostToGo_stage1_pos {x : State55} (hx : 0 < (x : ℝ)) (y : State55) :
    stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
      (R := State55) dyn55 stageCost55 termCost55 xi55 1 (x, y) =
      if y = negState55 x then 2 else 0 := by
  change stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
    (R := State55) dyn55 stageCost55 termCost55 xi55 (1 : Fin 2).castSucc (x, y) = _
  rw [stochGroundCostToGo_castSucc]
  have hnot : ¬ (x : ℝ) < 0 := not_lt_of_gt hx
  have hterm : ∀ u : State55,
      ∫⁻ w, stageCost55 1 (x, u, w) +
          stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
            (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
            (1 : Fin 2).succ (dyn55 1 (x, u, w), y) ∂xi55 1 =
        (if u = negState55 x then (2 : ℝ≥0∞) else 0) + termCost55 (u, y) := fun u ↦ by
    have hint : ∀ w : Noise55,
        stageCost55 1 (x, u, w) +
            stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
              (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
              (Fin.last 2) (dyn55 1 (x, u, w), y) =
          (if u = negState55 x then (2 : ℝ≥0∞) else 0) + termCost55 (u, y) := fun w ↦ by
      rw [stochGroundCostToGo_last]
      simp [hx, hnot]
    simp_rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, hint, lintegral_const, measure_univ,
      mul_one]
  simp_rw [hterm]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ y).trans_eq ?_
    rw [termCost55_self, add_zero]
  · by_cases huy : u = y
    · subst huy; rw [termCost55_self, add_zero]
    · rw [termCost55_of_ne huy, add_top]; exact le_top

/-- Stage-0 stochastic ground cost-to-go on negative states and references equals `1`. -/
theorem stochGroundCostToGo_stage0_neg {x y : State55} (hx : (x : ℝ) < 0) (hy : (y : ℝ) < 0) :
    stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
      (R := State55) dyn55 stageCost55 termCost55 xi55 0 (x, y) = 1 := by
  change stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
    (R := State55) dyn55 stageCost55 termCost55 xi55 (0 : Fin 2).castSucc (x, y) = 1
  rw [stochGroundCostToGo_castSucc]
  have hnpos : ¬ 0 < (x : ℝ) := not_lt_of_gt hx
  have hstep : ∀ u : State55,
      ∫⁻ w, stageCost55 0 (x, u, w) +
          stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
            (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
            (0 : Fin 2).succ (dyn55 0 (x, u, w), y) ∂xi55 0 = 1 := fun u ↦ by
    have hint : ∀ w : Noise55,
        stageCost55 0 (x, u, w) +
            stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
              (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 1
              (dyn55 0 (x, u, w), y) =
          stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
            (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 1
            (noiseToState55 w, y) :=
      fun w ↦ by simp [hx, hnpos]
    rw [show (0 : Fin 2).succ = 1 from rfl]
    simp_rw [hint]
    rw [xi55_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _), noiseToState55_w1, noiseToState55_w2,
      stochGroundCostToGo_stage1_pos (by norm_num : 0 < (sp1 : ℝ)) y,
      stochGroundCostToGo_stage1_pos (by norm_num : 0 < (sp2 : ℝ)) y]
    rcases state55_cases y with rfl | rfl | rfl | rfl
    · simp [sm1_ne_sm2.symm, ENNReal.inv_mul_cancel]
    · simp [sm1_ne_sm2, ENNReal.inv_mul_cancel]
    · exfalso; exact absurd hy (by norm_num)
    · exfalso; exact absurd hy (by norm_num)
  simp_rw [hstep, iInf_const]

private lemma ae_mem_sm_mu55 : ∀ᵐ x ∂mu55, x = sm2 ∨ x = sm1 := by
  rw [ae_iff, mu55_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' sm2 (MeasurableSet.of_discrete),
    Measure.dirac_apply' sm1 (MeasurableSet.of_discrete)]
  simp

private lemma neg_of_mem_sm {x : State55} (hx : x = sm2 ∨ x = sm1) : (x : ℝ) < 0 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma ae_stochGroundCostToGo_eq_one {π : Measure (State55 × State55)}
    (hπ : TauCeti.IsCoupling π mu55 rho55) :
    ∀ᵐ p ∂π, stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
      (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 0 p = 1 := by
  have h1 : ∀ᵐ p ∂π, p.1 = sm2 ∨ p.1 = sm1 :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_sm_mu55
  have h2 : ∀ᵐ p ∂π, p.2 = sm2 ∨ p.2 = sm1 :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (by rw [rho55_def]; exact ae_mem_sm_mu55)
  filter_upwards [h1, h2] with p hp1 hp2
  exact stochGroundCostToGo_stage0_neg (neg_of_mem_sm hp1) (neg_of_mem_sm hp2)

/-- Naive two-marginal transport value using the stochastic ground cost-to-go equals `1`. -/
theorem twoMarginal_stochTransportCost_counterexample55 :
    TauCeti.transportCost
      (stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
        (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 0)
      mu55 rho55 = 1 := by
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · have hcoup : TauCeti.IsCoupling (mu55.prod rho55) mu55 rho55 :=
      TauCeti.isCoupling_prod mu55 rho55
    exact (TauCeti.transportCost_le_lintegral hcoup _).trans_eq <| by
      rw [lintegral_congr_ae (ae_stochGroundCostToGo_eq_one hcoup), lintegral_const,
        measure_univ, mul_one]
  · have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    rw [lintegral_congr_ae (ae_stochGroundCostToGo_eq_one hπ), lintegral_const,
      measure_univ, mul_one]

/-- At stage `1`, the two-marginal transport value with the stochastic ground cost-to-go from
`midMu55` to `rho55` equals `0`. -/
theorem twoMarginal_stochTransportCost_stage1_counterexample55 :
    TauCeti.transportCost
      (stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
        (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 1)
      midMu55 rho55 = 0 := by
  refine le_antisymm ?_ zero_le
  let lam1 : Measure (State55 × State55) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (sp1, sm2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (sp2, sm1)
  have hlam1_prob : IsProbabilityMeasure lam1 :=
    isProbabilityMeasure_half_dirac_add_half_dirac (sp1, sm2) (sp2, sm1)
  have hcoup : TauCeti.IsCoupling lam1 midMu55 rho55 :=
    ⟨by dsimp only [lam1]; rw [Measure.fst, map_half_dirac_add_half_dirac, midMu55_def],
     by dsimp only [lam1]; rw [Measure.snd, map_half_dirac_add_half_dirac, rho55_def, mu55_def]⟩
  refine (TauCeti.transportCost_le_lintegral hcoup _).trans_eq ?_
  dsimp only [lam1]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _),
    lintegral_dirac' _ (measurable_of_countable _),
    stochGroundCostToGo_stage1_pos (by norm_num : 0 < (sp1 : ℝ)) sm2,
    stochGroundCostToGo_stage1_pos (by norm_num : 0 < (sp2 : ℝ)) sm1]
  simp [sm1_ne_sm2, sm1_ne_sm2.symm]

/-- At stage `1`, the probability-space stochastic cost-to-go from `midMu55` to `rho55` equals `0`.
-/
theorem stochProbCostToGo_stage1_counterexample55 :
    stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
      (R := State55) dyn55 stageCost55 termCost55 xi55 1 midMu55 rho55 = 0 := by
  change stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
    (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
    (1 : Fin 2).castSucc midMu55 rho55 = 0
  refine le_antisymm ?_ zero_le
  let lam1 : Measure (State55 × State55) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (sp1, sm2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (sp2, sm1)
  have hlam1_prob : IsProbabilityMeasure lam1 :=
    isProbabilityMeasure_half_dirac_add_half_dirac (sp1, sm2) (sp2, sm1)
  have hlam1_fst : lam1.fst = midMu55 := by
    dsimp only [lam1]
    rw [Measure.fst, map_half_dirac_add_half_dirac, midMu55_def]
  have hc1 : TauCeti.transportCost
      (fun p : (State55 × State55) × Noise55 ↦ stageCost55 1 (p.1.1, p.1.2, p.2))
      lam1 (xi55 1) = 0 := by
    refine le_antisymm ?_ zero_le
    refine (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod lam1 (xi55 1)) _).trans_eq
      ?_
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    dsimp only [lam1]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _)]
    simp [stageCost55_apply, sm1_ne_sm2, sm1_ne_sm2.symm]
  have hnext : (lam1.prod (xi55 1)).map (fun p ↦ dyn55 1 (p.1.1, p.1.2, p.2)) = rho55 := by
    dsimp only [lam1]
    rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
      Measure.dirac_prod, Measure.dirac_prod,
      map_half_add_half _ (measurable_of_countable _),
      Measure.map_map (measurable_of_countable _) measurable_prodMk_left,
      Measure.map_map (measurable_of_countable _) measurable_prodMk_left]
    have hm1 : (xi55 1).map (fun w ↦ dyn55 1 (sp1, sm2, w)) = Measure.dirac sm2 := by
      have heq : (fun w ↦ dyn55 1 (sp1, sm2, w)) = fun _ ↦ sm2 := funext fun w ↦ by
        rw [dyn55_apply, ite_eq_right_iff]; intro h; exfalso; exact absurd h (by norm_num)
      rw [heq, Measure.map_const, measure_univ, one_smul]
    have hm2 : (xi55 1).map (fun w ↦ dyn55 1 (sp2, sm1, w)) = Measure.dirac sm1 := by
      have heq : (fun w ↦ dyn55 1 (sp2, sm1, w)) = fun _ ↦ sm1 := funext fun w ↦ by
        rw [dyn55_apply, ite_eq_right_iff]; intro h; exfalso; exact absurd h (by norm_num)
      rw [heq, Measure.map_const, measure_univ, one_smul]
    change (2⁻¹ : ℝ≥0∞) • (xi55 1).map (fun w ↦ dyn55 1 (sp1, sm2, w)) +
        (2⁻¹ : ℝ≥0∞) • (xi55 1).map (fun w ↦ dyn55 1 (sp2, sm1, w)) = rho55
    rw [hm1, hm2, rho55_def, mu55_def]
  have hc2 : stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
      (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
      (1 : Fin 2).succ ((lam1.prod (xi55 1)).map (fun p ↦ dyn55 1 (p.1.1, p.1.2, p.2)))
      rho55 = 0 := by
    rw [hnext, show (1 : Fin 2).succ = Fin.last 2 from rfl, stochProbCostToGo_last]
    refine le_antisymm ?_ zero_le
    refine (TauCeti.transportCost_le_lintegral rho55.isCoupling_diagonalCoupling
      termCost55).trans_eq ?_
    rw [← (rho55.measurePreserving_diagonal).map_eq, lintegral_map (measurable_of_countable _)
      (measurable_id'.prodMk measurable_id')]
    simp
  exact (stochProbCostToGo_le (X := fun _ ↦ State55) (U := fun _ ↦ State55)
    (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 hlam1_fst).trans_eq
    (by rw [hc1, hc2, zero_add])

/-- At stage `0`, the probability-space stochastic cost-to-go from `mu55` to `rho55` equals `0`. -/
theorem stochProbCostToGo_stage0_counterexample55 :
    stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
      (R := State55) dyn55 stageCost55 termCost55 xi55 0 mu55 rho55 = 0 := by
  change stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
    (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
    (0 : Fin 2).castSucc mu55 rho55 = 0
  refine le_antisymm ?_ zero_le
  let lam0 : Measure (State55 × State55) := mu55.prod (Measure.dirac sm1)
  have hlam0_prob : IsProbabilityMeasure lam0 := inferInstance
  have hlam0_fst : lam0.fst = mu55 := Measure.fst_prod
  have hc1 : TauCeti.transportCost
      (fun p : (State55 × State55) × Noise55 ↦ stageCost55 0 (p.1.1, p.1.2, p.2))
      lam0 (xi55 0) = 0 := by
    refine le_antisymm ?_ zero_le
    refine (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod lam0 (xi55 0)) _).trans_eq
      ?_
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    dsimp only [lam0]
    rw [Measure.prod_dirac, lintegral_map (measurable_of_countable _) measurable_prodMk_right]
    have hae : ∀ᵐ x ∂mu55, ∫⁻ w, stageCost55 0 (x, sm1, w) ∂xi55 0 = 0 :=
      ae_mem_sm_mu55.mono fun x hx ↦ by
        have hzero : ∀ w, stageCost55 0 (x, sm1, w) = 0 := fun w ↦ by
          rw [stageCost55_apply, ite_eq_right_iff]
          intro h
          exact absurd h.1 (not_lt_of_gt (neg_of_mem_sm hx))
        simp_rw [hzero]
        exact lintegral_zero
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hnext : (lam0.prod (xi55 0)).map (fun p ↦ dyn55 0 (p.1.1, p.1.2, p.2)) = midMu55 := by
    dsimp only [lam0]
    rw [mu55_def, Measure.prod_dirac, map_half_dirac_add_half_dirac,
      Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
      Measure.dirac_prod, Measure.dirac_prod,
      map_half_add_half _ (measurable_of_countable _),
      Measure.map_map (measurable_of_countable _) measurable_prodMk_left,
      Measure.map_map (measurable_of_countable _) measurable_prodMk_left]
    have hm (x : State55) (hx : (x : ℝ) < 0) :
        (xi55 0).map (fun w ↦ dyn55 0 (x, sm1, w)) = midMu55 := by
      have heq : (fun w ↦ dyn55 0 (x, sm1, w)) = noiseToState55 := funext fun w ↦ by
        rw [dyn55_apply, ite_eq_left_iff]; intro h; exact absurd hx h
      change (xi55 0).map (fun w ↦ dyn55 0 (x, sm1, w)) = midMu55
      rw [heq, xi55_def, map_half_dirac_add_half_dirac, noiseToState55_w1, noiseToState55_w2,
        midMu55_def]
    change (2⁻¹ : ℝ≥0∞) • (xi55 0).map (fun w ↦ dyn55 0 (sm2, sm1, w)) +
        (2⁻¹ : ℝ≥0∞) • (xi55 0).map (fun w ↦ dyn55 0 (sm1, sm1, w)) = midMu55
    rw [hm sm2 (by norm_num), hm sm1 (by norm_num), ← add_smul, ENNReal.inv_two_add_inv_two,
      one_smul]
  have hc2 : stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
      (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55
      (0 : Fin 2).succ ((lam0.prod (xi55 0)).map (fun p ↦ dyn55 0 (p.1.1, p.1.2, p.2)))
      rho55 = 0 := by
    rw [hnext, show (0 : Fin 2).succ = 1 from rfl, stochProbCostToGo_stage1_counterexample55]
  exact (stochProbCostToGo_le (X := fun _ ↦ State55) (U := fun _ ↦ State55)
    (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 hlam0_fst).trans_eq
    (by rw [hc1, hc2, zero_add])

/-- Strict separation in the stochastic local-noise counterexample: the probability-space
stochastic DP value (`0`) is strictly smaller than the naive two-marginal transport value (`1`).
-/
theorem stochProbCostToGo_counterexample55_lt_twoMarginal :
    stochProbCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55) (W := fun _ ↦ Noise55)
        (R := State55) dyn55 stageCost55 termCost55 xi55 0 mu55 rho55 <
      TauCeti.transportCost
        (stochGroundCostToGo (X := fun _ ↦ State55) (U := fun _ ↦ State55)
          (W := fun _ ↦ Noise55) (R := State55) dyn55 stageCost55 termCost55 xi55 0)
        mu55 rho55 := by
  rw [stochProbCostToGo_stage0_counterexample55, twoMarginal_stochTransportCost_counterexample55]
  exact zero_lt_one

end StochasticLocalNoiseCounterexample

end Papers.arxiv_2302_13550
