/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lorenzi, Fiona R. Macfarlane, Kevin
   J. Painter, "Derivation and travelling wave analysis of phenotype-structured haptotaxis
   models of cancer invasion", arXiv:2310.19933, https://arxiv.org/abs/2310.19933, DOI:
   https://doi.org/10.1017/S0956792524000056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19933.ModelAssumptions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Individual-Based Phenotype-Structured Haptotaxis Model

Formalizes the 1D spatial, phenotype-structured individual-based model of cancer invasion under
standard Lean axioms from T. Lorenzi, F. R. Macfarlane, and K. J. Painter, *Derivation and
travelling wave analysis of phenotype-structured haptotaxis models of cancer invasion*
(`arXiv:2310.19933v3`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2310_19933`:
* Lattice coordinates and discrete cell densities: `latticeTime`, `latticeSpace`,
  `latticePhenotype`, `ibCellPopDensity`, `ibCellDensity`, and `ibCellDensity_ibCellPopDensity`.
* Undirected spatial movement probabilities: `randMoveLeftProb`, `randMoveRightProb`,
  `randMoveStayProb`, and their positivity, bounds, and partition-of-unity properties.
* Haptotactic spatial movement probabilities: `haptoMoveLeftProb`, `haptoMoveRightProb`,
  `haptoMoveStayProb`, probability bounds, strict-positivity characterization
  `haptoMoveProb_sum_pos_iff`, and counterexamples `haptoMoveProb_sum_zero_at_epithelial` and
  `haptoMoveProb_sum_zero_on_uniform_ecm`.
* Spontaneous phenotypic change probabilities and no-flux transition kernel: `phenoDownProb`,
  `phenoUpProb`, `phenoStayProb`, `phenoTransProb`, `phenoTransProb_nonneg`, and
  `phenoTransProb_sum_eq_one`.
* Density- and phenotype-dependent cell division/death probabilities and discrete cell mass
  balance: `cellDeathProb`, `cellDivProb`, `cellQuiescentProb`, `cellDivProb_eq_zero_of_ge_rhoMax`,
  `ibCellMasterStep`, `ibCellMasterStep_eq_nine_point_interior`,
  `ibCellMasterStep_exceeds_rhoMax_counterexample`,
  `ibCellMasterStep_uniform_ecm_exceeds_rhoMax_counterexample`, `ibProlifRandWalkStep`, and
  `ibProlifRandWalk_density_le_rhoMax`.
* Matrix-degrading enzyme (MDE) and extracellular matrix (ECM) difference equations:
  `discreteLaplacian1D`, `ibMdeStep`, `ibEcmStep`, `ibMdeStep_nonneg`, `ibMde_nonneg_of_seq`,
  `ibEcm_mem_Icc`, `ibEcm_le_self_succ`, and `ibEcm_antitone`.

## Source correspondence

* `Arxiv_Final.tex` (`arXiv:2310.19933v3`):
  * Section 2: `latticeTime`, `latticeSpace`, `latticePhenotype`,
    `ibCellPopDensity`, `ibCellDensity`, `ibCellDensity_ibCellPopDensity`.
  * Section 2.1.1: `randMoveLeftProb`, `randMoveRightProb`,
    `randMoveStayProb`.
  * Section 2.1.2: `haptoMoveLeftProb`, `haptoMoveRightProb`,
    `haptoMoveStayProb`, `haptoMoveProb_sum_le_one`, `haptoMoveProb_sum_pos_iff`.
  * Section 2.1.3: `phenoDownProb`, `phenoUpProb`,
    `phenoStayProb`, `phenoTransProb`, `phenoTransProb_sum_eq_one`.
  * Section 2.1.4 & Appendix A.1.1: `cellDeathProb`, `cellDivProb`, `cellQuiescentProb`,
    `cellDivProb_eq_zero_of_ge_rhoMax`, `ibCellMasterStep`, `ibProlifRandWalkStep`,
    `ibProlifRandWalk_density_le_rhoMax`.
  * Section 2.2.1–2.2.2: `discreteLaplacian1D`, `ibMdeStep`, `ibEcmStep`,
    `ibMdeStep_nonneg`, `ibEcm_mem_Icc`.

## Formalization Notes

* Section 2.1.2 (Eq. (2.4), line 201 of `arXiv:2310.19933v3`): the sum of
  haptotactic movement probabilities satisfies `0 ≤ P_{HL} + P_{HR} ≤ 1` rather than strict
  positivity `0 < P_{HL} + P_{HR}` for all `(i, j, k)`, as it vanishes identically at the
  epithelial boundary `y_0 = 0` (`haptoMoveProb_sum_zero_at_epithelial`) and on spatially uniform
  pre-invasion ECM `E ≡ EMax` (`haptoMoveProb_sum_zero_on_uniform_ecm`); the exact characterization
  is `haptoMoveProb_sum_pos_iff`.
* Section 2.1.4 (Eq. (2.9)–(2.10), lines 239–248 of
  `arXiv:2310.19933v3`): while `P_B = 0` holds whenever `ρ_i^k ≥ ρMax`
  (`cellDivProb_eq_zero_of_ge_rhoMax`), haptotactic influx up an ECM gradient into a local ECM
  peak can drive `ρ_0^1 > ρMax` in one step even when `ρ_i^0 ≤ ρMax` everywhere
  (`ibCellMasterStep_exceeds_rhoMax_counterexample`). Moreover, even on spatially uniform ECM
  (`E ≡ 1`, zero haptotactic drift), the post-motility proliferation ordering of Eq. (A.1)
  (`ibCellMasterStep`, multiplying incoming density by `1 + τ * R(y_j, ρ_i^k)` evaluated at the
  destination site's pre-step density `ρ_i^k`) can violate `ρ_i^1 ≤ ρMax` when cells diffuse into
  a sparser site (`ibCellMasterStep_uniform_ecm_exceeds_rhoMax_counterexample`). Replacing that
  ordering with `ibProlifRandWalkStep` (applying proliferation at the source site before unbiased
  phenotypic and spatial random walk, a benign `O(τ)` reordering of Eq. (A.1) even at `η = 0`)
  preserves `ρ_i^k ≤ ρMax` for all `(k, i)` under `τ * α ≤ 1`
  (`ibProlifRandWalk_density_le_rhoMax`).

-/

public section

noncomputable section

namespace Papers.arxiv_2310_19933

/-! ### 1. Lattice Discretization and Discrete Cell Densities -/

section LatticeAndDensities

/-- Discrete time grid point `t_k = k * τ` for time-step `τ` and index `k ∈ ℕ`. -/
def latticeTime (τ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * τ

theorem latticeTime_def (τ : ℝ) : latticeTime τ = fun k : ℕ ↦ (k : ℝ) * τ := by rfl

@[simp, grind =]
theorem latticeTime_apply (τ : ℝ) (k : ℕ) : latticeTime τ k = (k : ℝ) * τ := by rfl

/-- One-step increment identity `t_{k+1} = t_k + τ`. -/
theorem latticeTime_succ (τ : ℝ) (k : ℕ) :
    latticeTime τ (k + 1) = latticeTime τ k + τ := by
  simp only [latticeTime_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Nonnegativity of discrete time points when `0 ≤ τ`. -/
theorem latticeTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) : 0 ≤ latticeTime τ k := by
  rw [latticeTime_apply]; positivity

/-- Discrete 1D spatial grid point `x_i = i * Δx` for space-step `Δx` and index `i ∈ ℤ`. -/
def latticeSpace (Δx : ℝ) (i : ℤ) : ℝ := (i : ℝ) * Δx

theorem latticeSpace_def (Δx : ℝ) : latticeSpace Δx = fun i : ℤ ↦ (i : ℝ) * Δx := by rfl

@[simp, grind =]
theorem latticeSpace_apply (Δx : ℝ) (i : ℤ) : latticeSpace Δx i = (i : ℝ) * Δx := by rfl

/-- Rightward spatial step identity `x_{i+1} = x_i + Δx`. -/
theorem latticeSpace_add_one (Δx : ℝ) (i : ℤ) :
    latticeSpace Δx (i + 1) = latticeSpace Δx i + Δx := by
  simp only [latticeSpace_apply, Int.cast_add, Int.cast_one]; ring

/-- Leftward spatial step identity `x_{i-1} = x_i - Δx`. -/
theorem latticeSpace_sub_one (Δx : ℝ) (i : ℤ) :
    latticeSpace Δx (i - 1) = latticeSpace Δx i - Δx := by
  simp only [latticeSpace_apply, Int.cast_sub, Int.cast_one]; ring

/-- Discrete phenotype grid point `y_j = j * Δy` for phenotype-step `Δy` and index `j ∈ ℕ`. -/
def latticePhenotype (Δy : ℝ) (j : ℕ) : ℝ := (j : ℝ) * Δy

theorem latticePhenotype_def (Δy : ℝ) : latticePhenotype Δy = fun j : ℕ ↦ (j : ℝ) * Δy := by rfl

@[simp, grind =]
theorem latticePhenotype_apply (Δy : ℝ) (j : ℕ) : latticePhenotype Δy j = (j : ℝ) * Δy := by rfl

/-- Nonnegativity of discrete phenotype points when `0 ≤ Δy`. -/
theorem latticePhenotype_nonneg {Δy : ℝ} (hΔy : 0 ≤ Δy) (j : ℕ) :
    0 ≤ latticePhenotype Δy j := by
  rw [latticePhenotype_apply]; positivity

/-- Membership `y_j ∈ [0, y_J]` whenever `0 ≤ Δy` and `j ≤ J`. -/
theorem latticePhenotype_mem_Icc_top {Δy : ℝ} (hΔy : 0 ≤ Δy) {J j : ℕ} (hj : j ≤ J) :
    latticePhenotype Δy j ∈ Set.Icc 0 (latticePhenotype Δy J) := by
  simp only [latticePhenotype_apply]
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hΔy⟩

private lemma latticePhenotype_mem_Icc {Δy Y : ℝ} {J j : ℕ} (hΔy : 0 ≤ Δy)
    (hJY : (J : ℝ) * Δy ≤ Y) (hj : j ≤ J) :
    latticePhenotype Δy j ∈ Set.Icc 0 Y :=
  ⟨(latticePhenotype_mem_Icc_top hΔy hj).1,
    ((latticePhenotype_mem_Icc_top hΔy hj).2.trans_eq (latticePhenotype_apply Δy J)).trans hJY⟩

/-- Discrete cell population density `n_{i,j} = N_{i,j} / (Δx * Δy)` associated with integer
agent counts `N : ℤ → ℕ → ℕ`. -/
def ibCellPopDensity (Δx Δy : ℝ) (N : ℤ → ℕ → ℕ) (i : ℤ) (j : ℕ) : ℝ :=
  (N i j : ℝ) / (Δx * Δy)

theorem ibCellPopDensity_def (Δx Δy : ℝ) (N : ℤ → ℕ → ℕ) :
    ibCellPopDensity Δx Δy N = fun i j ↦ (N i j : ℝ) / (Δx * Δy) := by rfl

@[simp, grind =]
theorem ibCellPopDensity_apply (Δx Δy : ℝ) (N : ℤ → ℕ → ℕ) (i : ℤ) (j : ℕ) :
    ibCellPopDensity Δx Δy N i j = (N i j : ℝ) / (Δx * Δy) := by rfl

/-- Nonnegativity of `ibCellPopDensity` for positive grid steps `0 < Δx` and `0 < Δy`. -/
theorem ibCellPopDensity_nonneg {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (N : ℤ → ℕ → ℕ) (i : ℤ) (j : ℕ) :
    0 ≤ ibCellPopDensity Δx Δy N i j := by
  rw [ibCellPopDensity_apply]
  exact div_nonneg (Nat.cast_nonneg _) (mul_pos hΔx hΔy).le

/-- Discrete total cell density `ρ_i = Δy * ∑_{j=0}^J n_{i,j}` at spatial node `i`. -/
def ibCellDensity (Δy : ℝ) (J : ℕ) (n : ℤ → ℕ → ℝ) (i : ℤ) : ℝ :=
  Δy * ∑ j ∈ Finset.range (J + 1), n i j

theorem ibCellDensity_def (Δy : ℝ) (J : ℕ) (n : ℤ → ℕ → ℝ) :
    ibCellDensity Δy J n = fun i ↦ Δy * ∑ j ∈ Finset.range (J + 1), n i j := by rfl

@[simp, grind =]
theorem ibCellDensity_apply (Δy : ℝ) (J : ℕ) (n : ℤ → ℕ → ℝ) (i : ℤ) :
    ibCellDensity Δy J n i = Δy * ∑ j ∈ Finset.range (J + 1), n i j := by rfl

/-- Nonnegativity of `ibCellDensity` when `0 ≤ Δy` and `n i j ≥ 0` on `{0, ..., J}`. -/
theorem ibCellDensity_nonneg {Δy : ℝ} {J : ℕ} {n : ℤ → ℕ → ℝ} (hΔy : 0 ≤ Δy) (i : ℤ)
    (hn : ∀ j ≤ J, 0 ≤ n i j) :
    0 ≤ ibCellDensity Δy J n i := by
  rw [ibCellDensity_apply]
  exact mul_nonneg hΔy
    (Finset.sum_nonneg fun j hj ↦ hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Consistency between total cell density `ibCellDensity` and population density
`ibCellPopDensity`: the phenotype step `Δy` cancels so `ρ_i = (∑_{j=0}^J N_{i,j}) / Δx`. -/
theorem ibCellDensity_ibCellPopDensity {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (J : ℕ) (N : ℤ → ℕ → ℕ) (i : ℤ) :
    ibCellDensity Δy J (ibCellPopDensity Δx Δy N) i =
      (∑ j ∈ Finset.range (J + 1), (N i j : ℝ)) / Δx := by
  rw [ibCellDensity_apply]
  simp only [ibCellPopDensity_apply, ← Finset.sum_div]
  have hΔx_ne : Δx ≠ 0 := hΔx.ne'
  have hΔy_ne : Δy ≠ 0 := hΔy.ne'
  field_simp

/-- Nonnegativity of the total cell density associated with integer agent counts. -/
theorem ibCellDensity_ibCellPopDensity_nonneg {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (J : ℕ) (N : ℤ → ℕ → ℕ) (i : ℤ) :
    0 ≤ ibCellDensity Δy J (ibCellPopDensity Δx Δy N) i :=
  ibCellDensity_nonneg hΔy.le i fun j _ ↦ ibCellPopDensity_nonneg hΔx hΔy N i j

end LatticeAndDensities

/-! ### 2. Undirected Random Cell Movement -/

section RandomMovement

/-- Probability `P_L = θ / 2` that a cell moves left by one lattice step via undirected motion. -/
def randMoveLeftProb (θ : ℝ) : ℝ := θ / 2

theorem randMoveLeftProb_def : randMoveLeftProb = fun θ : ℝ ↦ θ / 2 := by rfl

@[simp, grind =]
theorem randMoveLeftProb_apply (θ : ℝ) : randMoveLeftProb θ = θ / 2 := by rfl

/-- Probability `P_R = θ / 2` that a cell moves right by one lattice step via undirected motion. -/
def randMoveRightProb (θ : ℝ) : ℝ := θ / 2

theorem randMoveRightProb_def : randMoveRightProb = fun θ : ℝ ↦ θ / 2 := by rfl

@[simp, grind =]
theorem randMoveRightProb_apply (θ : ℝ) : randMoveRightProb θ = θ / 2 := by rfl

/-- Probability `P_S = 1 - (P_L + P_R)` that a cell does not undergo undirected spatial motion. -/
def randMoveStayProb (θ : ℝ) : ℝ := 1 - (randMoveLeftProb θ + randMoveRightProb θ)

theorem randMoveStayProb_def :
    randMoveStayProb = fun θ : ℝ ↦ 1 - (randMoveLeftProb θ + randMoveRightProb θ) := by rfl

@[simp, grind =]
theorem randMoveStayProb_apply (θ : ℝ) :
    randMoveStayProb θ = 1 - (randMoveLeftProb θ + randMoveRightProb θ) := by rfl

/-- Simplified form `P_S = 1 - θ` for the undirected stay probability. -/
theorem randMoveStayProb_eq_one_sub (θ : ℝ) : randMoveStayProb θ = 1 - θ := by
  simp only [randMoveStayProb_apply, randMoveLeftProb_apply, randMoveRightProb_apply]; ring

/-- Partition of unity `P_L + P_R + P_S = 1` for undirected spatial movement. -/
theorem randMoveProb_sum_eq_one (θ : ℝ) :
    randMoveLeftProb θ + randMoveRightProb θ + randMoveStayProb θ = 1 := by
  rw [randMoveStayProb_apply]; ring

/-- Membership `P_L ∈ (0, 1/2]` when `θ ∈ (0, 1]`. -/
theorem randMoveLeftProb_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    randMoveLeftProb θ ∈ Set.Ioc 0 (1 / 2) := by
  rw [randMoveLeftProb_apply]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Membership `P_R ∈ (0, 1/2]` when `θ ∈ (0, 1]`. -/
theorem randMoveRightProb_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    randMoveRightProb θ ∈ Set.Ioc 0 (1 / 2) := by
  rw [randMoveRightProb_apply]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Strict positivity `0 < P_L` when `θ ∈ (0, 1]`. -/
theorem randMoveLeftProb_pos {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : 0 < randMoveLeftProb θ :=
  (randMoveLeftProb_mem_Ioc hθ).1

/-- Upper bound `P_L ≤ 1 / 2` when `θ ∈ (0, 1]`. -/
theorem randMoveLeftProb_le_half {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : randMoveLeftProb θ ≤ 1 / 2 :=
  (randMoveLeftProb_mem_Ioc hθ).2

/-- Membership `P_S ∈ [0, 1)` when `θ ∈ (0, 1]`. -/
theorem randMoveStayProb_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    randMoveStayProb θ ∈ Set.Ico 0 1 := by
  rw [randMoveStayProb_eq_one_sub]; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Nonnegativity `0 ≤ P_S` when `θ ∈ (0, 1]`. -/
theorem randMoveStayProb_nonneg {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : 0 ≤ randMoveStayProb θ :=
  (randMoveStayProb_mem_Ico hθ).1

/-- Strict upper bound `P_S < 1` when `θ ∈ (0, 1]`. -/
theorem randMoveStayProb_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : randMoveStayProb θ < 1 :=
  (randMoveStayProb_mem_Ico hθ).2

end RandomMovement

/-! ### 3. Haptotactic Cell Movement -/

section HaptotacticMovement

/-- Haptotactic leftward movement probability
`P_{HL} = η * μ(y) * max(0, E_{i-1} - E_i) / (2 * EMax)`. -/
def haptoMoveLeftProb (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) : ℝ :=
  η * μ y * max 0 (E (i - 1) - E i) / (2 * EMax)

theorem haptoMoveLeftProb_def (η EMax : ℝ) (μ : ℝ → ℝ) :
    haptoMoveLeftProb η EMax μ =
      fun y E i ↦ η * μ y * max 0 (E (i - 1) - E i) / (2 * EMax) := by rfl

@[simp, grind =]
theorem haptoMoveLeftProb_apply (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) :
    haptoMoveLeftProb η EMax μ y E i =
      η * μ y * max 0 (E (i - 1) - E i) / (2 * EMax) := by rfl

/-- Haptotactic rightward movement probability
`P_{HR} = η * μ(y) * max(0, E_{i+1} - E_i) / (2 * EMax)`. -/
def haptoMoveRightProb (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) : ℝ :=
  η * μ y * max 0 (E (i + 1) - E i) / (2 * EMax)

theorem haptoMoveRightProb_def (η EMax : ℝ) (μ : ℝ → ℝ) :
    haptoMoveRightProb η EMax μ =
      fun y E i ↦ η * μ y * max 0 (E (i + 1) - E i) / (2 * EMax) := by rfl

@[simp, grind =]
theorem haptoMoveRightProb_apply (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) :
    haptoMoveRightProb η EMax μ y E i =
      η * μ y * max 0 (E (i + 1) - E i) / (2 * EMax) := by rfl

/-- Probability `P_{HS} = 1 - (P_{HL} + P_{HR})` of not undergoing haptotactic movement. -/
def haptoMoveStayProb (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) : ℝ :=
  1 - (haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i)

theorem haptoMoveStayProb_def (η EMax : ℝ) (μ : ℝ → ℝ) :
    haptoMoveStayProb η EMax μ =
      fun y E i ↦ 1 - (haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i) := by
  rfl

@[simp, grind =]
theorem haptoMoveStayProb_apply (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) :
    haptoMoveStayProb η EMax μ y E i =
      1 - (haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i) := by rfl

/-- Partition of unity `P_{HL} + P_{HR} + P_{HS} = 1` for haptotactic movement. -/
theorem haptoMoveProb_sum_eq_one (η EMax : ℝ) (μ : ℝ → ℝ) (y : ℝ) (E : ℤ → ℝ) (i : ℤ) :
    haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i +
      haptoMoveStayProb η EMax μ y E i = 1 := by
  rw [haptoMoveStayProb_apply]; ring

/-- Nonnegativity `0 ≤ P_{HL}` for `y ∈ [0, Y]`, `0 < η`, and `0 < EMax`. -/
theorem haptoMoveLeftProb_nonneg {Y η EMax : ℝ} {μ : ℝ → ℝ} {y : ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hy : y ∈ Set.Icc 0 Y)
    (hη : 0 < η) (hEMax : 0 < EMax) (E : ℤ → ℝ) (i : ℤ) :
    0 ≤ haptoMoveLeftProb η EMax μ y E i := by
  rw [haptoMoveLeftProb_apply]
  exact div_nonneg (mul_nonneg (mul_nonneg hη.le (hμ.nonneg_of_mem_Icc hy)) (le_max_left 0 _))
    (mul_pos two_pos hEMax).le

/-- Nonnegativity `0 ≤ P_{HR}` for `y ∈ [0, Y]`, `0 < η`, and `0 < EMax`. -/
theorem haptoMoveRightProb_nonneg {Y η EMax : ℝ} {μ : ℝ → ℝ} {y : ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hy : y ∈ Set.Icc 0 Y)
    (hη : 0 < η) (hEMax : 0 < EMax) (E : ℤ → ℝ) (i : ℤ) :
    0 ≤ haptoMoveRightProb η EMax μ y E i := by
  rw [haptoMoveRightProb_apply]
  exact div_nonneg (mul_nonneg (mul_nonneg hη.le (hμ.nonneg_of_mem_Icc hy)) (le_max_left 0 _))
    (mul_pos two_pos hEMax).le

/-- Nonnegativity `0 ≤ P_{HL} + P_{HR}` for `y ∈ [0, Y]`, `0 < η`, and `0 < EMax`. -/
theorem haptoMoveProb_sum_nonneg {Y η EMax : ℝ} {μ : ℝ → ℝ} {y : ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hy : y ∈ Set.Icc 0 Y)
    (hη : 0 < η) (hEMax : 0 < EMax) (E : ℤ → ℝ) (i : ℤ) :
    0 ≤ haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i :=
  add_nonneg (haptoMoveLeftProb_nonneg hμ hy hη hEMax E i)
    (haptoMoveRightProb_nonneg hμ hy hη hEMax E i)

/-- Upper bound `P_{HL} + P_{HR} ≤ 1` when `η * μ(y) ≤ 1` and `E_m ∈ [0, EMax]` for all `m`. -/
theorem haptoMoveProb_sum_le_one {Y η EMax : ℝ} {μ : ℝ → ℝ} {y : ℝ} {E : ℤ → ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hy : y ∈ Set.Icc 0 Y)
    (hη : 0 < η) (hEMax : 0 < EMax) (hημ : η * μ y ≤ 1)
    (hE : ∀ m : ℤ, E m ∈ Set.Icc 0 EMax) (i : ℤ) :
    haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i ≤ 1 := by
  rw [haptoMoveLeftProb_apply, haptoMoveRightProb_apply, ← add_div,
    div_le_one (mul_pos two_pos hEMax)]
  have hημ_nn : 0 ≤ η * μ y := mul_nonneg hη.le (hμ.nonneg_of_mem_Icc hy)
  have hL_le : max 0 (E (i - 1) - E i) ≤ EMax :=
    max_le hEMax.le (by linarith [(hE (i - 1)).2, (hE i).1])
  have hR_le : max 0 (E (i + 1) - E i) ≤ EMax :=
    max_le hEMax.le (by linarith [(hE (i + 1)).2, (hE i).1])
  have hsum_nn : 0 ≤ max 0 (E (i - 1) - E i) + max 0 (E (i + 1) - E i) :=
    add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  calc
    η * μ y * max 0 (E (i - 1) - E i) + η * μ y * max 0 (E (i + 1) - E i)
        = (η * μ y) * (max 0 (E (i - 1) - E i) + max 0 (E (i + 1) - E i)) := by ring
    _ ≤ 1 * (max 0 (E (i - 1) - E i) + max 0 (E (i + 1) - E i)) :=
        mul_le_mul_of_nonneg_right hημ hsum_nn
    _ ≤ 2 * EMax := by linarith

/-- Nonnegativity `0 ≤ P_{HS}` of the haptotactic stay probability under `η * μ(y) ≤ 1` and
`E_m ∈ [0, EMax]`. -/
theorem haptoMoveStayProb_nonneg {Y η EMax : ℝ} {μ : ℝ → ℝ} {y : ℝ} {E : ℤ → ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hy : y ∈ Set.Icc 0 Y)
    (hη : 0 < η) (hEMax : 0 < EMax) (hημ : η * μ y ≤ 1)
    (hE : ∀ m : ℤ, E m ∈ Set.Icc 0 EMax) (i : ℤ) :
    0 ≤ haptoMoveStayProb η EMax μ y E i := by
  rw [haptoMoveStayProb_apply]
  linarith [haptoMoveProb_sum_le_one hμ hy hη hEMax hημ hE i]

/-- Exact characterization of strict positivity `0 < P_{HL} + P_{HR}`: the total haptotactic
movement probability at `(i, y)` is strictly positive if and only if `0 < y` and at least one
neighbouring lattice site has strictly higher ECM density than `E_i`. -/
theorem haptoMoveProb_sum_pos_iff {Y η EMax : ℝ} {μ : ℝ → ℝ} {y : ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hy : y ∈ Set.Icc 0 Y)
    (hη : 0 < η) (hEMax : 0 < EMax) (E : ℤ → ℝ) (i : ℤ) :
    0 < haptoMoveLeftProb η EMax μ y E i + haptoMoveRightProb η EMax μ y E i ↔
      0 < y ∧ (E i < E (i - 1) ∨ E i < E (i + 1)) := by
  rw [haptoMoveLeftProb_apply, haptoMoveRightProb_apply, ← add_div]
  have hfact :
      η * μ y * max 0 (E (i - 1) - E i) + η * μ y * max 0 (E (i + 1) - E i) =
        η * (μ y * (max 0 (E (i - 1) - E i) + max 0 (E (i + 1) - E i))) := by ring
  rw [div_pos_iff_of_pos_right (mul_pos two_pos hEMax), hfact, mul_pos_iff_of_pos_left hη]
  have hμ_nn : 0 ≤ μ y := hμ.nonneg_of_mem_Icc hy
  have hμ_pos_iff : 0 < μ y ↔ 0 < y :=
    ⟨fun hpos ↦ (eq_or_lt_of_le hy.1).resolve_left fun h0 ↦ by
        rw [← h0, hμ.zero] at hpos; exact lt_irrefl 0 hpos,
      fun hy_pos ↦ hμ.pos_of_mem_Ioc ⟨hy_pos, hy.2⟩⟩
  have hgrad_iff :
      0 < max 0 (E (i - 1) - E i) + max 0 (E (i + 1) - E i) ↔
        E i < E (i - 1) ∨ E i < E (i + 1) := by
    refine ⟨fun hpos ↦ ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have h1 : max 0 (E (i - 1) - E i) = 0 := max_eq_left (by linarith [hnot.1])
      have h2 : max 0 (E (i + 1) - E i) = 0 := max_eq_left (by linarith [hnot.2])
      linarith
    · rintro (hL | hR)
      · linarith [le_max_right 0 (E (i - 1) - E i), le_max_left 0 (E (i + 1) - E i)]
      · linarith [le_max_right 0 (E (i + 1) - E i), le_max_left 0 (E (i - 1) - E i)]
  refine ⟨fun hprod ↦ ?_, fun ⟨hy_pos, hgrad⟩ ↦
    mul_pos (hμ_pos_iff.mpr hy_pos) (hgrad_iff.mpr hgrad)⟩
  have hμ_pos : 0 < μ y := by
    by_contra hle
    push Not at hle
    rw [le_antisymm hle hμ_nn, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  exact ⟨hμ_pos_iff.mp hμ_pos, hgrad_iff.mp (pos_of_mul_pos_right hprod hμ_nn)⟩

/-- At the fully epithelial phenotype `y = 0`, `μ(0) = 0` forces `P_{HL} + P_{HR} = 0` for every
ECM profile `E` and lattice index `i`. -/
theorem haptoMoveProb_sum_zero_at_epithelial {Y : ℝ} {μ : ℝ → ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (η EMax : ℝ) (E : ℤ → ℝ) (i : ℤ) :
    haptoMoveLeftProb η EMax μ 0 E i + haptoMoveRightProb η EMax μ 0 E i = 0 := by
  simp [haptoMoveLeftProb_apply, haptoMoveRightProb_apply, hμ.zero]

/-- On any spatially constant ECM profile `E ≡ c`, `P_{HL} + P_{HR} = 0` identically. -/
theorem haptoMoveProb_sum_eq_zero_of_const_ecm (η EMax : ℝ) (μ : ℝ → ℝ) (y c : ℝ) (i : ℤ) :
    haptoMoveLeftProb η EMax μ y (fun _ ↦ c) i +
      haptoMoveRightProb η EMax μ y (fun _ ↦ c) i = 0 := by
  simp [haptoMoveLeftProb_apply, haptoMoveRightProb_apply]

/-- Concrete real-carrier counterexample to strict positivity `0 < P_{HL} + P_{HR}` across all
lattice indices: for `Y = 1`, `μ(y) = y^2`, `η = 1 / 2`, `EMax = 1`, spatially uniform
pre-invasion ECM `E ≡ 1`, and mesenchymal phenotype `y = 1 ∈ (0, 1]`, all standing assumptions
hold yet `P_{HL} + P_{HR} = 0` at every spatial site `i`. -/
theorem haptoMoveProb_sum_zero_on_uniform_ecm :
    let μ : ℝ → ℝ := fun y ↦ y ^ 2
    let E : ℤ → ℝ := fun _ ↦ 1
    IsHaptotacticSensitivity 1 μ ∧
      (1 : ℝ) ∈ Set.Ioc 0 1 ∧
      (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) * μ z ≤ 1) ∧
      (∀ m : ℤ, E m ∈ Set.Icc 0 1) ∧
      ∀ i : ℤ,
        haptoMoveLeftProb (1 / 2) 1 μ 1 E i + haptoMoveRightProb (1 / 2) 1 μ 1 E i = 0 := by
  intro μ E
  refine ⟨isHaptotacticSensitivity_sq_witness, ⟨zero_lt_one, le_rfl⟩, by norm_num, zero_lt_one,
    fun z hz ↦ by dsimp only [μ]; nlinarith [hz.1, hz.2],
    fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun i ↦ haptoMoveProb_sum_eq_zero_of_const_ecm _ _ _ _ _ i⟩

end HaptotacticMovement

/-! ### 4. Spontaneous Cell Phenotypic Changes and No-Flux Boundary Kernel -/

section PhenotypicChanges

/-- Probability `P_D = β / 2` of attempting a downward phenotypic step `j → j - 1`. -/
def phenoDownProb (β : ℝ) : ℝ := β / 2

theorem phenoDownProb_def : phenoDownProb = fun β : ℝ ↦ β / 2 := by rfl

@[simp, grind =]
theorem phenoDownProb_apply (β : ℝ) : phenoDownProb β = β / 2 := by rfl

/-- Probability `P_U = β / 2` of attempting an upward phenotypic step `j → j + 1`. -/
def phenoUpProb (β : ℝ) : ℝ := β / 2

theorem phenoUpProb_def : phenoUpProb = fun β : ℝ ↦ β / 2 := by rfl

@[simp, grind =]
theorem phenoUpProb_apply (β : ℝ) : phenoUpProb β = β / 2 := by rfl

/-- Probability `P_N = 1 - (P_D + P_U)` of remaining in the current phenotypic state. -/
def phenoStayProb (β : ℝ) : ℝ := 1 - (phenoDownProb β + phenoUpProb β)

theorem phenoStayProb_def :
    phenoStayProb = fun β : ℝ ↦ 1 - (phenoDownProb β + phenoUpProb β) := by rfl

@[simp, grind =]
theorem phenoStayProb_apply (β : ℝ) :
    phenoStayProb β = 1 - (phenoDownProb β + phenoUpProb β) := by rfl

/-- Partition of unity `P_D + P_U + P_N = 1` for attempted phenotypic transitions. -/
theorem phenoProb_sum_eq_one (β : ℝ) :
    phenoDownProb β + phenoUpProb β + phenoStayProb β = 1 := by
  rw [phenoStayProb_apply]; ring

/-- Membership `P_D ∈ (0, 1/2]` when `β ∈ (0, 1]`. -/
theorem phenoDownProb_mem_Ioc {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    phenoDownProb β ∈ Set.Ioc 0 (1 / 2) := by
  rw [phenoDownProb_apply]; exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩

/-- Membership `P_U ∈ (0, 1/2]` when `β ∈ (0, 1]`. -/
theorem phenoUpProb_mem_Ioc {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    phenoUpProb β ∈ Set.Ioc 0 (1 / 2) := by
  rw [phenoUpProb_apply]; exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩

/-- Membership `P_N ∈ [0, 1)` when `β ∈ (0, 1]`. -/
theorem phenoStayProb_mem_Ico {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    phenoStayProb β ∈ Set.Ico 0 1 := by
  simp only [phenoStayProb_apply, phenoDownProb_apply, phenoUpProb_apply]
  exact ⟨by linarith [hβ.2], by linarith [hβ.1]⟩

/-- No-flux discrete phenotypic transition kernel `phenoTransProb β J j j'` on `{0, ..., J}`:
from state `j`, a cell stays at `j` with probability `P_N`, transitions to `j - 1` (if `0 < j`,
or aborts at `j` when `j = 0`) with probability `P_D`, and transitions to `j + 1` (if `j < J`,
or aborts at `j` when `j = J`) with probability `P_U`. -/
def phenoTransProb (β : ℝ) (J j j' : ℕ) : ℝ :=
  (if j' = j then phenoStayProb β else 0) +
    (if j' = (if 0 < j then j - 1 else j) then phenoDownProb β else 0) +
    (if j' = (if j < J then j + 1 else j) then phenoUpProb β else 0)

theorem phenoTransProb_def (β : ℝ) (J : ℕ) :
    phenoTransProb β J = fun j j' ↦
      (if j' = j then phenoStayProb β else 0) +
        (if j' = (if 0 < j then j - 1 else j) then phenoDownProb β else 0) +
        (if j' = (if j < J then j + 1 else j) then phenoUpProb β else 0) := by rfl

@[simp, grind =]
theorem phenoTransProb_apply (β : ℝ) (J j j' : ℕ) :
    phenoTransProb β J j j' =
      (if j' = j then phenoStayProb β else 0) +
        (if j' = (if 0 < j then j - 1 else j) then phenoDownProb β else 0) +
        (if j' = (if j < J then j + 1 else j) then phenoUpProb β else 0) := by rfl

/-- Nonnegativity of the no-flux phenotypic transition kernel when `β ∈ (0, 1]`. -/
theorem phenoTransProb_nonneg {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) (J j j' : ℕ) :
    0 ≤ phenoTransProb β J j j' := by
  rw [phenoTransProb_apply]
  have hS : 0 ≤ phenoStayProb β := (phenoStayProb_mem_Ico hβ).1
  have hD : 0 ≤ phenoDownProb β := (phenoDownProb_mem_Ioc hβ).1.le
  have hU : 0 ≤ phenoUpProb β := (phenoUpProb_mem_Ioc hβ).1.le
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> (split_ifs <;> linarith)

/-- Mass conservation (row stochasticity) of the no-flux phenotypic transition kernel:
for every `j ≤ J`, `∑_{j'=0}^J phenoTransProb β J j j' = 1`. -/
theorem phenoTransProb_sum_eq_one (β : ℝ) {J j : ℕ} (hj : j ≤ J) :
    ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j j' = 1 := by
  have hj_mem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hdown_mem : (if 0 < j then j - 1 else j) ∈ Finset.range (J + 1) := by
    split_ifs <;> simp only [Finset.mem_range] <;> omega
  have hup_mem : (if j < J then j + 1 else j) ∈ Finset.range (J + 1) := by
    split_ifs <;> simp only [Finset.mem_range] <;> omega
  simp only [phenoTransProb_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', hj_mem, hdown_mem,
    hup_mem, ↓reduceIte]
  rw [← phenoProb_sum_eq_one β]; ring

/-- Symmetry `phenoTransProb β J j j' = phenoTransProb β J j' j` on `{0, ..., J}`. -/
theorem phenoTransProb_symm (β : ℝ) {J j j' : ℕ} (hj : j ≤ J) (hj' : j' ≤ J) :
    phenoTransProb β J j j' = phenoTransProb β J j' j := by
  simp only [phenoTransProb_apply, phenoStayProb_apply, phenoDownProb_apply, phenoUpProb_apply]
  split_ifs <;> first | omega | ring

end PhenotypicChanges

/-! ### 5. Cell Division, Death, and Discrete Carrying Capacity Analysis -/

section ProliferationAndMasterStep

/-- Cell death probability `P_A = τ * (-min(0, R(y, ρ)))`. -/
def cellDeathProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) : ℝ := τ * (-min 0 (R y ρ))

theorem cellDeathProb_def (τ : ℝ) (R : ℝ → ℝ → ℝ) :
    cellDeathProb τ R = fun y ρ ↦ τ * (-min 0 (R y ρ)) := by rfl

@[simp, grind =]
theorem cellDeathProb_apply (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellDeathProb τ R y ρ = τ * (-min 0 (R y ρ)) := by rfl

/-- Cell division probability `P_B = τ * max(0, R(y, ρ))`. -/
def cellDivProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) : ℝ := τ * max 0 (R y ρ)

theorem cellDivProb_def (τ : ℝ) (R : ℝ → ℝ → ℝ) :
    cellDivProb τ R = fun y ρ ↦ τ * max 0 (R y ρ) := by rfl

@[simp, grind =]
theorem cellDivProb_apply (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellDivProb τ R y ρ = τ * max 0 (R y ρ) := by rfl

/-- Probability `P_Q = 1 - (P_A + P_B)` that a cell remains quiescent. -/
def cellQuiescentProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) : ℝ :=
  1 - (cellDeathProb τ R y ρ + cellDivProb τ R y ρ)

theorem cellQuiescentProb_def (τ : ℝ) (R : ℝ → ℝ → ℝ) :
    cellQuiescentProb τ R = fun y ρ ↦ 1 - (cellDeathProb τ R y ρ + cellDivProb τ R y ρ) := by rfl

@[simp, grind =]
theorem cellQuiescentProb_apply (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellQuiescentProb τ R y ρ = 1 - (cellDeathProb τ R y ρ + cellDivProb τ R y ρ) := by rfl

/-- Partition of unity `P_A + P_B + P_Q = 1` for cell death, division, and quiescence. -/
theorem cellProlifProb_sum_eq_one (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellDeathProb τ R y ρ + cellDivProb τ R y ρ + cellQuiescentProb τ R y ρ = 1 := by
  rw [cellQuiescentProb_apply]; ring

/-- Nonnegativity `0 ≤ P_A` when `0 ≤ τ`. -/
theorem cellDeathProb_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    0 ≤ cellDeathProb τ R y ρ := by
  rw [cellDeathProb_apply]
  exact mul_nonneg hτ (neg_nonneg.mpr (min_le_left 0 _))

/-- Nonnegativity `0 ≤ P_B` when `0 ≤ τ`. -/
theorem cellDivProb_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    0 ≤ cellDivProb τ R y ρ := by
  rw [cellDivProb_apply]; exact mul_nonneg hτ (le_max_left 0 _)

/-- Decomposition `P_A + P_B = τ * |R(y, ρ)|`. -/
theorem cellDeathProb_add_cellDivProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellDeathProb τ R y ρ + cellDivProb τ R y ρ = τ * |R y ρ| := by
  rw [cellDeathProb_apply, cellDivProb_apply]
  rcases le_total 0 (R y ρ) with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg h]; ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonpos h]; ring

/-- Signed difference `P_B - P_A = τ * R(y, ρ)`. -/
theorem cellDivProb_sub_cellDeathProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellDivProb τ R y ρ - cellDeathProb τ R y ρ = τ * R y ρ := by
  rw [cellDeathProb_apply, cellDivProb_apply]
  rcases le_total 0 (R y ρ) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

/-- Net one-step amplification factor `1 + P_B - P_A = 1 + τ * R(y, ρ)`. -/
theorem one_add_cellDivProb_sub_cellDeathProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    1 + cellDivProb τ R y ρ - cellDeathProb τ R y ρ = 1 + τ * R y ρ := by
  linarith [cellDivProb_sub_cellDeathProb τ R y ρ]

/-- Expected progeny per parent cell `2 * P_B + P_Q = 1 + τ * R(y, ρ)`. -/
theorem two_mul_cellDivProb_add_cellQuiescentProb (τ : ℝ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    2 * cellDivProb τ R y ρ + cellQuiescentProb τ R y ρ = 1 + τ * R y ρ := by
  rw [cellQuiescentProb_apply]; linarith [cellDivProb_sub_cellDeathProb τ R y ρ]

/-- Probability bound `P_A + P_B ≤ 1` when `τ * |R(y, ρ)| ≤ 1`. -/
theorem cellDeathProb_add_cellDivProb_le_one {τ : ℝ} {R : ℝ → ℝ → ℝ} {y ρ : ℝ}
    (hbound : τ * |R y ρ| ≤ 1) :
    cellDeathProb τ R y ρ + cellDivProb τ R y ρ ≤ 1 := by
  rwa [cellDeathProb_add_cellDivProb]

/-- Nonnegativity `0 ≤ P_Q` when `τ * |R(y, ρ)| ≤ 1`. -/
theorem cellQuiescentProb_nonneg {τ : ℝ} {R : ℝ → ℝ → ℝ} {y ρ : ℝ}
    (hbound : τ * |R y ρ| ≤ 1) :
    0 ≤ cellQuiescentProb τ R y ρ := by
  rw [cellQuiescentProb_apply]; linarith [cellDeathProb_add_cellDivProb_le_one hbound]

/-- Upper bound `P_Q ≤ 1` when `0 ≤ τ`. -/
theorem cellQuiescentProb_le_one {τ : ℝ} (hτ : 0 ≤ τ) (R : ℝ → ℝ → ℝ) (y ρ : ℝ) :
    cellQuiescentProb τ R y ρ ≤ 1 := by
  rw [cellQuiescentProb_apply]
  linarith [cellDeathProb_nonneg hτ R y ρ, cellDivProb_nonneg hτ R y ρ]

/-- Growth inhibition above carrying capacity: under `IsGrowthRateAssumptions Y ρMax R`, if
`y ∈ [0, Y]` and `ρMax ≤ ρ`, then `P_B = 0` so cells at density `ρ` can only die or remain
quiescent. -/
theorem cellDivProb_eq_zero_of_ge_rhoMax {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ}
    (hR : IsGrowthRateAssumptions Y ρMax R) (τ : ℝ) {y ρ : ℝ}
    (hy : y ∈ Set.Icc 0 Y) (hρ : ρMax ≤ ρ) :
    cellDivProb τ R y ρ = 0 := by
  rw [cellDivProb_apply, max_eq_left (hR.nonpos_of_ge_rhoMax hy hρ), mul_zero]

/-- Discrete mass-balance operator for the cell population density `n : ℤ → ℕ → ℝ` on the finite
phenotype grid `{0, ..., J}` with no-flux phenotypic boundary kernel `phenoTransProb`, matching
the 9-point mass-balance equation at every interior phenotype index `0 < j < J`. -/
def ibCellMasterStep (τ Δy θ η β EMax : ℝ) (J : ℕ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (n : ℤ → ℕ → ℝ) (E : ℤ → ℝ) (i : ℤ) (j : ℕ) : ℝ :=
  (1 + τ * R (latticePhenotype Δy j) (ibCellDensity Δy J n i)) *
    ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j *
      (n (i + 1) j' *
          (θ / 2 + η * μ (latticePhenotype Δy j) * max 0 (E i - E (i + 1)) / (2 * EMax)) +
        n (i - 1) j' *
          (θ / 2 + η * μ (latticePhenotype Δy j) * max 0 (E i - E (i - 1)) / (2 * EMax)) +
        n i j' *
          (1 - θ - η * μ (latticePhenotype Δy j) *
            (max 0 (E (i + 1) - E i) + max 0 (E (i - 1) - E i)) / (2 * EMax)))

theorem ibCellMasterStep_def (τ Δy θ η β EMax : ℝ) (J : ℕ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    ibCellMasterStep τ Δy θ η β EMax J μ R = fun n E i j ↦
      (1 + τ * R (latticePhenotype Δy j) (ibCellDensity Δy J n i)) *
        ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j *
          (n (i + 1) j' *
              (θ / 2 + η * μ (latticePhenotype Δy j) * max 0 (E i - E (i + 1)) / (2 * EMax)) +
            n (i - 1) j' *
              (θ / 2 + η * μ (latticePhenotype Δy j) * max 0 (E i - E (i - 1)) / (2 * EMax)) +
            n i j' *
              (1 - θ - η * μ (latticePhenotype Δy j) *
                (max 0 (E (i + 1) - E i) + max 0 (E (i - 1) - E i)) / (2 * EMax))) := by rfl

@[simp, grind =]
theorem ibCellMasterStep_apply (τ Δy θ η β EMax : ℝ) (J : ℕ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (n : ℤ → ℕ → ℝ) (E : ℤ → ℝ) (i : ℤ) (j : ℕ) :
    ibCellMasterStep τ Δy θ η β EMax J μ R n E i j =
      (1 + τ * R (latticePhenotype Δy j) (ibCellDensity Δy J n i)) *
        ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j *
          (n (i + 1) j' *
              (θ / 2 + η * μ (latticePhenotype Δy j) * max 0 (E i - E (i + 1)) / (2 * EMax)) +
            n (i - 1) j' *
              (θ / 2 + η * μ (latticePhenotype Δy j) * max 0 (E i - E (i - 1)) / (2 * EMax)) +
            n i j' *
              (1 - θ - η * μ (latticePhenotype Δy j) *
                (max 0 (E (i + 1) - E i) + max 0 (E (i - 1) - E i)) / (2 * EMax))) := by rfl

/-- At every interior phenotype index `0 < j < J`, `ibCellMasterStep` expands identically to the
explicit 9-point mass-balance stencil over `{i - 1, i, i + 1} × {j - 1, j, j + 1}`. -/
theorem ibCellMasterStep_eq_nine_point_interior (τ Δy θ η β EMax : ℝ) {J j : ℕ}
    (hj_pos : 0 < j) (hj_lt : j < J) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (n : ℤ → ℕ → ℝ) (E : ℤ → ℝ) (i : ℤ) :
    let y := latticePhenotype Δy j
    let ρ := ibCellDensity Δy J n i
    let wR := θ / 2 + η * μ y * max 0 (E i - E (i + 1)) / (2 * EMax)
    let wL := θ / 2 + η * μ y * max 0 (E i - E (i - 1)) / (2 * EMax)
    let wS := 1 - θ - η * μ y * (max 0 (E (i + 1) - E i) + max 0 (E (i - 1) - E i)) / (2 * EMax)
    ibCellMasterStep τ Δy θ η β EMax J μ R n E i j =
      n (i + 1) (j + 1) * ((β / 2) * (1 + τ * R y ρ) * wR) +
        n (i - 1) (j + 1) * ((β / 2) * (1 + τ * R y ρ) * wL) +
        n (i + 1) (j - 1) * ((β / 2) * (1 + τ * R y ρ) * wR) +
        n (i - 1) (j - 1) * ((β / 2) * (1 + τ * R y ρ) * wL) +
        n i (j + 1) * ((β / 2) * (1 + τ * R y ρ) * wS) +
        n i (j - 1) * ((β / 2) * (1 + τ * R y ρ) * wS) +
        n (i + 1) j * ((1 - β) * (1 + τ * R y ρ) * wR) +
        n (i - 1) j * ((1 - β) * (1 + τ * R y ρ) * wL) +
        n i j * ((1 - β) * (1 + τ * R y ρ) * wS) := by
  intro y ρ wR wL wS
  rw [ibCellMasterStep_apply]
  let F : ℕ → ℝ := fun j' ↦ n (i + 1) j' * wR + n (i - 1) j' * wL + n i j' * wS
  have hcongr :
      ∀ j' ∈ Finset.range (J + 1),
        phenoTransProb β J j' j * F j' =
          (if j' = j then (1 - β) * F j' else 0) +
            (if j' = j + 1 then (β / 2) * F j' else 0) +
            (if j' = j - 1 then (β / 2) * F j' else 0) := by
    intro j' hj'
    have hj'_le : j' ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
    rw [phenoTransProb_apply, phenoStayProb_apply, phenoDownProb_apply, phenoUpProb_apply]
    have h1 : (j = j') ↔ (j' = j) := eq_comm
    have h2 : (j = if 0 < j' then j' - 1 else j') ↔ j' = j + 1 := by split_ifs <;> omega
    have h3 : (j = if j' < J then j' + 1 else j') ↔ j' = j - 1 := by split_ifs <;> omega
    simp only [h1, h2, h3]
    split_ifs <;> ring
  have hj_mem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  have hjp_mem : j + 1 ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  have hjm_mem : j - 1 ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  change (1 + τ * R y ρ) * ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j * F j' = _
  rw [Finset.sum_congr rfl hcongr]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hj_mem, hjp_mem, hjm_mem, ↓reduceIte, F]
  ring

/-- Concrete real-carrier counterexample showing that haptotactic influx into a local ECM peak
can drive total cell density strictly above `ρMax` in a single time-step: on `Y = 1`, `Δx = 1`,
`Δy = 1 / 2`, `J = 2`, `μ(y) = y^2`, `r(y) = 1 - y^2`, `α = 1`, `ρMax = 1`, `EMax = 1`,
`τ = 1 / 100`, `θ = 1 / 4`, `η = 1 / 2`, `β = 1 / 4`, with localized ECM peak `E 0 = 1`
(`E i = 0` for `i ≠ 0`) and initial agent population `N_{i,1}^0 = 1` (`N_{i,j}^0 = 0` for `j ≠ 1`),
all standing assumptions hold with `ρ_i^0 = 1 ≤ ρMax` and `E_i^0 ∈ [0, EMax]`, yet
`ρ_0^1 = 14749 / 12800 > 1 = ρMax`. -/
theorem ibCellMasterStep_exceeds_rhoMax_counterexample :
    let μ : ℝ → ℝ := fun y ↦ y ^ 2
    let r : ℝ → ℝ := fun y ↦ 1 - y ^ 2
    let R : ℝ → ℝ → ℝ := phenotypeGrowthRate 1 1 r
    let N0 : ℤ → ℕ → ℕ := fun _ j ↦ if j = 1 then 1 else 0
    let n0 : ℤ → ℕ → ℝ := ibCellPopDensity 1 (1 / 2) N0
    let E : ℤ → ℝ := fun i ↦ if i = 0 then 1 else 0
    let n1 : ℤ → ℕ → ℝ :=
      ibCellMasterStep (1 / 100) (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1 2 μ R n0 E
    IsHaptotacticSensitivity 1 μ ∧
      IsGrowthRateAssumptions 1 1 R ∧
      ((1 / 4 : ℝ) ∈ Set.Ioc 0 1 ∧ (1 / 4 : ℝ) ∈ Set.Ioc 0 1 ∧
        (∀ j ≤ 2, (1 / 2 : ℝ) * μ (latticePhenotype (1 / 2) j) ≤ 1) ∧
        (1 / 4 : ℝ) + (1 / 2 : ℝ) * μ 1 ≤ 1) ∧
      (∀ i : ℤ, ∀ j ≤ 2,
        cellDeathProb (1 / 100) R (latticePhenotype (1 / 2) j) (ibCellDensity (1 / 2) 2 n0 i) +
          cellDivProb (1 / 100) R (latticePhenotype (1 / 2) j)
            (ibCellDensity (1 / 2) 2 n0 i) ≤ 1) ∧
      ((∀ i : ℤ, ∀ j : ℕ, 0 ≤ n0 i j) ∧
        (∀ i : ℤ, ibCellDensity (1 / 2) 2 n0 i = 1) ∧
        (∀ m : ℤ, E m ∈ Set.Icc 0 1)) ∧
      ibCellDensity (1 / 2) 2 n1 0 = 14749 / 12800 ∧
      1 < ibCellDensity (1 / 2) 2 n1 0 := by
  intro μ r R N0 n0 E n1
  have hn0_density : ∀ i : ℤ, ibCellDensity (1 / 2) 2 n0 i = 1 := fun i ↦ by
    rw [ibCellDensity_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, n0,
      ibCellPopDensity_apply, N0]
    norm_num
  have hn1_zero : ibCellDensity (1 / 2) 2 n1 0 = 14749 / 12800 := by
    rw [ibCellDensity_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, n1,
      ibCellMasterStep_apply, hn0_density, R, phenotypeGrowthRate_apply, r, μ,
      latticePhenotype_apply, phenoTransProb_apply, phenoStayProb_apply, phenoDownProb_apply,
      phenoUpProb_apply, n0, ibCellPopDensity_apply, N0, E]
    norm_num
  refine ⟨isHaptotacticSensitivity_sq_witness,
    isGrowthRateAssumptions_quad_witness one_pos one_pos, ?_, ?_, ?_, hn1_zero, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, by norm_num [μ]⟩
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      norm_num [μ, latticePhenotype_apply]
  · intro i j hj
    rw [cellDeathProb_add_cellDivProb, hn0_density i]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      norm_num [R, phenotypeGrowthRate_apply, r, latticePhenotype_apply]
  · refine ⟨fun i j ↦ ibCellPopDensity_nonneg one_pos (by norm_num) N0 i j, hn0_density,
      fun m ↦ by dsimp only [E]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩⟩
  · rw [hn1_zero]; norm_num

/-- Concrete real-carrier counterexample showing that even under spatially uniform ECM (`E ≡ 1`,
so haptotactic movement probabilities vanish identically), the post-motility proliferation ordering
of Eq. (A.1) (`ibCellMasterStep`, evaluating `1 + τ * R(y_j, ρ_i^k)` at the destination
site's pre-step density `ρ_i^k`) can violate `ρ_i^1 ≤ ρMax` in one step when cells diffuse into an
initially empty site: on `Y = 1`, `Δx = 1`, `Δy = 1`, `J = 1`, `μ(y) = y^2`, `r(y) = 1 - y^2`,
`α = 1`, `ρMax = 1`, `EMax = 1`, `τ = 1 / 2`, `θ = 9 / 10`, `η = 1 / 10`, `β = 1 / 10`, with
`E ≡ 1` and `N_{i,0}^0 = 1` for `i ≠ 0` (`N_{0,j}^0 = 0`, `N_{i,1}^0 = 0`), all probability and
initial bounds hold (`ρ_0^0 = 0 ≤ 1`, `ρ_i^0 = 1 ≤ 1` for `i ≠ 0`), yet
`ρ_0^1 = 531 / 400 > 1 = ρMax`. -/
theorem ibCellMasterStep_uniform_ecm_exceeds_rhoMax_counterexample :
    let μ : ℝ → ℝ := fun y ↦ y ^ 2
    let r : ℝ → ℝ := fun y ↦ 1 - y ^ 2
    let R : ℝ → ℝ → ℝ := phenotypeGrowthRate 1 1 r
    let N0 : ℤ → ℕ → ℕ := fun i j ↦ if i ≠ 0 ∧ j = 0 then 1 else 0
    let n0 : ℤ → ℕ → ℝ := ibCellPopDensity 1 1 N0
    let E : ℤ → ℝ := fun _ ↦ 1
    let n1 : ℤ → ℕ → ℝ :=
      ibCellMasterStep (1 / 2) 1 (9 / 10) (1 / 10) (1 / 10) 1 1 μ R n0 E
    IsHaptotacticSensitivity 1 μ ∧
      IsGrowthRateAssumptions 1 1 R ∧
      ((9 / 10 : ℝ) ∈ Set.Ioc 0 1 ∧ (1 / 10 : ℝ) ∈ Set.Ioc 0 1 ∧
        (∀ j ≤ 1, (1 / 10 : ℝ) * μ (latticePhenotype 1 j) ≤ 1) ∧
        (9 / 10 : ℝ) + (1 / 10 : ℝ) * μ 1 ≤ 1) ∧
      (∀ i : ℤ, ∀ j ≤ 1,
        cellDeathProb (1 / 2) R (latticePhenotype 1 j) (ibCellDensity 1 1 n0 i) +
          cellDivProb (1 / 2) R (latticePhenotype 1 j) (ibCellDensity 1 1 n0 i) ≤ 1) ∧
      ((∀ i : ℤ, ∀ j : ℕ, 0 ≤ n0 i j) ∧
        (∀ i : ℤ, ibCellDensity 1 1 n0 i ≤ 1) ∧
        (∀ m : ℤ, E m ∈ Set.Icc 0 1) ∧
        (∀ i : ℤ, ∀ j ≤ 1,
          haptoMoveLeftProb (1 / 10) 1 μ (latticePhenotype 1 j) E i +
            haptoMoveRightProb (1 / 10) 1 μ (latticePhenotype 1 j) E i = 0)) ∧
      ibCellDensity 1 1 n1 0 = 531 / 400 ∧
      1 < ibCellDensity 1 1 n1 0 := by
  intro μ r R N0 n0 E n1
  have hn0_density : ∀ i : ℤ, ibCellDensity 1 1 n0 i = if i = 0 then 0 else 1 := fun i ↦ by
    rw [ibCellDensity_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, n0,
      ibCellPopDensity_apply, N0]
    by_cases hi : i = 0 <;> simp [hi]
  have hn1_zero : ibCellDensity 1 1 n1 0 = 531 / 400 := by
    rw [ibCellDensity_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, n1,
      ibCellMasterStep_apply, hn0_density, R, phenotypeGrowthRate_apply, r, μ,
      latticePhenotype_apply, phenoTransProb_apply, phenoStayProb_apply, phenoDownProb_apply,
      phenoUpProb_apply, n0, ibCellPopDensity_apply, N0, E]
    norm_num
  refine ⟨isHaptotacticSensitivity_sq_witness,
    isGrowthRateAssumptions_quad_witness one_pos one_pos, ?_, ?_, ?_, hn1_zero, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, by norm_num [μ]⟩
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      norm_num [μ, latticePhenotype_apply]
  · intro i j hj
    rw [cellDeathProb_add_cellDivProb, hn0_density i]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · by_cases hi : i = 0 <;> simp [hi, R, phenotypeGrowthRate_apply, r, latticePhenotype_apply]
      norm_num
    · by_cases hi : i = 0 <;> simp [hi, R, phenotypeGrowthRate_apply, r, latticePhenotype_apply]
      norm_num
  · refine ⟨fun i j ↦ ibCellPopDensity_nonneg one_pos one_pos N0 i j, ?_,
      fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i j _ ↦ ?_⟩
    · intro i; rw [hn0_density i]; split_ifs <;> norm_num
    · exact haptoMoveProb_sum_eq_zero_of_const_ecm _ _ _ _ _ i
  · rw [hn1_zero]; norm_num

/-- Finite-grid operator under spatially uniform ECM (zero haptotaxis): each subpopulation at
`(i', j')` first proliferates according to `n_{i',j'} * (1 + τ * R(y_{j'}, ρ_{i'}))` and then
undergoes unbiased no-flux phenotypic random walk `phenoTransProb β J` and unbiased spatial
random walk `(randMoveLeftProb θ, randMoveStayProb θ, randMoveRightProb θ)`. -/
def ibProlifRandWalkStep (τ Δy θ β : ℝ) (J : ℕ) (R : ℝ → ℝ → ℝ)
    (n : ℤ → ℕ → ℝ) (i : ℤ) (j : ℕ) : ℝ :=
  ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j *
    (randMoveLeftProb θ *
        (n (i + 1) j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n (i + 1)))) +
      randMoveRightProb θ *
        (n (i - 1) j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n (i - 1)))) +
      randMoveStayProb θ *
        (n i j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n i))))

theorem ibProlifRandWalkStep_def (τ Δy θ β : ℝ) (J : ℕ) (R : ℝ → ℝ → ℝ) :
    ibProlifRandWalkStep τ Δy θ β J R = fun n i j ↦
      ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j *
        (randMoveLeftProb θ *
            (n (i + 1) j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n (i + 1)))) +
          randMoveRightProb θ *
            (n (i - 1) j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n (i - 1)))) +
          randMoveStayProb θ *
            (n i j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n i)))) := by rfl

@[simp, grind =]
theorem ibProlifRandWalkStep_apply (τ Δy θ β : ℝ) (J : ℕ) (R : ℝ → ℝ → ℝ)
    (n : ℤ → ℕ → ℝ) (i : ℤ) (j : ℕ) :
    ibProlifRandWalkStep τ Δy θ β J R n i j =
      ∑ j' ∈ Finset.range (J + 1), phenoTransProb β J j' j *
        (randMoveLeftProb θ *
            (n (i + 1) j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n (i + 1)))) +
          randMoveRightProb θ *
            (n (i - 1) j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n (i - 1)))) +
          randMoveStayProb θ *
            (n i j' * (1 + τ * R (latticePhenotype Δy j') (ibCellDensity Δy J n i)))) := by rfl

private lemma prolif_step_invariant {Y α ρMax Δy τ θ β : ℝ} {J : ℕ} {r : ℝ → ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hα : 0 < α) (hρMax : 0 < ρMax)
    (hΔy : 0 < Δy) (hJY : (J : ℝ) * Δy = Y) (hτ : 0 < τ) (hτα : τ * α ≤ 1)
    (hθ : θ ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    {n : ℤ → ℕ → ℝ} (hn_nn : ∀ i j, j ≤ J → 0 ≤ n i j)
    (hn_le : ∀ i, ibCellDensity Δy J n i ≤ ρMax) :
    let n' := ibProlifRandWalkStep τ Δy θ β J (phenotypeGrowthRate α ρMax r) n
    (∀ i j, j ≤ J → 0 ≤ n' i j) ∧ (∀ i, ibCellDensity Δy J n' i ≤ ρMax) := by
  intro n'
  let prolif : ℤ → ℕ → ℝ := fun i' j' ↦
    n i' j' *
      (1 + τ * phenotypeGrowthRate α ρMax r (latticePhenotype Δy j') (ibCellDensity Δy J n i'))
  have hprolif_nn : ∀ i' : ℤ, ∀ j' ≤ J, 0 ≤ prolif i' j' := by
    intro i' j' hj'
    have hy_mem : latticePhenotype Δy j' ∈ Set.Icc 0 Y :=
      latticePhenotype_mem_Icc hΔy.le hJY.le hj'
    have hry_nn : 0 ≤ r (latticePhenotype Δy j') := hr.nonneg_of_mem_Icc hy_mem
    have hdiv_le : ibCellDensity Δy J n i' / ρMax ≤ 1 := (div_le_one hρMax).mpr (hn_le i')
    have hsub_ge : -1 ≤ r (latticePhenotype Δy j') - ibCellDensity Δy J n i' / ρMax := by linarith
    have hfac_nn :
        0 ≤ 1 + τ * phenotypeGrowthRate α ρMax r (latticePhenotype Δy j')
          (ibCellDensity Δy J n i') := by
      rw [phenotypeGrowthRate_apply]
      have hτα_nn : 0 ≤ τ * α := mul_nonneg hτ.le hα.le
      nlinarith
    exact mul_nonneg (hn_nn i' j' hj') hfac_nn
  have hprolif_mass :
      ∀ i' : ℤ, Δy * ∑ j' ∈ Finset.range (J + 1), prolif i' j' ≤ ρMax := by
    intro i'
    set ρ' := ibCellDensity Δy J n i'
    have hρ'_le : ρ' ≤ ρMax := hn_le i'
    have hterm_le :
        ∀ j' ∈ Finset.range (J + 1),
          prolif i' j' ≤ n i' j' * (1 + τ * α * (1 - ρ' / ρMax)) := by
      intro j' hj'
      have hj'_le : j' ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      have hry_le : r (latticePhenotype Δy j') ≤ 1 :=
        hr.le_one_of_mem_Icc (latticePhenotype_mem_Icc hΔy.le hJY.le hj'_le)
      have hτα_nn : 0 ≤ τ * α := mul_nonneg hτ.le hα.le
      dsimp only [prolif]
      rw [phenotypeGrowthRate_apply]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hn_nn i' j' hj'_le)
    have hsum_le :
        Δy * ∑ j' ∈ Finset.range (J + 1), prolif i' j' ≤
          ρ' * (1 + τ * α * (1 - ρ' / ρMax)) := by
      calc
        Δy * ∑ j' ∈ Finset.range (J + 1), prolif i' j'
            ≤ Δy * ∑ j' ∈ Finset.range (J + 1), n i' j' * (1 + τ * α * (1 - ρ' / ρMax)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hΔy.le
        _ = (Δy * ∑ j' ∈ Finset.range (J + 1), n i' j') * (1 + τ * α * (1 - ρ' / ρMax)) := by
            rw [← Finset.sum_mul, ← mul_assoc]
        _ = ρ' * (1 + τ * α * (1 - ρ' / ρMax)) := by dsimp only [ρ']; rw [ibCellDensity_apply]
    have hquad_le : ρ' * (1 + τ * α * (1 - ρ' / ρMax)) ≤ ρMax := by
      have hρMax_ne : ρMax ≠ 0 := hρMax.ne'
      have hdiff_nn :
          0 ≤ (ρMax - ρ') * ((1 - τ * α) * ρMax + (τ * α) * (ρMax - ρ')) / ρMax := by
        have h1 : 0 ≤ ρMax - ρ' := sub_nonneg.mpr hρ'_le
        have h2 : 0 ≤ 1 - τ * α := sub_nonneg.mpr hτα
        have h3 : 0 ≤ τ * α := mul_nonneg hτ.le hα.le
        exact div_nonneg (mul_nonneg h1 (add_nonneg (mul_nonneg h2 hρMax.le) (mul_nonneg h3 h1)))
          hρMax.le
      have hid :
          ρMax - ρ' * (1 + τ * α * (1 - ρ' / ρMax)) =
            (ρMax - ρ') * ((1 - τ * α) * ρMax + (τ * α) * (ρMax - ρ')) / ρMax := by
        field_simp; ring
      linarith
    exact hsum_le.trans hquad_le
  have hL_nn : 0 ≤ randMoveLeftProb θ := (randMoveLeftProb_pos hθ).le
  have hR_nn : 0 ≤ randMoveRightProb θ := (randMoveRightProb_mem_Ioc hθ).1.le
  have hS_nn : 0 ≤ randMoveStayProb θ := randMoveStayProb_nonneg hθ
  refine ⟨?_, ?_⟩
  · intro i j _
    dsimp only [n']
    rw [ibProlifRandWalkStep_apply]
    refine Finset.sum_nonneg fun j' hj' ↦ ?_
    have hj'_le : j' ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
    refine mul_nonneg (phenoTransProb_nonneg hβ J j' j) ?_
    exact add_nonneg
      (add_nonneg (mul_nonneg hL_nn (hprolif_nn (i + 1) j' hj'_le))
        (mul_nonneg hR_nn (hprolif_nn (i - 1) j' hj'_le)))
      (mul_nonneg hS_nn (hprolif_nn i j' hj'_le))
  · intro i
    dsimp only [n']
    rw [ibCellDensity_apply]
    simp only [ibProlifRandWalkStep_apply]
    rw [Finset.sum_comm]
    have hinner :
        ∀ j' ∈ Finset.range (J + 1),
          (∑ j ∈ Finset.range (J + 1),
            phenoTransProb β J j' j *
              (randMoveLeftProb θ * prolif (i + 1) j' +
                randMoveRightProb θ * prolif (i - 1) j' +
                randMoveStayProb θ * prolif i j')) =
            randMoveLeftProb θ * prolif (i + 1) j' +
              randMoveRightProb θ * prolif (i - 1) j' +
              randMoveStayProb θ * prolif i j' := by
      intro j' hj'
      have hj'_le : j' ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      rw [← Finset.sum_mul, phenoTransProb_sum_eq_one β hj'_le, one_mul]
    change Δy * ∑ j' ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
      phenoTransProb β J j' j *
        (randMoveLeftProb θ * prolif (i + 1) j' +
          randMoveRightProb θ * prolif (i - 1) j' +
          randMoveStayProb θ * prolif i j') ≤ ρMax
    rw [Finset.sum_congr rfl hinner]
    have hsplit :
        Δy * ∑ j' ∈ Finset.range (J + 1),
            (randMoveLeftProb θ * prolif (i + 1) j' +
              randMoveRightProb θ * prolif (i - 1) j' +
              randMoveStayProb θ * prolif i j') =
          randMoveLeftProb θ * (Δy * ∑ j' ∈ Finset.range (J + 1), prolif (i + 1) j') +
            randMoveRightProb θ * (Δy * ∑ j' ∈ Finset.range (J + 1), prolif (i - 1) j') +
            randMoveStayProb θ * (Δy * ∑ j' ∈ Finset.range (J + 1), prolif i j') := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hsplit]
    calc
      randMoveLeftProb θ * (Δy * ∑ j' ∈ Finset.range (J + 1), prolif (i + 1) j') +
          randMoveRightProb θ * (Δy * ∑ j' ∈ Finset.range (J + 1), prolif (i - 1) j') +
          randMoveStayProb θ * (Δy * ∑ j' ∈ Finset.range (J + 1), prolif i j')
          ≤ randMoveLeftProb θ * ρMax + randMoveRightProb θ * ρMax +
              randMoveStayProb θ * ρMax :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (hprolif_mass (i + 1)) hL_nn)
            (mul_le_mul_of_nonneg_left (hprolif_mass (i - 1)) hR_nn))
          (mul_le_mul_of_nonneg_left (hprolif_mass i) hS_nn)
      _ = (randMoveLeftProb θ + randMoveRightProb θ + randMoveStayProb θ) * ρMax := by ring
      _ = ρMax := by rw [randMoveProb_sum_eq_one, one_mul]

/-- Sharp carrying-capacity invariance theorem under spatially uniform ECM (zero haptotactic
bias) and separable growth `phenotypeGrowthRate α ρMax r`: when `IsPhenotypeGrowthShape Y r`,
`0 < α`, `0 < ρMax`, `0 < Δy`, `J * Δy = Y`, `0 < τ`, `τ * α ≤ 1`, `θ ∈ (0, 1]`, and
`β ∈ (0, 1]`, iterating `ibProlifRandWalkStep` from any nonnegative initial population density
`n0` satisfying `ibCellDensity Δy J n0 i ≤ ρMax` preserves both nonnegativity on `{0, ..., J}`
and the carrying-capacity bound `ibCellDensity Δy J (step^[k] n0) i ≤ ρMax` for all `k` and `i`. -/
theorem ibProlifRandWalk_density_le_rhoMax {Y α ρMax Δy τ θ β : ℝ} {J : ℕ} {r : ℝ → ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hα : 0 < α) (hρMax : 0 < ρMax)
    (hΔy : 0 < Δy) (hJY : (J : ℝ) * Δy = Y) (hτ : 0 < τ) (hτα : τ * α ≤ 1)
    (hθ : θ ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    {n0 : ℤ → ℕ → ℝ} (hn0_nn : ∀ i j, j ≤ J → 0 ≤ n0 i j)
    (hn0_le : ∀ i, ibCellDensity Δy J n0 i ≤ ρMax) (k : ℕ) :
    (∀ i j, j ≤ J →
        0 ≤ ((ibProlifRandWalkStep τ Δy θ β J (phenotypeGrowthRate α ρMax r))^[k] n0) i j) ∧
      (∀ i,
        ibCellDensity Δy J
          ((ibProlifRandWalkStep τ Δy θ β J (phenotypeGrowthRate α ρMax r))^[k] n0) i ≤ ρMax) := by
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using ⟨hn0_nn, hn0_le⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact prolif_step_invariant hr hα hρMax hΔy hJY hτ hτα hθ hβ ih.1 ih.2

end ProliferationAndMasterStep

/-! ### 6. MDE and ECM Difference Equations -/

section MdeAndEcmDynamics

/-- Centered 1D discrete Laplacian `(M_{i+1} + M_{i-1} - 2 * M_i) / Δx^2` on the spatial
lattice. -/
def discreteLaplacian1D (Δx : ℝ) (M : ℤ → ℝ) (i : ℤ) : ℝ :=
  (M (i + 1) + M (i - 1) - 2 * M i) / Δx ^ 2

theorem discreteLaplacian1D_def (Δx : ℝ) :
    discreteLaplacian1D Δx = fun M i ↦ (M (i + 1) + M (i - 1) - 2 * M i) / Δx ^ 2 := by rfl

@[simp, grind =]
theorem discreteLaplacian1D_apply (Δx : ℝ) (M : ℤ → ℝ) (i : ℤ) :
    discreteLaplacian1D Δx M i = (M (i + 1) + M (i - 1) - 2 * M i) / Δx ^ 2 := by rfl

/-- Vanishing of the 1D discrete Laplacian on spatially constant profiles. -/
theorem discreteLaplacian1D_const (Δx c : ℝ) (i : ℤ) :
    discreteLaplacian1D Δx (fun _ ↦ c) i = 0 := by
  rw [discreteLaplacian1D_apply]; ring

/-- One-step forward-Euler finite-difference update for the MDE concentration `M`:
`M_i^{k+1} = M_i^k + τ * (D_M * (𝓛 M^k)_i - κ_M * M_i^k + Δy * ∑_{j=0}^J p(y_j) * n_{i,j}^k)`. -/
def ibMdeStep (τ Δx Δy D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ) (n : ℤ → ℕ → ℝ) (M : ℤ → ℝ)
    (i : ℤ) : ℝ :=
  M i + τ * (D_M * discreteLaplacian1D Δx M i - κ_M * M i +
    Δy * ∑ j ∈ Finset.range (J + 1), p (latticePhenotype Δy j) * n i j)

theorem ibMdeStep_def (τ Δx Δy D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ) :
    ibMdeStep τ Δx Δy D_M κ_M J p = fun n M i ↦
      M i + τ * (D_M * discreteLaplacian1D Δx M i - κ_M * M i +
        Δy * ∑ j ∈ Finset.range (J + 1), p (latticePhenotype Δy j) * n i j) := by rfl

@[simp, grind =]
theorem ibMdeStep_apply (τ Δx Δy D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ) (n : ℤ → ℕ → ℝ)
    (M : ℤ → ℝ) (i : ℤ) :
    ibMdeStep τ Δx Δy D_M κ_M J p n M i =
      M i + τ * (D_M * discreteLaplacian1D Δx M i - κ_M * M i +
        Δy * ∑ j ∈ Finset.range (J + 1), p (latticePhenotype Δy j) * n i j) := by rfl

/-- Nonnegativity preservation of `ibMdeStep` under the parabolic-decay CFL condition
`τ * (2 * D_M / Δx^2 + κ_M) ≤ 1` and `IsMdeSecretionRate Y pMin p`. -/
theorem ibMdeStep_nonneg {Y pMin τ Δx Δy D_M κ_M : ℝ} {J : ℕ} {p : ℝ → ℝ}
    {n : ℤ → ℕ → ℝ} {M : ℤ → ℝ} {i : ℤ}
    (hp : IsMdeSecretionRate Y pMin p) (hτ : 0 ≤ τ) (hDM : 0 ≤ D_M) (hΔx : 0 < Δx)
    (hΔy : 0 ≤ Δy) (hJY : (J : ℝ) * Δy ≤ Y) (hcfl : τ * (2 * D_M / Δx ^ 2 + κ_M) ≤ 1)
    (hn : ∀ j ≤ J, 0 ≤ n i j) (hM : ∀ m : ℤ, 0 ≤ M m) :
    0 ≤ ibMdeStep τ Δx Δy D_M κ_M J p n M i := by
  rw [ibMdeStep_apply, discreteLaplacian1D_apply]
  let sec := Δy * ∑ j ∈ Finset.range (J + 1), p (latticePhenotype Δy j) * n i j
  have hsec_nn : 0 ≤ sec := by
    refine mul_nonneg hΔy (Finset.sum_nonneg fun j hj ↦ ?_)
    have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_nonneg (hp.pos_of_mem_Icc (latticePhenotype_mem_Icc hΔy hJY hj_le)).le (hn j hj_le)
  have hrew :
      M i + τ * (D_M * ((M (i + 1) + M (i - 1) - 2 * M i) / Δx ^ 2) - κ_M * M i + sec) =
        (1 - τ * (2 * D_M / Δx ^ 2 + κ_M)) * M i +
          (τ * D_M / Δx ^ 2) * (M (i + 1) + M (i - 1)) + τ * sec := by ring
  rw [hrew]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hcfl) (hM i))
      (mul_nonneg (div_nonneg (mul_nonneg hτ hDM) (sq_pos_of_pos hΔx).le)
        (add_nonneg (hM (i + 1)) (hM (i - 1)))))
    (mul_nonneg hτ hsec_nn)

/-- Multi-step nonnegativity of any MDE sequence `M (k + 1) = ibMdeStep ... (n k) (M k)` under
the CFL condition `τ * (2 * D_M / Δx^2 + κ_M) ≤ 1`. -/
theorem ibMde_nonneg_of_seq {Y pMin τ Δx Δy D_M κ_M : ℝ} {J : ℕ} {p : ℝ → ℝ}
    {n : ℕ → ℤ → ℕ → ℝ} {M : ℕ → ℤ → ℝ}
    (hp : IsMdeSecretionRate Y pMin p) (hτ : 0 ≤ τ) (hDM : 0 ≤ D_M) (hΔx : 0 < Δx)
    (hΔy : 0 ≤ Δy) (hJY : (J : ℝ) * Δy ≤ Y) (hcfl : τ * (2 * D_M / Δx ^ 2 + κ_M) ≤ 1)
    (hn : ∀ k i j, j ≤ J → 0 ≤ n k i j) (hM0 : ∀ i, 0 ≤ M 0 i)
    (hstep : ∀ k, M (k + 1) = ibMdeStep τ Δx Δy D_M κ_M J p (n k) (M k)) :
    ∀ k i, 0 ≤ M k i := by
  intro k
  induction k with
  | zero => exact hM0
  | succ k ih =>
    intro i; rw [hstep k]
    exact ibMdeStep_nonneg hp hτ hDM hΔx hΔy hJY hcfl (hn k i) ih

/-- One-step forward-Euler difference update for the ECM density `E`:
`E_i^{k+1} = E_i^k - τ * κ_E * M_i^k * E_i^k`. -/
def ibEcmStep (τ κ_E : ℝ) (M E : ℤ → ℝ) (i : ℤ) : ℝ := E i - τ * κ_E * M i * E i

theorem ibEcmStep_def (τ κ_E : ℝ) :
    ibEcmStep τ κ_E = fun M E i ↦ E i - τ * κ_E * M i * E i := by rfl

@[simp, grind =]
theorem ibEcmStep_apply (τ κ_E : ℝ) (M E : ℤ → ℝ) (i : ℤ) :
    ibEcmStep τ κ_E M E i = E i - τ * κ_E * M i * E i := by rfl

/-- Multiplicative factorization `E_i^{k+1} = (1 - τ * κ_E * M_i^k) * E_i^k`. -/
theorem ibEcmStep_eq_mul (τ κ_E : ℝ) (M E : ℤ → ℝ) (i : ℤ) :
    ibEcmStep τ κ_E M E i = (1 - τ * κ_E * M i) * E i := by
  rw [ibEcmStep_apply]; ring

/-- Single-step nonnegativity of `ibEcmStep` when `τ * κ_E * M_i ≤ 1` and `0 ≤ E_i`. -/
theorem ibEcmStep_nonneg {τ κ_E : ℝ} {M E : ℤ → ℝ} {i : ℤ}
    (hbound : τ * κ_E * M i ≤ 1) (hE : 0 ≤ E i) :
    0 ≤ ibEcmStep τ κ_E M E i := by
  rw [ibEcmStep_eq_mul]; exact mul_nonneg (sub_nonneg.mpr hbound) hE

/-- Single-step monotonic decay `E_i^{k+1} ≤ E_i^k` when `0 ≤ τ`, `0 ≤ κ_E`, `0 ≤ M_i`, and
`0 ≤ E_i`. -/
theorem ibEcmStep_le_self {τ κ_E : ℝ} {M E : ℤ → ℝ} {i : ℤ}
    (hτ : 0 ≤ τ) (hκE : 0 ≤ κ_E) (hM : 0 ≤ M i) (hE : 0 ≤ E i) :
    ibEcmStep τ κ_E M E i ≤ E i := by
  rw [ibEcmStep_apply]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hτ hκE) hM) hE]

/-- Invariance of `[0, EMax]` across all time-steps `k ∈ ℕ` and spatial indices `i ∈ ℤ` for any
ECM trajectory `E (k + 1) = ibEcmStep τ κ_E (M k) (E k)` with `E 0 i ∈ [0, EMax]` and
`0 ≤ M k i`, `τ * κ_E * M k i ≤ 1`. -/
theorem ibEcm_mem_Icc {τ κ_E EMax : ℝ} {M E : ℕ → ℤ → ℝ}
    (hstep : ∀ k, E (k + 1) = ibEcmStep τ κ_E (M k) (E k))
    (hE0 : ∀ i, E 0 i ∈ Set.Icc 0 EMax) (hτ : 0 ≤ τ) (hκE : 0 ≤ κ_E)
    (hM : ∀ k i, 0 ≤ M k i ∧ τ * κ_E * M k i ≤ 1) :
    ∀ k i, E k i ∈ Set.Icc 0 EMax := by
  intro k
  induction k with
  | zero => exact hE0
  | succ k ih =>
    intro i; rw [hstep k]
    exact ⟨ibEcmStep_nonneg (hM k i).2 (ih i).1,
      (ibEcmStep_le_self hτ hκE (hM k i).1 (ih i).1).trans (ih i).2⟩

/-- Pointwise time-monotonicity `E (k + 1) i ≤ E k i` of any discrete ECM trajectory under
nonnegative MDE degradation `0 ≤ M k i` and step bound `τ * κ_E * M k i ≤ 1`. -/
theorem ibEcm_le_self_succ {τ κ_E EMax : ℝ} {M E : ℕ → ℤ → ℝ}
    (hstep : ∀ k, E (k + 1) = ibEcmStep τ κ_E (M k) (E k))
    (hE0 : ∀ i, E 0 i ∈ Set.Icc 0 EMax) (hτ : 0 ≤ τ) (hκE : 0 ≤ κ_E)
    (hM : ∀ k i, 0 ≤ M k i ∧ τ * κ_E * M k i ≤ 1) (k : ℕ) (i : ℤ) :
    E (k + 1) i ≤ E k i := by
  have hEk : E k i ∈ Set.Icc 0 EMax := ibEcm_mem_Icc hstep hE0 hτ hκE hM k i
  rw [hstep k]; exact ibEcmStep_le_self hτ hκE (hM k i).1 hEk.1

/-- Global antitonicity `k₁ ≤ k₂ → E k₂ i ≤ E k₁ i` of the discrete ECM trajectory at each
spatial site `i`. -/
theorem ibEcm_antitone {τ κ_E EMax : ℝ} {M E : ℕ → ℤ → ℝ}
    (hstep : ∀ k, E (k + 1) = ibEcmStep τ κ_E (M k) (E k))
    (hE0 : ∀ i, E 0 i ∈ Set.Icc 0 EMax) (hτ : 0 ≤ τ) (hκE : 0 ≤ κ_E)
    (hM : ∀ k i, 0 ≤ M k i ∧ τ * κ_E * M k i ≤ 1) (i : ℤ) :
    Antitone (fun k ↦ E k i) :=
  antitone_nat_of_succ_le fun k ↦ ibEcm_le_self_succ hstep hE0 hτ hκE hM k i

end MdeAndEcmDynamics

end Papers.arxiv_2310_19933
