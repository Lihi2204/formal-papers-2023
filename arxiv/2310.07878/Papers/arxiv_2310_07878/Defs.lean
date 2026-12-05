module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smita Sahu, "Coupled Scheme for Linear and
   Hamilton-Jacobi Equations: Theoretical and Numerical Aspects", arXiv:2310.07878 (v1),
   https://arxiv.org/abs/2310.07878. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.UltraBee
public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled SL+UB Scheme: Grids, Regularity Indicator, Projections, and Operators

Formalizes Section 2 and the stability, TVD/TVB, and flux-consistency predicates of Section 3 from
Smita Sahu, *"Coupled Scheme for Linear and Hamilton-Jacobi Equations: Theoretical and Numerical
Aspects"* (`arXiv:2310.07878v1`):

1. **Dual grids $G^{SL}, G^{UB}$ and cell averages**: builds $G^{UB}$ (`ubGridNode`), cell
   intervals `cellInterval`, and dual cell averages `ubCellAverage` directly over
   `NumericalAnalysis.uniformGridNode`.
2. **Regularity classifier and indicator $\sigma$**: defines `IsRegularCell`, `IsSingularCell`,
   `singularCellSet`, `singularRegion`, `regularRegion`, and `regularityIndicator` using
   `NumericalAnalysis.FiniteVolume.backwardDiff`.
3. **Local projection operators**: defines $P^{SL}$ (`projSL`, `projSLGrid`) and $P^{UB}$
   (`projUB`, `projUBGrid`) and proves interval containment and constant preservation.
4. **Semi-Lagrangian and coupled SL+UB updates**: defines the $P_1$-SL advection step
   `slAdvectStep` via `NumericalAnalysis.linearGridInterp`, establishes its convex-combination form
   `slCFLStep` under $|\nu| \le 1$, and defines the coupled update operators `coupledWBarNext`,
   `coupledWNext`, and multi-step iteration `coupledIter`.
5. **Analysis predicates**: defines `discreteVar`, `IsTVDSequence`, `IsTVBOnHorizon`,
   `IsLocalLInfStableStep`, and `IsUBFluxConsistent`.

## Main declarations

- `Papers.arxiv_2310_07878.ubGridNode`, `Papers.arxiv_2310_07878.cellInterval`,
  `Papers.arxiv_2310_07878.ubCellAverage`,
  `Papers.arxiv_2310_07878.ubCellAverage_eq_shifted_integral`
- `Papers.arxiv_2310_07878.IsRegularCell`, `Papers.arxiv_2310_07878.IsSingularCell`,
  `Papers.arxiv_2310_07878.singularCellSet`, `Papers.arxiv_2310_07878.singularRegion`,
  `Papers.arxiv_2310_07878.regularRegion`, `Papers.arxiv_2310_07878.regularityIndicator`,
  `Papers.arxiv_2310_07878.backwardDiff_succ_eq_forwardDiff`,
  `Papers.arxiv_2310_07878.isRegularCell_iff_forwardDiff`,
  `Papers.arxiv_2310_07878.regularityIndicator_eq_zero_iff_mem_singularRegion`,
  `Papers.arxiv_2310_07878.regularityIndicator_eq_one_iff_mem_regularRegion`
- `Papers.arxiv_2310_07878.projSL`, `Papers.arxiv_2310_07878.projUB`,
  `Papers.arxiv_2310_07878.projSLGrid`, `Papers.arxiv_2310_07878.projUBGrid`
- `Papers.arxiv_2310_07878.slAdvectStep`, `Papers.arxiv_2310_07878.slCFLStep`,
  `Papers.arxiv_2310_07878.slAdvectStep_eq_slCFLStep`,
  `Papers.arxiv_2310_07878.slAdvectStep_mem_Icc`
- `Papers.arxiv_2310_07878.coupledSLInput`, `Papers.arxiv_2310_07878.coupledUBInput`,
  `Papers.arxiv_2310_07878.coupledWBarNext`, `Papers.arxiv_2310_07878.coupledWNext`,
  `Papers.arxiv_2310_07878.coupledIter`,
  `Papers.arxiv_2310_07878.coupledSLInput_coupledIter_succ`
- `Papers.arxiv_2310_07878.discreteVar`,
  `Papers.arxiv_2310_07878.discreteTotalVariation_eq_tsum_sub_succ`,
  `Papers.arxiv_2310_07878.IsTVDSequence`, `Papers.arxiv_2310_07878.IsTVBOnHorizon`,
  `Papers.arxiv_2310_07878.IsTVBScheme`, `Papers.arxiv_2310_07878.IsLocalLInfStableStep`,
  `Papers.arxiv_2310_07878.IsUBFluxConsistent`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Subsection 2.1: `slAdvectStep`, `linearGridInterp_eq_cell_convex`.
- Subsection 2.2 (Algorithm 1): `ubCellAverage` (shifted dual cell `[x_j, x_{j+1}]` in
  Section 2.3), `NumericalAnalysis.FiniteVolume.ubAdvectStep`, `ubHJStep`.
- Subsection 2.3 (Figure 1, `Regular cell`, `Singular cell`, `Singular and regular region`,
  Definitions of $P^{SL}$ and $P^{UB}$, Algorithm 2): `ubGridNode`, `cellInterval`,
  `IsRegularCell`, `IsSingularCell`, `singularCellSet`, `singularRegion`, `regularRegion`,
  `regularityIndicator`, `projSL`, `projUB`, `projSLGrid`, `projUBGrid`, `coupledSLInput`,
  `coupledUBInput`, `coupledWBarNext`, `coupledWNext`, `coupledIter`.
- Section 3: `IsTVDSequence`, `IsTVBOnHorizon`, `IsLocalLInfStableStep`, `IsUBFluxConsistent`,
  `slCFLStep`, `discreteVar`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Grids $G^{SL}$, $G^{UB}$, Cells, and Dual Cell Averages -/

section GridsAndCells

/-- Dual finite-volume grid node $\overline{x}_j = x_j + \Delta x / 2$ of $G^{UB}$. -/
noncomputable def ubGridNode (dx : ℝ) (j : ℤ) : ℝ :=
  uniformGridNode dx j + dx / 2

lemma ubGridNode_def (dx : ℝ) :
    ubGridNode dx = fun j : ℤ ↦ uniformGridNode dx j + dx / 2 := by rfl

@[simp, grind =] lemma ubGridNode_apply (dx : ℝ) (j : ℤ) :
    ubGridNode dx j = uniformGridNode dx j + dx / 2 := by rfl

/-- The dual node $\overline{x}_j$ is the midpoint of $[x_j, x_{j+1}]$. -/
theorem ubGridNode_eq_midpoint (dx : ℝ) (j : ℤ) :
    ubGridNode dx j = (uniformGridNode dx j + uniformGridNode dx (j + 1)) / 2 := by
  rw [ubGridNode_apply, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
  ring

/-- For `0 < dx`, `x_j < \overline{x}_j`. -/
theorem uniformGridNode_lt_ubGridNode {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    uniformGridNode dx j < ubGridNode dx j := by
  rw [ubGridNode_apply]; linarith

/-- For `0 < dx`, `\overline{x}_j < x_{j+1}`. -/
theorem ubGridNode_lt_succ_uniformGridNode {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    ubGridNode dx j < uniformGridNode dx (j + 1) := by
  rw [ubGridNode_apply, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
  linarith

/-- Half-open cell $C_j = [x_j, x_{j+1})$ on the uniform grid $G^{SL}$. -/
def cellInterval (dx : ℝ) (j : ℤ) : Set ℝ :=
  Set.Ico (uniformGridNode dx j) (uniformGridNode dx (j + 1))

lemma cellInterval_def (dx : ℝ) (j : ℤ) :
    cellInterval dx j = Set.Ico (uniformGridNode dx j) (uniformGridNode dx (j + 1)) := by rfl

@[simp, grind =] lemma mem_cellInterval_iff (dx : ℝ) (j : ℤ) (x : ℝ) :
    x ∈ cellInterval dx j ↔ uniformGridNode dx j ≤ x ∧ x < uniformGridNode dx (j + 1) := by rfl

/-- For `0 < dx`, `x ∈ C_j` if and only if `gridCellIndex dx x = j`. -/
theorem mem_cellInterval_iff_gridCellIndex {dx : ℝ} (hdx : 0 < dx) (j : ℤ) (x : ℝ) :
    x ∈ cellInterval dx j ↔ gridCellIndex dx x = j := by
  rw [mem_cellInterval_iff, uniformGridNode_apply, uniformGridNode_apply, gridCellIndex_apply,
    Int.cast_add, Int.cast_one, Int.floor_eq_iff, le_div_iff₀ hdx, div_lt_iff₀ hdx,
    add_mul, one_mul]

/-- Exact finite-volume cell average $\frac{1}{\Delta x} \int_{x_j}^{x_{j+1}} u(x)\,dx$
centered at $\overline{x}_j \in G^{UB}$. -/
noncomputable def ubCellAverage (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) : ℝ :=
  dx⁻¹ * ∫ x in uniformGridNode dx j..uniformGridNode dx (j + 1), u x

lemma ubCellAverage_def (dx : ℝ) (u : ℝ → ℝ) :
    ubCellAverage dx u =
      fun j : ℤ ↦ dx⁻¹ * ∫ x in uniformGridNode dx j..uniformGridNode dx (j + 1), u x := by rfl

@[simp, grind =] lemma ubCellAverage_apply (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    ubCellAverage dx u j =
      dx⁻¹ * ∫ x in uniformGridNode dx j..uniformGridNode dx (j + 1), u x := by rfl

/-- Constant functions have exact cell average `c` whenever `dx ≠ 0`. -/
theorem ubCellAverage_const {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (j : ℤ) :
    ubCellAverage dx (fun _ ↦ c) j = c := by
  rw [ubCellAverage_apply, intervalIntegral.integral_const, smul_eq_mul]
  have hsub : uniformGridNode dx (j + 1) - uniformGridNode dx j = dx := by
    rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hdx, one_mul]

/-- The zero function has zero cell average everywhere. -/
theorem ubCellAverage_zero (dx : ℝ) (j : ℤ) :
    ubCellAverage dx (fun _ ↦ 0) j = 0 := by
  simp [ubCellAverage_apply]

/-- On the shifted dual grid $\overline{x}_j = x_j + \Delta x / 2$, `ubCellAverage` equals
$\Delta x^{-1} \int_{\overline{x}_j - \Delta x / 2}^{\overline{x}_j + \Delta x / 2} u(x)\,dx$. -/
theorem ubCellAverage_eq_shifted_integral (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    ubCellAverage dx u j =
      dx⁻¹ * ∫ x in (ubGridNode dx j - dx / 2)..(ubGridNode dx j + dx / 2), u x := by
  have hL : ubGridNode dx j - dx / 2 = uniformGridNode dx j := by
    rw [ubGridNode_apply]; ring
  have hR : ubGridNode dx j + dx / 2 = uniformGridNode dx (j + 1) := by
    rw [ubGridNode_apply, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
    ring
  rw [ubCellAverage_apply, hL, hR]

end GridsAndCells

/-! ### 2. Regularity Indicator, Regular Cells, and Singular Region -/

section RegularityClassifier

/-- Cell $C_j = [x_j, x_{j+1})$ is **regular** for threshold $\delta$ and mesh spacing $\Delta x$
when $|D^- u_j| < \delta$ and consecutive left differences $D^- u_{j-1}, D^- u_j, D^- u_{j+1}$
have strictly matching nonzero signs. -/
def IsRegularCell (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) : Prop :=
  |backwardDiff dx u j| < δ ∧
    0 < backwardDiff dx u (j - 1) * backwardDiff dx u j ∧
    0 < backwardDiff dx u j * backwardDiff dx u (j + 1)

lemma isRegularCell_def (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    IsRegularCell δ dx u j = (|backwardDiff dx u j| < δ ∧
      0 < backwardDiff dx u (j - 1) * backwardDiff dx u j ∧
      0 < backwardDiff dx u j * backwardDiff dx u (j + 1)) := by rfl

@[simp, grind =] lemma isRegularCell_iff (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    IsRegularCell δ dx u j ↔ |backwardDiff dx u j| < δ ∧
      0 < backwardDiff dx u (j - 1) * backwardDiff dx u j ∧
      0 < backwardDiff dx u j * backwardDiff dx u (j + 1) := by exact Iff.rfl

/-- Cell $C_j$ is **singular** if it is not regular. -/
def IsSingularCell (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) : Prop :=
  ¬ IsRegularCell δ dx u j

lemma isSingularCell_def (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    IsSingularCell δ dx u j = ¬ IsRegularCell δ dx u j := by rfl

@[simp, grind =] lemma isSingularCell_iff (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    IsSingularCell δ dx u j ↔ ¬ IsRegularCell δ dx u j := by exact Iff.rfl

/-- Set $\mathcal{C}_s$ of indices of singular cells. -/
def singularCellSet (δ dx : ℝ) (u : ℤ → ℝ) : Set ℤ :=
  {j : ℤ | IsSingularCell δ dx u j}

lemma singularCellSet_def (δ dx : ℝ) (u : ℤ → ℝ) :
    singularCellSet δ dx u = {j : ℤ | IsSingularCell δ dx u j} := by rfl

@[simp, grind =] lemma mem_singularCellSet_iff (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    j ∈ singularCellSet δ dx u ↔ IsSingularCell δ dx u j := by exact Iff.rfl

/-- Singular region $\Omega_{sin} = \bigcup_{j \in \mathcal{C}_s} C_j$. -/
def singularRegion (δ dx : ℝ) (u : ℤ → ℝ) : Set ℝ :=
  ⋃ j ∈ singularCellSet δ dx u, cellInterval dx j

lemma singularRegion_def (δ dx : ℝ) (u : ℤ → ℝ) :
    singularRegion δ dx u = ⋃ j ∈ singularCellSet δ dx u, cellInterval dx j := by rfl

/-- For `0 < dx`, `x ∈ singularRegion δ dx u` iff `IsSingularCell δ dx u (gridCellIndex dx x)`. -/
theorem mem_singularRegion_iff {δ dx : ℝ} (hdx : 0 < dx) (u : ℤ → ℝ) (x : ℝ) :
    x ∈ singularRegion δ dx u ↔ IsSingularCell δ dx u (gridCellIndex dx x) := by
  rw [singularRegion_def, Set.mem_iUnion₂]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [mem_cellInterval_iff_gridCellIndex hdx] at hx
    rwa [← hx] at hj
  · intro h
    exact ⟨gridCellIndex dx x, h, (mem_cellInterval_iff_gridCellIndex hdx _ _).mpr rfl⟩

/-- Regular region $\Omega_{reg} = \mathbb{R} \setminus \Omega_{sin}$. -/
def regularRegion (δ dx : ℝ) (u : ℤ → ℝ) : Set ℝ :=
  (singularRegion δ dx u)ᶜ

lemma regularRegion_def (δ dx : ℝ) (u : ℤ → ℝ) :
    regularRegion δ dx u = (singularRegion δ dx u)ᶜ := by rfl

/-- For `0 < dx`, `x ∈ regularRegion δ dx u` iff `IsRegularCell δ dx u (gridCellIndex dx x)`. -/
theorem mem_regularRegion_iff {δ dx : ℝ} (hdx : 0 < dx) (u : ℤ → ℝ) (x : ℝ) :
    x ∈ regularRegion δ dx u ↔ IsRegularCell δ dx u (gridCellIndex dx x) := by
  rw [regularRegion_def, Set.mem_compl_iff, mem_singularRegion_iff hdx, isSingularCell_iff, not_not]

/-- Regularity indicator $\sigma_j \in \{0, 1\}$ equal to `1` on regular cells and `0` on singular
cells. -/
noncomputable def regularityIndicator (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ := by
  classical
  exact if IsRegularCell δ dx u j then 1 else 0

/-- `regularityIndicator δ dx u j = 1` iff cell `j` is regular. -/
@[simp, grind =] theorem regularityIndicator_eq_one_iff (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    regularityIndicator δ dx u j = 1 ↔ IsRegularCell δ dx u j := by
  classical
  change (if IsRegularCell δ dx u j then (1 : ℝ) else 0) = 1 ↔ _
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun h1 ↦ absurd h1 h⟩

/-- `regularityIndicator δ dx u j = 0` iff cell `j` is singular (not regular). -/
@[simp, grind =] theorem regularityIndicator_eq_zero_iff (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    regularityIndicator δ dx u j = 0 ↔ ¬ IsRegularCell δ dx u j := by
  classical
  change (if IsRegularCell δ dx u j then (1 : ℝ) else 0) = 0 ↔ _
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 one_ne_zero, fun h0 ↦ absurd h h0⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Every value of `regularityIndicator` is either `0` or `1`. -/
theorem regularityIndicator_zero_or_one (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    regularityIndicator δ dx u j = 0 ∨ regularityIndicator δ dx u j = 1 := by
  classical
  change (if IsRegularCell δ dx u j then (1 : ℝ) else 0) = 0 ∨
    (if IsRegularCell δ dx u j then (1 : ℝ) else 0) = 1
  split_ifs <;> simp

/-- `regularityIndicator` evaluates to `1` on a regular cell. -/
theorem regularityIndicator_eq_one_of {δ dx : ℝ} {u : ℤ → ℝ} {j : ℤ}
    (h : IsRegularCell δ dx u j) : regularityIndicator δ dx u j = 1 :=
  (regularityIndicator_eq_one_iff δ dx u j).mpr h

/-- `regularityIndicator` evaluates to `0` on a singular cell. -/
theorem regularityIndicator_eq_zero_of {δ dx : ℝ} {u : ℤ → ℝ} {j : ℤ}
    (h : ¬ IsRegularCell δ dx u j) : regularityIndicator δ dx u j = 0 :=
  (regularityIndicator_eq_zero_iff δ dx u j).mpr h

/-- Every value of `regularityIndicator` lies in `[0, 1]`. -/
theorem regularityIndicator_mem_Icc (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    regularityIndicator δ dx u j ∈ Set.Icc 0 1 := by
  rcases regularityIndicator_zero_or_one δ dx u j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The shifted left difference $D^- u_{j+1}$ equals the right difference $D^+ u_j$
(`forwardDiff dx u j`). -/
theorem backwardDiff_succ_eq_forwardDiff (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    backwardDiff dx u (j + 1) = forwardDiff dx u j := by
  rw [backwardDiff_def, forwardDiff_def, add_sub_cancel_right]

/-- Characterization of `IsRegularCell` in terms of left and right discrete derivatives
`backwardDiff` ($D^- u_j$) and `forwardDiff` ($D^+ u_j$). -/
theorem isRegularCell_iff_forwardDiff (δ dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    IsRegularCell δ dx u j ↔ |backwardDiff dx u j| < δ ∧
      0 < backwardDiff dx u (j - 1) * backwardDiff dx u j ∧
      0 < backwardDiff dx u j * forwardDiff dx u j := by
  rw [isRegularCell_iff, backwardDiff_succ_eq_forwardDiff]

/-- For `0 < dx`, `regularityIndicator δ dx u j = 0` iff node `x_j` lies in `singularRegion`. -/
theorem regularityIndicator_eq_zero_iff_mem_singularRegion {δ dx : ℝ} (hdx : 0 < dx)
    (u : ℤ → ℝ) (j : ℤ) :
    regularityIndicator δ dx u j = 0 ↔ uniformGridNode dx j ∈ singularRegion δ dx u := by
  have hmem : uniformGridNode dx j ∈ cellInterval dx j := by
    rw [mem_cellInterval_iff, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add,
      Int.cast_one]
    exact ⟨le_rfl, by linarith⟩
  have hidx : gridCellIndex dx (uniformGridNode dx j) = j :=
    (mem_cellInterval_iff_gridCellIndex hdx j _).mp hmem
  rw [regularityIndicator_eq_zero_iff, mem_singularRegion_iff hdx, hidx, isSingularCell_iff]

/-- For `0 < dx`, `regularityIndicator δ dx u j = 1` iff node `x_j` lies in `regularRegion`. -/
theorem regularityIndicator_eq_one_iff_mem_regularRegion {δ dx : ℝ} (hdx : 0 < dx)
    (u : ℤ → ℝ) (j : ℤ) :
    regularityIndicator δ dx u j = 1 ↔ uniformGridNode dx j ∈ regularRegion δ dx u := by
  have hmem : uniformGridNode dx j ∈ cellInterval dx j := by
    rw [mem_cellInterval_iff, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add,
      Int.cast_one]
    exact ⟨le_rfl, by linarith⟩
  have hidx : gridCellIndex dx (uniformGridNode dx j) = j :=
    (mem_cellInterval_iff_gridCellIndex hdx j _).mp hmem
  rw [regularityIndicator_eq_one_iff, mem_regularRegion_iff hdx, hidx]

end RegularityClassifier

/-! ### 3. Local Projection Operators $P^{SL}$ and $P^{UB}$ -/

section Projections

/-- Local projection operator $P^{SL}(\overline{u}_{j-1/2}, \overline{u}_{j+1/2}) =
(\overline{u}_{j-1/2} + \overline{u}_{j+1/2}) / 2$ reconstructing a nodal value from adjacent cell
averages. -/
noncomputable def projSL (uBarL uBarR : ℝ) : ℝ :=
  (uBarL + uBarR) / 2

lemma projSL_def : projSL = fun uBarL uBarR ↦ (uBarL + uBarR) / 2 := by rfl

@[simp, grind =] lemma projSL_apply (uBarL uBarR : ℝ) :
    projSL uBarL uBarR = (uBarL + uBarR) / 2 := by rfl

/-- Local projection operator $P^{UB}(u_j, u_{j+1}) = (u_j + u_{j+1}) / 2$ reconstructing a
cell average from its endpoint nodal values. -/
noncomputable def projUB (uL uR : ℝ) : ℝ :=
  (uL + uR) / 2

lemma projUB_def : projUB = fun uL uR ↦ (uL + uR) / 2 := by rfl

@[simp, grind =] lemma projUB_apply (uL uR : ℝ) :
    projUB uL uR = (uL + uR) / 2 := by rfl

/-- Grid-level SL projection `projSLGrid uBar j = projSL (uBar (j - 1)) (uBar j)`. -/
noncomputable def projSLGrid (uBar : ℤ → ℝ) (j : ℤ) : ℝ :=
  projSL (uBar (j - 1)) (uBar j)

lemma projSLGrid_def (uBar : ℤ → ℝ) :
    projSLGrid uBar = fun j : ℤ ↦ projSL (uBar (j - 1)) (uBar j) := by rfl

@[simp, grind =] lemma projSLGrid_apply (uBar : ℤ → ℝ) (j : ℤ) :
    projSLGrid uBar j = projSL (uBar (j - 1)) (uBar j) := by rfl

/-- Grid-level UB projection `projUBGrid u j = projUB (u j) (u (j + 1))`. -/
noncomputable def projUBGrid (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  projUB (u j) (u (j + 1))

lemma projUBGrid_def (u : ℤ → ℝ) :
    projUBGrid u = fun j : ℤ ↦ projUB (u j) (u (j + 1)) := by rfl

@[simp, grind =] lemma projUBGrid_apply (u : ℤ → ℝ) (j : ℤ) :
    projUBGrid u j = projUB (u j) (u (j + 1)) := by rfl

/-- Interval preservation for `projSL`: `projSL a b ∈ [min a b, max a b]`. -/
theorem projSL_mem_Icc (a b : ℝ) : projSL a b ∈ Set.Icc (min a b) (max a b) := by
  rw [projSL_apply, Set.mem_Icc]
  constructor <;> linarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b]

/-- Interval preservation for `projUB`: `projUB a b ∈ [min a b, max a b]`. -/
theorem projUB_mem_Icc (a b : ℝ) : projUB a b ∈ Set.Icc (min a b) (max a b) :=
  projSL_mem_Icc a b

/-- Global interval preservation for `projSLGrid`. -/
theorem projSLGrid_mem_Icc_global {m M : ℝ} {uBar : ℤ → ℝ}
    (hu : ∀ k : ℤ, uBar k ∈ Set.Icc m M) (j : ℤ) : projSLGrid uBar j ∈ Set.Icc m M := by
  have h := projSL_mem_Icc (uBar (j - 1)) (uBar j)
  exact ⟨le_trans (le_min (hu (j - 1)).1 (hu j).1) h.1,
    le_trans h.2 (max_le (hu (j - 1)).2 (hu j).2)⟩

/-- Global interval preservation for `projUBGrid`. -/
theorem projUBGrid_mem_Icc_global {m M : ℝ} {u : ℤ → ℝ}
    (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) : projUBGrid u j ∈ Set.Icc m M := by
  have h := projUB_mem_Icc (u j) (u (j + 1))
  exact ⟨le_trans (le_min (hu j).1 (hu (j + 1)).1) h.1,
    le_trans h.2 (max_le (hu j).2 (hu (j + 1)).2)⟩

/-- Constant preservation for `projSLGrid`. -/
theorem projSLGrid_const (c : ℝ) (j : ℤ) : projSLGrid (fun _ ↦ c) j = c := by
  rw [projSLGrid_apply, projSL_apply]; ring

/-- Constant preservation for `projUBGrid`. -/
theorem projUBGrid_const (c : ℝ) (j : ℤ) : projUBGrid (fun _ ↦ c) j = c := by
  rw [projUBGrid_apply, projUB_apply]; ring

end Projections

/-! ### 4. Semi-Lagrangian Step and Coupled SL+UB Algorithm -/

section CoupledAlgorithm

/-- On each closed cell $[x_j, x_{j+1}]$ (`0 < dx`), `linearGridInterp` matches the $P_1$
formula $((x_{j+1} - x)/\Delta x) v_j + ((x - x_j)/\Delta x) v_{j+1}$. -/
theorem linearGridInterp_eq_cell_convex {dx : ℝ} (hdx : 0 < dx) (v : ℤ → ℝ) (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (uniformGridNode dx j) (uniformGridNode dx (j + 1))) :
    linearGridInterp dx v x =
      ((uniformGridNode dx (j + 1) - x) / dx) * v j +
        ((x - uniformGridNode dx j) / dx) * v (j + 1) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hnod := isNodalGridInterpolator_linearGridInterp hdx.ne' v (j + 1)
    rw [hnod, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
    have hd : dx ≠ 0 := hdx.ne'
    field_simp; ring
  · have hidx : gridCellIndex dx x = j :=
      (mem_cellInterval_iff_gridCellIndex hdx j x).mp ⟨hx.1, hlt⟩
    rw [linearGridInterp_apply, hidx, gridLocalCoord_apply, hidx, uniformGridNode_apply,
      uniformGridNode_apply, Int.cast_add, Int.cast_one]
    have hd : dx ≠ 0 := hdx.ne'
    field_simp; ring

/-- One-step first-order $P_1$ semi-Lagrangian advection step
`S_j^{SL}[u] = I_1[u](x_j - c \Delta t)`. -/
noncomputable def slAdvectStep (dx dt c : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  linearGridInterp dx u (uniformGridNode dx j - c * dt)

lemma slAdvectStep_def (dx dt c : ℝ) (u : ℤ → ℝ) :
    slAdvectStep dx dt c u =
      fun j : ℤ ↦ linearGridInterp dx u (uniformGridNode dx j - c * dt) := by rfl

@[simp, grind =] lemma slAdvectStep_apply (dx dt c : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    slAdvectStep dx dt c u j =
      linearGridInterp dx u (uniformGridNode dx j - c * dt) := by rfl

/-- Explicit upwind convex-combination form of the $P_1$-SL step under $|\nu| \le 1$:
$\nu u_{j-1} + (1 - \nu) u_j$ for $0 \le \nu \le 1$, and
$(-\nu) u_{j+1} + (1 + \nu) u_j$ for $-1 \le \nu < 0$. -/
noncomputable def slCFLStep (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ ν then ν * u (j - 1) + (1 - ν) * u j
  else (-ν) * u (j + 1) + (1 + ν) * u j

lemma slCFLStep_def (ν : ℝ) (u : ℤ → ℝ) :
    slCFLStep ν u = fun j : ℤ ↦
      if 0 ≤ ν then ν * u (j - 1) + (1 - ν) * u j
      else (-ν) * u (j + 1) + (1 + ν) * u j := by rfl

@[simp, grind =] lemma slCFLStep_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    slCFLStep ν u j =
      if 0 ≤ ν then ν * u (j - 1) + (1 - ν) * u j
      else (-ν) * u (j + 1) + (1 + ν) * u j := by rfl

/-- Under `0 < dx` and `|courantNumber c dt dx| ≤ 1`, `slAdvectStep dx dt c u j` equals
`slCFLStep (courantNumber c dt dx) u j`. -/
theorem slAdvectStep_eq_slCFLStep {dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    slAdvectStep dx dt c u j = slCFLStep (courantNumber c dt dx) u j := by
  set ν := courantNumber c dt dx
  have hc_eq : c * dt = ν * dx := by
    rw [show ν = c * dt / dx from courantNumber_apply c dt dx, div_mul_cancel₀ _ hdx.ne']
  have hν_abs := abs_le.mp hcfl
  rw [slAdvectStep_apply, slCFLStep_apply, hc_eq]
  split_ifs with h0
  · have hx : uniformGridNode dx j - ν * dx ∈
        Set.Icc (uniformGridNode dx (j - 1)) (uniformGridNode dx j) := by
      rw [Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_one]
      constructor <;> nlinarith
    have hconv := linearGridInterp_eq_cell_convex hdx u (j - 1)
      (by rw [show j - 1 + 1 = j by omega]; exact hx)
    rw [show j - 1 + 1 = j by omega] at hconv
    rw [hconv, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_one]
    have hd : dx ≠ 0 := hdx.ne'
    field_simp; ring
  · have hneg : ν < 0 := lt_of_not_ge h0
    have hx : uniformGridNode dx j - ν * dx ∈
        Set.Icc (uniformGridNode dx j) (uniformGridNode dx (j + 1)) := by
      rw [Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
      constructor <;> nlinarith
    have hconv := linearGridInterp_eq_cell_convex hdx u j hx
    rw [hconv, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
    have hd : dx ≠ 0 := hdx.ne'
    field_simp; ring

/-- Local $L^\infty$-stability of `slAdvectStep` under `|courantNumber c dt dx| ≤ 1`. -/
theorem slAdvectStep_mem_Icc {dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    if 0 ≤ courantNumber c dt dx then
      slAdvectStep dx dt c u j ∈ Set.Icc (min (u j) (u (j - 1))) (max (u j) (u (j - 1)))
    else
      slAdvectStep dx dt c u j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1))) := by
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slCFLStep_apply]
  have hν_abs := abs_le.mp hcfl
  set ν := courantNumber c dt dx
  split_ifs with h0
  · refine ⟨?_, ?_⟩
    · have h1 : ν * min (u j) (u (j - 1)) ≤ ν * u (j - 1) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) h0
      have h2 : (1 - ν) * min (u j) (u (j - 1)) ≤ (1 - ν) * u j :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hν_abs.2)
      linarith
    · have h1 : ν * u (j - 1) ≤ ν * max (u j) (u (j - 1)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) h0
      have h2 : (1 - ν) * u j ≤ (1 - ν) * max (u j) (u (j - 1)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hν_abs.2)
      linarith
  · have hneg : ν < 0 := lt_of_not_ge h0
    refine ⟨?_, ?_⟩
    · have h1 : (-ν) * min (u j) (u (j + 1)) ≤ (-ν) * u (j + 1) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (neg_pos.mpr hneg).le
      have h2 : (1 + ν) * min (u j) (u (j + 1)) ≤ (1 + ν) * u j :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      linarith
    · have h1 : (-ν) * u (j + 1) ≤ (-ν) * max (u j) (u (j + 1)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (neg_pos.mpr hneg).le
      have h2 : (1 + ν) * u j ≤ (1 + ν) * max (u j) (u (j + 1)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      linarith

/-- Global $L^\infty$-stability of `slAdvectStep` under `|courantNumber c dt dx| ≤ 1`. -/
theorem slAdvectStep_mem_Icc_global {dx dt c m M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u : ℤ → ℝ} (hu : ∀ k : ℤ, u k ∈ Set.Icc m M)
    (j : ℤ) : slAdvectStep dx dt c u j ∈ Set.Icc m M := by
  have hloc := slAdvectStep_mem_Icc hdx hcfl u j
  split_ifs at hloc
  · exact ⟨le_trans (le_min (hu j).1 (hu (j - 1)).1) hloc.1,
      le_trans hloc.2 (max_le (hu j).2 (hu (j - 1)).2)⟩
  · exact ⟨le_trans (le_min (hu j).1 (hu (j + 1)).1) hloc.1,
      le_trans hloc.2 (max_le (hu j).2 (hu (j + 1)).2)⟩

/-- Constant preservation for `slAdvectStep`. -/
theorem slAdvectStep_const {dx dt c : ℝ} (c₀ : ℝ) (j : ℤ) :
    slAdvectStep dx dt c (fun _ ↦ c₀) j = c₀ := by
  rw [slAdvectStep_apply]
  exact isConstantPreservingInterpolator_linearGridInterp dx c₀ _

/-- Three-point stencil locality of `slAdvectStep` under `0 < dx` and `|courantNumber c dt dx| ≤ 1`:
if `u` and `v` agree on `{j - 1, j, j + 1}`, then `slAdvectStep dx dt c u j =
slAdvectStep dx dt c v j`. -/
theorem slAdvectStep_congr_stencil {dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u v : ℤ → ℝ} {j : ℤ}
    (hm1 : u (j - 1) = v (j - 1)) (h0 : u j = v j) (hp1 : u (j + 1) = v (j + 1)) :
    slAdvectStep dx dt c u j = slAdvectStep dx dt c v j := by
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slAdvectStep_eq_slCFLStep hdx hcfl,
    slCFLStep_apply, slCFLStep_apply, hm1, h0, hp1]

/-- Five-cell stencil locality of `ubAdvectStep`: if `u` and `v` agree on
`Set.Icc (j - 2) (j + 2)`, then `ubAdvectStep ν u j = ubAdvectStep ν v j`. -/
theorem ubAdvectStep_congr_Icc (ν : ℝ) {u v : ℤ → ℝ} {j : ℤ}
    (h : ∀ k ∈ Set.Icc (j - 2) (j + 2), u k = v k) :
    ubAdvectStep ν u j = ubAdvectStep ν v j := by
  have heq : ∀ m : ℤ, j - 2 ≤ m → m ≤ j + 2 → u m = v m := fun m h1 h2 ↦ h m ⟨h1, h2⟩
  have hfp : ∀ r : ℤ, j - 1 ≤ r → r ≤ j → ubFluxPos ν u r = ubFluxPos ν v r :=
    fun r hr1 hr2 ↦ by
      rw [ubFluxPos_apply, ubFluxPos_apply, ubLowerPos_apply, ubLowerPos_apply,
        ubUpperPos_apply, ubUpperPos_apply,
        heq (r - 1) (by omega) (by omega), heq r (by omega) (by omega),
        heq (r + 1) (by omega) (by omega)]
  have hfn : ∀ r : ℤ, j ≤ r → r ≤ j + 1 → ubFluxNeg ν u r = ubFluxNeg ν v r :=
    fun r hr1 hr2 ↦ by
      rw [ubFluxNeg_apply, ubFluxNeg_apply, ubLowerNeg_apply, ubLowerNeg_apply,
        ubUpperNeg_apply, ubUpperNeg_apply,
        heq (r - 1) (by omega) (by omega), heq r (by omega) (by omega),
        heq (r + 1) (by omega) (by omega)]
  rw [ubAdvectStep_apply, ubAdvectStep_apply, heq j (by omega) (by omega)]
  split_ifs
  · rw [hfp j (by omega) (by omega), hfp (j - 1) (by omega) (by omega)]
  · rw [hfn (j + 1) (by omega) (by omega), hfn j (by omega) (by omega)]

/-- Pre-projected nodal input for the SL branch: uses `projSLGrid wBar k` where `σPrev k = 0`
(previously evolved on $G^{UB}$) and `w k` otherwise. -/
noncomputable def coupledSLInput (w wBar σPrev : ℤ → ℝ) (k : ℤ) : ℝ :=
  if σPrev k = 0 then projSLGrid wBar k else w k

lemma coupledSLInput_def (w wBar σPrev : ℤ → ℝ) :
    coupledSLInput w wBar σPrev =
      fun k : ℤ ↦ if σPrev k = 0 then projSLGrid wBar k else w k := by rfl

@[simp, grind =] lemma coupledSLInput_apply (w wBar σPrev : ℤ → ℝ) (k : ℤ) :
    coupledSLInput w wBar σPrev k =
      if σPrev k = 0 then projSLGrid wBar k else w k := by rfl

/-- When `σPrev k ≠ 0`, `coupledSLInput` returns `w k`. -/
lemma coupledSLInput_eq_self {w wBar σPrev : ℤ → ℝ} {k : ℤ} (h : σPrev k ≠ 0) :
    coupledSLInput w wBar σPrev k = w k := by
  simp [coupledSLInput_apply, h]

/-- When `σPrev k = 0`, `coupledSLInput` returns `projSLGrid wBar k`. -/
lemma coupledSLInput_eq_projSLGrid {w wBar σPrev : ℤ → ℝ} {k : ℤ} (h : σPrev k = 0) :
    coupledSLInput w wBar σPrev k = projSLGrid wBar k := by
  simp [coupledSLInput_apply, h]

/-- Global interval preservation for `coupledSLInput`. -/
theorem coupledSLInput_mem_Icc {m M : ℝ} {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (k : ℤ) :
    coupledSLInput w wBar σPrev k ∈ Set.Icc m M := by
  rw [coupledSLInput_apply]
  split_ifs
  · exact projSLGrid_mem_Icc_global hwBar k
  · exact hw k

/-- Pre-projected cell-average input for the UB branch: uses `projUBGrid w k` where `σPrev k = 1`
(previously evolved on $G^{SL}$) and `wBar k` otherwise. -/
noncomputable def coupledUBInput (w wBar σPrev : ℤ → ℝ) (k : ℤ) : ℝ :=
  if σPrev k = 1 then projUBGrid w k else wBar k

lemma coupledUBInput_def (w wBar σPrev : ℤ → ℝ) :
    coupledUBInput w wBar σPrev =
      fun k : ℤ ↦ if σPrev k = 1 then projUBGrid w k else wBar k := by rfl

@[simp, grind =] lemma coupledUBInput_apply (w wBar σPrev : ℤ → ℝ) (k : ℤ) :
    coupledUBInput w wBar σPrev k =
      if σPrev k = 1 then projUBGrid w k else wBar k := by rfl

/-- When `σPrev k ≠ 1`, `coupledUBInput` returns `wBar k`. -/
lemma coupledUBInput_eq_self {w wBar σPrev : ℤ → ℝ} {k : ℤ} (h : σPrev k ≠ 1) :
    coupledUBInput w wBar σPrev k = wBar k := by
  simp [coupledUBInput_apply, h]

/-- When `σPrev k = 1`, `coupledUBInput` returns `projUBGrid w k`. -/
lemma coupledUBInput_eq_projUBGrid {w wBar σPrev : ℤ → ℝ} {k : ℤ} (h : σPrev k = 1) :
    coupledUBInput w wBar σPrev k = projUBGrid w k := by
  simp [coupledUBInput_apply, h]

/-- Global interval preservation for `coupledUBInput`. -/
theorem coupledUBInput_mem_Icc {m M : ℝ} {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (k : ℤ) :
    coupledUBInput w wBar σPrev k ∈ Set.Icc m M := by
  rw [coupledUBInput_apply]
  split_ifs
  · exact projUBGrid_mem_Icc_global hw k
  · exact hwBar k

/-- One-step update of the dual-grid UB values $\overline{w}^{n+1}_j$: uses $P^{UB}$ of SL nodes
when both cell endpoints stay in the regular SL region, and `ubAdvectStep` otherwise. -/
noncomputable def coupledWBarNext (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) : ℝ :=
  let σ := regularityIndicator δ dx w
  let uIn := coupledSLInput w wBar σPrev
  let ubIn := coupledUBInput w wBar σPrev
  if σ j = 1 ∧ σ (j + 1) = 1 then
    projUB (slAdvectStep dx dt c uIn j) (slAdvectStep dx dt c uIn (j + 1))
  else
    ubAdvectStep (courantNumber c dt dx) ubIn j

lemma coupledWBarNext_def (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) :
    coupledWBarNext δ dx dt c w wBar σPrev = fun j : ℤ ↦
      let σ := regularityIndicator δ dx w
      let uIn := coupledSLInput w wBar σPrev
      let ubIn := coupledUBInput w wBar σPrev
      if σ j = 1 ∧ σ (j + 1) = 1 then
        projUB (slAdvectStep dx dt c uIn j) (slAdvectStep dx dt c uIn (j + 1))
      else
        ubAdvectStep (courantNumber c dt dx) ubIn j := by rfl

@[simp, grind =] lemma coupledWBarNext_apply (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) :
    coupledWBarNext δ dx dt c w wBar σPrev j =
      if regularityIndicator δ dx w j = 1 ∧ regularityIndicator δ dx w (j + 1) = 1 then
        projUB (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j)
          (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) (j + 1))
      else
        ubAdvectStep (courantNumber c dt dx) (coupledUBInput w wBar σPrev) j := by rfl

/-- One-step update of the nodal coupled solution $w^{n+1}_j$: computes $S_j^{SL}$ when
$\sigma^n_j = 1$, and reconstructs $w^{n+1}_j$ via `projSLGrid` from `coupledWBarNext` when
$\sigma^n_j = 0$. -/
noncomputable def coupledWNext (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) : ℝ :=
  if regularityIndicator δ dx w j = 1 then
    slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j
  else
    projSLGrid (coupledWBarNext δ dx dt c w wBar σPrev) j

lemma coupledWNext_def (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) :
    coupledWNext δ dx dt c w wBar σPrev = fun j : ℤ ↦
      if regularityIndicator δ dx w j = 1 then
        slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j
      else
        projSLGrid (coupledWBarNext δ dx dt c w wBar σPrev) j := by rfl

@[simp, grind =] lemma coupledWNext_apply (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) :
    coupledWNext δ dx dt c w wBar σPrev j =
      if regularityIndicator δ dx w j = 1 then
        slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j
      else
        projSLGrid (coupledWBarNext δ dx dt c w wBar σPrev) j := by rfl

/-- Convex-blending identity matching $w_j^{n+1} = \sigma_j^n S_j^{SL} + (1 - \sigma_j^n) S_j^{UB}$
on `regularityIndicator δ dx w j ∈ {0, 1}`. -/
theorem coupledWNext_eq_convex (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) :
    coupledWNext δ dx dt c w wBar σPrev j =
      regularityIndicator δ dx w j * slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j +
        (1 - regularityIndicator δ dx w j) *
          projSLGrid (coupledWBarNext δ dx dt c w wBar σPrev) j := by
  rw [coupledWNext_apply]
  rcases regularityIndicator_zero_or_one δ dx w j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Multi-step iteration of the coupled SL+UB scheme producing `(w^n, wBar^n, σ^{n-1})`
starting from `(w0, wBar0, regularityIndicator δ dx w0)`. -/
noncomputable def coupledIter (δ dx dt c : ℝ) (w0 wBar0 : ℤ → ℝ) :
    ℕ → (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ)
  | 0 => (w0, wBar0, regularityIndicator δ dx w0)
  | n + 1 =>
    let st := coupledIter δ dx dt c w0 wBar0 n
    (coupledWNext δ dx dt c st.1 st.2.1 st.2.2,
      coupledWBarNext δ dx dt c st.1 st.2.1 st.2.2,
      regularityIndicator δ dx st.1)

@[simp] lemma coupledIter_zero (δ dx dt c : ℝ) (w0 wBar0 : ℤ → ℝ) :
    coupledIter δ dx dt c w0 wBar0 0 = (w0, wBar0, regularityIndicator δ dx w0) := by rfl

@[simp] lemma coupledIter_succ (δ dx dt c : ℝ) (w0 wBar0 : ℤ → ℝ) (n : ℕ) :
    coupledIter δ dx dt c w0 wBar0 (n + 1) =
      let st := coupledIter δ dx dt c w0 wBar0 n
      (coupledWNext δ dx dt c st.1 st.2.1 st.2.2,
        coupledWBarNext δ dx dt c st.1 st.2.1 st.2.2,
        regularityIndicator δ dx st.1) := by rfl

/-- At every positive step `n + 1`, the nodal reconstruction `projSLGrid` on singular nodes ensures
`coupledSLInput` coincides identically with `(coupledIter δ dx dt c w0 wBar0 (n + 1)).1`. -/
theorem coupledSLInput_coupledIter_succ (δ dx dt c : ℝ) (w0 wBar0 : ℤ → ℝ) (n : ℕ) :
    let st := coupledIter δ dx dt c w0 wBar0 (n + 1)
    coupledSLInput st.1 st.2.1 st.2.2 = st.1 := by
  intro st
  funext k
  dsimp only [st]
  rw [coupledIter_succ, coupledSLInput_apply]
  dsimp only
  split_ifs with h0
  · rw [coupledWNext_apply, ite_eq_right_iff.mpr (by rw [h0]; norm_num)]
  · rfl

end CoupledAlgorithm

/-! ### 5. Local Variation, TVD, TVB, $L^\infty$-Stability, and Flux Consistency -/

section PropertyPredicates

/-- Local discrete variation `Var_J(w) = ∑_{k ∈ J} |w_k - w_{k+1}|` over a finite index set. -/
def discreteVar (J : Finset ℤ) (w : ℤ → ℝ) : ℝ :=
  ∑ k ∈ J, |w k - w (k + 1)|

lemma discreteVar_def (J : Finset ℤ) (w : ℤ → ℝ) :
    discreteVar J w = ∑ k ∈ J, |w k - w (k + 1)| := by rfl

@[simp, grind =] lemma discreteVar_apply (J : Finset ℤ) (w : ℤ → ℝ) :
    discreteVar J w = ∑ k ∈ J, |w k - w (k + 1)| := by rfl

/-- Symmetry bridge showing `discreteTotalVariation` (`∑' j, |u_{j+1} - u_j|`) equals
`∑' j, |u_j - u_{j+1}|`. -/
theorem discreteTotalVariation_eq_tsum_sub_succ (u : ℤ → ℝ) :
    discreteTotalVariation u = ∑' j : ℤ, |u j - u (j + 1)| := by
  rw [discreteTotalVariation_def]
  exact tsum_congr fun j ↦ abs_sub_comm (u (j + 1)) (u j)

/-- Discrete total variation diminishing (TVD) predicate for a discrete time trajectory `u`. -/
def IsTVDSequence (u : ℕ → ℤ → ℝ) : Prop :=
  ∀ n : ℕ, HasBoundedDiscreteTV (u n) ∧
    discreteTotalVariation (u (n + 1)) ≤ discreteTotalVariation (u n)

lemma isTVDSequence_def (u : ℕ → ℤ → ℝ) :
    IsTVDSequence u = (∀ n : ℕ, HasBoundedDiscreteTV (u n) ∧
      discreteTotalVariation (u (n + 1)) ≤ discreteTotalVariation (u n)) := by rfl

@[simp, grind =] lemma isTVDSequence_iff (u : ℕ → ℤ → ℝ) :
    IsTVDSequence u ↔ ∀ n : ℕ, HasBoundedDiscreteTV (u n) ∧
      discreteTotalVariation (u (n + 1)) ≤ discreteTotalVariation (u n) := by exact Iff.rfl

/-- Discrete total variation bounded (TVB) predicate on `[0, T]` with time step `dt` and uniform
bound `C`. -/
def IsTVBOnHorizon (u : ℕ → ℤ → ℝ) (dt T C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) * dt ≤ T →
    HasBoundedDiscreteTV (u n) ∧ discreteTotalVariation (u n) ≤ C

lemma isTVBOnHorizon_def (u : ℕ → ℤ → ℝ) (dt T C : ℝ) :
    IsTVBOnHorizon u dt T C = (0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) * dt ≤ T →
      HasBoundedDiscreteTV (u n) ∧ discreteTotalVariation (u n) ≤ C) := by rfl

@[simp, grind =] lemma isTVBOnHorizon_iff (u : ℕ → ℤ → ℝ) (dt T C : ℝ) :
    IsTVBOnHorizon u dt T C ↔ 0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) * dt ≤ T →
      HasBoundedDiscreteTV (u n) ∧ discreteTotalVariation (u n) ≤ C := by exact Iff.rfl

/-- Scheme-level Total Variation Bounded (TVB) predicate on `[0, T]` across time steps
`dt ∈ (0, dt₀)`: there exist `C > 0` and `dt₀ > 0` independent of `dt` such that every iterate
`U dt n` with `n * dt ≤ T` has bounded discrete total variation `≤ C`. -/
def IsTVBScheme (U : ℝ → ℕ → ℤ → ℝ) (T : ℝ) : Prop :=
  ∃ C > 0, ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo 0 dt₀, IsTVBOnHorizon (U dt) dt T C

lemma isTVBScheme_def (U : ℝ → ℕ → ℤ → ℝ) (T : ℝ) :
    IsTVBScheme U T =
      (∃ C > 0, ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo 0 dt₀, IsTVBOnHorizon (U dt) dt T C) := by rfl

@[simp, grind =] lemma isTVBScheme_iff (U : ℝ → ℕ → ℤ → ℝ) (T : ℝ) :
    IsTVBScheme U T ↔
      ∃ C > 0, ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo 0 dt₀, IsTVBOnHorizon (U dt) dt T C := by exact Iff.rfl

/-- Local $L^\infty$-stability predicate for a one-step transition `u ↦ uNext` at Courant number
`ν`: `uNext j` lies between `u j` and the upwind neighbor. -/
def IsLocalLInfStableStep (ν : ℝ) (u uNext : ℤ → ℝ) : Prop :=
  ∀ j : ℤ,
    if 0 ≤ ν then uNext j ∈ Set.Icc (min (u j) (u (j - 1))) (max (u j) (u (j - 1)))
    else uNext j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1)))

lemma isLocalLInfStableStep_def (ν : ℝ) (u uNext : ℤ → ℝ) :
    IsLocalLInfStableStep ν u uNext = (∀ j : ℤ,
      if 0 ≤ ν then uNext j ∈ Set.Icc (min (u j) (u (j - 1))) (max (u j) (u (j - 1)))
      else uNext j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1)))) := by rfl

@[simp, grind =] lemma isLocalLInfStableStep_iff (ν : ℝ) (u uNext : ℤ → ℝ) :
    IsLocalLInfStableStep ν u uNext ↔ ∀ j : ℤ,
      if 0 ≤ ν then uNext j ∈ Set.Icc (min (u j) (u (j - 1))) (max (u j) (u (j - 1)))
      else uNext j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1))) := by exact Iff.rfl

/-- Repaired flux-interval consistency predicate for the Ultra-Bee scheme: for `ν ≥ 0`,
`u^{L}_{j+1/2} ∈ [min(uBar_j, uBar_{j+1}), max(uBar_j, uBar_{j+1})]`, and for `ν < 0`,
`u^{R}_{j-1/2} ∈ [min(uBar_{j-1}, uBar_j), max(uBar_{j-1}, uBar_j)]`. -/
def IsUBFluxConsistent (ν : ℝ) (uBar : ℤ → ℝ) : Prop :=
  if 0 ≤ ν then
    ∀ j : ℤ,
      ubFluxPos ν uBar j ∈ Set.Icc (min (uBar j) (uBar (j + 1))) (max (uBar j) (uBar (j + 1)))
  else
    ∀ j : ℤ,
      ubFluxNeg ν uBar j ∈ Set.Icc (min (uBar (j - 1)) (uBar j)) (max (uBar (j - 1)) (uBar j))

lemma isUBFluxConsistent_def (ν : ℝ) (uBar : ℤ → ℝ) :
    IsUBFluxConsistent ν uBar = (if 0 ≤ ν then
      ∀ j : ℤ,
        ubFluxPos ν uBar j ∈ Set.Icc (min (uBar j) (uBar (j + 1))) (max (uBar j) (uBar (j + 1)))
    else
      ∀ j : ℤ, ubFluxNeg ν uBar j ∈
        Set.Icc (min (uBar (j - 1)) (uBar j)) (max (uBar (j - 1)) (uBar j))) := by rfl

@[simp, grind =] lemma isUBFluxConsistent_iff (ν : ℝ) (uBar : ℤ → ℝ) :
    IsUBFluxConsistent ν uBar ↔ if 0 ≤ ν then
      ∀ j : ℤ,
        ubFluxPos ν uBar j ∈ Set.Icc (min (uBar j) (uBar (j + 1))) (max (uBar j) (uBar (j + 1)))
    else
      ∀ j : ℤ, ubFluxNeg ν uBar j ∈
        Set.Icc (min (uBar (j - 1)) (uBar j)) (max (uBar (j - 1)) (uBar j)) := by exact Iff.rfl

end PropertyPredicates

end Papers.arxiv_2310_07878
