module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Finite element interpolated neural networks for solving forward and inverse problems",
   arXiv:2306.06304, https://arxiv.org/abs/2306.06304v2, DOI:
   https://doi.org/10.1016/j.cma.2023.116505. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin
public import Papers.arxiv_2306_06304.Defs

/-!
# Finite Element Space Emulation by ReLU Networks and Optimal FEINN Convergence

Finite element emulation theory, global loss minimization, and quasi-optimal finite element
convergence rate inheritance for finite element interpolated neural networks (FEINNs) following
Badia, Li, and Martín (`arXiv:2306.06304v2`):

1. **One-dimensional ReLU hat and multidimensional localized box bumps**: unit-interval hat
   `NeuralNetwork.reluHatUnit`, scaled and translated hat `NeuralNetwork.reluHatBox`,
   `d`-dimensional localized ReLU nodal bump `NeuralNetwork.reluNodeBump` with exact support and
   topological support enclosures, and pairwise-isolating box radius selection
   `NeuralNetwork.exists_isolating_box_radii` for arbitrary injective nodal configurations in
   `ℝ^d`.
2. **Exact ReLU emulation of arbitrary nodal Lagrangian finite element spaces**: canonical
   three-hidden-layer architecture `FiniteElement.feinnEmulationChain` of widths
   `(3 * d * N, d * N, N)` realizing every `u_h ∈ S.space` under nodal interpolation
   (`FiniteElement.exists_params_interp_eq_fe` and `FiniteElement.exists_ann_interp_eq_fe`),
   depth-compressed two-hidden-layer architecture `FiniteElement.feinnCompressedChain` of widths
   `(3 * d * N, N)` (`FiniteElement.exists_params_interp_eq_fe_compressed`), and structured
   tensor-product grid architecture `FiniteElement.feinnStructuredChain` of widths
   `(3 * d * n, d * n, n ^ d)` (`FiniteElement.exists_params_structuredGrid_eval_eq`).
3. **Global minimizers of the forward FEINN loss and optimal FEM error bounds**: existence of
   zero-loss global minimizers interpolating the discrete weak solution
   (`FiniteElement.exists_globalMin_feinnParamLoss_interp_eq` and
   `FiniteElement.exists_globalMin_feinnParamLoss_of_existsUnique`), converse uniqueness forcing
   every global minimizer under a positive-definite residual norm to interpolate the unique
   discrete weak solution (`FiniteElement.interp_eq_of_isMinOn_feinnParamLoss`), identification
   with the Galerkin and Petrov–Galerkin projectors on Hilbert spaces, and optimal Céa and
   Babuška–Aziz full-state error estimates (`FiniteElement.norm_sub_feinnFullState_le_cea` and
   `FiniteElement.norm_sub_feinnFullState_le_babuskaAziz`), including perturbed Dirichlet liftings.

## Main declarations

* `NeuralNetwork.reluHatUnit`, `NeuralNetwork.support_reluHatUnit`,
  `NeuralNetwork.tsupport_reluHatUnit_subset_Icc`, `NeuralNetwork.reluHatBox`,
  `NeuralNetwork.reluNodeBump`, `NeuralNetwork.tsupport_reluNodeBump_subset_closedBox`,
  `NeuralNetwork.exists_isolating_box_radii`
* `FiniteElement.feinnEmulationChain`, `FiniteElement.exists_params_interp_eq_fe`,
  `FiniteElement.exists_ann_interp_eq_fe`, `FiniteElement.exists_params_interp_planarP1_shape`
* `FiniteElement.feinnCompressedChain`, `FiniteElement.exists_params_interp_eq_fe_compressed`
* `FiniteElement.feinnStructuredChain`, `FiniteElement.exists_params_structuredGrid_eval_eq`
* `FiniteElement.exists_globalMin_feinnParamLoss_interp_eq`,
  `FiniteElement.exists_globalMin_feinnParamLoss_of_existsUnique`,
  `FiniteElement.interp_eq_of_isMinOn_feinnParamLoss`,
  `FiniteElement.isMinOn_feinnParamLoss_iff_interp_eq`
* `FiniteElement.interp_eq_galerkinProjector_of_isMinOn_feinnParamLoss`,
  `FiniteElement.interp_eq_petrovGalerkinProjector_of_isMinOn_feinnParamLoss`
* `FiniteElement.norm_sub_feinnFullState_le_cea`,
  `FiniteElement.norm_sub_feinnFullState_le_cea_sqrt`,
  `FiniteElement.norm_sub_feinnFullState_le_cea_perturbed`,
  `FiniteElement.norm_sub_feinnFullState_le_babuskaAziz_perturbed`,
  `FiniteElement.norm_sub_feinnFullState_le_babuskaAziz`

All declarations below live inside `namespace Papers.arxiv_2306_06304`.

## Source correspondence

* `method-forward.tex`:
  * `\label{sec:num-an}`, `\label{prop:emulation}`:
    `NeuralNetwork.reluHatUnit`, `NeuralNetwork.reluHatBox`, `NeuralNetwork.reluNodeBump`,
    `NeuralNetwork.exists_isolating_box_radii`, `FiniteElement.feinnEmulationChain`,
    `FiniteElement.exists_params_interp_eq_fe`, `FiniteElement.exists_ann_interp_eq_fe`,
    `FiniteElement.feinnCompressedChain`, `FiniteElement.exists_params_interp_eq_fe_compressed`,
    `FiniteElement.feinnStructuredChain`, `FiniteElement.exists_params_structuredGrid_eval_eq`
  * `\label{prop:error-est}`:
    `FiniteElement.exists_globalMin_feinnParamLoss_interp_eq`,
    `FiniteElement.exists_globalMin_feinnParamLoss_of_existsUnique`,
    `FiniteElement.interp_eq_of_isMinOn_feinnParamLoss`,
    `FiniteElement.isMinOn_feinnParamLoss_iff_interp_eq`,
    `FiniteElement.norm_sub_feinnFullState_le_cea`,
    `FiniteElement.norm_sub_feinnFullState_le_cea_sqrt`,
    `FiniteElement.norm_sub_feinnFullState_le_cea_perturbed`,
    `FiniteElement.norm_sub_feinnFullState_le_babuskaAziz_perturbed`,
    `FiniteElement.norm_sub_feinnFullState_le_babuskaAziz`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06304

/-! ### 1. One-Dimensional ReLU Hat and Multidimensional Localized Box Bumps -/

namespace NeuralNetwork

open _root_.NeuralNetwork

section HatAndBoxBump

/-- One-dimensional piecewise-linear ReLU hat function
`relu (2 * x) - relu (4 * x - 2) + relu (2 * x - 2)` supported in `[0, 1]` and attaining `1` at
`x = 1 / 2`. -/
def reluHatUnit (x : ℝ) : ℝ :=
  relu (2 * x) - relu (4 * x - 2) + relu (2 * x - 2)

theorem reluHatUnit_def (x : ℝ) :
    reluHatUnit x = relu (2 * x) - relu (4 * x - 2) + relu (2 * x - 2) := rfl

/-- `reluHatUnit` vanishes identically on `(-∞, 0]`. -/
theorem reluHatUnit_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : reluHatUnit x = 0 := by
  rw [reluHatUnit_def, relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]
  ring

/-- On `[0, 1 / 2]`, `reluHatUnit x` equals the rising linear ramp `2 * x`. -/
theorem reluHatUnit_eq_two_mul {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    reluHatUnit x = 2 * x := by
  rw [reluHatUnit_def, relu_eq_self_of_nonneg (by linarith),
    relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]
  ring

/-- On `[1 / 2, 1]`, `reluHatUnit x` equals the falling linear ramp `2 - 2 * x`. -/
theorem reluHatUnit_eq_two_sub_two_mul {x : ℝ} (hx₀ : 1 / 2 ≤ x) (hx₁ : x ≤ 1) :
    reluHatUnit x = 2 - 2 * x := by
  rw [reluHatUnit_def, relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith)]
  ring

/-- `reluHatUnit` vanishes identically on `[1, ∞)`. -/
theorem reluHatUnit_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : reluHatUnit x = 0 := by
  rw [reluHatUnit_def, relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith)]
  ring

@[simp, grind =]
theorem reluHatUnit_zero : reluHatUnit 0 = 0 := reluHatUnit_eq_zero_of_le_zero le_rfl

@[simp, grind =]
theorem reluHatUnit_one : reluHatUnit 1 = 0 := reluHatUnit_eq_zero_of_one_le le_rfl

/-- Peak value `reluHatUnit (1 / 2) = 1` at the midpoint of `[0, 1]`. -/
@[grind =]
theorem reluHatUnit_half : reluHatUnit (1 / 2) = 1 := by
  rw [reluHatUnit_eq_two_mul (by norm_num) le_rfl]; norm_num

@[simp, grind =]
theorem reluHatUnit_inv_two : reluHatUnit 2⁻¹ = 1 := by
  simpa [one_div] using reluHatUnit_half

/-- Continuity of `reluHatUnit` on `ℝ`. -/
theorem continuous_reluHatUnit : Continuous reluHatUnit := by
  have h := continuous_relu
  change Continuous fun x : ℝ ↦ relu (2 * x) - relu (4 * x - 2) + relu (2 * x - 2)
  fun_prop

/-- Pointwise nonnegativity `0 ≤ reluHatUnit x` for all `x : ℝ`. -/
theorem reluHatUnit_nonneg (x : ℝ) : 0 ≤ reluHatUnit x := by
  rcases le_total x 0 with hx0 | hx0
  · rw [reluHatUnit_eq_zero_of_le_zero hx0]
  · rcases le_total x (1 / 2) with hxh | hxh
    · rw [reluHatUnit_eq_two_mul hx0 hxh]; linarith
    · rcases le_total x 1 with hx1 | hx1
      · rw [reluHatUnit_eq_two_sub_two_mul hxh hx1]; linarith
      · rw [reluHatUnit_eq_zero_of_one_le hx1]

/-- Pointwise upper bound `reluHatUnit x ≤ 1` for all `x : ℝ`. -/
theorem reluHatUnit_le_one (x : ℝ) : reluHatUnit x ≤ 1 := by
  rcases le_total x 0 with hx0 | hx0
  · rw [reluHatUnit_eq_zero_of_le_zero hx0]; exact zero_le_one
  · rcases le_total x (1 / 2) with hxh | hxh
    · rw [reluHatUnit_eq_two_mul hx0 hxh]; linarith
    · rcases le_total x 1 with hx1 | hx1
      · rw [reluHatUnit_eq_two_sub_two_mul hxh hx1]; linarith
      · rw [reluHatUnit_eq_zero_of_one_le hx1]; exact zero_le_one

/-- `reluHatUnit x` is strictly positive if and only if `0 < x < 1`. -/
theorem reluHatUnit_pos_iff {x : ℝ} : 0 < reluHatUnit x ↔ x ∈ Set.Ioo 0 1 := by
  constructor
  · intro hpos
    refine ⟨?_, ?_⟩
    · by_contra hx; linarith [reluHatUnit_eq_zero_of_le_zero (not_lt.mp hx)]
    · by_contra hx; linarith [reluHatUnit_eq_zero_of_one_le (not_lt.mp hx)]
  · rintro ⟨hx0, hx1⟩
    rcases le_total x (1 / 2) with hxh | hxh
    · rw [reluHatUnit_eq_two_mul hx0.le hxh]; linarith
    · rw [reluHatUnit_eq_two_sub_two_mul hxh hx1.le]; linarith

/-- The open support of `reluHatUnit` equals the open unit interval `(0, 1)`. -/
@[simp]
theorem support_reluHatUnit : Function.support reluHatUnit = Set.Ioo 0 1 := by
  ext x
  rw [Function.mem_support, ← reluHatUnit_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (reluHatUnit_nonneg x) h.symm, ne_of_gt⟩

/-- The topological support `tsupport reluHatUnit` equals the closed unit interval `[0, 1]`. -/
@[simp]
theorem tsupport_reluHatUnit : tsupport reluHatUnit = Set.Icc 0 1 := by
  rw [tsupport, support_reluHatUnit, closure_Ioo (zero_ne_one' ℝ)]

/-- The topological support of `reluHatUnit` is contained in `[0, 1]`. -/
theorem tsupport_reluHatUnit_subset_Icc : tsupport reluHatUnit ⊆ Set.Icc 0 1 := by
  rw [tsupport_reluHatUnit]

/-- Scaled and translated one-dimensional ReLU hat function centered at `c` with box half-width
`r`, defined by `reluHatUnit ((x - (c - r)) / (2 * r))`. -/
def reluHatBox (c r x : ℝ) : ℝ :=
  reluHatUnit ((x - (c - r)) / (2 * r))

theorem reluHatBox_def (c r x : ℝ) :
    reluHatBox c r x = reluHatUnit ((x - (c - r)) / (2 * r)) := rfl

/-- Continuity of `x ↦ reluHatBox c r x` on `ℝ`. -/
theorem continuous_reluHatBox (c r : ℝ) : Continuous (reluHatBox c r) :=
  continuous_reluHatUnit.comp ((continuous_id.sub continuous_const).div_const (2 * r))

/-- At the box center `x = c`, `reluHatBox c r c = 1` whenever `0 < r`. -/
@[simp, grind =]
theorem reluHatBox_self (c : ℝ) {r : ℝ} (hr : 0 < r) : reluHatBox c r c = 1 := by
  rw [reluHatBox_def]
  have hhalf : (c - (c - r)) / (2 * r) = 1 / 2 := by
    have hr0 : r ≠ 0 := hr.ne'; field_simp; ring
  rw [hhalf, reluHatUnit_half]

/-- Pointwise nonnegativity `0 ≤ reluHatBox c r x`. -/
theorem reluHatBox_nonneg (c r x : ℝ) : 0 ≤ reluHatBox c r x := reluHatUnit_nonneg _

/-- Pointwise upper bound `reluHatBox c r x ≤ 1`. -/
theorem reluHatBox_le_one (c r x : ℝ) : reluHatBox c r x ≤ 1 := reluHatUnit_le_one _

/-- Outside the open interval `(c - r, c + r)`, `reluHatBox c r x` vanishes for `0 < r`. -/
theorem reluHatBox_eq_zero_of_le_abs {c r x : ℝ} (hr : 0 < r) (hx : r ≤ |x - c|) :
    reluHatBox c r x = 0 := by
  rw [reluHatBox_def]
  have h2r : 0 < 2 * r := by positivity
  rcases le_abs.mp hx with hpos | hneg
  · exact reluHatUnit_eq_zero_of_one_le ((one_le_div h2r).mpr (by linarith))
  · exact reluHatUnit_eq_zero_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) h2r.le)

/-- Explicit three-neuron ReLU decomposition of `reluHatBox c r x` for `0 < r`. -/
theorem reluHatBox_eq_relu_sum {c r x : ℝ} (hr : 0 < r) :
    reluHatBox c r x =
      relu (r⁻¹ * x + (1 - r⁻¹ * c)) -
        relu ((2 * r⁻¹) * x + -(2 * r⁻¹ * c)) +
        relu (r⁻¹ * x + (-1 - r⁻¹ * c)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : 2 * ((x - (c - r)) / (2 * r)) = r⁻¹ * x + (1 - r⁻¹ * c) := by field_simp; ring
  have h2 : 4 * ((x - (c - r)) / (2 * r)) - 2 = (2 * r⁻¹) * x + -(2 * r⁻¹ * c) := by
    field_simp; ring
  have h3 : 2 * ((x - (c - r)) / (2 * r)) - 2 = r⁻¹ * x + (-1 - r⁻¹ * c) := by field_simp; ring
  rw [reluHatBox_def, reluHatUnit_def, h3, h2, h1]

private lemma sum_le_sub_one_of_eq_zero {d : ℕ} {f : Fin d → ℝ} (hle : ∀ k, f k ≤ 1)
    {k₀ : Fin d} (hk₀ : f k₀ = 0) : (∑ k : Fin d, f k) ≤ (d : ℝ) - 1 := by
  have hbound : ∀ k : Fin d, f k ≤ if k = k₀ then (0 : ℝ) else 1 := by
    intro k; split_ifs with hk
    · subst hk; exact hk₀.le
    · exact hle k
  calc
    (∑ k : Fin d, f k) ≤ ∑ k : Fin d, (if k = k₀ then (0 : ℝ) else 1) :=
      Finset.sum_le_sum fun k _ ↦ hbound k
    _ = (∑ _ : Fin d, (1 : ℝ)) - ∑ k : Fin d, (if k = k₀ then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
    _ = (d : ℝ) - 1 := by simp

/-- Multidimensional localized ReLU bump function
`relu ((∑ k : Fin d, reluHatBox (center k) r (x k)) - (d : ℝ) + 1)` centered at `center ∈ ℝ^d`
with coordinatewise box half-width `r`. -/
def reluNodeBump {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  relu ((∑ k : Fin d, reluHatBox (center k) r (x k)) - (d : ℝ) + 1)

theorem reluNodeBump_def {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reluNodeBump center r x =
      relu ((∑ k : Fin d, reluHatBox (center k) r (x k)) - (d : ℝ) + 1) := rfl

/-- Continuity of `reluNodeBump center r` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_reluNodeBump {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (reluNodeBump center r) := by
  have hrel := continuous_relu
  have hbox : ∀ k : Fin d, Continuous (reluHatBox (center k) r) :=
    fun k ↦ continuous_reluHatBox (center k) r
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
    relu ((∑ k : Fin d, reluHatBox (center k) r (x.ofLp k)) - (d : ℝ) + 1)
  fun_prop

/-- At its center `x = center`, `reluNodeBump center r center = 1` for every dimension `d : ℕ`
(including `d = 0`) and every `0 < r`. -/
@[simp, grind =]
theorem reluNodeBump_self {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    reluNodeBump center r center = 1 := by
  rw [reluNodeBump_def]
  have hsum : (∑ k : Fin d, reluHatBox (center k) r (center k)) = (d : ℝ) := by
    simp [reluHatBox_self _ hr]
  rw [hsum, sub_self, zero_add]
  exact relu_eq_self_of_nonneg zero_le_one

/-- Pointwise nonnegativity `0 ≤ reluNodeBump center r x`. -/
theorem reluNodeBump_nonneg {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ reluNodeBump center r x :=
  relu_nonneg _

/-- Pointwise upper bound `reluNodeBump center r x ≤ 1`. -/
theorem reluNodeBump_le_one {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : reluNodeBump center r x ≤ 1 := by
  rw [reluNodeBump_def, relu_def]
  have hsum : (∑ k : Fin d, reluHatBox (center k) r (x k)) ≤ (d : ℝ) := by
    calc
      (∑ k : Fin d, reluHatBox (center k) r (x k)) ≤ ∑ _ : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ reluHatBox_le_one (center k) r (x k)
      _ = (d : ℝ) := by simp
  exact max_le (by linarith) zero_le_one

/-- If `r ≤ |x k - center k|` along at least one coordinate `k : Fin d` (`0 < r`), then
`reluNodeBump center r x = 0`. -/
theorem reluNodeBump_eq_zero_of_exists_coord_ge {d : ℕ} {center : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hr : 0 < r)
    (hx : ∃ k : Fin d, r ≤ |x k - center k|) :
    reluNodeBump center r x = 0 := by
  rcases hx with ⟨k₀, hk₀⟩
  rw [reluNodeBump_def]
  apply relu_eq_zero_of_nonpos
  have hsum := sum_le_sub_one_of_eq_zero (fun k ↦ reluHatBox_le_one (center k) r (x k))
    (reluHatBox_eq_zero_of_le_abs hr hk₀)
  linarith

/-- The topological support of `reluNodeBump center r` (`0 < r`) is contained in the closed `ℓ^∞`
box `{x | ∀ k, |x k - center k| ≤ r}`. -/
theorem tsupport_reluNodeBump_subset_closedBox {d : ℕ} (center : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    tsupport (reluNodeBump center r) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - center k| ≤ r} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - center k| ≤ r} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - center k| ≤ r} =
        ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x k - center k| ≤ r} := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    exact continuous_abs.comp
      (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const)
  refine closure_minimal ?_ hclosed
  intro x hx k
  rw [Function.mem_support] at hx
  by_contra hlt
  exact hx (reluNodeBump_eq_zero_of_exists_coord_ge hr ⟨k, (not_le.mp hlt).le⟩)

/-- For any injective family of nodes `node : Fin N → ℝ^d`, there exist strictly positive box
half-widths `r : Fin N → ℝ` isolating every node so that `reluNodeBump (node j) (r j)` evaluates
to `1` at `node j` and `0` at `node m` for all `m ≠ j`. -/
theorem exists_isolating_box_radii {d N : ℕ} {node : Fin N → EuclideanSpace ℝ (Fin d)}
    (hnode : Function.Injective node) :
    ∃ r : Fin N → ℝ, (∀ j : Fin N, 0 < r j) ∧
      (∀ j : Fin N, reluNodeBump (node j) (r j) (node j) = 1) ∧
      ∀ j m : Fin N, j ≠ m → reluNodeBump (node j) (r j) (node m) = 0 := by
  classical
  have hcoord : ∀ {j m : Fin N}, j ≠ m → ∃ k : Fin d, node m k ≠ node j k := by
    intro j m hjm
    by_contra hall; push Not at hall
    exact hnode.ne hjm.symm (PiLp.ext hall)
  let sep (j m : Fin N) : ℝ :=
    if hjm : j ≠ m then |node m (hcoord hjm).choose - node j (hcoord hjm).choose| else 1
  have hsep_pos : ∀ j m : Fin N, 0 < sep j m := by
    intro j m; simp only [sep]; split_ifs with hjm
    · exact abs_pos.mpr (sub_ne_zero.mpr (hcoord hjm).choose_spec)
    · exact zero_lt_one
  let S (j : Fin N) : Finset ℝ := insert 1 (Finset.univ.image (sep j))
  let r : Fin N → ℝ := fun j ↦ (S j).inf' (Finset.insert_nonempty 1 _) id
  have hr_pos : ∀ j : Fin N, 0 < r j := by
    intro j
    rw [Finset.lt_inf'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨m, -, rfl⟩
      exact hsep_pos j m
  refine ⟨r, hr_pos, fun j ↦ reluNodeBump_self (node j) (hr_pos j), ?_⟩
  intro j m hjm
  have hr_le : r j ≤ |node m (hcoord hjm).choose - node j (hcoord hjm).choose| := by
    have hmem : sep j m ∈ S j :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    have hinf : r j ≤ sep j m := Finset.inf'_le id hmem
    simpa only [sep, dite_eq_left hjm] using hinf
  exact reluNodeBump_eq_zero_of_exists_coord_ge (hr_pos j) ⟨(hcoord hjm).choose, hr_le⟩

end HatAndBoxBump

end NeuralNetwork

/-! ### 2. Exact Emulation of Nodal Finite Element Spaces and Structured Grids -/

namespace FiniteElement

open _root_.NeuralNetwork NeuralNetwork

section EmulationArchitectures

/-- Canonical three-hidden-layer FEINN architecture template `ANNChain d 1` with hidden-layer
widths `(3 * d * N, d * N, N)` (`dims = [d, 3 * d * N, d * N, N, 1]`, `length = 4`). -/
def feinnEmulationChain (d N : ℕ) : ANNChain d 1 :=
  ANNChain.cons (⟨0, 0⟩ : AffineLayer d (3 * d * N))
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer (3 * d * N) (d * N))
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer (d * N) N)
        (ANNChain.single (⟨0, 0⟩ : AffineLayer N 1))))

theorem feinnEmulationChain_def (d N : ℕ) :
    feinnEmulationChain d N =
      ANNChain.cons (⟨0, 0⟩ : AffineLayer d (3 * d * N))
        (ANNChain.cons (⟨0, 0⟩ : AffineLayer (3 * d * N) (d * N))
          (ANNChain.cons (⟨0, 0⟩ : AffineLayer (d * N) N)
            (ANNChain.single (⟨0, 0⟩ : AffineLayer N 1)))) := rfl

@[simp, grind =]
theorem length_feinnEmulationChain (d N : ℕ) : (feinnEmulationChain d N).length = 4 := rfl

@[simp, grind =]
theorem hiddenLength_feinnEmulationChain (d N : ℕ) :
    (feinnEmulationChain d N).hiddenLength = 3 := rfl

@[simp, grind =]
theorem hiddenDim_feinnEmulationChain (d N : ℕ) :
    (feinnEmulationChain d N).hiddenDim = [3 * d * N, d * N, N] := rfl

@[simp, grind =]
theorem dims_feinnEmulationChain (d N : ℕ) :
    (feinnEmulationChain d N).dims = [d, 3 * d * N, d * N, N, 1] := rfl

/-- `feinnEmulationChain d N` has strictly positive layer dimensions whenever `0 < d` and
`0 < N`. -/
theorem hasPosDims_feinnEmulationChain {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    (feinnEmulationChain d N).HasPosDims := by
  rw [ANNChain.hasPosDims_def, dims_feinnEmulationChain]
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> positivity

private def rampEquiv (d N : ℕ) : (Fin 3 × Fin d) × Fin N ≃ Fin (3 * d * N) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin N))).trans finProdFinEquiv

private def rampSlope (r : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => r⁻¹
  | ⟨1, _⟩ => 2 * r⁻¹
  | ⟨2, _⟩ => r⁻¹

private def rampIntercept (c r : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 - r⁻¹ * c
  | ⟨1, _⟩ => -(2 * r⁻¹ * c)
  | ⟨2, _⟩ => -1 - r⁻¹ * c

private def rampCombine : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1

private def bumpLayer₁ {d N : ℕ} (center : Fin N → Fin d → ℝ) (r : Fin d → Fin N → ℝ) :
    AffineLayer d (3 * d * N) where
  weight p m :=
    let skj := (rampEquiv d N).symm p
    if m = skj.1.2 then rampSlope (r skj.1.2 skj.2) skj.1.1 else 0
  bias p :=
    let skj := (rampEquiv d N).symm p
    rampIntercept (center skj.2 skj.1.2) (r skj.1.2 skj.2) skj.1.1

private def bumpLayer₂ (d N : ℕ) : AffineLayer (3 * d * N) (d * N) where
  weight q p :=
    let kj := finProdFinEquiv.symm q
    let skj := (rampEquiv d N).symm p
    if skj.1.2 = kj.1 ∧ skj.2 = kj.2 then rampCombine skj.1.1 else 0
  bias := 0

private def bumpLayer₃ (d N : ℕ) : AffineLayer (d * N) N where
  weight j q :=
    let kj := finProdFinEquiv.symm q
    if kj.2 = j then 1 else 0
  bias _ := -(d : ℝ) + 1

private def bumpLayer₄ {N : ℕ} (c : Fin N → ℝ) : AffineLayer N 1 where
  weight _ j := c j
  bias := 0

private lemma eval_bumpLayer₁ {d N : ℕ} (center : Fin N → Fin d → ℝ)
    (r : Fin d → Fin N → ℝ) (x : Fin d → ℝ) (s : Fin 3) (k : Fin d) (j : Fin N) :
    (bumpLayer₁ center r).eval x (rampEquiv d N ((s, k), j)) =
      rampSlope (r k j) s * x k + rampIntercept (center j k) (r k j) s := by
  simp [bumpLayer₁, Matrix.mulVec, dotProduct]

private lemma eval_bumpLayer₂_multidimAct_relu {d N : ℕ} (center : Fin N → Fin d → ℝ)
    (r : Fin d → Fin N → ℝ) (hr : ∀ k j, 0 < r k j) (x : Fin d → ℝ)
    (k : Fin d) (j : Fin N) :
    (bumpLayer₂ d N).eval (multidimAct relu ((bumpLayer₁ center r).eval x))
        (finProdFinEquiv (k, j)) =
      reluHatBox (center j k) (r k j) (x k) := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (rampEquiv d N),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [bumpLayer₂, Pi.zero_apply, add_zero, Equiv.symm_apply_apply, multidimAct_apply,
    eval_bumpLayer₁]
  have hsum :
      (∑ s : Fin 3, ∑ k' : Fin d, ∑ j' : Fin N,
        (if k' = k ∧ j' = j then rampCombine s else 0) *
          relu (rampSlope (r k' j') s * x k' + rampIntercept (center j' k') (r k' j') s)) =
      ∑ s : Fin 3, rampCombine s *
        relu (rampSlope (r k j) s * x k + rampIntercept (center j k) (r k j) s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [ite_and, ite_mul, zero_mul]
  rw [hsum, Fin.sum_univ_three, reluHatBox_eq_relu_sum (hr k j)]
  simp only [rampCombine, rampSlope, rampIntercept]
  ring

private lemma multidimAct_relu_bumpLayer₂ {d N : ℕ} (center : Fin N → Fin d → ℝ)
    (r : Fin d → Fin N → ℝ) (hr : ∀ k j, 0 < r k j) (x : Fin d → ℝ) :
    multidimAct relu
        ((bumpLayer₂ d N).eval (multidimAct relu ((bumpLayer₁ center r).eval x))) =
      (bumpLayer₂ d N).eval (multidimAct relu ((bumpLayer₁ center r).eval x)) := by
  ext q
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [multidimAct_apply, eval_bumpLayer₂_multidimAct_relu center r hr x k j]
  exact relu_eq_self_of_nonneg (reluHatBox_nonneg _ _ _)

private lemma eval_bumpLayer₃_hat {d N : ℕ} (center : Fin N → Fin d → ℝ)
    (r : Fin d → Fin N → ℝ) (hr : ∀ k j, 0 < r k j) (x : Fin d → ℝ) (j : Fin N) :
    (bumpLayer₃ d N).eval
        ((bumpLayer₂ d N).eval (multidimAct relu ((bumpLayer₁ center r).eval x))) j =
      (∑ k : Fin d, reluHatBox (center j k) (r k j) (x k)) - (d : ℝ) + 1 := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type]
  simp only [bumpLayer₃, Equiv.symm_apply_apply, eval_bumpLayer₂_multidimAct_relu center r hr x,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private def explicitEmulationChain {d N : ℕ} (center : Fin N → EuclideanSpace ℝ (Fin d))
    (r : Fin N → ℝ) (c : Fin N → ℝ) : ANNChain d 1 :=
  ANNChain.cons (bumpLayer₁ (fun j k ↦ center j k) (fun _ j ↦ r j))
    (ANNChain.cons (bumpLayer₂ d N)
      (ANNChain.cons (bumpLayer₃ d N)
        (ANNChain.single (bumpLayer₄ c))))

private lemma realize_explicitEmulationChain {d N : ℕ}
    (center : Fin N → EuclideanSpace ℝ (Fin d)) {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (explicitEmulationChain center r c).realize relu x.ofLp 0 =
      ∑ j : Fin N, c j * reluNodeBump (center j) (r j) x := by
  have hr' : ∀ (_ : Fin d) (j : Fin N), 0 < r j := fun _ j ↦ hr j
  simp only [explicitEmulationChain, ANNChain.realize_cons, ANNChain.realize_single,
    multidimAct_relu_bumpLayer₂ _ _ hr']
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  simp only [bumpLayer₄, Pi.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multidimAct_apply, eval_bumpLayer₃_hat (fun j k ↦ center j k) (fun _ j ↦ r j) hr' x.ofLp j]
  rfl

private lemma sum_mul_bump_eq_at_node {d N : ℕ} {node : Fin N → EuclideanSpace ℝ (Fin d)}
    {r : Fin N → ℝ} (hr_self : ∀ j, reluNodeBump (node j) (r j) (node j) = 1)
    (hr_ne : ∀ j m, j ≠ m → reluNodeBump (node j) (r j) (node m) = 0)
    (c : Fin N → ℝ) (i : Fin N) :
    (∑ j : Fin N, c j * reluNodeBump (node j) (r j) (node i)) = c i := by
  have hterm : ∀ j : Fin N,
      c j * reluNodeBump (node j) (r j) (node i) = if j = i then c i else 0 := by
    intro j; split_ifs with hji
    · subst hji; rw [hr_self j, mul_one]
    · rw [hr_ne j i hji, mul_zero]
  simp [hterm]

/-- Every finite element function `u_h ∈ S.space` of an arbitrary nodal Lagrangian finite element
space `S : NodalLagrangeSpace d N U` is exactly recovered under nodal interpolation `S.interp` by
a parameter vector `θ` of the three-hidden-layer ReLU architecture `feinnEmulationChain d N` with
widths `(3 * d * N, d * N, N)`, matching the nodal degrees of freedom at every node `S.node i`. -/
theorem exists_params_interp_eq_fe {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : NodalLagrangeSpace d N U) {u_h : U} (hu_h : u_h ∈ S.space) :
    ∃ θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount),
      S.interp (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) = u_h ∧
        ∀ i : Fin N,
          ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ (S.node i) =
            S.dofEquiv ⟨u_h, hu_h⟩ i := by
  let c : Fin N → ℝ := S.dofEquiv ⟨u_h, hu_h⟩
  obtain ⟨r, hr_pos, hr_self, hr_ne⟩ := exists_isolating_box_radii S.node_injective
  obtain ⟨θ_raw, hθ_raw⟩ :=
    (feinnEmulationChain d N).exists_ofParams_eq_of_dims_eq
      (explicitEmulationChain S.node r c) rfl
  let θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount) := WithLp.toLp 2 θ_raw
  have hnode_eval : ∀ i : Fin N,
      ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ (S.node i) = c i := by
    intro i
    rw [ANNChain.paramRealizeScalar_apply, WithLp.ofLp_toLp, hθ_raw,
      realize_explicitEmulationChain S.node hr_pos c (S.node i)]
    exact sum_mul_bump_eq_at_node hr_self hr_ne c i
  have hc : S.elemOfDofs c = u_h := S.elemOfDofs_dofEquiv ⟨u_h, hu_h⟩
  exact ⟨θ, hc ▸ S.interp_eq_elemOfDofs_iff.mpr hnode_eval, hnode_eval⟩

/-- Bundled `ANN` formulation of ReLU finite element emulation: for every `u_h ∈ S.space`, there
exists a feedforward network `Φ : ANN` with `Φ.inDim = d`, `Φ.outDim = 1`, `Φ.hiddenLength = 3`,
and `Φ.hiddenDim = [3 * d * N, d * N, N]` whose Euclidean scalar ReLU realization interpolates to
`u_h` and matches every nodal degree of freedom. -/
theorem exists_ann_interp_eq_fe {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : NodalLagrangeSpace d N U) {u_h : U} (hu_h : u_h ∈ S.space) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.hiddenLength = 3 ∧ Φ.hiddenDim = [3 * d * N, d * N, N] ∧
        S.interp (Φ.realizeEuclidScalar relu hin hout) = u_h ∧
        ∀ i : Fin N,
          Φ.realizeEuclidScalar relu hin hout (S.node i) = S.dofEquiv ⟨u_h, hu_h⟩ i := by
  obtain ⟨θ, hinterp, hnode⟩ := exists_params_interp_eq_fe S hu_h
  let Φ : ANN := ANN.mk d 1 ((feinnEmulationChain d N).ofParams θ.ofLp)
  have hlen : Φ.hiddenLength = 3 := by
    rw [ANN.hiddenLength_mk, ANNChain.hiddenLength_def, ANNChain.length_ofParams,
      ← ANNChain.hiddenLength_def, hiddenLength_feinnEmulationChain]
  have hdim : Φ.hiddenDim = [3 * d * N, d * N, N] := by
    rw [ANN.hiddenDim_mk, ANNChain.hiddenDim_def, ANNChain.dims_ofParams,
      ← ANNChain.hiddenDim_def, hiddenDim_feinnEmulationChain]
  have hrealize : Φ.realizeEuclidScalar relu rfl rfl =
      ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ := by
    ext x
    rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl, ANN.realize_mk,
      ← ANNChain.paramRealizeScalar_apply]
  refine ⟨Φ, rfl, rfl, hlen, hdim, hrealize.symm ▸ hinterp, fun i ↦ ?_⟩
  rw [hrealize]
  exact hnode i

/-- Concrete planar `P₁` reference-triangle sanity check (`d = 2`, `N = 3`, hidden widths
`[18, 6, 3]`): every nodal basis function of `planarP1LagrangeSpace` is emulated under
interpolation by `feinnEmulationChain 2 3`. -/
theorem exists_params_interp_planarP1_shape (i : Fin 3) :
    ∃ θ : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 3).paramCount),
      planarP1LagrangeSpace.interp (ANNChain.paramRealizeScalar (feinnEmulationChain 2 3) relu θ) =
        planarP1LagrangeSpace.shape i ∧
        ∀ j : Fin 3,
          ANNChain.paramRealizeScalar (feinnEmulationChain 2 3) relu θ
            (planarP1LagrangeSpace.node j) =
            if j = i then 1 else 0 := by
  obtain ⟨θ, hinterp, hnode⟩ :=
    exists_params_interp_eq_fe planarP1LagrangeSpace (planarP1LagrangeSpace.shape_mem_space i)
  refine ⟨θ, hinterp, fun j ↦ ?_⟩
  rw [hnode j, planarP1LagrangeSpace.dofEquiv_mk_shape_apply i j]

/-- Compressed two-hidden-layer FEINN architecture template `ANNChain d 1` with hidden-layer
widths `(3 * d * N, N)` (`dims = [d, 3 * d * N, N, 1]`, `length = 3`), obtained by fusing the
nonnegative `d * N` hat-assembly layer directly into the `N` nodal-bump layer. -/
def feinnCompressedChain (d N : ℕ) : ANNChain d 1 :=
  ANNChain.cons (⟨0, 0⟩ : AffineLayer d (3 * d * N))
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer (3 * d * N) N)
      (ANNChain.single (⟨0, 0⟩ : AffineLayer N 1)))

theorem feinnCompressedChain_def (d N : ℕ) :
    feinnCompressedChain d N =
      ANNChain.cons (⟨0, 0⟩ : AffineLayer d (3 * d * N))
        (ANNChain.cons (⟨0, 0⟩ : AffineLayer (3 * d * N) N)
          (ANNChain.single (⟨0, 0⟩ : AffineLayer N 1))) := rfl

@[simp, grind =]
theorem length_feinnCompressedChain (d N : ℕ) : (feinnCompressedChain d N).length = 3 := rfl

@[simp, grind =]
theorem hiddenLength_feinnCompressedChain (d N : ℕ) :
    (feinnCompressedChain d N).hiddenLength = 2 := rfl

@[simp, grind =]
theorem hiddenDim_feinnCompressedChain (d N : ℕ) :
    (feinnCompressedChain d N).hiddenDim = [3 * d * N, N] := rfl

@[simp, grind =]
theorem dims_feinnCompressedChain (d N : ℕ) :
    (feinnCompressedChain d N).dims = [d, 3 * d * N, N, 1] := rfl

/-- Compressed two-hidden-layer ReLU emulation: because every one-dimensional hat `reluHatBox` is
nonnegative (`relu (reluHatBox ...) = reluHatBox ...`), the intermediate `d * N` ReLU layer can be
absorbed into the `N`-neuron layer, yielding exact nodal emulation with architecture
`[d, 3 * d * N, N, 1]`. -/
theorem exists_params_interp_eq_fe_compressed {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : NodalLagrangeSpace d N U) {u_h : U} (hu_h : u_h ∈ S.space) :
    ∃ θ : EuclideanSpace ℝ (Fin (feinnCompressedChain d N).paramCount),
      S.interp (ANNChain.paramRealizeScalar (feinnCompressedChain d N) relu θ) = u_h ∧
        ∀ i : Fin N,
          ANNChain.paramRealizeScalar (feinnCompressedChain d N) relu θ (S.node i) =
            S.dofEquiv ⟨u_h, hu_h⟩ i := by
  let c : Fin N → ℝ := S.dofEquiv ⟨u_h, hu_h⟩
  obtain ⟨r, hr_pos, hr_self, hr_ne⟩ := exists_isolating_box_radii S.node_injective
  let chainComp : ANNChain d 1 :=
    ANNChain.cons (bumpLayer₁ (fun j k ↦ S.node j k) (fun _ j ↦ r j))
      (ANNChain.cons ((bumpLayer₃ d N).comp (bumpLayer₂ d N))
        (ANNChain.single (bumpLayer₄ c)))
  obtain ⟨θ_raw, hθ_raw⟩ :=
    (feinnCompressedChain d N).exists_ofParams_eq_of_dims_eq chainComp rfl
  let θ : EuclideanSpace ℝ (Fin (feinnCompressedChain d N).paramCount) := WithLp.toLp 2 θ_raw
  have hr' : ∀ (_ : Fin d) (j : Fin N), 0 < r j := fun _ j ↦ hr_pos j
  have hnode_eval : ∀ i : Fin N,
      ANNChain.paramRealizeScalar (feinnCompressedChain d N) relu θ (S.node i) = c i := by
    intro i
    rw [ANNChain.paramRealizeScalar_apply, WithLp.ofLp_toLp, hθ_raw]
    have hcomp_eq : chainComp.realize relu (S.node i).ofLp =
        (explicitEmulationChain S.node r c).realize relu (S.node i).ofLp := by
      simp only [chainComp, explicitEmulationChain, ANNChain.realize_cons, ANNChain.realize_single,
        AffineLayer.eval_comp, multidimAct_relu_bumpLayer₂ _ _ hr']
    rw [congrFun hcomp_eq 0, realize_explicitEmulationChain S.node hr_pos c (S.node i)]
    exact sum_mul_bump_eq_at_node hr_self hr_ne c i
  have hc : S.elemOfDofs c = u_h := S.elemOfDofs_dofEquiv ⟨u_h, hu_h⟩
  exact ⟨θ, hc ▸ S.interp_eq_elemOfDofs_iff.mpr hnode_eval, hnode_eval⟩

/-- Structured tensor-product grid FEINN architecture template `ANNChain d 1` with hidden-layer
widths `(3 * d * n, d * n, n ^ d)` (`dims = [d, 3 * d * n, d * n, n ^ d, 1]`, `length = 4`),
sharing one-dimensional ReLU hat neurons across Cartesian grid lines. -/
def feinnStructuredChain (d n : ℕ) : ANNChain d 1 :=
  ANNChain.cons (⟨0, 0⟩ : AffineLayer d (3 * d * n))
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer (3 * d * n) (d * n))
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer (d * n) (n ^ d))
        (ANNChain.single (⟨0, 0⟩ : AffineLayer (n ^ d) 1))))

theorem feinnStructuredChain_def (d n : ℕ) :
    feinnStructuredChain d n =
      ANNChain.cons (⟨0, 0⟩ : AffineLayer d (3 * d * n))
        (ANNChain.cons (⟨0, 0⟩ : AffineLayer (3 * d * n) (d * n))
          (ANNChain.cons (⟨0, 0⟩ : AffineLayer (d * n) (n ^ d))
            (ANNChain.single (⟨0, 0⟩ : AffineLayer (n ^ d) 1)))) := rfl

@[simp, grind =]
theorem length_feinnStructuredChain (d n : ℕ) : (feinnStructuredChain d n).length = 4 := rfl

@[simp, grind =]
theorem hiddenLength_feinnStructuredChain (d n : ℕ) :
    (feinnStructuredChain d n).hiddenLength = 3 := rfl

@[simp, grind =]
theorem hiddenDim_feinnStructuredChain (d n : ℕ) :
    (feinnStructuredChain d n).hiddenDim = [3 * d * n, d * n, n ^ d] := rfl

@[simp, grind =]
theorem dims_feinnStructuredChain (d n : ℕ) :
    (feinnStructuredChain d n).dims = [d, 3 * d * n, d * n, n ^ d, 1] := rfl

/-- Structured tensor-product grid neuron reduction: given `d` one-dimensional injective coordinate
grids `coordNode : Fin d → Fin n → ℝ`, only `3 * d * n` neurons in the first hidden layer and
`d * n` neurons in the second hidden layer suffice (instead of `3 * d * n ^ d` and `d * n ^ d`) to
realize any prescribed nodal table `val : (Fin d → Fin n) → ℝ` at all `n ^ d` tensor-product grid
points `k ↦ coordNode k (z k)`. -/
theorem exists_params_structuredGrid_eval_eq {d n : ℕ} {coordNode : Fin d → Fin n → ℝ}
    (hcoord : ∀ k : Fin d, Function.Injective (coordNode k)) (val : (Fin d → Fin n) → ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin (feinnStructuredChain d n).paramCount),
      ∀ z : Fin d → Fin n,
        ANNChain.paramRealizeScalar (feinnStructuredChain d n) relu θ
          (WithLp.toLp 2 fun k ↦ coordNode k (z k)) = val z := by
  classical
  let sep1D (k : Fin d) (i m : Fin n) : ℝ :=
    if i ≠ m then |coordNode k m - coordNode k i| else 1
  have hsep_pos : ∀ (k : Fin d) (i m : Fin n), 0 < sep1D k i m := by
    intro k i m; simp only [sep1D]; split_ifs with him
    · exact abs_pos.mpr (sub_ne_zero.mpr ((hcoord k).ne him.symm))
    · exact zero_lt_one
  let S1D (k : Fin d) (i : Fin n) : Finset ℝ := insert 1 (Finset.univ.image (sep1D k i))
  let r : Fin d → Fin n → ℝ := fun k i ↦ (S1D k i).inf' (Finset.insert_nonempty 1 _) id
  have hr_pos : ∀ (k : Fin d) (i : Fin n), 0 < r k i := by
    intro k i; rw [Finset.lt_inf'_iff]; intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨m, -, rfl⟩
      exact hsep_pos k i m
  have hr_ne : ∀ (k : Fin d) {i m : Fin n}, i ≠ m →
      reluHatBox (coordNode k i) (r k i) (coordNode k m) = 0 := by
    intro k i m him
    have hmem : sep1D k i m ∈ S1D k i :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    have hinf : r k i ≤ sep1D k i m := Finset.inf'_le id hmem
    have hr_le : r k i ≤ |coordNode k m - coordNode k i| := by
      simpa only [sep1D, ite_eq_left him] using hinf
    exact reluHatBox_eq_zero_of_le_abs (hr_pos k i) hr_le
  let eGrid : (Fin d → Fin n) ≃ Fin (n ^ d) := Fintype.equivFinOfCardEq (by simp)
  let L₃ : AffineLayer (d * n) (n ^ d) :=
    { weight := fun p q ↦
        if (finProdFinEquiv.symm q).2 = (eGrid.symm p) (finProdFinEquiv.symm q).1 then 1 else 0
      bias := fun _ ↦ -(d : ℝ) + 1 }
  let chainGrid : ANNChain d 1 :=
    ANNChain.cons (bumpLayer₁ (fun i k ↦ coordNode k i) r)
      (ANNChain.cons (bumpLayer₂ d n)
        (ANNChain.cons L₃ (ANNChain.single (bumpLayer₄ (fun p ↦ val (eGrid.symm p))))))
  obtain ⟨θ_raw, hθ_raw⟩ :=
    (feinnStructuredChain d n).exists_ofParams_eq_of_dims_eq chainGrid rfl
  refine ⟨WithLp.toLp 2 θ_raw, fun z ↦ ?_⟩
  rw [ANNChain.paramRealizeScalar_apply, WithLp.ofLp_toLp, hθ_raw]
  let x : Fin d → ℝ := fun k ↦ coordNode k (z k)
  let y₂ : Fin (d * n) → ℝ :=
    (bumpLayer₂ d n).eval (multidimAct relu ((bumpLayer₁ (fun i k ↦ coordNode k i) r).eval x))
  have hy₂ : ∀ (k : Fin d) (i : Fin n),
      y₂ (finProdFinEquiv (k, i)) = reluHatBox (coordNode k i) (r k i) (coordNode k (z k)) :=
    eval_bumpLayer₂_multidimAct_relu (fun i k ↦ coordNode k i) r hr_pos x
  have hL₃ : ∀ w : Fin d → Fin n,
      multidimAct relu (L₃.eval y₂) (eGrid w) = if w = z then 1 else 0 := by
    intro w
    rw [multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsum : (∑ k : Fin d, ∑ i : Fin n, L₃.weight (eGrid w) (finProdFinEquiv (k, i)) *
          y₂ (finProdFinEquiv (k, i))) =
        ∑ k : Fin d, reluHatBox (coordNode k (w k)) (r k (w k)) (coordNode k (z k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [L₃, hy₂, ite_mul]
    rw [hsum]
    change relu ((∑ k : Fin d,
      reluHatBox (coordNode k (w k)) (r k (w k)) (coordNode k (z k))) + (-(d : ℝ) + 1)) =
      if w = z then 1 else 0
    split_ifs with hwz
    · subst hwz
      have hall1 : (∑ k : Fin d,
          reluHatBox (coordNode k (w k)) (r k (w k)) (coordNode k (w k))) = (d : ℝ) := by
        simp [reluHatBox_self _ (hr_pos _ _)]
      rw [hall1]; ring_nf
      exact relu_eq_self_of_nonneg zero_le_one
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hwz
      apply relu_eq_zero_of_nonpos
      have hle := sum_le_sub_one_of_eq_zero
        (fun k ↦ reluHatBox_le_one (coordNode k (w k)) (r k (w k)) (coordNode k (z k)))
        (hr_ne k₀ hk₀)
      linarith
  change (bumpLayer₄ (fun p ↦ val (eGrid.symm p))).eval
    (multidimAct relu (L₃.eval (multidimAct relu y₂))) 0 = val z
  have hy₂_relu : multidimAct relu y₂ = y₂ :=
    multidimAct_relu_bumpLayer₂ (fun i k ↦ coordNode k i) r hr_pos x
  rw [hy₂_relu, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp eGrid]
  simp only [bumpLayer₄, Pi.zero_apply, add_zero, Equiv.symm_apply_apply, hL₃,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end EmulationArchitectures

/-! ### 3. Global Minimizers of the FEINN Loss and Optimal FEM Convergence Rates -/

section GlobalMinAndConvergence

section NormedLossMinimization

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- If `u_tilde_h` is a discrete weak solution in `S_trial.space` and `normY` vanishes at `0` and
is nonnegative on `StrongDual ℝ V_h`, then the forward FEINN parameter loss on
`feinnEmulationChain d N` admits a global minimizer `θ_star` attaining zero loss whose nodal
interpolant equals `u_tilde_h`. -/
theorem exists_globalMin_feinnParamLoss_interp_eq (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (normY : StrongDual ℝ V_h → ℝ)
    (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ) {u_tilde_h : U}
    (hu : IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h) :
    ∃ θ_star : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount),
      IsMinOn (feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu)
        Set.univ θ_star ∧
        feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ_star = 0 ∧
        S_trial.interp
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ_star) = u_tilde_h := by
  obtain ⟨hu_mem, hres0⟩ :=
    (isDiscreteWeakSolution_iff_discreteResidual_eq_zero a ℓ u_bar_h S_trial.space V_h
      u_tilde_h).mp hu
  obtain ⟨θ_star, hinterp, -⟩ := exists_params_interp_eq_fe S_trial hu_mem
  have hloss0 :
      feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ_star = 0 := by
    rw [feinnParamLoss_apply, hinterp, hres0, h0]
  refine ⟨θ_star, isMinOn_iff.mpr fun θ _ ↦ ?_, hloss0, hinterp⟩
  rw [hloss0, feinnParamLoss_apply]
  exact hnn _

/-- Unique-solution form of FEINN global loss minimization: when the discrete weak problem admits a
unique solution `u_tilde_h`, there exists a zero-loss global minimizer `θ_star` of
`feinnParamLoss` whose nodal interpolant equals that unique discrete weak solution. -/
theorem exists_globalMin_feinnParamLoss_of_existsUnique (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (normY : StrongDual ℝ V_h → ℝ)
    (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hu : ∃! u_tilde_h : U, IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h) :
    ∃ (u_tilde_h : U) (θ_star : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)),
      (∀ w_h : U, IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h w_h ↔ w_h = u_tilde_h) ∧
        IsMinOn (feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu)
          Set.univ θ_star ∧
        feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ_star = 0 ∧
        S_trial.interp
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ_star) = u_tilde_h := by
  rcases hu with ⟨u_tilde_h, hu_sol, hu_uniq⟩
  obtain ⟨θ_star, hmin, hloss0, hinterp⟩ :=
    exists_globalMin_feinnParamLoss_interp_eq a ℓ u_bar_h S_trial V_h normY h0 hnn hu_sol
  exact ⟨u_tilde_h, θ_star, fun w_h ↦ ⟨hu_uniq w_h, fun h ↦ h ▸ hu_sol⟩, hmin, hloss0, hinterp⟩

/-- Converse global-minimizer uniqueness: when `normY` is nonnegative and definite (`normY φ = 0 ↔
φ = 0`) and `u_tilde_h` is the unique discrete weak solution, every global minimizer `θ` of
`feinnParamLoss` on `feinnEmulationChain d N` achieves zero loss and satisfies
`S_trial.interp (N(θ)) = u_tilde_h`. -/
theorem interp_eq_of_isMinOn_feinnParamLoss (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (normY : StrongDual ℝ V_h → ℝ)
    (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ) (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {u_tilde_h : U} (hu : IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h)
    (huniq : ∀ w_h : U, IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h w_h → w_h = u_tilde_h)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn (feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu)
      Set.univ θ) :
    feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ = 0 ∧
      S_trial.interp
        (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) = u_tilde_h := by
  obtain ⟨θ_star, -, hloss_star, -⟩ :=
    exists_globalMin_feinnParamLoss_interp_eq a ℓ u_bar_h S_trial V_h normY h0 hnn hu
  have hle0 : feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ ≤ 0 :=
    (isMinOn_iff.mp hmin θ_star (Set.mem_univ θ_star)).trans hloss_star.le
  have hge0 : 0 ≤ feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ :=
    by rw [feinnParamLoss_apply]; exact hnn _
  have hloss0 :
      feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu θ = 0 :=
    le_antisymm hle0 hge0
  have hloss0' := hloss0
  rw [feinnParamLoss_apply] at hloss0'
  have hsol : IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h
      (S_trial.interp (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ)) :=
    (isDiscreteWeakSolution_iff_discreteResidual_eq_zero a ℓ u_bar_h S_trial.space V_h _).mpr
      ⟨S_trial.interp_mem_space _, hpos _ hloss0'⟩
  exact ⟨hloss0, huniq _ hsol⟩

/-- Exact characterization of global minimizers of `feinnParamLoss` under a positive-definite
residual norm and unique discrete solvability: `θ` is a global minimizer if and only if the nodal
interpolant of `N(θ)` equals `u_tilde_h`. -/
theorem isMinOn_feinnParamLoss_iff_interp_eq (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (normY : StrongDual ℝ V_h → ℝ)
    (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ) (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {u_tilde_h : U} (hu : IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h)
    (huniq : ∀ w_h : U, IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h w_h → w_h = u_tilde_h)
    (θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)) :
    IsMinOn (feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu)
        Set.univ θ ↔
      S_trial.interp
        (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) = u_tilde_h := by
  constructor
  · exact fun hmin ↦ (interp_eq_of_isMinOn_feinnParamLoss a ℓ u_bar_h S_trial V_h normY
      h0 hnn hpos hu huniq hmin).2
  · intro hinterp
    obtain ⟨-, hres0⟩ :=
      (isDiscreteWeakSolution_iff_discreteResidual_eq_zero a ℓ u_bar_h S_trial.space V_h
        u_tilde_h).mp hu
    refine isMinOn_iff.mpr fun θ' _ ↦ ?_
    rw [feinnParamLoss_apply, hinterp, hres0, h0, feinnParamLoss_apply]
    exact hnn _

private lemma existsUnique_isDiscreteWeakSolution_of_satisfiesInfSupWith
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    ∃! u_tilde_h : U, IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space V_h u_tilde_h := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  let B_h := a.bilinearComp S_trial.space.subtypeL V_h.subtypeL
  have hdim : Module.finrank ℝ S_trial.space = Module.finrank ℝ V_h := by
    rw [S_trial.finrank_space, Module.finrank_eq_card_basis b_test, Fintype.card_fin]
  have hinv : B_h.IsInvertible := B_h.isInvertible_of_satisfiesInfSupWith_of_finrank_eq hβ hdim
  let rhs : StrongDual ℝ V_h := (ℓ - a u_bar_h).comp V_h.subtypeL
  obtain ⟨u_sol, hB_apply⟩ := hinv.surjective rhs
  refine ExistsUnique.intro u_sol.1 ?_ ?_
  · rw [isDiscreteWeakSolution_iff]
    refine ⟨u_sol.2, fun v_h hv_h ↦ ?_⟩
    have hv := congrArg (fun φ : StrongDual ℝ V_h ↦ φ ⟨v_h, hv_h⟩) hB_apply
    simpa only [B_h, rhs, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.comp_apply, sub_apply] using hv
  · intro w_h hw_h
    rcases isDiscreteWeakSolution_iff.mp hw_h with ⟨hw_mem, hw_eq⟩
    have hBw : B_h ⟨w_h, hw_mem⟩ = rhs := by
      ext ⟨v_h, hv_h⟩
      simpa only [B_h, rhs, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
        ContinuousLinearMap.comp_apply, sub_apply] using hw_eq v_h hv_h
    exact congrArg Subtype.val (hβ.injective (hBw.trans hB_apply.symm))

private lemma satisfiesInfSupWith_of_discrete_coercive
    (a : U →L[ℝ] U →L[ℝ] ℝ) (S_trial : NodalLagrangeSpace d N U) {γ : ℝ} (hγ : 0 < γ)
    (hcoer : ∀ v ∈ S_trial.space, γ * ‖v‖ ^ 2 ≤ a v v) :
    (a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL).SatisfiesInfSupWith γ := by
  let B_h := a.bilinearComp S_trial.space.subtypeL S_trial.space.subtypeL
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hγ, fun u_h ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg u_h) with hu0 | hu_pos
  · rw [← hu0, mul_zero]; exact norm_nonneg (B_h u_h)
  · have h1 : γ * ‖u_h‖ * ‖u_h‖ ≤ ‖B_h u_h‖ * ‖u_h‖ := by
      calc
        γ * ‖u_h‖ * ‖u_h‖ = γ * ‖(u_h : U)‖ ^ 2 := by rw [Submodule.norm_coe]; ring
        _ ≤ a u_h.1 u_h.1 := hcoer u_h.1 u_h.2
        _ = B_h u_h u_h := rfl
        _ ≤ |B_h u_h u_h| := le_abs_self _
        _ ≤ ‖B_h u_h‖ * ‖u_h‖ := by simpa only [Real.norm_eq_abs] using (B_h u_h).le_opNorm u_h
    exact le_of_mul_le_mul_right h1 hu_pos

private lemma existsUnique_isDiscreteWeakSolution_of_coercive
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) {γ : ℝ} (hγ : 0 < γ)
    (hcoer : ∀ v ∈ S_trial.space, γ * ‖v‖ ^ 2 ≤ a v v) :
    ∃! u_tilde_h : U,
      IsDiscreteWeakSolution a ℓ u_bar_h S_trial.space S_trial.space u_tilde_h :=
  existsUnique_isDiscreteWeakSolution_of_satisfiesInfSupWith a ℓ u_bar_h S_trial S_trial.space
    S_trial.basis (satisfiesInfSupWith_of_discrete_coercive a S_trial hγ hcoer)

/-- Perturbed-lifting Babuška–Aziz FEINN convergence bound: for any continuous weak lifted solution
`u_tilde : U_tilde`, conforming test space `V_h ≤ U_tilde` with an `N`-element basis `b_test`,
discrete inf–sup constant `β > 0`, discrete Dirichlet lifting `u_bar_h : U`, positive-definite
`normY`, and ANY global minimizer `θ` of `feinnParamLoss` on `feinnEmulationChain d N`, the full
FEINN state satisfies
`‖(u_bar + u_tilde.1) - feinnFullState u_bar_h S_trial (N(θ))‖ ≤
  (1 + ‖a‖ / β) * (‖u_bar - u_bar_h‖ + ‖u_tilde.1 - w_h‖)` for every `w_h ∈ S_trial.space`. -/
theorem norm_sub_feinnFullState_le_babuskaAziz_perturbed
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) {U_tilde : Submodule ℝ U}
    (u_bar u_bar_h : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (hconf_test : V_h ≤ U_tilde) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (normY : StrongDual ℝ V_h → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn (feinnParamLoss a ℓ u_bar_h S_trial V_h normY (feinnEmulationChain d N) relu)
      Set.univ θ)
    {w_h : U} (hw_h : w_h ∈ S_trial.space) :
    ‖(u_bar + u_tilde.1) -
        feinnFullState u_bar_h S_trial
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ)‖ ≤
      (1 + ‖a‖ / β) * (‖u_bar - u_bar_h‖ + ‖u_tilde.1 - w_h‖) := by
  rcases existsUnique_isDiscreteWeakSolution_of_satisfiesInfSupWith a ℓ u_bar_h S_trial V_h
      b_test hβ with ⟨u_tilde_h, hu_h, hu_uniq⟩
  have hinterp :
      S_trial.interp (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) = u_tilde_h :=
    (interp_eq_of_isMinOn_feinnParamLoss a ℓ u_bar_h S_trial V_h normY
      h0 hnn hpos hu_h hu_uniq hmin).2
  rcases isDiscreteWeakSolution_iff.mp hu_h with ⟨hu_h_mem, hu_h_eq⟩
  let B_h := a.bilinearComp S_trial.space.subtypeL V_h.subtypeL
  let z_h : S_trial.space := ⟨u_tilde_h - w_h, S_trial.space.sub_mem hu_h_mem hw_h⟩
  let η : U := (u_bar - u_bar_h) + (u_tilde.1 - w_h)
  have hcons : ∀ v_h : V_h, B_h z_h v_h = a η v_h.1 := by
    intro v_h
    have hcont := isWeakLiftedSolution_iff.mp hu v_h.1 (hconf_test v_h.2)
    have hdisc := hu_h_eq v_h.1 v_h.2
    change a (u_tilde_h - w_h) v_h.1 = a ((u_bar - u_bar_h) + (u_tilde.1 - w_h)) v_h.1
    simp only [map_sub, map_add, sub_apply, add_apply]; linarith
  have hBnorm : ‖B_h z_h‖ ≤ ‖a‖ * ‖η‖ := by
    refine (B_h z_h).opNorm_le_bound (mul_nonneg (norm_nonneg a) (norm_nonneg η)) fun v_h ↦ ?_
    rw [Real.norm_eq_abs, hcons v_h]
    simpa only [Real.norm_eq_abs, Submodule.norm_coe] using a.le_opNorm₂ η v_h.1
  have hz_le : ‖u_tilde_h - w_h‖ ≤ (‖a‖ / β) * ‖η‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ.pos, mul_comm]
    exact (hβ.mul_norm_le z_h).trans hBnorm
  have hη_le : ‖η‖ ≤ ‖u_bar - u_bar_h‖ + ‖u_tilde.1 - w_h‖ := norm_add_le _ _
  have hdecomp : (u_bar + u_tilde.1) - (u_bar_h + u_tilde_h) = η - (u_tilde_h - w_h) := by
    simp only [η]; abel
  rw [feinnFullState_eq, hinterp, hdecomp]
  have hposC : 0 ≤ 1 + ‖a‖ / β := add_nonneg zero_le_one (div_nonneg (norm_nonneg a) hβ.pos.le)
  calc
    ‖η - (u_tilde_h - w_h)‖ ≤ ‖η‖ + ‖u_tilde_h - w_h‖ := norm_sub_le _ _
    _ ≤ ‖η‖ + (‖a‖ / β) * ‖η‖ := add_le_add_right hz_le ‖η‖
    _ = (1 + ‖a‖ / β) * ‖η‖ := by ring
    _ ≤ (1 + ‖a‖ / β) * (‖u_bar - u_bar_h‖ + ‖u_tilde.1 - w_h‖) :=
      mul_le_mul_of_nonneg_left hη_le hposC

/-- Optimal Babuška–Aziz Petrov–Galerkin FEINN error estimate (`u_bar_h = u_bar`): for any
continuous weak lifted solution `u_tilde : U_tilde`, test space `V_h ≤ U_tilde` with an
`N`-element basis `b_test`, discrete inf–sup constant `β > 0`, positive-definite `normY`, and ANY
global minimizer `θ` of `feinnParamLoss` on `feinnEmulationChain d N`,
`‖(u_bar + u_tilde.1) - feinnFullState u_bar S_trial (N(θ))‖ ≤ (1 + ‖a‖ / β) * ‖u_tilde.1 - w_h‖`
for all `w_h ∈ S_trial.space`. -/
theorem norm_sub_feinnFullState_le_babuskaAziz
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) {U_tilde : Submodule ℝ U}
    (u_bar : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (hconf_test : V_h ≤ U_tilde) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (normY : StrongDual ℝ V_h → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn (feinnParamLoss a ℓ u_bar S_trial V_h normY (feinnEmulationChain d N) relu)
      Set.univ θ)
    {w_h : U} (hw_h : w_h ∈ S_trial.space) :
    ‖(u_bar + u_tilde.1) -
        feinnFullState u_bar S_trial
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ)‖ ≤
      (1 + ‖a‖ / β) * ‖u_tilde.1 - w_h‖ := by
  simpa only [sub_self, norm_zero, zero_add] using
    norm_sub_feinnFullState_le_babuskaAziz_perturbed a ℓ u_bar u_bar hu S_trial V_h
      hconf_test b_test hβ normY h0 hnn hpos hmin hw_h

/-- Perturbed-lifting Galerkin Céa FEINN error estimate under discrete coercivity
`γ * ‖v‖ ^ 2 ≤ a v v` on `S_trial.space` (`0 < γ`): for any conforming trial/test space
`S_trial.space ≤ U_tilde`, discrete lifting `u_bar_h`, positive-definite `normY`, and global
minimizer `θ` of `feinnParamLoss`,
`‖(u_bar + u_tilde.1) - feinnFullState u_bar_h S_trial (N(θ))‖ ≤
  (1 + ‖a‖ / γ) * (‖u_bar - u_bar_h‖ + ‖u_tilde.1 - w_h‖)` for all `w_h ∈ S_trial.space`. -/
theorem norm_sub_feinnFullState_le_cea_perturbed
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) {U_tilde : Submodule ℝ U}
    (u_bar u_bar_h : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (hconf : S_trial.space ≤ U_tilde)
    {γ : ℝ} (hγ : 0 < γ) (hcoer : ∀ v ∈ S_trial.space, γ * ‖v‖ ^ 2 ≤ a v v)
    (normY : StrongDual ℝ S_trial.space → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn
      (feinnParamLoss a ℓ u_bar_h S_trial S_trial.space normY (feinnEmulationChain d N) relu)
      Set.univ θ)
    {w_h : U} (hw_h : w_h ∈ S_trial.space) :
    ‖(u_bar + u_tilde.1) -
        feinnFullState u_bar_h S_trial
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ)‖ ≤
      (1 + ‖a‖ / γ) * (‖u_bar - u_bar_h‖ + ‖u_tilde.1 - w_h‖) :=
  norm_sub_feinnFullState_le_babuskaAziz_perturbed a ℓ u_bar u_bar_h hu S_trial S_trial.space
    hconf S_trial.basis (satisfiesInfSupWith_of_discrete_coercive a S_trial hγ hcoer)
    normY h0 hnn hpos hmin hw_h

/-- Sharp Céa Galerkin FEINN error estimate (`u_bar_h = u_bar`): when `a` is coercive on `U_tilde`
with constant `γ > 0` (`∀ v ∈ U_tilde, γ * ‖v‖ ^ 2 ≤ a v v`), `S_trial.space ≤ U_tilde` is
conforming, `normY` is positive-definite, and `θ` is ANY global minimizer of `feinnParamLoss` on
`feinnEmulationChain d N`,
`‖(u_bar + u_tilde.1) - feinnFullState u_bar S_trial (N(θ))‖ ≤ (‖a‖ / γ) * ‖u_tilde.1 - w_h‖`
for every `w_h ∈ S_trial.space`. -/
theorem norm_sub_feinnFullState_le_cea
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) {U_tilde : Submodule ℝ U}
    (u_bar : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (hconf : S_trial.space ≤ U_tilde)
    {γ : ℝ} (hγ : 0 < γ) (hcoer : ∀ v ∈ U_tilde, γ * ‖v‖ ^ 2 ≤ a v v)
    (normY : StrongDual ℝ S_trial.space → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn
      (feinnParamLoss a ℓ u_bar S_trial S_trial.space normY (feinnEmulationChain d N) relu)
      Set.univ θ)
    {w_h : U} (hw_h : w_h ∈ S_trial.space) :
    ‖(u_bar + u_tilde.1) -
        feinnFullState u_bar S_trial
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ)‖ ≤
      (‖a‖ / γ) * ‖u_tilde.1 - w_h‖ := by
  have hcoer_h : ∀ v ∈ S_trial.space, γ * ‖v‖ ^ 2 ≤ a v v := fun v hv ↦ hcoer v (hconf hv)
  rcases existsUnique_isDiscreteWeakSolution_of_coercive a ℓ u_bar S_trial hγ hcoer_h with
    ⟨u_tilde_h, hu_h, hu_uniq⟩
  have hinterp :
      S_trial.interp (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) = u_tilde_h :=
    (interp_eq_of_isMinOn_feinnParamLoss a ℓ u_bar S_trial S_trial.space normY
      h0 hnn hpos hu_h hu_uniq hmin).2
  rcases isDiscreteWeakSolution_iff.mp hu_h with ⟨hu_h_mem, hu_h_eq⟩
  let e : U := u_tilde.1 - u_tilde_h
  have he_mem : e ∈ U_tilde := U_tilde.sub_mem u_tilde.2 (hconf hu_h_mem)
  have heq_full : (u_bar + u_tilde.1) - (u_bar + u_tilde_h) = e := by simp only [e]; abel
  rw [feinnFullState_eq, hinterp, heq_full]
  rcases eq_or_lt_of_le (norm_nonneg e) with he0 | he_pos
  · rw [← he0]; exact mul_nonneg (div_nonneg (norm_nonneg a) hγ.le) (norm_nonneg _)
  · have horth : a e (u_tilde_h - w_h) = 0 := by
      let z : U := u_tilde_h - w_h
      have hz_mem : z ∈ S_trial.space := S_trial.space.sub_mem hu_h_mem hw_h
      have hcont := isWeakLiftedSolution_iff.mp hu z (hconf hz_mem)
      have hdisc := hu_h_eq z hz_mem
      change a (u_tilde.1 - u_tilde_h) z = 0
      rw [a.map_sub, sub_apply, hcont, hdisc, sub_self]
    have ha_eq : a e e = a e (u_tilde.1 - w_h) := by
      have hsub : e = (u_tilde.1 - w_h) - (u_tilde_h - w_h) := by simp [e]
      nth_rw 2 [hsub]
      rw [map_sub, horth, sub_zero]
    have h1 : γ * ‖e‖ * ‖e‖ ≤ ‖a‖ * ‖u_tilde.1 - w_h‖ * ‖e‖ := by
      calc
        γ * ‖e‖ * ‖e‖ = γ * ‖e‖ ^ 2 := by ring
        _ ≤ a e e := hcoer e he_mem
        _ = a e (u_tilde.1 - w_h) := ha_eq
        _ ≤ |a e (u_tilde.1 - w_h)| := le_abs_self _
        _ ≤ ‖a‖ * ‖e‖ * ‖u_tilde.1 - w_h‖ := by
          simpa only [Real.norm_eq_abs] using a.le_opNorm₂ e (u_tilde.1 - w_h)
        _ = ‖a‖ * ‖u_tilde.1 - w_h‖ * ‖e‖ := by ring
    have h2 : γ * ‖e‖ ≤ ‖a‖ * ‖u_tilde.1 - w_h‖ := le_of_mul_le_mul_right h1 he_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith

end NormedLossMinimization

section HilbertProjectorIdentification

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- On a real inner-product space `U`, if `a` is coercive on `U` (`ha : IsCoercive a`) and
`S_trial.space ≤ U_tilde`, then every global minimizer `θ` of the Galerkin forward FEINN loss
satisfies `S_trial.interp (N(θ)) = ha.galerkinProjector S_trial.space u_tilde.1`. -/
theorem interp_eq_galerkinProjector_of_isMinOn_feinnParamLoss
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha : IsCoercive a) (ℓ : StrongDual ℝ U)
    {U_tilde : Submodule ℝ U} (u_bar : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (hconf : S_trial.space ≤ U_tilde)
    (normY : StrongDual ℝ S_trial.space → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn
      (feinnParamLoss a ℓ u_bar S_trial S_trial.space normY (feinnEmulationChain d N) relu)
      Set.univ θ) :
    S_trial.interp (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) =
      ha.galerkinProjector S_trial.space u_tilde.1 := by
  let p_h : U := ha.galerkinProjector S_trial.space u_tilde.1
  have hp_sol : IsDiscreteWeakSolution a ℓ u_bar S_trial.space S_trial.space p_h := by
    rw [isDiscreteWeakSolution_iff]
    refine ⟨ha.galerkinProjector_mem S_trial.space u_tilde.1, fun v_h hv_h ↦ ?_⟩
    rw [ha.apply_galerkinProjector_eq S_trial.space u_tilde.1 hv_h]
    exact isWeakLiftedSolution_iff.mp hu v_h (hconf hv_h)
  have hp_uniq :
      ∀ w_h : U, IsDiscreteWeakSolution a ℓ u_bar S_trial.space S_trial.space w_h → w_h = p_h := by
    intro w_h hw_h
    rcases isDiscreteWeakSolution_iff.mp hw_h with ⟨hw_mem, hw_eq⟩
    refine ha.eq_galerkinProjector S_trial.space hw_mem fun v_h hv_h ↦ ?_
    rw [hw_eq v_h hv_h, isWeakLiftedSolution_iff.mp hu v_h (hconf hv_h)]
  exact (interp_eq_of_isMinOn_feinnParamLoss a ℓ u_bar S_trial S_trial.space normY
    h0 hnn hpos hp_sol hp_uniq hmin).2

/-- Symmetric square-root Céa FEINN error estimate on a real inner-product space `U`: when `a` is
symmetric and coercive on `U` with constant `γ > 0`, every global minimizer `θ` of the Galerkin
forward FEINN loss satisfies
`‖(u_bar + u_tilde.1) - feinnFullState u_bar S_trial (N(θ))‖ ≤ √(‖a‖ / γ) * ‖u_tilde.1 - w_h‖`
for all `w_h ∈ S_trial.space`. -/
theorem norm_sub_feinnFullState_le_cea_sqrt
    (a : U →L[ℝ] U →L[ℝ] ℝ) (hSymm : ∀ x y : U, a x y = a y x)
    (ℓ : StrongDual ℝ U) {U_tilde : Submodule ℝ U} (u_bar : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (hconf : S_trial.space ≤ U_tilde)
    {γ : ℝ} (hγ : 0 < γ) (hcoer : ∀ v : U, γ * ‖v‖ ^ 2 ≤ a v v)
    (normY : StrongDual ℝ S_trial.space → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn
      (feinnParamLoss a ℓ u_bar S_trial S_trial.space normY (feinnEmulationChain d N) relu)
      Set.univ θ)
    {w_h : U} (hw_h : w_h ∈ S_trial.space) :
    ‖(u_bar + u_tilde.1) -
        feinnFullState u_bar S_trial
          (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ)‖ ≤
      Real.sqrt (‖a‖ / γ) * ‖u_tilde.1 - w_h‖ := by
  have ha : IsCoercive a := ⟨γ, hγ, fun v ↦ by simpa only [sq, mul_assoc] using hcoer v⟩
  have hinterp := interp_eq_galerkinProjector_of_isMinOn_feinnParamLoss ha ℓ u_bar hu
    S_trial hconf normY h0 hnn hpos hmin
  have heq : (u_bar + u_tilde.1) - (u_bar + ha.galerkinProjector S_trial.space u_tilde.1) =
      u_tilde.1 - ha.galerkinProjector S_trial.space u_tilde.1 := by abel
  rw [feinnFullState_eq, hinterp, heq]
  exact ha.norm_sub_galerkinProjector_le_sqrt S_trial.space hSymm hγ hcoer u_tilde.1 hw_h

/-- On a real inner-product space `U`, under discrete inf–sup stability `hβ` and an `N`-element
test basis `b_test` of a complete subspace `V_h ≤ U_tilde`, discrete adjoint nondegeneracy `hnd_h`
holds automatically and every global minimizer `θ` of the Petrov–Galerkin FEINN loss satisfies
`S_trial.interp (N(θ)) = a.petrovGalerkinProjector S_trial.space V_h hβ hnd_h u_tilde.1`. -/
theorem interp_eq_petrovGalerkinProjector_of_isMinOn_feinnParamLoss
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    {U_tilde : Submodule ℝ U} (u_bar : U) {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (hconf_test : V_h ≤ U_tilde) (b_test : Module.Basis (Fin N) ℝ V_h) {β : ℝ}
    (hβ : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (normY : StrongDual ℝ V_h → ℝ) (h0 : normY 0 = 0) (hnn : ∀ φ, 0 ≤ normY φ)
    (hpos : ∀ φ, normY φ = 0 → φ = 0)
    {θ : EuclideanSpace ℝ (Fin (feinnEmulationChain d N).paramCount)}
    (hmin : IsMinOn (feinnParamLoss a ℓ u_bar S_trial V_h normY (feinnEmulationChain d N) relu)
      Set.univ θ) :
    ∃ hnd_h : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).IsAdjointNondegenerate,
      S_trial.interp (ANNChain.paramRealizeScalar (feinnEmulationChain d N) relu θ) =
        a.petrovGalerkinProjector S_trial.space V_h hβ hnd_h u_tilde.1 := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  have hdim : Module.finrank ℝ S_trial.space = Module.finrank ℝ V_h := by
    rw [S_trial.finrank_space, Module.finrank_eq_card_basis b_test, Fintype.card_fin]
  have hnd_h : (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).IsAdjointNondegenerate :=
    (a.bilinearComp S_trial.space.subtypeL V_h.subtypeL).isAdjointNondegenerate_of_finrank_eq
      hβ hdim
  let p_h : U := a.petrovGalerkinProjector S_trial.space V_h hβ hnd_h u_tilde.1
  have hp_sol : IsDiscreteWeakSolution a ℓ u_bar S_trial.space V_h p_h := by
    rw [isDiscreteWeakSolution_iff]
    refine ⟨a.petrovGalerkinProjector_mem S_trial.space V_h hβ hnd_h u_tilde.1,
      fun v_h hv_h ↦ ?_⟩
    rw [a.apply_petrovGalerkinProjector_eq S_trial.space V_h hβ hnd_h u_tilde.1 hv_h]
    exact isWeakLiftedSolution_iff.mp hu v_h (hconf_test hv_h)
  have hp_uniq :
      ∀ w_h : U, IsDiscreteWeakSolution a ℓ u_bar S_trial.space V_h w_h → w_h = p_h := by
    intro w_h hw_h
    rcases isDiscreteWeakSolution_iff.mp hw_h with ⟨hw_mem, hw_eq⟩
    refine a.eq_petrovGalerkinProjector S_trial.space V_h hβ hnd_h hw_mem fun v_h hv_h ↦ ?_
    rw [hw_eq v_h hv_h, isWeakLiftedSolution_iff.mp hu v_h (hconf_test hv_h)]
  exact ⟨hnd_h, (interp_eq_of_isMinOn_feinnParamLoss a ℓ u_bar S_trial V_h normY
    h0 hnn hpos hp_sol hp_uniq hmin).2⟩

end HilbertProjectorIdentification

end GlobalMinAndConvergence

end FiniteElement

end Papers.arxiv_2306_06304
