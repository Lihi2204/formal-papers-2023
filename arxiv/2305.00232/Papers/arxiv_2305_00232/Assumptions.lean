module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveTypeOperator.Scale
public import Papers.arxiv_2305_00232.WellPosedness

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Standing Assumptions, Remark 2 Wiring, and Core Regularization Parameters

This file formalizes the standing assumptions of `arXiv:2305.00232v1` (Section 2 and Assumption 1),
connects them to the well-posedness, stability, and uniqueness theorems from `WellPosedness.lean`,
and provides the fundamental algebraic and analytic properties of the exponents and triangle-type
constants `kappaParam` (Eq. (12)) and `erConst` (Eq. (14)).

## Main declarations

- **Standing assumptions and wrappers**:
  - `Papers.arxiv_2305_00232.MainAssumptions`: bundled structure capturing Assumption 1
    (items (a)--(h)) together with the standing positive-type, injectivity, unbounded-inverse, and
    infinite-dimensionality hypotheses of Section 2.
  - `Papers.arxiv_2305_00232.MainAssumptions.u_dag_mem_DF`,
    `Papers.arxiv_2305_00232.MainAssumptions.c_b_pos`,
    `Papers.arxiv_2305_00232.MainAssumptions.kappa_pos`,
    `Papers.arxiv_2305_00232.MainAssumptions.posTypePow_a_injective`,
    `Papers.arxiv_2305_00232.MainAssumptions.ubar_mem_scaleOne`,
    `Papers.arxiv_2305_00232.MainAssumptions.D_nonempty`,
    `Papers.arxiv_2305_00232.MainAssumptions.scaleNorm_neg_a_eq`,
    `Papers.arxiv_2305_00232.MainAssumptions.norm_sub_le_upper_pow`,
    `Papers.arxiv_2305_00232.MainAssumptions.lower_le_norm_sub_pow`,
    `Papers.arxiv_2305_00232.MainAssumptions.exists_tikhonovMinimizer`,
    `Papers.arxiv_2305_00232.MainAssumptions.stability_tikhonovMinimizer`,
    `Papers.arxiv_2305_00232.MainAssumptions.eq_of_mem_range`,
    `Papers.arxiv_2305_00232.MainAssumptions.not_exists_sol_of_not_mem_range`.
- **Exponent and triangle constants**:
  - `Papers.arxiv_2305_00232.kappaParam`, `Papers.arxiv_2305_00232.kappaParam_def`,
    `Papers.arxiv_2305_00232.kappaParam_pos`, `Papers.arxiv_2305_00232.kappaParam_mul_add_one`,
    `Papers.arxiv_2305_00232.kappaParam_mul_a_sub_inv`,
    `Papers.arxiv_2305_00232.kappaParam_mul_a_mul_r_eq_div`,
    `Papers.arxiv_2305_00232.inv_r_mul_a_div_add_one`.
  - `Papers.arxiv_2305_00232.erConst`, `Papers.arxiv_2305_00232.erConst_def`,
    `Papers.arxiv_2305_00232.erConst_of_one_le`, `Papers.arxiv_2305_00232.erConst_of_lt_one`,
    `Papers.arxiv_2305_00232.erConst_pos`, `Papers.arxiv_2305_00232.one_le_erConst`,
    `Papers.arxiv_2305_00232.rpow_add_rpow_inv_le_erConst`.

## Source correspondence

Formalizes material from `arXiv:2305.00232v1`:
- Section 2, Section 2.3 (Assumption 1, Remark 2), and Section 2.4 (Propositions 3 and 4).
- Section 3, Eq. (12) ($\kappa = 1 / (r (a + 1))$).
- Section 4, Eq. (14) ($e_r = 1$ for $r \ge 1$ and $2^{-1 + 1/r}$ for $0 < r < 1$).
-/

public section
noncomputable section

open Filter Topology

namespace Papers.arxiv_2305_00232

section MainAssumptions

/-- Standing framework and Assumption 1 (`HKP_arxiv.tex:254-306`, items (a)--(h)) for
variational regularization with oversmoothing penalty in Banach scales (`arXiv:2305.00232v1`,
Section 2).

The noise level `δ` and noisy right-hand side `fδ` satisfying `‖fδ - f_dag‖ ≤ δ` are passed as
parameters to individual theorems rather than fixed inside `MainAssumptions`, matching their role
across convergence and rate statements as `δ → 0`. -/
structure MainAssumptions {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) where
  /-- Scale generator `G : X →L[ℝ] X`. -/
  G : X →L[ℝ] X
  /-- Positive-type resolvent constant `κ_* > 0` for `G`. -/
  κ : ℝ
  /-- `G` is of positive type with constant `κ`. -/
  isPositiveType_G : G.IsPositiveType κ
  /-- `G` is injective. -/
  injective_G : Function.Injective G
  /-- `G⁻¹` is unbounded on `range G`. -/
  unboundedInv_G : ¬ ∃ C : ℝ, ∀ u : X, ‖u‖ ≤ C * ‖G u‖
  /-- The domain Banach space `X` is infinite-dimensional. -/
  infiniteDim_X : ¬ FiniteDimensional ℝ X
  /-- `G` admits a pre-adjoint on the separable predual `Z` (item (h)). -/
  preadjoint_G : HasPreadjoint eZ G
  /-- Nonlinear forward operator `F : X → Y`. -/
  F : X → Y
  /-- Domain of definition `DF ⊆ X` of `F`. -/
  DF : Set X
  /-- `F` is weak\*-to-weak sequentially continuous on `DF` (item (b)). -/
  weakStarToWeakCont_F : IsWeakStarToWeakSeqContOn eZ F DF
  /-- `DF` is sequentially weak\* closed in `X` (item (c)). -/
  seqWeakStarClosed_DF : IsSeqWeakStarClosed eZ DF
  /-- Exponent `r > 0` in the Tikhonov functional. -/
  r : ℝ
  /-- Strict positivity of `r`. -/
  r_pos : 0 < r
  /-- Exact solution `u†`. -/
  uDag : X
  /-- Exact right-hand side `f†`. -/
  fDag : Y
  /-- Operator equation `F u† = f†`. -/
  eq_u_dag : F uDag = fDag
  /-- `u†` lies in the interior of `DF` (item (e)). -/
  u_dag_mem_interior : uDag ∈ interior DF
  /-- Initial guess `ubar`. -/
  ubar : X
  /-- `ubar ∈ DF` (item (f)). -/
  ubar_mem_DF : ubar ∈ DF
  /-- `ubar ∈ range G = X₁` (item (f)). -/
  ubar_mem_range : ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)
  /-- Degree of ill-posedness `a > 0` (item (g)). -/
  a : ℝ
  /-- Lower nonlinearity/smoothing constant `c_a`. -/
  cA : ℝ
  /-- Upper nonlinearity/smoothing constant `c_b`. -/
  cB : ℝ
  /-- Radius `c₀` for the local upper bound Eq. (10) (`HKP_arxiv.tex:286-289`). -/
  c₀ : ℝ
  /-- Radius `c₁` for the local lower bound Eq. (11) (`HKP_arxiv.tex:294-297`). -/
  c₁ : ℝ
  /-- `a > 0` (item (g)). -/
  a_pos : 0 < a
  /-- `c_a > 0` (item (g)). -/
  c_a_pos : 0 < cA
  /-- `c_a ≤ c_b` (item (g)). -/
  c_a_le_c_b : cA ≤ cB
  /-- `c₀ > 0` (item (g)). -/
  c₀_pos : 0 < c₀
  /-- `c₁ > 0` (item (g)). -/
  c₁_pos : 0 < c₁
  /-- Local upper nonlinearity estimate Eq. (10) (item (g), `HKP_arxiv.tex:286-289`). -/
  norm_sub_le_upper : ∀ u ∈ DF, u ∈ LinearMap.range (G : X →ₗ[ℝ] X) →
    G.posTypeScaleNorm (-a) (u - uDag) ≤ c₀ →
    ‖F u - fDag‖ ≤ cB * G.posTypeScaleNorm (-a) (u - uDag)
  /-- Local lower nonlinearity estimate Eq. (11) (item (g), `HKP_arxiv.tex:294-297`). -/
  lower_le_norm_sub : ∀ u ∈ DF, u ∈ LinearMap.range (G : X →ₗ[ℝ] X) →
    ‖F u - fDag‖ ≤ c₁ →
    cA * G.posTypeScaleNorm (-a) (u - uDag) ≤ ‖F u - fDag‖

namespace MainAssumptions

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

/-- `u†` belongs to `DF` (from `u† ∈ interior DF`). -/
theorem u_dag_mem_DF (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) : A.uDag ∈ A.DF :=
  interior_subset A.u_dag_mem_interior

/-- `c_b > 0` from `0 < c_a ≤ c_b`. -/
theorem c_b_pos (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) : 0 < A.cB :=
  A.c_a_pos.trans_le A.c_a_le_c_b

/-- The positive-type constant `κ` is strictly positive. -/
theorem kappa_pos (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) : 0 < A.κ :=
  A.isPositiveType_G.pos

/-- The fractional power `G.posTypePow a` is injective. -/
theorem posTypePow_a_injective (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) :
    Function.Injective (A.G.posTypePow A.a) :=
  ContinuousLinearMap.posTypePow_injective_of_injective A.isPositiveType_G A.injective_G A.a_pos

/-- `ubar` lies in the scale-one submodule `G.posTypeScaleSubmodule 1`. -/
theorem ubar_mem_scaleOne (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) :
    A.ubar ∈ A.G.posTypeScaleSubmodule 1 := by
  rw [A.G.posTypeScaleSubmodule_one]
  exact A.ubar_mem_range

/-- Nonemptiness of `D = DF ∩ X₁` (Assumption 1, item (d)). -/
theorem D_nonempty (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) :
    (A.DF ∩ (A.G.posTypeScaleSubmodule 1 : Set X)).Nonempty :=
  ⟨A.ubar, A.ubar_mem_DF, A.ubar_mem_scaleOne⟩

/-- Rewriting `G.posTypeScaleNorm (-a) v` as `‖G.posTypePow a v‖`. -/
theorem scaleNorm_neg_a_eq (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) (v : X) :
    A.G.posTypeScaleNorm (-A.a) v = ‖A.G.posTypePow A.a v‖ :=
  A.G.posTypeScaleNorm_neg A.a_pos.le v

/-- Upper nonlinearity estimate Eq. (10) expressed via `G.posTypePow a`. -/
theorem norm_sub_le_upper_pow (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {u : X}
    (hu_DF : u ∈ A.DF) (hu_range : u ∈ LinearMap.range (A.G : X →ₗ[ℝ] X))
    (hsmall : ‖A.G.posTypePow A.a (u - A.uDag)‖ ≤ A.c₀) :
    ‖A.F u - A.fDag‖ ≤ A.cB * ‖A.G.posTypePow A.a (u - A.uDag)‖ := by
  rw [← A.scaleNorm_neg_a_eq] at hsmall ⊢
  exact A.norm_sub_le_upper u hu_DF hu_range hsmall

/-- Lower nonlinearity estimate Eq. (11) expressed via `G.posTypePow a`. -/
theorem lower_le_norm_sub_pow (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {u : X}
    (hu_DF : u ∈ A.DF) (hu_range : u ∈ LinearMap.range (A.G : X →ₗ[ℝ] X))
    (hsmall : ‖A.F u - A.fDag‖ ≤ A.c₁) :
    A.cA * ‖A.G.posTypePow A.a (u - A.uDag)‖ ≤ ‖A.F u - A.fDag‖ := by
  rw [← A.scaleNorm_neg_a_eq]
  exact A.lower_le_norm_sub u hu_DF hu_range hsmall

/-- **Well-posedness** under `MainAssumptions`: for every `α > 0` and `fδ : Y`, there exists a
Tikhonov minimizer `u ∈ DF ∩ range G`. -/
theorem exists_tikhonovMinimizer (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {α : ℝ}
    (hα : 0 < α) (fδ : Y) :
    ∃ u ∈ A.DF, u ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) ∧
      IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u :=
  Papers.arxiv_2305_00232.exists_tikhonovMinimizer eZ A.injective_G A.preadjoint_G
    A.seqWeakStarClosed_DF A.weakStarToWeakCont_F A.r_pos hα A.ubar_mem_DF A.ubar_mem_range fδ

/-- **Stability** under `MainAssumptions`: minimizers for converging data `f n → fδ` admit a
weakly\* convergent subsequence, and every weak\* cluster point is a minimizer for `fδ`. -/
theorem stability_tikhonovMinimizer (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {α : ℝ}
    (hα : 0 < α) {f : ℕ → Y} {fδ : Y} (hf : Filter.Tendsto f Filter.atTop (𝓝 fδ))
    {u : ℕ → X} (hu : ∀ n, IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar (f n) (u n)) :
    (∃ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ ∧ WeakStarTendsto eZ (u ∘ φ) u₀ ∧
      IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u₀) ∧
    (∀ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ → WeakStarTendsto eZ (u ∘ φ) u₀ →
      IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u₀) :=
  Papers.arxiv_2305_00232.stability_tikhonovMinimizer eZ A.injective_G A.preadjoint_G
    A.seqWeakStarClosed_DF A.weakStarToWeakCont_F A.r_pos hα A.ubar_mem_DF hf hu

/-- **Remark 2 (`HKP_arxiv.tex:316-321`, uniqueness in `D`)**: any solution `u ∈ DF ∩ range G` to
`F u = f†` coincides with `u†`. -/
theorem eq_of_mem_range (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ) {u : X}
    (hu_DF : u ∈ A.DF) (hu_range : u ∈ LinearMap.range (A.G : X →ₗ[ℝ] X))
    (hFu : A.F u = A.fDag) : u = A.uDag :=
  eq_of_lower_bound_of_mem_range A.posTypePow_a_injective A.c_a_pos A.c₁_pos
    (fun _ hv_DF hv_range hsmall ↦ A.lower_le_norm_sub_pow hv_DF hv_range hsmall)
    hu_DF hu_range hFu

/-- **Remark 2 (`HKP_arxiv.tex:316-321`, non-existence in `D` under oversmoothing)**: if
`u† ∉ range G`, then `F u = f†` has no solution in `DF ∩ range G`. -/
theorem not_exists_sol_of_not_mem_range (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag_not : A.uDag ∉ LinearMap.range (A.G : X →ₗ[ℝ] X)) :
    ¬ ∃ u ∈ A.DF, u ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) ∧ A.F u = A.fDag :=
  Papers.arxiv_2305_00232.not_exists_sol_of_lower_bound_of_not_mem_range A.posTypePow_a_injective
    A.c_a_pos A.c₁_pos
    (fun _ hv_DF hv_range hsmall ↦ A.lower_le_norm_sub_pow hv_DF hv_range hsmall)
    hu_dag_not

end MainAssumptions

end MainAssumptions

section Parameters

/-- The scaling exponent `κ = 1 / (r * (a + 1))` from Eq. (12) (`HKP_arxiv.tex:362-365`) of
`arXiv:2305.00232v1`. -/
def kappaParam (r a : ℝ) : ℝ :=
  1 / (r * (a + 1))

/-- Definitional unfolding of `kappaParam`. -/
theorem kappaParam_def (r a : ℝ) : kappaParam r a = 1 / (r * (a + 1)) := by
  rw [kappaParam]

/-- Positivity of `kappaParam r a` when `0 < r` and `0 < a`. -/
theorem kappaParam_pos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) : 0 < kappaParam r a := by
  rw [kappaParam_def]
  positivity

/-- Fundamental relation `kappaParam r a * (a + 1) = 1 / r` when `0 < r` and `0 < a`. -/
theorem kappaParam_mul_add_one {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    kappaParam r a * (a + 1) = 1 / r := by
  rw [kappaParam_def]
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [hr.ne', ha1]

/-- Key exponent identity `kappaParam r a * a - 1 / r = -kappaParam r a` used in Section 7.5. -/
theorem kappaParam_mul_a_sub_inv {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    kappaParam r a * a - 1 / r = -kappaParam r a := by
  rw [← kappaParam_mul_add_one hr ha]
  ring

/-- Exponent cancellation identity `a / (r * (a + 1)) = kappaParam r a * a`. -/
theorem kappaParam_mul_a_mul_r_eq_div {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    kappaParam r a * a = (1 / r) * (a / (a + 1)) := by
  rw [kappaParam_def]
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [hr.ne', ha1]

/-- Exponent cancellation identity `(1 / r) * (a / (a + 1)) = kappaParam r a * a`. -/
theorem inv_r_mul_a_div_add_one (r a : ℝ) :
    (1 / r) * (a / (a + 1)) = kappaParam r a * a := by
  rw [kappaParam_def, one_div, one_div, mul_inv, div_eq_mul_inv]
  ring

/-- The `ℓ^r` triangle constant `e_r` from Eq. (14) (`HKP_arxiv.tex:457-463`): `1` for `r ≥ 1`,
and `2 ^ (-1 + 1 / r)` for `r < 1`. -/
def erConst (r : ℝ) : ℝ :=
  if 1 ≤ r then 1 else (2 : ℝ) ^ (-1 + 1 / r)

/-- Definitional unfolding of `erConst`. -/
theorem erConst_def (r : ℝ) :
    erConst r = if 1 ≤ r then 1 else (2 : ℝ) ^ (-1 + 1 / r) := by
  rw [erConst]

/-- Evaluation of `erConst r` when `1 ≤ r`. -/
@[simp, grind =]
theorem erConst_of_one_le {r : ℝ} (hr : 1 ≤ r) : erConst r = 1 := by
  rw [erConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Evaluation of `erConst r` when `r < 1`. -/
@[simp, grind =]
theorem erConst_of_lt_one {r : ℝ} (hr : r < 1) : erConst r = (2 : ℝ) ^ (-1 + 1 / r) := by
  rw [erConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]

/-- Strict positivity of `erConst r` for all `r : ℝ`. -/
theorem erConst_pos (r : ℝ) : 0 < erConst r := by
  rw [erConst_def]
  split_ifs
  · exact one_pos
  · positivity

/-- Lower bound `1 ≤ erConst r` for `0 < r`. -/
theorem one_le_erConst {r : ℝ} (hr : 0 < r) : 1 ≤ erConst r := by
  by_cases h1 : 1 ≤ r
  · rw [erConst_of_one_le h1]
  · have hlt : r < 1 := not_le.mp h1
    rw [erConst_of_lt_one hlt]
    have hexp : 0 ≤ -1 + 1 / r := by
      have : 1 ≤ 1 / r := (one_le_div hr).mpr hlt.le
      linarith
    exact Real.one_le_rpow one_le_two hexp

/-- Quasi-triangle inequality for `(x ^ r + y ^ r) ^ (1 / r)`: for `0 ≤ x`, `0 ≤ y`, and `0 < r`,
`(x ^ r + y ^ r) ^ (1 / r) ≤ erConst r * (x + y)`. -/
theorem rpow_add_rpow_inv_le_erConst {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ r + y ^ r) ^ (1 / r) ≤ erConst r * (x + y) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hsum0 | hsum_pos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, hr.ne']
  · by_cases h1 : 1 ≤ r
    · rw [erConst_of_one_le h1, one_mul]
      have hx_le : x / (x + y) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      have hy_le : y / (x + y) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      have hxr : (x / (x + y)) ^ r ≤ x / (x + y) :=
        Real.rpow_le_self_of_le_one (div_nonneg hx hsum_pos.le) hx_le h1
      have hyr : (y / (x + y)) ^ r ≤ y / (x + y) :=
        Real.rpow_le_self_of_le_one (div_nonneg hy hsum_pos.le) hy_le h1
      have hsum_r : (x / (x + y)) ^ r + (y / (x + y)) ^ r ≤ 1 := by
        calc (x / (x + y)) ^ r + (y / (x + y)) ^ r
            ≤ x / (x + y) + y / (x + y) := add_le_add hxr hyr
          _ = 1 := by field_simp [hsum_pos.ne']
      have hdiv_rpow : (x ^ r + y ^ r) / (x + y) ^ r ≤ 1 := by
        rw [Real.div_rpow hx hsum_pos.le, Real.div_rpow hy hsum_pos.le] at hsum_r
        simpa only [add_div] using hsum_r
      have hle_pow : x ^ r + y ^ r ≤ (x + y) ^ r :=
        (div_le_one (Real.rpow_pos_of_pos hsum_pos r)).mp hdiv_rpow
      have hrpow := Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r))
        hle_pow (div_nonneg zero_le_one hr.le)
      rwa [← Real.rpow_mul hsum_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one] at hrpow
    · have hlt : r < 1 := not_le.mp h1
      rw [erConst_of_lt_one hlt]
      have hconc := Real.concaveOn_rpow hr.le hlt.le
      have hj : (1 / 2 : ℝ) • (x ^ r) + (1 / 2 : ℝ) • (y ^ r) ≤
          ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ^ r :=
        hconc.2 hx hy (by norm_num) (by norm_num) (by norm_num)
      have hmid : x ^ r + y ^ r ≤ (2 : ℝ) ^ (1 - r) * (x + y) ^ r := by
        have hj' : (x ^ r + y ^ r) / 2 ≤ ((x + y) / 2) ^ r := by
          have hl : (x ^ r + y ^ r) / 2 = (1 / 2 : ℝ) • (x ^ r) + (1 / 2 : ℝ) • (y ^ r) := by
            rw [smul_eq_mul, smul_eq_mul]
            ring
          have hr_eq : (x + y) / 2 = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
            rw [smul_eq_mul, smul_eq_mul]
            ring
          rw [hl, hr_eq]
          exact hj
        have hj'' : x ^ r + y ^ r ≤ 2 * ((x + y) / 2) ^ r := by linarith
        calc x ^ r + y ^ r
            ≤ 2 * ((x + y) / 2) ^ r := hj''
          _ = 2 * ((x + y) ^ r / (2 : ℝ) ^ r) := by
              rw [Real.div_rpow hsum_pos.le zero_le_two]
          _ = ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ r) * (x + y) ^ r := by
              rw [Real.rpow_one]
              ring
          _ = (2 : ℝ) ^ (1 - r) * (x + y) ^ r := by
              rw [Real.rpow_sub zero_lt_two]
      have hle_pow := Real.rpow_le_rpow
        (add_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r))
        hmid (div_nonneg zero_le_one hr.le)
      calc (x ^ r + y ^ r) ^ (1 / r)
          ≤ ((2 : ℝ) ^ (1 - r) * (x + y) ^ r) ^ (1 / r) := hle_pow
        _ = ((2 : ℝ) ^ (1 - r)) ^ (1 / r) * ((x + y) ^ r) ^ (1 / r) :=
            Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hsum_pos.le _)
        _ = (2 : ℝ) ^ (-1 + 1 / r) * (x + y) := by
            rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul hsum_pos.le,
              mul_one_div_cancel hr.ne', Real.rpow_one]
            congr 2
            field_simp [hr.ne']
            ring

end Parameters

end Papers.arxiv_2305_00232
