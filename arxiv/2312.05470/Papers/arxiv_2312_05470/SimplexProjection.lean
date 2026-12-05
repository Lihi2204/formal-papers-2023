/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2312_05470.WeightedSpace
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weighted Simplex Projection, Pythagorean Bound, KKT Bridge, and Water-Filling Algorithm

Formalizes the `π`-norm projection `proj(q)` onto the probability simplex
`Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)`, its Pythagorean
non-expansiveness inequality, the uniform-weight bridge to
`Optimization.projSimplex`, the KKT and quadratic programming characterization
(`supplement.tex` §C ), the `O(n log n)` water-filling algorithm with its threshold sign proof,
and a concrete `Fin 3` witness.

## Source correspondence

* `main.tex`:
  - §3 (, lines 398–402): `piSimplexProj`, `piNorm_sub_piSimplexProj_le`.
  - §4 (, lines 615–625): `piNorm_piSimplexProj_sub_le`.
* `supplement.tex`:
  - §C (, lines 369–387): `IsSimplexKKT`, `isQPPrimalOpt_simplexQP_iff`,
    `piSimplexProj_iff_isSimplexKKT`.
  - §C (, lines 389–475): `sortingEquiv`, `waterFillThreshold`,
    `waterFillEll`, `waterFillMu`, `waterFillProj`, `waterFillThreshold_sign_of_isSimplexKKT`,
    `alg_projection_eq_piSimplexProj`, `piSimplexProj_fin_three_witness`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_05470

/-! ### 1. Weighted Simplex Projection and Pythagorean Non-Expansiveness -/

section WeightedSimplexProjection

/-- The whitened probability simplex `Π⁻¹/² Δ_ι` is convex in `EuclideanSpace ℝ ι`. -/
theorem piWhiten_stdSimplex_convex {ι : Type*} (π : ι → ℝ) :
    Convex ℝ (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) :=
  (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι).linear_image (piWhiten π)

/-- On a finite index type, the whitened probability simplex `Π⁻¹/² Δ_ι` is compact. -/
theorem piWhiten_stdSimplex_isCompact {ι : Type*} [Finite ι] (π : ι → ℝ) :
    IsCompact (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) := by
  cases nonempty_fintype ι
  exact (isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous).image
    (piWhiten π).continuous_of_finiteDimensional

/-- On a finite index type, the whitened probability simplex `Π⁻¹/² Δ_ι` is complete. -/
theorem piWhiten_stdSimplex_isComplete {ι : Type*} [Finite ι] (π : ι → ℝ) :
    IsComplete (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) :=
  (piWhiten_stdSimplex_isCompact π).isComplete

/-- On a nonempty finite index type, the whitened probability simplex `Π⁻¹/² Δ_ι` is nonempty. -/
theorem piWhiten_stdSimplex_nonempty {ι : Type*} [Finite ι] [Nonempty ι] (π : ι → ℝ) :
    (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)).Nonempty := by
  cases nonempty_fintype ι
  exact ⟨piWhiten π ⇑(Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ ι).weights,
    Set.mem_image_of_mem _ (Set.mem_range_self _)⟩

variable {ι : Type*} [Fintype ι]

/-- The `π`-weighted Euclidean projection of `q : ι → ℝ` onto `Δ_ι`,
constructed via whitening onto `Π⁻¹/² Δ_ι` and unwhitening `GameTheory.hilbertProjection`. -/
def piSimplexProj [Nonempty ι] (π : ι → ℝ) (_hπ : ∀ i, 0 < π i) (q : ι → ℝ) : ι → ℝ :=
  piUnwhiten π (GameTheory.hilbertProjection
    (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
    (piWhiten_stdSimplex_nonempty π) (piWhiten_stdSimplex_isComplete π)
    (piWhiten_stdSimplex_convex π) (piWhiten π q))

/-- Definitional unfolding of `piSimplexProj`. -/
theorem piSimplexProj_def [Nonempty ι] (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (q : ι → ℝ) :
    piSimplexProj π hπ q = piUnwhiten π (GameTheory.hilbertProjection
      (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
      (piWhiten_stdSimplex_nonempty π) (piWhiten_stdSimplex_isComplete π)
      (piWhiten_stdSimplex_convex π) (piWhiten π q)) := by rfl

/-- Applying `Π⁻¹/²` to `piSimplexProj π hπ q` recovers `GameTheory.hilbertProjection`. -/
theorem piWhiten_piSimplexProj [Nonempty ι] (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (q : ι → ℝ) :
    piWhiten π (piSimplexProj π hπ q) = GameTheory.hilbertProjection
      (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
      (piWhiten_stdSimplex_nonempty π) (piWhiten_stdSimplex_isComplete π)
      (piWhiten_stdSimplex_convex π) (piWhiten π q) := by
  rw [piSimplexProj_def, piWhiten_piUnwhiten hπ]

/-- The weighted simplex projection `piSimplexProj π hπ q` belongs to the standard simplex. -/
theorem piSimplexProj_mem [Nonempty ι] (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (q : ι → ℝ) :
    piSimplexProj π hπ q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) := by
  have hmem := GameTheory.hilbertProjection_mem
    (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
    (piWhiten_stdSimplex_nonempty π) (piWhiten_stdSimplex_isComplete π)
    (piWhiten_stdSimplex_convex π) (piWhiten π q)
  rw [← piWhiten_piSimplexProj π hπ q] at hmem
  rcases hmem with ⟨a, ha, heq⟩
  exact (piWhiten_bijective hπ).1 heq ▸ ha

/-- Every coordinate of `piSimplexProj π hπ q` is nonnegative. -/
theorem piSimplexProj_nonneg [Nonempty ι] (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (q : ι → ℝ) (i : ι) :
    0 ≤ piSimplexProj π hπ q i :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp (piSimplexProj_mem π hπ q)).1 i
/-- The coordinates of `piSimplexProj π hπ q` sum to `1`. -/
theorem sum_piSimplexProj [Nonempty ι] (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (q : ι → ℝ) :
    ∑ i, piSimplexProj π hπ q i = 1 :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp (piSimplexProj_mem π hπ q)).2

/-- Obtuse-angle variational inequality characterizing `piSimplexProj` in `⟨·, ·⟩_π`. -/
theorem piInner_sub_piSimplexProj_nonpos [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (q : ι → ℝ) {a : ι → ℝ}
    (ha : a ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) :
    piInner π (q - piSimplexProj π hπ q) (a - piSimplexProj π hπ q) ≤ 0 := by
  rw [← inner_piWhiten fun i ↦ (hπ i).le, map_sub, map_sub, piWhiten_piSimplexProj]
  exact GameTheory.inner_hilbertProjection_le_zero (piWhiten_stdSimplex_nonempty π)
    (piWhiten_stdSimplex_isComplete π) (piWhiten_stdSimplex_convex π)
    (piWhiten π q) (Set.mem_image_of_mem _ ha)

/-- Unique variational-inequality characterization of `piSimplexProj π hπ q`. -/
theorem eq_piSimplexProj_iff [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {q p : ι → ℝ} :
    p = piSimplexProj π hπ q ↔
      p ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) ∧
      ∀ a ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights),
        piInner π (q - p) (a - p) ≤ 0 := by
  have hle : ∀ i, 0 ≤ π i := fun i ↦ (hπ i).le
  rw [← (piWhiten_bijective hπ).1.eq_iff, piWhiten_piSimplexProj,
    GameTheory.eq_hilbertProjection_iff (piWhiten_stdSimplex_nonempty π)
      (piWhiten_stdSimplex_isComplete π) (piWhiten_stdSimplex_convex π)]
  refine ⟨fun ⟨⟨a, ha, ha_eq⟩, hvi⟩ ↦ ⟨(piWhiten_bijective hπ).1 ha_eq ▸ ha, fun b hb ↦ ?_⟩,
    fun ⟨hp, hvi⟩ ↦ ⟨Set.mem_image_of_mem _ hp, ?_⟩⟩
  · rw [← inner_piWhiten hle, map_sub, map_sub]
    exact hvi (piWhiten π b) (Set.mem_image_of_mem _ hb)
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_sub, ← map_sub, inner_piWhiten hle]
    exact hvi a ha

/-- Points already in the standard simplex are fixed by `piSimplexProj`. -/
@[simp]
theorem piSimplexProj_eq_self [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {q : ι → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) :
    piSimplexProj π hπ q = q := by
  rw [piSimplexProj_def, GameTheory.hilbertProjection_eq_self (piWhiten_stdSimplex_nonempty π)
      (piWhiten_stdSimplex_isComplete π) (piWhiten_stdSimplex_convex π)
      (Set.mem_image_of_mem _ hq), piUnwhiten_piWhiten hπ]

/-- Idempotence of the weighted simplex projection `piSimplexProj`. -/
@[simp]
theorem piSimplexProj_idem [Nonempty ι] (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (q : ι → ℝ) :
    piSimplexProj π hπ (piSimplexProj π hπ q) = piSimplexProj π hπ q :=
  piSimplexProj_eq_self hπ (piSimplexProj_mem π hπ q)

/-- Exact argmin optimality characterization: `piSimplexProj π hπ q`
minimizes `a ↦ piNorm π (a - q)` over the standard simplex. -/
theorem piNorm_sub_piSimplexProj_le [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (q : ι → ℝ)
    {a : ι → ℝ} (ha : a ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) :
    piNorm π (piSimplexProj π hπ q - q) ≤ piNorm π (a - q) := by
  have hle : ∀ i, 0 ≤ π i := fun i ↦ (hπ i).le
  rw [← norm_piWhiten hle, ← norm_piWhiten hle, map_sub, map_sub, norm_sub_rev,
    norm_sub_rev (piWhiten π a), piWhiten_piSimplexProj,
    GameTheory.norm_sub_hilbertProjection_eq_iInf]
  let S := piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    (⟨piWhiten π a, Set.mem_image_of_mem _ ha⟩ : S)

/-- **Pythagorean / non-expansiveness inequality**: for every
`a ∈ Δ_ι` and `q : ι → ℝ`, `‖proj(q) - a‖_π ≤ ‖q - a‖_π`. -/
theorem piNorm_piSimplexProj_sub_le [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {a : ι → ℝ}
    (ha : a ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) (q : ι → ℝ) :
    piNorm π (piSimplexProj π hπ q - a) ≤ piNorm π (q - a) := by
  have hle : ∀ i, 0 ≤ π i := fun i ↦ (hπ i).le
  have hvi : ⟪piWhiten π q - piWhiten π (piSimplexProj π hπ q),
      piWhiten π a - piWhiten π (piSimplexProj π hπ q)⟫_ℝ ≤ 0 := by
    rw [← map_sub, ← map_sub, inner_piWhiten hle]
    exact piInner_sub_piSimplexProj_nonpos hπ q ha
  rw [← norm_piWhiten hle, ← norm_piWhiten hle, map_sub, map_sub]
  set p := piWhiten π (piSimplexProj π hπ q)
  set z := piWhiten π q
  set y := piWhiten π a
  have hsq : ‖z - y‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, y - p⟫_ℝ + ‖p - y‖ ^ 2 := by
    have h1 : z - y = (z - p) + (p - y) := by abel
    have h2 : p - y = -(y - p) := by abel
    rw [h1, norm_add_sq_real, h2, inner_neg_right]; ring
  have hle_sq : ‖p - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith [sq_nonneg ‖z - p‖]
  nlinarith [norm_nonneg (p - y), norm_nonneg (z - y)]

/-- Firm non-expansiveness of `piSimplexProj` in `⟨·, ·⟩_π`. -/
theorem piNorm_piSimplexProj_sub_sq_le_piInner [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (q₁ q₂ : ι → ℝ) :
    piNorm π (piSimplexProj π hπ q₁ - piSimplexProj π hπ q₂) ^ 2 ≤
      piInner π (q₁ - q₂) (piSimplexProj π hπ q₁ - piSimplexProj π hπ q₂) := by
  have hle : ∀ i, 0 ≤ π i := fun i ↦ (hπ i).le
  rw [← norm_piWhiten hle, ← inner_piWhiten hle, map_sub, map_sub,
    piWhiten_piSimplexProj, piWhiten_piSimplexProj]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner (piWhiten_stdSimplex_nonempty π)
    (piWhiten_stdSimplex_isComplete π) (piWhiten_stdSimplex_convex π)
    (piWhiten π q₁) (piWhiten π q₂)

/-- `1`-Lipschitz non-expansiveness of `piSimplexProj` with respect to `piNorm π`. -/
theorem piNorm_piSimplexProj_sub_piSimplexProj_le [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (q₁ q₂ : ι → ℝ) :
    piNorm π (piSimplexProj π hπ q₁ - piSimplexProj π hπ q₂) ≤ piNorm π (q₁ - q₂) := by
  have hle : ∀ i, 0 ≤ π i := fun i ↦ (hπ i).le
  rw [← norm_piWhiten hle, ← norm_piWhiten hle, map_sub, map_sub,
    piWhiten_piSimplexProj, piWhiten_piSimplexProj]
  simpa [dist_eq_norm] using (GameTheory.lipschitzWith_one_hilbertProjection
    (piWhiten π '' Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
    (piWhiten_stdSimplex_nonempty π) (piWhiten_stdSimplex_isComplete π)
    (piWhiten_stdSimplex_convex π)).dist_le_mul (piWhiten π q₁) (piWhiten π q₂)

end WeightedSimplexProjection

/-! ### 2. Uniform-Weight Bridge and QP / KKT Characterization -/

section UniformBridgeAndKKT

section QPData
variable {κ : Type*}

/-- Diagonal Hessian `Π⁻¹` for the quadratic program formulation of `piSimplexProj`. -/
def simplexQPHessian [DecidableEq κ] (π : κ → ℝ) : Matrix κ κ ℝ := Matrix.diagonal fun i ↦ (π i)⁻¹
/-- Definitional unfolding of `simplexQPHessian`. -/
theorem simplexQPHessian_def [DecidableEq κ] (π : κ → ℝ) :
    simplexQPHessian π = Matrix.diagonal fun i ↦ (π i)⁻¹ := by rfl
/-- Linear gradient vector `-Π⁻¹ w` for the quadratic program formulation of `piSimplexProj`. -/
def simplexQPGrad (π w : κ → ℝ) : κ → ℝ := fun i ↦ -(w i / π i)
/-- Definitional unfolding of `simplexQPGrad`. -/
theorem simplexQPGrad_def (π w : κ → ℝ) : simplexQPGrad π w = fun i ↦ -(w i / π i) := by rfl
/-- Linear inequality matrix encoding `-q ≤ 0`, `1ᵀ q ≤ 1`, and `-1ᵀ q ≤ -1`. -/
def simplexQPConstraint (κ : Type*) [DecidableEq κ] : Matrix (κ ⊕ Fin 2) κ ℝ :=
  Matrix.of fun k j ↦ match k with
    | Sum.inl i => if i = j then -1 else 0
    | Sum.inr 0 => 1
    | Sum.inr 1 => -1
/-- Definitional unfolding of `simplexQPConstraint`. -/
theorem simplexQPConstraint_def [DecidableEq κ] :
    simplexQPConstraint κ = Matrix.of fun k j ↦ match k with
      | Sum.inl i => if i = j then -1 else 0
      | Sum.inr 0 => 1
      | Sum.inr 1 => -1 := by rfl
/-- Right-hand side vector for `simplexQPConstraint`. -/
def simplexQPRHS (κ : Type*) : κ ⊕ Fin 2 → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun k ↦ if k = 0 then 1 else -1)
/-- Definitional unfolding of `simplexQPRHS`. -/
theorem simplexQPRHS_def :
    simplexQPRHS κ = Sum.elim (fun _ ↦ 0) (fun k ↦ if k = 0 then 1 else -1) := by rfl

/-- When `∀ i, 0 < π i`, `simplexQPHessian π` is positive definite. -/
theorem simplexQPHessian_posDef [Finite κ] [DecidableEq κ] {π : κ → ℝ} (hπ : ∀ i, 0 < π i) :
    (simplexQPHessian π).PosDef := by
  cases nonempty_fintype κ
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [simplexQPHessian_def, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hterm : ∀ j, star x j * (simplexQPHessian π *ᵥ x) j = (π j)⁻¹ * x j ^ 2 := fun j ↦ by
      simp [simplexQPHessian_def, Matrix.mulVec_diagonal]; ring
    simp only [dotProduct, hterm]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hπ j).le) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (inv_pos.mpr (hπ i₀)) (sq_pos_of_ne_zero hi₀)⟩
end QPData
variable {ι : Type*} [Fintype ι]
private lemma piInner_const_eq_inner_div {c : ℝ} (a b : ι → ℝ) :
    piInner (fun _ ↦ c) a b = ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ / c := by
  simp only [piInner_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `π = fun _ ↦ c` (`0 < c`) is constant, `piSimplexProj` coincides with
`Optimization.projSimplex`. -/
theorem piSimplexProj_const_eq_projSimplex [Nonempty ι] {c : ℝ} (hc : 0 < c) (q : ι → ℝ) :
    piSimplexProj (fun _ ↦ c) (fun _ ↦ hc) q =
      (Optimization.projSimplex (WithLp.toLp 2 q)).ofLp := by
  symm; rw [eq_piSimplexProj_iff (fun _ ↦ hc)]
  have hmem := Optimization.mem_stdSimplex_iff.mp (Optimization.projSimplex_mem (WithLp.toLp 2 q))
  refine ⟨Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr hmem, fun a ha ↦ ?_⟩
  have hvi := Optimization.inner_sub_projSimplex_nonpos (WithLp.toLp 2 q)
    (Optimization.mem_stdSimplex_iff.mpr
      (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp ha))
  rw [piInner_const_eq_inner_div]
  exact div_nonpos_of_nonpos_of_nonneg hvi hc.le

/-- First-order KKT optimality conditions `\eqref{eq:kkt-lag}`–`\eqref{eq:kkt-eq}` for the
`π`-weighted simplex projection of `w` onto `Δ_ι`. -/
def IsSimplexKKT (π w q β : ι → ℝ) (mu : ℝ) : Prop :=
  (∀ i, (q i - w i) / π i - β i - mu = 0) ∧
    (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, q i * β i = 0) ∧ ∑ i, q i = 1

/-- Definitional unfolding of `IsSimplexKKT`. -/
theorem isSimplexKKT_def (π w q β : ι → ℝ) (mu : ℝ) :
    IsSimplexKKT π w q β mu =
      ((∀ i, (q i - w i) / π i - β i - mu = 0) ∧
        (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, q i * β i = 0) ∧ ∑ i, q i = 1) := by rfl

/-- Characterization of `IsSimplexKKT`. -/
@[simp, grind =]
theorem isSimplexKKT_iff {π w q β : ι → ℝ} {mu : ℝ} :
    IsSimplexKKT π w q β mu ↔
      (∀ i, (q i - w i) / π i - β i - mu = 0) ∧
        (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, q i * β i = 0) ∧ ∑ i, q i = 1 := Iff.rfl

theorem IsSimplexKKT.stationarity {π w q β : ι → ℝ} {mu : ℝ}
    (h : IsSimplexKKT π w q β mu) (i : ι) : (q i - w i) / π i - β i - mu = 0 := h.1 i
theorem IsSimplexKKT.nonneg {π w q β : ι → ℝ} {mu : ℝ}
    (h : IsSimplexKKT π w q β mu) (i : ι) : 0 ≤ q i := h.2.1 i
theorem IsSimplexKKT.beta_nonneg {π w q β : ι → ℝ} {mu : ℝ}
    (h : IsSimplexKKT π w q β mu) (i : ι) : 0 ≤ β i := h.2.2.1 i
theorem IsSimplexKKT.comp_slack {π w q β : ι → ℝ} {mu : ℝ}
    (h : IsSimplexKKT π w q β mu) (i : ι) : q i * β i = 0 := h.2.2.2.1 i
theorem IsSimplexKKT.sum_eq_one {π w q β : ι → ℝ} {mu : ℝ}
    (h : IsSimplexKKT π w q β mu) : ∑ i, q i = 1 := h.2.2.2.2

private lemma mulVec_simplexQPConstraint_inl [DecidableEq ι] (q : ι → ℝ) (i : ι) :
    (simplexQPConstraint ι *ᵥ q) (Sum.inl i) = -q i := by
  simp [simplexQPConstraint_def, Matrix.mulVec, dotProduct]
private lemma mulVec_simplexQPConstraint_zero [DecidableEq ι] (q : ι → ℝ) :
    (simplexQPConstraint ι *ᵥ q) (Sum.inr 0) = ∑ j, q j := by
  simp [simplexQPConstraint_def, Matrix.mulVec, dotProduct]
private lemma mulVec_simplexQPConstraint_one [DecidableEq ι] (q : ι → ℝ) :
    (simplexQPConstraint ι *ᵥ q) (Sum.inr 1) = -∑ j, q j := by
  simp [simplexQPConstraint_def, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma transpose_mulVec_simplexQPConstraint [DecidableEq ι]
    (lam : ι ⊕ Fin 2 → ℝ) (j : ι) :
    ((simplexQPConstraint ι)ᵀ *ᵥ lam) j = -lam (Sum.inl j) + lam (Sum.inr 0) - lam (Sum.inr 1) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, simplexQPConstraint_def, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_one_mul, one_mul]
  ring

/-- QP feasibility under `(simplexQPConstraint ι, simplexQPRHS ι)` is equivalent to membership
in the standard probability simplex. -/
theorem isQPFeasible_simplexQP_iff [DecidableEq ι] {q : ι → ℝ} :
    Optimization.IsQPFeasible (simplexQPConstraint ι) (simplexQPRHS ι) q ↔
      q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) := by
  rw [Optimization.isQPFeasible_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff,
    Sum.forall, Fin.forall_fin_two]
  simp only [mulVec_simplexQPConstraint_inl, mulVec_simplexQPConstraint_zero,
    mulVec_simplexQPConstraint_one, simplexQPRHS_def, Sum.elim_inl, Sum.elim_inr,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, neg_nonpos, neg_le_neg_iff]
  exact ⟨fun ⟨h0, hle, hge⟩ ↦ ⟨h0, le_antisymm hle hge⟩, fun ⟨h0, heq⟩ ↦ ⟨h0, heq.le, heq.ge⟩⟩

/-- Exact identity relating `Optimization.qpObj` to `(1 / 2) * ⟨q - w, q - w⟩_π`. -/
theorem qpObj_simplexQP_eq_half_piInner [DecidableEq ι] (π w q : ι → ℝ) :
    Optimization.qpObj (simplexQPHessian π) (simplexQPGrad π w) q +
        (1 / 2 : ℝ) * piInner π w w = (1 / 2 : ℝ) * piInner π (q - w) (q - w) := by
  simp only [Optimization.qpObj_def, simplexQPHessian_def, simplexQPGrad_def, piInner_def,
    dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Exact identity relating `Optimization.qpObj` to `(1 / 2) * ‖q - w‖_π ^ 2`. -/
theorem qpObj_simplexQP_eq [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (w q : ι → ℝ) :
    Optimization.qpObj (simplexQPHessian π) (simplexQPGrad π w) q +
        (1 / 2 : ℝ) * piInner π w w = (1 / 2 : ℝ) * piNorm π (q - w) ^ 2 := by
  rw [piNorm_sq hπ, qpObj_simplexQP_eq_half_piInner]

/-- Global primal optimality of the simplex QP is equivalent to `q = piSimplexProj π hπ w`. -/
theorem isQPPrimalOpt_simplexQP_iff [Nonempty ι] [DecidableEq ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (w q : ι → ℝ) :
    Optimization.IsQPPrimalOpt (simplexQPHessian π) (simplexQPGrad π w)
      (simplexQPConstraint ι) (simplexQPRHS ι) q ↔ q = piSimplexProj π hπ w := by
  have hle : ∀ i, 0 ≤ π i := fun i ↦ (hπ i).le
  have hpOpt : Optimization.IsQPPrimalOpt (simplexQPHessian π) (simplexQPGrad π w)
      (simplexQPConstraint ι) (simplexQPRHS ι) (piSimplexProj π hπ w) := by
    rw [Optimization.isQPPrimalOpt_iff]
    refine ⟨isQPFeasible_simplexQP_iff.mpr (piSimplexProj_mem π hπ w), fun a ha ↦ ?_⟩
    have hnorm := piNorm_sub_piSimplexProj_le hπ w (isQPFeasible_simplexQP_iff.mp ha)
    have hsq := pow_le_pow_left₀ (piNorm_nonneg _ _) hnorm 2
    linarith [qpObj_simplexQP_eq hle w (piSimplexProj π hπ w), qpObj_simplexQP_eq hle w a]
  exact ⟨fun hq ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef (simplexQPHessian_posDef hπ) hq hpOpt,
    fun hq ↦ hq ▸ hpOpt⟩

private lemma isQPKKT_of_isSimplexKKT [DecidableEq ι] {π w q β : ι → ℝ} {mu : ℝ}
    (hkkt : IsSimplexKKT π w q β mu) :
    Optimization.IsQPKKT (simplexQPHessian π) (simplexQPGrad π w)
      (simplexQPConstraint ι) (simplexQPRHS ι) q
      (Sum.elim β (fun k ↦ if k = 0 then max (-mu) 0 else max mu 0)) := by
  refine Optimization.isQPKKT_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact isQPFeasible_simplexQP_iff.mpr
      (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hkkt.nonneg, hkkt.sum_eq_one⟩)
  · rintro (i | k)
    · exact hkkt.beta_nonneg i
    · fin_cases k <;> simp
  · rintro (i | k)
    · simp [mulVec_simplexQPConstraint_inl, simplexQPRHS_def, mul_comm, hkkt.comp_slack i]
    · fin_cases k <;> simp [mulVec_simplexQPConstraint_zero, mulVec_simplexQPConstraint_one,
        simplexQPRHS_def, hkkt.sum_eq_one]
  · ext j
    simp only [Pi.add_apply, Pi.zero_apply, simplexQPGrad_def, simplexQPHessian_def,
      Matrix.mulVec_diagonal, transpose_mulVec_simplexQPConstraint, Sum.elim_inr,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, Sum.elim_inl]
    have hstat := hkkt.stationarity j
    have hdiv : (q j - w j) / π j = -(w j / π j) + (π j)⁻¹ * q j := by ring
    have hmu : max mu 0 - max (-mu) 0 = mu := by
      rcases le_total mu 0 with h | h <;> simp [h, le_neg.mpr, neg_le.mp]
    linarith

/-- Existence of simplex KKT multipliers `(β, μ)` is equivalent to existence of QP KKT
multipliers for `(simplexQPHessian π, simplexQPGrad π w, simplexQPConstraint ι, simplexQPRHS ι)`. -/
theorem exists_isSimplexKKT_iff_exists_isQPKKT [DecidableEq ι] (π w q : ι → ℝ) :
    (∃ (β : ι → ℝ) (mu : ℝ), IsSimplexKKT π w q β mu) ↔
      ∃ lam : ι ⊕ Fin 2 → ℝ, Optimization.IsQPKKT (simplexQPHessian π) (simplexQPGrad π w)
        (simplexQPConstraint ι) (simplexQPRHS ι) q lam := by
  refine ⟨fun ⟨β, mu, hkkt⟩ ↦ ⟨_, isQPKKT_of_isSimplexKKT hkkt⟩, fun ⟨lam, hkkt⟩ ↦ ?_⟩
  have hmem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp
    (isQPFeasible_simplexQP_iff.mp hkkt.feasible)
  refine ⟨fun i ↦ lam (Sum.inl i), lam (Sum.inr 1) - lam (Sum.inr 0),
    ⟨fun i ↦ ?_, hmem.1, fun i ↦ hkkt.lam_nonneg (Sum.inl i), fun i ↦ ?_, hmem.2⟩⟩
  · have hst := congr_fun hkkt.stationarity i
    simp only [Pi.add_apply, Pi.zero_apply, simplexQPGrad_def, simplexQPHessian_def,
      Matrix.mulVec_diagonal, transpose_mulVec_simplexQPConstraint] at hst
    linarith [show (q i - w i) / π i = -(w i / π i) + (π i)⁻¹ * q i by ring]
  · have hcs := hkkt.comp_slack (Sum.inl i)
    simp only [mulVec_simplexQPConstraint_inl, simplexQPRHS_def, Sum.elim_inl, sub_zero,
      mul_neg, neg_eq_zero] at hcs
    linarith

/-- Necessary and sufficient KKT characterization (`supplement.tex:377-387`): `q` is the
`π`-weighted simplex projection of `w` if and only if `(q, β, μ)` satisfies `IsSimplexKKT`. -/
theorem piSimplexProj_iff_isSimplexKKT [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (w q : ι → ℝ) :
    q = piSimplexProj π hπ w ↔ ∃ (β : ι → ℝ) (mu : ℝ), IsSimplexKKT π w q β mu := by
  classical
  rw [← isQPPrimalOpt_simplexQP_iff hπ w q,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT (simplexQPHessian_posDef hπ).posSemidef,
    ← exists_isSimplexKKT_iff_exists_isQPKKT]

/-- Any solution of the KKT conditions `IsSimplexKKT π w q β mu` equals `piSimplexProj π hπ w`. -/
theorem eq_piSimplexProj_of_isSimplexKKT [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {w q β : ι → ℝ} {mu : ℝ} (hkkt : IsSimplexKKT π w q β mu) :
    q = piSimplexProj π hπ w :=
  (piSimplexProj_iff_isSimplexKKT hπ w q).mpr ⟨β, mu, hkkt⟩

end UniformBridgeAndKKT

/-! ### 3. Water-Filling Algorithm, Correctness, and Witness -/

section WaterFillingAlgorithm

variable {ι : Type*} [Fintype ι]

/-- Sorting equivalence `σ : Fin (Fintype.card ι) ≃ ι` ordering indices so that
`k ↦ w (σ k) / π (σ k)` is antitone (`π_{σ(0)}⁻¹ w_{σ(0)} ≥ ⋯ ≥ π_{σ(n-1)}⁻¹ w_{σ(n-1)}`). -/
def sortingEquiv (π w : ι → ℝ) : Fin (Fintype.card ι) ≃ ι :=
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  (Tuple.sortDesc fun k ↦ w (e.symm k) / π (e.symm k)).trans e.symm

/-- `sortingEquiv π w` arranges the weighted ratios `w / π` in nonincreasing order. -/
theorem antitone_sortingEquiv (π w : ι → ℝ) :
    Antitone fun k ↦ w (sortingEquiv π w k) / π (sortingEquiv π w k) :=
  Tuple.antitone_sortDesc fun k ↦
    w ((Fintype.equivFin ι).symm k) / π ((Fintype.equivFin ι).symm k)

/-- Prefix threshold `t_j = w_{σ(j)} + π_{σ(j)} (1 - ∑_{i ≤ j} w_{σ(i)}) / ∑_{i ≤ j} π_{σ(i)}`
used in  (`supplement.tex:408`). -/
@[expose] def waterFillThreshold (π w : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι)
    (j : Fin (Fintype.card ι)) : ℝ :=
  w (σ j) + π (σ j) * ((1 - ∑ i ∈ Finset.Iic j, w (σ i)) / ∑ i ∈ Finset.Iic j, π (σ i))

/-- Definitional unfolding of `waterFillThreshold`. -/
theorem waterFillThreshold_def (π w : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι)
    (j : Fin (Fintype.card ι)) : waterFillThreshold π w σ j =
      w (σ j) + π (σ j) * ((1 - ∑ i ∈ Finset.Iic j, w (σ i)) / ∑ i ∈ Finset.Iic j, π (σ i)) := by
  rfl

/-- At the initial sorted index `0`, the water-filling threshold equals `1` (hence is positive). -/
theorem waterFillThreshold_zero [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (w : ι → ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) : waterFillThreshold π w σ ⟨0, Fintype.card_pos⟩ = 1 := by
  have hIic : Finset.Iic (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)) =
      {⟨0, Fintype.card_pos⟩} := by ext i; simp
  rw [waterFillThreshold_def, hIic, Finset.sum_singleton, Finset.sum_singleton]
  field_simp [(hπ _).ne']; ring

/-- Active prefix cutoff `ℓ = max { j | t_j > 0 }` in . -/
@[expose] def waterFillEll [Nonempty ι] (π w : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (σ : Fin (Fintype.card ι) ≃ ι) : Fin (Fintype.card ι) := by
  classical
  exact (Finset.univ.filter fun j ↦ 0 < waterFillThreshold π w σ j).max'
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [waterFillThreshold_zero hπ]; exact zero_lt_one⟩⟩

/-- If `waterFillThreshold` is positive for `j ≤ ℓ` and nonpositive for `ℓ < j`, then
`waterFillEll` equals `ℓ`. -/
theorem waterFillEll_eq_of_threshold [Nonempty ι] {π w : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : Fin (Fintype.card ι) ≃ ι} {ℓ : Fin (Fintype.card ι)}
    (hpos : ∀ j ≤ ℓ, 0 < waterFillThreshold π w σ j)
    (hnonpos : ∀ j, ℓ < j → waterFillThreshold π w σ j ≤ 0) : waterFillEll π w hπ σ = ℓ := by
  classical
  refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_)
    (Finset.le_max' _ ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hpos ℓ le_rfl⟩))
  by_contra! hgt
  linarith [(Finset.mem_filter.mp hj).2, hnonpos j hgt]

/-- Water-filling Lagrange multiplier `μ = (1 - ∑_{i ≤ ℓ} w_{σ(i)}) / ∑_{i ≤ ℓ} π_{σ(i)}`. -/
@[expose] def waterFillMu [Nonempty ι] (π w : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (σ : Fin (Fintype.card ι) ≃ ι) : ℝ :=
  let ℓ := waterFillEll π w hπ σ
  (1 - ∑ i ∈ Finset.Iic ℓ, w (σ i)) / ∑ i ∈ Finset.Iic ℓ, π (σ i)

/-- Definitional unfolding of `waterFillMu`. -/
theorem waterFillMu_def [Nonempty ι] (π w : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (σ : Fin (Fintype.card ι) ≃ ι) : waterFillMu π w hπ σ =
      (1 - ∑ i ∈ Finset.Iic (waterFillEll π w hπ σ), w (σ i)) /
        ∑ i ∈ Finset.Iic (waterFillEll π w hπ σ), π (σ i) := by rfl

/-- Output vector `q_i = max (w_i + π_i * μ) 0` of . -/
@[expose] def waterFillProj [Nonempty ι] (π w : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) : ℝ :=
  max (w i + π i * waterFillMu π w hπ σ) 0

/-- Definitional unfolding of `waterFillProj`. -/
theorem waterFillProj_def [Nonempty ι] (π w : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (σ : Fin (Fintype.card ι) ≃ ι) :
    waterFillProj π w hπ σ = fun i ↦ max (w i + π i * waterFillMu π w hπ σ) 0 := by rfl

/-- Coordinatewise evaluation of `waterFillProj`. -/
@[simp, grind =]
theorem waterFillProj_apply [Nonempty ι] (π w : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    waterFillProj π w hπ σ i = max (w i + π i * waterFillMu π w hπ σ) 0 := by rfl

/-- Coordinatewise structure of any simplex KKT point `(q, β, μ)`. -/
theorem isSimplexKKT_eq_max_and_pos_iff {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {w q β : ι → ℝ} {mu : ℝ} (hkkt : IsSimplexKKT π w q β mu) (i : ι) :
    q i = max (w i + π i * mu) 0 ∧ (0 < q i ↔ 0 < w i / π i + mu) ∧
      (q i = 0 → w i + π i * mu = -(π i * β i)) := by
  have hpi : π i ≠ 0 := (hπ i).ne'
  have hrel : q i = w i + π i * mu + π i * β i := by
    have hst := hkkt.stationarity i; field_simp [hpi] at hst; linarith
  have hpb_nn : 0 ≤ π i * β i := mul_nonneg (hπ i).le (hkkt.beta_nonneg i)
  have hdiv : π i * (w i / π i + mu) = w i + π i * mu := by field_simp [hpi]
  have hpos_iff : 0 < q i ↔ 0 < w i / π i + mu := by
    refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
    · have hbi : β i = 0 := (mul_eq_zero.mp (hkkt.comp_slack i)).resolve_left hpos.ne'
      have hmul : 0 < π i * (w i / π i + mu) := by linarith [show π i * β i = 0 by simp [hbi]]
      exact pos_of_mul_pos_right hmul (hπ i).le
    · have hmul : 0 < π i * (w i / π i + mu) := mul_pos (hπ i) hpos
      linarith
  have hzero : q i = 0 → w i + π i * mu = -(π i * β i) := fun h0 ↦ by linarith
  have hmax : q i = max (w i + π i * mu) 0 := by
    rcases eq_or_lt_of_le (hkkt.nonneg i) with h0 | hpos
    · rw [← h0, max_eq_right (by linarith [hzero h0.symm])]
    · have hbi : β i = 0 := (mul_eq_zero.mp (hkkt.comp_slack i)).resolve_left hpos.ne'
      have hqeq : q i = w i + π i * mu := by linarith [show π i * β i = 0 by simp [hbi]]
      rw [hqeq, max_eq_left (by linarith)]
  exact ⟨hmax, hpos_iff, hzero⟩

private lemma sum_pi_Iic_pos {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (σ : Fin (Fintype.card ι) ≃ ι)
    (j : Fin (Fintype.card ι)) : 0 < ∑ i ∈ Finset.Iic j, π (σ i) :=
  Finset.sum_pos (fun i _ ↦ hπ (σ i)) ⟨j, Finset.mem_Iic.mpr le_rfl⟩

private lemma waterFillThreshold_eq_mul_core {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (w : ι → ℝ)
    (σ : Fin (Fintype.card ι) ≃ ι) (j : Fin (Fintype.card ι)) :
    waterFillThreshold π w σ j =
      (π (σ j) / ∑ i ∈ Finset.Iic j, π (σ i)) *
        ((w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j, π (σ i) +
          (1 - ∑ i ∈ Finset.Iic j, w (σ i))) := by
  rw [waterFillThreshold_def]
  field_simp [(hπ (σ j)).ne', (sum_pi_Iic_pos hπ σ j).ne']

private lemma exists_kkt_active_max {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {w q β : ι → ℝ} {mu : ℝ} (hkkt : IsSimplexKKT π w q β mu)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Antitone fun k ↦ w (σ k) / π (σ k)) :
    ∃ ℓ : Fin (Fintype.card ι),
      (∀ j ≤ ℓ, 0 < q (σ j) ∧ q (σ j) = w (σ j) + π (σ j) * mu) ∧
      (∀ j, ℓ < j → q (σ j) = 0 ∧ w (σ j) + π (σ j) * mu = -(π (σ j) * β (σ j))) := by
  classical
  let P := Finset.univ.filter fun j ↦ 0 < q (σ j)
  have hP : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ j, q (σ j) = 0 := fun j ↦ by
      have hnp : ¬ (0 < q (σ j)) := fun hp ↦ by
        have hm : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
        rw [hne] at hm; exact Finset.notMem_empty j hm
      exact le_antisymm (not_lt.mp hnp) (hkkt.nonneg (σ j))
    have hsum : ∑ i, q i = 0 := by
      rw [← Equiv.sum_comp σ]; exact Finset.sum_eq_zero fun j _ ↦ hzero j
    linarith [hkkt.sum_eq_one]
  refine ⟨P.max' hP, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hℓ_pos : 0 < q (σ (P.max' hP)) := (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
    have hℓ_r := (isSimplexKKT_eq_max_and_pos_iff hπ hkkt (σ (P.max' hP))).2.1.mp hℓ_pos
    have hj_pos := (isSimplexKKT_eq_max_and_pos_iff hπ hkkt (σ j)).2.1.mpr (by linarith [hσ hj])
    have hj_bi : β (σ j) = 0 := (mul_eq_zero.mp (hkkt.comp_slack (σ j))).resolve_left hj_pos.ne'
    have hst := hkkt.stationarity (σ j)
    field_simp [(hπ (σ j)).ne'] at hst
    exact ⟨hj_pos, by linarith [show π (σ j) * β (σ j) = 0 by simp [hj_bi]]⟩
  · have hnp : ¬ (0 < q (σ j)) := fun hp ↦ (not_le_of_gt hj)
      (Finset.le_max' P j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩))
    have h0 : q (σ j) = 0 := le_antisymm (not_lt.mp hnp) (hkkt.nonneg (σ j))
    exact ⟨h0, (isSimplexKKT_eq_max_and_pos_iff hπ hkkt (σ j)).2.2 h0⟩

/-- Exact Supplement §C threshold sign theorem (`supplement.tex:399-464`): at the largest active
KKT index `ℓ`, `waterFillThreshold` is strictly positive for `j ≤ ℓ` and nonpositive for `j > ℓ`,
so `waterFillEll = ℓ`, `waterFillMu = mu`, and `waterFillProj = q`. -/
theorem waterFillThreshold_sign_of_isSimplexKKT [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {w q β : ι → ℝ} {mu : ℝ} (hkkt : IsSimplexKKT π w q β mu)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Antitone fun k ↦ w (σ k) / π (σ k)) :
    ∃ ℓ : Fin (Fintype.card ι),
      (∀ j ≤ ℓ, 0 < waterFillThreshold π w σ j) ∧
      (∀ j, ℓ < j → waterFillThreshold π w σ j ≤ 0) ∧
      waterFillEll π w hπ σ = ℓ ∧
      waterFillMu π w hπ σ = mu ∧
      waterFillProj π w hπ σ = q := by
  obtain ⟨ℓ, hle, hgt⟩ := exists_kkt_active_max hπ hkkt hσ
  have hsum_q : ∑ j ∈ Finset.Iic ℓ, q (σ j) = 1 := by
    rw [← hkkt.sum_eq_one, ← Equiv.sum_comp σ]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      (hgt j (lt_of_not_ge (by simpa [Finset.mem_Iic] using hj))).1
  have hsum_eq : 1 - ∑ i ∈ Finset.Iic ℓ, w (σ i) = mu * ∑ i ∈ Finset.Iic ℓ, π (σ i) := by
    have h1 : (1 : ℝ) = ∑ i ∈ Finset.Iic ℓ, (w (σ i) + π (σ i) * mu) := by
      rw [← hsum_q]; exact Finset.sum_congr rfl fun i hi ↦ (hle i (Finset.mem_Iic.mp hi)).2
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1; linarith
  have hmu_eq : mu = (1 - ∑ i ∈ Finset.Iic ℓ, w (σ i)) / ∑ i ∈ Finset.Iic ℓ, π (σ i) :=
    (eq_div_iff (sum_pi_Iic_pos hπ σ ℓ).ne').mpr hsum_eq.symm
  have hpos_t : ∀ j ≤ ℓ, 0 < waterFillThreshold π w σ j := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hjlt
    · rw [waterFillThreshold_def, ← hmu_eq, ← (hle j le_rfl).2]; exact (hle j le_rfl).1
    · have hsub := Finset.Iic_subset_Iic.mpr hj
      have hw_sp := Finset.sum_sdiff hsub (f := fun i ↦ w (σ i))
      have hpi_sp := Finset.sum_sdiff hsub (f := fun i ↦ π (σ i))
      have hSj := sum_pi_Iic_pos hπ σ j
      have hpj := hπ (σ j)
      have hqmid : ∑ i ∈ Finset.Iic ℓ \ Finset.Iic j, (w (σ i) + π (σ i) * mu) =
          ∑ i ∈ Finset.Iic ℓ \ Finset.Iic j, q (σ i) :=
        Finset.sum_congr rfl fun i hi ↦
          ((hle i (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1)).2).symm
      have hqj : w (σ j) + π (σ j) * mu = q (σ j) := (hle j hj).2.symm
      have heq1 : (w (σ j) + π (σ j) * mu) / π (σ j) = w (σ j) / π (σ j) + mu := by
        field_simp [hpj.ne']
      have hpi_mu : (∑ i ∈ Finset.Iic ℓ \ Finset.Iic j, π (σ i)) * mu +
          (∑ i ∈ Finset.Iic j, π (σ i)) * mu = mu * ∑ i ∈ Finset.Iic ℓ, π (σ i) := by
        rw [← add_mul, hpi_sp, mul_comm]
      have hcore : (w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j, π (σ i) +
          (1 - ∑ i ∈ Finset.Iic j, w (σ i)) =
          (q (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j, π (σ i) +
            ∑ i ∈ Finset.Iic ℓ \ Finset.Iic j, q (σ i) := by
        rw [← hqmid, Finset.sum_add_distrib, ← Finset.sum_mul, ← hqj, heq1]; linarith
      rw [waterFillThreshold_eq_mul_core hπ w σ j, hcore]
      refine mul_pos (div_pos hpj hSj) ?_
      have h1 := mul_pos (div_pos (hle j hj).1 hpj) hSj
      have h2 : 0 ≤ ∑ i ∈ Finset.Iic ℓ \ Finset.Iic j, q (σ i) :=
        Finset.sum_nonneg fun i _ ↦ hkkt.nonneg (σ i)
      linarith
  have hnonpos_t : ∀ j, ℓ < j → waterFillThreshold π w σ j ≤ 0 := by
    intro j hj
    have hsub := Finset.Iic_subset_Iic.mpr hj.le
    have hw_sp := Finset.sum_sdiff hsub (f := fun i ↦ w (σ i))
    have hpi_sp := Finset.sum_sdiff hsub (f := fun i ↦ π (σ i))
    have hSj := sum_pi_Iic_pos hπ σ j
    have hSℓ := sum_pi_Iic_pos hπ σ ℓ
    have hpj := hπ (σ j)
    have hrem : ∑ i ∈ Finset.Iic j \ Finset.Iic ℓ,
        π (σ i) * (w (σ j) / π (σ j) - w (σ i) / π (σ i)) =
        (w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j \ Finset.Iic ℓ, π (σ i) -
          ∑ i ∈ Finset.Iic j \ Finset.Iic ℓ, w (σ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [(hπ (σ i)).ne']
    have heq1 : (w (σ j) + π (σ j) * mu) / π (σ j) = w (σ j) / π (σ j) + mu := by
      field_simp [hpj.ne']
    have hpi_dist : (w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j \ Finset.Iic ℓ, π (σ i) +
        (w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic ℓ, π (σ i) =
        (w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j, π (σ i) := by rw [← mul_add, hpi_sp]
    have hcore : (w (σ j) / π (σ j)) * ∑ i ∈ Finset.Iic j, π (σ i) +
        (1 - ∑ i ∈ Finset.Iic j, w (σ i)) =
        ((w (σ j) + π (σ j) * mu) / π (σ j)) * ∑ i ∈ Finset.Iic ℓ, π (σ i) +
          ∑ i ∈ Finset.Iic j \ Finset.Iic ℓ,
            π (σ i) * (w (σ j) / π (σ j) - w (σ i) / π (σ i)) := by
      rw [hrem, heq1, add_mul]; linarith
    have hwmu : w (σ j) + π (σ j) * mu ≤ 0 := by
      rw [(hgt j hj).2]; exact neg_nonpos.mpr (mul_nonneg hpj.le (hkkt.beta_nonneg (σ j)))
    have ht1 : ((w (σ j) + π (σ j) * mu) / π (σ j)) * ∑ i ∈ Finset.Iic ℓ, π (σ i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hwmu hpj.le) hSℓ.le
    have ht2 : ∑ i ∈ Finset.Iic j \ Finset.Iic ℓ,
        π (σ i) * (w (σ j) / π (σ j) - w (σ i) / π (σ i)) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hπ (σ i)).le
        (sub_nonpos.mpr (hσ (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1)))
    rw [waterFillThreshold_eq_mul_core hπ w σ j, hcore]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpj.le hSj.le) (by linarith)
  have hell := waterFillEll_eq_of_threshold hπ hpos_t hnonpos_t
  have hmu_alg : waterFillMu π w hπ σ = mu := by rw [waterFillMu_def, hell, ← hmu_eq]
  have hproj_alg : waterFillProj π w hπ σ = q := by
    ext i; rw [waterFillProj_apply, hmu_alg]
    exact (isSimplexKKT_eq_max_and_pos_iff hπ hkkt i).1.symm
  exact ⟨ℓ, hpos_t, hnonpos_t, hell, hmu_alg, hproj_alg⟩

/-- Full correctness of  (`supplement.tex:465-475`): for any equivalence
`σ` sorting `w / π` antitonicity, `waterFillProj π w hπ σ = piSimplexProj π hπ w`. -/
theorem alg_projection_eq_piSimplexProj [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (w : ι → ℝ) {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Antitone fun k ↦ w (σ k) / π (σ k)) :
    waterFillProj π w hπ σ = piSimplexProj π hπ w := by
  obtain ⟨β, mu, hkkt⟩ := (piSimplexProj_iff_isSimplexKKT hπ w (piSimplexProj π hπ w)).mp rfl
  obtain ⟨_, _, _, _, _, hproj⟩ := waterFillThreshold_sign_of_isSimplexKKT hπ hkkt hσ
  exact hproj

/-- Correctness of  instantiated with the canonical `sortingEquiv`. -/
theorem alg_projection_sortingEquiv_eq_piSimplexProj [Nonempty ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (w : ι → ℝ) :
    waterFillProj π w hπ (sortingEquiv π w) = piSimplexProj π hπ w :=
  alg_projection_eq_piSimplexProj hπ w (antitone_sortingEquiv π w)

/-- Concrete `Fin 3` witness for `waterFillProj` and `piSimplexProj`: with weights
`π = ![1, 2, 1]` and off-simplex input `w = ![3 / 2, 5 / 2, 1 / 2]`, the algorithm terminates at
cutoff `ℓ = 1` (`μ = -1`), outputting `![1 / 2, 1 / 2, 0]` (both positive and clamped-to-zero
entries). -/
theorem piSimplexProj_fin_three_witness :
    let π : Fin 3 → ℝ := ![1, 2, 1]
    let w : Fin 3 → ℝ := ![3 / 2, 5 / 2, 1 / 2]
    let q : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    (hπ : ∀ i, 0 < π i) →
    w ∉ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights) ∧
    Antitone (fun k ↦ w (σ k) / π (σ k)) ∧
    waterFillEll π w hπ σ = ⟨1, by decide⟩ ∧
    waterFillMu π w hπ σ = -1 ∧
    waterFillProj π w hπ σ = q ∧
    piSimplexProj π hπ w = q := by
  intro π w q σ hπ
  have hnot : w ∉ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights) := by
    intro hm
    have hsum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hm).2
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hsum
    norm_num at hsum
  have hσ0 : σ ⟨0, by decide⟩ = 0 := Fin.ext rfl
  have hσ1 : σ ⟨1, by decide⟩ = 1 := Fin.ext rfl
  have hσ2 : σ ⟨2, by decide⟩ = 2 := Fin.ext rfl
  have hanti : Antitone (fun k ↦ w (σ k) / π (σ k)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (simp only [hσ0, hσ1, hσ2, w, π, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)
  have hIic1 : Finset.Iic (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have ht0 : waterFillThreshold π w σ ⟨0, by decide⟩ = 1 := waterFillThreshold_zero hπ w σ
  have ht1 : waterFillThreshold π w σ ⟨1, by decide⟩ = 1 / 2 := by
    rw [waterFillThreshold_def, hIic1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    dsimp [σ, w, π]; norm_num
  have ht2 : waterFillThreshold π w σ ⟨2, by decide⟩ = -3 / 8 := by
    have hIic2 : Finset.Iic (⟨2, by decide⟩ : Fin (Fintype.card (Fin 3))) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [waterFillThreshold_def, hIic2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp [σ, w, π]; norm_num
  have hell : waterFillEll π w hπ σ = ⟨1, by decide⟩ := by
    refine waterFillEll_eq_of_threshold hπ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j
      · linarith
      · linarith
      · exact absurd hj (by decide)
    · fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · linarith
  have hmu : waterFillMu π w hπ σ = -1 := by
    rw [waterFillMu_def, hell, hIic1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    dsimp [σ, w, π]; norm_num
  have hproj : waterFillProj π w hπ σ = q := by
    ext i; rw [waterFillProj_apply, hmu]
    fin_cases i <;> (dsimp [w, π, q]; norm_num)
  refine ⟨hnot, hanti, hell, hmu, hproj, ?_⟩
  rw [← hproj]
  exact (alg_projection_eq_piSimplexProj hπ w hanti).symm

end WaterFillingAlgorithm

end Papers.arxiv_2312_05470
