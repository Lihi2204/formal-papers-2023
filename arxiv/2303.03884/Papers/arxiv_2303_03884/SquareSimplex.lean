module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.QuadraticStochastic.SpectralPower
public import Papers.arxiv_2303_03884.PlanarStability
public import Papers.arxiv_2303_03884.SquareSimplexGraph

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Section 3: Dynamics of the Bisexual QSOBP on $S^1 \times S^1$

This module formalizes the dynamical analysis of Section 3 (`\ref{exam.kso}`–`\ref{v1set}`),
Sections 3.1–3.3, and Section 5(a)–(b) of Z. S. Boxonov, *On dynamical systems of quadratic
stochastic operators constructed for bisexual populations* (`arXiv:2303.03884`), using genuine
`Convexity.StdSimplex`, `HasFDerivAt` / `fderiv`, and `Matrix.charpoly` carriers.

## Main declarations

- **Coordinate reduction**: `Papers.«arxiv-2303.03884».weights_sec3V_fst_zero`,
  `Papers.«arxiv-2303.03884».weights_sec3V_fst_one`,
  `Papers.«arxiv-2303.03884».weights_sec3V_snd_zero`,
  `Papers.«arxiv-2303.03884».weights_sec3V_snd_one`, `Papers.«arxiv-2303.03884».sec3W`,
  `Papers.«arxiv-2303.03884».sec3W_mapsTo_unitSquare`,
  `Papers.«arxiv-2303.03884».squareSimplexEquiv`,
  `Papers.«arxiv-2303.03884».squareSimplexEquiv_sec3V`,
  `Papers.«arxiv-2303.03884».squareSimplexEquiv_sec3V_iterate`.
- **Fixed points (Section 3.1)**: `Papers.«arxiv-2303.03884».sec3Z1`,
  `Papers.«arxiv-2303.03884».sec3Z2`, `Papers.«arxiv-2303.03884».sec3SimplexZ1`,
  `Papers.«arxiv-2303.03884».sec3SimplexZ2`,
  `Papers.«arxiv-2303.03884».fixedPoints_sec3W_inter_unitSquare`,
  `Papers.«arxiv-2303.03884».fixedPoints_sec3V`.
- **Fixed-point classification (Section 3.2)**: `Papers.«arxiv-2303.03884».hasFDerivAt_sec3W`,
  `Papers.«arxiv-2303.03884».jacobiMatrix2D_sec3W`,
  `Papers.«arxiv-2303.03884».charpoly_jacobiMatrix2D_sec3W_mem_sec3Z1`,
  `Papers.«arxiv-2303.03884».charpoly_jacobiMatrix2D_sec3W_mem_sec3Z2`,
  `Papers.«arxiv-2303.03884».charpoly_jacobiMatrix2D_sec3W_one_zero`,
  `Papers.«arxiv-2303.03884».not_isHyperbolicFixedPt2D_sec3W`,
  `Papers.«arxiv-2303.03884».semiAttracting_sec3W`.
- **Invariant lines, limit sets, and biological interpretations (Section 3.3, Section 5(a)–(b))**:
  `Papers.«arxiv-2303.03884».sec3InvLine`, `Papers.«arxiv-2303.03884».mapsTo_sec3W_sec3InvLine`,
  `Papers.«arxiv-2303.03884».iUnion_sec3InvLine`, `Papers.«arxiv-2303.03884».tendsto_sec3W_iterate`,
  `Papers.«arxiv-2303.03884».tendsto_sec3V_iterate`,
  `Papers.«arxiv-2303.03884».infinite_fixedPoints_sec3V`,
  `Papers.«arxiv-2303.03884».sec3_bio_survival_gt`,
  `Papers.«arxiv-2303.03884».sec3_bio_survival_lt`,
  `Papers.«arxiv-2303.03884».sec3_bio_survival_eq`.

## Source correspondence

- `main.tex` (`arXiv:2303.03884`):
  - Section 3 (`\ref{exam.kso}`, `\ref{xyuv}`, `\ref{xyuvkso}`, `\ref{wkso}`): `sec3W`,
    `sec3W_mapsTo_unitSquare`, `squareSimplexEquiv`.
  - Section 3.1 (`\ref{wfix}`, `\ref{z1z2z3}`, `\ref{vfix}`, `\ref{v1v2}`):
    `fixedPoints_sec3W_inter_unitSquare`, `fixedPoints_sec3V`.
  - Section 3.2 (Proposition on lines 401–403): `hasFDerivAt_sec3W`,
    `jacobiMatrix2D_sec3W`, `not_isHyperbolicFixedPt2D_sec3W`, `semiAttracting_sec3W`.
  - Section 3.3 (`\ref{defMc}`, `\ref{lem1}`, `\ref{Mc}`, `\ref{Wlimit}`, `\ref{v1set}`):
    `sec3InvLine`, `mapsTo_sec3W_sec3InvLine`, `iUnion_sec3InvLine`,
    `tendsto_sec3W_iterate`, `tendsto_sec3V_iterate`.
  - Section 5(a)–(b) (lines 980–987): `infinite_fixedPoints_sec3V`,
    `sec3_bio_survival_gt`, `sec3_bio_survival_lt`, `sec3_bio_survival_eq`.

## Formalization notes

See `Papers.arxiv-2303.03884.SquareSimplexGraph` for Erratum 2 (`\ref{exam}`/`\ref{ehc}`).
In Section 5(b.2), the printed survival probability of male type 2 omits parentheses around
`(1 - b)(x^(0) - 1)/a + y^(0)` in `1 - ((1 - b)(x^(0) - 1)/a + y^(0))`.
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Convexity Dynamics Filter Function Matrix Polynomial Set
open scoped Topology

/-- First female coordinate formula for `sec3V` matching the bilinear expansion. -/
theorem weights_sec3V_fst_zero {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (sec3V a b ha hb z).1.weights 0 =
      z.1.weights 0 * z.2.weights 0 + z.1.weights 0 * z.2.weights 1 +
        a * z.1.weights 1 * z.2.weights 0 := by
  rw [sec3V_def, weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply]
  simp only [Fin.sum_univ_two, sec3Pf_apply]
  norm_num

/-- Second female coordinate formula for `sec3V` matching the bilinear expansion. -/
theorem weights_sec3V_fst_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (sec3V a b ha hb z).1.weights 1 =
      (1 - a) * z.1.weights 1 * z.2.weights 0 + z.1.weights 1 * z.2.weights 1 := by
  rw [sec3V_def, weights_bisexualQuadraticSimplexOp_fst_apply, bisexualQuadraticMapF_apply]
  simp only [Fin.sum_univ_two, sec3Pf_apply]
  norm_num

/-- First male coordinate formula for `sec3V` matching the bilinear expansion. -/
theorem weights_sec3V_snd_zero {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (sec3V a b ha hb z).2.weights 0 =
      z.1.weights 0 * z.2.weights 0 + b * z.1.weights 1 * z.2.weights 0 := by
  rw [sec3V_def, weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply]
  simp only [Fin.sum_univ_two, sec3Pm_apply]
  norm_num

/-- Second male coordinate formula for `sec3V` matching the bilinear expansion. -/
theorem weights_sec3V_snd_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (sec3V a b ha hb z).2.weights 1 =
      z.1.weights 0 * z.2.weights 1 + z.1.weights 1 * z.2.weights 1 +
        (1 - b) * z.1.weights 1 * z.2.weights 0 := by
  rw [sec3V_def, weights_bisexualQuadraticSimplexOp_snd_apply, bisexualQuadraticMapM_apply]
  simp only [Fin.sum_univ_two, sec3Pm_apply]
  norm_num
  ring

/-- Reduced first female coordinate formula for `sec3V`: `x₁' = x₁ + a x₂ y₁`. -/
theorem weights_sec3V_fst_zero_eq {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (sec3V a b ha hb z).1.weights 0 =
      z.1.weights 0 + a * z.1.weights 1 * z.2.weights 0 := by
  rw [weights_sec3V_fst_zero]
  have hy := z.2.total_fin_two
  calc
    z.1.weights 0 * z.2.weights 0 + z.1.weights 0 * z.2.weights 1 +
        a * z.1.weights 1 * z.2.weights 0
      = z.1.weights 0 * (z.2.weights 0 + z.2.weights 1) +
          a * z.1.weights 1 * z.2.weights 0 := by ring
    _ = z.1.weights 0 + a * z.1.weights 1 * z.2.weights 0 := by rw [hy, mul_one]

/-- Reduced second male coordinate formula for `sec3V`: `y₂' = y₂ + (1 - b) x₂ y₁`. -/
theorem weights_sec3V_snd_one_eq {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (sec3V a b ha hb z).2.weights 1 =
      z.2.weights 1 + (1 - b) * z.1.weights 1 * z.2.weights 0 := by
  rw [weights_sec3V_snd_one]
  have hx := z.1.total_fin_two
  calc
    z.1.weights 0 * z.2.weights 1 + z.1.weights 1 * z.2.weights 1 +
        (1 - b) * z.1.weights 1 * z.2.weights 0
      = (z.1.weights 0 + z.1.weights 1) * z.2.weights 1 +
          (1 - b) * z.1.weights 1 * z.2.weights 0 := by ring
    _ = z.2.weights 1 + (1 - b) * z.1.weights 1 * z.2.weights 0 := by rw [hx, one_mul]

/-- The planar reduction `W : ℝ × ℝ → ℝ × ℝ` of `sec3V` in coordinates
`(x, y) = (x₁, y₁)`. -/
def sec3W (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + a * (1 - z.1) * z.2, z.2 * (z.1 + b * (1 - z.1)))

/-- Definitional unfolding of `Dynamics.sec3W`. -/
theorem sec3W_def (a b : ℝ) (z : ℝ × ℝ) :
    sec3W a b z = (z.1 + a * (1 - z.1) * z.2, z.2 * (z.1 + b * (1 - z.1))) :=
  rfl

/-- First coordinate of `Dynamics.sec3W`. -/
@[simp, grind =]
theorem sec3W_fst (a b : ℝ) (z : ℝ × ℝ) :
    (sec3W a b z).1 = z.1 + a * (1 - z.1) * z.2 :=
  rfl

/-- Second coordinate of `Dynamics.sec3W`. -/
@[simp, grind =]
theorem sec3W_snd (a b : ℝ) (z : ℝ × ℝ) :
    (sec3W a b z).2 = z.2 * (z.1 + b * (1 - z.1)) :=
  rfl

/-- `Dynamics.sec3W a b` is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_sec3W (a b : ℝ) : Continuous (sec3W a b) := by
  change Continuous fun z : ℝ × ℝ ↦ (z.1 + a * (1 - z.1) * z.2, z.2 * (z.1 + b * (1 - z.1)))
  fun_prop

/-- `Dynamics.sec3W a b` maps the unit square `[0, 1] × [0, 1]` into itself whenever
`a, b ∈ [0, 1]`. -/
theorem sec3W_mapsTo_unitSquare {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    MapsTo (sec3W a b) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [sec3W_fst, sec3W_snd]
  · exact add_nonneg hx0 (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hx1)) hy0)
  · have h1 : a * (1 - x) * y ≤ 1 * (1 - x) * 1 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hx1)) hy1 hy0 ?_
      exact mul_nonneg zero_le_one (sub_nonneg.mpr hx1)
    linarith
  · exact mul_nonneg hy0 (add_nonneg hx0 (mul_nonneg hb.1 (sub_nonneg.mpr hx1)))
  · have h1 : b * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr hx1)
    have h2 : x + b * (1 - x) ≤ 1 := by linarith
    have h3 : 0 ≤ x + b * (1 - x) := add_nonneg hx0 (mul_nonneg hb.1 (sub_nonneg.mpr hx1))
    nlinarith

/-- Homeomorphism identifying `StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)` with the unit square
`[0, 1] × [0, 1]` via the first coordinates `(z.1.weights 0, z.2.weights 0)`. -/
noncomputable def squareSimplexEquiv :
    (StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) ≃ₜ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) where
  toFun z :=
    ⟨(z.1.weights 0, z.2.weights 0),
      ⟨⟨z.1.weights_nonneg 0, z.1.weights_apply_le_one 0⟩,
        ⟨z.2.weights_nonneg 0, z.2.weights_apply_le_one 0⟩⟩⟩
  invFun p :=
    (StdSimplex.duple 0 1 p.2.1.1 (sub_nonneg.mpr p.2.1.2) (add_sub_cancel _ _),
      StdSimplex.duple 0 1 p.2.2.1 (sub_nonneg.mpr p.2.2.2) (add_sub_cancel _ _))
  left_inv z := by
    ext i
    · fin_cases i <;> dsimp
      · simp
      · have htot := z.1.total_fin_two
        simp only [StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Fin.isValue]
        norm_num
        linarith
    · fin_cases i <;> dsimp
      · simp
      · have htot := z.2.total_fin_two
        simp only [StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Fin.isValue]
        norm_num
        linarith
  right_inv p := by
    apply Subtype.ext
    ext <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((StdSimplex.continuous_weights_apply ℝ 0).comp continuous_fst).prodMk
      ((StdSimplex.continuous_weights_apply ℝ 0).comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff, continuous_pi_iff]
      intro i
      fin_cases i
      · have hcont : Continuous (fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ p.1.1) :=
          continuous_fst.comp continuous_subtype_val
        simpa [Function.comp_def] using hcont
      · have hcont : Continuous (fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ 1 - p.1.1) :=
          continuous_const.sub (continuous_fst.comp continuous_subtype_val)
        simpa [Function.comp_def] using hcont
    · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff, continuous_pi_iff]
      intro i
      fin_cases i
      · have hcont : Continuous (fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ p.1.2) :=
          continuous_snd.comp continuous_subtype_val
        simpa [Function.comp_def] using hcont
      · have hcont : Continuous (fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ 1 - p.1.2) :=
          continuous_const.sub (continuous_snd.comp continuous_subtype_val)
        simpa [Function.comp_def] using hcont

/-- Coordinate projection of `Dynamics.squareSimplexEquiv`. -/
@[simp]
theorem squareSimplexEquiv_apply (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (squareSimplexEquiv z).1 = (z.1.weights 0, z.2.weights 0) :=
  rfl

/-- Inverse evaluation of `Dynamics.squareSimplexEquiv`. -/
@[simp]
theorem squareSimplexEquiv_symm_apply (p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    squareSimplexEquiv.symm p =
      (StdSimplex.duple 0 1 p.2.1.1 (sub_nonneg.mpr p.2.1.2) (add_sub_cancel _ _),
        StdSimplex.duple 0 1 p.2.2.1 (sub_nonneg.mpr p.2.2.2) (add_sub_cancel _ _)) :=
  rfl

/-- One-step semiconjugacy between `Dynamics.sec3V` and `Dynamics.sec3W`. -/
theorem squareSimplexEquiv_sec3V {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (squareSimplexEquiv (sec3V a b ha hb z)).1 = sec3W a b (squareSimplexEquiv z).1 := by
  ext
  · simp only [squareSimplexEquiv_apply, sec3W_fst]
    rw [weights_sec3V_fst_zero_eq ha hb z, ← z.1.total_fin_two]
    ring
  · simp only [squareSimplexEquiv_apply, sec3W_snd]
    rw [weights_sec3V_snd_zero ha hb z, ← z.1.total_fin_two]
    ring

/-- Iterated semiconjugacy between `Dynamics.sec3V` and `Dynamics.sec3W`. -/
theorem squareSimplexEquiv_sec3V_iterate {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (n : ℕ) (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (squareSimplexEquiv ((sec3V a b ha hb)^[n] z)).1 =
      (sec3W a b)^[n] (squareSimplexEquiv z).1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, squareSimplexEquiv_sec3V]

/-- Iterated semiconjugacy in the inverse direction via `squareSimplexEquiv.symm`. -/
theorem sec3V_iterate_symm_squareSimplexEquiv {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (n : ℕ) (p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (sec3V a b ha hb)^[n] (squareSimplexEquiv.symm p) =
      squareSimplexEquiv.symm
        ⟨(sec3W a b)^[n] p.1, (sec3W_mapsTo_unitSquare ha hb).iterate n p.2⟩ := by
  apply squareSimplexEquiv.injective
  apply Subtype.ext
  rw [squareSimplexEquiv_sec3V_iterate, squareSimplexEquiv.apply_symm_apply,
    squareSimplexEquiv.apply_symm_apply]

/-- Iterates of `sec3V` satisfy `(V^[n] z).1.weights 0 = (W^[n] (x, y)).1`. -/
theorem weights_sec3V_iterate_fst_zero {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    ((sec3V a b ha hb)^[n] z).1.weights 0 =
      ((sec3W a b)^[n] (z.1.weights 0, z.2.weights 0)).1 := by
  have h := congr_arg Prod.fst (squareSimplexEquiv_sec3V_iterate ha hb n z)
  simpa using h

/-- Iterates of `sec3V` satisfy `(V^[n] z).1.weights 1 = 1 - (W^[n] (x, y)).1`. -/
theorem weights_sec3V_iterate_fst_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    ((sec3V a b ha hb)^[n] z).1.weights 1 =
      1 - ((sec3W a b)^[n] (z.1.weights 0, z.2.weights 0)).1 := by
  have htot := ((sec3V a b ha hb)^[n] z).1.total_fin_two
  linarith [weights_sec3V_iterate_fst_zero ha hb n z]

/-- Iterates of `sec3V` satisfy `(V^[n] z).2.weights 0 = (W^[n] (x, y)).2`. -/
theorem weights_sec3V_iterate_snd_zero {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    ((sec3V a b ha hb)^[n] z).2.weights 0 =
      ((sec3W a b)^[n] (z.1.weights 0, z.2.weights 0)).2 := by
  have h := congr_arg Prod.snd (squareSimplexEquiv_sec3V_iterate ha hb n z)
  simpa using h

/-- Iterates of `sec3V` satisfy `(V^[n] z).2.weights 1 = 1 - (W^[n] (x, y)).2`. -/
theorem weights_sec3V_iterate_snd_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    ((sec3V a b ha hb)^[n] z).2.weights 1 =
      1 - ((sec3W a b)^[n] (z.1.weights 0, z.2.weights 0)).2 := by
  have htot := ((sec3V a b ha hb)^[n] z).2.total_fin_two
  linarith [weights_sec3V_iterate_snd_zero ha hb n z]

/-! ### Section 3.1: Fixed Points of `W` and `V` -/

section Sec3FixedPoints

/-- First fixed-point segment `Z₁ = [0, 1) × {0}` in `ℝ × ℝ`. -/
def sec3Z1 : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ {0}

/-- Second fixed-point segment `Z₂ = {1} × [0, 1]` in `ℝ × ℝ`. -/
def sec3Z2 : Set (ℝ × ℝ) :=
  {(1 : ℝ)} ×ˢ Icc (0 : ℝ) 1

/-- Membership characterization for `Dynamics.sec3Z1`. -/
@[simp, grind =]
theorem mem_sec3Z1_iff {z : ℝ × ℝ} : z ∈ sec3Z1 ↔ z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 = 0 :=
  Iff.rfl

/-- Membership characterization for `Dynamics.sec3Z2`. -/
@[simp, grind =]
theorem mem_sec3Z2_iff {z : ℝ × ℝ} : z ∈ sec3Z2 ↔ z.1 = 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- First fixed-point segment `𝓩₁` in `StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)`. -/
def sec3SimplexZ1 : Set (StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :=
  {z | z.1.weights 0 ∈ Ico (0 : ℝ) 1 ∧ z.2 = StdSimplex.single 1}

/-- Second fixed-point segment `𝓩₂` in `StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)`. -/
def sec3SimplexZ2 : Set (StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :=
  {z | z.1 = StdSimplex.single 0 ∧ z.2.weights 0 ∈ Icc (0 : ℝ) 1}

/-- Membership characterization for `Dynamics.sec3SimplexZ1` in terms of `StdSimplex`
coordinates. -/
theorem mem_sec3SimplexZ1_iff {z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)} :
    z ∈ sec3SimplexZ1 ↔
      z.1.weights 0 ∈ Ico (0 : ℝ) 1 ∧ z.1.weights 1 = 1 - z.1.weights 0 ∧
        z.2.weights 0 = 0 ∧ z.2.weights 1 = 1 := by
  rw [sec3SimplexZ1, Set.mem_ofPred_eq]
  have hx := z.1.total_fin_two
  constructor
  · rintro ⟨hx0, hy⟩
    refine ⟨hx0, by linarith, ?_, ?_⟩
    · simp [hy]
    · simp [hy]
  · rintro ⟨hx0, _, hy0, hy1⟩
    refine ⟨hx0, ?_⟩
    ext i
    fin_cases i <;> simp [hy0, hy1]

/-- Membership characterization for `Dynamics.sec3SimplexZ2` in terms of `StdSimplex`
coordinates. -/
theorem mem_sec3SimplexZ2_iff {z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)} :
    z ∈ sec3SimplexZ2 ↔
      z.1.weights 0 = 1 ∧ z.1.weights 1 = 0 ∧
        z.2.weights 0 ∈ Icc (0 : ℝ) 1 ∧ z.2.weights 1 = 1 - z.2.weights 0 := by
  rw [sec3SimplexZ2, Set.mem_ofPred_eq]
  have hy := z.2.total_fin_two
  constructor
  · rintro ⟨hx, hy0⟩
    refine ⟨?_, ?_, hy0, by linarith⟩
    · simp [hx]
    · simp [hx]
  · rintro ⟨hx0, hx1, hy0, _⟩
    refine ⟨?_, hy0⟩
    ext i
    fin_cases i <;> simp [hx0, hx1]

/-- Fixed points of `Dynamics.sec3W a b` on all of `ℝ × ℝ` when `a ≠ 0`. -/
theorem fixedPoints_sec3W {a b : ℝ} (ha : a ≠ 0) :
    fixedPoints (sec3W a b) = {z : ℝ × ℝ | z.1 = 1 ∨ z.2 = 0} := by
  ext ⟨x, y⟩
  simp only [mem_fixedPoints_iff, sec3W_def, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, _⟩
    have hmul : a * (1 - x) * y = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hax | hy
    · rcases mul_eq_zero.mp hax with ha0 | hx1
      · exact (ha ha0).elim
      · left; linarith
    · right; exact hy
  · rintro (rfl | rfl)
    · exact ⟨by ring, by ring⟩
    · exact ⟨by ring, by ring⟩

/-- Fixed points of `Dynamics.sec3W a b` inside the unit square `[0, 1] × [0, 1]` equal
`sec3Z1 ∪ sec3Z2` for all `a, b ∈ (0, 1)`. -/
theorem fixedPoints_sec3W_inter_unitSquare {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (_ : b ∈ Ioo (0 : ℝ) 1) :
    fixedPoints (sec3W a b) ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = sec3Z1 ∪ sec3Z2 := by
  rw [fixedPoints_sec3W ha.1.ne']
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Set.mem_union,
    mem_sec3Z1_iff, mem_sec3Z2_iff, Set.mem_Ico]
  constructor
  · rintro ⟨hx_or_y, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases hx_or_y with rfl | rfl
    · right; exact ⟨rfl, ⟨hy0, hy1⟩⟩
    · by_cases hx : x = 1
      · right; exact ⟨hx, ⟨le_rfl, zero_le_one⟩⟩
      · left; exact ⟨⟨hx0, lt_of_le_of_ne hx1 hx⟩, rfl⟩
  · rintro (⟨⟨hx0, hx1⟩, rfl⟩ | ⟨rfl, ⟨hy0, hy1⟩⟩)
    · exact ⟨Or.inr rfl, ⟨hx0, hx1.le⟩, ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨Or.inl rfl, ⟨zero_le_one, le_rfl⟩, ⟨hy0, hy1⟩⟩

/-- Fixed points of `Dynamics.sec3V` on `StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)` equal
`sec3SimplexZ1 ∪ sec3SimplexZ2` for all `a, b ∈ (0, 1)`. -/
theorem fixedPoints_sec3V {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    fixedPoints (sec3V a b (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)) =
      sec3SimplexZ1 ∪ sec3SimplexZ2 := by
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  ext z
  rw [mem_fixedPoints_iff, Set.mem_union]
  change sec3V a b ha' hb' z = z ↔ z ∈ sec3SimplexZ1 ∨ z ∈ sec3SimplexZ2
  constructor
  · intro hz
    have hw : (squareSimplexEquiv z).1 ∈
        fixedPoints (sec3W a b) ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      refine ⟨?_, (squareSimplexEquiv z).2⟩
      rw [mem_fixedPoints_iff]
      rw [← squareSimplexEquiv_sec3V ha' hb' z, hz]
    rw [fixedPoints_sec3W_inter_unitSquare ha hb] at hw
    rcases hw with hz1 | hz2
    · left
      simp only [squareSimplexEquiv_apply, mem_sec3Z1_iff] at hz1
      rw [mem_sec3SimplexZ1_iff]
      refine ⟨hz1.1, by linarith [z.1.total_fin_two], hz1.2, ?_⟩
      linarith [z.2.total_fin_two, hz1.2]
    · right
      simp only [squareSimplexEquiv_apply, mem_sec3Z2_iff] at hz2
      rw [mem_sec3SimplexZ2_iff]
      refine ⟨hz2.1, by linarith [z.1.total_fin_two, hz2.1], hz2.2, by linarith [z.2.total_fin_two]⟩
  · intro hz
    apply squareSimplexEquiv.injective
    apply Subtype.ext
    rw [squareSimplexEquiv_sec3V ha' hb' z]
    have hmem : (squareSimplexEquiv z).1 ∈ sec3Z1 ∪ sec3Z2 := by
      rcases hz with hz1 | hz2
      · rw [mem_sec3SimplexZ1_iff] at hz1
        left; exact ⟨hz1.1, hz1.2.2.1⟩
      · rw [mem_sec3SimplexZ2_iff] at hz2
        right; exact ⟨hz2.1, hz2.2.2.1⟩
    rw [← fixedPoints_sec3W_inter_unitSquare ha hb] at hmem
    exact hmem.1

end Sec3FixedPoints


section Sec3Jacobian

/-- Explicit Fréchet derivative of `Dynamics.sec3W a b` at any point `z : ℝ × ℝ`. -/
theorem hasFDerivAt_sec3W (a b : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (sec3W a b)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((a * (1 - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            z.2 • (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ)))).prod
        (z.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ + b • (-ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          (z.1 + b * (1 - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have hfst : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have h1x : HasFDerivAt (fun w : ℝ × ℝ ↦ 1 - w.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa using (hasFDerivAt_const (1 : ℝ) z).fun_sub hfst
  have hax : HasFDerivAt (fun w : ℝ × ℝ ↦ a * (1 - w.1))
      (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    h1x.const_mul a
  have haxy : HasFDerivAt (fun w : ℝ × ℝ ↦ a * (1 - w.1) * w.2)
      ((a * (1 - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        z.2 • (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ))) z :=
    hax.fun_mul hsnd
  have hg1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 + a * (1 - w.1) * w.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((a * (1 - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          z.2 • (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ)))) z :=
    hfst.fun_add haxy
  have hbx : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 + b * (1 - w.1))
      (ContinuousLinearMap.fst ℝ ℝ ℝ + b • (-ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    hfst.fun_add (h1x.const_mul b)
  have hg2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 * (w.1 + b * (1 - w.1)))
      (z.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ + b • (-ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (z.1 + b * (1 - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hsnd.fun_mul hbx
  exact hg1.prodMk hg2

/-- `Dynamics.sec3W a b` is differentiable everywhere on `ℝ × ℝ`. -/
@[fun_prop]
theorem differentiableAt_sec3W (a b : ℝ) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (sec3W a b) z :=
  (hasFDerivAt_sec3W a b z).differentiableAt

/-- Explicit `2 × 2` Jacobian matrix of `Dynamics.sec3W a b` at `z : ℝ × ℝ`. -/
theorem jacobiMatrix2D_sec3W (a b : ℝ) (z : ℝ × ℝ) :
    jacobiMatrix2D (sec3W a b) z =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 - a * z.2 else a * (1 - z.1))
        else (if j = 0 then z.2 * (1 - b) else z.1 * (1 - b) + b) := by
  have hf := (hasFDerivAt_sec3W a b z).fderiv
  ext i j
  rw [jacobiMatrix2D_apply, hf]
  fin_cases i <;> fin_cases j <;>
    simp [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one] <;> ring

/-- Characteristic polynomial of the complexified Jacobian of `sec3W a b` at `z ∈ sec3Z1`. -/
theorem charpoly_jacobiMatrix2D_sec3W_mem_sec3Z1 {a b : ℝ} {z : ℝ × ℝ} (hz : z ∈ sec3Z1) :
    ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly =
      (X - 1) * (X - C (((z.1 + b * (1 - z.1) : ℝ) : ℂ))) := by
  have hreal :
      (jacobiMatrix2D (sec3W a b) z).charpoly =
        (X - 1) * (X - C (z.1 + b * (1 - z.1))) := by
    rw [← Polynomial.C_1, Matrix.charpoly_fin_two_eq_mul_iff, jacobiMatrix2D_sec3W]
    have hz2 : z.2 = 0 := hz.2
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
        Fin.isValue, one_ne_zero, hz2]
      ring
    · simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue,
        one_ne_zero, hz2]
      ring
  calc
    ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly
      = (jacobiMatrix2D (sec3W a b) z).charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map _ _
    _ = (X - 1) * (X - C (((z.1 + b * (1 - z.1) : ℝ) : ℂ))) := by
        rw [hreal]
        simp

/-- Characteristic polynomial of the complexified Jacobian of `sec3W a b` at `z ∈ sec3Z2`. -/
theorem charpoly_jacobiMatrix2D_sec3W_mem_sec3Z2 {a b : ℝ} {z : ℝ × ℝ} (hz : z ∈ sec3Z2) :
    ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (((1 - a * z.2 : ℝ) : ℂ))) * (X - 1) := by
  have hreal :
      (jacobiMatrix2D (sec3W a b) z).charpoly =
        (X - C (1 - a * z.2)) * (X - 1) := by
    rw [← Polynomial.C_1, Matrix.charpoly_fin_two_eq_mul_iff, jacobiMatrix2D_sec3W]
    have hz1 : z.1 = 1 := hz.1
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
        Fin.isValue, one_ne_zero, hz1]
      ring
    · simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue,
        one_ne_zero, hz1]
      ring
  calc
    ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly
      = (jacobiMatrix2D (sec3W a b) z).charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map _ _
    _ = (X - C (((1 - a * z.2 : ℝ) : ℂ))) * (X - 1) := by
        rw [hreal]
        simp

/-- Characteristic polynomial of the complexified Jacobian of `sec3W a b` at `z₃ = (1, 0)`. -/
theorem charpoly_jacobiMatrix2D_sec3W_one_zero (a b : ℝ) :
    ((jacobiMatrix2D (sec3W a b) (1, 0)).map (algebraMap ℝ ℂ)).charpoly = (X - 1) ^ 2 := by
  have hz : ((1 : ℝ), (0 : ℝ)) ∈ sec3Z2 := ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩
  rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z2 hz]
  norm_num [sq]

/-- At `z₃ = (1, 0)`, the only eigenvalue of `jacobiMatrix2D (sec3W a b) (1, 0)` is `1`. -/
theorem isRoot_charpoly_sec3W_one_zero_iff (a b : ℝ) (μ : ℂ) :
    ((jacobiMatrix2D (sec3W a b) (1, 0)).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔ μ = 1 := by
  rw [charpoly_jacobiMatrix2D_sec3W_one_zero, Polynomial.IsRoot.def, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sq_eq_zero_iff, sub_eq_zero]

/-- Every fixed point `z ∈ Z₁ ∪ Z₂` of `Dynamics.sec3W a b` is non-hyperbolic (having eigenvalue
`1`). -/
theorem not_isHyperbolicFixedPt2D_sec3W (a b : ℝ) {z : ℝ × ℝ} (hz : z ∈ sec3Z1 ∪ sec3Z2) :
    ¬ IsHyperbolicFixedPt2D (sec3W a b) z := by
  intro hhyp
  have hroot : ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly.IsRoot (1 : ℂ) := by
    rcases hz with hz1 | hz2
    · rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z1 hz1]
      simp [Polynomial.IsRoot]
    · rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z2 hz2]
      simp [Polynomial.IsRoot]
  exact hhyp.2.2 1 hroot norm_one

/-- Semi-attracting property: for `a, b ∈ (0, 1)` and any fixed point `z ∈ Z₁ ∪ (Z₂ \ {(1, 0)})`,
`z` is non-hyperbolic with eigenvalue `1`, and the second eigenvalue `μ₂` satisfies `μ₂ ≠ 1` and
`‖μ₂‖ < 1`. -/
theorem semiAttracting_sec3W {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ sec3Z1 ∪ (sec3Z2 \ {(1, 0)})) :
    ¬ IsHyperbolicFixedPt2D (sec3W a b) z ∧
      ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly.IsRoot (1 : ℂ) ∧
      ∃ μ₂ : ℂ, μ₂ ≠ 1 ∧
        ((jacobiMatrix2D (sec3W a b) z).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ₂ ∧
        ‖μ₂‖ < 1 := by
  have hzU : z ∈ sec3Z1 ∪ sec3Z2 := by
    rcases hz with h1 | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  refine ⟨not_isHyperbolicFixedPt2D_sec3W a b hzU, ?_, ?_⟩
  · rcases hzU with hz1 | hz2
    · rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z1 hz1]
      simp [Polynomial.IsRoot]
    · rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z2 hz2]
      simp [Polynomial.IsRoot]
  · rcases hz with hz1 | ⟨hz2, hne⟩
    · let r : ℝ := z.1 + b * (1 - z.1)
      have hr0 : 0 ≤ r := add_nonneg hz1.1.1 (mul_nonneg hb.1.le (sub_nonneg.mpr hz1.1.2.le))
      have hr1 : r < 1 := by
        have hlt : b * (1 - z.1) < 1 * (1 - z.1) :=
          mul_lt_mul_of_pos_right hb.2 (sub_pos.mpr hz1.1.2)
        dsimp [r]
        linarith
      refine ⟨(r : ℂ), ?_, ?_, ?_⟩
      · exact_mod_cast hr1.ne
      · rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z1 hz1]
        simp [Polynomial.IsRoot, r]
      · rw [Complex.norm_real, Real.norm_of_nonneg hr0]
        exact hr1
    · have hy0 : 0 < z.2 := by
        have hne0 : z.2 ≠ 0 := fun h0 ↦ hne (Prod.ext hz2.1 h0)
        exact lt_of_le_of_ne hz2.2.1 hne0.symm
      let r : ℝ := 1 - a * z.2
      have hr0 : 0 ≤ r := by
        have h1 : a * z.2 ≤ 1 * 1 := mul_le_mul ha.2.le hz2.2.2 hz2.2.1 zero_le_one
        dsimp [r]
        linarith
      have hr1 : r < 1 := by
        dsimp [r]
        linarith [mul_pos ha.1 hy0]
      refine ⟨(r : ℂ), ?_, ?_, ?_⟩
      · exact_mod_cast hr1.ne
      · rw [charpoly_jacobiMatrix2D_sec3W_mem_sec3Z2 hz2]
        simp [Polynomial.IsRoot, r]
      · rw [Complex.norm_real, Real.norm_of_nonneg hr0]
        exact hr1

end Sec3Jacobian

/-! ### Section 3.3 and Section 5(a)–(b): Invariant Lines, Limit Sets, and Survival Laws -/

section Sec3LimitsAndBio

/-- Invariant line `M_c = {(x, y) ∈ [0, 1] × [0, 1] | x / a + y / (1 - b) = c}`. -/
def sec3InvLine (a b c : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | z.1 / a + z.2 / (1 - b) = c}

/-- Membership characterization for `Dynamics.sec3InvLine`. -/
@[simp, grind =]
theorem mem_sec3InvLine_iff {a b c : ℝ} {z : ℝ × ℝ} :
    z ∈ sec3InvLine a b c ↔
      z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 / a + z.2 / (1 - b) = c :=
  Iff.rfl

/-- Every point of `[0, 1] × [0, 1]` lies in `sec3InvLine a b (z.1 / a + z.2 / (1 - b))`. -/
theorem mem_sec3InvLine_self (a b : ℝ) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    z ∈ sec3InvLine a b (z.1 / a + z.2 / (1 - b)) :=
  ⟨hz, rfl⟩

/-- Invariance of `sec3InvLine`: for `a, b ∈ (0, 1)`, `sec3W a b` maps `sec3InvLine a b c` into
itself. -/
theorem mapsTo_sec3W_sec3InvLine {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (c : ℝ) :
    MapsTo (sec3W a b) (sec3InvLine a b c) (sec3InvLine a b c) := by
  rintro ⟨x, y⟩ ⟨hz, hc⟩
  refine ⟨sec3W_mapsTo_unitSquare (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hz, ?_⟩
  simp only [sec3W_fst, sec3W_snd]
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  rw [← hc]
  field_simp [ha0, hb1]
  ring

/-- Covering identity: the unit square `[0, 1] × [0, 1]` is the union of the invariant lines
`sec3InvLine a b c` over `c : ℝ`. -/
theorem iUnion_sec3InvLine (a b : ℝ) :
    (⋃ c : ℝ, sec3InvLine a b c) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext z
  simp only [Set.mem_iUnion, mem_sec3InvLine_iff]
  exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ⟨z.1 / a + z.2 / (1 - b), hz, rfl⟩⟩

private lemma sec3W_iterate_mono_anti {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ sec3InvLine a b c) :
    Monotone (fun n ↦ ((sec3W a b)^[n] z₀).1) ∧
      Antitone (fun n ↦ ((sec3W a b)^[n] z₀).2) := by
  have inv : ∀ n, (sec3W a b)^[n] z₀ ∈ sec3InvLine a b c := fun n ↦
    (mapsTo_sec3W_sec3InvLine ha hb c).iterate n hz₀
  refine ⟨monotone_nat_of_le_succ fun n ↦ ?_, antitone_nat_of_succ_le fun n ↦ ?_⟩
  · rw [Function.iterate_succ_apply', sec3W_fst]
    have hz := (inv n).1
    have hnonneg : 0 ≤ a * (1 - ((sec3W a b)^[n] z₀).1) * ((sec3W a b)^[n] z₀).2 :=
      mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr hz.1.2)) hz.2.1
    linarith
  · rw [Function.iterate_succ_apply', sec3W_snd]
    have hz := (inv n).1
    have hle1 : ((sec3W a b)^[n] z₀).1 + b * (1 - ((sec3W a b)^[n] z₀).1) ≤ 1 := by
      have hmul : b * (1 - ((sec3W a b)^[n] z₀).1) ≤ 1 * (1 - ((sec3W a b)^[n] z₀).1) :=
        mul_le_mul_of_nonneg_right hb.2.le (sub_nonneg.mpr hz.1.2)
      linarith
    have hdiff :
        ((sec3W a b)^[n] z₀).2 *
            (((sec3W a b)^[n] z₀).1 + b * (1 - ((sec3W a b)^[n] z₀).1)) ≤
          ((sec3W a b)^[n] z₀).2 * 1 :=
      mul_le_mul_of_nonneg_left hle1 hz.2.1
    simpa using hdiff

private lemma sec3W_iterate_limit_eqns {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ sec3InvLine a b c) :
    ∃ xStar yStar : ℝ,
      Tendsto (fun n ↦ ((sec3W a b)^[n] z₀).1) atTop (𝓝 xStar) ∧
        Tendsto (fun n ↦ ((sec3W a b)^[n] z₀).2) atTop (𝓝 yStar) ∧
        0 ≤ xStar ∧ xStar ≤ 1 ∧ 0 ≤ yStar ∧ yStar ≤ 1 ∧
        (xStar = 1 ∨ yStar = 0) ∧ xStar / a + yStar / (1 - b) = c := by
  let x : ℕ → ℝ := fun n ↦ ((sec3W a b)^[n] z₀).1
  let y : ℕ → ℝ := fun n ↦ ((sec3W a b)^[n] z₀).2
  have inv : ∀ n, (sec3W a b)^[n] z₀ ∈ sec3InvLine a b c := fun n ↦
    (mapsTo_sec3W_sec3InvLine ha hb c).iterate n hz₀
  obtain ⟨hmono, hanti⟩ := sec3W_iterate_mono_anti ha hb hz₀
  have hbdd_x : BddAbove (Set.range x) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (inv n).1.1.2⟩
  have hbdd_y : BddBelow (Set.range y) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (inv n).1.2.1⟩
  let xStar : ℝ := ⨆ n, x n
  let yStar : ℝ := ⨅ n, y n
  have hx : Tendsto x atTop (𝓝 xStar) := tendsto_atTop_ciSup hmono hbdd_x
  have hy : Tendsto y atTop (𝓝 yStar) := tendsto_atTop_ciInf hanti hbdd_y
  have hx0 : 0 ≤ xStar := ge_of_tendsto hx (Eventually.of_forall fun n ↦ (inv n).1.1.1)
  have hx1 : xStar ≤ 1 := le_of_tendsto hx (Eventually.of_forall fun n ↦ (inv n).1.1.2)
  have hy0 : 0 ≤ yStar := ge_of_tendsto hy (Eventually.of_forall fun n ↦ (inv n).1.2.1)
  have hy1 : yStar ≤ 1 := le_of_tendsto hy (Eventually.of_forall fun n ↦ (inv n).1.2.2)
  have hnext : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx
  have hstep :
      Tendsto (fun n ↦ x n + a * (1 - x n) * y n) atTop
        (𝓝 (xStar + a * (1 - xStar) * yStar)) :=
    hx.add (((tendsto_const_nhds.sub hx).const_mul a).mul hy)
  have hstep_eq : (fun n ↦ x (n + 1)) = fun n ↦ x n + a * (1 - x n) * y n := by
    ext n
    dsimp only [x, y]
    rw [Function.iterate_succ_apply', sec3W_fst]
  rw [hstep_eq] at hnext
  have hfixed_eq : xStar + a * (1 - xStar) * yStar = xStar :=
    tendsto_nhds_unique hstep hnext
  have hmul0 : a * (1 - xStar) * yStar = 0 := by linarith
  have hxy_or : xStar = 1 ∨ yStar = 0 := by
    rcases mul_eq_zero.mp hmul0 with hax | hyz
    · rcases mul_eq_zero.mp hax with ha0 | hx1z
      · exact (ha.1.ne' ha0).elim
      · left; linarith
    · right; exact hyz
  have hline_tend :
      Tendsto (fun n ↦ x n / a + y n / (1 - b)) atTop (𝓝 (xStar / a + yStar / (1 - b))) :=
    (hx.div_const a).add (hy.div_const (1 - b))
  have hline_const : (fun n ↦ x n / a + y n / (1 - b)) = fun _ ↦ c := by
    ext n
    exact (inv n).2
  rw [hline_const] at hline_tend
  have hline_eq : xStar / a + yStar / (1 - b) = c :=
    tendsto_nhds_unique hline_tend tendsto_const_nhds
  exact ⟨xStar, yStar, hx, hy, hx0, hx1, hy0, hy1, hxy_or, hline_eq⟩

/-- Trajectory convergence for `Dynamics.sec3W a b` in the case `a * c < 1`: the limit is
`(a * c, 0) ∈ sec3Z1`. -/
theorem tendsto_sec3W_iterate_of_lt {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ sec3InvLine a b c) (hac : a * c < 1) :
    Tendsto (fun n ↦ (sec3W a b)^[n] z₀) atTop (𝓝 (a * c, 0)) ∧ (a * c, 0) ∈ sec3Z1 := by
  obtain ⟨xStar, yStar, hx, hy, hx0, _, hy0, _, hxy_or, hline_eq⟩ :=
    sec3W_iterate_limit_eqns ha hb hz₀
  have ha0 : a ≠ 0 := ha.1.ne'
  have hx_ne1 : xStar ≠ 1 := by
    intro hx1
    rw [hx1] at hline_eq
    have hy_neg : yStar / (1 - b) < 0 := by
      have : 1 / a + yStar / (1 - b) = c := hline_eq
      have h1 : yStar / (1 - b) = (a * c - 1) / a := by
        field_simp [ha0] at this ⊢
        linarith
      rw [h1]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hac) ha.1
    have hy_nonneg : 0 ≤ yStar / (1 - b) := div_nonneg hy0 (sub_pos.mpr hb.2).le
    linarith
  have hyStar : yStar = 0 := Or.resolve_left hxy_or hx_ne1
  have hxStar : xStar = a * c := by
    rw [hyStar, zero_div, add_zero] at hline_eq
    field_simp [ha0] at hline_eq ⊢
    exact hline_eq
  rw [hxStar] at hx
  rw [hyStar] at hy
  refine ⟨hx.prodMk_nhds hy, ⟨⟨?_, hac⟩, rfl⟩⟩
  rw [← hxStar]
  exact hx0

/-- Trajectory convergence for `Dynamics.sec3W a b` in the case `1 ≤ a * c`: the limit is
`(1, (a * c - 1) * (1 - b) / a) ∈ sec3Z2`. -/
theorem tendsto_sec3W_iterate_of_ge {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ sec3InvLine a b c) (hac : 1 ≤ a * c) :
    Tendsto (fun n ↦ (sec3W a b)^[n] z₀) atTop (𝓝 (1, (a * c - 1) * (1 - b) / a)) ∧
      ((1 : ℝ), (a * c - 1) * (1 - b) / a) ∈ sec3Z2 := by
  obtain ⟨xStar, yStar, hx, hy, _, hx1, hy0, hy1, hxy_or, hline_eq⟩ :=
    sec3W_iterate_limit_eqns ha hb hz₀
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hxStar : xStar = 1 := by
    rcases hxy_or with hx_eq1 | hy_eq0
    · exact hx_eq1
    · rw [hy_eq0, zero_div, add_zero] at hline_eq
      have hge1 : 1 ≤ xStar := by
        have hxac : xStar = a * c := by
          field_simp [ha0] at hline_eq ⊢
          exact hline_eq
        linarith
      exact le_antisymm hx1 hge1
  have hyStar : yStar = (a * c - 1) * (1 - b) / a := by
    rw [hxStar] at hline_eq
    field_simp [ha0, hb1] at hline_eq ⊢
    linarith
  rw [hxStar] at hx
  rw [hyStar] at hy
  refine ⟨hx.prodMk_nhds hy, ⟨rfl, ⟨?_, ?_⟩⟩⟩
  · rw [← hyStar]; exact hy0
  · rw [← hyStar]; exact hy1

/-- For `a, b ∈ (0, 1)` and any `z₀ ∈ sec3InvLine a b c`, the trajectory `(sec3W a b)^[n] z₀`
converges to `(a * c, 0)` if `a * c < 1` and to `(1, (a * c - 1) * (1 - b) / a)` if
`1 ≤ a * c`. -/
theorem tendsto_sec3W_iterate {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ sec3InvLine a b c) :
    Tendsto (fun n ↦ (sec3W a b)^[n] z₀) atTop
      (𝓝 (if a * c < 1 then (a * c, 0) else (1, (a * c - 1) * (1 - b) / a))) := by
  by_cases hac : a * c < 1
  · simp only [hac, ↓reduceIte]
    exact (tendsto_sec3W_iterate_of_lt ha hb hz₀ hac).1
  · simp only [hac, ↓reduceIte]
    exact (tendsto_sec3W_iterate_of_ge ha hb hz₀ (le_of_not_gt hac)).1

/-- Trajectory convergence for `Dynamics.sec3V` in the case `a * c < 1`: all iterates converge to
`((a * c, 1 - a * c), (0, 1)) ∈ sec3SimplexZ1`. -/
theorem tendsto_sec3V_iterate_of_lt {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (hac : a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) < 1) :
    let c := z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)
    have h01 : a * c ∈ Icc (0 : ℝ) 1 := by
      have hz0 := mem_sec3InvLine_self a b (squareSimplexEquiv z₀).2
      exact (tendsto_sec3W_iterate_of_lt ha hb hz0 hac).2.1.1 |> fun h0 ↦ ⟨h0, hac.le⟩
    let zStar : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) :=
      (StdSimplex.duple 0 1 h01.1 (sub_nonneg.mpr h01.2) (add_sub_cancel _ _),
        StdSimplex.single 1)
    Tendsto (fun n ↦ (sec3V a b (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb))^[n] z₀)
      atTop (𝓝 zStar) ∧ zStar ∈ sec3SimplexZ1 := by
  intro c h01 zStar
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  have hz0 : (squareSimplexEquiv z₀).1 ∈ sec3InvLine a b c :=
    mem_sec3InvLine_self a b (squareSimplexEquiv z₀).2
  obtain ⟨htend, hz1⟩ := tendsto_sec3W_iterate_of_lt ha hb hz0 hac
  let pStar : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ⟨(a * c, 0), ⟨h01, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hzStar_eq : squareSimplexEquiv.symm pStar = zStar := by
    ext i
    · rfl
    · fin_cases i
      · simp [zStar, pStar]
      · simp [zStar, pStar]
  have htend_sub :
      Tendsto (fun n ↦ squareSimplexEquiv ((sec3V a b ha' hb')^[n] z₀)) atTop (𝓝 pStar) := by
    rw [tendsto_subtype_rng]
    exact htend.congr fun n ↦ (squareSimplexEquiv_sec3V_iterate ha' hb' n z₀).symm
  have htend_V : Tendsto (fun n ↦ (sec3V a b ha' hb')^[n] z₀) atTop (𝓝 zStar) := by
    rw [← hzStar_eq]
    have hsymm := (squareSimplexEquiv.symm.continuous.tendsto pStar).comp htend_sub
    simpa [Function.comp_def] using hsymm
  refine ⟨htend_V, ?_⟩
  rw [mem_sec3SimplexZ1_iff]
  refine ⟨?_, ?_, by simp [zStar], by simp [zStar]⟩
  · simp only [zStar, StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero, mem_Ico]
    exact ⟨h01.1, hac⟩
  · simp [zStar]

/-- Trajectory convergence for `Dynamics.sec3V` in the case `1 ≤ a * c`: all iterates converge to
`((1, 0), ((a * c - 1) * (1 - b) / a, 1 - (a * c - 1) * (1 - b) / a)) ∈ sec3SimplexZ2`. -/
theorem tendsto_sec3V_iterate_of_ge {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (hac : 1 ≤ a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b))) :
    let c := z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)
    let yStar := (a * c - 1) * (1 - b) / a
    have hy01 : yStar ∈ Icc (0 : ℝ) 1 := by
      have hz0 := mem_sec3InvLine_self a b (squareSimplexEquiv z₀).2
      exact (tendsto_sec3W_iterate_of_ge ha hb hz0 hac).2.2
    let zStar : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) :=
      (StdSimplex.single 0,
        StdSimplex.duple 0 1 hy01.1 (sub_nonneg.mpr hy01.2) (add_sub_cancel _ _))
    Tendsto (fun n ↦ (sec3V a b (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb))^[n] z₀)
      atTop (𝓝 zStar) ∧ zStar ∈ sec3SimplexZ2 := by
  intro c yStar hy01 zStar
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  have hz0 : (squareSimplexEquiv z₀).1 ∈ sec3InvLine a b c :=
    mem_sec3InvLine_self a b (squareSimplexEquiv z₀).2
  obtain ⟨htend, _⟩ := tendsto_sec3W_iterate_of_ge ha hb hz0 hac
  let pStar : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ⟨(1, yStar), ⟨⟨zero_le_one, le_rfl⟩, hy01⟩⟩
  have hzStar_eq : squareSimplexEquiv.symm pStar = zStar := by
    ext i
    · fin_cases i
      · simp [zStar, pStar]
      · simp [zStar, pStar]
    · rfl
  have htend_sub :
      Tendsto (fun n ↦ squareSimplexEquiv ((sec3V a b ha' hb')^[n] z₀)) atTop (𝓝 pStar) := by
    rw [tendsto_subtype_rng]
    exact htend.congr fun n ↦ (squareSimplexEquiv_sec3V_iterate ha' hb' n z₀).symm
  have htend_V : Tendsto (fun n ↦ (sec3V a b ha' hb')^[n] z₀) atTop (𝓝 zStar) := by
    rw [← hzStar_eq]
    have hsymm := (squareSimplexEquiv.symm.continuous.tendsto pStar).comp htend_sub
    simpa [Function.comp_def] using hsymm
  refine ⟨htend_V, ?_⟩
  rw [mem_sec3SimplexZ2_iff]
  refine ⟨by simp [zStar], by simp [zStar], ?_, ?_⟩
  · simp only [zStar, StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero, mem_Icc]
    exact hy01
  · simp [zStar]

/-- For `a, b ∈ (0, 1)` and any initial state `z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)`,
the trajectory `(sec3V ...)^[n] z₀` converges in `StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)` to
`(ac, 1 - ac; 0, 1) ∈ 𝓩₁` when `ac < 1` and to
`(1, 0; (ac - 1)(1 - b)/a, 1 - (ac - 1)(1 - b)/a) ∈ 𝓩₂` when `1 ≤ ac`. -/
theorem tendsto_sec3V_iterate {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    let c := z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)
    ∃ zStar ∈ sec3SimplexZ1 ∪ sec3SimplexZ2,
      Tendsto (fun n ↦ (sec3V a b (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb))^[n] z₀)
        atTop (𝓝 zStar) ∧
        (a * c < 1 →
          zStar ∈ sec3SimplexZ1 ∧ zStar.1.weights 0 = a * c ∧ zStar.1.weights 1 = 1 - a * c ∧
            zStar.2.weights 0 = 0 ∧ zStar.2.weights 1 = 1) ∧
        (1 ≤ a * c →
          zStar ∈ sec3SimplexZ2 ∧ zStar.1.weights 0 = 1 ∧ zStar.1.weights 1 = 0 ∧
            zStar.2.weights 0 = (a * c - 1) * (1 - b) / a ∧
            zStar.2.weights 1 = 1 - (a * c - 1) * (1 - b) / a) := by
  intro c
  by_cases hac : a * c < 1
  · obtain ⟨htend, hz1⟩ := tendsto_sec3V_iterate_of_lt ha hb z₀ hac
    refine ⟨_, Or.inl hz1, htend, fun _ ↦ ?_, fun hge ↦ absurd hge (not_le_of_gt hac)⟩
    refine ⟨hz1, ?_, ?_, ?_, ?_⟩ <;> simp [c]
  · have hge : 1 ≤ a * c := le_of_not_gt hac
    obtain ⟨htend, hz2⟩ := tendsto_sec3V_iterate_of_ge ha hb z₀ hge
    refine ⟨_, Or.inr hz2, htend, fun hlt ↦ absurd hlt (not_lt_of_ge hge), fun _ ↦ ?_⟩
    refine ⟨hz2, ?_, ?_, ?_, ?_⟩ <;> simp [c]

/-- For `a, b ∈ (0, 1)`, the fixed-point set of `Dynamics.sec3V` is infinite, containing a continuum
of equilibria parameterized by `[0, 1)`. -/
theorem infinite_fixedPoints_sec3V {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    (fixedPoints (sec3V a b (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb))).Infinite := by
  rw [fixedPoints_sec3V ha hb]
  let f : Ico (0 : ℝ) 1 → StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) := fun x ↦
    (StdSimplex.duple 0 1 x.2.1 (sub_nonneg.mpr x.2.2.le) (add_sub_cancel _ _),
      StdSimplex.single 1)
  have hsub : Set.range f ⊆ sec3SimplexZ1 ∪ sec3SimplexZ2 := by
    rintro _ ⟨x, rfl⟩
    left
    refine ⟨?_, rfl⟩
    simp only [f, StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero]
    exact x.2
  have hinj : Injective f := by
    intro x y hxy
    apply Subtype.ext
    have h0 := congr_arg (fun z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) ↦ z.1.weights 0) hxy
    simpa [f] using h0
  have hIco : Infinite (Ico (0 : ℝ) 1) := (Ico_infinite zero_lt_one).to_subtype
  exact (Set.infinite_range_of_injective hinj).mono hsub

private lemma tendsto_sec3_weights_of_tendsto
    {u : ℕ → StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)}
    {zStar : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)}
    (hu : Tendsto u atTop (𝓝 zStar)) :
    Tendsto (fun n ↦ (u n).1.weights 0) atTop (𝓝 (zStar.1.weights 0)) ∧
      Tendsto (fun n ↦ (u n).1.weights 1) atTop (𝓝 (zStar.1.weights 1)) ∧
      Tendsto (fun n ↦ (u n).2.weights 0) atTop (𝓝 (zStar.2.weights 0)) ∧
      Tendsto (fun n ↦ (u n).2.weights 1) atTop (𝓝 (zStar.2.weights 1)) := by
  have hcF0 : Continuous fun z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) ↦ z.1.weights 0 :=
    (StdSimplex.continuous_weights_apply ℝ (0 : Fin 2)).comp continuous_fst
  have hcF1 : Continuous fun z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) ↦ z.1.weights 1 :=
    (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp continuous_fst
  have hcM0 : Continuous fun z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) ↦ z.2.weights 0 :=
    (StdSimplex.continuous_weights_apply ℝ (0 : Fin 2)).comp continuous_snd
  have hcM1 : Continuous fun z : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) ↦ z.2.weights 1 :=
    (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp continuous_snd
  exact ⟨(hcF0.tendsto zStar).comp hu, (hcF1.tendsto zStar).comp hu,
    (hcM0.tendsto zStar).comp hu, (hcM1.tendsto zStar).comp hu⟩

/-- If the initial probability of female type 2 exceeds `a * y₀ / (1 - b)`, then the female type
probabilities converge to `x₀ + a * y₀ / (1 - b)` and `1 - x₀ - a * y₀ / (1 - b)` (with the
second strictly positive, and the first strictly positive whenever `0 < x₀ ∨ 0 < y₀`), male type 2
converges to `1`, and male type 1 disappears (`0`). -/
theorem sec3_bio_survival_gt {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (hgt : a * z₀.2.weights 0 / (1 - b) < z₀.1.weights 1) :
    let ha' := Ioo_subset_Icc_self ha
    let hb' := Ioo_subset_Icc_self hb
    let x1Star := z₀.1.weights 0 + a * z₀.2.weights 0 / (1 - b)
    let x2Star := 1 - z₀.1.weights 0 - a * z₀.2.weights 0 / (1 - b)
    Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).1.weights 0) atTop (𝓝 x1Star) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).1.weights 1) atTop (𝓝 x2Star) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).2.weights 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).2.weights 1) atTop (𝓝 1) ∧
      0 < x2Star ∧ (0 < z₀.1.weights 0 ∨ 0 < z₀.2.weights 0 → 0 < x1Star) := by
  intro ha' hb' x1Star x2Star
  have hx_tot := z₀.1.total_fin_two
  have ha0 : a ≠ 0 := ha.1.ne'
  have hac_eq : a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) = x1Star := by
    dsimp [x1Star]
    field_simp [ha0]
  have hac : a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) < 1 := by
    rw [hac_eq]
    dsimp [x1Star]
    linarith
  obtain ⟨htend, _⟩ := tendsto_sec3V_iterate_of_lt ha hb z₀ hac
  obtain ⟨ht0, ht1, ht2, ht3⟩ := tendsto_sec3_weights_of_tendsto htend
  simp only [StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, add_zero, zero_add, hac_eq,
    StdSimplex.weights_single] at ht0 ht1 ht2 ht3
  have hx2' : 1 - x1Star = x2Star := by
    dsimp [x1Star, x2Star]
    ring
  rw [hx2'] at ht1
  refine ⟨ht0, ht1, ht2, ht3, ?_, ?_⟩
  · dsimp [x2Star]
    linarith
  · rintro (hx0 | hy0)
    · have hnonneg : 0 ≤ a * z₀.2.weights 0 / (1 - b) :=
        div_nonneg (mul_nonneg ha.1.le (z₀.2.weights_nonneg 0)) (sub_pos.mpr hb.2).le
      dsimp [x1Star]
      linarith
    · have hpos : 0 < a * z₀.2.weights 0 / (1 - b) :=
        div_pos (mul_pos ha.1 hy0) (sub_pos.mpr hb.2)
      have hx0 : 0 ≤ z₀.1.weights 0 := z₀.1.weights_nonneg 0
      dsimp [x1Star]
      linarith

/-- If the initial probability of female type 2 is less than `a * y₀ / (1 - b)`, then the male
type probabilities converge to `(1 - b) * (x₀ - 1) / a + y₀` and
`1 - ((1 - b) * (x₀ - 1) / a + y₀)` (with the first strictly positive, and the second strictly
positive whenever `x₀ < 1 ∨ y₀ < 1`), female type 1 converges to `1`, and female type 2 disappears
(`0`). -/
theorem sec3_bio_survival_lt {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (hlt : z₀.1.weights 1 < a * z₀.2.weights 0 / (1 - b)) :
    let ha' := Ioo_subset_Icc_self ha
    let hb' := Ioo_subset_Icc_self hb
    let y1Star := (1 - b) * (z₀.1.weights 0 - 1) / a + z₀.2.weights 0
    let y2Star := 1 - ((1 - b) * (z₀.1.weights 0 - 1) / a + z₀.2.weights 0)
    Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).1.weights 0) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).1.weights 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).2.weights 0) atTop (𝓝 y1Star) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).2.weights 1) atTop (𝓝 y2Star) ∧
      0 < y1Star ∧ (z₀.1.weights 0 < 1 ∨ z₀.2.weights 0 < 1 → 0 < y2Star) := by
  intro ha' hb' y1Star y2Star
  have hx_tot := z₀.1.total_fin_two
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hac : 1 ≤ a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) := by
    have heq : a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) =
        z₀.1.weights 0 + a * z₀.2.weights 0 / (1 - b) := by
      field_simp [ha0]
    rw [heq]
    linarith
  have hy1_eq :
      (a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) - 1) * (1 - b) / a = y1Star := by
    dsimp [y1Star]
    field_simp [ha0, hb1]
    ring
  obtain ⟨htend, _⟩ := tendsto_sec3V_iterate_of_ge ha hb z₀ hac
  obtain ⟨ht0, ht1, ht2, ht3⟩ := tendsto_sec3_weights_of_tendsto htend
  simp only [StdSimplex.weights_single, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply, zero_ne_one, add_zero,
    zero_add, hy1_eq] at ht0 ht1 ht2 ht3
  refine ⟨ht0, ht1, ht2, ht3, ?_, ?_⟩
  · have hpos_diff : 0 < a * z₀.2.weights 0 / (1 - b) - z₀.1.weights 1 := sub_pos.mpr hlt
    have hmul : 0 < ((1 - b) / a) * (a * z₀.2.weights 0 / (1 - b) - z₀.1.weights 1) :=
      mul_pos (div_pos (sub_pos.mpr hb.2) ha.1) hpos_diff
    have heq : ((1 - b) / a) * (a * z₀.2.weights 0 / (1 - b) - z₀.1.weights 1) = y1Star := by
      dsimp [y1Star]
      have hx1 : z₀.1.weights 1 = 1 - z₀.1.weights 0 := by linarith
      rw [hx1]
      field_simp [ha0, hb1]
      ring
    linarith
  · rintro (hx1 | hy1)
    · have hlt' : (1 - b) * (z₀.1.weights 0 - 1) / a < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hb.2) (sub_neg.mpr hx1)) ha.1
      have hy1_le : z₀.2.weights 0 ≤ 1 := z₀.2.weights_apply_le_one 0
      dsimp [y2Star]
      linarith
    · have hle0 : (1 - b) * (z₀.1.weights 0 - 1) / a ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hb.2).le
            (sub_nonpos.mpr (z₀.1.weights_apply_le_one 0))) ha.1.le
      dsimp [y2Star]
      linarith

/-- If the initial probability of female type 2 equals `a * y₀ / (1 - b)`, then female type 1 and
male type 2 both survive with probability `1`, while female type 2 and male type 1 both disappear
(`0`). -/
theorem sec3_bio_survival_eq {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (z₀ : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (heq : z₀.1.weights 1 = a * z₀.2.weights 0 / (1 - b)) :
    let ha' := Ioo_subset_Icc_self ha
    let hb' := Ioo_subset_Icc_self hb
    Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).1.weights 0) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).1.weights 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).2.weights 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec3V a b ha' hb')^[n] z₀).2.weights 1) atTop (𝓝 1) := by
  intro ha' hb'
  have hx_tot := z₀.1.total_fin_two
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hac_one : a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) = 1 := by
    have hsub : z₀.1.weights 0 = 1 - a * z₀.2.weights 0 / (1 - b) := by linarith
    rw [hsub]
    field_simp [ha0, hb1]
    ring
  obtain ⟨htend, _⟩ := tendsto_sec3V_iterate_of_ge ha hb z₀ hac_one.ge
  obtain ⟨ht0, ht1, ht2, ht3⟩ := tendsto_sec3_weights_of_tendsto htend
  have hy0 : (a * (z₀.1.weights 0 / a + z₀.2.weights 0 / (1 - b)) - 1) * (1 - b) / a = 0 := by
    rw [hac_one]
    ring
  simp only [StdSimplex.weights_single, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, StdSimplex.weights_duple, Finsupp.coe_add, Pi.add_apply, zero_ne_one, add_zero,
    zero_add, hy0] at ht0 ht1 ht2 ht3
  rw [sub_zero] at ht3
  exact ⟨ht0, ht1, ht2, ht3⟩

end Sec3LimitsAndBio

end Papers.arxiv_2303_03884
