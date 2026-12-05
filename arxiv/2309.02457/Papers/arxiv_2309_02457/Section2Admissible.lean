module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity of generalized
   Thurston's sphere packings on 3-dimensional manifolds with boundary", arXiv:2309.02457,
   https://arxiv.org/abs/2309.02457, DOI: https://doi.org/10.1142/s0219199724500354. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2309_02457.Section2Algebra
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible Space of Generalized Thurston's Sphere Packing Metrics on a Truncated Tetrahedron

This module formalizes Section 2 (Lemmas 2.3–2.7, Remarks 2.5, 2.8, 2.13, Corollary 2.9,
Theorem 2.10, Corollaries 2.11–2.12, and Section 2 errata counterexamples) of Xu and Zheng on
the admissible space of generalized Thurston's sphere packing metrics on a single weighted
truncated tetrahedron. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.posQuad4`, `Papers.arxiv_2309_02457.tetraAlgebraicSpace`,
  `Papers.arxiv_2309_02457.tetraGeometricSpace`, `Papers.arxiv_2309_02457.degenRegionV`:
  positive orthant, algebraic admissibility region `Q₂ > 0`, true geometric admissible space
  (including ultraparallel edge conditions `tetraEdgeCosh Φ r e > 1`), and degenerate branch
  regions `V_ν`.
- `Papers.arxiv_2309_02457.polyQ3_nonneg_of_coeffA_nonneg`,
  `Papers.arxiv_2309_02457.polyQ3_pos_of_coeffA_pos`,
  `Papers.arxiv_2309_02457.polyQ3_nonneg_of_arccos_one_third`,
  `Papers.arxiv_2309_02457.discrimDelta_eq_four_mul_polyQ3`,
  `Papers.arxiv_2309_02457.discrimDelta_pos_of_coeffA_pos`,
  `Papers.arxiv_2309_02457.not_two_nonpos_linearH`,
  `Papers.arxiv_2309_02457.not_four_pos_linearH`,
  `Papers.arxiv_2309_02457.existsUnique_neg_linearH`: Lemmas 2.3–2.7, Remarks 2.5 and 2.8,
  and Corollary 2.9.
- `Papers.arxiv_2309_02457.theorem_2_10_admissibleSpace_properties`: Theorem 2.10 (nonemptiness,
  openness, contractibility, homotopy equivalence to `ℝ⁴_{>0}`, path-connectedness, and simple
  connectedness) for both `tetraAlgebraicSpace` and `tetraGeometricSpace`.
- `Papers.arxiv_2309_02457.corollary_2_11_algebraicSpace_eq_posQuad`,
  `Papers.arxiv_2309_02457.corollary_2_11_algebraicSpace_eq_posQuad_of_angle_sums`,
  `Papers.arxiv_2309_02457.corollary_2_12_constant_weight_algebraicSpace`,
  `Papers.arxiv_2309_02457.remark_2_13_tangential_geometricSpace`: Corollaries 2.11–2.12 and
  Remark 2.13.
- `Papers.arxiv_2309_02457.erratum_ultraparallel_counterexample`,
  `Papers.arxiv_2309_02457.erratum_iff_remark_counterexample`: Section 2 errata counterexamples.
-/

public section

namespace Papers.arxiv_2309_02457

/-! ### Definitions of Admissible Spaces and Degenerate Branch Regions -/

/-- Open positive orthant `(0, ∞)⁴ ⊆ ℝ⁴`. -/
def posQuad4 : Set (Fin 4 → ℝ) := {r | ∀ ν, 0 < r ν}

theorem posQuad4_def : posQuad4 = {r : Fin 4 → ℝ | ∀ ν, 0 < r ν} := by rfl

@[simp]
theorem mem_posQuad4_iff (r : Fin 4 → ℝ) : r ∈ posQuad4 ↔ ∀ ν, 0 < r ν := by rfl

/-- Algebraic admissibility region `{r ∈ (0, ∞)⁴ | Q₂(Φ, tanh r) > 0}`. -/
def tetraAlgebraicSpace (Φ : Fin 6 → ℝ) : Set (Fin 4 → ℝ) :=
  {r | (∀ ν, 0 < r ν) ∧ 0 < polyQ2 Φ (tanhVec r)}

theorem tetraAlgebraicSpace_def :
    tetraAlgebraicSpace = fun Φ : Fin 6 → ℝ ↦ {r | (∀ ν, 0 < r ν) ∧ 0 < polyQ2 Φ (tanhVec r)} := by
  rfl

@[simp]
theorem mem_tetraAlgebraicSpace_iff (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) :
    r ∈ tetraAlgebraicSpace Φ ↔ (∀ ν, 0 < r ν) ∧ 0 < polyQ2 Φ (tanhVec r) := by rfl

/-- True geometric admissible space of a weighted truncated tetrahedron, requiring positive radii,
ultraparallel edge cosines `tetraEdgeCosh Φ r e > 1`, and vertex-triangle positivity `Q₂ > 0`. -/
def tetraGeometricSpace (Φ : Fin 6 → ℝ) : Set (Fin 4 → ℝ) :=
  {r | (∀ ν, 0 < r ν) ∧ (∀ e, 1 < tetraEdgeCosh Φ r e) ∧ 0 < polyQ2 Φ (tanhVec r)}

theorem tetraGeometricSpace_def :
    tetraGeometricSpace = fun Φ : Fin 6 → ℝ ↦
      {r | (∀ ν, 0 < r ν) ∧ (∀ e, 1 < tetraEdgeCosh Φ r e) ∧ 0 < polyQ2 Φ (tanhVec r)} := by rfl

@[simp]
theorem mem_tetraGeometricSpace_iff (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) :
    r ∈ tetraGeometricSpace Φ ↔
      (∀ ν, 0 < r ν) ∧ (∀ e, 1 < tetraEdgeCosh Φ r e) ∧ 0 < polyQ2 Φ (tanhVec r) := by rfl

/-- Degenerate upper-root region `V_ν` for the quadratic `-Q₂ = A_ν t_ν² + B_ν t_ν + C_ν`. -/
def degenRegionV (Φ : Fin 6 → ℝ) (ν : Fin 4) : Set (Fin 4 → ℝ) :=
  {r | (∀ ω, 0 < r ω) ∧
    (-coeffB Φ (tanhVec r) ν + Real.sqrt (discrimDelta Φ (tanhVec r) ν)) / (2 * coeffA Φ ν) ≤
      tanhVec r ν}

theorem degenRegionV_def :
    degenRegionV = fun Φ ν ↦
      {r | (∀ ω, 0 < r ω) ∧
        (-coeffB Φ (tanhVec r) ν + Real.sqrt (discrimDelta Φ (tanhVec r) ν)) / (2 * coeffA Φ ν) ≤
          tanhVec r ν} := by rfl

@[simp]
theorem mem_degenRegionV_iff (Φ : Fin 6 → ℝ) (ν : Fin 4) (r : Fin 4 → ℝ) :
    r ∈ degenRegionV Φ ν ↔
      (∀ ω, 0 < r ω) ∧
        (-coeffB Φ (tanhVec r) ν + Real.sqrt (discrimDelta Φ (tanhVec r) ν)) / (2 * coeffA Φ ν) ≤
          tanhVec r ν := by rfl

/-- Sum of the three edge weights on the tetrahedral face opposite vertex `ν : Fin 4`. -/
def faceAngleSum (Φ : Fin 6 → ℝ) (ν : Fin 4) : ℝ :=
  match ν with
  | 0 => Φ 3 + Φ 4 + Φ 5
  | 1 => Φ 1 + Φ 2 + Φ 5
  | 2 => Φ 0 + Φ 2 + Φ 4
  | 3 => Φ 0 + Φ 1 + Φ 3

@[simp] theorem faceAngleSum_zero (Φ : Fin 6 → ℝ) : faceAngleSum Φ 0 = Φ 3 + Φ 4 + Φ 5 := by rfl
@[simp] theorem faceAngleSum_one (Φ : Fin 6 → ℝ) : faceAngleSum Φ 1 = Φ 1 + Φ 2 + Φ 5 := by rfl
@[simp] theorem faceAngleSum_two (Φ : Fin 6 → ℝ) : faceAngleSum Φ 2 = Φ 0 + Φ 2 + Φ 4 := by rfl
@[simp] theorem faceAngleSum_three (Φ : Fin 6 → ℝ) : faceAngleSum Φ 3 = Φ 0 + Φ 1 + Φ 3 := by rfl

/-! ### Private Auxiliary Lemmas on Weights, Cosines, and Permutations -/

private theorem arccos_one_third_lt_pi_div_two : Real.arccos (1 / 3) < Real.pi / 2 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.arcsin_pos.mpr (show (0 : ℝ) < 1 / 3 by norm_num)]

private theorem cos_mem_Icc_of_mem_Icc_pi_div_two {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos x ∈ Set.Icc 0 1 :=
  ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩, Real.cos_le_one x⟩

private theorem mem_Icc_pi_div_two_of_arccos_one_third {x : ℝ}
    (hx : x ∈ Set.Icc 0 (Real.arccos (1 / 3))) : x ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨hx.1, hx.2.trans arccos_one_third_lt_pi_div_two.le⟩

private theorem cos_mem_Icc_one_third_of_arccos {x : ℝ}
    (hx : x ∈ Set.Icc 0 (Real.arccos (1 / 3))) : Real.cos x ∈ Set.Icc (1 / 3 : ℝ) 1 := by
  refine ⟨?_, Real.cos_le_one x⟩
  have hle : Real.arccos (1 / 3) ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos (Real.arccos (1 / 3)) ≤ Real.cos x :=
    Real.strictAntiOn_cos.antitoneOn ⟨hx.1, hx.2.trans hle⟩
      ⟨Real.arccos_nonneg _, hle⟩ hx.2
  rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hcos

private theorem eq_zero_of_cos_eq_one_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2))
    (hcos : Real.cos x = 1) : x = 0 :=
  Real.injOn_cos ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ ⟨le_rfl, Real.pi_pos.le⟩
    (by simpa using hcos)

private theorem eq_pi_div_two_of_cos_eq_zero_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2))
    (hcos : Real.cos x = 0) : x = Real.pi / 2 :=
  Real.injOn_cos ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by simpa [Real.cos_pi_div_two] using hcos)

private theorem exists_perm_pair {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = μ ∧ σ 1 = ν := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have hτ₁0 : τ₁ 0 = μ := Equiv.swap_apply_left 0 μ
  have hne0 : τ₁ ν ≠ 0 := by
    intro h0
    have h1 : τ₁ (τ₁ ν) = τ₁ 0 := congrArg τ₁ h0
    rw [Equiv.swap_apply_self, hτ₁0] at h1
    exact hμν h1.symm
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 (τ₁ ν)
  refine ⟨τ₁ * τ₂, ?_, ?_⟩
  · change τ₁ (τ₂ 0) = μ
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm, hτ₁0]
  · change τ₁ (τ₂ 1) = ν
    rw [Equiv.swap_apply_left 1 (τ₁ ν), Equiv.swap_apply_self]

/-! ### Lemma 2.3: Non-Negativity, Positivity, and Monotonicity of `Q₃` -/

/-- Exact decomposition of `polyQ3 Φ` around `coeffA Φ 0`. -/
theorem polyQ3_eq_coeffA_zero_add (Φ : Fin 6 → ℝ) :
    let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
    let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
    polyQ3 Φ = coeffA Φ 0 + a ^ 2 * (1 - f ^ 2) + b ^ 2 * (1 - e ^ 2) + c ^ 2 * (1 - d ^ 2)
      + 2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
      + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f := by
  simp only [polyQ3_apply, coeffA_zero]; ring

private theorem polyQ3_sub_coeffA_zero_nonneg {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ polyQ3 Φ - coeffA Φ 0 := by
  set a := Real.cos (Φ 0); set b := Real.cos (Φ 1); set c := Real.cos (Φ 2)
  set d := Real.cos (Φ 3); set e := Real.cos (Φ 4); set f := Real.cos (Φ 5)
  have h0 := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 0)
  have h1 := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 1)
  have h2 := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 2)
  have h3 := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 3)
  have h4 := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 4)
  have h5 := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 5)
  have ha := h0.1; have hb := h1.1; have hcc := h2.1
  have hd := h3.1; have he := h4.1; have hf := h5.1
  have hsq3 : 0 ≤ 1 - d ^ 2 := by nlinarith [h3.1, h3.2]
  have hsq4 : 0 ≤ 1 - e ^ 2 := by nlinarith [h4.1, h4.2]
  have hsq5 : 0 ≤ 1 - f ^ 2 := by nlinarith [h5.1, h5.2]
  have heq : polyQ3 Φ - coeffA Φ 0 =
      a ^ 2 * (1 - f ^ 2) + b ^ 2 * (1 - e ^ 2) + c ^ 2 * (1 - d ^ 2)
      + 2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
      + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f := by
    linarith [polyQ3_eq_coeffA_zero_add Φ]
  rw [heq]; positivity

/-- Lemma 2.3 (non-negative form): if `Φ ∈ [0, π / 2]⁶` and some `coeffA Φ ν ≥ 0`, then
`polyQ3 Φ ≥ 0`. -/
theorem polyQ3_nonneg_of_coeffA_nonneg {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hA : ∃ ν, 0 ≤ coeffA Φ ν) :
    0 ≤ polyQ3 Φ := by
  rcases hA with ⟨ν, hν⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 ν
  have hΨ : ∀ e, permWeight σ Φ e ∈ Set.Icc 0 (Real.pi / 2) := fun e ↦ by
    rw [permWeight_apply]; exact hΦ (permEdge σ e)
  have hA0 : 0 ≤ coeffA (permWeight σ Φ) 0 := by
    rw [coeffA_permWeight, Equiv.swap_apply_left]; exact hν
  have hdiff := polyQ3_sub_coeffA_zero_nonneg hΨ
  rw [polyQ3_permWeight] at hdiff
  linarith

/-- Lemma 2.3 (strict form): if `Φ ∈ [0, π / 2]⁶` and some `coeffA Φ ν > 0`, then
`polyQ3 Φ > 0`. -/
theorem polyQ3_pos_of_coeffA_pos {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hA : ∃ ν, 0 < coeffA Φ ν) :
    0 < polyQ3 Φ := by
  rcases hA with ⟨ν, hν⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 ν
  have hΨ : ∀ e, permWeight σ Φ e ∈ Set.Icc 0 (Real.pi / 2) := fun e ↦ by
    rw [permWeight_apply]; exact hΦ (permEdge σ e)
  have hA0 : 0 < coeffA (permWeight σ Φ) 0 := by
    rw [coeffA_permWeight, Equiv.swap_apply_left]; exact hν
  have hdiff := polyQ3_sub_coeffA_zero_nonneg hΨ
  rw [polyQ3_permWeight] at hdiff
  linarith

private theorem polyQ1_sub_polyQ1 (x y : Fin 6 → ℝ) :
    polyQ1 x - polyQ1 y =
      (x 0 - y 0) * ((x 0 + y 0) * (1 - x 5 ^ 2) + 2 * (x 1 * x 3 + x 2 * x 4
        + x 1 * x 4 * x 5 + x 2 * x 3 * x 5))
      + (x 1 - y 1) * ((x 1 + y 1) * (1 - x 4 ^ 2) + 2 * (y 0 * x 3 + x 2 * x 5
        + y 0 * x 4 * x 5 + x 2 * x 3 * x 4))
      + (x 2 - y 2) * ((x 2 + y 2) * (1 - x 3 ^ 2) + 2 * (y 0 * x 4 + y 1 * x 5
        + y 0 * x 3 * x 5 + y 1 * x 3 * x 4))
      + (x 3 - y 3) * ((x 3 + y 3) * (1 - y 2 ^ 2) + 2 * (y 0 * y 1 + x 4 * x 5
        + y 0 * y 2 * x 5 + y 1 * y 2 * x 4))
      + (x 4 - y 4) * ((x 4 + y 4) * (1 - y 1 ^ 2) + 2 * (y 0 * y 2 + y 3 * x 5
        + y 0 * y 1 * x 5 + y 1 * y 2 * y 3))
      + (x 5 - y 5) * ((x 5 + y 5) * (1 - y 0 ^ 2) + 2 * (y 1 * y 2 + y 3 * y 4
        + y 0 * y 1 * y 4 + y 0 * y 2 * y 3)) := by
  simp only [polyQ1_apply]; ring

/-- Coordinatewise monotonicity of `polyQ1` on `[0, 1]⁶`. -/
theorem polyQ1_mono_on_Icc {x y : Fin 6 → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ e, y e ≤ x e) : polyQ1 y ≤ polyQ1 x := by
  have hx0 := (hx 0).1; have hx1 := (hx 1).1; have hx2 := (hx 2).1
  have hx3 := (hx 3).1; have hx4 := (hx 4).1; have hx5 := (hx 5).1
  have hy0 := (hy 0).1; have hy1 := (hy 1).1; have hy2 := (hy 2).1
  have hy3 := (hy 3).1; have hy4 := (hy 4).1; have hy5 := (hy 5).1
  have hsx3 : 0 ≤ 1 - x 3 ^ 2 := by nlinarith [(hx 3).1, (hx 3).2]
  have hsx4 : 0 ≤ 1 - x 4 ^ 2 := by nlinarith [(hx 4).1, (hx 4).2]
  have hsx5 : 0 ≤ 1 - x 5 ^ 2 := by nlinarith [(hx 5).1, (hx 5).2]
  have hsy0 : 0 ≤ 1 - y 0 ^ 2 := by nlinarith [(hy 0).1, (hy 0).2]
  have hsy1 : 0 ≤ 1 - y 1 ^ 2 := by nlinarith [(hy 1).1, (hy 1).2]
  have hsy2 : 0 ≤ 1 - y 2 ^ 2 := by nlinarith [(hy 2).1, (hy 2).2]
  have hd0 : 0 ≤ x 0 - y 0 := sub_nonneg.mpr (hle 0)
  have hd1 : 0 ≤ x 1 - y 1 := sub_nonneg.mpr (hle 1)
  have hd2 : 0 ≤ x 2 - y 2 := sub_nonneg.mpr (hle 2)
  have hd3 : 0 ≤ x 3 - y 3 := sub_nonneg.mpr (hle 3)
  have hd4 : 0 ≤ x 4 - y 4 := sub_nonneg.mpr (hle 4)
  have hd5 : 0 ≤ x 5 - y 5 := sub_nonneg.mpr (hle 5)
  have hsub : 0 ≤ polyQ1 x - polyQ1 y := by rw [polyQ1_sub_polyQ1]; positivity
  linarith

/-- Non-negativity of `polyQ3 Φ` for all weights `Φ ∈ [0, arccos (1 / 3)]⁶`. -/
theorem polyQ3_nonneg_of_arccos_one_third {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) : 0 ≤ polyQ3 Φ := by
  rw [polyQ3_eq_polyQ1_cos]
  have hbase : polyQ1 (fun _ : Fin 6 ↦ (1 / 3 : ℝ)) = 0 := by simp [polyQ1_apply]; norm_num
  rw [← hbase]
  refine polyQ1_mono_on_Icc (fun e ↦ ?_) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun e ↦ ?_)
  · exact cos_mem_Icc_of_mem_Icc_pi_div_two (mem_Icc_pi_div_two_of_arccos_one_third (hΦ e))
  · exact (cos_mem_Icc_one_third_of_arccos (hΦ e)).1

private theorem polyQ1_eq_zero_all {x : Fin 6 → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (1 / 3 : ℝ) 1) (h0 : polyQ1 x = 0) : ∀ e, x e = 1 / 3 := by
  have hy0 : polyQ1 (fun _ : Fin 6 ↦ (1 / 3 : ℝ)) = 0 := by simp [polyQ1_apply]; norm_num
  have hsub := polyQ1_sub_polyQ1 x (fun _ ↦ (1 / 3 : ℝ))
  rw [h0, hy0, sub_zero] at hsub
  have hx0 := (hx 0).1; have hx1 := (hx 1).1; have hx2 := (hx 2).1
  have hx3 := (hx 3).1; have hx4 := (hx 4).1; have hx5 := (hx 5).1
  have hs3 : 0 ≤ 1 - x 3 ^ 2 := by nlinarith only [(hx 3).1, (hx 3).2]
  have hs4 : 0 ≤ 1 - x 4 ^ 2 := by nlinarith only [(hx 4).1, (hx 4).2]
  have hs5 : 0 ≤ 1 - x 5 ^ 2 := by nlinarith only [(hx 5).1, (hx 5).2]
  have h13 : (0 : ℝ) ≤ 1 - (1 / 3 : ℝ) ^ 2 := by norm_num
  have hd0 : 0 ≤ x 0 - 1 / 3 := by linarith only [hx0]
  have hd1 : 0 ≤ x 1 - 1 / 3 := by linarith only [hx1]
  have hd2 : 0 ≤ x 2 - 1 / 3 := by linarith only [hx2]
  have hd3 : 0 ≤ x 3 - 1 / 3 := by linarith only [hx3]
  have hd4 : 0 ≤ x 4 - 1 / 3 := by linarith only [hx4]
  have hd5 : 0 ≤ x 5 - 1 / 3 := by linarith only [hx5]
  set c0 := (x 0 + 1 / 3) * (1 - x 5 ^ 2) + 2 * (x 1 * x 3 + x 2 * x 4
      + x 1 * x 4 * x 5 + x 2 * x 3 * x 5)
  set c1 := (x 1 + 1 / 3) * (1 - x 4 ^ 2) + 2 * ((1 / 3 : ℝ) * x 3 + x 2 * x 5
      + (1 / 3 : ℝ) * x 4 * x 5 + x 2 * x 3 * x 4)
  set c2 := (x 2 + 1 / 3) * (1 - x 3 ^ 2) + 2 * ((1 / 3 : ℝ) * x 4 + (1 / 3 : ℝ) * x 5
      + (1 / 3 : ℝ) * x 3 * x 5 + (1 / 3 : ℝ) * x 3 * x 4)
  set c3 := (x 3 + 1 / 3) * (1 - (1 / 3 : ℝ) ^ 2) + 2 * ((1 / 3 : ℝ) * (1 / 3) + x 4 * x 5
      + (1 / 3 : ℝ) * (1 / 3) * x 5 + (1 / 3 : ℝ) * (1 / 3) * x 4)
  set c4 := (x 4 + 1 / 3) * (1 - (1 / 3 : ℝ) ^ 2) + 2 * ((1 / 3 : ℝ) * (1 / 3)
      + (1 / 3 : ℝ) * x 5 + (1 / 3 : ℝ) * (1 / 3) * x 5 + (1 / 3 : ℝ) * (1 / 3) * (1 / 3))
  set c5 := (x 5 + 1 / 3) * (1 - (1 / 3 : ℝ) ^ 2) + 2 * ((1 / 3 : ℝ) * (1 / 3)
      + (1 / 3 : ℝ) * (1 / 3) + (1 / 3 : ℝ) * (1 / 3) * (1 / 3)
      + (1 / 3 : ℝ) * (1 / 3) * (1 / 3))
  have hc0 : 0 < c0 := by positivity
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  have hc4 : 0 < c4 := by positivity
  have hc5 : 0 < c5 := by positivity
  have ht0 : 0 ≤ (x 0 - 1 / 3) * c0 := mul_nonneg hd0 hc0.le
  have ht1 : 0 ≤ (x 1 - 1 / 3) * c1 := mul_nonneg hd1 hc1.le
  have ht2 : 0 ≤ (x 2 - 1 / 3) * c2 := mul_nonneg hd2 hc2.le
  have ht3 : 0 ≤ (x 3 - 1 / 3) * c3 := mul_nonneg hd3 hc3.le
  have ht4 : 0 ≤ (x 4 - 1 / 3) * c4 := mul_nonneg hd4 hc4.le
  have ht5 : 0 ≤ (x 5 - 1 / 3) * c5 := mul_nonneg hd5 hc5.le
  have hsum : (x 0 - 1 / 3) * c0 + (x 1 - 1 / 3) * c1 + (x 2 - 1 / 3) * c2 +
      (x 3 - 1 / 3) * c3 + (x 4 - 1 / 3) * c4 + (x 5 - 1 / 3) * c5 = 0 := hsub.symm
  have hzero : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a * b ≤ 0 → a = 0 :=
    fun ha hb hle ↦ le_antisymm (nonpos_of_mul_nonpos_left hle hb) ha
  have heq0 : x 0 = 1 / 3 := by
    linarith only [hzero hd0 hc0 (by linarith only [hsum, ht1, ht2, ht3, ht4, ht5])]
  have heq1 : x 1 = 1 / 3 := by
    linarith only [hzero hd1 hc1 (by linarith only [hsum, ht0, ht2, ht3, ht4, ht5])]
  have heq2 : x 2 = 1 / 3 := by
    linarith only [hzero hd2 hc2 (by linarith only [hsum, ht0, ht1, ht3, ht4, ht5])]
  have heq3 : x 3 = 1 / 3 := by
    linarith only [hzero hd3 hc3 (by linarith only [hsum, ht0, ht1, ht2, ht4, ht5])]
  have heq4 : x 4 = 1 / 3 := by
    linarith only [hzero hd4 hc4 (by linarith only [hsum, ht0, ht1, ht2, ht3, ht5])]
  have heq5 : x 5 = 1 / 3 := by
    linarith only [hzero hd5 hc5 (by linarith only [hsum, ht0, ht1, ht2, ht3, ht4])]
  intro e
  match e with
  | 0 => exact heq0
  | 1 => exact heq1
  | 2 => exact heq2
  | 3 => exact heq3
  | 4 => exact heq4
  | 5 => exact heq5

/-- Exact vanishing characterization of `polyQ3 Φ` on `[0, arccos (1 / 3)]⁶`: `polyQ3 Φ = 0`
if and only if `cos (Φ e) = 1 / 3` for every edge `e : Fin 6`. -/
theorem polyQ3_eq_zero_iff_of_arccos_one_third {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    polyQ3 Φ = 0 ↔ ∀ e, Real.cos (Φ e) = 1 / 3 := by
  constructor
  · intro h0
    rw [polyQ3_eq_polyQ1_cos] at h0
    exact polyQ1_eq_zero_all (fun e ↦ cos_mem_Icc_one_third_of_arccos (hΦ e)) h0
  · intro hconst
    simp only [polyQ3_apply, hconst]; norm_num

/-! ### Lemma 2.4: Exact Factorization and Positivity of the Discriminant `Δ_ν` -/

/-- Exact discriminant factorization at vertex `0` (Equation `Eq: F1`). -/
theorem discrimDelta_zero_eq_four_mul_polyQ3 (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    discrimDelta Φ t 0 =
      4 * polyQ3 Φ * (coeffA Φ 0
        + t 1 ^ 2 * (1 - Real.cos (Φ 5) ^ 2)
        + t 2 ^ 2 * (1 - Real.cos (Φ 4) ^ 2)
        + t 3 ^ 2 * (1 - Real.cos (Φ 3) ^ 2)
        + 2 * t 1 * t 2 * (Real.cos (Φ 3) + Real.cos (Φ 4) * Real.cos (Φ 5))
        + 2 * t 1 * t 3 * (Real.cos (Φ 4) + Real.cos (Φ 3) * Real.cos (Φ 5))
        + 2 * t 2 * t 3 * (Real.cos (Φ 5) + Real.cos (Φ 3) * Real.cos (Φ 4))) := by
  simp only [discrimDelta_apply, coeffA_zero, coeffB_zero, coeffC_zero, polyQ3_apply]; ring

/-- Exact discriminant factorization at an arbitrary vertex `ν : Fin 4` via `S₄`-equivariance. -/
theorem discrimDelta_eq_four_mul_polyQ3 (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    let σ := Equiv.swap (0 : Fin 4) ν
    let Ψ := permWeight σ Φ
    let s := permVec σ t
    discrimDelta Φ t ν =
      4 * polyQ3 Φ * (coeffA Φ ν
        + s 1 ^ 2 * (1 - Real.cos (Ψ 5) ^ 2)
        + s 2 ^ 2 * (1 - Real.cos (Ψ 4) ^ 2)
        + s 3 ^ 2 * (1 - Real.cos (Ψ 3) ^ 2)
        + 2 * s 1 * s 2 * (Real.cos (Ψ 3) + Real.cos (Ψ 4) * Real.cos (Ψ 5))
        + 2 * s 1 * s 3 * (Real.cos (Ψ 4) + Real.cos (Ψ 3) * Real.cos (Ψ 5))
        + 2 * s 2 * s 3 * (Real.cos (Ψ 5) + Real.cos (Ψ 3) * Real.cos (Ψ 4))) := by
  dsimp only
  have h1 := discrimDelta_zero_eq_four_mul_polyQ3 (permWeight (Equiv.swap 0 ν) Φ)
    (permVec (Equiv.swap 0 ν) t)
  rwa [discrimDelta_perm, Equiv.swap_apply_left, polyQ3_permWeight, coeffA_permWeight,
    Equiv.swap_apply_left] at h1

private theorem four_mul_polyQ3_mul_coeffA_le_discrimDelta {Φ : Fin 6 → ℝ} {t : Fin 4 → ℝ}
    {ν : Fin 4} (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (ht : ∀ ω, 0 ≤ t ω)
    (hQ3 : 0 ≤ polyQ3 Φ) :
    4 * polyQ3 Φ * coeffA Φ ν ≤ discrimDelta Φ t ν := by
  rw [discrimDelta_eq_four_mul_polyQ3 Φ t ν]
  set σ := Equiv.swap (0 : Fin 4) ν
  set Ψ := permWeight σ Φ
  set s := permVec σ t
  have hΨc : ∀ e, Real.cos (Ψ e) ∈ Set.Icc 0 1 := fun e ↦ by
    change Real.cos (permWeight σ Φ e) ∈ Set.Icc 0 1
    rw [permWeight_apply]; exact cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ (permEdge σ e))
  have hs : ∀ ω, 0 ≤ s ω := fun ω ↦ by
    change 0 ≤ permVec σ t ω; rw [permVec_apply]; exact ht (σ ω)
  have h3 := hΨc 3; have h4 := hΨc 4; have h5 := hΨc 5
  have hsq3 : 0 ≤ 1 - Real.cos (Ψ 3) ^ 2 := by nlinarith [h3.1, h3.2]
  have hsq4 : 0 ≤ 1 - Real.cos (Ψ 4) ^ 2 := by nlinarith [h4.1, h4.2]
  have hsq5 : 0 ≤ 1 - Real.cos (Ψ 5) ^ 2 := by nlinarith [h5.1, h5.2]
  have h1 := hs 1; have h2 := hs 2; have h3' := hs 3
  have hc3 := h3.1; have hc4 := h4.1; have hc5 := h5.1
  have hextra : 0 ≤ s 1 ^ 2 * (1 - Real.cos (Ψ 5) ^ 2)
      + s 2 ^ 2 * (1 - Real.cos (Ψ 4) ^ 2) + s 3 ^ 2 * (1 - Real.cos (Ψ 3) ^ 2)
      + 2 * s 1 * s 2 * (Real.cos (Ψ 3) + Real.cos (Ψ 4) * Real.cos (Ψ 5))
      + 2 * s 1 * s 3 * (Real.cos (Ψ 4) + Real.cos (Ψ 3) * Real.cos (Ψ 5))
      + 2 * s 2 * s 3 * (Real.cos (Ψ 5) + Real.cos (Ψ 3) * Real.cos (Ψ 4)) := by positivity
  nlinarith

/-- Lemma 2.4: for `Φ ∈ [0, π / 2]⁶` and `r ∈ (0, ∞)⁴`, if `coeffA Φ ν > 0`, then
`discrimDelta Φ (tanhVec r) ν > 0`. -/
theorem discrimDelta_pos_of_coeffA_pos {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ} {ν : Fin 4}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hr : ∀ ω, 0 < r ω) (hA : 0 < coeffA Φ ν) :
    0 < discrimDelta Φ (tanhVec r) ν := by
  have hQ3 : 0 < polyQ3 Φ := polyQ3_pos_of_coeffA_pos hΦ ⟨ν, hA⟩
  have hle := four_mul_polyQ3_mul_coeffA_le_discrimDelta hΦ
    (fun ω ↦ (tanhVec_pos (hr ω)).le) hQ3.le (ν := ν)
  nlinarith

/-! ### Lemma 2.6, Lemma 2.7, and Corollary 2.9: Sign Structure of `linearH` -/

private theorem mem_exceptional_of_cos {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2))
    (h : (Real.cos (Φ 0) = 1 ∧ Real.cos (Φ 1) = 0 ∧ Real.cos (Φ 2) = 0 ∧
            Real.cos (Φ 3) = 0 ∧ Real.cos (Φ 4) = 0 ∧ Real.cos (Φ 5) = 1) ∨
         (Real.cos (Φ 0) = 0 ∧ Real.cos (Φ 1) = 1 ∧ Real.cos (Φ 2) = 0 ∧
            Real.cos (Φ 3) = 0 ∧ Real.cos (Φ 4) = 1 ∧ Real.cos (Φ 5) = 0) ∨
         (Real.cos (Φ 0) = 0 ∧ Real.cos (Φ 1) = 0 ∧ Real.cos (Φ 2) = 1 ∧
            Real.cos (Φ 3) = 1 ∧ Real.cos (Φ 4) = 0 ∧ Real.cos (Φ 5) = 0)) :
    Φ ∈ exceptionalWeightSet := by
  rw [mem_exceptionalWeightSet_iff]
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩
  · refine Or.inl (funext fun i ↦ ?_); fin_cases i
    · exact eq_zero_of_cos_eq_one_Icc (hΦ 0) h0
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 1) h1
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 2) h2
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 3) h3
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 4) h4
    · exact eq_zero_of_cos_eq_one_Icc (hΦ 5) h5
  · refine Or.inr (Or.inl (funext fun i ↦ ?_)); fin_cases i
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 0) h0
    · exact eq_zero_of_cos_eq_one_Icc (hΦ 1) h1
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 2) h2
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 3) h3
    · exact eq_zero_of_cos_eq_one_Icc (hΦ 4) h4
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 5) h5
  · refine Or.inr (Or.inr (funext fun i ↦ ?_)); fin_cases i
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 0) h0
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 1) h1
    · exact eq_zero_of_cos_eq_one_Icc (hΦ 2) h2
    · exact eq_zero_of_cos_eq_one_Icc (hΦ 3) h3
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 4) h4
    · exact eq_pi_div_two_of_cos_eq_zero_Icc (hΦ 5) h5

private theorem not_linearH_zero_one_nonpos {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hS : Φ ∉ exceptionalWeightSet)
    (hr : ∀ ω, 0 < r ω) (hQ2 : polyQ2 Φ (tanhVec r) ≤ 0)
    (h0 : linearH Φ (tanhVec r) 0 ≤ 0) (h1 : linearH Φ (tanhVec r) 1 ≤ 0) : False := by
  set t := tanhVec r
  have ht0 := tanhVec_pos (hr 0); have ht1 := tanhVec_pos (hr 1)
  have ht2 := tanhVec_pos (hr 2); have ht3 := tanhVec_pos (hr 3)
  set a := Real.cos (Φ 0); set b := Real.cos (Φ 1); set c := Real.cos (Φ 2)
  set d := Real.cos (Φ 3); set e := Real.cos (Φ 4); set f := Real.cos (Φ 5)
  have hca := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 0)
  have hcb := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 1)
  have hcc := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 2)
  have hcd := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 3)
  have hce := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 4)
  have hcf := cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ 5)
  have ha0 := hca.1; have hb0 := hcb.1; have hc0 := hcc.1
  have hd0 := hcd.1; have he0 := hce.1; have hf0 := hcf.1
  have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith only [hcb.1, hcb.2]
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith only [hcc.1, hcc.2]
  have h1d : 0 ≤ 1 - d ^ 2 := by nlinarith only [hcd.1, hcd.2]
  have h1e : 0 ≤ 1 - e ^ 2 := by nlinarith only [hce.1, hce.2]
  have h1f : 0 ≤ 1 - f ^ 2 := by nlinarith only [hcf.1, hcf.2]
  set P := (1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f
  set U2 := (1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e
  set U3 := (1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e
  set V2 := (1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e
  set V3 := (1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d
  have hP0 : 0 ≤ P := by positivity
  have hU20 : 0 ≤ U2 := by positivity
  have hU30 : 0 ≤ U3 := by positivity
  have hV20 : 0 ≤ V2 := by positivity
  have hV30 : 0 ≤ V3 := by positivity
  have hineq0 : t 1 * P + t 2 * U2 + t 3 * U3 ≤ t 0 * coeffA Φ 0 := by
    simp only [linearH_zero] at h0; simp only [coeffA_zero]; linarith
  have hineq1 : t 0 * P + t 2 * V2 + t 3 * V3 ≤ t 1 * coeffA Φ 1 := by
    simp only [linearH_one] at h1; simp only [coeffA_one]; linarith
  have hA0 : 0 ≤ coeffA Φ 0 := by
    have : 0 ≤ t 0 * coeffA Φ 0 := by
      have : 0 ≤ t 1 * P + t 2 * U2 + t 3 * U3 := by positivity
      linarith
    exact nonneg_of_mul_nonneg_right this ht0
  have hA1 : 0 ≤ coeffA Φ 1 := by
    have : 0 ≤ t 1 * coeffA Φ 1 := by
      have : 0 ≤ t 0 * P + t 2 * V2 + t 3 * V3 := by positivity
      linarith
    exact nonneg_of_mul_nonneg_right this ht1
  have hQ3 : 0 ≤ polyQ3 Φ := polyQ3_nonneg_of_coeffA_nonneg hΦ ⟨0, hA0⟩
  have hM_id : coeffA Φ 0 * coeffA Φ 1 - P ^ 2 = -(1 - f ^ 2) * polyQ3 Φ := by
    simp only [coeffA_zero, coeffA_one, polyQ3_apply, P]; ring
  have hM_nonneg : 0 ≤ coeffA Φ 0 * coeffA Φ 1 - P ^ 2 := by
    have hmul : (t 1 * P) * (t 0 * P) ≤ (t 0 * coeffA Φ 0) * (t 1 * coeffA Φ 1) :=
      mul_le_mul (by linarith [mul_nonneg ht2.le hU20, mul_nonneg ht3.le hU30])
        (by linarith [mul_nonneg ht2.le hV20, mul_nonneg ht3.le hV30])
        (mul_nonneg ht0.le hP0) (mul_nonneg ht0.le hA0)
    have hfac : 0 ≤ (t 0 * t 1) * (coeffA Φ 0 * coeffA Φ 1 - P ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right hfac (mul_pos ht0 ht1)
  have hM_nonpos : coeffA Φ 0 * coeffA Φ 1 - P ^ 2 ≤ 0 := by
    rw [hM_id]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1f) hQ3
  have hprod_zero : (1 - f ^ 2) * polyQ3 Φ = 0 := by linarith
  have hA0_val : coeffA Φ 0 = d ^ 2 + e ^ 2 + f ^ 2 + 2 * d * e * f - 1 := coeffA_zero Φ
  have hA1_val : coeffA Φ 1 = b ^ 2 + c ^ 2 + f ^ 2 + 2 * b * c * f - 1 := coeffA_one Φ
  by_cases hf1 : f = 1
  · have hA0_eq : coeffA Φ 0 = (d + e) ^ 2 := by rw [hA0_val, hf1]; ring
    have hA1_eq : coeffA Φ 1 = (b + c) ^ 2 := by rw [hA1_val, hf1]; ring
    have hP_eq : P = (b + c) * (d + e) := by simp only [P]; rw [hf1]; ring
    have hbc_zero : b = 0 ∧ c = 0 := by
      by_contra hne
      have hbc_pos : 0 < b + c := by
        rcases lt_or_eq_of_le hb0 with hb | hb
        · linarith
        · rcases lt_or_eq_of_le hc0 with hc | hc
          · linarith
          · exact absurd ⟨hb.symm, hc.symm⟩ hne
      have hA1_pos : 0 < coeffA Φ 1 := by rw [hA1_eq]; positivity
      have hM0 : coeffA Φ 0 * coeffA Φ 1 = P ^ 2 := by rw [hA0_eq, hA1_eq, hP_eq]; ring
      have hU2_ge : c ≤ U2 := by
        have : U2 = (1 - e ^ 2) * b + a * d + c + a * e + c * d * e := by
          simp only [U2]; rw [hf1]; ring
        have hrem : 0 ≤ (1 - e ^ 2) * b + a * d + a * e + c * d * e := by positivity
        linarith
      have hU3_ge : b ≤ U3 := by
        have : U3 = (1 - d ^ 2) * c + a * e + b + a * d + b * d * e := by
          simp only [U3]; rw [hf1]; ring
        have hrem : 0 ≤ (1 - d ^ 2) * c + a * e + a * d + b * d * e := by positivity
        linarith
      have hmul1 : coeffA Φ 1 * (t 1 * P + t 2 * U2 + t 3 * U3) ≤
          coeffA Φ 1 * (t 0 * coeffA Φ 0) := mul_le_mul_of_nonneg_left hineq0 hA1_pos.le
      have hmul2 : P * (t 0 * P) ≤ P * (t 1 * coeffA Φ 1) :=
        mul_le_mul_of_nonneg_left
          (by linarith [mul_nonneg ht2.le hV20, mul_nonneg ht3.le hV30]) hP0
      have hstep : coeffA Φ 1 * (t 2 * U2 + t 3 * U3) ≤ 0 := by
        have heq : coeffA Φ 1 * (t 0 * coeffA Φ 0) = P * (t 0 * P) := by
          linear_combination t 0 * hM0
        linarith
      have hpos_sum : 0 < t 2 * U2 + t 3 * U3 := by
        rcases lt_or_eq_of_le hb0 with hb | hb
        · have : 0 < t 3 * U3 := mul_pos ht3 (lt_of_lt_of_le hb hU3_ge)
          linarith [mul_nonneg ht2.le hU20]
        · rcases lt_or_eq_of_le hc0 with hc | hc
          · have : 0 < t 2 * U2 := mul_pos ht2 (lt_of_lt_of_le hc hU2_ge)
            linarith [mul_nonneg ht3.le hU30]
          · exact absurd ⟨hb.symm, hc.symm⟩ hne
      linarith [mul_pos hA1_pos hpos_sum]
    rcases hbc_zero with ⟨hb_eq, hc_eq⟩
    have hV2_eq : V2 = d + e := by simp only [V2]; rw [hb_eq, hc_eq, hf1]; ring
    have hV3_eq : V3 = d + e := by simp only [V3]; rw [hb_eq, hc_eq, hf1]; ring
    have hA1_zero : coeffA Φ 1 = 0 := by rw [hA1_eq, hb_eq, hc_eq]; ring
    have hP_zero : P = 0 := by rw [hP_eq, hb_eq, hc_eq]; ring
    have hde_le : (t 2 + t 3) * (d + e) ≤ 0 := by
      rw [hA1_zero, hP_zero, hV2_eq, hV3_eq] at hineq1; linarith
    have hd_eq : d = 0 := by
      have : d + e ≤ 0 := nonpos_of_mul_nonpos_right hde_le (by linarith)
      linarith
    have he_eq : e = 0 := by
      have : d + e ≤ 0 := nonpos_of_mul_nonpos_right hde_le (by linarith)
      linarith
    have ha_ne1 : a ≠ 1 := fun ha_eq ↦
      hS (mem_exceptional_of_cos hΦ (Or.inl ⟨ha_eq, hb_eq, hc_eq, hd_eq, he_eq, hf1⟩))
    have h1a : 0 < 1 - a ^ 2 := by
      have : a < 1 := lt_of_le_of_ne hca.2 ha_ne1
      nlinarith only [ha0, this]
    have hQ2_val : polyQ2 Φ t = (1 - a ^ 2) * (t 2 + t 3) ^ 2 := by
      simp only [polyQ2_apply]
      rw [show Real.cos (Φ 1) = 0 from hb_eq, show Real.cos (Φ 2) = 0 from hc_eq,
        show Real.cos (Φ 3) = 0 from hd_eq, show Real.cos (Φ 4) = 0 from he_eq,
        show Real.cos (Φ 5) = 1 from hf1]
      ring
    have hQ2_pos : 0 < polyQ2 Φ t := by rw [hQ2_val]; positivity
    linarith
  · have h1f_pos : 0 < 1 - f ^ 2 := by
      have : f < 1 := lt_of_le_of_ne hcf.2 hf1
      nlinarith only [hf0, this]
    have hQ3_zero : polyQ3 Φ = 0 := (mul_eq_zero.mp hprod_zero).resolve_left h1f_pos.ne'
    have hA0_zero : coeffA Φ 0 = 0 := by
      by_contra hne
      linarith [polyQ3_pos_of_coeffA_pos hΦ ⟨0, lt_of_le_of_ne hA0 (Ne.symm hne)⟩]
    have hA1_zero : coeffA Φ 1 = 0 := by
      by_contra hne
      linarith [polyQ3_pos_of_coeffA_pos hΦ ⟨1, lt_of_le_of_ne hA1 (Ne.symm hne)⟩]
    rw [hA0_zero, mul_zero] at hineq0
    have hP_zero : P = 0 := by
      have : t 1 * P ≤ 0 := by linarith [mul_nonneg ht2.le hU20, mul_nonneg ht3.le hU30]
      exact le_antisymm (nonpos_of_mul_nonpos_right this ht1) hP0
    have hU2_zero : U2 = 0 := by
      have : t 2 * U2 ≤ 0 := by linarith [mul_nonneg ht1.le hP0, mul_nonneg ht3.le hU30]
      exact le_antisymm (nonpos_of_mul_nonpos_right this ht2) hU20
    have hU3_zero : U3 = 0 := by
      have : t 3 * U3 ≤ 0 := by linarith [mul_nonneg ht1.le hP0, mul_nonneg ht2.le hU20]
      exact le_antisymm (nonpos_of_mul_nonpos_right this ht3) hU30
    have ha_eq : a = 0 := by
      have hterm : (1 - f ^ 2) * a = 0 := by
        have hrem : 0 ≤ b * d + c * e + b * e * f + c * d * f := by positivity
        have hnn : 0 ≤ (1 - f ^ 2) * a := by positivity
        linarith [show P = (1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f from rfl]
      exact (mul_eq_zero.mp hterm).resolve_left h1f_pos.ne'
    have hce0 : c * e = 0 := by
      have hrem : 0 ≤ (1 - f ^ 2) * a + b * d + b * e * f + c * d * f := by positivity
      have hnn : 0 ≤ c * e := by positivity
      linarith [show P = (1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f from rfl]
    have h1eb : (1 - e ^ 2) * b = 0 := by
      have hrem : 0 ≤ a * d + c * f + a * e * f + c * d * e := by positivity
      have hnn : 0 ≤ (1 - e ^ 2) * b := by positivity
      linarith [show U2 = (1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e from rfl]
    have h1dc : (1 - d ^ 2) * c = 0 := by
      have hrem : 0 ≤ a * e + b * f + a * d * f + b * d * e := by positivity
      have hnn : 0 ≤ (1 - d ^ 2) * c := by positivity
      linarith [show U3 = (1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e from rfl]
    rcases lt_or_eq_of_le hb0 with hb_pos | hb_eq
    · have he_eq : e = 1 := by
        have : 1 - e ^ 2 = 0 := (mul_eq_zero.mp h1eb).resolve_right hb_pos.ne'
        nlinarith only [hce.1, hce.2, this]
      have hdf0 : (d + f) ^ 2 = 0 := by
        rw [hA0_val, he_eq] at hA0_zero; linarith only [hA0_zero]
      have hd_eq : d = 0 := by nlinarith only [hd0, hf0, hdf0]
      have hf_eq : f = 0 := by nlinarith only [hd0, hf0, hdf0]
      have hc_eq : c = 0 := by rw [he_eq, mul_one] at hce0; exact hce0
      have hb_eq1 : b = 1 := by
        rw [hA1_val, hc_eq, hf_eq] at hA1_zero
        nlinarith only [show 0 ≤ b from hcb.1, show b ≤ 1 from hcb.2, hA1_zero]
      exact hS (mem_exceptional_of_cos hΦ
        (Or.inr (Or.inl ⟨ha_eq, hb_eq1, hc_eq, hd_eq, he_eq, hf_eq⟩)))
    · rcases lt_or_eq_of_le hc0 with hc_pos | hc_eq
      · have hd_eq : d = 1 := by
          have : 1 - d ^ 2 = 0 := (mul_eq_zero.mp h1dc).resolve_right hc_pos.ne'
          nlinarith only [hcd.1, hcd.2, this]
        have hef0 : (e + f) ^ 2 = 0 := by
          rw [hA0_val, hd_eq] at hA0_zero; linarith only [hA0_zero]
        have he_eq : e = 0 := by nlinarith only [he0, hf0, hef0]
        have hf_eq : f = 0 := by nlinarith only [he0, hf0, hef0]
        have hc_eq1 : c = 1 := by
          rw [hA1_val, show b = 0 from hb_eq.symm, hf_eq] at hA1_zero
          nlinarith only [show 0 ≤ c from hcc.1, show c ≤ 1 from hcc.2, hA1_zero]
        exact hS (mem_exceptional_of_cos hΦ
          (Or.inr (Or.inr ⟨ha_eq, hb_eq.symm, hc_eq1, hd_eq, he_eq, hf_eq⟩)))
      · have hf_eq : f = 1 := by
          rw [hA1_val, show b = 0 from hb_eq.symm, show c = 0 from hc_eq.symm] at hA1_zero
          nlinarith only [show 0 ≤ f from hcf.1, show f ≤ 1 from hcf.2, hA1_zero]
        exact hf1 hf_eq

/-- Lemma 2.6: if `Φ ∈ [0, π / 2]⁶ \ S`, `r ∈ (0, ∞)⁴`, and `Q₂(Φ, tanh r) ≤ 0`, then no two
distinct vertices `μ ≠ ν` can both satisfy `linearH Φ (tanhVec r) ≤ 0`. -/
theorem not_two_nonpos_linearH {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hS : Φ ∉ exceptionalWeightSet)
    (hr : ∀ ω, 0 < r ω) (hQ2 : polyQ2 Φ (tanhVec r) ≤ 0) :
    ¬ ∃ μ ν : Fin 4, μ ≠ ν ∧ linearH Φ (tanhVec r) μ ≤ 0 ∧ linearH Φ (tanhVec r) ν ≤ 0 := by
  rintro ⟨μ, ν, hμν, hμ, hν⟩
  rcases exists_perm_pair hμν with ⟨σ, hσ0, hσ1⟩
  refine not_linearH_zero_one_nonpos (Φ := permWeight σ Φ) (r := permVec σ r)
    (fun e ↦ by rw [permWeight_apply]; exact hΦ (permEdge σ e))
    (by rwa [permWeight_mem_exceptionalWeightSet_iff])
    (fun ω ↦ by rw [permVec_apply]; exact hr (σ ω)) ?_ ?_ ?_
  · rwa [tanhVec_permVec, polyQ2_perm]
  · rwa [tanhVec_permVec, linearH_perm, hσ0]
  · rwa [tanhVec_permVec, linearH_perm, hσ1]

/-- Lemma 2.7: if `Φ ∈ [0, arccos (1 / 3)]⁶`, `r ∈ (0, ∞)⁴`, and `Q₂(Φ, tanh r) ≤ 0`, then it is
impossible that `linearH Φ (tanhVec r) ν > 0` for all `ν : Fin 4`. -/
theorem not_four_pos_linearH {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    (hr : ∀ ω, 0 < r ω) (hQ2 : polyQ2 Φ (tanhVec r) ≤ 0) :
    ¬ ∀ ν : Fin 4, 0 < linearH Φ (tanhVec r) ν := by
  intro hall
  have hQ3 : 0 ≤ polyQ3 Φ := polyQ3_nonneg_of_arccos_one_third hΦ
  have hsum : 0 < ∑ ν : Fin 4, tanhVec r ν * linearH Φ (tanhVec r) ν := by
    rw [Fin.sum_univ_four]
    linarith [mul_pos (tanhVec_pos (hr 0)) (hall 0), mul_pos (tanhVec_pos (hr 1)) (hall 1),
      mul_pos (tanhVec_pos (hr 2)) (hall 2), mul_pos (tanhVec_pos (hr 3)) (hall 3)]
  rw [polyQ2_eq_sum_t_mul_linearH_add_polyQ3] at hQ2
  linarith

/-- Corollary 2.9: if `Φ ∈ [0, arccos (1 / 3)]⁶`, `r ∈ (0, ∞)⁴`, and `Q₂(Φ, tanh r) ≤ 0`, then
there is a unique vertex `ν : Fin 4` with `linearH Φ (tanhVec r) ν < 0`, and all other vertices
satisfy `0 < linearH Φ (tanhVec r) ω`. -/
theorem existsUnique_neg_linearH {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    (hr : ∀ ω, 0 < r ω) (hQ2 : polyQ2 Φ (tanhVec r) ≤ 0) :
    ∃! ν : Fin 4, linearH Φ (tanhVec r) ν < 0 ∧ ∀ ω ≠ ν, 0 < linearH Φ (tanhVec r) ω := by
  have hnotall := not_four_pos_linearH hΦ hr hQ2
  push Not at hnotall
  rcases hnotall with ⟨ν, hνle⟩
  have hΦpi : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2) :=
    fun e ↦ mem_Icc_pi_div_two_of_arccos_one_third (hΦ e)
  have hS : Φ ∉ exceptionalWeightSet := disjoint_exceptionalWeightSet_arccos_one_third hΦ
  have hothers : ∀ ω ≠ ν, 0 < linearH Φ (tanhVec r) ω := by
    intro ω hων
    by_contra hle
    push Not at hle
    exact not_two_nonpos_linearH hΦpi hS hr hQ2 ⟨ω, ν, hων, hle, hνle⟩
  have hνlt : linearH Φ (tanhVec r) ν < 0 := by
    rcases lt_or_eq_of_le hνle with hlt | heq
    · exact hlt
    · exfalso
      have hQ3 : 0 ≤ polyQ3 Φ := polyQ3_nonneg_of_arccos_one_third hΦ
      have hnonneg : ∀ ω : Fin 4, 0 ≤ tanhVec r ω * linearH Φ (tanhVec r) ω := fun ω ↦ by
        by_cases hω : ω = ν
        · rw [hω, heq, mul_zero]
        · exact (mul_pos (tanhVec_pos (hr ω)) (hothers ω hω)).le
      have hex : ∃ ω : Fin 4, ω ≠ ν := by
        by_cases h0 : ν = 0
        · exact ⟨1, by rw [h0]; decide⟩
        · exact ⟨0, Ne.symm h0⟩
      rcases hex with ⟨ω₀, hω₀⟩
      have hsum : 0 < ∑ ω : Fin 4, tanhVec r ω * linearH Φ (tanhVec r) ω :=
        Finset.sum_pos' (fun ω _ ↦ hnonneg ω)
          ⟨ω₀, Finset.mem_univ _, mul_pos (tanhVec_pos (hr ω₀)) (hothers ω₀ hω₀)⟩
      rw [polyQ2_eq_sum_t_mul_linearH_add_polyQ3] at hQ2
      linarith
  refine ⟨ν, ⟨hνlt, hothers⟩, fun μ ⟨hμlt, _⟩ ↦ ?_⟩
  by_contra hμν; linarith [hothers μ hμν]

/-! ### Degenerate Regions `V_ν`, Characterization, and Emptiness on `[0, arccos (1 / 3)]⁶` -/

private theorem coeffB_nonpos {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ} (ν : Fin 4)
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hr : ∀ ω, 0 < r ω) :
    coeffB Φ (tanhVec r) ν ≤ 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 ν
  have hEq : coeffB Φ (tanhVec r) ν = coeffB (permWeight σ Φ) (tanhVec (permVec σ r)) 0 := by
    rw [tanhVec_permVec, coeffB_perm, Equiv.swap_apply_left]
  rw [hEq, coeffB_zero]
  set Ψ := permWeight σ Φ; set s := tanhVec (permVec σ r)
  set a := Real.cos (Ψ 0); set b := Real.cos (Ψ 1); set c := Real.cos (Ψ 2)
  set d := Real.cos (Ψ 3); set e := Real.cos (Ψ 4); set f := Real.cos (Ψ 5)
  have hΨ : ∀ i, Real.cos (Ψ i) ∈ Set.Icc 0 1 := fun i ↦ by
    change Real.cos (permWeight σ Φ i) ∈ Set.Icc 0 1
    rw [permWeight_apply]; exact cos_mem_Icc_of_mem_Icc_pi_div_two (hΦ (permEdge σ i))
  have hs : ∀ ω, 0 < s ω := fun ω ↦ by
    change 0 < tanhVec (permVec σ r) ω
    exact tanhVec_pos (by rw [permVec_apply]; exact hr (σ ω))
  have ha := (hΨ 0).1; have hb := (hΨ 1).1; have hcc := (hΨ 2).1
  have hd := (hΨ 3).1; have he := (hΨ 4).1; have hf := (hΨ 5).1
  have hs3 : 0 ≤ 1 - d ^ 2 := by nlinarith only [(hΨ 3).1, (hΨ 3).2]
  have hs4 : 0 ≤ 1 - e ^ 2 := by nlinarith only [(hΨ 4).1, (hΨ 4).2]
  have hs5 : 0 ≤ 1 - f ^ 2 := by nlinarith only [(hΨ 5).1, (hΨ 5).2]
  have ht1 := (hs 1).le; have ht2 := (hs 2).le; have ht3 := (hs 3).le
  have hnn : 0 ≤ 2 * s 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + 2 * s 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + 2 * s 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e) := by positivity
  linarith

private theorem coeffB_neg_of_arccos_one_third {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ} (ν : Fin 4)
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) (hr : ∀ ω, 0 < r ω) :
    coeffB Φ (tanhVec r) ν < 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 ν
  have hEq : coeffB Φ (tanhVec r) ν = coeffB (permWeight σ Φ) (tanhVec (permVec σ r)) 0 := by
    rw [tanhVec_permVec, coeffB_perm, Equiv.swap_apply_left]
  rw [hEq, coeffB_zero]
  set Ψ := permWeight σ Φ; set s := tanhVec (permVec σ r)
  set a := Real.cos (Ψ 0); set b := Real.cos (Ψ 1); set c := Real.cos (Ψ 2)
  set d := Real.cos (Ψ 3); set e := Real.cos (Ψ 4); set f := Real.cos (Ψ 5)
  have hΨ : ∀ i, Real.cos (Ψ i) ∈ Set.Icc (1 / 3 : ℝ) 1 := fun i ↦ by
    change Real.cos (permWeight σ Φ i) ∈ Set.Icc (1 / 3 : ℝ) 1
    rw [permWeight_apply]; exact cos_mem_Icc_one_third_of_arccos (hΦ (permEdge σ i))
  have hs : ∀ ω, 0 < s ω := fun ω ↦ by
    change 0 < tanhVec (permVec σ r) ω
    exact tanhVec_pos (by rw [permVec_apply]; exact hr (σ ω))
  have ha := (hΨ 0).1; have hb := (hΨ 1).1; have hcc := (hΨ 2).1
  have hd := (hΨ 3).1; have he := (hΨ 4).1; have hf := (hΨ 5).1
  have hs3 : 0 ≤ 1 - d ^ 2 := by nlinarith only [(hΨ 3).1, (hΨ 3).2]
  have hs4 : 0 ≤ 1 - e ^ 2 := by nlinarith only [(hΨ 4).1, (hΨ 4).2]
  have hs5 : 0 ≤ 1 - f ^ 2 := by nlinarith only [(hΨ 5).1, (hΨ 5).2]
  have ht1 := hs 1; have ht2 := (hs 2).le; have ht3 := (hs 3).le
  have hpos : 0 < 2 * s 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + 2 * s 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + 2 * s 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e) := by positivity
  linarith

private theorem linearH_neg_of_mem_degenRegionV {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ} {ν : Fin 4}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hA : 0 < coeffA Φ ν)
    (hrV : r ∈ degenRegionV Φ ν) : linearH Φ (tanhVec r) ν < 0 := by
  rcases hrV with ⟨hr, hroot⟩
  have hΔ : 0 < discrimDelta Φ (tanhVec r) ν := discrimDelta_pos_of_coeffA_pos hΦ hr hA
  have hle : -coeffB Φ (tanhVec r) ν + Real.sqrt (discrimDelta Φ (tanhVec r) ν) ≤
      2 * coeffA Φ ν * tanhVec r ν := by
    have := (div_le_iff₀ (by linarith : 0 < 2 * coeffA Φ ν)).mp hroot
    linarith
  have hsqrt : 0 < Real.sqrt (discrimDelta Φ (tanhVec r) ν) := Real.sqrt_pos.mpr hΔ
  rw [linearH_eq_neg_half_deriv]; linarith

/-- Every point of `degenRegionV Φ ν` (when `coeffA Φ ν > 0`) lies outside
`tetraAlgebraicSpace Φ`. -/
theorem degenRegionV_subset_compl_algebraic {Φ : Fin 6 → ℝ} {ν : Fin 4}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hA : 0 < coeffA Φ ν) :
    degenRegionV Φ ν ⊆ (tetraAlgebraicSpace Φ)ᶜ := by
  intro r hrV
  rcases hrV with ⟨hr, hroot⟩
  have hΔ : 0 < discrimDelta Φ (tanhVec r) ν := discrimDelta_pos_of_coeffA_pos hΦ hr hA
  have hle : Real.sqrt (discrimDelta Φ (tanhVec r) ν) ≤
      2 * coeffA Φ ν * tanhVec r ν + coeffB Φ (tanhVec r) ν := by
    have := (div_le_iff₀ (by linarith : 0 < 2 * coeffA Φ ν)).mp hroot
    linarith
  have hsq : discrimDelta Φ (tanhVec r) ν ≤
      (2 * coeffA Φ ν * tanhVec r ν + coeffB Φ (tanhVec r) ν) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (discrimDelta Φ (tanhVec r) ν) := Real.sqrt_nonneg _
    have h1 := mul_le_mul hle hle h0 (h0.trans hle)
    rw [← sq, ← sq, Real.sq_sqrt hΔ.le] at h1
    exact h1
  have hquad := neg_polyQ2_eq_quadratic Φ (tanhVec r) ν
  have hΔdef := discrimDelta_apply Φ (tanhVec r) ν
  have hQ2 : polyQ2 Φ (tanhVec r) ≤ 0 := by nlinarith
  simp only [Set.mem_compl_iff, mem_tetraAlgebraicSpace_iff, not_and, not_lt]
  intro _; exact hQ2

/-- Pairwise disjointness of the degenerate branch regions `degenRegionV Φ μ` and
`degenRegionV Φ ν` for `μ ≠ ν` whenever `Φ ∈ [0, π / 2]⁶ \ S`. -/
theorem disjoint_degenRegionV {Φ : Fin 6 → ℝ} {μ ν : Fin 4}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hS : Φ ∉ exceptionalWeightSet)
    (hAμ : 0 < coeffA Φ μ) (hAν : 0 < coeffA Φ ν) (hμν : μ ≠ ν) :
    Disjoint (degenRegionV Φ μ) (degenRegionV Φ ν) := by
  rw [Set.disjoint_left]
  intro r hrμ hrν
  have hQ2 : polyQ2 Φ (tanhVec r) ≤ 0 := by
    have hnot := degenRegionV_subset_compl_algebraic hΦ hAμ hrμ
    simp only [Set.mem_compl_iff, mem_tetraAlgebraicSpace_iff, not_and, not_lt] at hnot
    exact hnot hrμ.1
  exact not_two_nonpos_linearH hΦ hS hrμ.1 hQ2
    ⟨μ, ν, hμν, (linearH_neg_of_mem_degenRegionV hΦ hAμ hrμ).le,
      (linearH_neg_of_mem_degenRegionV hΦ hAν hrν).le⟩

/-- Characterization of `tetraAlgebraicSpace Φ` as the complement in `posQuad4` of the union of
the active degenerate branch regions `degenRegionV Φ ν` (`coeffA Φ ν > 0`). -/
theorem tetraAlgebraicSpace_eq_sdiff_iUnion_degenRegionV {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    tetraAlgebraicSpace Φ =
      posQuad4 \ ⋃ (ν : Fin 4) (_ : 0 < coeffA Φ ν), degenRegionV Φ ν := by
  have hΦpi : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2) :=
    fun e ↦ mem_Icc_pi_div_two_of_arccos_one_third (hΦ e)
  ext r
  simp only [mem_tetraAlgebraicSpace_iff, Set.mem_sdiff, mem_posQuad4_iff, Set.mem_iUnion,
    not_exists]
  constructor
  · rintro ⟨hr, hQ2⟩
    exact ⟨hr, fun ν hA hrV ↦ degenRegionV_subset_compl_algebraic hΦpi hA hrV ⟨hr, hQ2⟩⟩
  · rintro ⟨hr, hnotV⟩
    refine ⟨hr, ?_⟩
    by_contra hQ2
    push Not at hQ2
    rcases (existsUnique_neg_linearH hΦ hr hQ2).exists with ⟨ν, hνlt, _⟩
    have hB : coeffB Φ (tanhVec r) ν ≤ 0 := coeffB_nonpos ν hΦpi hr
    have hderiv : 0 < 2 * coeffA Φ ν * tanhVec r ν + coeffB Φ (tanhVec r) ν := by
      rw [linearH_eq_neg_half_deriv] at hνlt; linarith
    have hA : 0 < coeffA Φ ν := by nlinarith [tanhVec_pos (hr ν)]
    have hquad := neg_polyQ2_eq_quadratic Φ (tanhVec r) ν
    have hΔdef := discrimDelta_apply Φ (tanhVec r) ν
    have hsq : discrimDelta Φ (tanhVec r) ν ≤
        (2 * coeffA Φ ν * tanhVec r ν + coeffB Φ (tanhVec r) ν) ^ 2 := by nlinarith
    have hle : Real.sqrt (discrimDelta Φ (tanhVec r) ν) ≤
        2 * coeffA Φ ν * tanhVec r ν + coeffB Φ (tanhVec r) ν :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hderiv.le)
    exact hnotV ν hA ⟨hr, (div_le_iff₀ (by linarith : 0 < 2 * coeffA Φ ν)).mpr (by linarith)⟩

/-- Strict gap `coeffA Φ ν < polyQ3 Φ` for every weight `Φ ∈ [0, arccos (1 / 3)]⁶` and every
vertex `ν : Fin 4` (from the proof of Corollary 2.11). -/
theorem coeffA_lt_polyQ3_of_arccos_one_third {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) (ν : Fin 4) :
    coeffA Φ ν < polyQ3 Φ := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 ν
  have hA : coeffA Φ ν = coeffA (permWeight σ Φ) 0 := by
    rw [coeffA_permWeight, Equiv.swap_apply_left]
  rw [hA, ← polyQ3_permWeight σ Φ, polyQ3_eq_coeffA_zero_add]
  set Ψ := permWeight σ Φ
  set a := Real.cos (Ψ 0); set b := Real.cos (Ψ 1); set c := Real.cos (Ψ 2)
  set d := Real.cos (Ψ 3); set e := Real.cos (Ψ 4); set f := Real.cos (Ψ 5)
  have hc : ∀ i, Real.cos (Ψ i) ∈ Set.Icc (1 / 3 : ℝ) 1 := fun i ↦ by
    change Real.cos (permWeight σ Φ i) ∈ Set.Icc (1 / 3 : ℝ) 1
    rw [permWeight_apply]; exact cos_mem_Icc_one_third_of_arccos (hΦ (permEdge σ i))
  have ha := (hc 0).1; have hb := (hc 1).1; have hcc := (hc 2).1
  have hd := (hc 3).1; have he := (hc 4).1; have hf := (hc 5).1
  have hs3 : 0 ≤ 1 - d ^ 2 := by nlinarith only [(hc 3).1, (hc 3).2]
  have hs4 : 0 ≤ 1 - e ^ 2 := by nlinarith only [(hc 4).1, (hc 4).2]
  have hs5 : 0 ≤ 1 - f ^ 2 := by nlinarith only [(hc 5).1, (hc 5).2]
  have hpos : 0 < a ^ 2 * (1 - f ^ 2) + b ^ 2 * (1 - e ^ 2) + c ^ 2 * (1 - d ^ 2)
      + 2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
      + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f := by positivity
  linarith

/-- On `[0, arccos (1 / 3)]⁶`, every active degenerate branch region `degenRegionV Φ ν`
(`coeffA Φ ν > 0`) is empty because its lower bound exceeds `1 > tanh r_ν`. -/
theorem degenRegionV_eq_empty_of_arccos_one_third {Φ : Fin 6 → ℝ} {ν : Fin 4}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) (hA : 0 < coeffA Φ ν) :
    degenRegionV Φ ν = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hr, hroot⟩
  have hΦpi : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2) :=
    fun e ↦ mem_Icc_pi_div_two_of_arccos_one_third (hΦ e)
  have hQ3_gt : coeffA Φ ν < polyQ3 Φ := coeffA_lt_polyQ3_of_arccos_one_third hΦ ν
  have hΔ_ge : 4 * polyQ3 Φ * coeffA Φ ν ≤ discrimDelta Φ (tanhVec r) ν :=
    four_mul_polyQ3_mul_coeffA_le_discrimDelta hΦpi
      (fun ω ↦ (tanhVec_pos (hr ω)).le) (hA.trans hQ3_gt).le
  have h4A_lt : (2 * coeffA Φ ν) ^ 2 < discrimDelta Φ (tanhVec r) ν := by nlinarith
  have hsqrt_gt : 2 * coeffA Φ ν < Real.sqrt (discrimDelta Φ (tanhVec r) ν) :=
    (Real.sqrt_sq (by linarith)).symm.trans_lt (Real.sqrt_lt_sqrt (by positivity) h4A_lt)
  have hB_neg : coeffB Φ (tanhVec r) ν < 0 := coeffB_neg_of_arccos_one_third ν hΦ hr
  have hgt_one :
      1 < (-coeffB Φ (tanhVec r) ν + Real.sqrt (discrimDelta Φ (tanhVec r) ν)) /
            (2 * coeffA Φ ν) :=
    (one_lt_div (by linarith : 0 < 2 * coeffA Φ ν)).mpr (by linarith)
  linarith [tanhVec_lt_one r ν]

/-- On `[0, arccos (1 / 3)]⁶`, the algebraic admissibility region `tetraAlgebraicSpace Φ`
coincides with the entire positive orthant `posQuad4`. -/
theorem tetraAlgebraicSpace_eq_posQuad4_of_arccos_one_third {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    tetraAlgebraicSpace Φ = posQuad4 := by
  rw [tetraAlgebraicSpace_eq_sdiff_iUnion_degenRegionV hΦ]
  have hempty : (⋃ (ν : Fin 4) (_ : 0 < coeffA Φ ν), degenRegionV Φ ν) = ∅ := by
    ext r; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro ν hA hrV
    rw [degenRegionV_eq_empty_of_arccos_one_third hΦ hA] at hrV
    exact hrV
  rw [hempty, Set.sdiff_empty]

/-- On `[0, arccos (1 / 3)]⁶`, the true geometric admissible space is determined solely by the
positive-radius and ultraparallel edge inequalities `tetraEdgeCosh Φ r e > 1`. -/
theorem tetraGeometricSpace_eq_ultraparallel_of_arccos_one_third {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    tetraGeometricSpace Φ = {r | (∀ ν, 0 < r ν) ∧ ∀ e, 1 < tetraEdgeCosh Φ r e} := by
  ext r
  simp only [mem_tetraGeometricSpace_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hr, he, _⟩ ↦ ⟨hr, he⟩, fun ⟨hr, he⟩ ↦ ⟨hr, he, ?_⟩⟩
  have hmem : r ∈ tetraAlgebraicSpace Φ := by
    rw [tetraAlgebraicSpace_eq_posQuad4_of_arccos_one_third hΦ]; exact hr
  exact hmem.2

/-! ### Theorem 2.10: Topological Properties of the Admissible Spaces -/

private theorem one_lt_sinh_one : (1 : ℝ) < Real.sinh 1 := by
  have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hinv : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  rw [Real.sinh_eq]; linarith

private theorem spEdgeCosh_le_spEdgeCosh {ϕ r₁ r₁' r₂ r₂' : ℝ} (hϕ : 0 ≤ Real.cos ϕ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') :
    spEdgeCosh ϕ r₁ r₂ ≤ spEdgeCosh ϕ r₁' r₂' := by
  rcases eq_or_lt_of_le h₁ with rfl | hlt₁
  · rcases eq_or_lt_of_le h₂ with rfl | hlt₂
    · exact le_rfl
    · exact (spEdgeCosh_lt_spEdgeCosh hϕ hr₁ hr₂ le_rfl h₂ (Or.inr hlt₂)).le
  · exact (spEdgeCosh_lt_spEdgeCosh hϕ hr₁ hr₂ h₁ h₂ (Or.inl hlt₁)).le

private theorem ones_mem_tetraGeometricSpace {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    (fun _ : Fin 4 ↦ (1 : ℝ)) ∈ tetraGeometricSpace Φ := by
  rw [tetraGeometricSpace_eq_ultraparallel_of_arccos_one_third hΦ]
  refine ⟨fun _ ↦ zero_lt_one, fun e ↦ ?_⟩
  simp only [tetraEdgeCosh_apply, spEdgeCosh_apply]
  have hcos : 0 ≤ Real.cos (Φ e) :=
    (cos_mem_Icc_of_mem_Icc_pi_div_two (mem_Icc_pi_div_two_of_arccos_one_third (hΦ e))).1
  have hsinh : 1 < Real.sinh 1 * Real.sinh 1 := by nlinarith [one_lt_sinh_one]
  have hcosh : 0 ≤ Real.cos (Φ e) * Real.cosh 1 * Real.cosh 1 := by positivity
  linarith

private theorem isOpen_posQuad4 : IsOpen posQuad4 := by
  have heq : posQuad4 = ⋂ ν : Fin 4, {r : Fin 4 → ℝ | 0 < r ν} := by ext r; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun ν ↦ isOpen_lt continuous_const (continuous_apply ν)

private theorem continuous_tanh_real : Continuous Real.tanh := by
  have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

private theorem isOpen_tetraAlgebraicSpace (Φ : Fin 6 → ℝ) :
    IsOpen (tetraAlgebraicSpace Φ) := by
  have hcont : Continuous (fun r : Fin 4 → ℝ ↦ polyQ2 Φ (tanhVec r)) := by
    have ht : ∀ ν : Fin 4, Continuous (fun r : Fin 4 → ℝ ↦ tanhVec r ν) := fun ν ↦ by
      simp only [tanhVec_apply]
      exact continuous_tanh_real.comp (continuous_apply ν)
    simp only [polyQ2_apply]
    fun_prop
  have heq : tetraAlgebraicSpace Φ = posQuad4 ∩ {r | 0 < polyQ2 Φ (tanhVec r)} := by ext r; simp
  rw [heq]
  exact isOpen_posQuad4.inter (isOpen_lt continuous_const hcont)

private theorem isOpen_tetraGeometricSpace (Φ : Fin 6 → ℝ) :
    IsOpen (tetraGeometricSpace Φ) := by
  have hcont : ∀ e : Fin 6, Continuous (fun r : Fin 4 → ℝ ↦ tetraEdgeCosh Φ r e) := fun e ↦ by
    simp only [tetraEdgeCosh_apply, spEdgeCosh_apply]
    have h1 : Continuous (fun r : Fin 4 → ℝ ↦ r (tetraEdgeFst e)) := continuous_apply _
    have h2 : Continuous (fun r : Fin 4 → ℝ ↦ r (tetraEdgeSnd e)) := continuous_apply _
    exact ((Real.continuous_sinh.comp h1).mul (Real.continuous_sinh.comp h2)).add
      ((continuous_const.mul (Real.continuous_cosh.comp h1)).mul (Real.continuous_cosh.comp h2))
  have heq : tetraGeometricSpace Φ =
      tetraAlgebraicSpace Φ ∩ ⋂ e : Fin 6, {r | 1 < tetraEdgeCosh Φ r e} := by
    ext r; simp; tauto
  rw [heq]
  exact (isOpen_tetraAlgebraicSpace Φ).inter
    (isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const (hcont e))

private theorem contractibleSpace_posQuad4 : ContractibleSpace posQuad4 := by
  have hconv : Convex ℝ posQuad4 := by
    intro x hx y hy a b ha hb hab ν
    simp only [mem_posQuad4_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith [hy ν]
    · nlinarith [hx ν, hy ν]
  exact hconv.contractibleSpace ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

private theorem contractibleSpace_tetraGeometricSpace {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    ContractibleSpace (tetraGeometricSpace Φ) := by
  have hcos : ∀ e, 0 ≤ Real.cos (Φ e) :=
    fun e ↦ (cos_mem_Icc_of_mem_Icc_pi_div_two (mem_Icc_pi_div_two_of_arccos_one_third (hΦ e))).1
  have hmono : ∀ {r r' : Fin 4 → ℝ}, r ∈ tetraGeometricSpace Φ → (∀ ν, r ν ≤ r' ν) →
      r' ∈ tetraGeometricSpace Φ := by
    intro r r' hr hle
    rw [tetraGeometricSpace_eq_ultraparallel_of_arccos_one_third hΦ] at hr ⊢
    refine ⟨fun ν ↦ lt_of_lt_of_le (hr.1 ν) (hle ν), fun e ↦ ?_⟩
    have hedge := hr.2 e
    simp only [tetraEdgeCosh_apply] at hedge ⊢
    exact lt_of_lt_of_le hedge
      (spEdgeCosh_le_spEdgeCosh (hcos e) (hr.1 _) (hr.1 _) (hle _) (hle _))
  let r₀ : tetraGeometricSpace Φ := ⟨fun _ ↦ 1, ones_mem_tetraGeometricSpace hΦ⟩
  let maxOne : C(tetraGeometricSpace Φ, tetraGeometricSpace Φ) :=
    { toFun := fun r ↦ ⟨fun ν ↦ max (r.1 ν) 1, hmono r.2 (fun ν ↦ le_max_left _ _)⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun ν ↦ ((continuous_apply ν).comp continuous_subtype_val).max
          continuous_const) _ }
  let H₁ : (ContinuousMap.id (tetraGeometricSpace Φ)).Homotopy maxOne :=
    { toFun := fun p ↦
        ⟨fun ν ↦ (1 - (p.1 : ℝ)) * p.2.1 ν + (p.1 : ℝ) * max (p.2.1 ν) 1,
          hmono p.2.2 (fun ν ↦ by nlinarith [p.1.2.1, le_max_left (p.2.1 ν) 1])⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun ν ↦
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply ν).comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (((continuous_apply ν).comp (continuous_subtype_val.comp continuous_snd)).max
              continuous_const))) _
      map_zero_left := fun r ↦ Subtype.ext (funext fun ν ↦ by simp)
      map_one_left := fun r ↦ Subtype.ext (funext fun ν ↦ by simp [maxOne]) }
  let H₂ : maxOne.Homotopy (ContinuousMap.const (tetraGeometricSpace Φ) r₀) :=
    { toFun := fun p ↦
        ⟨fun ν ↦ (1 - (p.1 : ℝ)) * max (p.2.1 ν) 1 + (p.1 : ℝ) * 1,
          hmono r₀.2 (fun ν ↦ by
            have hs1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
            nlinarith [le_max_right (p.2.1 ν) 1])⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun ν ↦
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (((continuous_apply ν).comp (continuous_subtype_val.comp continuous_snd)).max
              continuous_const)).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _
      map_zero_left := fun r ↦ Subtype.ext (funext fun ν ↦ by simp [maxOne])
      map_one_left := fun r ↦ Subtype.ext (funext fun ν ↦ by simp [r₀]) }
  refine ContractibleSpace.mk
    ⟨{ toFun := ContinuousMap.const (tetraGeometricSpace Φ) ()
       invFun := ContinuousMap.const Unit r₀
       left_inv := ⟨(H₁.trans H₂).symm⟩
       right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩

private theorem homotopyEquiv_of_contractible {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y] :
    Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  rcases ContractibleSpace.hequiv_unit (X := X) with ⟨eX⟩
  rcases ContractibleSpace.hequiv_unit (X := Y) with ⟨eY⟩
  exact ⟨eX.trans eY.symm⟩

private theorem simplyConnectedSpace_of_contractible {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] : SimplyConnectedSpace X := by
  rcases ContractibleSpace.hequiv_unit (X := X) with ⟨e⟩
  exact e.simplyConnectedSpace

/-- Theorem 2.10: for every weight `Φ ∈ [0, arccos (1 / 3)]⁶`, both the algebraic admissible space
`tetraAlgebraicSpace Φ` and the true geometric admissible space `tetraGeometricSpace Φ` are
nonempty, open, contractible, homotopy equivalent to `posQuad4`, path-connected, and simply
connected. -/
theorem theorem_2_10_admissibleSpace_properties {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    ((tetraAlgebraicSpace Φ).Nonempty ∧
      IsOpen (tetraAlgebraicSpace Φ) ∧
      ContractibleSpace (tetraAlgebraicSpace Φ) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (tetraAlgebraicSpace Φ) posQuad4) ∧
      IsPathConnected (tetraAlgebraicSpace Φ) ∧
      SimplyConnectedSpace (tetraAlgebraicSpace Φ)) ∧
    ((tetraGeometricSpace Φ).Nonempty ∧
      IsOpen (tetraGeometricSpace Φ) ∧
      ContractibleSpace (tetraGeometricSpace Φ) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (tetraGeometricSpace Φ) posQuad4) ∧
      IsPathConnected (tetraGeometricSpace Φ) ∧
      SimplyConnectedSpace (tetraGeometricSpace Φ)) := by
  have : ContractibleSpace posQuad4 := contractibleSpace_posQuad4
  have halg_eq : tetraAlgebraicSpace Φ = posQuad4 :=
    tetraAlgebraicSpace_eq_posQuad4_of_arccos_one_third hΦ
  have halg_contr : ContractibleSpace (tetraAlgebraicSpace Φ) := by
    rw [halg_eq]; exact contractibleSpace_posQuad4
  have hgeom_contr : ContractibleSpace (tetraGeometricSpace Φ) :=
    contractibleSpace_tetraGeometricSpace hΦ
  refine ⟨⟨⟨fun _ ↦ 1, by rw [halg_eq]; intro _; exact zero_lt_one⟩,
    isOpen_tetraAlgebraicSpace Φ,
    halg_contr,
    homotopyEquiv_of_contractible,
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance,
    simplyConnectedSpace_of_contractible⟩,
    ⟨⟨fun _ ↦ 1, ones_mem_tetraGeometricSpace hΦ⟩,
    isOpen_tetraGeometricSpace Φ,
    hgeom_contr,
    homotopyEquiv_of_contractible,
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance,
    simplyConnectedSpace_of_contractible⟩⟩

/-! ### Corollaries 2.11–2.12 and Remark 2.13 -/

private theorem trig_four_cos_identity (x y z : ℝ) :
    Real.cos x ^ 2 + Real.cos y ^ 2 + Real.cos z ^ 2 + 2 * Real.cos x * Real.cos y * Real.cos z - 1
      = 4 * Real.cos ((x + y + z) / 2) * Real.cos ((x + y - z) / 2)
          * Real.cos ((x - y + z) / 2) * Real.cos ((-x + y + z) / 2) := by
  have h1 : 2 * Real.cos ((x + y + z) / 2) * Real.cos ((x + y - z) / 2) =
      Real.cos (x + y) + Real.cos z := by linarith [Real.cos_add_cos (x + y) z]
  have h2 : 2 * Real.cos ((x - y + z) / 2) * Real.cos ((-x + y + z) / 2) =
      Real.cos z + Real.cos (x - y) := by
    have := Real.cos_add_cos z (x - y)
    rw [show (z + (x - y)) / 2 = (x - y + z) / 2 by ring,
      show (z - (x - y)) / 2 = (-x + y + z) / 2 by ring] at this
    linarith
  have hprod : 4 * Real.cos ((x + y + z) / 2) * Real.cos ((x + y - z) / 2)
      * Real.cos ((x - y + z) / 2) * Real.cos ((-x + y + z) / 2) =
      (Real.cos (x + y) + Real.cos z) * (Real.cos z + Real.cos (x - y)) := by
    calc
      4 * Real.cos ((x + y + z) / 2) * Real.cos ((x + y - z) / 2)
          * Real.cos ((x - y + z) / 2) * Real.cos ((-x + y + z) / 2)
        = (2 * Real.cos ((x + y + z) / 2) * Real.cos ((x + y - z) / 2)) *
          (2 * Real.cos ((x - y + z) / 2) * Real.cos ((-x + y + z) / 2)) := by ring
      _ = (Real.cos (x + y) + Real.cos z) * (Real.cos z + Real.cos (x - y)) := by rw [h1, h2]
  rw [hprod, Real.cos_add, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

private theorem trig_face_nonpos {x y z : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2))
    (hy : y ∈ Set.Icc 0 (Real.pi / 2)) (hz : z ∈ Set.Icc 0 (Real.pi / 2))
    (hsum : Real.pi ≤ x + y + z) :
    Real.cos x ^ 2 + Real.cos y ^ 2 + Real.cos z ^ 2 +
      2 * Real.cos x * Real.cos y * Real.cos z - 1 ≤ 0 := by
  rw [trig_four_cos_identity]
  have hpi := Real.pi_pos
  have hc0 : Real.cos ((x + y + z) / 2) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hx.2, hy.2, hz.2])
  have hc1 : 0 ≤ Real.cos ((x + y - z) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, hy.1, hz.2], by linarith [hx.2, hy.2, hz.1]⟩
  have hc2 : 0 ≤ Real.cos ((x - y + z) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, hy.2, hz.1], by linarith [hx.2, hy.1, hz.2]⟩
  have hc3 : 0 ≤ Real.cos ((-x + y + z) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.2, hy.1, hz.1], by linarith [hx.1, hy.2, hz.2]⟩
  have hpos : 0 ≤ Real.cos ((x + y - z) / 2) * Real.cos ((x - y + z) / 2) *
      Real.cos ((-x + y + z) / 2) := by positivity
  nlinarith

/-- Face-angle-sum criterion from Corollary 2.11: for `Φ ∈ [0, π / 2]⁶` and any vertex
`ν : Fin 4`, if the sum `faceAngleSum Φ ν` of the three weights on the face opposite `ν` is at
least `π`, then `coeffA Φ ν ≤ 0`. -/
theorem coeffA_nonpos_of_angle_sum_ge_pi {Φ : Fin 6 → ℝ} {ν : Fin 4}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.pi / 2)) (hsum : Real.pi ≤ faceAngleSum Φ ν) :
    coeffA Φ ν ≤ 0 := by
  match ν with
  | 0 => rw [coeffA_zero]; exact trig_face_nonpos (hΦ 3) (hΦ 4) (hΦ 5) (by simpa using hsum)
  | 1 => rw [coeffA_one]; exact trig_face_nonpos (hΦ 1) (hΦ 2) (hΦ 5) (by simpa using hsum)
  | 2 => rw [coeffA_two]; exact trig_face_nonpos (hΦ 0) (hΦ 2) (hΦ 4) (by simpa using hsum)
  | 3 => rw [coeffA_three]; exact trig_face_nonpos (hΦ 0) (hΦ 1) (hΦ 3) (by simpa using hsum)

/-- Corollary 2.11 (first part): for `Φ ∈ [0, arccos (1 / 3)]⁶`, if at least three of the four
coefficients `coeffA Φ ν` are non-positive, then `tetraAlgebraicSpace Φ = posQuad4`. -/
theorem corollary_2_11_algebraicSpace_eq_posQuad {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    (hcard : 3 ≤ (Finset.univ.filter fun ν : Fin 4 ↦ coeffA Φ ν ≤ 0).card) :
    tetraAlgebraicSpace Φ = posQuad4 := by
  rw [tetraAlgebraicSpace_eq_sdiff_iUnion_degenRegionV hΦ]
  set posSet : Finset (Fin 4) := Finset.univ.filter fun ν : Fin 4 ↦ 0 < coeffA Φ ν
  have hle1 : posSet.card ≤ 1 := by
    have hcomp : (Finset.univ.filter fun ν : Fin 4 ↦ coeffA Φ ν ≤ 0)ᶜ = posSet := by
      ext ν; simp [posSet, not_le]
    have hsum := Finset.card_add_card_compl (Finset.univ.filter fun ν : Fin 4 ↦ coeffA Φ ν ≤ 0)
    rw [hcomp, Fintype.card_fin] at hsum; omega
  have hempty : (⋃ (ν : Fin 4) (_ : 0 < coeffA Φ ν), degenRegionV Φ ν) = ∅ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      ext r; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro ν hA
      have hmem : ν ∈ posSet := by simp [posSet, hA]
      rw [h0] at hmem; exact (Finset.notMem_empty ν hmem).elim
    · rcases Finset.card_eq_one.mp h1 with ⟨ν₀, hν₀⟩
      ext r; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro ν hA hrV
      have hmem : ν ∈ posSet := by simp [posSet, hA]
      rw [hν₀, Finset.mem_singleton] at hmem
      subst hmem
      rw [degenRegionV_eq_empty_of_arccos_one_third hΦ hA] at hrV
      exact hrV
  rw [hempty, Set.sdiff_empty]

/-- Corollary 2.11 (second part, with the corrected face opposite vertex `0`): for
`Φ ∈ [0, arccos (1 / 3)]⁶`, if at least three of the four face angle sums satisfy
`faceAngleSum Φ ν ≥ π`, then at least three `coeffA Φ ν ≤ 0` and
`tetraAlgebraicSpace Φ = posQuad4`. -/
theorem corollary_2_11_algebraicSpace_eq_posQuad_of_angle_sums {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    (hcard : 3 ≤ (Finset.univ.filter fun ν : Fin 4 ↦ Real.pi ≤ faceAngleSum Φ ν).card) :
    3 ≤ (Finset.univ.filter fun ν : Fin 4 ↦ coeffA Φ ν ≤ 0).card ∧
      tetraAlgebraicSpace Φ = posQuad4 := by
  have hsub : (Finset.univ.filter fun ν : Fin 4 ↦ Real.pi ≤ faceAngleSum Φ ν) ⊆
      (Finset.univ.filter fun ν : Fin 4 ↦ coeffA Φ ν ≤ 0) := by
    intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
    exact coeffA_nonpos_of_angle_sum_ge_pi
      (fun e ↦ mem_Icc_pi_div_two_of_arccos_one_third (hΦ e)) hν
  have h3 : 3 ≤ (Finset.univ.filter fun ν : Fin 4 ↦ coeffA Φ ν ≤ 0).card :=
    hcard.trans (Finset.card_le_card hsub)
  exact ⟨h3, corollary_2_11_algebraicSpace_eq_posQuad hΦ h3⟩

/-- Corollary 2.12 (algebraic admissible space for constant cosine weight `C ∈ [1 / 3, 1]`):
`tetraAlgebraicSpace Φ = posQuad4`. -/
theorem corollary_2_12_constant_weight_algebraicSpace {Φ : Fin 6 → ℝ} {C : ℝ}
    (hC : C ∈ Set.Icc (1 / 3 : ℝ) 1) (hΦ : ∀ e, Real.cos (Φ e) = C) :
    tetraAlgebraicSpace Φ = posQuad4 := by
  ext r
  simp only [mem_tetraAlgebraicSpace_iff, mem_posQuad4_iff, and_iff_left_iff_imp]
  intro hr
  set t := tanhVec r
  have ht0 := tanhVec_mem_Ioo (hr 0); have ht1 := tanhVec_mem_Ioo (hr 1)
  have ht2 := tanhVec_mem_Ioo (hr 2); have ht3 := tanhVec_mem_Ioo (hr 3)
  have hQ2_eq : polyQ2 Φ t =
      (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) * (1 - 3 * C ^ 2 - 2 * C ^ 3)
      + 2 * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3) *
          (C ^ 3 + 2 * C ^ 2 + C)
      + (3 * C ^ 4 + 8 * C ^ 3 + 6 * C ^ 2 - 1) := by
    simp only [polyQ2_apply, hΦ]; ring
  rw [hQ2_eq]
  have hcross : 0 < 2 * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3) *
      (C ^ 3 + 2 * C ^ 2 + C) := by
    have hCpos : 0 < C := by linarith [hC.1]
    have h0 := ht0.1; have h1 := ht1.1; have h2 := ht2.1; have h3 := ht3.1
    positivity
  by_cases hhalf : C ≤ 1 / 2
  · have hlin : 0 ≤ 1 - 3 * C ^ 2 - 2 * C ^ 3 := by
      rw [show 1 - 3 * C ^ 2 - 2 * C ^ 3 = (1 - 2 * C) * (1 + C) ^ 2 by ring]
      nlinarith [hC.1]
    have hconst : 0 ≤ 3 * C ^ 4 + 8 * C ^ 3 + 6 * C ^ 2 - 1 := by
      rw [show 3 * C ^ 4 + 8 * C ^ 3 + 6 * C ^ 2 - 1 = (3 * C - 1) * (C + 1) ^ 3 by ring]
      exact mul_nonneg (by linarith [hC.1]) (by nlinarith [hC.1])
    have hsq : 0 ≤ (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) * (1 - 3 * C ^ 2 - 2 * C ^ 3) :=
      mul_nonneg (by positivity) hlin
    linarith
  · push Not at hhalf
    have hlin : 1 - 3 * C ^ 2 - 2 * C ^ 3 ≤ 0 := by
      rw [show 1 - 3 * C ^ 2 - 2 * C ^ 3 = (1 - 2 * C) * (1 + C) ^ 2 by ring]
      nlinarith [hC.1]
    have htsq : t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 ≤ 4 := by
      nlinarith [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2]
    have h1 : 4 * (1 - 3 * C ^ 2 - 2 * C ^ 3) ≤
        (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) * (1 - 3 * C ^ 2 - 2 * C ^ 3) := by nlinarith
    have h2 : 0 ≤ 4 * (1 - 3 * C ^ 2 - 2 * C ^ 3) + (3 * C ^ 4 + 8 * C ^ 3 + 6 * C ^ 2 - 1) := by
      rw [show 4 * (1 - 3 * C ^ 2 - 2 * C ^ 3) + (3 * C ^ 4 + 8 * C ^ 3 + 6 * C ^ 2 - 1) =
          3 * (1 - C ^ 2) ^ 2 by ring]
      positivity
    linarith

/-- Remark 2.13 (tangential case `Φ ≡ 0` of Corollary 2.12): the true geometric admissible space
is `posQuad4`. -/
theorem remark_2_13_tangential_geometricSpace {Φ : Fin 6 → ℝ} (hΦ : ∀ e, Φ e = 0) :
    tetraGeometricSpace Φ = posQuad4 := by
  ext r
  simp only [mem_tetraGeometricSpace_iff, mem_posQuad4_iff]
  refine ⟨fun ⟨hr, _, _⟩ ↦ hr, fun hr ↦ ⟨hr, fun e ↦ ?_, ?_⟩⟩
  · simp only [tetraEdgeCosh_apply, spEdgeCosh_apply, hΦ, Real.cos_zero, one_mul]
    have hsinh : 0 < Real.sinh (r (tetraEdgeFst e)) * Real.sinh (r (tetraEdgeSnd e)) :=
      mul_pos (Real.sinh_pos_iff.mpr (hr _)) (Real.sinh_pos_iff.mpr (hr _))
    have hcosh : 1 ≤ Real.cosh (r (tetraEdgeFst e)) * Real.cosh (r (tetraEdgeSnd e)) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
    linarith
  · have hmem : r ∈ tetraAlgebraicSpace Φ := by
      rw [corollary_2_12_constant_weight_algebraicSpace (C := 1) ⟨by norm_num, le_rfl⟩
        (fun e ↦ by rw [hΦ e, Real.cos_zero])]
      exact hr
    exact hmem.2

/-! ### Section 2 Errata Counterexamples -/

/-- Section 2 erratum counterexample (ultraparallel edge condition): at constant weight
`Φ ≡ arccos (1 / 3)` and radii `r ≡ 1 / 10`, the algebraic condition `polyQ2 Φ (tanhVec r) > 0`
holds, yet every edge satisfies `tetraEdgeCosh Φ r e < 1`, so `r ∉ tetraGeometricSpace Φ` and
`tetraGeometricSpace Φ ≠ posQuad4`. -/
theorem erratum_ultraparallel_counterexample :
    let Φ : Fin 6 → ℝ := fun _ ↦ Real.arccos (1 / 3)
    let r : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    (∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) ∧
    r ∈ posQuad4 ∧
    0 < polyQ2 Φ (tanhVec r) ∧
    (∀ e, tetraEdgeCosh Φ r e < 1) ∧
    r ∉ tetraGeometricSpace Φ ∧
    tetraGeometricSpace Φ ≠ posQuad4 := by
  dsimp only
  let Φ : Fin 6 → ℝ := fun _ ↦ Real.arccos (1 / 3)
  let r : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
  have hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)) :=
    fun _ ↦ ⟨Real.arccos_nonneg _, le_rfl⟩
  have hr : r ∈ posQuad4 := fun _ ↦ by norm_num
  have hQ2 : 0 < polyQ2 Φ (tanhVec r) := by
    have hmem : r ∈ tetraAlgebraicSpace Φ := by
      rw [tetraAlgebraicSpace_eq_posQuad4_of_arccos_one_third hΦ]; exact hr
    exact hmem.2
  have hexp_neg_ge : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have hexp_neg_le : Real.exp (-1 / 10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp_pos_le : Real.exp (1 / 10) ≤ 10 / 9 := by
    rw [show Real.exp (1 / 10) = (Real.exp (-1 / 10))⁻¹ by
      rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg, inv_inv]]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hsinh_le : Real.sinh (1 / 10) ≤ 1 / 5 := by
    rw [Real.sinh_eq, show (-(1 / 10 : ℝ)) = -1 / 10 by ring]; linarith
  have hsinh_pos : 0 < Real.sinh (1 / 10) := Real.sinh_pos_iff.mpr (by norm_num)
  have hcosh_le : Real.cosh (1 / 10) ≤ 6 / 5 := by
    rw [Real.cosh_eq, show (-(1 / 10 : ℝ)) = -1 / 10 by ring]; linarith
  have hcosh_pos : 0 < Real.cosh (1 / 10) := Real.cosh_pos _
  have hedge : ∀ e, tetraEdgeCosh Φ r e < 1 := fun e ↦ by
    simp only [tetraEdgeCosh_apply, spEdgeCosh_apply, Φ, r]
    rw [Real.cos_arccos (by norm_num) (by norm_num)]
    nlinarith
  have hnot : r ∉ tetraGeometricSpace Φ := fun hmem ↦ by linarith [hmem.2.1 0, hedge 0]
  have hne : tetraGeometricSpace Φ ≠ posQuad4 := fun heq ↦ hnot (heq.symm ▸ hr)
  exact ⟨hΦ, hr, hQ2, hedge, hnot, hne⟩

/-- Section 2 erratum counterexample (L759–760 remark): at constant zero weight `Φ ≡ 0`, both
`tetraAlgebraicSpace Φ = posQuad4` and `tetraGeometricSpace Φ = posQuad4`, yet `coeffA Φ ν = 4`
for every vertex `ν : Fin 4`, refuting the claimed equivalence
`Ω_{ijkh}(Φ) = ℝ⁴_{>0} ↔ ∀ ν, A_ν ≤ 0`. -/
theorem erratum_iff_remark_counterexample :
    let Φ : Fin 6 → ℝ := fun _ ↦ (0 : ℝ)
    (∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) ∧
    tetraAlgebraicSpace Φ = posQuad4 ∧
    tetraGeometricSpace Φ = posQuad4 ∧
    (∀ ν, coeffA Φ ν = 4) ∧
    ¬ (∀ ν, coeffA Φ ν ≤ 0) := by
  dsimp only
  let Φ : Fin 6 → ℝ := fun _ ↦ (0 : ℝ)
  have hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)) :=
    fun _ ↦ ⟨le_rfl, Real.arccos_nonneg _⟩
  have halg : tetraAlgebraicSpace Φ = posQuad4 :=
    tetraAlgebraicSpace_eq_posQuad4_of_arccos_one_third hΦ
  have hgeom : tetraGeometricSpace Φ = posQuad4 :=
    remark_2_13_tangential_geometricSpace (fun _ ↦ rfl)
  have hA : ∀ ν : Fin 4, coeffA Φ ν = 4 := fun ν ↦ by
    match ν with
    | 0 => rw [coeffA_zero]; simp only [Φ, Real.cos_zero]; norm_num
    | 1 => rw [coeffA_one]; simp only [Φ, Real.cos_zero]; norm_num
    | 2 => rw [coeffA_two]; simp only [Φ, Real.cos_zero]; norm_num
    | 3 => rw [coeffA_three]; simp only [Φ, Real.cos_zero]; norm_num
  have hnot : ¬ ∀ ν : Fin 4, coeffA Φ ν ≤ 0 := fun hall ↦ by linarith [hall 0, hA 0]
  exact ⟨hΦ, halg, hgeom, hA, hnot⟩

end Papers.arxiv_2309_02457
