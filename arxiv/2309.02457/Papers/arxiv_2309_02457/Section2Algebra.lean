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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Invariants and Admissibility Polynomials on a Truncated Tetrahedron

This module formalizes the algebraic and analytic core for generalized Thurston's sphere packing
metrics on a single truncated tetrahedron with vertices indexed by `Fin 4` (`(i, j, k, h) =
(0, 1, 2, 3)`) and edges indexed lexicographically by `Fin 6` (`(0, 1), (0, 2), (0, 3), (1, 2),
(1, 3), (2, 3)`). All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.spEdgeCosh`, `Papers.arxiv_2309_02457.tetraEdgeCosh`,
  `Papers.arxiv_2309_02457.tanhVec`: hyperbolic sphere-packing edge cosines, tetrahedral edge
  vector, and `tanh` coordinate change on `(0, ∞)⁴`.
- `Papers.arxiv_2309_02457.polyQ1`, `Papers.arxiv_2309_02457.polyQ2`,
  `Papers.arxiv_2309_02457.polyQ3`, `Papers.arxiv_2309_02457.linearH`,
  `Papers.arxiv_2309_02457.coeffA`, `Papers.arxiv_2309_02457.coeffB`,
  `Papers.arxiv_2309_02457.coeffC`, `Papers.arxiv_2309_02457.discrimDelta`: vertex-triangle
  admissibility polynomials, linear forms, quadratic decompositions in each `tanh` coordinate,
  and discriminants.
- `Papers.arxiv_2309_02457.exceptionalWeightSet`,
  `Papers.arxiv_2309_02457.polyQ2_eq_zero_of_mem_exceptionalWeightSet`,
  `Papers.arxiv_2309_02457.disjoint_exceptionalWeightSet_arccos_one_third`: degenerate
  opposite-edge weight configurations and their disjointness from `[0, arccos (1 / 3)]⁶`.
- `Papers.arxiv_2309_02457.polyQ1_tetraEdgeCosh_eq_cosh_sq_mul_polyQ2`,
  `Papers.arxiv_2309_02457.polyQ2_eq_sum_t_mul_linearH_add_polyQ3`,
  `Papers.arxiv_2309_02457.neg_polyQ2_eq_quadratic`: exact algebraic identities (2.3), (2.6),
  and quadratic decompositions with full `S₄`-equivariance.

## Source correspondence

- `intersectant_sphere_packing0416.tex` (`arXiv:2309.02457`),
  Section 2, lines 285–852: Equations (`Eq: SP metric`), (`Eq: Q_1`), (`Eq: Q_2`),
  (`Eq: weight S`), (`Eq: h`), (`Eq: F5`), (`Eq: F7`), (`Eq: F1`), (`Eq: V_i`), Remark 2.8,
  and the algebraic foundation for Lemmas 2.3–2.7, Corollaries 2.9, 2.11, 2.12, and Theorem 2.10.

## Formalization Notes

- At constant weight `Φ ≡ arccos (1 / 3)` and radii `r ≡ 1 / 10`, `polyQ2 Φ (tanhVec r) > 0`
  holds even though `tetraEdgeCosh Φ r 0 < 1` (so the sphere-packing formula does not yield real
  positive hyperbolic edge lengths without the ultraparallel condition `tetraEdgeCosh Φ r e > 1`).
- On `[0, arccos (1 / 3)]⁶`, the inequality `coeffA Φ ν < polyQ3 Φ` holds unconditionally, forcing
  every degenerate region `degenRegionV Φ ν` (in `Section2Admissible`) to be empty even when
  `coeffA Φ ν > 0` (for example at `Φ ≡ 0`, where `coeffA Φ ν = 4 > 0` while
  `polyQ2 Φ (tanhVec r) > 0` and `tetraEdgeCosh Φ r e > 1` for all `r ∈ (0, ∞)⁴`).
- In the display of Corollary 2.11 (line 769), the first face-angle sum repeats
  `Φ_{ij} + Φ_{jk} + Φ_{ik} ≥ π` instead of the face opposite vertex `i`,
  `Φ_{jk} + Φ_{jh} + Φ_{kh} ≥ π`, which is the condition proved in line 811.
-/

public section

namespace Papers.arxiv_2309_02457

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ ν : Fin 4, P ν
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

private theorem forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ e : Fin 6, P e
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5

/-! ### Edge Indexing, Hyperbolic Cosine Formula, and `tanh` Substitution -/

/-- First endpoint in `Fin 4` of each edge in `Fin 6` under lexicographic ordering
`(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)`. -/
def tetraEdgeFst : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Second endpoint in `Fin 4` of each edge in `Fin 6` under lexicographic ordering
`(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)`. -/
def tetraEdgeSnd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

theorem tetraEdgeFst_def : tetraEdgeFst = ![0, 0, 0, 1, 1, 2] := by rfl
theorem tetraEdgeSnd_def : tetraEdgeSnd = ![1, 2, 3, 2, 3, 3] := by rfl

@[simp] theorem tetraEdgeFst_zero : tetraEdgeFst 0 = 0 := by rfl
@[simp] theorem tetraEdgeFst_one : tetraEdgeFst 1 = 0 := by rfl
@[simp] theorem tetraEdgeFst_two : tetraEdgeFst 2 = 0 := by rfl
@[simp] theorem tetraEdgeFst_three : tetraEdgeFst 3 = 1 := by rfl
@[simp] theorem tetraEdgeFst_four : tetraEdgeFst 4 = 1 := by rfl
@[simp] theorem tetraEdgeFst_five : tetraEdgeFst 5 = 2 := by rfl

@[simp] theorem tetraEdgeSnd_zero : tetraEdgeSnd 0 = 1 := by rfl
@[simp] theorem tetraEdgeSnd_one : tetraEdgeSnd 1 = 2 := by rfl
@[simp] theorem tetraEdgeSnd_two : tetraEdgeSnd 2 = 3 := by rfl
@[simp] theorem tetraEdgeSnd_three : tetraEdgeSnd 3 = 2 := by rfl
@[simp] theorem tetraEdgeSnd_four : tetraEdgeSnd 4 = 3 := by rfl
@[simp] theorem tetraEdgeSnd_five : tetraEdgeSnd 5 = 3 := by rfl

/-- Hyperbolic cosine `sinh r₁ * sinh r₂ + cos ϕ * cosh r₁ * cosh r₂` of the edge length
between two spheres of radii `r₁, r₂` intersecting at angle `ϕ`. -/
noncomputable def spEdgeCosh (ϕ r₁ r₂ : ℝ) : ℝ :=
  Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂

theorem spEdgeCosh_def :
    spEdgeCosh = fun ϕ r₁ r₂ ↦
      Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂ := by rfl

@[simp]
theorem spEdgeCosh_apply (ϕ r₁ r₂ : ℝ) :
    spEdgeCosh ϕ r₁ r₂ =
      Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂ := by rfl

theorem spEdgeCosh_comm (ϕ r₁ r₂ : ℝ) : spEdgeCosh ϕ r₁ r₂ = spEdgeCosh ϕ r₂ r₁ := by
  simp only [spEdgeCosh_apply]; ring

/-- Vector of hyperbolic cosines of the six edge lengths of a truncated tetrahedron generated by
edge weights `Φ : Fin 6 → ℝ` and vertex radii `r : Fin 4 → ℝ`. -/
noncomputable def tetraEdgeCosh (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) : Fin 6 → ℝ :=
  fun e ↦ spEdgeCosh (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e))

theorem tetraEdgeCosh_def :
    tetraEdgeCosh = fun Φ r e ↦ spEdgeCosh (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) := by
  rfl

@[simp]
theorem tetraEdgeCosh_apply (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) (e : Fin 6) :
    tetraEdgeCosh Φ r e = spEdgeCosh (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) := by rfl

/-- Coordinatewise `tanh` substitution mapping vertex radii `r : Fin 4 → ℝ` to
`t_ν = tanh r_ν`. -/
noncomputable def tanhVec (r : Fin 4 → ℝ) : Fin 4 → ℝ := fun ν ↦ Real.tanh (r ν)

theorem tanhVec_def : tanhVec = fun r ν ↦ Real.tanh (r ν) := by rfl

@[simp]
theorem tanhVec_apply (r : Fin 4 → ℝ) (ν : Fin 4) : tanhVec r ν = Real.tanh (r ν) := by rfl

theorem tanhVec_pos {r : Fin 4 → ℝ} {ν : Fin 4} (hr : 0 < r ν) : 0 < tanhVec r ν := by
  rw [tanhVec_apply, Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos (r ν))

theorem tanhVec_lt_one (r : Fin 4 → ℝ) (ν : Fin 4) : tanhVec r ν < 1 := by
  rw [tanhVec_apply]; exact Real.tanh_lt_one (r ν)

theorem tanhVec_mem_Ioo {r : Fin 4 → ℝ} {ν : Fin 4} (hr : 0 < r ν) :
    tanhVec r ν ∈ Set.Ioo 0 1 :=
  ⟨tanhVec_pos hr, tanhVec_lt_one r ν⟩

private theorem sinh_eq_tanh_mul_cosh (x : ℝ) : Real.sinh x = Real.tanh x * Real.cosh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (div_mul_cancel₀ (Real.sinh x) (Real.cosh_pos x).ne').symm

private theorem cosh_sq_mul_one_sub_tanh_sq (x : ℝ) :
    Real.cosh x ^ 2 * (1 - Real.tanh x ^ 2) = 1 := by
  calc
    Real.cosh x ^ 2 * (1 - Real.tanh x ^ 2)
      = Real.cosh x ^ 2 - (Real.tanh x * Real.cosh x) ^ 2 := by ring
    _ = Real.cosh x ^ 2 - Real.sinh x ^ 2 := by rw [← sinh_eq_tanh_mul_cosh x]
    _ = 1 := Real.cosh_sq_sub_sinh_sq x

/-- Ultraparallel sphere-packing inequality `1 < spEdgeCosh ϕ r₁ r₂` expressed in `tanh`
coordinates for positive radii and non-negative cosine weight. -/
theorem one_lt_spEdgeCosh_iff_tanh {ϕ r₁ r₂ : ℝ} (hϕ : 0 ≤ Real.cos ϕ) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    1 < spEdgeCosh ϕ r₁ r₂ ↔
      1 - Real.cos ϕ ^ 2 <
        Real.tanh r₁ ^ 2 + Real.tanh r₂ ^ 2 + 2 * Real.cos ϕ * Real.tanh r₁ * Real.tanh r₂ := by
  have hc₁ : 0 < Real.cosh r₁ := Real.cosh_pos r₁
  have hc₂ : 0 < Real.cosh r₂ := Real.cosh_pos r₂
  have ht₁ : 0 < Real.tanh r₁ := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hr₁) hc₁
  have ht₂ : 0 < Real.tanh r₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hr₂) hc₂
  have hsp : spEdgeCosh ϕ r₁ r₂ =
      Real.cosh r₁ * Real.cosh r₂ * (Real.tanh r₁ * Real.tanh r₂ + Real.cos ϕ) := by
    rw [spEdgeCosh_apply, sinh_eq_tanh_mul_cosh r₁, sinh_eq_tanh_mul_cosh r₂]; ring
  have hpos : 0 < spEdgeCosh ϕ r₁ r₂ := by rw [hsp]; positivity
  have hid₁ := cosh_sq_mul_one_sub_tanh_sq r₁
  have hid₂ := cosh_sq_mul_one_sub_tanh_sq r₂
  have hprod_pos : 0 < Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 := by positivity
  have hdiff : (1 - Real.tanh r₁ ^ 2) * (1 - Real.tanh r₂ ^ 2) -
      (Real.tanh r₁ * Real.tanh r₂ + Real.cos ϕ) ^ 2 =
      (1 - Real.cos ϕ ^ 2) -
        (Real.tanh r₁ ^ 2 + Real.tanh r₂ ^ 2 +
          2 * Real.cos ϕ * Real.tanh r₁ * Real.tanh r₂) := by ring
  constructor
  · intro h1
    have hsq : 1 ^ 2 < spEdgeCosh ϕ r₁ r₂ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos zero_lt_one, abs_of_pos hpos]; exact h1)
    have hmul :
        Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 *
            ((1 - Real.tanh r₁ ^ 2) * (1 - Real.tanh r₂ ^ 2)) <
          Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 *
            (Real.tanh r₁ * Real.tanh r₂ + Real.cos ϕ) ^ 2 := by
      calc
        Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 *
            ((1 - Real.tanh r₁ ^ 2) * (1 - Real.tanh r₂ ^ 2))
          = (Real.cosh r₁ ^ 2 * (1 - Real.tanh r₁ ^ 2)) *
              (Real.cosh r₂ ^ 2 * (1 - Real.tanh r₂ ^ 2)) := by ring
        _ = 1 * 1 := by rw [hid₁, hid₂]
        _ < spEdgeCosh ϕ r₁ r₂ ^ 2 := by simpa using hsq
        _ = Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 *
              (Real.tanh r₁ * Real.tanh r₂ + Real.cos ϕ) ^ 2 := by rw [hsp]; ring
    linarith [lt_of_mul_lt_mul_left hmul hprod_pos.le]
  · intro htanh
    have hsub : (1 - Real.tanh r₁ ^ 2) * (1 - Real.tanh r₂ ^ 2) <
        (Real.tanh r₁ * Real.tanh r₂ + Real.cos ϕ) ^ 2 := by linarith
    have hsq : 1 < spEdgeCosh ϕ r₁ r₂ ^ 2 := by
      calc
        (1 : ℝ) = (Real.cosh r₁ ^ 2 * (1 - Real.tanh r₁ ^ 2)) *
            (Real.cosh r₂ ^ 2 * (1 - Real.tanh r₂ ^ 2)) := by rw [hid₁, hid₂, mul_one]
        _ = Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 *
            ((1 - Real.tanh r₁ ^ 2) * (1 - Real.tanh r₂ ^ 2)) := by ring
        _ < Real.cosh r₁ ^ 2 * Real.cosh r₂ ^ 2 *
            (Real.tanh r₁ * Real.tanh r₂ + Real.cos ϕ) ^ 2 :=
          mul_lt_mul_of_pos_left hsub hprod_pos
        _ = spEdgeCosh ϕ r₁ r₂ ^ 2 := by rw [hsp]; ring
    nlinarith

private theorem sinh_lt_sinh_of_lt {x y : ℝ} (hxy : x < y) : Real.sinh x < Real.sinh y := by
  have hsub : Real.sinh y - Real.sinh x =
      2 * Real.sinh ((y - x) / 2) * Real.cosh ((y + x) / 2) := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp ((y - x) / 2) * Real.exp ((y + x) / 2) = Real.exp y := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-((y - x) / 2)) * Real.exp (-((y + x) / 2)) = Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp ((y - x) / 2) * Real.exp (-((y + x) / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (-((y - x) / 2)) * Real.exp ((y + x) / 2) = Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    linarith
  linarith [mul_pos (Real.sinh_pos_iff.mpr (show 0 < (y - x) / 2 by linarith))
    (Real.cosh_pos ((y + x) / 2))]

private theorem cosh_le_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have hsub : Real.cosh y - Real.cosh x =
      2 * Real.sinh ((y - x) / 2) * Real.sinh ((y + x) / 2) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp ((y - x) / 2) * Real.exp ((y + x) / 2) = Real.exp y := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-((y - x) / 2)) * Real.exp (-((y + x) / 2)) = Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp ((y - x) / 2) * Real.exp (-((y + x) / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (-((y - x) / 2)) * Real.exp ((y + x) / 2) = Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    linarith
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · linarith [mul_pos (Real.sinh_pos_iff.mpr (show 0 < (y - x) / 2 by linarith))
      (Real.sinh_pos_iff.mpr (show 0 < (y + x) / 2 by linarith))]

/-- Strict monotonicity of `spEdgeCosh ϕ` in its first radius variable on `(0, ∞)` when
`0 ≤ cos ϕ` and `0 < r₂`. -/
theorem strictMonoOn_spEdgeCosh_left {ϕ r₂ : ℝ} (hϕ : 0 ≤ Real.cos ϕ) (hr₂ : 0 < r₂) :
    StrictMonoOn (fun r₁ ↦ spEdgeCosh ϕ r₁ r₂) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  simp only [spEdgeCosh_apply]
  have h1 : Real.sinh x * Real.sinh r₂ < Real.sinh y * Real.sinh r₂ :=
    mul_lt_mul_of_pos_right (sinh_lt_sinh_of_lt hxy) (Real.sinh_pos_iff.mpr hr₂)
  have h2 : Real.cos ϕ * Real.cosh x * Real.cosh r₂ ≤
      Real.cos ϕ * Real.cosh y * Real.cosh r₂ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cosh_le_cosh_of_nonneg hx.le hxy.le) hϕ)
      (Real.cosh_pos r₂).le
  linarith

/-- Strict monotonicity of `spEdgeCosh ϕ` in its second radius variable on `(0, ∞)` when
`0 ≤ cos ϕ` and `0 < r₁`. -/
theorem strictMonoOn_spEdgeCosh_right {ϕ r₁ : ℝ} (hϕ : 0 ≤ Real.cos ϕ) (hr₁ : 0 < r₁) :
    StrictMonoOn (spEdgeCosh ϕ r₁) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [spEdgeCosh_comm ϕ r₁ x, spEdgeCosh_comm ϕ r₁ y]
  exact strictMonoOn_spEdgeCosh_left hϕ hr₁ hx hy hxy

/-- Joint strict monotonicity of `spEdgeCosh ϕ` on `(0, ∞)²` when `0 ≤ cos ϕ`. -/
theorem spEdgeCosh_lt_spEdgeCosh {ϕ r₁ r₁' r₂ r₂' : ℝ} (hϕ : 0 ≤ Real.cos ϕ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') (hlt : r₁ < r₁' ∨ r₂ < r₂') :
    spEdgeCosh ϕ r₁ r₂ < spEdgeCosh ϕ r₁' r₂' := by
  have hr₁' : 0 < r₁' := lt_of_lt_of_le hr₁ h₁
  have hr₂' : 0 < r₂' := lt_of_lt_of_le hr₂ h₂
  rcases hlt with hlt₁ | hlt₂
  · exact lt_of_lt_of_le (strictMonoOn_spEdgeCosh_left hϕ hr₂ hr₁ hr₁' hlt₁)
      ((strictMonoOn_spEdgeCosh_right hϕ hr₁').monotoneOn hr₂ hr₂' h₂)
  · exact lt_of_le_of_lt ((strictMonoOn_spEdgeCosh_left hϕ hr₂).monotoneOn hr₁ hr₁' h₁)
      (strictMonoOn_spEdgeCosh_right hϕ hr₁' hr₂ hr₂' hlt₂)

/-! ### Admissibility Polynomials, Linear Forms, Quadratic Coefficients, and Exceptional Set -/

/-- Vertex-triangle determinant polynomial `Q₁` in the six hyperbolic edge cosines `c : Fin 6 → ℝ`
ordered as `(c_{01}, c_{02}, c_{03}, c_{12}, c_{13}, c_{23})`. -/
def polyQ1 (c : Fin 6 → ℝ) : ℝ :=
  c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2
    - c 0 ^ 2 * c 5 ^ 2 - c 1 ^ 2 * c 4 ^ 2 - c 2 ^ 2 * c 3 ^ 2
    + 2 * c 0 * c 1 * c 3 + 2 * c 1 * c 2 * c 5 + 2 * c 3 * c 4 * c 5 + 2 * c 0 * c 2 * c 4
    + 2 * c 1 * c 2 * c 3 * c 4 + 2 * c 0 * c 1 * c 4 * c 5 + 2 * c 0 * c 2 * c 3 * c 5 - 1

theorem polyQ1_def :
    polyQ1 = fun c : Fin 6 → ℝ ↦
      c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2
        - c 0 ^ 2 * c 5 ^ 2 - c 1 ^ 2 * c 4 ^ 2 - c 2 ^ 2 * c 3 ^ 2
        + 2 * c 0 * c 1 * c 3 + 2 * c 1 * c 2 * c 5 + 2 * c 3 * c 4 * c 5 + 2 * c 0 * c 2 * c 4
        + 2 * c 1 * c 2 * c 3 * c 4 + 2 * c 0 * c 1 * c 4 * c 5
        + 2 * c 0 * c 2 * c 3 * c 5 - 1 := by rfl

@[simp]
theorem polyQ1_apply (c : Fin 6 → ℝ) :
    polyQ1 c =
      c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2
        - c 0 ^ 2 * c 5 ^ 2 - c 1 ^ 2 * c 4 ^ 2 - c 2 ^ 2 * c 3 ^ 2
        + 2 * c 0 * c 1 * c 3 + 2 * c 1 * c 2 * c 5 + 2 * c 3 * c 4 * c 5 + 2 * c 0 * c 2 * c 4
        + 2 * c 1 * c 2 * c 3 * c 4 + 2 * c 0 * c 1 * c 4 * c 5
        + 2 * c 0 * c 2 * c 3 * c 5 - 1 := by rfl

/-- Constant-term polynomial `Q₃` in the six intersection-angle cosines `cos (Φ e)`. -/
noncomputable def polyQ3 (Φ : Fin 6 → ℝ) : ℝ :=
  let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
  let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
  2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
    + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f + 2 * d * e * f
    + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2
    - a ^ 2 * f ^ 2 - b ^ 2 * e ^ 2 - c ^ 2 * d ^ 2 - 1

theorem polyQ3_def :
    polyQ3 = fun Φ : Fin 6 → ℝ ↦
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
        + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f + 2 * d * e * f
        + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2
        - a ^ 2 * f ^ 2 - b ^ 2 * e ^ 2 - c ^ 2 * d ^ 2 - 1 := by rfl

@[simp]
theorem polyQ3_apply (Φ : Fin 6 → ℝ) :
    polyQ3 Φ =
      2 * Real.cos (Φ 0) * Real.cos (Φ 1) * Real.cos (Φ 4) * Real.cos (Φ 5)
        + 2 * Real.cos (Φ 0) * Real.cos (Φ 2) * Real.cos (Φ 3) * Real.cos (Φ 5)
        + 2 * Real.cos (Φ 1) * Real.cos (Φ 2) * Real.cos (Φ 3) * Real.cos (Φ 4)
        + 2 * Real.cos (Φ 0) * Real.cos (Φ 1) * Real.cos (Φ 3)
        + 2 * Real.cos (Φ 0) * Real.cos (Φ 2) * Real.cos (Φ 4)
        + 2 * Real.cos (Φ 1) * Real.cos (Φ 2) * Real.cos (Φ 5)
        + 2 * Real.cos (Φ 3) * Real.cos (Φ 4) * Real.cos (Φ 5)
        + Real.cos (Φ 0) ^ 2 + Real.cos (Φ 1) ^ 2 + Real.cos (Φ 2) ^ 2
        + Real.cos (Φ 3) ^ 2 + Real.cos (Φ 4) ^ 2 + Real.cos (Φ 5) ^ 2
        - Real.cos (Φ 0) ^ 2 * Real.cos (Φ 5) ^ 2
        - Real.cos (Φ 1) ^ 2 * Real.cos (Φ 4) ^ 2
        - Real.cos (Φ 2) ^ 2 * Real.cos (Φ 3) ^ 2 - 1 := by rfl

theorem polyQ3_eq_polyQ1_cos (Φ : Fin 6 → ℝ) :
    polyQ3 Φ = polyQ1 (fun e ↦ Real.cos (Φ e)) := by
  simp only [polyQ3_apply, polyQ1_apply]; ring

/-- Linear forms `h_ν` (`ν : Fin 4`) in the `tanh` coordinates `t : Fin 4 → ℝ`. -/
noncomputable def linearH (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
  let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
  match ν with
  | 0 => t 0 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
      + t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
  | 1 => t 1 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
      + t 0 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
      + t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
  | 2 => t 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
      + t 0 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + t 1 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
      + t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)
  | 3 => t 3 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
      + t 0 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
      + t 1 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
      + t 2 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)

@[simp]
theorem linearH_zero (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    linearH Φ t 0 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      t 0 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
        + t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e) := by rfl

@[simp]
theorem linearH_one (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    linearH Φ t 1 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      t 1 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
        + t 0 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d) := by rfl

@[simp]
theorem linearH_two (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    linearH Φ t 2 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      t 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
        + t 0 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + t 1 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d) := by rfl

@[simp]
theorem linearH_three (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    linearH Φ t 3 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      t 3 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
        + t 0 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
        + t 1 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
        + t 2 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d) := by rfl

/-- Quadratic admissibility polynomial `Q₂` in `tanh` coordinates `t : Fin 4 → ℝ` for edge weights
`Φ : Fin 6 → ℝ`. -/
noncomputable def polyQ2 (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
  let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
  t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
    + t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
    + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
    + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
    + 2 * t 0 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
    + 2 * t 0 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
    + 2 * t 0 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
    + 2 * t 1 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
    + 2 * t 1 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
    + 2 * t 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)
    + 2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
    + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f + 2 * d * e * f
    + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2
    - a ^ 2 * f ^ 2 - b ^ 2 * e ^ 2 - c ^ 2 * d ^ 2 - 1

@[simp]
theorem polyQ2_apply (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    polyQ2 Φ t =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
        + t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
        + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
        + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
        + 2 * t 0 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + 2 * t 0 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + 2 * t 0 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
        + 2 * t 1 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + 2 * t 1 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
        + 2 * t 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)
        + 2 * a * b * e * f + 2 * a * c * d * f + 2 * b * c * d * e
        + 2 * a * b * d + 2 * a * c * e + 2 * b * c * f + 2 * d * e * f
        + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2
        - a ^ 2 * f ^ 2 - b ^ 2 * e ^ 2 - c ^ 2 * d ^ 2 - 1 := by rfl

/-- Leading quadratic coefficient `A_ν` of `-Q₂` viewed as a univariate quadratic in `t_ν`. -/
noncomputable def coeffA (Φ : Fin 6 → ℝ) (ν : Fin 4) : ℝ :=
  let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
  let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
  match ν with
  | 0 => d ^ 2 + e ^ 2 + f ^ 2 + 2 * d * e * f - 1
  | 1 => b ^ 2 + c ^ 2 + f ^ 2 + 2 * b * c * f - 1
  | 2 => a ^ 2 + c ^ 2 + e ^ 2 + 2 * a * c * e - 1
  | 3 => a ^ 2 + b ^ 2 + d ^ 2 + 2 * a * b * d - 1

@[simp]
theorem coeffA_zero (Φ : Fin 6 → ℝ) :
    coeffA Φ 0 =
      Real.cos (Φ 3) ^ 2 + Real.cos (Φ 4) ^ 2 + Real.cos (Φ 5) ^ 2
        + 2 * Real.cos (Φ 3) * Real.cos (Φ 4) * Real.cos (Φ 5) - 1 := by rfl

@[simp]
theorem coeffA_one (Φ : Fin 6 → ℝ) :
    coeffA Φ 1 =
      Real.cos (Φ 1) ^ 2 + Real.cos (Φ 2) ^ 2 + Real.cos (Φ 5) ^ 2
        + 2 * Real.cos (Φ 1) * Real.cos (Φ 2) * Real.cos (Φ 5) - 1 := by rfl

@[simp]
theorem coeffA_two (Φ : Fin 6 → ℝ) :
    coeffA Φ 2 =
      Real.cos (Φ 0) ^ 2 + Real.cos (Φ 2) ^ 2 + Real.cos (Φ 4) ^ 2
        + 2 * Real.cos (Φ 0) * Real.cos (Φ 2) * Real.cos (Φ 4) - 1 := by rfl

@[simp]
theorem coeffA_three (Φ : Fin 6 → ℝ) :
    coeffA Φ 3 =
      Real.cos (Φ 0) ^ 2 + Real.cos (Φ 1) ^ 2 + Real.cos (Φ 3) ^ 2
        + 2 * Real.cos (Φ 0) * Real.cos (Φ 1) * Real.cos (Φ 3) - 1 := by rfl

/-- Linear coefficient `B_ν` of `-Q₂` viewed as a univariate quadratic in `t_ν` (independent of
`t ν`). -/
noncomputable def coeffB (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
  let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
  match ν with
  | 0 => -(2 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + 2 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + 2 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e))
  | 1 => -(2 * t 0 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + 2 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
      + 2 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d))
  | 2 => -(2 * t 0 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + 2 * t 1 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
      + 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d))
  | 3 => -(2 * t 0 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
      + 2 * t 1 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
      + 2 * t 2 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d))

@[simp]
theorem coeffB_zero (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffB Φ t 0 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(2 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + 2 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + 2 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)) := by rfl

@[simp]
theorem coeffB_one (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffB Φ t 1 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(2 * t 0 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + 2 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + 2 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)) := by rfl

@[simp]
theorem coeffB_two (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffB Φ t 2 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(2 * t 0 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + 2 * t 1 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)) := by rfl

@[simp]
theorem coeffB_three (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffB Φ t 3 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(2 * t 0 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
        + 2 * t 1 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
        + 2 * t 2 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)) := by rfl

/-- Constant term `C_ν` of `-Q₂` viewed as a univariate quadratic in `t_ν` (independent of
`t ν`). -/
noncomputable def coeffC (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
  let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
  match ν with
  | 0 => -(t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
      + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
      + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
      + 2 * t 1 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
      + 2 * t 1 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
      + 2 * t 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d) + polyQ3 Φ)
  | 1 => -(t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
      + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
      + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
      + 2 * t 0 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + 2 * t 0 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
      + 2 * t 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d) + polyQ3 Φ)
  | 2 => -(t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
      + t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
      + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
      + 2 * t 0 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + 2 * t 0 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
      + 2 * t 1 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d) + polyQ3 Φ)
  | 3 => -(t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
      + t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
      + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
      + 2 * t 0 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
      + 2 * t 0 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
      + 2 * t 1 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e) + polyQ3 Φ)

@[simp]
theorem coeffC_zero (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffC Φ t 0 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
        + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
        + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
        + 2 * t 1 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + 2 * t 1 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
        + 2 * t 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)
        + polyQ3 Φ) := by rfl

@[simp]
theorem coeffC_one (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffC Φ t 1 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
        + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
        + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
        + 2 * t 0 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + 2 * t 0 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
        + 2 * t 2 * t 3 * ((1 - a ^ 2) * f + b * c + d * e + a * b * e + a * c * d)
        + polyQ3 Φ) := by rfl

@[simp]
theorem coeffC_two (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffC Φ t 2 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
        + t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
        + t 3 ^ 2 * (1 - a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b * d)
        + 2 * t 0 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + 2 * t 0 * t 3 * ((1 - d ^ 2) * c + a * e + b * f + a * d * f + b * d * e)
        + 2 * t 1 * t 3 * ((1 - b ^ 2) * e + a * c + d * f + a * b * f + b * c * d)
        + polyQ3 Φ) := by rfl

@[simp]
theorem coeffC_three (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    coeffC Φ t 3 =
      let a := Real.cos (Φ 0); let b := Real.cos (Φ 1); let c := Real.cos (Φ 2);
      let d := Real.cos (Φ 3); let e := Real.cos (Φ 4); let f := Real.cos (Φ 5);
      -(t 0 ^ 2 * (1 - d ^ 2 - e ^ 2 - f ^ 2 - 2 * d * e * f)
        + t 1 ^ 2 * (1 - b ^ 2 - c ^ 2 - f ^ 2 - 2 * b * c * f)
        + t 2 ^ 2 * (1 - a ^ 2 - c ^ 2 - e ^ 2 - 2 * a * c * e)
        + 2 * t 0 * t 1 * ((1 - f ^ 2) * a + b * d + c * e + b * e * f + c * d * f)
        + 2 * t 0 * t 2 * ((1 - e ^ 2) * b + a * d + c * f + a * e * f + c * d * e)
        + 2 * t 1 * t 2 * ((1 - c ^ 2) * d + a * b + e * f + a * c * f + b * c * e)
        + polyQ3 Φ) := by rfl

/-- Discriminant `Δ_ν = B_ν² - 4 A_ν C_ν` of `-Q₂` as a quadratic polynomial in `t_ν`. -/
noncomputable def discrimDelta (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  coeffB Φ t ν ^ 2 - 4 * coeffA Φ ν * coeffC Φ t ν

theorem discrimDelta_def :
    discrimDelta = fun Φ t ν ↦ coeffB Φ t ν ^ 2 - 4 * coeffA Φ ν * coeffC Φ t ν := by rfl

@[simp]
theorem discrimDelta_apply (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    discrimDelta Φ t ν = coeffB Φ t ν ^ 2 - 4 * coeffA Φ ν * coeffC Φ t ν := by rfl

/-- Exceptional set `S` of the three tetrahedral weight configurations in `[0, π / 2]⁶` assigning
`0` (cosine `1`) to one pair of opposite edges and `π / 2` (cosine `0`) to the remaining four
edges. -/
noncomputable def exceptionalWeightSet : Set (Fin 6 → ℝ) :=
  {![0, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, 0],
   ![Real.pi / 2, 0, Real.pi / 2, Real.pi / 2, 0, Real.pi / 2],
   ![Real.pi / 2, Real.pi / 2, 0, 0, Real.pi / 2, Real.pi / 2]}

theorem exceptionalWeightSet_def :
    exceptionalWeightSet =
      {![0, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, 0],
       ![Real.pi / 2, 0, Real.pi / 2, Real.pi / 2, 0, Real.pi / 2],
       ![Real.pi / 2, Real.pi / 2, 0, 0, Real.pi / 2, Real.pi / 2]} := by rfl

@[simp]
theorem mem_exceptionalWeightSet_iff (Φ : Fin 6 → ℝ) :
    Φ ∈ exceptionalWeightSet ↔
      Φ = ![0, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, 0] ∨
      Φ = ![Real.pi / 2, 0, Real.pi / 2, Real.pi / 2, 0, Real.pi / 2] ∨
      Φ = ![Real.pi / 2, Real.pi / 2, 0, 0, Real.pi / 2, Real.pi / 2] := by
  simp [exceptionalWeightSet_def]

/-! ### Exact Algebraic Identities and `S₄`-Equivariance -/

/-- Exact cosine-to-`tanh` factorization `Q₁(c(r)) = (∏_ν cosh² r_ν) Q₂(Φ, tanh r)`. -/
theorem polyQ1_tetraEdgeCosh_eq_cosh_sq_mul_polyQ2 (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) :
    polyQ1 (tetraEdgeCosh Φ r) =
      (∏ ν : Fin 4, Real.cosh (r ν) ^ 2) * polyQ2 Φ (tanhVec r) := by
  rw [Fin.prod_univ_four]
  simp only [polyQ1_apply, polyQ2_apply, tetraEdgeCosh_apply,
    tetraEdgeFst_zero, tetraEdgeFst_one, tetraEdgeFst_two,
    tetraEdgeFst_three, tetraEdgeFst_four, tetraEdgeFst_five,
    tetraEdgeSnd_zero, tetraEdgeSnd_one, tetraEdgeSnd_two,
    tetraEdgeSnd_three, tetraEdgeSnd_four, tetraEdgeSnd_five,
    spEdgeCosh_apply, tanhVec_apply]
  rw [sinh_eq_tanh_mul_cosh (r 0), sinh_eq_tanh_mul_cosh (r 1),
    sinh_eq_tanh_mul_cosh (r 2), sinh_eq_tanh_mul_cosh (r 3)]
  have h0 := cosh_sq_mul_one_sub_tanh_sq (r 0)
  have h1 := cosh_sq_mul_one_sub_tanh_sq (r 1)
  have h2 := cosh_sq_mul_one_sub_tanh_sq (r 2)
  have h3 := cosh_sq_mul_one_sub_tanh_sq (r 3)
  set T0 := Real.tanh (r 0); set T1 := Real.tanh (r 1)
  set T2 := Real.tanh (r 2); set T3 := Real.tanh (r 3)
  set W0 := Real.cosh (r 0) ^ 2; set W1 := Real.cosh (r 1) ^ 2
  set W2 := Real.cosh (r 2) ^ 2; set W3 := Real.cosh (r 3) ^ 2
  set a := Real.cos (Φ 0); set b := Real.cos (Φ 1); set c := Real.cos (Φ 2)
  set d := Real.cos (Φ 3); set e := Real.cos (Φ 4); set f := Real.cos (Φ 5)
  have hQ2_factor :
      (let a' := a; let b' := b; let c' := c; let d' := d; let e' := e; let f' := f;
      T0 ^ 2 * (1 - d' ^ 2 - e' ^ 2 - f' ^ 2 - 2 * d' * e' * f')
        + T1 ^ 2 * (1 - b' ^ 2 - c' ^ 2 - f' ^ 2 - 2 * b' * c' * f')
        + T2 ^ 2 * (1 - a' ^ 2 - c' ^ 2 - e' ^ 2 - 2 * a' * c' * e')
        + T3 ^ 2 * (1 - a' ^ 2 - b' ^ 2 - d' ^ 2 - 2 * a' * b' * d')
        + 2 * T0 * T1 * ((1 - f' ^ 2) * a' + b' * d' + c' * e' + b' * e' * f' + c' * d' * f')
        + 2 * T0 * T2 * ((1 - e' ^ 2) * b' + a' * d' + c' * f' + a' * e' * f' + c' * d' * e')
        + 2 * T0 * T3 * ((1 - d' ^ 2) * c' + a' * e' + b' * f' + a' * d' * f' + b' * d' * e')
        + 2 * T1 * T2 * ((1 - c' ^ 2) * d' + a' * b' + e' * f' + a' * c' * f' + b' * c' * e')
        + 2 * T1 * T3 * ((1 - b' ^ 2) * e' + a' * c' + d' * f' + a' * b' * f' + b' * c' * d')
        + 2 * T2 * T3 * ((1 - a' ^ 2) * f' + b' * c' + d' * e' + a' * b' * e' + a' * c' * d')
        + 2 * a' * b' * e' * f' + 2 * a' * c' * d' * f' + 2 * b' * c' * d' * e'
        + 2 * a' * b' * d' + 2 * a' * c' * e' + 2 * b' * c' * f' + 2 * d' * e' * f'
        + a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 + e' ^ 2 + f' ^ 2
        - a' ^ 2 * f' ^ 2 - b' ^ 2 * e' ^ 2 - c' ^ 2 * d' ^ 2 - 1) =
      (T0 * T1 + a) ^ 2 * (1 - T2 ^ 2) * (1 - T3 ^ 2)
        + (T0 * T2 + b) ^ 2 * (1 - T1 ^ 2) * (1 - T3 ^ 2)
        + (T0 * T3 + c) ^ 2 * (1 - T1 ^ 2) * (1 - T2 ^ 2)
        + (T1 * T2 + d) ^ 2 * (1 - T0 ^ 2) * (1 - T3 ^ 2)
        + (T1 * T3 + e) ^ 2 * (1 - T0 ^ 2) * (1 - T2 ^ 2)
        + (T2 * T3 + f) ^ 2 * (1 - T0 ^ 2) * (1 - T1 ^ 2)
        - (T0 * T1 + a) ^ 2 * (T2 * T3 + f) ^ 2 - (T0 * T2 + b) ^ 2 * (T1 * T3 + e) ^ 2
        - (T0 * T3 + c) ^ 2 * (T1 * T2 + d) ^ 2
        + 2 * (T0 * T1 + a) * (T0 * T2 + b) * (T1 * T2 + d) * (1 - T3 ^ 2)
        + 2 * (T0 * T2 + b) * (T0 * T3 + c) * (T2 * T3 + f) * (1 - T1 ^ 2)
        + 2 * (T1 * T2 + d) * (T1 * T3 + e) * (T2 * T3 + f) * (1 - T0 ^ 2)
        + 2 * (T0 * T1 + a) * (T0 * T3 + c) * (T1 * T3 + e) * (1 - T2 ^ 2)
        + 2 * (T0 * T2 + b) * (T0 * T3 + c) * (T1 * T2 + d) * (T1 * T3 + e)
        + 2 * (T0 * T1 + a) * (T0 * T2 + b) * (T1 * T3 + e) * (T2 * T3 + f)
        + 2 * (T0 * T1 + a) * (T0 * T3 + c) * (T1 * T2 + d) * (T2 * T3 + f)
        - (1 - T0 ^ 2) * (1 - T1 ^ 2) * (1 - T2 ^ 2) * (1 - T3 ^ 2) := by ring
  rw [hQ2_factor]
  have hgroup :
      W0 * W1 * W2 * W3 *
        ((T0 * T1 + a) ^ 2 * (1 - T2 ^ 2) * (1 - T3 ^ 2)
          + (T0 * T2 + b) ^ 2 * (1 - T1 ^ 2) * (1 - T3 ^ 2)
          + (T0 * T3 + c) ^ 2 * (1 - T1 ^ 2) * (1 - T2 ^ 2)
          + (T1 * T2 + d) ^ 2 * (1 - T0 ^ 2) * (1 - T3 ^ 2)
          + (T1 * T3 + e) ^ 2 * (1 - T0 ^ 2) * (1 - T2 ^ 2)
          + (T2 * T3 + f) ^ 2 * (1 - T0 ^ 2) * (1 - T1 ^ 2)
          - (T0 * T1 + a) ^ 2 * (T2 * T3 + f) ^ 2 - (T0 * T2 + b) ^ 2 * (T1 * T3 + e) ^ 2
          - (T0 * T3 + c) ^ 2 * (T1 * T2 + d) ^ 2
          + 2 * (T0 * T1 + a) * (T0 * T2 + b) * (T1 * T2 + d) * (1 - T3 ^ 2)
          + 2 * (T0 * T2 + b) * (T0 * T3 + c) * (T2 * T3 + f) * (1 - T1 ^ 2)
          + 2 * (T1 * T2 + d) * (T1 * T3 + e) * (T2 * T3 + f) * (1 - T0 ^ 2)
          + 2 * (T0 * T1 + a) * (T0 * T3 + c) * (T1 * T3 + e) * (1 - T2 ^ 2)
          + 2 * (T0 * T2 + b) * (T0 * T3 + c) * (T1 * T2 + d) * (T1 * T3 + e)
          + 2 * (T0 * T1 + a) * (T0 * T2 + b) * (T1 * T3 + e) * (T2 * T3 + f)
          + 2 * (T0 * T1 + a) * (T0 * T3 + c) * (T1 * T2 + d) * (T2 * T3 + f)
          - (1 - T0 ^ 2) * (1 - T1 ^ 2) * (1 - T2 ^ 2) * (1 - T3 ^ 2)) =
      W0 * W1 * (T0 * T1 + a) ^ 2 * (W2 * (1 - T2 ^ 2)) * (W3 * (1 - T3 ^ 2))
        + W0 * W2 * (T0 * T2 + b) ^ 2 * (W1 * (1 - T1 ^ 2)) * (W3 * (1 - T3 ^ 2))
        + W0 * W3 * (T0 * T3 + c) ^ 2 * (W1 * (1 - T1 ^ 2)) * (W2 * (1 - T2 ^ 2))
        + W1 * W2 * (T1 * T2 + d) ^ 2 * (W0 * (1 - T0 ^ 2)) * (W3 * (1 - T3 ^ 2))
        + W1 * W3 * (T1 * T3 + e) ^ 2 * (W0 * (1 - T0 ^ 2)) * (W2 * (1 - T2 ^ 2))
        + W2 * W3 * (T2 * T3 + f) ^ 2 * (W0 * (1 - T0 ^ 2)) * (W1 * (1 - T1 ^ 2))
        - W0 * W1 * W2 * W3 * (T0 * T1 + a) ^ 2 * (T2 * T3 + f) ^ 2
        - W0 * W1 * W2 * W3 * (T0 * T2 + b) ^ 2 * (T1 * T3 + e) ^ 2
        - W0 * W1 * W2 * W3 * (T0 * T3 + c) ^ 2 * (T1 * T2 + d) ^ 2
        + 2 * W0 * W1 * W2 * (T0 * T1 + a) * (T0 * T2 + b) * (T1 * T2 + d) * (W3 * (1 - T3 ^ 2))
        + 2 * W0 * W2 * W3 * (T0 * T2 + b) * (T0 * T3 + c) * (T2 * T3 + f) * (W1 * (1 - T1 ^ 2))
        + 2 * W1 * W2 * W3 * (T1 * T2 + d) * (T1 * T3 + e) * (T2 * T3 + f) * (W0 * (1 - T0 ^ 2))
        + 2 * W0 * W1 * W3 * (T0 * T1 + a) * (T0 * T3 + c) * (T1 * T3 + e) * (W2 * (1 - T2 ^ 2))
        + 2 * W0 * W1 * W2 * W3 * (T0 * T2 + b) * (T0 * T3 + c) * (T1 * T2 + d) * (T1 * T3 + e)
        + 2 * W0 * W1 * W2 * W3 * (T0 * T1 + a) * (T0 * T2 + b) * (T1 * T3 + e) * (T2 * T3 + f)
        + 2 * W0 * W1 * W2 * W3 * (T0 * T1 + a) * (T0 * T3 + c) * (T1 * T2 + d) * (T2 * T3 + f)
        - (W0 * (1 - T0 ^ 2)) * (W1 * (1 - T1 ^ 2)) * (W2 * (1 - T2 ^ 2)) *
            (W3 * (1 - T3 ^ 2)) := by ring
  rw [hgroup, h0, h1, h2, h3]
  ring

/-- Decomposition `Q₂(Φ, t) = ∑_ν t_ν h_ν(Φ, t) + Q₃(Φ)`. -/
theorem polyQ2_eq_sum_t_mul_linearH_add_polyQ3 (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    polyQ2 Φ t = (∑ ν : Fin 4, t ν * linearH Φ t ν) + polyQ3 Φ := by
  rw [Fin.sum_univ_four]
  simp only [polyQ2_apply, linearH_zero, linearH_one, linearH_two, linearH_three, polyQ3_apply]
  ring

/-- Univariate quadratic decomposition `-Q₂(Φ, t) = A_ν t_ν² + B_ν t_ν + C_ν` for each vertex
`ν : Fin 4`. -/
theorem neg_polyQ2_eq_quadratic (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    -polyQ2 Φ t = coeffA Φ ν * t ν ^ 2 + coeffB Φ t ν * t ν + coeffC Φ t ν := by
  revert ν; refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [polyQ2_apply, polyQ3_apply, coeffA_zero, coeffB_zero, coeffC_zero]; ring
  · simp only [polyQ2_apply, polyQ3_apply, coeffA_one, coeffB_one, coeffC_one]; ring
  · simp only [polyQ2_apply, polyQ3_apply, coeffA_two, coeffB_two, coeffC_two]; ring
  · simp only [polyQ2_apply, polyQ3_apply, coeffA_three, coeffB_three, coeffC_three]; ring

/-- Independence of `coeffB Φ t ν` from the coordinate `t ν`. -/
theorem coeffB_congr_of_ne (Φ : Fin 6 → ℝ) {t₁ t₂ : Fin 4 → ℝ} (ν : Fin 4)
    (h : ∀ ω ≠ ν, t₁ ω = t₂ ω) : coeffB Φ t₁ ν = coeffB Φ t₂ ν := by
  revert ν h; refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro h
  · simp only [coeffB_zero, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  · simp only [coeffB_one, h 0 (by decide), h 2 (by decide), h 3 (by decide)]
  · simp only [coeffB_two, h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · simp only [coeffB_three, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

/-- Independence of `coeffC Φ t ν` from the coordinate `t ν`. -/
theorem coeffC_congr_of_ne (Φ : Fin 6 → ℝ) {t₁ t₂ : Fin 4 → ℝ} (ν : Fin 4)
    (h : ∀ ω ≠ ν, t₁ ω = t₂ ω) : coeffC Φ t₁ ν = coeffC Φ t₂ ν := by
  revert ν h; refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro h
  · simp only [coeffC_zero, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  · simp only [coeffC_one, h 0 (by decide), h 2 (by decide), h 3 (by decide)]
  · simp only [coeffC_two, h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · simp only [coeffC_three, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

/-- Derivative relation `h_ν = -(1 / 2) * (2 A_ν t_ν + B_ν)` for every `ν : Fin 4`. -/
theorem linearH_eq_neg_half_deriv (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    linearH Φ t ν = -(1 / 2 : ℝ) * (2 * coeffA Φ ν * t ν + coeffB Φ t ν) := by
  revert ν; refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [linearH_zero, coeffA_zero, coeffB_zero]; ring
  · simp only [linearH_one, coeffA_one, coeffB_one]; ring
  · simp only [linearH_two, coeffA_two, coeffB_two]; ring
  · simp only [linearH_three, coeffA_three, coeffB_three]; ring

/-- Vanishing of `polyQ2 Φ t` identically on `exceptionalWeightSet`. -/
theorem polyQ2_eq_zero_of_mem_exceptionalWeightSet {Φ : Fin 6 → ℝ}
    (hΦ : Φ ∈ exceptionalWeightSet) (t : Fin 4 → ℝ) : polyQ2 Φ t = 0 := by
  rcases mem_exceptionalWeightSet_iff Φ |>.mp hΦ with rfl | rfl | rfl <;>
    · simp only [polyQ2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.cos_zero, Real.cos_pi_div_two]
      ring

/-- Weights bounded above by `arccos (1 / 3)` avoid `exceptionalWeightSet`. -/
theorem disjoint_exceptionalWeightSet_arccos_one_third {Φ : Fin 6 → ℝ}
    (hΦ : ∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) : Φ ∉ exceptionalWeightSet := by
  have hlt : Real.arccos (1 / 3) < Real.pi / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_pos.mpr (show (0 : ℝ) < 1 / 3 by norm_num)]
  intro hmem
  rcases mem_exceptionalWeightSet_iff Φ |>.mp hmem with rfl | rfl | rfl
  · have h1 := (hΦ 1).2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  · have h0 := (hΦ 0).2
    simp only [Matrix.cons_val_zero] at h0
    linarith
  · have h0 := (hΦ 0).2
    simp only [Matrix.cons_val_zero] at h0
    linarith

/-- Symmetric lookup mapping two distinct vertices in `Fin 4` to their lexicographic edge index in
`Fin 6` (defaulting to `0` on the diagonal). -/
def pairToEdge : Fin 4 → Fin 4 → Fin 6
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

/-- Induced action of a vertex permutation `σ : Equiv.Perm (Fin 4)` on edge indices `Fin 6`. -/
def permEdge (σ : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 :=
  pairToEdge (σ (tetraEdgeFst e)) (σ (tetraEdgeSnd e))

/-- Pullback of an edge weight `Φ : Fin 6 → ℝ` along `σ : Equiv.Perm (Fin 4)`. -/
def permWeight (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun e ↦ Φ (permEdge σ e)

/-- Pullback of a vertex vector `t : Fin 4 → ℝ` along `σ : Equiv.Perm (Fin 4)`. -/
def permVec (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun ν ↦ t (σ ν)

theorem permEdge_def (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    permEdge σ e = pairToEdge (σ (tetraEdgeFst e)) (σ (tetraEdgeSnd e)) := by rfl

@[simp]
theorem permWeight_apply (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (e : Fin 6) :
    permWeight σ Φ e = Φ (permEdge σ e) := by rfl

@[simp]
theorem permVec_apply (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) (ν : Fin 4) :
    permVec σ t ν = t (σ ν) := by rfl

private theorem pairToEdge_comm : ∀ u v : Fin 4, pairToEdge u v = pairToEdge v u := by decide

private theorem tetraEdgeFst_ne_snd : ∀ e : Fin 6, tetraEdgeFst e ≠ tetraEdgeSnd e := by decide

private theorem endpoints_pairToEdge :
    ∀ u v : Fin 4, u ≠ v →
      (tetraEdgeFst (pairToEdge u v) = u ∧ tetraEdgeSnd (pairToEdge u v) = v) ∨
      (tetraEdgeFst (pairToEdge u v) = v ∧ tetraEdgeSnd (pairToEdge u v) = u) := by decide

@[simp]
theorem permEdge_one (e : Fin 6) : permEdge 1 e = e := by
  revert e; exact forall_fin6 rfl rfl rfl rfl rfl rfl

theorem permEdge_mul (σ τ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    permEdge (σ * τ) e = permEdge σ (permEdge τ e) := by
  have hne : τ (tetraEdgeFst e) ≠ τ (tetraEdgeSnd e) :=
    τ.injective.ne (tetraEdgeFst_ne_snd e)
  rcases endpoints_pairToEdge (τ (tetraEdgeFst e)) (τ (tetraEdgeSnd e)) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [permEdge_def, Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
  · simp only [permEdge_def, Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, pairToEdge_comm]

@[simp]
theorem permWeight_one (Φ : Fin 6 → ℝ) : permWeight 1 Φ = Φ := by
  funext e; simp

theorem permWeight_mul (σ τ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) :
    permWeight (σ * τ) Φ = permWeight τ (permWeight σ Φ) := by
  funext e; simp [permEdge_mul]

@[simp]
theorem permVec_one (t : Fin 4 → ℝ) : permVec 1 t = t := by
  funext ν; simp

theorem permVec_mul (σ τ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) :
    permVec (σ * τ) t = permVec τ (permVec σ t) := by
  funext ν; simp

@[simp]
theorem tanhVec_permVec (σ : Equiv.Perm (Fin 4)) (r : Fin 4 → ℝ) :
    tanhVec (permVec σ r) = permVec σ (tanhVec r) := by
  funext ν; simp

theorem tetraEdgeCosh_perm (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) :
    tetraEdgeCosh (permWeight σ Φ) (permVec σ r) = permWeight σ (tetraEdgeCosh Φ r) := by
  funext e
  have hne : σ (tetraEdgeFst e) ≠ σ (tetraEdgeSnd e) :=
    σ.injective.ne (tetraEdgeFst_ne_snd e)
  simp only [tetraEdgeCosh_apply, permWeight_apply, permVec_apply, permEdge_def]
  rcases endpoints_pairToEdge (σ (tetraEdgeFst e)) (σ (tetraEdgeSnd e)) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, spEdgeCosh_comm]

private theorem swap_12_eq :
    Equiv.swap (1 : Fin 4) 2 = Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 0 1) := by decide

private theorem swap_13_eq :
    Equiv.swap (1 : Fin 4) 3 = Equiv.swap 0 1 * (Equiv.swap 0 3 * Equiv.swap 0 1) := by decide

private theorem swap_23_eq :
    Equiv.swap (2 : Fin 4) 3 = Equiv.swap 0 2 * (Equiv.swap 0 3 * Equiv.swap 0 2) := by decide

/-- Helper induction principle reducing any `S₄` identity on `Equiv.Perm (Fin 4)` to the identity,
closure under left multiplication, and the three transpositions `(0 1)`, `(0 2)`, `(0 3)`. -/
private theorem perm_fin4_induction (P : Equiv.Perm (Fin 4) → Prop) (h1 : P 1)
    (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hs01 : P (Equiv.swap 0 1)) (hs02 : P (Equiv.swap 0 2)) (hs03 : P (Equiv.swap 0 3))
    (σ : Equiv.Perm (Fin 4)) : P σ := by
  refine Equiv.Perm.swap_induction_on σ h1 (fun π x y hxy hπ ↦ ?_)
  suffices hswap : P (Equiv.swap x y) from hmul _ _ hswap hπ
  revert x y hxy
  refine forall_fin4 ?_ ?_ ?_ ?_
  · refine forall_fin4 (fun h ↦ absurd rfl h) (fun _ ↦ hs01) (fun _ ↦ hs02) (fun _ ↦ hs03)
  · refine forall_fin4 (fun _ ↦ ?_) (fun h ↦ absurd rfl h) (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [Equiv.swap_comm]; exact hs01
    · rw [swap_12_eq]; exact hmul _ _ hs01 (hmul _ _ hs02 hs01)
    · rw [swap_13_eq]; exact hmul _ _ hs01 (hmul _ _ hs03 hs01)
  · refine forall_fin4 (fun _ ↦ ?_) (fun _ ↦ ?_) (fun h ↦ absurd rfl h) (fun _ ↦ ?_)
    · rw [Equiv.swap_comm]; exact hs02
    · rw [Equiv.swap_comm, swap_12_eq]; exact hmul _ _ hs01 (hmul _ _ hs02 hs01)
    · rw [swap_23_eq]; exact hmul _ _ hs02 (hmul _ _ hs03 hs02)
  · refine forall_fin4 (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun h ↦ absurd rfl h)
    · rw [Equiv.swap_comm]; exact hs03
    · rw [Equiv.swap_comm, swap_13_eq]; exact hmul _ _ hs01 (hmul _ _ hs03 hs01)
    · rw [Equiv.swap_comm, swap_23_eq]; exact hmul _ _ hs02 (hmul _ _ hs03 hs02)

private theorem permEdge_swap01 :
    permEdge (Equiv.swap 0 1) = ![0, 3, 4, 1, 2, 5] := by decide

private theorem permEdge_swap02 :
    permEdge (Equiv.swap 0 2) = ![3, 1, 5, 0, 4, 2] := by decide

private theorem permEdge_swap03 :
    permEdge (Equiv.swap 0 3) = ![4, 5, 2, 3, 0, 1] := by decide

/-- `S₄`-invariance of `polyQ1`. -/
theorem polyQ1_permWeight (σ : Equiv.Perm (Fin 4)) (c : Fin 6 → ℝ) :
    polyQ1 (permWeight σ c) = polyQ1 c := by
  revert c
  refine perm_fin4_induction (fun τ ↦ ∀ c, polyQ1 (permWeight τ c) = polyQ1 c)
    (fun c ↦ by rw [permWeight_one]) (fun σ₁ σ₂ h1 h2 c ↦ ?_) ?_ ?_ ?_ σ
  · rw [permWeight_mul, h2, h1]
  · intro c; simp only [polyQ1_apply, permWeight_apply, permEdge_swap01,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · intro c; simp only [polyQ1_apply, permWeight_apply, permEdge_swap02,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · intro c; simp only [polyQ1_apply, permWeight_apply, permEdge_swap03,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `S₄`-invariance of `polyQ3`. -/
theorem polyQ3_permWeight (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) :
    polyQ3 (permWeight σ Φ) = polyQ3 Φ := by
  rw [polyQ3_eq_polyQ1_cos, polyQ3_eq_polyQ1_cos]
  exact polyQ1_permWeight σ (fun e ↦ Real.cos (Φ e))

/-- `S₄`-invariance of `polyQ2`. -/
theorem polyQ2_perm (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    polyQ2 (permWeight σ Φ) (permVec σ t) = polyQ2 Φ t := by
  revert Φ t
  refine perm_fin4_induction
    (fun τ ↦ ∀ Φ t, polyQ2 (permWeight τ Φ) (permVec τ t) = polyQ2 Φ t)
    (fun Φ t ↦ by rw [permWeight_one, permVec_one]) (fun σ₁ σ₂ h1 h2 Φ t ↦ ?_) ?_ ?_ ?_ σ
  · rw [permWeight_mul, permVec_mul, h2, h1]
  · intro Φ t
    simp only [polyQ2_apply, permWeight_apply, permVec_apply, permEdge_swap01]
    have hs : (Equiv.swap (0 : Fin 4) 1 0, Equiv.swap (0 : Fin 4) 1 1,
        Equiv.swap (0 : Fin 4) 1 2, Equiv.swap (0 : Fin 4) 1 3) = (1, 0, 2, 3) := by decide
    rcases Prod.mk.inj hs with ⟨e0, hrest⟩
    rcases Prod.mk.inj hrest with ⟨e1, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨e2, e3⟩
    rw [e0, e1, e2, e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · intro Φ t
    simp only [polyQ2_apply, permWeight_apply, permVec_apply, permEdge_swap02]
    have hs : (Equiv.swap (0 : Fin 4) 2 0, Equiv.swap (0 : Fin 4) 2 1,
        Equiv.swap (0 : Fin 4) 2 2, Equiv.swap (0 : Fin 4) 2 3) = (2, 1, 0, 3) := by decide
    rcases Prod.mk.inj hs with ⟨e0, hrest⟩
    rcases Prod.mk.inj hrest with ⟨e1, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨e2, e3⟩
    rw [e0, e1, e2, e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · intro Φ t
    simp only [polyQ2_apply, permWeight_apply, permVec_apply, permEdge_swap03]
    have hs : (Equiv.swap (0 : Fin 4) 3 0, Equiv.swap (0 : Fin 4) 3 1,
        Equiv.swap (0 : Fin 4) 3 2, Equiv.swap (0 : Fin 4) 3 3) = (3, 1, 2, 0) := by decide
    rcases Prod.mk.inj hs with ⟨e0, hrest⟩
    rcases Prod.mk.inj hrest with ⟨e1, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨e2, e3⟩
    rw [e0, e1, e2, e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `S₄`-equivariance of `coeffA`. -/
theorem coeffA_permWeight (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (ν : Fin 4) :
    coeffA (permWeight σ Φ) ν = coeffA Φ (σ ν) := by
  revert Φ ν
  refine perm_fin4_induction (fun τ ↦ ∀ Φ ν, coeffA (permWeight τ Φ) ν = coeffA Φ (τ ν))
    (fun Φ ν ↦ by rw [permWeight_one]; rfl) (fun σ₁ σ₂ h1 h2 Φ ν ↦ ?_) ?_ ?_ ?_ σ
  · rw [permWeight_mul, h2, h1, Equiv.Perm.coe_mul, Function.comp_apply]
  · intro Φ
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [coeffA_zero, coeffA_one, coeffA_two, coeffA_three, permWeight_apply,
        permEdge_swap01, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  · intro Φ
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [coeffA_zero, coeffA_one, coeffA_two, coeffA_three, permWeight_apply,
          permEdge_swap02, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
  · intro Φ
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [coeffA_zero, coeffA_one, coeffA_two, coeffA_three, permWeight_apply,
          permEdge_swap03, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring

/-- Evaluation of `coeffC Φ t ν` as `-polyQ2 Φ` at `Function.update t ν 0`. -/
theorem coeffC_eq_neg_polyQ2_update_zero (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    coeffC Φ t ν = -polyQ2 Φ (Function.update t ν 0) := by
  have hq := neg_polyQ2_eq_quadratic Φ (Function.update t ν 0) ν
  have hb : coeffB Φ (Function.update t ν 0) ν = coeffB Φ t ν :=
    coeffB_congr_of_ne Φ ν (fun ω hω ↦ Function.update_of_ne hω 0 t)
  have hc : coeffC Φ (Function.update t ν 0) ν = coeffC Φ t ν :=
    coeffC_congr_of_ne Φ ν (fun ω hω ↦ Function.update_of_ne hω 0 t)
  rw [Function.update_self, hb, hc] at hq
  linarith

/-- `S₄`-equivariance of `coeffC`. -/
theorem coeffC_perm (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    coeffC (permWeight σ Φ) (permVec σ t) ν = coeffC Φ t (σ ν) := by
  rw [coeffC_eq_neg_polyQ2_update_zero, coeffC_eq_neg_polyQ2_update_zero]
  have hupd : Function.update (permVec σ t) ν 0 = permVec σ (Function.update t (σ ν) 0) := by
    funext ω
    by_cases hω : ω = ν
    · subst hω; simp
    · simp [Function.update_of_ne hω, Function.update_of_ne (σ.injective.ne hω)]
  rw [hupd, polyQ2_perm]

/-- `S₄`-equivariance of `coeffB`. -/
theorem coeffB_perm (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    coeffB (permWeight σ Φ) (permVec σ t) ν = coeffB Φ t (σ ν) := by
  have hupd : Function.update (permVec σ t) ν 1 = permVec σ (Function.update t (σ ν) 1) := by
    funext ω
    by_cases hω : ω = ν
    · subst hω; simp
    · simp [Function.update_of_ne hω, Function.update_of_ne (σ.injective.ne hω)]
  have hq1 := neg_polyQ2_eq_quadratic (permWeight σ Φ) (Function.update (permVec σ t) ν 1) ν
  have hq2 := neg_polyQ2_eq_quadratic Φ (Function.update t (σ ν) 1) (σ ν)
  have hb1 := coeffB_congr_of_ne (permWeight σ Φ) ν
    (fun ω hω ↦ Function.update_of_ne hω 1 (permVec σ t))
  have hc1 := coeffC_congr_of_ne (permWeight σ Φ) ν
    (fun ω hω ↦ Function.update_of_ne hω 1 (permVec σ t))
  have hb2 := coeffB_congr_of_ne Φ (σ ν) (fun ω hω ↦ Function.update_of_ne hω 1 t)
  have hc2 := coeffC_congr_of_ne Φ (σ ν) (fun ω hω ↦ Function.update_of_ne hω 1 t)
  rw [Function.update_self, hb1, hc1, hupd, polyQ2_perm, coeffA_permWeight, coeffC_perm] at hq1
  rw [Function.update_self, hb2, hc2] at hq2
  linarith

/-- `S₄`-equivariance of `linearH`. -/
theorem linearH_perm (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    linearH (permWeight σ Φ) (permVec σ t) ν = linearH Φ t (σ ν) := by
  rw [linearH_eq_neg_half_deriv, linearH_eq_neg_half_deriv, coeffA_permWeight, coeffB_perm,
    permVec_apply]

/-- `S₄`-equivariance of `discrimDelta`. -/
theorem discrimDelta_perm (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) (t : Fin 4 → ℝ) (ν : Fin 4) :
    discrimDelta (permWeight σ Φ) (permVec σ t) ν = discrimDelta Φ t (σ ν) := by
  simp only [discrimDelta_apply, coeffB_perm, coeffA_permWeight, coeffC_perm]

private theorem permWeight_swap_mem_exceptional {σ : Equiv.Perm (Fin 4)}
    (hs : σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 3)
    {Ψ : Fin 6 → ℝ} (hΨ : Ψ ∈ exceptionalWeightSet) :
    permWeight σ Ψ ∈ exceptionalWeightSet := by
  rcases hs with rfl | rfl | rfl <;>
    rcases mem_exceptionalWeightSet_iff Ψ |>.mp hΨ with rfl | rfl | rfl
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inl (funext <| forall_fin6
      (by simp [permEdge_swap01]) (by simp [permEdge_swap01]) (by simp [permEdge_swap01])
      (by simp [permEdge_swap01]) (by simp [permEdge_swap01]) (by simp [permEdge_swap01])))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inr (Or.inr (funext <| forall_fin6
      (by simp [permEdge_swap01]) (by simp [permEdge_swap01]) (by simp [permEdge_swap01])
      (by simp [permEdge_swap01]) (by simp [permEdge_swap01]) (by simp [permEdge_swap01]))))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inr (Or.inl (funext <| forall_fin6
      (by simp [permEdge_swap01]) (by simp [permEdge_swap01]) (by simp [permEdge_swap01])
      (by simp [permEdge_swap01]) (by simp [permEdge_swap01]) (by simp [permEdge_swap01]))))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inr (Or.inr (funext <| forall_fin6
      (by simp [permEdge_swap02]) (by simp [permEdge_swap02]) (by simp [permEdge_swap02])
      (by simp [permEdge_swap02]) (by simp [permEdge_swap02]) (by simp [permEdge_swap02]))))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inr (Or.inl (funext <| forall_fin6
      (by simp [permEdge_swap02]) (by simp [permEdge_swap02]) (by simp [permEdge_swap02])
      (by simp [permEdge_swap02]) (by simp [permEdge_swap02]) (by simp [permEdge_swap02]))))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inl (funext <| forall_fin6
      (by simp [permEdge_swap02]) (by simp [permEdge_swap02]) (by simp [permEdge_swap02])
      (by simp [permEdge_swap02]) (by simp [permEdge_swap02]) (by simp [permEdge_swap02])))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inr (Or.inl (funext <| forall_fin6
      (by simp [permEdge_swap03]) (by simp [permEdge_swap03]) (by simp [permEdge_swap03])
      (by simp [permEdge_swap03]) (by simp [permEdge_swap03]) (by simp [permEdge_swap03]))))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inl (funext <| forall_fin6
      (by simp [permEdge_swap03]) (by simp [permEdge_swap03]) (by simp [permEdge_swap03])
      (by simp [permEdge_swap03]) (by simp [permEdge_swap03]) (by simp [permEdge_swap03])))
  · exact mem_exceptionalWeightSet_iff _ |>.mpr (Or.inr (Or.inr (funext <| forall_fin6
      (by simp [permEdge_swap03]) (by simp [permEdge_swap03]) (by simp [permEdge_swap03])
      (by simp [permEdge_swap03]) (by simp [permEdge_swap03]) (by simp [permEdge_swap03]))))

/-- `S₄`-invariance of `exceptionalWeightSet`. -/
theorem permWeight_mem_exceptionalWeightSet_iff (σ : Equiv.Perm (Fin 4)) (Φ : Fin 6 → ℝ) :
    permWeight σ Φ ∈ exceptionalWeightSet ↔ Φ ∈ exceptionalWeightSet := by
  suffices hforward : ∀ τ : Equiv.Perm (Fin 4), ∀ Ψ : Fin 6 → ℝ,
      Ψ ∈ exceptionalWeightSet → permWeight τ Ψ ∈ exceptionalWeightSet by
    refine ⟨fun h ↦ ?_, hforward σ Φ⟩
    have h' := hforward σ⁻¹ (permWeight σ Φ) h
    rwa [← permWeight_mul, mul_inv_cancel, permWeight_one] at h'
  intro τ
  refine perm_fin4_induction
    (fun ρ ↦ ∀ Ψ, Ψ ∈ exceptionalWeightSet → permWeight ρ Ψ ∈ exceptionalWeightSet)
    (fun Ψ hΨ ↦ by rwa [permWeight_one])
    (fun σ₁ σ₂ h1 h2 Ψ hΨ ↦ by rw [permWeight_mul]; exact h2 _ (h1 _ hΨ))
    (fun _ ↦ permWeight_swap_mem_exceptional (Or.inl rfl))
    (fun _ ↦ permWeight_swap_mem_exceptional (Or.inr (Or.inl rfl)))
    (fun _ ↦ permWeight_swap_mem_exceptional (Or.inr (Or.inr rfl))) τ

end Papers.arxiv_2309_02457
