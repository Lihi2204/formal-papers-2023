module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v3), https://arxiv.org/abs/2310.05351v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_05351.MarginBounds
public import Papers.arxiv_2310_05351.Setup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact

/-!
# Planar (`d = 2`) Softmax Codes, Tammes Codes, and Rattler Absence (`arXiv:2310.05351v3`)

Characterization of optimal configurations on the unit circle `S¹ ⊆ ℝ²` (`d = 2`, `2 ≤ K`,
`arXiv:2310.05351v3`, Theorems 3.3, 3.6, and 3.8):

1. **Regular `K`-gon configuration (`regularPolygonOB`)**: explicit one-vs-rest distance
   `2 * sin(π / K)^2` and one-vs-one distance `2 * sin(π / K)` at every vertex.
2. **Sharp planar upper bound (`rhoOneVsRest_circle_le`)**: every `W : OB 2 K` satisfies
   `rhoOneVsRest W ≤ 2 * sin(π / K)^2`.
3. **Classification, rattler absence, Tammes equivalence, and `K → ∞` equidistribution**:
   every Softmax Code in `OB 2 K` is a permutation of `regularPolygonOB K α`
   (`softmaxCode_circle_exists_perm`, `softmaxCode_circle_eq_regularPolygon`), has no rattlers
   (`no_softmaxRattler_of_d_eq_two`), satisfies `IsSoftmaxCode W ↔ IsTammesCode W`
   (`tammes_iff_softmax_of_d_eq_two`), and converges weak-star as `K → ∞` to the uniform
   surface measure on `S¹` (`softmaxCode_circle_weakStar_tendsto_uniformSphereMeasure`).

## Main declarations

* `Papers.arxiv_2310_05351.regularPolygonOB`,
  `Papers.arxiv_2310_05351.circle_chord_dist_eq_and_le`.
* `Papers.arxiv_2310_05351.oneVsRestDist_regularPolygonOB`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_regularPolygonOB`,
  `Papers.arxiv_2310_05351.oneVsOneDist_regularPolygonOB`,
  `Papers.arxiv_2310_05351.rhoOneVsOne_regularPolygonOB`.
* `Papers.arxiv_2310_05351.rhoOneVsRest_circle_le`,
  `Papers.arxiv_2310_05351.isSoftmaxCode_regularPolygonOB`,
  `Papers.arxiv_2310_05351.isTammesCode_regularPolygonOB`.
* `Papers.arxiv_2310_05351.softmaxCode_circle_exists_perm`,
  `Papers.arxiv_2310_05351.softmaxCode_circle_eq_regularPolygon`,
  `Papers.arxiv_2310_05351.no_softmaxRattler_of_d_eq_two`,
  `Papers.arxiv_2310_05351.tammes_iff_softmax_of_d_eq_two`,
  `Papers.arxiv_2310_05351.no_tammesRattler_of_d_eq_two`,
  `Papers.arxiv_2310_05351.softmaxCode_circle_weakStar_tendsto_uniformSphereMeasure`.

## Source correspondence

* Section 3.2 (, bullet 1): `regularPolygonOB`,
  `softmaxCode_circle_exists_perm`, `softmaxCode_circle_eq_regularPolygon`.
* Section 3.2 (rattler absence, `d = 2`): `no_softmaxRattler_of_d_eq_two`.
* Section 3.2 & Appendix C.7 (, `d = 2`):
  `tammes_iff_softmax_of_d_eq_two`, `no_tammesRattler_of_d_eq_two`.
* Appendix C.4 (, bullet 4, `d = 2`):
  `softmaxCode_circle_weakStar_tendsto_uniformSphereMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_05351

/-! ### 1. Canonical Configurations and Geometric Predicates -/

/-- Regular `K`-gon configuration on the unit circle `S¹ ⊆ ℝ²` rotated by angle `α`. -/
noncomputable def regularPolygonOB (K : ℕ) (α : ℝ) : OB 2 K :=
  fun k ↦ ⟨!₂[Real.cos (2 * Real.pi * k / K + α), Real.sin (2 * Real.pi * k / K + α)], by
    rw [mem_sphere_zero_iff_norm]; have hsq : ‖(!₂[Real.cos (2 * Real.pi * k / K + α),
        Real.sin (2 * Real.pi * k / K + α)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (!₂[Real.cos (2 * Real.pi * k / K + α),
      Real.sin (2 * Real.pi * k / K + α)] : EuclideanSpace ℝ (Fin 2))]⟩

/-- Definitional unfolding of `regularPolygonOB`. -/
theorem regularPolygonOB_def (K : ℕ) (α : ℝ) (k : Fin K) :
    (regularPolygonOB K α k : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * Real.pi * k / K + α), Real.sin (2 * Real.pi * k / K + α)] := rfl

/-- Underlying `EuclideanSpace ℝ (Fin 2)` vector of `regularPolygonOB K α k`. -/
@[simp, grind =]
theorem regularPolygonOB_coe (K : ℕ) (α : ℝ) (k : Fin K) :
    (regularPolygonOB K α k : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * Real.pi * k / K + α), Real.sin (2 * Real.pi * k / K + α)] := rfl

/-- First coordinate of `regularPolygonOB K α k`. -/
@[simp]
theorem regularPolygonOB_apply_zero (K : ℕ) (α : ℝ) (k : Fin K) :
    (regularPolygonOB K α k : EuclideanSpace ℝ (Fin 2)) 0 =
      Real.cos (2 * Real.pi * k / K + α) := rfl

/-- Second coordinate of `regularPolygonOB K α k`. -/
@[simp]
theorem regularPolygonOB_apply_one (K : ℕ) (α : ℝ) (k : Fin K) :
    (regularPolygonOB K α k : EuclideanSpace ℝ (Fin 2)) 1 =
      Real.sin (2 * Real.pi * k / K + α) := rfl

private abbrev obV {d K : ℕ} (W : OB d K) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (W k : EuclideanSpace ℝ (Fin d))
private lemma sum_erase_const {K : ℕ} (k : Fin K) (c : ℝ) :
    ∑ _j ∈ Finset.univ.erase k, c = ((K - 1 : ℕ) : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-! ### 2. Planar Case `d = 2` (`2 ≤ K`) — Circle Chord Identity & Regular Polygons -/
private lemma coe_sub_one_pos {K : ℕ} (hK : 2 ≤ K) : (0 : ℝ) < (K : ℝ) - 1 :=
  (by have h2K : (2 : ℝ) ≤ K := (by exact_mod_cast hK); linarith)
private lemma natCast_sub_one {K : ℕ} (hK : 1 ≤ K) : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 :=
  (by rw [Nat.cast_sub hK, Nat.cast_one])
private lemma inner_self_sub_le_norm {d K : ℕ} (W : OB d K) (k : Fin K)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪obV W k, obV W k - v⟫ ≤ ‖obV W k - v‖ :=
  (by simpa [ob_norm_eq_one W k, one_mul] using real_inner_le_norm (obV W k) (obV W k - v))
private lemma one_sub_cos_two_mul_sq (θ : ℝ) : 1 - Real.cos (2 * θ) = 2 * |Real.sin θ| ^ 2 :=
  (by have h1 := Real.cos_two_mul' θ; have h2 := Real.cos_sq_add_sin_sq θ; rw [sq_abs]; linarith)
private lemma erase_sum_eq_one {K : ℕ} (w : Fin K → ℝ) (k : Fin K)
    (hwk : w k = 0) (hw_sum : ∑ j : Fin K, w j = 1) : ∑ j ∈ Finset.univ.erase k, w j = 1 :=
  (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_add] at hw_sum; exact hw_sum)
private lemma convexComb_two_mem_otherWeightsHull {d K : ℕ} (W : OB d K)
    {k j₁ j₂ : Fin K} (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    w₁ • obV W j₁ + w₂ • obV W j₂ ∈ otherWeightsHull W k := by
  rw [otherWeightsHull_def]; refine convex_convexHull ℝ _ ?_ ?_ hw₁ hw₂ hw
  · exact subset_convexHull ℝ _ ⟨j₁, Finset.mem_erase.2 ⟨hj₁, Finset.mem_univ _⟩, rfl⟩
  · exact subset_convexHull ℝ _ ⟨j₂, Finset.mem_erase.2 ⟨hj₂, Finset.mem_univ _⟩, rfl⟩
private lemma cos_sub_eq (u v : ℝ) :
    Real.cos u - Real.cos v = -2 * Real.sin ((u + v) / 2) * Real.sin ((u - v) / 2) := (by
  have h := Real.cos_add ((u + v) / 2) ((u - v) / 2)
  have h' := Real.cos_sub ((u + v) / 2) ((u - v) / 2)
  rw [show (u + v) / 2 + (u - v) / 2 = u by ring] at h
  rw [show (u + v) / 2 - (u - v) / 2 = v by ring] at h'; linarith)
private lemma sin_sub_eq (u v : ℝ) :
    Real.sin u - Real.sin v = 2 * Real.cos ((u + v) / 2) * Real.sin ((u - v) / 2) := (by
  have h := Real.sin_add ((u + v) / 2) ((u - v) / 2)
  have h' := Real.sin_sub ((u + v) / 2) ((u - v) / 2)
  rw [show (u + v) / 2 + (u - v) / 2 = u by ring] at h
  rw [show (u + v) / 2 - (u - v) / 2 = v by ring] at h'; linarith)
private lemma cos_sub_cos_sub (a b : ℝ) :
    Real.cos a - Real.cos (a - b) = -2 * Real.sin (a - b / 2) * Real.sin (b / 2) := (by
  rw [cos_sub_eq, show (a + (a - b)) / 2 = a - b / 2 by ring,
    show (a - (a - b)) / 2 = b / 2 by ring])
private lemma cos_sub_cos_add (a b : ℝ) :
    Real.cos a - Real.cos (a + b) = 2 * Real.sin (a + b / 2) * Real.sin (b / 2) := (by
  rw [cos_sub_eq, show (a + (a + b)) / 2 = a + b / 2 by ring,
    show (a - (a + b)) / 2 = -(b / 2) by ring, Real.sin_neg]; ring)
private lemma sin_sub_sin_sub (a b : ℝ) :
    Real.sin a - Real.sin (a - b) = 2 * Real.cos (a - b / 2) * Real.sin (b / 2) := (by
  rw [sin_sub_eq, show (a + (a - b)) / 2 = a - b / 2 by ring,
    show (a - (a - b)) / 2 = b / 2 by ring])
private lemma sin_sub_sin_add (a b : ℝ) :
    Real.sin a - Real.sin (a + b) = -2 * Real.cos (a + b / 2) * Real.sin (b / 2) := (by
  rw [sin_sub_eq, show (a + (a + b)) / 2 = a + b / 2 by ring,
    show (a - (a + b)) / 2 = -(b / 2) by ring, Real.sin_neg]; ring)

/-- Exact trigonometric chord-distance identity and midpoint inequality on the unit circle `S¹`:
for `u₀ = (cos α, sin α)`, `uPrev = (cos (α - φ₁), sin (α - φ₁))`, and
`uNext = (cos (α + φ₂), sin (α + φ₂))` with `φ₁, φ₂ ∈ (0, 2π)`, the convex combination with weights
`wPrev = sin(φ₂/2) / (sin(φ₁/2) + sin(φ₂/2))` and
`wNext = sin(φ₁/2) / (sin(φ₁/2) + sin(φ₂/2))` has distance
`4 * s₁ * s₂ * sin((φ₁ + φ₂)/4) / (s₁ + s₂) ≤ 2 * sin((φ₁ + φ₂)/4)^2` to `u₀`, with equality if
and only if `φ₁ = φ₂`. -/
theorem circle_chord_dist_eq_and_le (α : ℝ) {φ₁ φ₂ : ℝ}
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (2 * Real.pi)) (hφ₂ : φ₂ ∈ Set.Ioo 0 (2 * Real.pi)) :
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos α, Real.sin α]
    let uPrev : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos (α - φ₁), Real.sin (α - φ₁)]
    let uNext : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos (α + φ₂), Real.sin (α + φ₂)]
    let s₁ : ℝ := Real.sin (φ₁ / 2); let s₂ : ℝ := Real.sin (φ₂ / 2)
    let wPrev : ℝ := s₂ / (s₁ + s₂); let wNext : ℝ := s₁ / (s₁ + s₂)
    (0 < s₁ ∧ 0 < s₂) ∧ (0 ≤ wPrev ∧ 0 ≤ wNext ∧ wPrev + wNext = 1) ∧
    ‖u₀ - (wPrev • uPrev + wNext • uNext)‖ = 4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) ∧
    4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) ≤ 2 * Real.sin ((φ₁ + φ₂) / 4) ^ 2 ∧
    (4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) =
      2 * Real.sin ((φ₁ + φ₂) / 4) ^ 2 ↔ φ₁ = φ₂) := by
  intro u₀ uPrev uNext s₁ s₂ wPrev wNext
  have hs₁ : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ₁.1]) (by linarith [hφ₁.2])
  have hs₂ : 0 < s₂ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ₂.1]) (by linarith [hφ₂.2])
  have hs_pos : 0 < s₁ + s₂ := (by linarith)
  let x : ℝ := (φ₁ + φ₂) / 4; let y : ℝ := (φ₁ - φ₂) / 4; let γ : ℝ := α + (φ₂ - φ₁) / 4
  have hx_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [x]; linarith [hφ₁.1, hφ₂.1]) (by dsimp [x]; linarith [hφ₁.2, hφ₂.2])
  let R : ℝ := 4 * s₁ * s₂ * Real.sin x / (s₁ + s₂)
  have hcoord0 : (u₀ - (wPrev • uPrev + wNext • uNext)) 0 = R * Real.cos γ := by
    rw [show (u₀ - (wPrev • uPrev + wNext • uNext)) 0 =
      wPrev * (Real.cos α - Real.cos (α - φ₁)) + wNext * (Real.cos α - Real.cos (α + φ₂)) by
      simp [u₀, uPrev, uNext, wPrev, wNext]; field_simp [hs_pos.ne']; ring,
      cos_sub_cos_sub α φ₁, cos_sub_cos_add α φ₂,
      show wPrev * (-2 * Real.sin (α - φ₁ / 2) * s₁) +
        wNext * (2 * Real.sin (α + φ₂ / 2) * s₂) = (2 * s₁ * s₂ / (s₁ + s₂)) *
        (Real.sin (α + φ₂ / 2) - Real.sin (α - φ₁ / 2)) by dsimp [wPrev, wNext, s₁, s₂]; ring,
      sin_sub_eq (α + φ₂ / 2) (α - φ₁ / 2),
      show (α + φ₂ / 2 + (α - φ₁ / 2)) / 2 = γ by dsimp [γ]; ring,
      show (α + φ₂ / 2 - (α - φ₁ / 2)) / 2 = x by dsimp [x]; ring]
    dsimp [R]; ring
  have hcoord1 : (u₀ - (wPrev • uPrev + wNext • uNext)) 1 = R * Real.sin γ := by
    rw [show (u₀ - (wPrev • uPrev + wNext • uNext)) 1 =
      wPrev * (Real.sin α - Real.sin (α - φ₁)) + wNext * (Real.sin α - Real.sin (α + φ₂)) by
      simp [u₀, uPrev, uNext, wPrev, wNext]; field_simp [hs_pos.ne']; ring,
      sin_sub_sin_sub α φ₁, sin_sub_sin_add α φ₂,
      show wPrev * (2 * Real.cos (α - φ₁ / 2) * s₁) +
        wNext * (-2 * Real.cos (α + φ₂ / 2) * s₂) = (2 * s₁ * s₂ / (s₁ + s₂)) *
        (Real.cos (α - φ₁ / 2) - Real.cos (α + φ₂ / 2)) by dsimp [wPrev, wNext, s₁, s₂]; ring,
      cos_sub_eq (α - φ₁ / 2) (α + φ₂ / 2),
      show (α - φ₁ / 2 + (α + φ₂ / 2)) / 2 = γ by dsimp [γ]; ring,
      show (α - φ₁ / 2 - (α + φ₂ / 2)) / 2 = -x by dsimp [x]; ring, Real.sin_neg]
    dsimp [R]; ring
  have hnorm : ‖u₀ - (wPrev • uPrev + wNext • uNext)‖ = R :=
    (sq_eq_sq₀ (norm_nonneg _) (by dsimp [R]; positivity)).1 (by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        hcoord0, hcoord1]; linear_combination R ^ 2 * Real.cos_sq_add_sin_sq γ)
  have hsum_sin : s₁ + s₂ = 2 * Real.sin x * Real.cos y := (by
    dsimp [s₁, s₂]; rw [show φ₁ / 2 = x + y by dsimp [x, y]; ring,
      show φ₂ / 2 = x - y by dsimp [x, y]; ring, Real.sin_add, Real.sin_sub]; ring)
  have hstep1 : R ≤ (s₁ + s₂) * Real.sin x := by
    have hdiff : (s₁ + s₂) * Real.sin x - R = Real.sin x * (s₁ - s₂) ^ 2 / (s₁ + s₂) :=
      (by dsimp [R]; field_simp [hs_pos.ne']; ring)
    linarith [(by positivity : 0 ≤ Real.sin x * (s₁ - s₂) ^ 2 / (s₁ + s₂))]
  have hstep2 : (s₁ + s₂) * Real.sin x ≤ 2 * Real.sin x ^ 2 := (by
    rw [hsum_sin]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.sin x ^ 2)
      (sub_nonneg.2 (Real.cos_le_one y))])
  have heq_iff : R = 2 * Real.sin x ^ 2 ↔ φ₁ = φ₂ := ⟨fun heq ↦ by
    have hcos_eq : Real.cos y = 1 := mul_left_cancel₀ (by positivity : 2 * Real.sin x ^ 2 ≠ 0)
      (by linear_combination (by rw [← hsum_sin]; linarith :
        2 * Real.sin x * Real.cos y * Real.sin x = 2 * Real.sin x ^ 2))
    have hy0 : y = 0 := by_contra fun hy_ne ↦ by
      have hy_pi : |y| < Real.pi / 2 := abs_lt.2
        ⟨by dsimp [y]; linarith [hφ₁.1, hφ₂.2], by dsimp [y]; linarith [hφ₁.2, hφ₂.1]⟩
      have hlt_cos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨abs_nonneg y, by linarith [Real.pi_pos]⟩ (abs_pos.2 hy_ne)
      rw [Real.cos_zero, Real.cos_abs, hcos_eq] at hlt_cos; exact lt_irrefl 1 hlt_cos
    dsimp [y] at hy0; linarith, by
    rintro rfl; have hpi : (φ₁ + φ₁) / 4 = φ₁ / 2 := (by ring)
    dsimp [R, s₁, s₂, x]; rw [hpi]; field_simp [hs₁.ne']; ring⟩
  exact ⟨⟨hs₁, hs₂⟩, ⟨div_nonneg hs₂.le hs_pos.le, div_nonneg hs₁.le hs_pos.le,
    by dsimp [wPrev, wNext]; rw [← add_div, add_comm s₂ s₁, div_self hs_pos.ne']⟩,
    hnorm, hstep1.trans hstep2, heq_iff⟩
private lemma sin_pi_div_nonneg {K : ℕ} (hK : 2 ≤ K) : 0 ≤ Real.sin (Real.pi / K) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (Nat.cast_nonneg K))
    (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ K)))
private lemma sin_pi_div_le_sin_mul_div {K m : ℕ} (hK : 2 ≤ K) (hm1 : 1 ≤ m) (hmK : m ≤ K - 1) :
    Real.sin (Real.pi / K) ≤ Real.sin (Real.pi * m / K) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hm1' : (1 : ℝ) ≤ m := (by exact_mod_cast hm1)
  have hmK' : (m : ℝ) ≤ (K : ℝ) - 1 := (by rw [← natCast_sub_one (by omega)]; exact_mod_cast hmK)
  have hpiK_half : Real.pi / K ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hK)
  have hpiK_lo : -(Real.pi / 2) ≤ Real.pi / K :=
    (by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le hK_pos.le])
  have hlo : Real.pi / K ≤ Real.pi * m / K :=
    (by rw [div_le_div_iff_of_pos_right hK_pos]; nlinarith [Real.pi_pos])
  have hhi : Real.pi * m / K ≤ Real.pi - Real.pi / K := (by
    rw [show Real.pi - Real.pi / K = Real.pi * (K - 1) / K by field_simp [hK_pos.ne'],
      div_le_div_iff_of_pos_right hK_pos]; exact mul_le_mul_of_nonneg_left hmK' Real.pi_pos.le)
  rcases le_or_gt (Real.pi * m / K) (Real.pi / 2) with hle2 | hgt2
  · exact Real.strictMonoOn_sin.monotoneOn ⟨hpiK_lo, hpiK_half⟩ ⟨by linarith, hle2⟩ hlo
  · simpa [Real.sin_pi_sub] using Real.strictMonoOn_sin.monotoneOn ⟨hpiK_lo, hpiK_half⟩
      ⟨by linarith, by linarith⟩ (by linarith : Real.pi / K ≤ Real.pi - Real.pi * m / K)
private lemma sin_abs_sub_ge {K : ℕ} (hK : 2 ≤ K) {j k : Fin K} (hjk : j ≠ k) :
    Real.sin (Real.pi / K) ≤ |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / K)| := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ((j : ℤ) - (k : ℤ)).natAbs := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Int.natAbs_pos.2
    (sub_ne_zero.2 fun h ↦ hjk (Fin.ext (Int.ofNat.inj h)))
  have hmK : m ≤ K - 1 := by
    have hjK : (j : ℤ) < K := Int.ofNat_lt.2 j.isLt
    have hkK : (k : ℤ) < K := Int.ofNat_lt.2 k.isLt; omega
  have habs_eq : |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / K)| = |Real.sin (Real.pi * m / K)| := by
    rcases Int.natAbs_eq ((j : ℤ) - (k : ℤ)) with hpos | hneg
    · rw [show ((j : ℝ) - (k : ℝ)) = (m : ℝ) from by exact_mod_cast (hm ▸ hpos)]
    · rw [show ((j : ℝ) - (k : ℝ)) = -(m : ℝ) from by exact_mod_cast (hm ▸ hneg),
        mul_neg, neg_div, Real.sin_neg, abs_neg]
  rw [habs_eq]; exact (sin_pi_div_le_sin_mul_div hK hm1 hmK).trans (le_abs_self _)
private lemma two_pi_div_le_of_sin_le {K : ℕ} (hK : 2 ≤ K) {x : ℝ} (_hx0 : 0 ≤ x)
    (_hxpi : x ≤ Real.pi) (hsin : Real.sin (Real.pi / K) ≤ Real.sin (x / 2)) :
    2 * Real.pi / K ≤ x := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hpiK_half : Real.pi / K ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hK)
  by_contra hlt; push Not at hlt; have hlt2 : x / 2 < Real.pi / K :=
    (by rw [div_lt_div_iff₀ (by norm_num) hK_pos]; rw [lt_div_iff₀ hK_pos] at hlt; linarith)
  linarith [Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], hpiK_half⟩ hlt2]
private lemma inf'_eq_const_of_forall {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x = c) : s.inf' hs f = c :=
  le_antisymm (by obtain ⟨x₀, hx₀⟩ := hs; exact (Finset.inf'_le f hx₀).trans_eq (h x₀ hx₀))
    (Finset.le_inf' hs _ fun x hx ↦ (h x hx).ge)
private lemma sub_sum_otherWeights_eq {d K : ℕ} (W : OB d K) (k : Fin K)
    (w : Fin K → ℝ) (hwk : w k = 0) (hw_sum : ∑ j : Fin K, w j = 1) :
    obV W k - ∑ j : Fin K, w j • obV W j =
      ∑ j ∈ Finset.univ.erase k, w j • (obV W k - obV W j) := by
  have hvec : ∑ j : Fin K, w j • obV W j = ∑ j ∈ Finset.univ.erase k, w j • obV W j :=
    (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_smul, zero_add])
  have hwk_eq : obV W k = ∑ j ∈ Finset.univ.erase k, w j • obV W k :=
    (by rw [← Finset.sum_smul, erase_sum_eq_one w k hwk hw_sum, one_smul])
  rw [hvec]; conv_lhs => lhs; rw [hwk_eq]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
private lemma otherWeightsHull_perm {d K : ℕ} {W₁ W₂ : OB d K} (σ : Fin K ≃ Fin K)
    (hperm : ∀ i, W₁ (σ i) = W₂ i) (i : Fin K) :
    otherWeightsHull W₁ (σ i) = otherWeightsHull W₂ i := by
  simp only [otherWeightsHull_def]; congr 1; ext z
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨σ.symm j, fun hij ↦ hj (σ.symm.injective (by simpa using hij)),
      by rw [← h, ← hperm (σ.symm j), σ.apply_symm_apply]⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨σ m, σ.injective.ne hm, (hperm m).symm ▸ h⟩⟩
private lemma oneVsOneDist_perm {d K : ℕ} {W₁ W₂ : OB d K} (σ : Fin K ≃ Fin K)
    (hperm : ∀ i, W₁ (σ i) = W₂ i) (i : Fin K) :
    oneVsOneDist W₁ (σ i) = oneVsOneDist W₂ i := by
  rw [oneVsOneDist_def, oneVsOneDist_def, hperm i]; congr 1; ext r
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨σ.symm j, fun hij ↦ hj (σ.symm.injective (by simpa using hij)),
      by rw [← hperm (σ.symm j), σ.apply_symm_apply, h]⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨σ m, σ.injective.ne hm, (hperm m).symm ▸ h⟩⟩
private lemma rhoOneVsRest_perm {d K : ℕ} (hK : 2 ≤ K) {W₁ W₂ : OB d K} (σ : Fin K ≃ Fin K)
    (hperm : ∀ i, W₁ (σ i) = W₂ i) : rhoOneVsRest W₁ = rhoOneVsRest W₂ := by
  have hdist : ∀ i, oneVsRestDist W₁ (σ i) = oneVsRestDist W₂ i := fun i ↦
    (by rw [oneVsRestDist_def, oneVsRestDist_def, hperm i, otherWeightsHull_perm σ hperm i])
  refine le_antisymm ?_ ?_
  · rw [le_rhoOneVsRest_iff hK]; intro i; rw [← hdist i]; exact rhoOneVsRest_le W₁ (σ i)
  · rw [le_rhoOneVsRest_iff hK]; intro k
    have hk := hdist (σ.symm k); rw [σ.apply_symm_apply] at hk
    rw [hk]; exact rhoOneVsRest_le W₂ (σ.symm k)
private lemma rhoOneVsOne_perm {d K : ℕ} (hK : 2 ≤ K) {W₁ W₂ : OB d K} (σ : Fin K ≃ Fin K)
    (hperm : ∀ i, W₁ (σ i) = W₂ i) : rhoOneVsOne W₁ = rhoOneVsOne W₂ := by
  refine le_antisymm ?_ ?_
  · rw [le_rhoOneVsOne_iff hK]; intro i m him
    rw [← hperm i, ← hperm m]; exact rhoOneVsOne_le hK W₁ (σ.injective.ne him)
  · rw [le_rhoOneVsOne_iff hK]; intro k j hkj
    have hk := hperm (σ.symm k); have hj := hperm (σ.symm j); rw [σ.apply_symm_apply] at hk hj
    rw [hk, hj]; exact rhoOneVsOne_le hK W₂ (σ.symm.injective.ne hkj)
private noncomputable def prevIdx {K : ℕ} (_hK : 2 ≤ K) (i : Fin K) : Fin K :=
  ⟨(i.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩
private noncomputable def nextIdx {K : ℕ} (_hK : 2 ≤ K) (i : Fin K) : Fin K :=
  ⟨(i.1 + 1) % K, Nat.mod_lt _ (by omega)⟩
private lemma prevIdx_val_of_ne_zero {K : ℕ} (hK : 2 ≤ K) {i : Fin K} (hi0 : i.1 ≠ 0) :
    (prevIdx hK i).1 = i.1 - 1 := by
  dsimp [prevIdx]; rw [show i.1 + K - 1 = (i.1 - 1) + K by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)
private lemma prevIdx_ne {K : ℕ} (hK : 2 ≤ K) (i : Fin K) : prevIdx hK i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rcases eq_or_ne i.1 0 with hi0 | hi0
  · dsimp [prevIdx] at hv; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [prevIdx_val_of_ne_zero hK hi0] at hv; omega
private lemma nextIdx_ne {K : ℕ} (hK : 2 ≤ K) (i : Fin K) : nextIdx hK i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
  rcases Nat.lt_or_ge (i.1 + 1) K with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = K by omega, Nat.mod_self] at hv; omega
private lemma nextIdx_prevIdx {K : ℕ} (hK : 2 ≤ K) (i : Fin K) : nextIdx hK (prevIdx hK i) = i := by
  ext; rcases eq_or_ne i.1 0 with hi0 | hi0
  · dsimp [prevIdx, nextIdx]
    rw [hi0, zero_add, show (K - 1) % K = K - 1 from Nat.mod_eq_of_lt (by omega),
      Nat.sub_add_cancel (by omega), Nat.mod_self]
  · change ((prevIdx hK i).1 + 1) % K = i.1
    rw [prevIdx_val_of_ne_zero hK hi0, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]
private lemma prevIdx_nextIdx {K : ℕ} (hK : 2 ≤ K) (i : Fin K) : prevIdx hK (nextIdx hK i) = i := by
  ext; dsimp [prevIdx, nextIdx]; rcases Nat.lt_or_ge (i.1 + 1) K with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + K - 1 = i.1 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.1 + 1 = K by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
private lemma prevIdx_coe_real {K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    (prevIdx hK k : ℝ) = if k.1 = 0 then (K : ℝ) - 1 else (k : ℝ) - 1 := by
  split_ifs with hk0
  · have h1 : (prevIdx hK k).1 = K - 1 :=
      (by dsimp [prevIdx]; rw [hk0, zero_add]; exact Nat.mod_eq_of_lt (by omega))
    rw [h1, natCast_sub_one (by omega)]
  · rw [prevIdx_val_of_ne_zero hK hk0, natCast_sub_one (by omega)]
private lemma nextIdx_coe_real {K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    (nextIdx hK k : ℝ) = if k.1 + 1 < K then (k : ℝ) + 1 else 0 := by
  split_ifs with hlt
  · rw [show (nextIdx hK k).1 = k.1 + 1 from Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
  · have h1 : (nextIdx hK k).1 = 0 :=
      (by dsimp [nextIdx]; rw [show k.1 + 1 = K by omega, Nat.mod_self])
    simp [h1]
private lemma inner_regularPolygonOB {K : ℕ} (α : ℝ) (k j : Fin K) :
    ⟪obV (regularPolygonOB K α) k, obV (regularPolygonOB K α) j⟫ =
      Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / K) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [regularPolygonOB_apply_zero, regularPolygonOB_apply_one,
    RCLike.inner_apply, conj_trivial]
  rw [show 2 * Real.pi * ((j : ℝ) - (k : ℝ)) / K =
    (2 * Real.pi * j / K + α) - (2 * Real.pi * k / K + α) by ring, Real.cos_sub]
private lemma norm_sub_regularPolygonOB {K : ℕ} (α : ℝ) (k j : Fin K) :
    ‖obV (regularPolygonOB K α) k - obV (regularPolygonOB K α) j‖ =
      2 * |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / K)| :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by
    rw [norm_sub_sq_real, ob_norm_eq_one, ob_norm_eq_one, inner_regularPolygonOB α k j, mul_pow]
    have hcos_eq := one_sub_cos_two_mul_sq (Real.pi * ((j : ℝ) - (k : ℝ)) / K)
    rw [show 2 * (Real.pi * ((j : ℝ) - (k : ℝ)) / K) =
      2 * Real.pi * ((j : ℝ) - (k : ℝ)) / K by ring] at hcos_eq
    linarith)

/-- Exact one-vs-rest distance `2 * sin(π / K)^2` at every vertex of the regular `K`-gon
(`2 ≤ K`). -/
theorem oneVsRestDist_regularPolygonOB {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (k : Fin K) :
    oneVsRestDist (regularPolygonOB K α) k = 2 * Real.sin (Real.pi / K) ^ 2 := by
  let W := regularPolygonOB K α; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hupper : oneVsRestDist W k ≤ 2 * Real.sin (Real.pi / K) ^ 2 := by
    let kPrev := prevIdx hK k; let kNext := nextIdx hK k
    let β : ℝ := 2 * Real.pi * k / K + α; let φ : ℝ := 2 * Real.pi / K
    have hφ_mem : φ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨div_pos (by positivity) hK_pos,
      div_lt_self (by positivity) (by exact_mod_cast (by omega : 1 < K))⟩
    have huPrev_eq : obV W kPrev = !₂[Real.cos (β - φ), Real.sin (β - φ)] := by
      rw [obV, regularPolygonOB_coe, prevIdx_coe_real hK k]; split_ifs with hk0
      · rw [show 2 * Real.pi * ((K : ℝ) - 1) / K + α = (β - φ) + 2 * Real.pi by
          dsimp [β, φ]; rw [show (k : ℝ) = 0 by simp [hk0]]; field_simp [hK_pos.ne']; ring,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
      · rw [show 2 * Real.pi * ((k : ℝ) - 1) / K + α = β - φ by
          dsimp [β, φ]; field_simp [hK_pos.ne']; ring]
    have huNext_eq : obV W kNext = !₂[Real.cos (β + φ), Real.sin (β + φ)] := by
      rw [obV, regularPolygonOB_coe, nextIdx_coe_real hK k]; split_ifs with hlt
      · rw [show 2 * Real.pi * ((k : ℝ) + 1) / K + α = β + φ by
          dsimp [β, φ]; field_simp [hK_pos.ne']; ring]
      · have hk_val : (k : ℝ) = (K : ℝ) - 1 :=
          (by rw [show k.1 = K - 1 by omega, natCast_sub_one (by omega)])
        rw [show 2 * Real.pi * (0 : ℝ) / K + α = (β + φ) - 2 * Real.pi by
          dsimp [β, φ]; rw [hk_val]; field_simp [hK_pos.ne']; ring,
          Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    obtain ⟨_, ⟨hwP, hwN, hw_sum⟩, hnorm, hle, _⟩ := circle_chord_dist_eq_and_le β hφ_mem hφ_mem
    let s := Real.sin (φ / 2)
    have hy_mem := convexComb_two_mem_otherWeightsHull W (prevIdx_ne hK k) (nextIdx_ne hK k)
      hwP hwN hw_sum
    have hnorm_le : ‖obV W k - ((s / (s + s)) • obV W kPrev +
        (s / (s + s)) • obV W kNext)‖ ≤ 2 * Real.sin (Real.pi / K) ^ 2 := by
      change ‖(!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) -
        ((s / (s + s)) • obV W kPrev + (s / (s + s)) • obV W kNext)‖ ≤ _
      have hpi : Real.pi / K = (φ + φ) / 4 := (by dsimp [φ]; ring)
      rw [huPrev_eq, huNext_eq, hnorm, hpi]; exact hle
    exact (oneVsRestDist_le_norm_sub hy_mem).trans hnorm_le
  have hlower : 2 * Real.sin (Real.pi / K) ^ 2 ≤ oneVsRestDist W k := by
    rw [le_oneVsRestDist_iff hK]; intro y hy
    obtain ⟨w, hw_nn, hwk, hw_sum, rfl⟩ := (mem_otherWeightsHull_iff W k).1 hy
    have hpair : ∀ j : Fin K, j ≠ k → 2 * Real.sin (Real.pi / K) ^ 2 ≤
        ⟪obV W k, obV W k - obV W j⟫ := fun j hjk ↦ by
      have hcos_eq := one_sub_cos_two_mul_sq (Real.pi * ((j : ℝ) - (k : ℝ)) / K)
      rw [show 2 * (Real.pi * ((j : ℝ) - (k : ℝ)) / K) =
        2 * Real.pi * ((j : ℝ) - (k : ℝ)) / K by ring] at hcos_eq
      have hsq_le := pow_le_pow_left₀ (sin_pi_div_nonneg hK) (sin_abs_sub_ge hK hjk) 2
      rw [inner_sub_right, ob_inner_self_eq_one W k, inner_regularPolygonOB α k j, hcos_eq]
      linarith
    have hinner_ge : 2 * Real.sin (Real.pi / K) ^ 2 ≤
        ⟪obV W k, obV W k - ∑ j : Fin K, w j • obV W j⟫ := by
      rw [sub_sum_otherWeights_eq W k w hwk hw_sum, inner_sum]
      calc 2 * Real.sin (Real.pi / K) ^ 2 =
            ∑ j ∈ Finset.univ.erase k, w j * (2 * Real.sin (Real.pi / K) ^ 2) := by
              rw [← Finset.sum_mul, erase_sum_eq_one w k hwk hw_sum, one_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase k, ⟪obV W k, w j • (obV W k - obV W j)⟫ :=
              Finset.sum_le_sum fun j hj ↦ by
                rw [real_inner_smul_right]
                exact mul_le_mul_of_nonneg_left (hpair j (Finset.mem_erase.1 hj).1) (hw_nn j)
    exact hinner_ge.trans (inner_self_sub_le_norm W k _)
  exact le_antisymm hupper hlower

/-- Global one-vs-rest margin of the regular `K`-gon (`2 ≤ K`) equals `2 * sin(π / K)^2`. -/
theorem rhoOneVsRest_regularPolygonOB {K : ℕ} (hK : 2 ≤ K) (α : ℝ) :
    rhoOneVsRest (regularPolygonOB K α) = 2 * Real.sin (Real.pi / K) ^ 2 := by
  rw [rhoOneVsRest_eq_inf' hK]
  exact inf'_eq_const_of_forall ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦
    oneVsRestDist_regularPolygonOB hK α k

/-- Per-vertex one-vs-one distance of the regular `K`-gon (`2 ≤ K`) equals `2 * sin(π / K)`. -/
theorem oneVsOneDist_regularPolygonOB {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (k : Fin K) :
    oneVsOneDist (regularPolygonOB K α) k = 2 * Real.sin (Real.pi / K) := by
  let W := regularPolygonOB K α; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  rw [oneVsOneDist_eq_inf' hK]
  refine le_antisymm ?_ (Finset.le_inf' (erase_fin_nonempty hK k) _ fun j hj ↦ by
    rw [norm_sub_regularPolygonOB α k j]; linarith [sin_abs_sub_ge hK (Finset.mem_erase.1 hj).1])
  let kNext := nextIdx hK k; have hle := Finset.inf'_le (f := fun j ↦ ‖obV W k - obV W j‖)
    (Finset.mem_erase.2 ⟨nextIdx_ne hK k, Finset.mem_univ kNext⟩)
  rw [norm_sub_regularPolygonOB α k kNext, nextIdx_coe_real hK k] at hle
  have habs : |Real.sin (Real.pi * ((if k.1 + 1 < K then (k : ℝ) + 1 else 0) - k) / K)| =
      Real.sin (Real.pi / K) := by
    split_ifs with hlt
    · rw [show Real.pi * ((k : ℝ) + 1 - k) / K = Real.pi / K by ring,
        abs_of_nonneg (sin_pi_div_nonneg hK)]
    · have hk_val : (k : ℝ) = (K : ℝ) - 1 :=
        (by rw [show k.1 = K - 1 by omega, natCast_sub_one (by omega)])
      rw [hk_val, show Real.pi * ((0 : ℝ) - (K - 1)) / K = -(Real.pi - Real.pi / K) by
        field_simp [hK_pos.ne']; ring, Real.sin_neg, Real.sin_pi_sub, abs_neg,
        abs_of_nonneg (sin_pi_div_nonneg hK)]
  linarith

/-- Global one-vs-one margin of the regular `K`-gon (`2 ≤ K`) equals `2 * sin(π / K)`. -/
theorem rhoOneVsOne_regularPolygonOB {K : ℕ} (hK : 2 ≤ K) (α : ℝ) :
    rhoOneVsOne (regularPolygonOB K α) = 2 * Real.sin (Real.pi / K) := by
  rw [rhoOneVsOne_eq_inf' hK]
  exact inf'_eq_const_of_forall ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦
    oneVsOneDist_regularPolygonOB hK α k
private lemma norm_sub_circle_eq_two_sin (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2π : δ ≤ 2 * Real.pi)
    (hcos : Real.cos (circleAngle v - circleAngle u) = Real.cos δ) :
    ‖(u : EuclideanSpace ℝ (Fin 2)) - (v : EuclideanSpace ℝ (Fin 2))‖ = 2 * Real.sin (δ / 2) :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))).1 (by
    have hu := cos_sin_circleAngle u; have hv := cos_sin_circleAngle v
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, ← hu.1, ← hu.2, ← hv.1, ← hv.2]
    have hid : (Real.cos (circleAngle u) - Real.cos (circleAngle v)) ^ 2 +
        (Real.sin (circleAngle u) - Real.sin (circleAngle v)) ^ 2 =
        2 - 2 * Real.cos (circleAngle v - circleAngle u) := (by
      rw [Real.cos_sub]; linear_combination Real.cos_sq_add_sin_sq (circleAngle u) +
        Real.cos_sq_add_sin_sq (circleAngle v))
    have h2mul := one_sub_cos_two_mul_sq (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring, sq_abs] at h2mul; rw [hid, hcos]; linarith)
private structure CircleSortedOrder (K : ℕ) (W : OB 2 K) where
  perm : Fin K ≃ Fin K
  ang : Fin K → ℝ
  ang_eq : ∀ i, ang i = circleAngle (W (perm i))
  ang_nonneg : ∀ i, 0 ≤ ang i
  ang_lt_two_pi : ∀ i, ang i < 2 * Real.pi
  gap : Fin K → ℝ
  gap_eq : ∀ i : Fin K, gap i =
    if h : i.1 + 1 < K then ang ⟨i.1 + 1, h⟩ - ang i else ang ⟨0, by omega⟩ + 2 * Real.pi - ang i
  gap_pos : ∀ i, 0 < gap i
  gap_lt_two_pi : ∀ i, gap i < 2 * Real.pi
  gap_sum : ∑ i : Fin K, gap i = 2 * Real.pi
private noncomputable def mkCircleSortedOrder {K : ℕ} (hK : 2 ≤ K) (W : OB 2 K)
    (hinj : Function.Injective W) : CircleSortedOrder K W := by
  classical
  let φ : Fin K → ℝ := fun k ↦ circleAngle (W k)
  have hφ_inj : Function.Injective φ := fun k j hkj ↦ hinj (by
    dsimp only [φ] at hkj; ext i; fin_cases i
    · change obV W k 0 = obV W j 0
      rw [← (cos_sin_circleAngle (W k)).1, ← (cos_sin_circleAngle (W j)).1, hkj]
    · change obV W k 1 = obV W j 1
      rw [← (cos_sin_circleAngle (W k)).2, ← (cos_sin_circleAngle (W j)).2, hkj])
  let S : Finset ℝ := Finset.univ.image φ; have hS_card : S.card = K :=
    (by rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_univ, Fintype.card_fin])
  let e : Fin K ↪o ℝ := S.orderEmbOfFin hS_card
  have hex_perm : ∀ i : Fin K, ∃ k : Fin K, φ k = e i := fun i ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem S hS_card i)
    exact ⟨k, hk⟩
  choose permFun hpermFun using hex_perm
  let perm : Fin K ≃ Fin K := Equiv.ofBijective permFun
    ((Fintype.bijective_iff_injective_and_card permFun).2
      ⟨fun a b h ↦ e.strictMono.injective (by rw [← hpermFun a, ← hpermFun b, h]), rfl⟩)
  have hang_eq : ∀ i, e i = φ (perm i) := fun i ↦ (hpermFun i).symm
  let ang : Fin K → ℝ := fun i ↦ e i; have hang_nonneg : ∀ i, 0 ≤ ang i := fun i ↦
    (by change 0 ≤ e i; rw [hang_eq i]; exact (circleAngle_bounds _).1)
  have hang_lt : ∀ i, ang i < 2 * Real.pi := fun i ↦
    (by change e i < 2 * Real.pi; rw [hang_eq i]; exact (circleAngle_bounds _).2)
  let gap : Fin K → ℝ := fun i ↦
    if h : i.1 + 1 < K then ang ⟨i.1 + 1, h⟩ - ang i else ang ⟨0, by omega⟩ + 2 * Real.pi - ang i
  have hgap_pos : ∀ i, 0 < gap i := fun i ↦ by
    dsimp only [gap]; split_ifs with h
    · exact sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i.1)))
    · linarith [hang_lt i, hang_nonneg ⟨0, by omega⟩]
  have hgap_lt : ∀ i, gap i < 2 * Real.pi := fun i ↦ by
    dsimp only [gap]; split_ifs with h
    · linarith [hang_lt ⟨i.1 + 1, h⟩, hang_nonneg i]
    · linarith [e.strictMono (Fin.mk_lt_mk.2 (by omega) : (⟨0, by omega⟩ : Fin K) < i)]
  have hgap_sum : ∑ i : Fin K, gap i = 2 * Real.pi := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have h1 : ∑ i : Fin (m + 1), gap i = (∑ i : Fin (m + 1),
          if h : i.1 + 1 < m + 1 then ang ⟨i.1 + 1, h⟩ else ang ⟨0, by omega⟩ + 2 * Real.pi) -
          ∑ i : Fin (m + 1), ang i :=
      (by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [gap]; split_ifs <;> ring)
    have hA : (∑ i : Fin (m + 1),
        if h : i.1 + 1 < m + 1 then ang ⟨i.1 + 1, h⟩ else ang ⟨0, by omega⟩ + 2 * Real.pi) =
        (∑ j : Fin m, ang j.succ) + (ang 0 + 2 * Real.pi) := (by
      rw [Fin.sum_univ_castSucc]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [dite_eq_left (by simp [j.isLt] : j.castSucc.1 + 1 < m + 1)]; rfl
      · rw [dite_eq_right (by simp : ¬ ((Fin.last m).1 + 1 < m + 1))]; rfl)
    rw [h1, hA, Fin.sum_univ_succ ang]; ring
  exact ⟨perm, ang, fun i ↦ hang_eq i, hang_nonneg, hang_lt,
    gap, fun _ ↦ rfl, hgap_pos, hgap_lt, hgap_sum⟩
private lemma circleSorted_neighbor_le {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (D : CircleSortedOrder K W) (i : Fin K) :
    let iPrev := prevIdx hK i; let φ₁ := D.gap iPrev; let φ₂ := D.gap i
    let s₁ := Real.sin (φ₁ / 2); let s₂ := Real.sin (φ₂ / 2)
    oneVsRestDist W (D.perm i) ≤ 4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) ∧
    4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) ≤ 2 * Real.sin ((φ₁ + φ₂) / 4) ^ 2 ∧
    (4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) =
      2 * Real.sin ((φ₁ + φ₂) / 4) ^ 2 ↔ φ₁ = φ₂) := by
  intro iPrev φ₁ φ₂ s₁ s₂; let iNext := nextIdx hK i; let α := D.ang i
  have hφ₁ : φ₁ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨D.gap_pos iPrev, D.gap_lt_two_pi iPrev⟩
  have hφ₂ : φ₂ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨D.gap_pos i, D.gap_lt_two_pi i⟩
  have hu₀ : obV W (D.perm i) = !₂[Real.cos α, Real.sin α] :=
    (by rw [obV, coe_eq_cos_sin_circleAngle, ← D.ang_eq i])
  have huPrev : obV W (D.perm iPrev) = !₂[Real.cos (α - φ₁), Real.sin (α - φ₁)] := by
    rw [obV, coe_eq_cos_sin_circleAngle, ← D.ang_eq iPrev]
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hnot : ¬ (iPrev.1 + 1 < K) :=
        (by dsimp [iPrev, prevIdx]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      have hgap_val : φ₁ = D.ang ⟨0, by omega⟩ + 2 * Real.pi - D.ang iPrev :=
        (by dsimp [φ₁]; rw [D.gap_eq iPrev, dite_eq_right hnot])
      rw [show (⟨0, by omega⟩ : Fin K) = i from Fin.ext hi0.symm] at hgap_val
      rw [show D.ang iPrev = (α - φ₁) + 2 * Real.pi by dsimp [α]; linarith,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
    · have hiP_val := prevIdx_val_of_ne_zero hK hi0; have hlt : iPrev.1 + 1 < K := (by omega)
      have hgap_val : φ₁ = D.ang ⟨iPrev.1 + 1, hlt⟩ - D.ang iPrev :=
        (by dsimp [φ₁]; rw [D.gap_eq iPrev, dite_eq_left hlt])
      have hi_succ : (⟨iPrev.1 + 1, hlt⟩ : Fin K) = i := Fin.ext (by dsimp; rw [hiP_val]; omega)
      rw [hi_succ] at hgap_val; rw [show D.ang iPrev = α - φ₁ by dsimp [α]; linarith]
  have huNext : obV W (D.perm iNext) = !₂[Real.cos (α + φ₂), Real.sin (α + φ₂)] := by
    rw [obV, coe_eq_cos_sin_circleAngle, ← D.ang_eq iNext]
    rcases Nat.lt_or_ge (i.1 + 1) K with hlt | hge
    · have hiN_eq : iNext = ⟨i.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      have hgap_val : φ₂ = D.ang iNext - α :=
        (by dsimp [φ₂, α]; rw [D.gap_eq i, dite_eq_left hlt, ← hiN_eq])
      rw [show D.ang iNext = α + φ₂ by linarith]
    · have hiN_eq : iNext = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp [iNext, nextIdx]; rw [show i.1 + 1 = K by omega, Nat.mod_self])
      have hgap_val : φ₂ = D.ang iNext + 2 * Real.pi - α :=
        (by dsimp [φ₂, α]; rw [D.gap_eq i, dite_eq_right (by omega), ← hiN_eq])
      rw [show D.ang iNext = (α + φ₂) - 2 * Real.pi by linarith,
        Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  obtain ⟨_, ⟨hwP, hwN, hw_sum⟩, hnorm, hle, heq⟩ := circle_chord_dist_eq_and_le α hφ₁ hφ₂
  have hy_mem := convexComb_two_mem_otherWeightsHull W
    (D.perm.injective.ne (prevIdx_ne hK i)) (D.perm.injective.ne (nextIdx_ne hK i)) hwP hwN hw_sum
  have hdist : oneVsRestDist W (D.perm i) ≤
      4 * s₁ * s₂ * Real.sin ((φ₁ + φ₂) / 4) / (s₁ + s₂) := by
    refine (oneVsRestDist_le_norm_sub hy_mem).trans_eq ?_
    change ‖obV W (D.perm i) - ((s₂ / (s₁ + s₂)) • obV W (D.perm iPrev) +
      (s₁ / (s₁ + s₂)) • obV W (D.perm iNext))‖ = _
    rw [hu₀, huPrev, huNext, hnorm]
  exact ⟨hdist, hle, heq⟩
private lemma circleSorted_two_gap_le_two_pi {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (D : CircleSortedOrder K W) (i : Fin K) : D.gap (prevIdx hK i) + D.gap i ≤ 2 * Real.pi := by
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({prevIdx hK i, i} : Finset (Fin K))) fun j _ _ ↦ (D.gap_pos j).le
  rwa [Finset.sum_pair (prevIdx_ne hK i), D.gap_sum] at hsum
private lemma circleSorted_sum_two_gaps {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (D : CircleSortedOrder K W) : ∑ i : Fin K, (D.gap (prevIdx hK i) + D.gap i) = 4 * Real.pi := by
  rw [Finset.sum_add_distrib]
  have hprev : ∑ i : Fin K, D.gap (prevIdx hK i) = ∑ i : Fin K, D.gap i :=
    Fintype.sum_bijective (prevIdx hK)
      ⟨fun a b h ↦ by simpa [nextIdx_prevIdx] using congrArg (nextIdx hK) h,
       fun b ↦ ⟨nextIdx hK b, prevIdx_nextIdx hK b⟩⟩ _ _ fun _ ↦ rfl
  rw [hprev, D.gap_sum]; ring
private lemma circleSorted_eq_regularPolygon_of_const_gap {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (D : CircleSortedOrder K W) (hgap : ∀ i : Fin K, D.gap i = 2 * Real.pi / K) :
    ∃ α : ℝ, ∀ i : Fin K, W (D.perm i) = regularPolygonOB K α i := by
  let α : ℝ := D.ang ⟨0, by omega⟩; refine ⟨α, fun i ↦ ?_⟩
  have hang_formula : ∀ n : ℕ, ∀ hn : n < K, D.ang ⟨n, hn⟩ = 2 * Real.pi * n / K + α := by
    intro n; induction n with
    | zero => intro hn; simp [α]
    | succ m ih =>
      intro hm; have hm_lt : m < K := (by omega)
      have hgap_m := hgap ⟨m, hm_lt⟩; rw [D.gap_eq ⟨m, hm_lt⟩, dite_eq_left hm] at hgap_m
      rw [show D.ang ⟨m + 1, hm⟩ = D.ang ⟨m, hm_lt⟩ + 2 * Real.pi / K by linarith,
        ih hm_lt, Nat.cast_succ]; ring
  have hi_eq : D.ang i = 2 * Real.pi * i / K + α := (by simpa using hang_formula i.1 i.isLt)
  ext coord; fin_cases coord
  · change obV W (D.perm i) 0 = Real.cos (2 * Real.pi * i / K + α)
    rw [obV, ← (cos_sin_circleAngle (W (D.perm i))).1, ← D.ang_eq i, hi_eq]
  · change obV W (D.perm i) 1 = Real.sin (2 * Real.pi * i / K + α)
    rw [obV, ← (cos_sin_circleAngle (W (D.perm i))).2, ← D.ang_eq i, hi_eq]
private lemma injective_of_circle_rhoOneVsRest_pos {K : ℕ} {W : OB 2 K}
    (hpos : 0 < rhoOneVsRest W) : Function.Injective W := by
  by_contra hnot; rw [Function.Injective] at hnot; push Not at hnot
  obtain ⟨k, j, hWkj, hkj⟩ := hnot; have h0 := oneVsRestDist_le_norm_sub
    (subset_convexHull ℝ _ ⟨j, Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩, rfl⟩ :
      obV W j ∈ otherWeightsHull W k)
  rw [obV, hWkj, sub_self, norm_zero] at h0; linarith [rhoOneVsRest_le W k]

/-- Global one-vs-rest margin upper bound on the unit circle (`d = 2`):
for `2 ≤ K` and `W : OB 2 K`, `rhoOneVsRest W ≤ 2 * sin(π / K)^2`. -/
theorem rhoOneVsRest_circle_le {K : ℕ} (hK : 2 ≤ K) (W : OB 2 K) :
    rhoOneVsRest W ≤ 2 * Real.sin (Real.pi / K) ^ 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  by_cases hinj : Function.Injective W
  · let D := mkCircleSortedOrder hK W hinj
    have hex : ∃ i : Fin K, D.gap (prevIdx hK i) + D.gap i ≤ 4 * Real.pi / K := by
      by_contra hnot; push Not at hnot
      have hlt : ∑ _i : Fin K, (4 * Real.pi / K) < ∑ i : Fin K, (D.gap (prevIdx hK i) + D.gap i) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hnot i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hK_pos.ne'] at hlt
      linarith [circleSorted_sum_two_gaps hK D]
    obtain ⟨i₀, hi₀⟩ := hex; obtain ⟨h1, h2, _⟩ := circleSorted_neighbor_le hK D i₀
    have h4_nn : 0 ≤ (D.gap (prevIdx hK i₀) + D.gap i₀) / 4 :=
      (by linarith [D.gap_pos (prevIdx hK i₀), D.gap_pos i₀])
    have h4_le : (D.gap (prevIdx hK i₀) + D.gap i₀) / 4 ≤ Real.pi / K := (by
      rw [div_le_div_iff₀ (by norm_num) hK_pos]; rw [le_div_iff₀ hK_pos] at hi₀; linarith)
    have hpi_half : Real.pi / K ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hK)
    have hsin_mono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hpi_half⟩ h4_le
    have hsq := pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi h4_nn (by linarith)) hsin_mono 2
    exact (rhoOneVsRest_le W (D.perm i₀)).trans ((h1.trans h2).trans (by linarith))
  · exact (not_lt.1 fun hgt ↦ hinj (injective_of_circle_rhoOneVsRest_pos hgt)).trans
      (by positivity)

/-- Every regular `K`-gon (`2 ≤ K`) is a Softmax Code in `OB 2 K`. -/
theorem isSoftmaxCode_regularPolygonOB {K : ℕ} (hK : 2 ≤ K) (α : ℝ) :
    IsSoftmaxCode (regularPolygonOB K α) := isSoftmaxCode_iff.2 fun W' ↦ by
  rw [rhoOneVsRest_regularPolygonOB hK α]; exact rhoOneVsRest_circle_le hK W'

/-- Every regular `K`-gon (`2 ≤ K`) is a Tammes Code in `OB 2 K`. -/
theorem isTammesCode_regularPolygonOB {K : ℕ} (hK : 2 ≤ K) (α : ℝ) :
    IsTammesCode (regularPolygonOB K α) := fun W' ↦ by
  rw [rhoOneVsOne_regularPolygonOB hK α]; exact (rhoOneVsOne_circle_le hK W').1
private lemma circle_softmax_lower_implies_regular {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (hge : 2 * Real.sin (Real.pi / K) ^ 2 ≤ rhoOneVsRest W) :
    ∃ (σ : Fin K ≃ Fin K) (α : ℝ), ∀ i : Fin K, W (σ i) = regularPolygonOB K α i := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / K) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos hK_pos) (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < K)))
  let D := mkCircleSortedOrder hK W
    (injective_of_circle_rhoOneVsRest_pos (lt_of_lt_of_le (by positivity) hge))
  have hsum_le : ∀ i : Fin K, 4 * Real.pi / K ≤ D.gap (prevIdx hK i) + D.gap i := fun i ↦ by
    obtain ⟨h1, h2, _⟩ := circleSorted_neighbor_le hK D i
    have hdist_ge : 2 * Real.sin (Real.pi / K) ^ 2 ≤
        2 * Real.sin ((D.gap (prevIdx hK i) + D.gap i) / 4) ^ 2 :=
      hge.trans ((rhoOneVsRest_le W (D.perm i)).trans (h1.trans h2))
    have h2pi := circleSorted_two_gap_le_two_pi hK D i
    have h4_pos : 0 < (D.gap (prevIdx hK i) + D.gap i) / 4 :=
      (by linarith [D.gap_pos (prevIdx hK i), D.gap_pos i])
    have hsin4_nn : 0 ≤ Real.sin ((D.gap (prevIdx hK i) + D.gap i) / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h4_pos.le (by linarith)
    have hsin_le : Real.sin (Real.pi / K) ≤
        Real.sin ((D.gap (prevIdx hK i) + D.gap i) / 4) := (by nlinarith)
    have h2div := two_pi_div_le_of_sin_le hK
      (by linarith : 0 ≤ (D.gap (prevIdx hK i) + D.gap i) / 2)
      (by linarith) (by rwa [show (D.gap (prevIdx hK i) + D.gap i) / 2 / 2 =
        (D.gap (prevIdx hK i) + D.gap i) / 4 by ring])
    have h4 : 4 * Real.pi / K = 2 * (2 * Real.pi / K) := (by ring); linarith
  have hsum_eq : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      4 * Real.pi / K = D.gap (prevIdx hK i) + D.gap i := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hsum_le i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hK_pos.ne', circleSorted_sum_two_gaps hK D]
  have hgap_eq : ∀ i : Fin K, D.gap i = 2 * Real.pi / K := fun i ↦ by
    have hsum_i := (hsum_eq i (Finset.mem_univ i)).symm
    obtain ⟨_, _, heq⟩ := circleSorted_neighbor_le hK D i
    have hsin_eq : 2 * Real.sin ((D.gap (prevIdx hK i) + D.gap i) / 4) ^ 2 =
        2 * Real.sin (Real.pi / K) ^ 2 :=
      (by rw [hsum_i, show 4 * Real.pi / K / 4 = Real.pi / K by ring])
    have hprev_eq := heq.1 (by linarith [hge.trans (rhoOneVsRest_le W (D.perm i))])
    rw [hprev_eq] at hsum_i; rw [eq_div_iff hK_pos.ne']
    rw [eq_div_iff hK_pos.ne'] at hsum_i; linarith
  exact ⟨D.perm, circleSorted_eq_regularPolygon_of_const_gap hK D hgap_eq⟩

/-- Planar Softmax Code classification (`d = 2`, `2 ≤ K`): every Softmax Code in `OB 2 K` is a
permutation of `regularPolygonOB K α` for some rotation angle `α`. -/
theorem softmaxCode_circle_exists_perm {K : ℕ} (hK : 2 ≤ K) {WStar : OB 2 K}
    (hSC : IsSoftmaxCode WStar) :
    ∃ (σ : Fin K ≃ Fin K) (α : ℝ), ∀ i : Fin K, WStar (σ i) = regularPolygonOB K α i :=
  circle_softmax_lower_implies_regular hK
    ((rhoOneVsRest_regularPolygonOB hK 0).symm ▸ hSC (regularPolygonOB K 0))

/-- Planar Softmax Code classification (`d = 2`, `2 ≤ K`): the range of any Softmax Code in
`OB 2 K` equals `Set.range (regularPolygonOB K α)` for some `α`. -/
theorem softmaxCode_circle_eq_regularPolygon {K : ℕ} (hK : 2 ≤ K) {WStar : OB 2 K}
    (hSC : IsSoftmaxCode WStar) :
    ∃ α : ℝ, Set.range WStar = Set.range (regularPolygonOB K α) := by
  obtain ⟨σ, α, hperm⟩ := softmaxCode_circle_exists_perm hK hSC
  refine ⟨α, ?_⟩; ext x; simp only [Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by rw [← hperm (σ.symm k), σ.apply_symm_apply, hk]⟩,
    fun ⟨i, hi⟩ ↦ ⟨σ i, by rw [hperm i, hi]⟩⟩

/-- Absence of rattlers for planar Softmax Codes (`d = 2`, `2 ≤ K`). -/
theorem no_softmaxRattler_of_d_eq_two {K : ℕ} (hK : 2 ≤ K) {WStar : OB 2 K}
    (hSC : IsSoftmaxCode WStar) (k : Fin K) : ¬ IsSoftmaxRattler WStar k := by
  obtain ⟨σ, α, hperm⟩ := softmaxCode_circle_exists_perm hK hSC
  have hrho : rhoOneVsRest WStar = 2 * Real.sin (Real.pi / K) ^ 2 :=
    (by rw [rhoOneVsRest_perm hK σ hperm, rhoOneVsRest_regularPolygonOB hK α])
  have hdist : oneVsRestDist WStar k = 2 * Real.sin (Real.pi / K) ^ 2 := by
    have hk : oneVsRestDist WStar (σ (σ.symm k)) =
        oneVsRestDist (regularPolygonOB K α) (σ.symm k) := by
      rw [oneVsRestDist_def, oneVsRestDist_def, hperm (σ.symm k),
        otherWeightsHull_perm σ hperm (σ.symm k)]
    rwa [σ.apply_symm_apply, oneVsRestDist_regularPolygonOB hK α] at hk
  rw [isSoftmaxRattler_iff, hrho, hdist]; exact not_not.mpr rfl
private lemma circle_tammes_lower_implies_regular {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (hge : 2 * Real.sin (Real.pi / K) ≤ rhoOneVsOne W) :
    ∃ (σ : Fin K ≃ Fin K) (α : ℝ), ∀ i : Fin K, W (σ i) = regularPolygonOB K α i := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h2K : (2 : ℝ) ≤ K := (by exact_mod_cast hK)
  have hsin_pos : 0 < Real.sin (Real.pi / K) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos hK_pos) (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < K)))
  have hinj : Function.Injective W := fun k j hWkj ↦ by_contra fun hkj ↦ by
    have h0 : ‖obV W k - obV W j‖ = 0 := (by rw [obV, hWkj, sub_self, norm_zero])
    linarith [(rhoOneVsOne_le hK W hkj).trans_eq h0]
  let D := mkCircleSortedOrder hK W hinj
  have hgap_sin : ∀ i : Fin K, Real.sin (Real.pi / K) ≤ Real.sin (D.gap i / 2) := fun i ↦ by
    let iNext := nextIdx hK i
    have hcos : Real.cos (circleAngle (W (D.perm iNext)) - circleAngle (W (D.perm i))) =
        Real.cos (D.gap i) := by
      rw [← D.ang_eq iNext, ← D.ang_eq i]; rcases Nat.lt_or_ge (i.1 + 1) K with hlt | hge_i
      · rw [D.gap_eq i, dite_eq_left hlt,
          show iNext = ⟨i.1 + 1, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
      · have hiN_eq : iNext = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp [iNext, nextIdx]; rw [show i.1 + 1 = K by omega, Nat.mod_self])
        rw [D.gap_eq i, dite_eq_right (by omega), hiN_eq, show D.ang ⟨0, by omega⟩ - D.ang i =
            (D.ang ⟨0, by omega⟩ + 2 * Real.pi - D.ang i) - 2 * Real.pi by ring,
          Real.cos_sub_two_pi]
    have hdist := norm_sub_circle_eq_two_sin (W (D.perm i)) (W (D.perm iNext))
      (D.gap_pos i).le (D.gap_lt_two_pi i).le hcos
    linarith [hge.trans
      ((rhoOneVsOne_le hK W (D.perm.injective.ne (nextIdx_ne hK i).symm)).trans_eq hdist)]
  have hgap_le_pi : ∀ i : Fin K, D.gap i ≤ Real.pi := by
    by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    have hother : ∀ j ∈ Finset.univ.erase i₀, 2 * Real.pi / K ≤ D.gap j := fun j hj ↦ by
      have hpair : D.gap i₀ + D.gap j ≤ 2 * Real.pi := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i₀, j} : Finset (Fin K))) fun m _ _ ↦ (D.gap_pos m).le
        rwa [Finset.sum_pair (Finset.mem_erase.1 hj).1.symm, D.gap_sum] at hsum
      exact two_pi_div_le_of_sin_le hK (D.gap_pos j).le (by linarith) (hgap_sin j)
    have hsum_erase : ((K : ℝ) - 1) * (2 * Real.pi / K) ≤ ∑ j ∈ Finset.univ.erase i₀, D.gap j :=
      (Finset.sum_le_sum hother).trans_eq' (by rw [sum_erase_const, natCast_sub_one (by omega)])
    have hsplit := Finset.add_sum_erase Finset.univ D.gap (Finset.mem_univ i₀)
    rw [D.gap_sum] at hsplit; have hrew : Real.pi + ((K : ℝ) - 1) * (2 * Real.pi / K) =
        2 * Real.pi + (Real.pi - 2 * Real.pi / K) := (by field_simp [hK_pos.ne']; ring)
    have hpi_le : 2 * Real.pi / K ≤ Real.pi := (by rw [div_le_iff₀ hK_pos]; nlinarith [Real.pi_pos])
    linarith
  have hgap_eq : ∀ i ∈ (Finset.univ : Finset (Fin K)), 2 * Real.pi / K = D.gap i := by
    rw [← Finset.sum_eq_sum_iff_of_le fun i _ ↦
      two_pi_div_le_of_sin_le hK (D.gap_pos i).le (hgap_le_pi i) (hgap_sin i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hK_pos.ne', D.gap_sum]
  exact ⟨D.perm, circleSorted_eq_regularPolygon_of_const_gap hK D
    fun i ↦ (hgap_eq i (Finset.mem_univ i)).symm⟩

/-- Planar equivalence between Softmax Codes and Tammes Codes (`d = 2`, `2 ≤ K`). -/
theorem tammes_iff_softmax_of_d_eq_two {K : ℕ} (hK : 2 ≤ K) (W : OB 2 K) :
    IsSoftmaxCode W ↔ IsTammesCode W := by
  constructor
  · intro hSC; obtain ⟨σ, α, hperm⟩ := softmaxCode_circle_exists_perm hK hSC
    rw [isTammesCode_iff, rhoOneVsOne_perm hK σ hperm, rhoOneVsOne_regularPolygonOB hK α]
    exact fun W' ↦ (rhoOneVsOne_circle_le hK W').1
  · intro hTC; obtain ⟨σ, α, hperm⟩ := circle_tammes_lower_implies_regular hK
      ((rhoOneVsOne_regularPolygonOB hK 0).symm ▸ hTC (regularPolygonOB K 0))
    rw [isSoftmaxCode_iff, rhoOneVsRest_perm hK σ hperm, rhoOneVsRest_regularPolygonOB hK α]
    exact rhoOneVsRest_circle_le hK

/-- Absence of rattlers for planar Tammes Codes (`d = 2`, `2 ≤ K`). -/
theorem no_tammesRattler_of_d_eq_two {K : ℕ} (hK : 2 ≤ K) {W : OB 2 K}
    (hTC : IsTammesCode W) (k : Fin K) : ¬ IsTammesRattler W k := by
  obtain ⟨σ, α, hperm⟩ := circle_tammes_lower_implies_regular hK
    ((rhoOneVsOne_regularPolygonOB hK 0).symm ▸ hTC (regularPolygonOB K 0))
  have hrho : rhoOneVsOne W = 2 * Real.sin (Real.pi / K) :=
    (by rw [rhoOneVsOne_perm hK σ hperm, rhoOneVsOne_regularPolygonOB hK α])
  have hdist : oneVsOneDist W k = 2 * Real.sin (Real.pi / K) := by
    have hk := oneVsOneDist_perm σ hperm (σ.symm k)
    rwa [σ.apply_symm_apply, oneVsOneDist_regularPolygonOB hK α] at hk
  rw [isTammesRattler_iff, hrho, hdist]; exact not_not.mpr rfl

/-! ### 4. Asymptotic Weak-Star Equidistribution on `S¹` (`d = 2`) -/

private noncomputable def circleUnit (φ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[Real.cos φ, Real.sin φ], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))]⟩

private noncomputable def circleRotEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun y := !₂[Real.cos θ * y 0 + Real.sin θ * y 1, -Real.sin θ * y 0 + Real.cos θ * y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i
    · simp; linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
    · simp; linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
  right_inv y := by
    ext i; fin_cases i
    · simp; linear_combination (y 0) * Real.cos_sq_add_sin_sq θ
    · simp; linear_combination (y 1) * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    have hsq : ‖(!₂[Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma subtype_map_circleRotEquiv_eq_circleUnit (θ : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Subtype.map (circleRotEquiv θ) (fun y hy ↦ by simpa using hy) x =
      circleUnit (circleAngle x + θ) := by
  ext i
  have hx := coe_eq_cos_sin_circleAngle x
  fin_cases i
  · change Real.cos θ * (x : EuclideanSpace ℝ (Fin 2)) 0 -
      Real.sin θ * (x : EuclideanSpace ℝ (Fin 2)) 1 = Real.cos (circleAngle x + θ)
    rw [hx, Real.cos_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · change Real.sin θ * (x : EuclideanSpace ℝ (Fin 2)) 0 +
      Real.cos θ * (x : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (circleAngle x + θ)
    rw [hx, Real.sin_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma dist_circleUnit_le_abs_sub (φ ψ : ℝ) :
    dist (circleUnit φ) (circleUnit ψ) ≤ |φ - ψ| := by
  change ‖(circleUnit φ : EuclideanSpace ℝ (Fin 2)) - (circleUnit ψ : EuclideanSpace ℝ (Fin 2))‖ ≤
    |φ - ψ|
  have hsq :
      ‖(circleUnit φ : EuclideanSpace ℝ (Fin 2)) - (circleUnit ψ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        |φ - ψ| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, circleUnit, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [cos_sub_eq φ ψ, sin_sub_eq φ ψ]
    have hid : (-2 * Real.sin ((φ + ψ) / 2) * Real.sin ((φ - ψ) / 2)) ^ 2 +
        (2 * Real.cos ((φ + ψ) / 2) * Real.sin ((φ - ψ) / 2)) ^ 2 =
        (2 * Real.sin ((φ - ψ) / 2)) ^ 2 := by
      linear_combination 4 * Real.sin ((φ - ψ) / 2) ^ 2 *
        Real.cos_sq_add_sin_sq ((φ + ψ) / 2)
    rw [hid]
    have habs_sin : |Real.sin ((φ - ψ) / 2)| ≤ |(φ - ψ) / 2| := Real.abs_sin_le_abs
    have hmul : 2 * |Real.sin ((φ - ψ) / 2)| ≤ |φ - ψ| := by
      have h2 : 2 * |(φ - ψ) / 2| = |φ - ψ| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hmul 2
    simpa [mul_pow, sq_abs] using hpow
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

/-- Unconditional asymptotic weak-star equidistribution of planar (`d = 2`) Softmax Codes: for
any sequence `W_K : OB 2 K` (`K ≥ 2`) of Softmax Codes and any continuous function
`f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)`, the empirical averages
`(1 / K) ∑_{k=0}^{K-1} f (W_K k)` converge as `K → ∞` to the integral of `f` against
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))`. -/
theorem softmaxCode_circle_weakStar_tendsto_uniformSphereMeasure
    (W : ∀ K : ℕ, OB 2 K) (hSC : ∀ K : ℕ, 2 ≤ K → IsSoftmaxCode (W K))
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f (W K k)) atTop
      (𝓝 (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let g : ℝ → ℝ := fun φ ↦ f (circleUnit φ)
  have hg_cont : Continuous g := by
    refine f.continuous.comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    exact continuous_pi fun i ↦ by
      fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro φ
    have hcu : circleUnit (φ + 2 * Real.pi) = circleUnit φ := by
      ext i; fin_cases i <;> simp [circleUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp [g, hcu]
  have hint_eq :
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ∂μ) =
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    let F : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ := fun x θ ↦
      f (Subtype.map (circleRotEquiv θ) (fun y hy ↦ by simpa using hy) x)
    have hF_eval : ∀ x θ, F x θ = g (circleAngle x + θ) := fun x θ ↦ by
      simp only [F, g, subtype_map_circleRotEquiv_eq_circleUnit]
    have hinner_θ : ∀ x,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
      intro x
      simp_rw [hF_eval x]
      rw [intervalIntegral.integral_comp_add_left (fun t ↦ g t) (circleAngle x)]
      have hper := hg_per.intervalIntegral_add_eq (circleAngle x) 0
      simpa [add_comm] using hper
    have hinner_x : ∀ θ,
        (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F x θ ∂μ) =
          ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ∂μ := by
      intro θ
      let rotS : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Subtype.map (circleRotEquiv θ) (fun y hy ↦ by simpa using hy)
      have hmap : μ.map rotS = μ :=
        (circleRotEquiv θ).map_uniformSphereMeasure
      have hmeas : AEMeasurable rotS μ :=
        (Continuous.subtype_mk
          ((circleRotEquiv θ).continuous.comp continuous_subtype_val) _).aemeasurable
      calc
        (∫ x, f (rotS x) ∂μ) = ∫ y, f y ∂(μ.map rotS) :=
          (MeasureTheory.integral_map hmeas f.continuous.aestronglyMeasurable).symm
        _ = ∫ y, f y ∂μ := by rw [hmap]
    have hF_cont : Continuous (Function.uncurry F) := by
      refine f.continuous.comp (Continuous.subtype_mk ?_ _)
      change Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        !₂[Real.cos p.2 * (p.1 : EuclideanSpace ℝ (Fin 2)) 0 -
            Real.sin p.2 * (p.1 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.sin p.2 * (p.1 : EuclideanSpace ℝ (Fin 2)) 0 +
            Real.cos p.2 * (p.1 : EuclideanSpace ℝ (Fin 2)) 1])
      have hx0 : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          (p.1 : EuclideanSpace ℝ (Fin 2)) 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
          (continuous_subtype_val.comp continuous_fst)
      have hx1 : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          (p.1 : EuclideanSpace ℝ (Fin 2)) 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
          (continuous_subtype_val.comp continuous_fst)
      have hcos : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          Real.cos p.2) := Real.continuous_cos.comp continuous_snd
      have hsin : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          Real.sin p.2) := Real.continuous_sin.comp continuous_snd
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact (hcos.mul hx0).sub (hsin.mul hx1)
      · exact (hsin.mul hx0).add (hcos.mul hx1)
    let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hν_fin : MeasureTheory.IsFiniteMeasure ν :=
      ⟨by simp [ν, Real.volume_Ioc, ENNReal.mul_lt_top]⟩
    have hF_int : MeasureTheory.Integrable (Function.uncurry F) (μ.prod ν) := by
      have hcomp_prod :
          IsCompact ((Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×ˢ
            Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        isCompact_univ.prod isCompact_Icc
      obtain ⟨C, hC⟩ := hcomp_prod.exists_bound_of_continuousOn hF_cont.continuousOn
      refine MeasureTheory.Integrable.of_bound hF_cont.aestronglyMeasurable C ?_
      have hae : ∀ᵐ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂(μ.prod ν),
          p.2 ∈ Set.Ioc 0 (2 * Real.pi) := by
        rw [MeasureTheory.ae_iff]
        have hsub : {p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ |
            ¬ p.2 ∈ Set.Ioc 0 (2 * Real.pi)} =
            Set.univ ×ˢ (Set.Ioc (0 : ℝ) (2 * Real.pi))ᶜ := by
          ext p; simp
        rw [hsub, MeasureTheory.Measure.prod_prod]
        simp [ν]
      filter_upwards [hae] with p hp
      exact hC p ⟨Set.mem_univ p.1, Set.Ioc_subset_Icc_self hp⟩
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hL : (∫ x, ∫ θ, F x θ ∂ν ∂μ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
      have h1 : (fun x ↦ ∫ θ, F x θ ∂ν) = fun _ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ :=
        funext fun x ↦ by rw [← intervalIntegral.integral_of_le h2pi_nn, hinner_θ x]
      rw [h1, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have hR : (∫ θ, ∫ x, F x θ ∂μ ∂ν) = (2 * Real.pi) * ∫ x, f x ∂μ := by
      have h1 : (fun θ ↦ ∫ x, F x θ ∂μ) = fun _ ↦ ∫ x, f x ∂μ := funext hinner_x
      rw [h1, ← intervalIntegral.integral_of_le h2pi_nn, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    calc
      (∫ x, f x ∂μ) = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ∫ x, f x ∂μ) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
      _ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
        rw [← hR, ← hswap, hL]
  rw [hint_eq, Metric.tendsto_atTop]
  intro ε hε
  have huc := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max 2 N, fun K hK_ge ↦ ?_⟩
  have hK2 : 2 ≤ K := le_trans (le_max_left 2 N) hK_ge
  have hKN : N ≤ K := le_trans (le_max_right 2 N) hK_ge
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hstep_lt : 2 * Real.pi / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hK_pos]
    have h1 : 2 * Real.pi < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hN
    have h2 : (N : ℝ) * δ ≤ (K : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hKN) hδ_pos.le
    linarith
  obtain ⟨σ, α, hperm⟩ := softmaxCode_circle_exists_perm hK2 (hSC K hK2)
  have hsum_perm : ∑ k : Fin K, f (W K k) = ∑ k : Fin K, f (regularPolygonOB K α k) := by
    have h1 : (fun k : Fin K ↦ f (regularPolygonOB K α k)) =
        (fun k : Fin K ↦ f (W K (σ k))) :=
      funext fun k ↦ congrArg f (hperm k).symm
    rw [h1, Equiv.sum_comp σ fun k ↦ f (W K k)]
  let a : ℕ → ℝ := fun m ↦ α + 2 * Real.pi * (m : ℝ) / (K : ℝ)
  have ha0 : a 0 = α := by dsimp [a]; ring
  have haK : a K = α + 2 * Real.pi := by
    dsimp [a]
    rw [mul_div_cancel_right₀ _ hK_pos.ne']
  have hint_shift :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) =
        ∑ k : Fin K, ∫ φ in (a k.1)..(a (k.1 + 1)), g φ := by
    have hper := hg_per.intervalIntegral_add_eq α 0
    simp only [zero_add] at hper
    rw [← hper, ← haK, ← ha0,
      ← intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hg_cont.intervalIntegrable _ _),
      ← Fin.sum_univ_eq_sum_range]
  have hsub_bound : ∀ k : Fin K,
      ‖(∫ φ in (a k.1)..(a (k.1 + 1)), g φ) -
        (2 * Real.pi / (K : ℝ)) * f (regularPolygonOB K α k)‖ ≤
        (ε / 2) * (2 * Real.pi / (K : ℝ)) := by
    intro k
    have ha_le : a k.1 ≤ a (k.1 + 1) := by
      dsimp [a]
      push_cast
      have : 0 ≤ 2 * Real.pi / (K : ℝ) := by positivity
      linarith [show α + 2 * Real.pi * ((k.1 : ℝ) + 1) / (K : ℝ) =
        α + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) + 2 * Real.pi / (K : ℝ) by ring]
    have ha_diff : a (k.1 + 1) - a k.1 = 2 * Real.pi / (K : ℝ) := by
      dsimp [a]
      push_cast
      ring
    have hconst_int :
        (∫ _φ in (a k.1)..(a (k.1 + 1)), f (regularPolygonOB K α k)) =
          (2 * Real.pi / (K : ℝ)) * f (regularPolygonOB K α k) := by
      rw [intervalIntegral.integral_const, ha_diff, smul_eq_mul]
    rw [← hconst_int,
      ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := a k.1) (b := a (k.1 + 1)) (f := fun φ ↦ g φ - f (regularPolygonOB K α k)) ?_
    · rw [abs_of_nonneg (sub_nonneg.2 ha_le), ha_diff] at hnorm_le
      exact hnorm_le
    · intro φ hφ
      rw [Set.uIoc_of_le ha_le] at hφ
      have hcu_eq : circleUnit (a k.1) = regularPolygonOB K α k := by
        ext i; fin_cases i <;> simp [circleUnit, regularPolygonOB, a, add_comm]
      have hdist_lt : dist (circleUnit φ) (regularPolygonOB K α k) < δ := by
        rw [← hcu_eq]
        refine lt_of_le_of_lt (dist_circleUnit_le_abs_sub φ (a k.1)) ?_
        rw [abs_of_pos (sub_pos.2 hφ.1)]
        linarith [hφ.2]
      exact le_of_lt (by simpa [Real.dist_eq, g] using hδ hdist_lt)
  have hsum_diff :
      ‖(∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) -
        (2 * Real.pi / (K : ℝ)) * ∑ k : Fin K, f (regularPolygonOB K α k)‖ ≤
        (ε / 2) * (2 * Real.pi) := by
    rw [hint_shift, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ k : Fin K, ((∫ φ in (a k.1)..(a (k.1 + 1)), g φ) -
          (2 * Real.pi / (K : ℝ)) * f (regularPolygonOB K α k))‖
          ≤ ∑ k : Fin K, ‖(∫ φ in (a k.1)..(a (k.1 + 1)), g φ) -
              (2 * Real.pi / (K : ℝ)) * f (regularPolygonOB K α k)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _k : Fin K, (ε / 2) * (2 * Real.pi / (K : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hsub_bound k
      _ = (ε / 2) * (2 * Real.pi) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hK_pos.ne']
  rw [Real.dist_eq, hsum_perm]
  have hrew :
      (K : ℝ)⁻¹ * ∑ k : Fin K, f (regularPolygonOB K α k) -
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ =
        -((2 * Real.pi)⁻¹ * ((∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) -
          (2 * Real.pi / (K : ℝ)) * ∑ k : Fin K, f (regularPolygonOB K α k))) := by
    field_simp [h2pi_pos.ne', hK_pos.ne']
    ring
  rw [hrew, abs_neg, abs_mul, abs_of_pos (inv_pos.2 h2pi_pos)]
  have hbound :
      (2 * Real.pi)⁻¹ * ‖(∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) -
        (2 * Real.pi / (K : ℝ)) * ∑ k : Fin K, f (regularPolygonOB K α k)‖ ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_diff (inv_pos.2 h2pi_pos).le
    rwa [← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (ε / 2), mul_assoc,
      inv_mul_cancel₀ h2pi_pos.ne', mul_one] at h1
  change (2 * Real.pi)⁻¹ * ‖(∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) -
    (2 * Real.pi / (K : ℝ)) * ∑ k : Fin K, f (regularPolygonOB K α k)‖ < ε
  linarith

end Papers.arxiv_2310_05351
