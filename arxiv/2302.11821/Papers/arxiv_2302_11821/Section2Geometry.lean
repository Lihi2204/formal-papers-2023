module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11821.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2: Sound Geometric Results (`arXiv:2302.11821`)

This module formalizes all mathematically sound geometric steps of Section 2 (`main.tex:331-391`,
Figs. 1–5) of Yijie Han and Sanjeev Saxena, *Storage in Computational Geometry*
(`arXiv:2302.11821`):

1. **Sine-law transversal ratio and strict monotonicity** (`main.tex:345-347`, Fig. 3): for three
   concurrent lines separated by angles `A, B > 0` (`A + B < π`), the Euclidean segment length
   ratio cut by a transversal at relative angle `C ∈ (0, π - (A + B))` equals
   `(sin A / sin B) * (sin (A + B) * (cos C / sin C) + cos (A + B))`, is strictly decreasing in
   `C`, and bijects `(0, π - (A + B))` onto `(0, ∞)`.
2. **Relative-angle determination** (`main.tex:390-391`): knowing `b₁, b₂` and `dist a b / dist b c`
   uniquely fixes the relative angles between `L` and `L₄, L₅, L₆`.
3. **Existence and uniqueness of a matching transversal direction** (`main.tex:342-364`,
   Figs. 1, 2, 4): given two oppositely ordered triples of finite slopes `m₁ < m₂ < m₃` and
   `m₆ < m₅ < m₄`, there is a unique transversal angle `φ` (allowing a vertical line when the
   asymptotic ratios agree) matching the two segment ratios, and a homothety combining the two
   line triples onto a single transversal `L` with common intersections `a, b, c`.
4. **Scaling invariance for rational coordinates** (`main.tex:375-376`, Fig. 5): scaling around
   `A = (0, 0)` preserves all six slopes while placing a rational coordinate on `B` and choosing
   a rational-coordinate point `(x₀, y₀)` on `L`.

The recovery step of `main.tex:388-393` is refuted in `Section2Refutation.lean`.
-/

public section

namespace Papers.arxiv_2302_11821

/-! ### Sine-law transversal length ratio and strict monotonicity (Fig. 3, `main.tex:345-347`) -/

/-- The trigonometric length-ratio expression
`(sin A * sin (A + B + C)) / (sin B * sin C)` from Fig. 3 (`main.tex:347`). -/
noncomputable def transversalRatio (A B C : ℝ) : ℝ :=
  (Real.sin A * Real.sin (A + B + C)) / (Real.sin B * Real.sin C)

/-- Cotangent expansion from `main.tex:347`:
`length(b, c) / length(c, d) = (sin A / sin B) * (sin(A + B) * cos C / sin C + cos(A + B))`. -/
theorem transversalRatio_eq_cot {A B C : ℝ} (hB : Real.sin B ≠ 0) (hC : Real.sin C ≠ 0) :
    transversalRatio A B C =
      (Real.sin A / Real.sin B) *
        (Real.sin (A + B) * (Real.cos C / Real.sin C) + Real.cos (A + B)) := by
  unfold transversalRatio
  rw [Real.sin_add (A + B) C]
  field_simp [hB, hC]

/-- Positivity of `transversalRatio A B C` on the transversal domain
`0 < A`, `0 < B`, `0 < C`, `A + B + C < π`. -/
theorem transversalRatio_pos {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hsum : A + B + C < Real.pi) : 0 < transversalRatio A B C := by
  unfold transversalRatio
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsC : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC (by linarith)
  have hsS : 0 < Real.sin (A + B + C) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hsum
  positivity

/-- Strict antitonicity of `C ↦ cos C / sin C` on `(0, π)`. -/
theorem strictAntiOn_cot_Ioo :
    StrictAntiOn (fun C ↦ Real.cos C / Real.sin C) (Set.Ioo 0 Real.pi) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  have hs₁ : 0 < Real.sin C₁ := Real.sin_pos_of_pos_of_lt_pi hC₁.1 hC₁.2
  have hs₂ : 0 < Real.sin C₂ := Real.sin_pos_of_pos_of_lt_pi hC₂.1 hC₂.2
  have hdiff : 0 < Real.sin (C₂ - C₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hC₁.1, hC₂.2])
  have hsub :
      Real.cos C₁ / Real.sin C₁ - Real.cos C₂ / Real.sin C₂ =
        Real.sin (C₂ - C₁) / (Real.sin C₁ * Real.sin C₂) := by
    rw [Real.sin_sub]
    field_simp [hs₁.ne', hs₂.ne']
  have hpos : 0 < Real.cos C₁ / Real.sin C₁ - Real.cos C₂ / Real.sin C₂ := by
    rw [hsub]
    positivity
  linarith

/-- Strict monotonicity of the transversal ratio (`main.tex:347`): for fixed apex angles
`A, B > 0` with `A + B < π`, `C ↦ transversalRatio A B C` is strictly decreasing on
`(0, π - (A + B))` (and in fact on all of `(0, π)`). -/
theorem strictAntiOn_transversalRatio {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A + B < Real.pi) :
    StrictAntiOn (transversalRatio A B) (Set.Ioo 0 Real.pi) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsAB : 0 < Real.sin (A + B) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB
  have hs₁ : 0 < Real.sin C₁ := Real.sin_pos_of_pos_of_lt_pi hC₁.1 hC₁.2
  have hs₂ : 0 < Real.sin C₂ := Real.sin_pos_of_pos_of_lt_pi hC₂.1 hC₂.2
  rw [transversalRatio_eq_cot hsB.ne' hs₁.ne', transversalRatio_eq_cot hsB.ne' hs₂.ne']
  have hcot := strictAntiOn_cot_Ioo hC₁ hC₂ hlt
  have hcoeff : 0 < Real.sin A / Real.sin B := div_pos hsA hsB
  exact mul_lt_mul_of_pos_left (by nlinarith) hcoeff

/-- Explicit inverse of `C ↦ transversalRatio A B C` on `(0, π - (A + B)) → (0, ∞)`:
every positive ratio `ρ > 0` is realized by a unique relative angle `C ∈ (0, π - (A + B))`
(`main.tex:347, 390-391`). -/
theorem existsUnique_angle_of_transversalRatio {A B ρ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) (hρ : 0 < ρ) :
    ∃! C, C ∈ Set.Ioo 0 (Real.pi - (A + B)) ∧ transversalRatio A B C = ρ := by
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsAB : 0 < Real.sin (A + B) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB
  set u : ℝ := (ρ * Real.sin B / Real.sin A - Real.cos (A + B)) / Real.sin (A + B)
  set C₀ : ℝ := Real.pi / 2 - Real.arctan u
  have harc := Real.arctan_mem_Ioo u
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]; linarith [harc.2]
  have hC₀_lt_pi : C₀ < Real.pi := by
    dsimp [C₀]; linarith [harc.1]
  have hsC₀ : 0 < Real.sin C₀ := Real.sin_pos_of_pos_of_lt_pi hC₀_pos hC₀_lt_pi
  have hcot_C₀ : Real.cos C₀ / Real.sin C₀ = u := by
    dsimp [C₀]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos,
      Real.tan_arctan]
  have hratio_C₀ : transversalRatio A B C₀ = ρ := by
    rw [transversalRatio_eq_cot hsB.ne' hsC₀.ne', hcot_C₀]
    dsimp [u]
    field_simp [hsA.ne', hsB.ne', hsAB.ne']
    ring
  have hC₀_lt_sub : C₀ < Real.pi - (A + B) := by
    have hcot_bound :
        Real.cos (Real.pi - (A + B)) / Real.sin (Real.pi - (A + B)) <
          Real.cos C₀ / Real.sin C₀ := by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, hcot_C₀]
      dsimp [u]
      have hpos_term : 0 < ρ * Real.sin B / Real.sin A / Real.sin (A + B) := by positivity
      have hsplit :
          (ρ * Real.sin B / Real.sin A - Real.cos (A + B)) / Real.sin (A + B) =
            ρ * Real.sin B / Real.sin A / Real.sin (A + B) +
              (-Real.cos (A + B)) / Real.sin (A + B) := by
        ring
      linarith
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hcot_bound
      exact lt_irrefl _ hcot_bound
    · have hanti := strictAntiOn_cot_Ioo
        ⟨by linarith, by linarith⟩ ⟨hC₀_pos, hC₀_lt_pi⟩ hgt
      linarith
  refine ⟨C₀, ⟨⟨hC₀_pos, hC₀_lt_sub⟩, hratio_C₀⟩, ?_⟩
  rintro C ⟨hC_mem, hC_eq⟩
  have hC_pi : C ∈ Set.Ioo 0 Real.pi := ⟨hC_mem.1, by linarith [hC_mem.2]⟩
  have hC₀_pi : C₀ ∈ Set.Ioo 0 Real.pi := ⟨hC₀_pos, hC₀_lt_pi⟩
  exact (strictAntiOn_transversalRatio hA hB hAB).injOn hC_pi hC₀_pi (hC_eq.trans hratio_C₀.symm)

/-! ### Geometric realization of three concurrent lines meeting a transversal -/

/-- The unit direction vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPt2 (Real.cos θ) (Real.sin θ)

@[simp]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitDir, Fin.sum_univ_two, mkPt2_zero, mkPt2_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem inner_unitDir (θ₁ θ₂ : ℝ) :
    @inner ℝ _ _ (unitDir θ₁) (unitDir θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [unitDir, dotProduct, Fin.sum_univ_two, star_trivial, mkPt2_zero, mkPt2_one]
  rw [Real.cos_sub]
  ring

/-- The intersection of the line through apex `P` at direction angle `φ + α` with the
transversal line parallel to `unitDir φ` at signed normal offset `h` from `P`. -/
noncomputable def rayTransversalPt (P : EuclideanSpace ℝ (Fin 2)) (φ h α : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  P + (h / Real.sin α) • unitDir (φ + α)

@[simp]
theorem unitDir_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := by
  simp [unitDir]

@[simp]
theorem unitDir_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := by
  simp [unitDir]

@[simp]
theorem rayTransversalPt_zero (P : EuclideanSpace ℝ (Fin 2)) (φ h α : ℝ) :
    rayTransversalPt P φ h α 0 = P 0 + h / Real.sin α * Real.cos (φ + α) := by
  simp [rayTransversalPt, unitDir]

@[simp]
theorem rayTransversalPt_one (P : EuclideanSpace ℝ (Fin 2)) (φ h α : ℝ) :
    rayTransversalPt P φ h α 1 = P 1 + h / Real.sin α * Real.sin (φ + α) := by
  simp [rayTransversalPt, unitDir]

theorem rayTransversalPt_mem_rayLine (P : EuclideanSpace ℝ (Fin 2)) (φ h α : ℝ) :
    rayTransversalPt P φ h α ∈ lineOfPointAngle P (φ + α) := by
  rw [mem_lineOfPointAngle_iff]
  simp only [rayTransversalPt, unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkPt2_zero, mkPt2_one]
  ring

theorem rayTransversalPt_normal_offset (P : EuclideanSpace ℝ (Fin 2)) (φ h α : ℝ)
    (hs : Real.sin α ≠ 0) :
    (rayTransversalPt P φ h α 1 - P 1) * Real.cos φ -
      (rayTransversalPt P φ h α 0 - P 0) * Real.sin φ = h := by
  simp only [rayTransversalPt, unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkPt2_zero, mkPt2_one]
  have htrig :
      Real.sin (φ + α) * Real.cos φ - Real.cos (φ + α) * Real.sin φ = Real.sin α := by
    rw [← Real.sin_sub, add_sub_cancel_left]
  calc
    (P 1 + h / Real.sin α * Real.sin (φ + α) - P 1) * Real.cos φ -
        (P 0 + h / Real.sin α * Real.cos (φ + α) - P 0) * Real.sin φ
        = h / Real.sin α * (Real.sin (φ + α) * Real.cos φ - Real.cos (φ + α) * Real.sin φ) := by
          ring
    _ = h / Real.sin α * Real.sin α := by rw [htrig]
    _ = h := by field_simp [hs]

theorem rayTransversalPt_mem_transversal {P P₀ : EuclideanSpace ℝ (Fin 2)} {φ h α : ℝ}
    (hP₀ : (P₀ 1 - P 1) * Real.cos φ - (P₀ 0 - P 0) * Real.sin φ = h)
    (hs : Real.sin α ≠ 0) :
    rayTransversalPt P φ h α ∈ lineOfPointAngle P₀ φ := by
  rw [mem_lineOfPointAngle_iff]
  have hq := rayTransversalPt_normal_offset P φ h α hs
  linarith

theorem rayTransversalPt_sub (P : EuclideanSpace ℝ (Fin 2)) (φ h α₁ α₂ : ℝ)
    (hs₁ : Real.sin α₁ ≠ 0) (hs₂ : Real.sin α₂ ≠ 0) :
    rayTransversalPt P φ h α₁ - rayTransversalPt P φ h α₂ =
      (h * (Real.cos α₁ / Real.sin α₁ - Real.cos α₂ / Real.sin α₂)) • unitDir φ := by
  ext i
  fin_cases i
  · change (rayTransversalPt P φ h α₁ - rayTransversalPt P φ h α₂) 0 =
      ((h * (Real.cos α₁ / Real.sin α₁ - Real.cos α₂ / Real.sin α₂)) • unitDir φ) 0
    simp only [rayTransversalPt, unitDir, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mkPt2_zero]
    rw [Real.cos_add, Real.cos_add]
    field_simp [hs₁, hs₂]
    ring
  · change (rayTransversalPt P φ h α₁ - rayTransversalPt P φ h α₂) 1 =
      ((h * (Real.cos α₁ / Real.sin α₁ - Real.cos α₂ / Real.sin α₂)) • unitDir φ) 1
    simp only [rayTransversalPt, unitDir, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mkPt2_one]
    rw [Real.sin_add, Real.sin_add]
    field_simp [hs₁, hs₂]
    ring

theorem dist_rayTransversalPt (P : EuclideanSpace ℝ (Fin 2)) (φ h α₁ α₂ : ℝ)
    (hs₁ : Real.sin α₁ ≠ 0) (hs₂ : Real.sin α₂ ≠ 0) :
    dist (rayTransversalPt P φ h α₁) (rayTransversalPt P φ h α₂) =
      |h * (Real.sin (α₂ - α₁) / (Real.sin α₁ * Real.sin α₂))| := by
  rw [dist_eq_norm, rayTransversalPt_sub P φ h α₁ α₂ hs₁ hs₂, norm_smul, norm_unitDir, mul_one,
    Real.norm_eq_abs]
  congr 2
  rw [Real.sin_sub]
  field_simp [hs₁, hs₂]

/-- Geometric realization of the Fig. 3 Sine-Law identity (`main.tex:345-347`): for any apex `P`,
any transversal angle `φ` at signed offset `h ≠ 0`, and positive angles `A, B, C` with
`A + B + C < π`, the Euclidean distance ratio of the three transversal intersections equals
`transversalRatio A B C`. -/
theorem dist_ratio_rayTransversalPt_eq_transversalRatio
    (P : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) {h A B C : ℝ}
    (hh : h ≠ 0) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C < Real.pi) :
    dist (rayTransversalPt P φ h C) (rayTransversalPt P φ h (C + A)) /
      dist (rayTransversalPt P φ h (C + A)) (rayTransversalPt P φ h (C + A + B)) =
      transversalRatio A B C := by
  have hsC : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC (by linarith)
  have hsCA : 0 < Real.sin (C + A) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsCAB : 0 < Real.sin (C + A + B) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  rw [dist_rayTransversalPt P φ h C (C + A) hsC.ne' hsCA.ne',
    dist_rayTransversalPt P φ h (C + A) (C + A + B) hsCA.ne' hsCAB.ne']
  have h1 : C + A - C = A := by ring
  have h2 : C + A + B - (C + A) = B := by ring
  rw [h1, h2, abs_mul, abs_mul]
  have hp1 : 0 < Real.sin A / (Real.sin C * Real.sin (C + A)) := by positivity
  have hp2 : 0 < Real.sin B / (Real.sin (C + A) * Real.sin (C + A + B)) := by positivity
  rw [abs_of_pos hp1, abs_of_pos hp2]
  have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
  have hcomm : C + A + B = A + B + C := by ring
  rw [hcomm]
  unfold transversalRatio
  field_simp [habs, hsC.ne', hsCA.ne', hsCAB.ne', hsB.ne']

/-- The Euclidean angle at apex `P` between two transversal intersection points at relative angles
`α₁ < α₂` in `(0, π)` equals `α₂ - α₁`. -/
theorem euclideanAngle_rayTransversalPt
    (P : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) {h α₁ α₂ : ℝ}
    (hh : h ≠ 0) (hα₁ : α₁ ∈ Set.Ioo 0 Real.pi) (hα₂ : α₂ ∈ Set.Ioo 0 Real.pi)
    (hlt : α₁ < α₂) :
    EuclideanGeometry.angle (rayTransversalPt P φ h α₁) P (rayTransversalPt P φ h α₂) =
      α₂ - α₁ := by
  have hs₁ : 0 < Real.sin α₁ := Real.sin_pos_of_pos_of_lt_pi hα₁.1 hα₁.2
  have hs₂ : 0 < Real.sin α₂ := Real.sin_pos_of_pos_of_lt_pi hα₂.1 hα₂.2
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
  simp only [rayTransversalPt, vsub_eq_sub, add_sub_cancel_left]
  rw [inner_smul_left, inner_smul_right, norm_smul, norm_smul, norm_unitDir, mul_one,
    norm_unitDir, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, inner_unitDir]
  have hdiff : φ + α₁ - (φ + α₂) = -(α₂ - α₁) := by ring
  rw [hdiff, Real.cos_neg]
  have hsign : (h / Real.sin α₁) * (h / Real.sin α₂) =
      |h / Real.sin α₁| * |h / Real.sin α₂| := by
    rw [← abs_mul]
    exact (abs_of_pos (by
      have hsq : 0 < h * h := mul_self_pos.mpr hh
      have : (h / Real.sin α₁) * (h / Real.sin α₂) = (h * h) / (Real.sin α₁ * Real.sin α₂) := by
        ring
      rw [this]
      positivity)).symm
  have hden : |h / Real.sin α₁| * |h / Real.sin α₂| ≠ 0 := by
    have h1 : h / Real.sin α₁ ≠ 0 := div_ne_zero hh hs₁.ne'
    have h2 : h / Real.sin α₂ ≠ 0 := div_ne_zero hh hs₂.ne'
    exact mul_ne_zero (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)
  have hsimp :
      starRingEnd ℝ (h / Real.sin α₁) * ((h / Real.sin α₂) * Real.cos (α₂ - α₁)) /
        (|h / Real.sin α₁| * |h / Real.sin α₂|) = Real.cos (α₂ - α₁) := by
    simp only [conj_trivial]
    rw [← mul_assoc, hsign]
    field_simp [hden]
  rw [hsimp]
  exact Real.arccos_cos (by linarith) (by linarith [hα₁.1, hα₂.2])

/-- Relative-angle determination (`main.tex:390-391`): for any `SixLineConfig`, its length ratio
equals `transversalRatio cfg.angleB1 cfg.angleB2 cfg.angleL4`, and therefore any two
`SixLineConfig`s with the same `(angleB1, angleB2, lengthRatio)` must have the exact same
relative angles between `L` and `L₄, L₅, L₆`. -/
theorem SixLineConfig.lengthRatio_eq_transversalRatio (cfg : SixLineConfig) :
    cfg.storedCode.lengthRatio = transversalRatio cfg.angleB1 cfg.angleB2 cfg.angleL4 := by
  rw [SixLineConfig.storedCode_lengthRatio]
  set P := cfg.apexBCode.toPt
  set P₀ := cfg.transversalPtCode.toPt
  set φ := cfg.transversalAngle
  set h : ℝ := (P₀ 1 - P 1) * Real.cos φ - (P₀ 0 - P 0) * Real.sin φ
  have hh : h ≠ 0 := by
    intro hzero
    apply cfg.apexB_not_mem_transversal
    rw [mem_lineOfPointAngle_iff]
    dsimp [h] at hzero
    linarith
  have hpt_eq : ∀ (q : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      q ∈ lineOfPointAngle P₀ φ →
      q ∈ lineOfPointSlope P (Real.tan (φ + α)) →
      Real.cos (φ + α) ≠ 0 →
      Real.sin α ≠ 0 →
      q = rayTransversalPt P φ h α := by
    intro q α hqL hqR hcos hs
    rw [mem_lineOfPointAngle_iff] at hqL
    rw [← lineOfPointAngle_eq_lineOfPointSlope hcos, mem_lineOfPointAngle_iff] at hqR
    have hqN : (q 1 - P 1) * Real.cos φ - (q 0 - P 0) * Real.sin φ = h := by
      dsimp [h]; linarith
    have hdx : (q 0 - P 0) * Real.sin α = h * Real.cos (φ + α) := by
      have hid : Real.sin (φ + α) * Real.cos φ - Real.cos (φ + α) * Real.sin φ = Real.sin α := by
        rw [← Real.sin_sub, add_sub_cancel_left]
      calc
        (q 0 - P 0) * Real.sin α
            = (q 0 - P 0) * Real.sin (φ + α) * Real.cos φ -
                (q 0 - P 0) * Real.sin φ * Real.cos (φ + α) := by rw [← hid]; ring
        _ = (q 1 - P 1) * Real.cos (φ + α) * Real.cos φ -
                (q 0 - P 0) * Real.sin φ * Real.cos (φ + α) := by rw [← hqR]
        _ = ((q 1 - P 1) * Real.cos φ - (q 0 - P 0) * Real.sin φ) * Real.cos (φ + α) := by ring
        _ = h * Real.cos (φ + α) := by rw [hqN]
    have hdy : (q 1 - P 1) * Real.sin α = h * Real.sin (φ + α) := by
      have hid : Real.sin (φ + α) * Real.cos φ - Real.cos (φ + α) * Real.sin φ = Real.sin α := by
        rw [← Real.sin_sub, add_sub_cancel_left]
      calc
        (q 1 - P 1) * Real.sin α
            = (q 1 - P 1) * Real.cos φ * Real.sin (φ + α) -
                (q 1 - P 1) * Real.cos (φ + α) * Real.sin φ := by rw [← hid]; ring
        _ = (q 1 - P 1) * Real.cos φ * Real.sin (φ + α) -
                (q 0 - P 0) * Real.sin (φ + α) * Real.sin φ := by rw [hqR]
        _ = ((q 1 - P 1) * Real.cos φ - (q 0 - P 0) * Real.sin φ) * Real.sin (φ + α) := by ring
        _ = h * Real.sin (φ + α) := by rw [hqN]
    ext i
    fin_cases i
    · change q 0 = rayTransversalPt P φ h α 0
      simp only [rayTransversalPt_zero]
      have hx : q 0 - P 0 = h / Real.sin α * Real.cos (φ + α) := by
        field_simp [hs]; linarith
      linarith
    · change q 1 = rayTransversalPt P φ h α 1
      simp only [rayTransversalPt_one]
      have hy : q 1 - P 1 = h / Real.sin α * Real.sin (φ + α) := by
        field_simp [hs]; linarith
      linarith
  have hsC : Real.sin cfg.angleL4 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi cfg.angleL4_pos (by linarith [cfg.angleB1_pos, cfg.angleB2_pos,
      cfg.angle_sum_lt_pi])).ne'
  have hsCB1 : Real.sin (cfg.angleL4 + cfg.angleB1) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [cfg.angleL4_pos, cfg.angleB1_pos])
      (by linarith [cfg.angleB2_pos, cfg.angle_sum_lt_pi])).ne'
  have hsCB12 : Real.sin (cfg.angleL4 + cfg.angleB1 + cfg.angleB2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [cfg.angleL4_pos, cfg.angleB1_pos, cfg.angleB2_pos])
      cfg.angle_sum_lt_pi).ne'
  have ha : cfg.ptA = rayTransversalPt P φ h cfg.angleL4 :=
    hpt_eq cfg.ptA cfg.angleL4 cfg.ptA_mem_transversal
      (cfg.slope3_eq ▸ cfg.ptA_mem_L4) cfg.cos_L4_ne_zero hsC
  have hb : cfg.ptB = rayTransversalPt P φ h (cfg.angleL4 + cfg.angleB1) := by
    have hassoc : φ + (cfg.angleL4 + cfg.angleB1) = φ + cfg.angleL4 + cfg.angleB1 := by ring
    exact hpt_eq cfg.ptB (cfg.angleL4 + cfg.angleB1) cfg.ptB_mem_transversal
      (by rw [hassoc, ← cfg.slope4_eq]; exact cfg.ptB_mem_L5)
      (by rw [hassoc]; exact cfg.cos_L5_ne_zero) hsCB1
  have hc : cfg.ptC = rayTransversalPt P φ h (cfg.angleL4 + cfg.angleB1 + cfg.angleB2) := by
    have hassoc :
        φ + (cfg.angleL4 + cfg.angleB1 + cfg.angleB2) =
          φ + cfg.angleL4 + cfg.angleB1 + cfg.angleB2 := by ring
    exact hpt_eq cfg.ptC (cfg.angleL4 + cfg.angleB1 + cfg.angleB2) cfg.ptC_mem_transversal
      (by rw [hassoc, ← cfg.slope5_eq]; exact cfg.ptC_mem_L6)
      (by rw [hassoc]; exact cfg.cos_L6_ne_zero) hsCB12
  rw [ha, hb, hc]
  exact dist_ratio_rayTransversalPt_eq_transversalRatio P φ hh cfg.angleB1_pos cfg.angleB2_pos
    cfg.angleL4_pos (by linarith [cfg.angle_sum_lt_pi])

/-- Uniqueness of relative angles from `(b₁, b₂, length(a, b) / length(b, c))`
(`main.tex:390-391`). -/
theorem SixLineConfig.relative_angles_determined {c₁ c₂ : SixLineConfig}
    (hb1 : c₁.angleB1 = c₂.angleB1) (hb2 : c₁.angleB2 = c₂.angleB2)
    (hr : c₁.storedCode.lengthRatio = c₂.storedCode.lengthRatio) :
    c₁.angleL4 = c₂.angleL4 := by
  have h1 := c₁.lengthRatio_eq_transversalRatio
  have h2 := c₂.lengthRatio_eq_transversalRatio
  rw [hb1, hb2] at h1
  have heq : transversalRatio c₂.angleB1 c₂.angleB2 c₁.angleL4 =
      transversalRatio c₂.angleB1 c₂.angleB2 c₂.angleL4 := by
    linarith
  have hanti := strictAntiOn_transversalRatio c₂.angleB1_pos c₂.angleB2_pos
    (by linarith [c₂.angleL4_pos, c₂.angle_sum_lt_pi])
  exact hanti.injOn
    ⟨c₁.angleL4_pos, by linarith [c₁.angleB1_pos, c₁.angleB2_pos, c₁.angle_sum_lt_pi]⟩
    ⟨c₂.angleL4_pos, by linarith [c₂.angleB1_pos, c₂.angleB2_pos, c₂.angle_sum_lt_pi]⟩
    heq

/-! ### Existence of matching transversal direction and combined Fig. 4–5 configuration -/

/-- Existence and uniqueness of a matching transversal angle `φ` (allowing vertical lines when
`φ = -π / 2`) for any two oppositely ordered triples of finite slopes `m₁ < m₂ < m₃` and
`m₆ < m₅ < m₄` (`main.tex:342-364`, Figs. 1, 2, 4). -/
theorem existsUnique_matching_transversal_angle {m₁ m₂ m₃ m₄ m₅ m₆ : ℝ}
    (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h65 : m₆ < m₅) (h54 : m₅ < m₄) :
    let θ₁ := Real.arctan m₁
    let θ₂ := Real.arctan m₂
    let θ₃ := Real.arctan m₃
    let θ₄ := Real.arctan m₄
    let θ₅ := Real.arctan m₅
    let θ₆ := Real.arctan m₆
    ∃! φ, φ ∈ Set.Ioo (max (θ₃ - Real.pi) (θ₄ - Real.pi)) (min θ₁ θ₆) ∧
      transversalRatio (θ₂ - θ₁) (θ₃ - θ₂) (θ₁ - φ) =
        transversalRatio (θ₄ - θ₅) (θ₅ - θ₆) (φ + Real.pi - θ₄) := by
  intro θ₁ θ₂ θ₃ θ₄ θ₅ θ₆
  have hθ12 : θ₁ < θ₂ := Real.arctan_strictMono h12
  have hθ23 : θ₂ < θ₃ := Real.arctan_strictMono h23
  have hθ65 : θ₆ < θ₅ := Real.arctan_strictMono h65
  have hθ54 : θ₅ < θ₄ := Real.arctan_strictMono h54
  have hmem1 := Real.arctan_mem_Ioo m₁
  have hmem3 := Real.arctan_mem_Ioo m₃
  have hmem4 := Real.arctan_mem_Ioo m₄
  have hmem6 := Real.arctan_mem_Ioo m₆
  set A₁ := θ₂ - θ₁
  set B₁ := θ₃ - θ₂
  set A₂ := θ₄ - θ₅
  set B₂ := θ₅ - θ₆
  have hA₁ : 0 < A₁ := by linarith
  have hB₁ : 0 < B₁ := by linarith
  have hAB₁ : A₁ + B₁ < Real.pi := by dsimp [A₁, B₁]; linarith [hmem1.1, hmem3.2]
  have hA₂ : 0 < A₂ := by linarith
  have hB₂ : 0 < B₂ := by linarith
  have hAB₂ : A₂ + B₂ < Real.pi := by dsimp [A₂, B₂]; linarith [hmem6.1, hmem4.2]
  set lo := max (θ₃ - Real.pi) (θ₄ - Real.pi)
  set hi := min θ₁ θ₆
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith [hmem1.1, hmem3.2], by linarith [hmem6.1, hmem3.2]⟩,
      ⟨by linarith [hmem1.1, hmem4.2], by linarith [hmem6.1, hmem4.2]⟩⟩
  set g : ℝ → ℝ := fun φ ↦
    transversalRatio A₁ B₁ (θ₁ - φ) - transversalRatio A₂ B₂ (φ + Real.pi - θ₄)
  have hg_mono : StrictMonoOn g (Set.Ioo lo hi) := by
    intro φ₁ hφ₁ φ₂ hφ₂ hlt
    have h1 : transversalRatio A₁ B₁ (θ₁ - φ₁) < transversalRatio A₁ B₁ (θ₁ - φ₂) := by
      have h1a : θ₁ - φ₂ ∈ Set.Ioo 0 Real.pi := by
        refine ⟨by linarith [hφ₂.2, min_le_left θ₁ θ₆], ?_⟩
        have : θ₃ - Real.pi < φ₂ := lt_of_le_of_lt (le_max_left _ _) hφ₂.1
        linarith
      have h1b : θ₁ - φ₁ ∈ Set.Ioo 0 Real.pi := by
        refine ⟨by linarith [hφ₁.2, min_le_left θ₁ θ₆], ?_⟩
        have : θ₃ - Real.pi < φ₁ := lt_of_le_of_lt (le_max_left _ _) hφ₁.1
        linarith
      exact strictAntiOn_transversalRatio hA₁ hB₁ hAB₁ h1a h1b (by linarith)
    have h2 :
        transversalRatio A₂ B₂ (φ₂ + Real.pi - θ₄) <
          transversalRatio A₂ B₂ (φ₁ + Real.pi - θ₄) := by
      have h2a : φ₁ + Real.pi - θ₄ ∈ Set.Ioo 0 Real.pi := by
        refine ⟨by linarith [le_max_right (θ₃ - Real.pi) (θ₄ - Real.pi), hφ₁.1], ?_⟩
        have : φ₁ < θ₆ := lt_of_lt_of_le hφ₁.2 (min_le_right _ _)
        linarith
      have h2b : φ₂ + Real.pi - θ₄ ∈ Set.Ioo 0 Real.pi := by
        refine ⟨by linarith [le_max_right (θ₃ - Real.pi) (θ₄ - Real.pi), hφ₂.1], ?_⟩
        have : φ₂ < θ₆ := lt_of_lt_of_le hφ₂.2 (min_le_right _ _)
        linarith
      exact strictAntiOn_transversalRatio hA₂ hB₂ hAB₂ h2a h2b (by linarith)
    dsimp [g]
    linarith
  -- Find a point `a ∈ (lo, hi)` with `g a < 0` and `b ∈ (lo, hi)` with `0 < g b`.
  have hex_neg : ∃ a ∈ Set.Ioo lo hi, g a < 0 := by
    have hlt_or : θ₃ ≤ θ₄ ∨ θ₄ < θ₃ := le_or_gt θ₃ θ₄
    rcases hlt_or with h34 | h43
    · -- `lo = θ₄ - π`: as `φ → lo⁺`, `f₂ → +∞` while `f₁` stays bounded above on `(lo, m]`.
      set mid := (lo + hi) / 2
      have hlo_eq : lo = θ₄ - Real.pi := max_eq_right (by linarith)
      have hmid_mem : mid ∈ Set.Ioo lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      set M : ℝ := transversalRatio A₁ B₁ (θ₁ - mid) + 1
      have hM_pos : 0 < M := by
        have hpos := transversalRatio_pos (C := θ₁ - mid) hA₁ hB₁
          (by linarith [hmid_mem.2, min_le_left θ₁ θ₆])
          (by
            have : θ₃ - Real.pi < mid := lt_of_le_of_lt (le_max_left _ _) hmid_mem.1
            dsimp [A₁, B₁]; linarith)
        dsimp [M]; linarith
      obtain ⟨C₂, ⟨hC₂_mem, hC₂_eq⟩, _⟩ :=
        existsUnique_angle_of_transversalRatio hA₂ hB₂ hAB₂ hM_pos
      set a := min mid (lo + C₂ / 2)
      have hC₂_pos : 0 < C₂ := hC₂_mem.1
      have ha_lo : lo < a := lt_min hmid_mem.1 (by linarith)
      have ha_le_mid : a ≤ mid := min_le_left _ _
      have ha_hi : a < hi := lt_of_le_of_lt ha_le_mid hmid_mem.2
      have ha_lt_C₂ : a + Real.pi - θ₄ < C₂ := by
        have : a ≤ lo + C₂ / 2 := min_le_right _ _
        linarith
      have hf2_gt : M < transversalRatio A₂ B₂ (a + Real.pi - θ₄) := by
        rw [← hC₂_eq]
        exact strictAntiOn_transversalRatio hA₂ hB₂ hAB₂
          ⟨by linarith, by linarith [hC₂_mem.2]⟩
          ⟨hC₂_mem.1, by linarith [hC₂_mem.2]⟩
          ha_lt_C₂
      have hf1_le : transversalRatio A₁ B₁ (θ₁ - a) ≤ transversalRatio A₁ B₁ (θ₁ - mid) := by
        rcases eq_or_lt_of_le ha_le_mid with heq | hlt_m
        · rw [heq]
        · exact le_of_lt (strictAntiOn_transversalRatio hA₁ hB₁ hAB₁
            ⟨by linarith [hmid_mem.2, min_le_left θ₁ θ₆],
              by have : θ₃ - Real.pi < mid := lt_of_le_of_lt (le_max_left _ _) hmid_mem.1
                 linarith⟩
            ⟨by linarith [ha_hi, min_le_left θ₁ θ₆],
              by have : θ₃ - Real.pi < a := lt_of_le_of_lt (le_max_left _ _) ha_lo
                 linarith⟩
            (by linarith))
      exact ⟨a, ⟨ha_lo, ha_hi⟩, by dsimp [g, M] at *; linarith⟩
    · -- `lo = θ₃ - π > θ₄ - π`: as `φ → lo⁺`, `f₁ → 0` while `f₂` stays bounded below.
      set mid := (lo + hi) / 2
      have hlo_eq : lo = θ₃ - Real.pi := max_eq_left (by linarith)
      have hmid_mem : mid ∈ Set.Ioo lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      set mVal : ℝ := transversalRatio A₂ B₂ (mid + Real.pi - θ₄) / 2
      have hmVal_pos : 0 < mVal := by
        have hpos := transversalRatio_pos (C := mid + Real.pi - θ₄) hA₂ hB₂
          (by have : θ₄ - Real.pi < mid := lt_of_le_of_lt (le_max_right _ _) hmid_mem.1
              linarith)
          (by have : mid < θ₆ := lt_of_lt_of_le hmid_mem.2 (min_le_right _ _)
              dsimp [A₂, B₂]; linarith)
        dsimp [mVal]; positivity
      obtain ⟨C₁, ⟨hC₁_mem, hC₁_eq⟩, _⟩ :=
        existsUnique_angle_of_transversalRatio hA₁ hB₁ hAB₁ hmVal_pos
      have hgap : 0 < (Real.pi - (A₁ + B₁)) - C₁ := by linarith [hC₁_mem.2]
      set a := min mid (lo + ((Real.pi - (A₁ + B₁)) - C₁) / 2)
      have ha_lo : lo < a := lt_min hmid_mem.1 (by linarith)
      have ha_le_mid : a ≤ mid := min_le_left _ _
      have ha_hi : a < hi := lt_of_le_of_lt ha_le_mid hmid_mem.2
      have hC₁_lt : C₁ < θ₁ - a := by
        have : a ≤ lo + ((Real.pi - (A₁ + B₁)) - C₁) / 2 := min_le_right _ _
        dsimp [A₁, B₁] at this ⊢
        linarith
      have hf1_lt : transversalRatio A₁ B₁ (θ₁ - a) < mVal := by
        rw [← hC₁_eq]
        exact strictAntiOn_transversalRatio hA₁ hB₁ hAB₁
          ⟨hC₁_mem.1, by linarith [hC₁_mem.2]⟩
          ⟨by linarith [ha_hi, min_le_left θ₁ θ₆], by linarith⟩
          hC₁_lt
      have hf2_ge : transversalRatio A₂ B₂ (mid + Real.pi - θ₄) ≤
          transversalRatio A₂ B₂ (a + Real.pi - θ₄) := by
        rcases eq_or_lt_of_le ha_le_mid with heq | hlt_m
        · rw [heq]
        · exact le_of_lt (strictAntiOn_transversalRatio hA₂ hB₂ hAB₂
            ⟨by have : θ₄ - Real.pi < a := lt_of_le_of_lt (le_max_right _ _) ha_lo
                linarith,
              by have : a < θ₆ := lt_of_lt_of_le ha_hi (min_le_right _ _)
                 linarith⟩
            ⟨by have : θ₄ - Real.pi < mid := lt_of_le_of_lt (le_max_right _ _) hmid_mem.1
                linarith,
              by have : mid < θ₆ := lt_of_lt_of_le hmid_mem.2 (min_le_right _ _)
                 linarith⟩
            (by linarith))
      exact ⟨a, ⟨ha_lo, ha_hi⟩, by dsimp [g, mVal] at *; linarith⟩
  have hex_pos : ∃ b ∈ Set.Ioo lo hi, 0 < g b := by
    have hlt_or : θ₁ ≤ θ₆ ∨ θ₆ < θ₁ := le_or_gt θ₁ θ₆
    rcases hlt_or with h16 | h61
    · -- `hi = θ₁`: as `φ → hi⁻`, `f₁ → +∞` while `f₂` stays bounded above by `f₂(mid)`.
      set mid := (lo + hi) / 2
      have hhi_eq : hi = θ₁ := min_eq_left h16
      have hmid_mem : mid ∈ Set.Ioo lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      set M : ℝ := transversalRatio A₂ B₂ (mid + Real.pi - θ₄) + 1
      have hM_pos : 0 < M := by
        have hpos := transversalRatio_pos (C := mid + Real.pi - θ₄) hA₂ hB₂
          (by have : θ₄ - Real.pi < mid := lt_of_le_of_lt (le_max_right _ _) hmid_mem.1
              linarith)
          (by have : mid < θ₆ := lt_of_lt_of_le hmid_mem.2 (min_le_right _ _)
              dsimp [A₂, B₂]; linarith)
        dsimp [M]; linarith
      obtain ⟨C₁, ⟨hC₁_mem, hC₁_eq⟩, _⟩ :=
        existsUnique_angle_of_transversalRatio hA₁ hB₁ hAB₁ hM_pos
      set b := max mid (hi - C₁ / 2)
      have hb_hi : b < hi := max_lt hmid_mem.2 (by linarith [hC₁_mem.1])
      have hb_ge_mid : mid ≤ b := le_max_left _ _
      have hb_lo : lo < b := lt_of_lt_of_le hmid_mem.1 hb_ge_mid
      have hb_lt_C₁ : θ₁ - b < C₁ := by
        have : hi - C₁ / 2 ≤ b := le_max_right _ _
        linarith [hC₁_mem.1]
      have hf1_gt : M < transversalRatio A₁ B₁ (θ₁ - b) := by
        rw [← hC₁_eq]
        exact strictAntiOn_transversalRatio hA₁ hB₁ hAB₁
          ⟨by linarith, by linarith [hC₁_mem.2]⟩
          ⟨hC₁_mem.1, by linarith [hC₁_mem.2]⟩
          hb_lt_C₁
      have hf2_le : transversalRatio A₂ B₂ (b + Real.pi - θ₄) ≤
          transversalRatio A₂ B₂ (mid + Real.pi - θ₄) := by
        rcases eq_or_lt_of_le hb_ge_mid with heq | hlt_m
        · rw [heq]
        · exact le_of_lt (strictAntiOn_transversalRatio hA₂ hB₂ hAB₂
            ⟨by have : θ₄ - Real.pi < mid := lt_of_le_of_lt (le_max_right _ _) hmid_mem.1
                linarith,
              by have : mid < θ₆ := lt_of_lt_of_le hmid_mem.2 (min_le_right _ _)
                 linarith⟩
            ⟨by have : θ₄ - Real.pi < b := lt_of_le_of_lt (le_max_right _ _) hb_lo
                linarith,
              by have : b < θ₆ := lt_of_lt_of_le hb_hi (min_le_right _ _)
                 linarith⟩
            (by linarith))
      exact ⟨b, ⟨hb_lo, hb_hi⟩, by dsimp [g, M] at *; linarith⟩
    · -- `hi = θ₆ < θ₁`: as `φ → hi⁻`, `f₂ → 0` while `f₁ ≥ f₁(mid) > 0`.
      set mid := (lo + hi) / 2
      have hhi_eq : hi = θ₆ := min_eq_right (le_of_lt h61)
      have hmid_mem : mid ∈ Set.Ioo lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      set mVal : ℝ := transversalRatio A₁ B₁ (θ₁ - mid) / 2
      have hmVal_pos : 0 < mVal := by
        have hpos := transversalRatio_pos (C := θ₁ - mid) hA₁ hB₁
          (by linarith [hmid_mem.2, min_le_left θ₁ θ₆])
          (by have : θ₃ - Real.pi < mid := lt_of_le_of_lt (le_max_left _ _) hmid_mem.1
              dsimp [A₁, B₁]; linarith)
        dsimp [mVal]; positivity
      obtain ⟨C₂, ⟨hC₂_mem, hC₂_eq⟩, _⟩ :=
        existsUnique_angle_of_transversalRatio hA₂ hB₂ hAB₂ hmVal_pos
      have hgap : 0 < (Real.pi - (A₂ + B₂)) - C₂ := by linarith [hC₂_mem.2]
      set b := max mid (hi - ((Real.pi - (A₂ + B₂)) - C₂) / 2)
      have hb_hi : b < hi := max_lt hmid_mem.2 (by linarith)
      have hb_ge_mid : mid ≤ b := le_max_left _ _
      have hb_lo : lo < b := lt_of_lt_of_le hmid_mem.1 hb_ge_mid
      have hC₂_lt : C₂ < b + Real.pi - θ₄ := by
        have : hi - ((Real.pi - (A₂ + B₂)) - C₂) / 2 ≤ b := le_max_right _ _
        dsimp [A₂, B₂] at this ⊢
        linarith
      have hf2_lt : transversalRatio A₂ B₂ (b + Real.pi - θ₄) < mVal := by
        rw [← hC₂_eq]
        exact strictAntiOn_transversalRatio hA₂ hB₂ hAB₂
          ⟨hC₂_mem.1, by linarith [hC₂_mem.2]⟩
          ⟨by have : θ₄ - Real.pi < b := lt_of_le_of_lt (le_max_right _ _) hb_lo
              linarith, by linarith⟩
          hC₂_lt
      have hf1_ge : transversalRatio A₁ B₁ (θ₁ - mid) ≤
          transversalRatio A₁ B₁ (θ₁ - b) := by
        rcases eq_or_lt_of_le hb_ge_mid with heq | hlt_m
        · rw [heq]
        · exact le_of_lt (strictAntiOn_transversalRatio hA₁ hB₁ hAB₁
            ⟨by linarith [hb_hi, min_le_left θ₁ θ₆],
              by have : θ₃ - Real.pi < b := lt_of_le_of_lt (le_max_left _ _) hb_lo
                 linarith⟩
            ⟨by linarith [hmid_mem.2, min_le_left θ₁ θ₆],
              by have : θ₃ - Real.pi < mid := lt_of_le_of_lt (le_max_left _ _) hmid_mem.1
                 linarith⟩
            (by linarith))
      exact ⟨b, ⟨hb_lo, hb_hi⟩, by dsimp [g, mVal] at *; linarith⟩
  obtain ⟨a, ha_mem, ha_neg⟩ := hex_neg
  obtain ⟨b, hb_mem, hb_pos⟩ := hex_pos
  have hab : a ≤ b := by
    by_contra hgt
    push Not at hgt
    have := hg_mono hb_mem ha_mem hgt
    linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have hsub : Set.Icc a b ⊆ Set.Ioo lo hi := fun φ hφ ↦
      ⟨lt_of_lt_of_le ha_mem.1 hφ.1, lt_of_le_of_lt hφ.2 hb_mem.2⟩
    have hc1 : ContinuousOn (fun φ ↦ transversalRatio A₁ B₁ (θ₁ - φ)) (Set.Icc a b) := by
      unfold transversalRatio
      refine ContinuousOn.div ?_ ?_ ?_
      · exact continuousOn_const.mul
          (Real.continuous_sin.comp
            (continuous_const.add (continuous_const.sub continuous_id))).continuousOn
      · exact continuousOn_const.mul
          (Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
      · intro φ hφ
        have hmem := hsub hφ
        have hsB₁ : Real.sin B₁ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hB₁ (by linarith)).ne'
        have hsC₁ : Real.sin (θ₁ - φ) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.2, min_le_left θ₁ θ₆])
            (by have : θ₃ - Real.pi < φ := lt_of_le_of_lt (le_max_left _ _) hmem.1
                linarith)).ne'
        exact mul_ne_zero hsB₁ hsC₁
    have hc2 : ContinuousOn (fun φ ↦ transversalRatio A₂ B₂ (φ + Real.pi - θ₄)) (Set.Icc a b) := by
      unfold transversalRatio
      refine ContinuousOn.div ?_ ?_ ?_
      · exact continuousOn_const.mul
          (Real.continuous_sin.comp (continuous_const.add
            ((continuous_id.add continuous_const).sub continuous_const))).continuousOn
      · exact continuousOn_const.mul
          (Real.continuous_sin.comp
            ((continuous_id.add continuous_const).sub continuous_const)).continuousOn
      · intro φ hφ
        have hmem := hsub hφ
        have hsB₂ : Real.sin B₂ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hB₂ (by linarith)).ne'
        have hsC₂ : Real.sin (φ + Real.pi - θ₄) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi
            (by have : θ₄ - Real.pi < φ := lt_of_le_of_lt (le_max_right _ _) hmem.1
                linarith)
            (by have : φ < θ₆ := lt_of_lt_of_le hmem.2 (min_le_right _ _)
                linarith)).ne'
        exact mul_ne_zero hsB₂ hsC₂
    exact hc1.sub hc2
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
  obtain ⟨φ₀, hφ₀_icc, hφ₀_zero⟩ := intermediate_value_Icc hab hg_cont hzero_mem
  have hφ₀_mem : φ₀ ∈ Set.Ioo lo hi :=
    ⟨lt_of_lt_of_le ha_mem.1 hφ₀_icc.1, lt_of_le_of_lt hφ₀_icc.2 hb_mem.2⟩
  refine ⟨φ₀, ⟨hφ₀_mem, sub_eq_zero.mp hφ₀_zero⟩, ?_⟩
  rintro φ ⟨hφ_mem, hφ_eq⟩
  exact hg_mono.injOn hφ_mem hφ₀_mem (by dsimp [g]; linarith)

/-- Positive homothety around `A = (0, 0)` (Fig. 5, `main.tex:375-376`): scaling `B, a, b, c, L`
by `λ > 0` preserves all six slopes, angles, and length ratios, and allows choosing a rational
coordinate on `B` and a rational coordinate on `L`. -/
theorem exists_rationalCoordPoint_on_line (p : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    ∃ r : RationalCoordPoint, r.toPt ∈ lineOfPointAngle p φ := by
  by_cases hcos : Real.cos φ = 0
  · have hsin : Real.sin φ ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq φ
      rw [hs, hcos] at this
      norm_num at this
    refine ⟨⟨.yRational, 0, p 0⟩, ?_⟩
    rw [mem_lineOfPointAngle_iff]
    simp [hcos]
  · refine ⟨⟨.xRational, 0, p 1 - p 0 * (Real.sin φ / Real.cos φ)⟩, ?_⟩
    rw [mem_lineOfPointAngle_iff]
    simp only [RationalCoordPoint.toPt_xRational, Rat.cast_zero, mkPt2_zero, mkPt2_one]
    field_simp [hcos]
    ring

/-- Given any nonzero apex `B ≠ 0`, there exists a positive scaling factor `λ > 0` such that
`λ • B` has a rational coordinate (specifically `±1`), realizing Fig. 5 (`main.tex:375-376`). -/
theorem exists_pos_scale_rationalCoordPoint {B : EuclideanSpace ℝ (Fin 2)} (hB : B ≠ 0) :
    ∃ (lam : ℝ) (r : RationalCoordPoint), 0 < lam ∧ r.toPt = lam • B := by
  by_cases hx : B 0 ≠ 0
  · refine ⟨|B 0|⁻¹, ⟨.xRational, if 0 < B 0 then 1 else -1, |B 0|⁻¹ * B 1⟩,
      inv_pos.mpr (abs_pos.mpr hx), ?_⟩
    ext i
    fin_cases i
    · change (RationalCoordPoint.mk .xRational (if 0 < B 0 then 1 else -1) (|B 0|⁻¹ * B 1)).toPt 0
        = (|B 0|⁻¹ • B) 0
      simp only [RationalCoordPoint.toPt_xRational, mkPt2_zero, PiLp.smul_apply, smul_eq_mul]
      split_ifs with hpos
      · rw [abs_of_pos hpos, Rat.cast_one, inv_mul_cancel₀ hpos.ne']
      · have hneg : B 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
        rw [abs_of_neg hneg, Rat.cast_neg, Rat.cast_one]
        field_simp [hneg.ne]
    · simp
  · push Not at hx
    have hy : B 1 ≠ 0 := by
      intro hy0
      apply hB
      ext i
      fin_cases i <;> simp [hx, hy0]
    refine ⟨|B 1|⁻¹, ⟨.yRational, if 0 < B 1 then 1 else -1, |B 1|⁻¹ * B 0⟩,
      inv_pos.mpr (abs_pos.mpr hy), ?_⟩
    ext i
    fin_cases i
    · simp
    · change (RationalCoordPoint.mk .yRational (if 0 < B 1 then 1 else -1) (|B 1|⁻¹ * B 0)).toPt 1
        = (|B 1|⁻¹ • B) 1
      simp only [RationalCoordPoint.toPt_yRational, mkPt2_one, PiLp.smul_apply, smul_eq_mul]
      split_ifs with hpos
      · rw [abs_of_pos hpos, Rat.cast_one, inv_mul_cancel₀ hpos.ne']
      · have hneg : B 1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hy
        rw [abs_of_neg hneg, Rat.cast_neg, Rat.cast_one]
        field_simp [hneg.ne]

/-- Existence of a scaled `SixLineConfig` (Figs. 4–5, `main.tex:363-386`) realizing any two
oppositely ordered triples of finite slopes `m₃ < m₂ < m₁` (through `A = 0`) and
`m₄ < m₅ < m₆` (through `B`): the two triples meet the common transversal `L` at identical
points `a, b, c`, apex `B` has a rational coordinate, and `(x₀, y₀) ∈ L` has a rational
coordinate. -/
theorem exists_combined_sixLineConfig {m₁ m₂ m₃ m₄ m₅ m₆ : ℝ}
    (h32 : m₃ < m₂) (h21 : m₂ < m₁) (h45 : m₄ < m₅) (h56 : m₅ < m₆) :
    ∃ cfg : SixLineConfig,
      cfg.slopes = ![m₁, m₂, m₃, m₄, m₅, m₆] := by
  set θ₁ := Real.arctan m₁
  set θ₂ := Real.arctan m₂
  set θ₃ := Real.arctan m₃
  set θ₄ := Real.arctan m₄
  set θ₅ := Real.arctan m₅
  set θ₆ := Real.arctan m₆
  have hθ32 : θ₃ < θ₂ := Real.arctan_strictMono h32
  have hθ21 : θ₂ < θ₁ := Real.arctan_strictMono h21
  have hθ45 : θ₄ < θ₅ := Real.arctan_strictMono h45
  have hθ56 : θ₅ < θ₆ := Real.arctan_strictMono h56
  have hmem1 := Real.arctan_mem_Ioo m₁
  have hmem2 := Real.arctan_mem_Ioo m₂
  have hmem3 := Real.arctan_mem_Ioo m₃
  have hmem4 := Real.arctan_mem_Ioo m₄
  have hmem5 := Real.arctan_mem_Ioo m₅
  have hmem6 := Real.arctan_mem_Ioo m₆
  obtain ⟨φ, ⟨hφ_mem, hmatch⟩, _⟩ :=
    existsUnique_matching_transversal_angle h45 h56 h32 h21
  have hφ_gt6 : θ₆ - Real.pi < φ := lt_of_le_of_lt (le_max_left _ _) hφ_mem.1
  have hφ_gt1 : θ₁ - Real.pi < φ := lt_of_le_of_lt (le_max_right _ _) hφ_mem.1
  have hφ_lt4 : φ < θ₄ := lt_of_lt_of_le hφ_mem.2 (min_le_left _ _)
  have hφ_lt3 : φ < θ₃ := lt_of_lt_of_le hφ_mem.2 (min_le_right _ _)
  -- Set relative angles from `φ`: `β₁ > β₂ > β₃` for `L₁, L₂, L₃` and `α₄ < α₅ < α₆` for `L₄..L₆`.
  set α₄ := θ₄ - φ
  set α₅ := θ₅ - φ
  set α₆ := θ₆ - φ
  set β₁ := θ₁ - φ
  set β₂ := θ₂ - φ
  set β₃ := θ₃ - φ
  have hα₄ : α₄ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hα₅ : α₅ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hα₆ : α₆ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hβ₁ : β₁ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hβ₂ : β₂ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hβ₃ : β₃ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hsα₄ : 0 < Real.sin α₄ := Real.sin_pos_of_pos_of_lt_pi hα₄.1 hα₄.2
  have hsα₅ : 0 < Real.sin α₅ := Real.sin_pos_of_pos_of_lt_pi hα₅.1 hα₅.2
  have hsα₆ : 0 < Real.sin α₆ := Real.sin_pos_of_pos_of_lt_pi hα₆.1 hα₆.2
  have hsβ₁ : 0 < Real.sin β₁ := Real.sin_pos_of_pos_of_lt_pi hβ₁.1 hβ₁.2
  have hsβ₂ : 0 < Real.sin β₂ := Real.sin_pos_of_pos_of_lt_pi hβ₂.1 hβ₂.2
  have hsβ₃ : 0 < Real.sin β₃ := Real.sin_pos_of_pos_of_lt_pi hβ₃.1 hβ₃.2
  -- Cotangent differences along `L` for both triples.
  set dα₁₂ : ℝ := Real.cos α₄ / Real.sin α₄ - Real.cos α₅ / Real.sin α₅
  set dα₂₃ : ℝ := Real.cos α₅ / Real.sin α₅ - Real.cos α₆ / Real.sin α₆
  set dβ₁₂ : ℝ := Real.cos β₂ / Real.sin β₂ - Real.cos β₁ / Real.sin β₁
  set dβ₂₃ : ℝ := Real.cos β₃ / Real.sin β₃ - Real.cos β₂ / Real.sin β₂
  have hdα₁₂ : 0 < dα₁₂ :=
    sub_pos.mpr (strictAntiOn_cot_Ioo hα₄ hα₅ (by dsimp [α₄, α₅]; linarith))
  have hdα₂₃ : 0 < dα₂₃ :=
    sub_pos.mpr (strictAntiOn_cot_Ioo hα₅ hα₆ (by dsimp [α₅, α₆]; linarith))
  have hdβ₁₂ : 0 < dβ₁₂ :=
    sub_pos.mpr (strictAntiOn_cot_Ioo hβ₂ hβ₁ (by dsimp [β₁, β₂]; linarith))
  have hdβ₂₃ : 0 < dβ₂₃ :=
    sub_pos.mpr (strictAntiOn_cot_Ioo hβ₃ hβ₂ (by dsimp [β₂, β₃]; linarith))
  -- Verify `dα₁₂ / dα₂₃ = dβ₁₂ / dβ₂₃` from `hmatch`.
  have hratio_eq : dα₁₂ / dα₂₃ = dβ₁₂ / dβ₂₃ := by
    have hα_lhs :
        dα₁₂ / dα₂₃ = transversalRatio (θ₅ - θ₄) (θ₆ - θ₅) (θ₄ - φ) := by
      have h1 : dα₁₂ = Real.sin (θ₅ - θ₄) / (Real.sin α₄ * Real.sin α₅) := by
        dsimp [dα₁₂]
        have : θ₅ - θ₄ = α₅ - α₄ := by dsimp [α₄, α₅]; ring
        rw [this, Real.sin_sub α₅ α₄]
        field_simp [hsα₄.ne', hsα₅.ne']
      have h2 : dα₂₃ = Real.sin (θ₆ - θ₅) / (Real.sin α₅ * Real.sin α₆) := by
        dsimp [dα₂₃]
        have : θ₆ - θ₅ = α₆ - α₅ := by dsimp [α₅, α₆]; ring
        rw [this, Real.sin_sub α₆ α₅]
        field_simp [hsα₅.ne', hsα₆.ne']
      rw [h1, h2]
      unfold transversalRatio
      have hsum : θ₅ - θ₄ + (θ₆ - θ₅) + (θ₄ - φ) = α₆ := by dsimp [α₆]; ring
      rw [hsum]
      change _ = (Real.sin (θ₅ - θ₄) * Real.sin α₆) / (Real.sin (θ₆ - θ₅) * Real.sin α₄)
      have hs56 : Real.sin (θ₆ - θ₅) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem5.1, hmem6.2])).ne'
      field_simp [hsα₄.ne', hsα₅.ne', hsα₆.ne', hs56]
    have hβ_rhs :
        dβ₁₂ / dβ₂₃ = transversalRatio (θ₁ - θ₂) (θ₂ - θ₃) (φ + Real.pi - θ₁) := by
      have h1 : dβ₁₂ = Real.sin (θ₁ - θ₂) / (Real.sin β₁ * Real.sin β₂) := by
        dsimp [dβ₁₂]
        have : θ₁ - θ₂ = β₁ - β₂ := by dsimp [β₁, β₂]; ring
        rw [this, Real.sin_sub β₁ β₂]
        field_simp [hsβ₁.ne', hsβ₂.ne']
      have h2 : dβ₂₃ = Real.sin (θ₂ - θ₃) / (Real.sin β₂ * Real.sin β₃) := by
        dsimp [dβ₂₃]
        have : θ₂ - θ₃ = β₂ - β₃ := by dsimp [β₂, β₃]; ring
        rw [this, Real.sin_sub β₂ β₃]
        field_simp [hsβ₂.ne', hsβ₃.ne']
      rw [h1, h2]
      unfold transversalRatio
      have hsum : θ₁ - θ₂ + (θ₂ - θ₃) + (φ + Real.pi - θ₁) = Real.pi - β₃ := by
        dsimp [β₃]; ring
      have hpi1 : φ + Real.pi - θ₁ = Real.pi - β₁ := by dsimp [β₁]; ring
      rw [hsum, hpi1, Real.sin_pi_sub, Real.sin_pi_sub]
      have hs23 : Real.sin (θ₂ - θ₃) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem3.1, hmem2.2])).ne'
      field_simp [hsβ₁.ne', hsβ₂.ne', hsβ₃.ne', hs23]
    rw [hα_lhs, hβ_rhs]
    exact hmatch
  -- Unscaled configuration: `A = 0` with offset `h₁ = -1`, `B₀` with offset `h₂ = dβ₁₂ / dα₁₂ > 0`.
  set h₁ : ℝ := -1
  set h₂ : ℝ := dβ₁₂ / dα₁₂
  have hh₂ : 0 < h₂ := div_pos hdβ₁₂ hdα₁₂
  set a₀ := rayTransversalPt 0 φ h₁ β₁
  set b₀ := rayTransversalPt 0 φ h₁ β₂
  set c₀ := rayTransversalPt 0 φ h₁ β₃
  set B₀ := a₀ - (h₂ / Real.sin α₄) • unitDir (φ + α₄)
  have hB₀_ne : B₀ ≠ 0 := by
    intro h0
    have h1 := rayTransversalPt_normal_offset 0 φ h₁ β₁ hsβ₁.ne'
    have h2 : (a₀ 1 - B₀ 1) * Real.cos φ - (a₀ 0 - B₀ 0) * Real.sin φ = h₂ := by
      have haB : a₀ - B₀ = (h₂ / Real.sin α₄) • unitDir (φ + α₄) := by
        dsimp [B₀]; abel
      have htrig :
          Real.sin (φ + α₄) * Real.cos φ - Real.cos (φ + α₄) * Real.sin φ = Real.sin α₄ := by
        rw [← Real.sin_sub, add_sub_cancel_left]
      have h0x : a₀ 0 - B₀ 0 = h₂ / Real.sin α₄ * Real.cos (φ + α₄) := by
        simpa [unitDir] using congrFun (congrArg WithLp.ofLp haB) 0
      have h0y : a₀ 1 - B₀ 1 = h₂ / Real.sin α₄ * Real.sin (φ + α₄) := by
        simpa [unitDir] using congrFun (congrArg WithLp.ofLp haB) 1
      rw [h0x, h0y]
      calc
        h₂ / Real.sin α₄ * Real.sin (φ + α₄) * Real.cos φ -
            h₂ / Real.sin α₄ * Real.cos (φ + α₄) * Real.sin φ
            = h₂ / Real.sin α₄ *
                (Real.sin (φ + α₄) * Real.cos φ - Real.cos (φ + α₄) * Real.sin φ) := by ring
        _ = h₂ / Real.sin α₄ * Real.sin α₄ := by rw [htrig]
        _ = h₂ := by field_simp [hsα₄.ne']
    rw [h0] at h2
    dsimp [a₀] at h1 h2
    linarith
  -- Show `a₀, b₀, c₀` coincide with `rayTransversalPt B₀ φ h₂ α₄, α₅, α₆`.
  have ha₀_B : a₀ = rayTransversalPt B₀ φ h₂ α₄ := by
    dsimp [rayTransversalPt, B₀]
    abel
  have hb₀_B : b₀ = rayTransversalPt B₀ φ h₂ α₅ := by
    have hsubA : a₀ - b₀ = dβ₁₂ • unitDir φ := by
      rw [rayTransversalPt_sub 0 φ h₁ β₁ β₂ hsβ₁.ne' hsβ₂.ne']
      congr 1
      dsimp [h₁, dβ₁₂]
      ring
    have hsubB :
        rayTransversalPt B₀ φ h₂ α₄ - rayTransversalPt B₀ φ h₂ α₅ = dβ₁₂ • unitDir φ := by
      rw [rayTransversalPt_sub B₀ φ h₂ α₄ α₅ hsα₄.ne' hsα₅.ne']
      congr 1
      change h₂ * dα₁₂ = dβ₁₂
      dsimp [h₂]
      exact div_mul_cancel₀ dβ₁₂ hdα₁₂.ne'
    rw [← ha₀_B] at hsubB
    have : a₀ - b₀ = a₀ - rayTransversalPt B₀ φ h₂ α₅ := hsubA.trans hsubB.symm
    exact sub_right_inj.mp this
  have hc₀_B : c₀ = rayTransversalPt B₀ φ h₂ α₆ := by
    have hsubA : b₀ - c₀ = dβ₂₃ • unitDir φ := by
      rw [rayTransversalPt_sub 0 φ h₁ β₂ β₃ hsβ₂.ne' hsβ₃.ne']
      congr 1
      dsimp [h₁, dβ₂₃]
      ring
    have hsubB :
        rayTransversalPt B₀ φ h₂ α₅ - rayTransversalPt B₀ φ h₂ α₆ = dβ₂₃ • unitDir φ := by
      rw [rayTransversalPt_sub B₀ φ h₂ α₅ α₆ hsα₅.ne' hsα₆.ne']
      congr 1
      have hmul : h₂ * dα₂₃ = dβ₂₃ := by
        dsimp [h₂]
        have hcross : dα₁₂ * dβ₂₃ = dβ₁₂ * dα₂₃ := by
          have := hratio_eq
          field_simp [hdα₂₃.ne', hdβ₂₃.ne'] at this
          linarith
        field_simp [hdα₁₂.ne']
        linarith
      exact hmul
    rw [← hb₀_B] at hsubB
    have : b₀ - c₀ = b₀ - rayTransversalPt B₀ φ h₂ α₆ := hsubA.trans hsubB.symm
    exact sub_right_inj.mp this
  -- Scale by `lam > 0` so `B = lam • B₀` has a rational coordinate (Fig. 5).
  obtain ⟨lam, apexBCode, hlam, hB_eq⟩ := exists_pos_scale_rationalCoordPoint hB₀_ne
  set ptA := lam • a₀
  set ptB := lam • b₀
  set ptC := lam • c₀
  obtain ⟨transversalPtCode, hP₀_mem⟩ := exists_rationalCoordPoint_on_line ptA φ
  have hcos_ne : ∀ m : ℝ, Real.cos (Real.arctan m) ≠ 0 :=
    fun m ↦ (Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo m)).ne'
  have hscale_ray : ∀ (P : EuclideanSpace ℝ (Fin 2)) (h α : ℝ),
      lam • rayTransversalPt P φ h α = rayTransversalPt (lam • P) φ (lam * h) α := by
    intro P h α
    simp only [rayTransversalPt, smul_add, smul_smul, mul_div_assoc]
  have hptA_A : ptA = rayTransversalPt 0 φ (lam * h₁) β₁ := by
    dsimp [ptA, a₀]; rw [hscale_ray, smul_zero]
  have hptB_A : ptB = rayTransversalPt 0 φ (lam * h₁) β₂ := by
    dsimp [ptB, b₀]; rw [hscale_ray, smul_zero]
  have hptC_A : ptC = rayTransversalPt 0 φ (lam * h₁) β₃ := by
    dsimp [ptC, c₀]; rw [hscale_ray, smul_zero]
  have hptA_B : ptA = rayTransversalPt apexBCode.toPt φ (lam * h₂) α₄ := by
    dsimp [ptA]; rw [ha₀_B, hscale_ray, ← hB_eq]
  have hptB_B : ptB = rayTransversalPt apexBCode.toPt φ (lam * h₂) α₅ := by
    dsimp [ptB]; rw [hb₀_B, hscale_ray, ← hB_eq]
  have hptC_B : ptC = rayTransversalPt apexBCode.toPt φ (lam * h₂) α₆ := by
    dsimp [ptC]; rw [hc₀_B, hscale_ray, ← hB_eq]
  have hP₀_off_A :
      (transversalPtCode.toPt 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) * Real.cos φ -
        (transversalPtCode.toPt 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) * Real.sin φ = lam * h₁ := by
    rw [mem_lineOfPointAngle_iff] at hP₀_mem
    have hA_off := rayTransversalPt_normal_offset 0 φ (lam * h₁) β₁ hsβ₁.ne'
    rw [← hptA_A] at hA_off
    linarith
  have hP₀_off_B :
      (transversalPtCode.toPt 1 - apexBCode.toPt 1) * Real.cos φ -
        (transversalPtCode.toPt 0 - apexBCode.toPt 0) * Real.sin φ = lam * h₂ := by
    rw [mem_lineOfPointAngle_iff] at hP₀_mem
    have hB_off := rayTransversalPt_normal_offset apexBCode.toPt φ (lam * h₂) α₄ hsα₄.ne'
    rw [← hptA_B] at hB_off
    linarith
  have hline_angle_eq : ∀ (p q : EuclideanSpace ℝ (Fin 2)),
      p ∈ lineOfPointAngle q φ → lineOfPointAngle p φ = lineOfPointAngle q φ := by
    intro p q hp
    rw [mem_lineOfPointAngle_iff] at hp
    ext x
    simp only [mem_lineOfPointAngle_iff]
    constructor <;> intro h <;> linarith
  have hL_eq : lineOfPointAngle transversalPtCode.toPt φ = lineOfPointAngle ptA φ :=
    hline_angle_eq transversalPtCode.toPt ptA hP₀_mem
  have hmem_slope : ∀ (P : EuclideanSpace ℝ (Fin 2)) (h m : ℝ),
      let α := Real.arctan m - φ
      rayTransversalPt P φ h α ∈ lineOfPointSlope P m := by
    intro P h m α
    have h1 := rayTransversalPt_mem_rayLine P φ h α
    have hadd : φ + α = Real.arctan m := by dsimp [α]; ring
    rw [hadd, lineOfPointAngle_eq_lineOfPointSlope (hcos_ne m), Real.tan_arctan] at h1
    exact h1
  have hptB_btw : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ptB = (1 - t) • ptA + t • ptC := by
    set t : ℝ := dβ₁₂ / (dβ₁₂ + dβ₂₃)
    refine ⟨t, div_pos hdβ₁₂ (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    have hAB : ptA - ptB = (lam * dβ₁₂) • unitDir φ := by
      rw [hptA_A, hptB_A, rayTransversalPt_sub 0 φ (lam * h₁) β₁ β₂ hsβ₁.ne' hsβ₂.ne']
      congr 1; dsimp [h₁, dβ₁₂]; ring
    have hAC : ptA - ptC = (lam * (dβ₁₂ + dβ₂₃)) • unitDir φ := by
      rw [hptA_A, hptC_A, rayTransversalPt_sub 0 φ (lam * h₁) β₁ β₃ hsβ₁.ne' hsβ₃.ne']
      congr 1; dsimp [h₁, dβ₁₂, dβ₂₃]; ring
    have hstep : ptA - ptB = t • (ptA - ptC) := by
      rw [hAB, hAC, smul_smul]
      congr 1
      dsimp [t]
      field_simp [(by linarith : dβ₁₂ + dβ₂₃ ≠ 0)]
    have : ptB = ptA - t • (ptA - ptC) := by
      rw [← hstep]; abel
    rw [this]
    module
  have hptA_ne_ptC : ptA ≠ ptC := by
    intro heq
    have hAC : ptA - ptC = (lam * (dβ₁₂ + dβ₂₃)) • unitDir φ := by
      rw [hptA_A, hptC_A, rayTransversalPt_sub 0 φ (lam * h₁) β₁ β₃ hsβ₁.ne' hsβ₃.ne']
      congr 1; dsimp [h₁, dβ₁₂, dβ₂₃]; ring
    rw [heq, sub_self] at hAC
    have hnorm := congrArg (fun v ↦ ‖v‖) hAC.symm
    rw [norm_smul, norm_unitDir, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hnorm
    have hpos : 0 < lam * (dβ₁₂ + dβ₂₃) := by positivity
    linarith
  refine ⟨{
    slopes := ![m₁, m₂, m₃, m₄, m₅, m₆]
    apexBCode := apexBCode
    transversalPtCode := transversalPtCode
    transversalAngle := φ
    ptA := ptA
    ptB := ptB
    ptC := ptC
    angleB1 := θ₅ - θ₄
    angleB2 := θ₆ - θ₅
    angleL4 := α₄
    apexB_ne_zero := by
      rw [hB_eq]
      exact smul_ne_zero hlam.ne' hB₀_ne
    origin_not_mem_transversal := by
      intro h0
      rw [mem_lineOfPointAngle_iff] at h0
      simp only [PiLp.zero_apply] at h0 hP₀_off_A
      dsimp [h₁] at hP₀_off_A
      linarith
    apexB_not_mem_transversal := by
      intro h0
      rw [mem_lineOfPointAngle_iff] at h0
      have hpos : 0 < lam * h₂ := mul_pos hlam hh₂
      linarith
    slopes_left_inj := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    slopes_right_inj := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    ptA_mem_transversal := by rw [hL_eq]; exact self_mem_lineOfPointAngle ptA φ
    ptB_mem_transversal := by
      rw [hptB_A]; exact rayTransversalPt_mem_transversal hP₀_off_A hsβ₂.ne'
    ptC_mem_transversal := by
      rw [hptC_A]; exact rayTransversalPt_mem_transversal hP₀_off_A hsβ₃.ne'
    ptA_mem_L1 := by rw [hptA_A]; exact hmem_slope 0 (lam * h₁) m₁
    ptB_mem_L2 := by rw [hptB_A]; exact hmem_slope 0 (lam * h₁) m₂
    ptC_mem_L3 := by rw [hptC_A]; exact hmem_slope 0 (lam * h₁) m₃
    ptA_mem_L4 := by rw [hptA_B]; exact hmem_slope apexBCode.toPt (lam * h₂) m₄
    ptB_mem_L5 := by rw [hptB_B]; exact hmem_slope apexBCode.toPt (lam * h₂) m₅
    ptC_mem_L6 := by rw [hptC_B]; exact hmem_slope apexBCode.toPt (lam * h₂) m₆
    ptB_between := hptB_btw
    ptA_ne_ptC := hptA_ne_ptC
    angleB1_pos := by linarith
    angleB2_pos := by linarith
    angleL4_pos := hα₄.1
    angle_sum_lt_pi := by dsimp [α₄]; linarith
    cos_L4_ne_zero := by
      have : φ + α₄ = θ₄ := by dsimp [α₄]; ring
      rw [this]; exact hcos_ne m₄
    slope3_eq := by
      have : φ + α₄ = θ₄ := by dsimp [α₄]; ring
      rw [this]; exact (Real.tan_arctan m₄).symm
    cos_L5_ne_zero := by
      have : φ + α₄ + (θ₅ - θ₄) = θ₅ := by dsimp [α₄]; ring
      rw [this]; exact hcos_ne m₅
    slope4_eq := by
      have : φ + α₄ + (θ₅ - θ₄) = θ₅ := by dsimp [α₄]; ring
      rw [this]; exact (Real.tan_arctan m₅).symm
    cos_L6_ne_zero := by
      have : φ + α₄ + (θ₅ - θ₄) + (θ₆ - θ₅) = θ₆ := by dsimp [α₄]; ring
      rw [this]; exact hcos_ne m₆
    slope5_eq := by
      have : φ + α₄ + (θ₅ - θ₄) + (θ₆ - θ₅) = θ₆ := by dsimp [α₄]; ring
      rw [this]; exact (Real.tan_arctan m₆).symm
    euclideanAngle_aBb := by
      rw [hptA_B, hptB_B]
      have h := euclideanAngle_rayTransversalPt apexBCode.toPt φ (mul_pos hlam hh₂).ne'
        hα₄ hα₅ (by dsimp [α₄, α₅]; linarith)
      simpa [α₄, α₅] using h
    euclideanAngle_bBc := by
      rw [hptB_B, hptC_B]
      have h := euclideanAngle_rayTransversalPt apexBCode.toPt φ (mul_pos hlam hh₂).ne'
        hα₅ hα₆ (by dsimp [α₅, α₆]; linarith)
      simpa [α₅, α₆] using h
  }, rfl⟩

end Papers.arxiv_2302_11821
