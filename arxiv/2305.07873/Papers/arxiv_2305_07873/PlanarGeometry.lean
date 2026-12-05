module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.PlanarCurve
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Synthetic Planar Geometry Lemma (Section 4)

Formalization of Lemma 3 in Section 4 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`),
for a transversal cutting two parallel lines with equal chords `|P_1 P_2| = |Q_1 Q_2|`.
Parts 1 and 2 are established both for arbitrary parallel-line separation `d > 0` and at `d = 1`,
and part 3 is established at `d = 1`.

## Main definitions

* `Papers.«arxiv-2305.07873».lemma3Abscissa` — abscissa `(-u) / (m - q)` where the ray `Y = q X`
  through `O(0, 0)` intersects the transversal line `Y = u + m X` in Lemma 3.

## Main results

* `Papers.«arxiv-2305.07873».lemma3_part1_general` — Lemma 3 (part 1) for parallel lines at
  arbitrary distance `d > 0`: `|OU| + |TQ_2| = |UP_1|` and `|OU| + |TQ_1| = |UP_2|`.
* `Papers.«arxiv-2305.07873».lemma3_part2_general` — Lemma 3 (part 2) for parallel lines at
  arbitrary distance `d > 0`: circumcircles through `(O, P_1, P_2)` and `(O, Q_1, Q_2)` exist
  and have equal radii.
* `Papers.«arxiv-2305.07873».lemma3_part1`, `lemma3_part2` — specializations of parts 1 and 2 to
  parallel-line separation `d = 1`.
* `Papers.«arxiv-2305.07873».lemma3_part3` — Lemma 3 (part 3) at `d = 1`:
  `x_1 x_2 |P_1 T| |P_2 T| = |T Q_1| |T Q_2|`,
  `(1 - x_1)(1 - x_2) |U P_1| |U P_2| = |T Q_1| |T Q_2|`, and
  `\sin \angle Q_1 P_1 T \cdot \sin \angle Q_2 P_2 T =`
  `|O P_1| |O P_2| \sin^2 \angle T Q_1 P_1 \sin^2 \angle T Q_2 P_2`.
* `Papers.«arxiv-2305.07873».lemma3_witness` — explicit non-vacuity witness for Lemma 3.

## Source correspondence

* Section 4 (`\label{sec4}`): Lemma 3 and Table 2 (planar column).
-/

open scoped EuclideanGeometry Real

public section

namespace Papers.arxiv_2305_07873

/-! ### Lemma 3: Planar Parallel-Line Transversal Lemma -/

/-- Abscissa `x = (-u) / (m - q)` where the ray `Y = q X` through `O(0, 0)` meets the
transversal line `Y = u + m X`. -/
@[expose] noncomputable def lemma3Abscissa (u m q : ℝ) : ℝ :=
  (-u) / (m - q)

lemma lemma3Abscissa_def (u m q : ℝ) :
    lemma3Abscissa u m q = (-u) / (m - q) := rfl

private lemma lemma3Abscissa_spec {u m q : ℝ} (hmq : m - q ≠ 0) :
    q * lemma3Abscissa u m q = u + m * lemma3Abscissa u m q := by
  dsimp [lemma3Abscissa]
  field_simp [hmq]
  ring

lemma lemma3_chord_eq_iff {q₁ q₂ u m : ℝ}
    (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m) :
    let x₁ := lemma3Abscissa u m q₁
    let x₂ := lemma3Abscissa u m q₂
    dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
      dist (planePt 1 q₁) (planePt 1 q₂) ↔
      (-u) * Real.sqrt (1 + m ^ 2) = (m - q₁) * (m - q₂) := by
  intro x₁ x₂
  have hmq₁ : 0 < m - q₁ := by linarith
  have hmq₂ : 0 < m - q₂ := by linarith
  have hq_diff : 0 < q₂ - q₁ := sub_pos.mpr hq
  have hx₁_line : q₁ * x₁ = u + m * x₁ := lemma3Abscissa_spec hmq₁.ne'
  have hx₂_line : q₂ * x₂ = u + m * x₂ := lemma3Abscissa_spec hmq₂.ne'
  have hxdiff : x₂ - x₁ = (-u) * (q₂ - q₁) / ((m - q₁) * (m - q₂)) := by
    dsimp [x₁, x₂, lemma3Abscissa]
    field_simp [hmq₁.ne', hmq₂.ne']
    ring
  have hxdiff_pos : 0 < x₂ - x₁ := by
    rw [hxdiff]
    exact div_pos (mul_pos (neg_pos.mpr hu) hq_diff) (mul_pos hmq₁ hmq₂)
  have hdQ : dist (planePt 1 q₁) (planePt 1 q₂) = q₂ - q₁ := by
    rw [dist_planePt]
    have hsq : (1 - 1) ^ 2 + (q₁ - q₂) ^ 2 = (q₂ - q₁) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hq_diff.le]
  have hdP : dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
      (x₂ - x₁) * Real.sqrt (1 + m ^ 2) := by
    rw [dist_planePt]
    have hsq : (x₁ - x₂) ^ 2 + (q₁ * x₁ - q₂ * x₂) ^ 2 = (x₂ - x₁) ^ 2 * (1 + m ^ 2) := by
      rw [hx₁_line, hx₂_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxdiff_pos.le]
  rw [hdP, hdQ, hxdiff]
  have hden_ne : (m - q₁) * (m - q₂) ≠ 0 := (mul_pos hmq₁ hmq₂).ne'
  constructor
  · intro h
    have h1 : (-u) * (q₂ - q₁) * Real.sqrt (1 + m ^ 2) = (q₂ - q₁) * ((m - q₁) * (m - q₂)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hden_ne] at h
      linarith
    exact mul_left_cancel₀ hq_diff.ne' (by linarith)
  · intro h
    rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
    calc (-u) * (q₂ - q₁) * Real.sqrt (1 + m ^ 2)
        = (q₂ - q₁) * ((-u) * Real.sqrt (1 + m ^ 2)) := by ring
      _ = (q₂ - q₁) * ((m - q₁) * (m - q₂)) := by rw [h]

/-- **Lemma 3 (part 1, Section 4)**: For parallel lines `x = 0` (through `O(0, 0)`) and `x = 1`
(through `Q_1(1, q_1)` and `Q_2(1, q_2)`) cut by a transversal `Y = u + m X` at `U(0, u)`,
`T(1, u + m)`, and segments `OQ_1, OQ_2` at `P_1, P_2` with `|P_1 P_2| = |Q_1 Q_2|`, we have
`|OU| + |TQ_2| = |UP_1|` and `|OU| + |TQ_1| = |UP_2|`. -/
theorem lemma3_part1 {q₁ q₂ u m : ℝ}
    (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m) (hum : -u < m - q₂)
    (hchord :
      let x₁ := lemma3Abscissa u m q₁
      let x₂ := lemma3Abscissa u m q₂
      dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
        dist (planePt 1 q₁) (planePt 1 q₂)) :
    let x₁ := lemma3Abscissa u m q₁
    let x₂ := lemma3Abscissa u m q₂
    let U := planePt 0 u
    let T := planePt 1 (u + m)
    let Q₁ := planePt 1 q₁
    let Q₂ := planePt 1 q₂
    let P₁ := planePt x₁ (q₁ * x₁)
    let P₂ := planePt x₂ (q₂ * x₂)
    dist origin2 U + dist T Q₂ = dist U P₁ ∧
    dist origin2 U + dist T Q₁ = dist U P₂ := by
  intro x₁ x₂ U T Q₁ Q₂ P₁ P₂
  have hmq₁ : 0 < m - q₁ := by linarith
  have hmq₂ : 0 < m - q₂ := by linarith
  have hrel : (-u) * Real.sqrt (1 + m ^ 2) = (m - q₁) * (m - q₂) :=
    (lemma3_chord_eq_iff hq hu hm).mp hchord
  have hx₁_pos : 0 < x₁ := div_pos (neg_pos.mpr hu) hmq₁
  have hx₂_pos : 0 < x₂ := div_pos (neg_pos.mpr hu) hmq₂
  have hx₁_line : q₁ * x₁ = u + m * x₁ := lemma3Abscissa_spec hmq₁.ne'
  have hx₂_line : q₂ * x₂ = u + m * x₂ := lemma3Abscissa_spec hmq₂.ne'
  have hdOU : dist origin2 U = -u := by
    rw [origin2_def]
    dsimp only [U]
    rw [dist_planePt]
    have hsq : (0 - 0) ^ 2 + (0 - u) ^ 2 = (-u) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (neg_pos.mpr hu).le]
  have hdTQ₂ : dist T Q₂ = (m - q₂) - (-u) := by
    dsimp only [T, Q₂]
    rw [dist_planePt]
    have hsq : (1 - 1) ^ 2 + (u + m - q₂) ^ 2 = ((m - q₂) - (-u)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hdTQ₁ : dist T Q₁ = (m - q₁) - (-u) := by
    dsimp only [T, Q₁]
    rw [dist_planePt]
    have hsq : (1 - 1) ^ 2 + (u + m - q₁) ^ 2 = ((m - q₁) - (-u)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hdUP₁ : dist U P₁ = m - q₂ := by
    dsimp only [U, P₁]
    rw [dist_planePt]
    have hsq : (0 - x₁) ^ 2 + (u - q₁ * x₁) ^ 2 = x₁ ^ 2 * (1 + m ^ 2) := by
      rw [hx₁_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg x₁), Real.sqrt_sq hx₁_pos.le]
    dsimp [x₁, lemma3Abscissa]
    rw [div_mul_eq_mul_div, hrel, mul_div_cancel_left₀ _ hmq₁.ne']
  have hdUP₂ : dist U P₂ = m - q₁ := by
    dsimp only [U, P₂]
    rw [dist_planePt]
    have hsq : (0 - x₂) ^ 2 + (u - q₂ * x₂) ^ 2 = x₂ ^ 2 * (1 + m ^ 2) := by
      rw [hx₂_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg x₂), Real.sqrt_sq hx₂_pos.le]
    dsimp [x₂, lemma3Abscissa]
    rw [div_mul_eq_mul_div, hrel, mul_div_cancel_right₀ _ hmq₂.ne']
  rw [hdOU, hdTQ₂, hdTQ₁, hdUP₁, hdUP₂]
  constructor <;> ring

private lemma dist_planePt_sq_eq {x₁ y₁ x₂ y₂ r : ℝ}
    (h : dist (planePt x₁ y₁) (planePt x₂ y₂) = r) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2 := by
  rw [dist_planePt] at h
  have hsq := congrArg (· ^ 2) h
  rwa [Real.sq_sqrt (by positivity)] at hsq

private lemma mem_sphere_planePt {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    planePt x₁ y₁ ∈ (⟨planePt x₂ y₂, r⟩ :
      EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
  rw [EuclideanGeometry.mem_sphere]
  change dist (planePt x₁ y₁) (planePt x₂ y₂) = r
  rw [dist_planePt, hsq, Real.sqrt_sq hr]

/-- **Lemma 3 (part 2, Section 4)**: Under the hypotheses of Lemma 3, the circumcircles through
`(O, P_1, P_2)` and `(O, Q_1, Q_2)` exist and have equal radii. -/
theorem lemma3_part2 {q₁ q₂ u m : ℝ}
    (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m)
    (hchord :
      let x₁ := lemma3Abscissa u m q₁
      let x₂ := lemma3Abscissa u m q₂
      dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
        dist (planePt 1 q₁) (planePt 1 q₂)) :
    let x₁ := lemma3Abscissa u m q₁
    let x₂ := lemma3Abscissa u m q₂
    let Q₁ := planePt 1 q₁
    let Q₂ := planePt 1 q₂
    let P₁ := planePt x₁ (q₁ * x₁)
    let P₂ := planePt x₂ (q₂ * x₂)
    (∀ C_P C_Q : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C_P → P₁ ∈ C_P → P₂ ∈ C_P →
      origin2 ∈ C_Q → Q₁ ∈ C_Q → Q₂ ∈ C_Q →
      C_P.radius = C_Q.radius) ∧
    (∃ C_P C_Q : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C_P ∧ P₁ ∈ C_P ∧ P₂ ∈ C_P ∧
      origin2 ∈ C_Q ∧ Q₁ ∈ C_Q ∧ Q₂ ∈ C_Q) := by
  intro x₁ x₂ Q₁ Q₂ P₁ P₂
  have hmq₁ : 0 < m - q₁ := by linarith
  have hmq₂ : 0 < m - q₂ := by linarith
  have hq_diff : 0 < q₂ - q₁ := sub_pos.mpr hq
  have hrel : (-u) * Real.sqrt (1 + m ^ 2) = (m - q₁) * (m - q₂) :=
    (lemma3_chord_eq_iff hq hu hm).mp hchord
  have hx₁_pos : 0 < x₁ := div_pos (neg_pos.mpr hu) hmq₁
  have hx₂_pos : 0 < x₂ := div_pos (neg_pos.mpr hu) hmq₂
  have h1m : 0 < 1 + m ^ 2 := by positivity
  have hx₁_val : x₁ = (m - q₂) / Real.sqrt (1 + m ^ 2) := by
    dsimp [x₁, lemma3Abscissa]
    rw [div_eq_div_iff hmq₁.ne' (Real.sqrt_pos.mpr h1m).ne', hrel]
    ring
  have hx₂_val : x₂ = (m - q₁) / Real.sqrt (1 + m ^ 2) := by
    dsimp [x₂, lemma3Abscissa]
    rw [div_eq_div_iff hmq₂.ne' (Real.sqrt_pos.mpr h1m).ne', hrel]
  set rVal := Real.sqrt ((1 + q₁ ^ 2) * (1 + q₂ ^ 2)) / 2
  have hr_pos : 0 < rVal := by dsimp [rVal]; positivity
  have hr_sq : rVal ^ 2 = (1 + q₁ ^ 2) * (1 + q₂ ^ 2) / 4 := by
    dsimp [rVal]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  set cxQ := (1 - q₁ * q₂) / 2
  set cyQ := (q₁ + q₂) / 2
  set cxP := (x₁ * (1 + q₁ ^ 2) * q₂ - x₂ * (1 + q₂ ^ 2) * q₁) / (2 * (q₂ - q₁))
  set cyP := (x₂ * (1 + q₂ ^ 2) - x₁ * (1 + q₁ ^ 2)) / (2 * (q₂ - q₁))
  have hQ_rad : cxQ ^ 2 + cyQ ^ 2 = rVal ^ 2 := by
    rw [hr_sq]; dsimp [cxQ, cyQ]; ring
  have hP_rad : cxP ^ 2 + cyP ^ 2 = rVal ^ 2 := by
    rw [hr_sq]; dsimp [cxP, cyP]; rw [hx₁_val, hx₂_val]
    have hsq_m : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt h1m.le
    field_simp [hq_diff.ne', (Real.sqrt_pos.mpr h1m).ne']
    rw [hsq_m]; ring
  refine ⟨?_, ?_⟩
  · intro C_P C_Q hOP hP₁ hP₂ hOQ hQ₁ hQ₂
    rw [EuclideanGeometry.mem_sphere] at hOP hP₁ hP₂ hOQ hQ₁ hQ₂
    have hRP_nn : 0 ≤ C_P.radius := hOP ▸ dist_nonneg
    have hRQ_nn : 0 ≤ C_Q.radius := hOQ ▸ dist_nonneg
    set xP := C_P.center 0
    set yP := C_P.center 1
    have hCP_eq : C_P.center = planePt xP yP := by ext i; fin_cases i <;> rfl
    rw [hCP_eq] at hOP hP₁ hP₂
    have hOP_sq : xP ^ 2 + yP ^ 2 = C_P.radius ^ 2 := by
      have h := dist_planePt_sq_eq hOP; linarith
    have hP₁_sq := dist_planePt_sq_eq hP₁
    have hP₂_sq := dist_planePt_sq_eq hP₂
    have hlin₁ : 2 * xP + 2 * q₁ * yP = x₁ * (1 + q₁ ^ 2) :=
      mul_left_cancel₀ hx₁_pos.ne' (by linarith)
    have hlin₂ : 2 * xP + 2 * q₂ * yP = x₂ * (1 + q₂ ^ 2) :=
      mul_left_cancel₀ hx₂_pos.ne' (by linarith)
    have hxP_eq : xP = cxP := by
      dsimp [cxP]; field_simp [hq_diff.ne']; linear_combination q₂ * hlin₁ - q₁ * hlin₂
    have hyP_eq : yP = cyP := by
      dsimp [cyP]; field_simp [hq_diff.ne']; linear_combination hlin₂ - hlin₁
    have hRP_eq : C_P.radius = rVal :=
      (sq_eq_sq₀ hRP_nn hr_pos.le).mp (by rw [← hOP_sq, hxP_eq, hyP_eq, hP_rad])
    set xQ := C_Q.center 0
    set yQ := C_Q.center 1
    have hCQ_eq : C_Q.center = planePt xQ yQ := by ext i; fin_cases i <;> rfl
    rw [hCQ_eq] at hOQ hQ₁ hQ₂
    have hOQ_sq : xQ ^ 2 + yQ ^ 2 = C_Q.radius ^ 2 := by
      have h := dist_planePt_sq_eq hOQ; linarith
    have hQ₁_sq := dist_planePt_sq_eq hQ₁
    have hQ₂_sq := dist_planePt_sq_eq hQ₂
    have hyQ_eq : yQ = cyQ := by
      dsimp [cyQ]
      have h2y : 2 * yQ = q₁ + q₂ := mul_left_cancel₀ hq_diff.ne' (by linarith)
      linarith
    have hxQ_eq : xQ = cxQ := by
      dsimp [cxQ]
      have h2x : 2 * xQ + 2 * q₁ * yQ = 1 + q₁ ^ 2 := by linarith
      rw [hyQ_eq] at h2x; dsimp [cyQ] at h2x; linarith
    have hRQ_eq : C_Q.radius = rVal :=
      (sq_eq_sq₀ hRQ_nn hr_pos.le).mp (by rw [← hOQ_sq, hxQ_eq, hyQ_eq, hQ_rad])
    rw [hRP_eq, hRQ_eq]
  · refine ⟨⟨planePt cxP cyP, rVal⟩, ⟨planePt cxQ cyQ, rVal⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact origin2_def ▸ mem_sphere_planePt hr_pos.le (by linarith [hP_rad])
    · refine mem_sphere_planePt hr_pos.le ?_
      have hlin₁ : 2 * cxP + 2 * q₁ * cyP = x₁ * (1 + q₁ ^ 2) := by
        dsimp [cxP, cyP]; field_simp [hq_diff.ne']; ring
      have hsub : 2 * x₁ * cxP + 2 * q₁ * x₁ * cyP = x₁ ^ 2 * (1 + q₁ ^ 2) := by
        linear_combination x₁ * hlin₁
      linear_combination hP_rad - hsub
    · refine mem_sphere_planePt hr_pos.le ?_
      have hlin₂ : 2 * cxP + 2 * q₂ * cyP = x₂ * (1 + q₂ ^ 2) := by
        dsimp [cxP, cyP]; field_simp [hq_diff.ne']; ring
      have hsub : 2 * x₂ * cxP + 2 * q₂ * x₂ * cyP = x₂ ^ 2 * (1 + q₂ ^ 2) := by
        linear_combination x₂ * hlin₂
      linear_combination hP_rad - hsub
    · exact origin2_def ▸ mem_sphere_planePt hr_pos.le (by linarith [hQ_rad])
    · refine mem_sphere_planePt hr_pos.le ?_
      have h := hQ_rad; dsimp [cxQ, cyQ] at h ⊢; linear_combination h
    · refine mem_sphere_planePt hr_pos.le ?_
      have h := hQ_rad; dsimp [cxQ, cyQ] at h ⊢; linear_combination h

/-- **Lemma 3 (part 3, Section 4)**: Under the hypotheses of Lemma 3 with distance `1` between
the parallel lines and distances `x_1, x_2` from `P_1, P_2` to `OU`, we have:
1. `x_1 x_2 |P_1 T| |P_2 T| = |T Q_1| |T Q_2|`,
2. `(1 - x_1)(1 - x_2) |U P_1| |U P_2| = |T Q_1| |T Q_2|`, and
3. `\sin \angle Q_1 P_1 T \cdot \sin \angle Q_2 P_2 T =`
   `|O P_1| |O P_2| \sin^2 \angle T Q_1 P_1 \sin^2 \angle T Q_2 P_2`. -/
theorem lemma3_part3 {q₁ q₂ u m : ℝ}
    (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m) (hum : -u < m - q₂)
    (hchord :
      let x₁ := lemma3Abscissa u m q₁
      let x₂ := lemma3Abscissa u m q₂
      dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
        dist (planePt 1 q₁) (planePt 1 q₂)) :
    let x₁ := lemma3Abscissa u m q₁
    let x₂ := lemma3Abscissa u m q₂
    let U := planePt 0 u
    let T := planePt 1 (u + m)
    let Q₁ := planePt 1 q₁
    let Q₂ := planePt 1 q₂
    let P₁ := planePt x₁ (q₁ * x₁)
    let P₂ := planePt x₂ (q₂ * x₂)
    x₁ * x₂ * dist P₁ T * dist P₂ T = dist T Q₁ * dist T Q₂ ∧
    (1 - x₁) * (1 - x₂) * dist U P₁ * dist U P₂ = dist T Q₁ * dist T Q₂ ∧
    Real.sin (∠ Q₁ P₁ T) * Real.sin (∠ Q₂ P₂ T) =
      dist origin2 P₁ * dist origin2 P₂ *
        Real.sin (∠ T Q₁ P₁) ^ 2 * Real.sin (∠ T Q₂ P₂) ^ 2 := by
  intro x₁ x₂ U T Q₁ Q₂ P₁ P₂
  have hmq₁ : 0 < m - q₁ := by linarith
  have hmq₂ : 0 < m - q₂ := by linarith
  have hrel : (-u) * Real.sqrt (1 + m ^ 2) = (m - q₁) * (m - q₂) :=
    (lemma3_chord_eq_iff hq hu hm).mp hchord
  have hx₁_pos : 0 < x₁ := div_pos (neg_pos.mpr hu) hmq₁
  have hx₂_pos : 0 < x₂ := div_pos (neg_pos.mpr hu) hmq₂
  have hx₁_lt1 : x₁ < 1 := by
    dsimp [x₁, lemma3Abscissa]
    rw [div_lt_one hmq₁]
    linarith
  have hx₂_lt1 : x₂ < 1 := by
    dsimp [x₂, lemma3Abscissa]
    rw [div_lt_one hmq₂]
    linarith
  have h1m : 0 < 1 + m ^ 2 := by positivity
  have hx₁_line : q₁ * x₁ = u + m * x₁ := by
    dsimp [x₁, lemma3Abscissa]
    field_simp [hmq₁.ne']
    ring
  have hx₂_line : q₂ * x₂ = u + m * x₂ := by
    dsimp [x₂, lemma3Abscissa]
    field_simp [hmq₂.ne']
    ring
  have hdP₁T : dist P₁ T = (1 - x₁) * Real.sqrt (1 + m ^ 2) := by
    dsimp only [P₁, T]
    rw [dist_planePt]
    have hsq : (x₁ - 1) ^ 2 + (q₁ * x₁ - (u + m)) ^ 2 = (1 - x₁) ^ 2 * (1 + m ^ 2) := by
      rw [hx₁_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx₁_lt1.le)]
  have hdP₂T : dist P₂ T = (1 - x₂) * Real.sqrt (1 + m ^ 2) := by
    dsimp only [P₂, T]
    rw [dist_planePt]
    have hsq : (x₂ - 1) ^ 2 + (q₂ * x₂ - (u + m)) ^ 2 = (1 - x₂) ^ 2 * (1 + m ^ 2) := by
      rw [hx₂_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx₂_lt1.le)]
  have hdTQ₁ : dist T Q₁ = (1 - x₁) * (m - q₁) := by
    dsimp only [T, Q₁]
    rw [dist_planePt]
    have hdiff : u + m - q₁ = (1 - x₁) * (m - q₁) := by
      dsimp [x₁, lemma3Abscissa]
      field_simp [hmq₁.ne']
      ring
    have hsq : (1 - 1) ^ 2 + (u + m - q₁) ^ 2 = ((1 - x₁) * (m - q₁)) ^ 2 := by
      rw [hdiff]
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr hx₁_lt1.le) hmq₁.le)]
  have hdTQ₂ : dist T Q₂ = (1 - x₂) * (m - q₂) := by
    dsimp only [T, Q₂]
    rw [dist_planePt]
    have hdiff : u + m - q₂ = (1 - x₂) * (m - q₂) := by
      dsimp [x₂, lemma3Abscissa]
      field_simp [hmq₂.ne']
      ring
    have hsq : (1 - 1) ^ 2 + (u + m - q₂) ^ 2 = ((1 - x₂) * (m - q₂)) ^ 2 := by
      rw [hdiff]
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr hx₂_lt1.le) hmq₂.le)]
  have hdUP₁ : dist U P₁ = x₁ * Real.sqrt (1 + m ^ 2) := by
    dsimp only [U, P₁]
    rw [dist_planePt]
    have hsq : (0 - x₁) ^ 2 + (u - q₁ * x₁) ^ 2 = x₁ ^ 2 * (1 + m ^ 2) := by
      rw [hx₁_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg x₁), Real.sqrt_sq hx₁_pos.le]
  have hdUP₂ : dist U P₂ = x₂ * Real.sqrt (1 + m ^ 2) := by
    dsimp only [U, P₂]
    rw [dist_planePt]
    have hsq : (0 - x₂) ^ 2 + (u - q₂ * x₂) ^ 2 = x₂ ^ 2 * (1 + m ^ 2) := by
      rw [hx₂_line]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg x₂), Real.sqrt_sq hx₂_pos.le]
  have hx₁x₂_id : x₁ * x₂ * (1 + m ^ 2) = (m - q₁) * (m - q₂) := by
    have hsq_m : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt h1m.le
    have hrel_sq : (-u) ^ 2 * (1 + m ^ 2) = ((m - q₁) * (m - q₂)) ^ 2 := by
      have h := congrArg (· ^ 2) hrel
      rw [mul_pow, hsq_m] at h
      exact h
    dsimp [x₁, x₂, lemma3Abscissa]
    field_simp [hmq₁.ne', hmq₂.ne']
    linear_combination hrel_sq
  have hpart1 : x₁ * x₂ * dist P₁ T * dist P₂ T = dist T Q₁ * dist T Q₂ := by
    rw [hdP₁T, hdP₂T, hdTQ₁, hdTQ₂]
    have hsq_m : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt h1m.le
    calc x₁ * x₂ * ((1 - x₁) * Real.sqrt (1 + m ^ 2)) * ((1 - x₂) * Real.sqrt (1 + m ^ 2))
        = (1 - x₁) * (1 - x₂) * (x₁ * x₂ * Real.sqrt (1 + m ^ 2) ^ 2) := by ring
      _ = (1 - x₁) * (1 - x₂) * (x₁ * x₂ * (1 + m ^ 2)) := by rw [hsq_m]
      _ = (1 - x₁) * (1 - x₂) * ((m - q₁) * (m - q₂)) := by rw [hx₁x₂_id]
      _ = (1 - x₁) * (m - q₁) * ((1 - x₂) * (m - q₂)) := by ring
  have hpart2 : (1 - x₁) * (1 - x₂) * dist U P₁ * dist U P₂ = dist T Q₁ * dist T Q₂ := by
    rw [hdUP₁, hdUP₂, hdTQ₁, hdTQ₂]
    have hsq_m : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt h1m.le
    calc (1 - x₁) * (1 - x₂) * (x₁ * Real.sqrt (1 + m ^ 2)) * (x₂ * Real.sqrt (1 + m ^ 2))
        = (1 - x₁) * (1 - x₂) * (x₁ * x₂ * Real.sqrt (1 + m ^ 2) ^ 2) := by ring
      _ = (1 - x₁) * (1 - x₂) * (x₁ * x₂ * (1 + m ^ 2)) := by rw [hsq_m]
      _ = (1 - x₁) * (1 - x₂) * ((m - q₁) * (m - q₂)) := by rw [hx₁x₂_id]
      _ = (1 - x₁) * (m - q₁) * ((1 - x₂) * (m - q₂)) := by ring
  have hsin_step : ∀ (x q : ℝ), 0 < x → x < 1 → q < m → q * x = u + m * x →
      Real.sin (∠ (planePt 1 q) (planePt x (q * x)) (planePt 1 (u + m))) =
        (m - q) / (Real.sqrt (1 + q ^ 2) * Real.sqrt (1 + m ^ 2)) ∧
      Real.sin (∠ (planePt 1 (u + m)) (planePt 1 q) (planePt x (q * x))) =
        1 / Real.sqrt (1 + q ^ 2) ∧
      dist origin2 (planePt x (q * x)) = x * Real.sqrt (1 + q ^ 2) := by
    intro x q hx0 hx1 hqm hqx_line
    have h1q : 0 < 1 + q ^ 2 := by positivity
    have hmq : 0 < m - q := sub_pos.mpr hqm
    have hu_eq : u = (q - m) * x := by linarith
    have hsin_nonneg : ∀ w v : EuclideanSpace ℝ (Fin 2),
        0 ≤ Real.sin (InnerProductGeometry.angle w v) := fun w v ↦
      Real.sin_nonneg_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg w v) (InnerProductGeometry.angle_le_pi w v)
    have hsin_eq_sqrt : ∀ w v : EuclideanSpace ℝ (Fin 2),
        Real.sin (InnerProductGeometry.angle w v) =
          Real.sqrt (1 - Real.cos (InnerProductGeometry.angle w v) ^ 2) := by
      intro w v
      have hsq : Real.sin (InnerProductGeometry.angle w v) ^ 2 =
          1 - Real.cos (InnerProductGeometry.angle w v) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle w v)]
      rw [← hsq, Real.sqrt_sq (hsin_nonneg w v)]
    refine ⟨?_, ?_, ?_⟩
    · rw [EuclideanGeometry.angle, hsin_eq_sqrt]
      have hcos : Real.cos (InnerProductGeometry.angle
          (planePt 1 q -ᵥ planePt x (q * x))
          (planePt 1 (u + m) -ᵥ planePt x (q * x))) =
          (1 + m * q) / (Real.sqrt (1 + q ^ 2) * Real.sqrt (1 + m ^ 2)) := by
        rw [InnerProductGeometry.cos_angle, planePt_sub_planePt, planePt_sub_planePt,
          inner_planePt, norm_planePt, norm_planePt]
        have hn1 : Real.sqrt ((1 - x) ^ 2 + (q - q * x) ^ 2) =
            (1 - x) * Real.sqrt (1 + q ^ 2) := by
          have hsq : (1 - x) ^ 2 + (q - q * x) ^ 2 = (1 - x) ^ 2 * (1 + q ^ 2) := by ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx1.le)]
        have hn2 : Real.sqrt ((1 - x) ^ 2 + (u + m - q * x) ^ 2) =
            (1 - x) * Real.sqrt (1 + m ^ 2) := by
          have hsq : (1 - x) ^ 2 + (u + m - q * x) ^ 2 = (1 - x) ^ 2 * (1 + m ^ 2) := by
            rw [hu_eq]
            ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx1.le)]
        have hnum : (1 - x) * (1 - x) + (q - q * x) * (u + m - q * x) =
            (1 - x) ^ 2 * (1 + m * q) := by
          rw [hu_eq]
          ring
        rw [hn1, hn2, hnum]
        field_simp [(sub_pos.mpr hx1).ne', (Real.sqrt_pos.mpr h1q).ne',
          (Real.sqrt_pos.mpr h1m).ne']
      rw [hcos]
      have hsq1 : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt h1q.le
      have hsq2 : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt h1m.le
      have hid : 1 - ((1 + m * q) / (Real.sqrt (1 + q ^ 2) * Real.sqrt (1 + m ^ 2))) ^ 2 =
          ((m - q) / (Real.sqrt (1 + q ^ 2) * Real.sqrt (1 + m ^ 2))) ^ 2 := by
        field_simp [h1q.ne', h1m.ne', (Real.sqrt_pos.mpr h1q).ne', (Real.sqrt_pos.mpr h1m).ne']
        rw [hsq1, hsq2]
        ring
      rw [hid, Real.sqrt_sq (div_nonneg hmq.le (by positivity))]
    · rw [EuclideanGeometry.angle, hsin_eq_sqrt]
      have hcos : Real.cos (InnerProductGeometry.angle
          (planePt 1 (u + m) -ᵥ planePt 1 q)
          (planePt x (q * x) -ᵥ planePt 1 q)) =
          -q / Real.sqrt (1 + q ^ 2) := by
        rw [InnerProductGeometry.cos_angle, planePt_sub_planePt, planePt_sub_planePt,
          inner_planePt, norm_planePt, norm_planePt]
        have humq_pos : 0 < u + m - q := by
          have : u + m - q = (1 - x) * (m - q) := by
            rw [hu_eq]
            ring
          rw [this]
          exact mul_pos (sub_pos.mpr hx1) hmq
        have hn1 : Real.sqrt ((1 - 1) ^ 2 + (u + m - q) ^ 2) = u + m - q := by
          have hsq : (1 - 1) ^ 2 + (u + m - q) ^ 2 = (u + m - q) ^ 2 := by ring
          rw [hsq, Real.sqrt_sq humq_pos.le]
        have hn2 : Real.sqrt ((x - 1) ^ 2 + (q * x - q) ^ 2) =
            (1 - x) * Real.sqrt (1 + q ^ 2) := by
          have hsq : (x - 1) ^ 2 + (q * x - q) ^ 2 = (1 - x) ^ 2 * (1 + q ^ 2) := by ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx1.le)]
        have hnum : (1 - 1) * (x - 1) + (u + m - q) * (q * x - q) =
            -(u + m - q) * (1 - x) * q := by ring
        rw [hn1, hn2, hnum]
        field_simp [humq_pos.ne', (sub_pos.mpr hx1).ne', (Real.sqrt_pos.mpr h1q).ne']
      rw [hcos]
      have hsq1 : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt h1q.le
      have hid : 1 - (-q / Real.sqrt (1 + q ^ 2)) ^ 2 = (1 / Real.sqrt (1 + q ^ 2)) ^ 2 := by
        field_simp [h1q.ne', (Real.sqrt_pos.mpr h1q).ne']
        rw [hsq1]
        ring
      rw [hid, Real.sqrt_sq (by positivity)]
    · rw [origin2_def, dist_planePt]
      have hsq : (0 - x) ^ 2 + (0 - q * x) ^ 2 = x ^ 2 * (1 + q ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
  obtain ⟨hsP₁, hsQ₁, hdOP₁⟩ := hsin_step x₁ q₁ hx₁_pos hx₁_lt1 (by linarith) hx₁_line
  obtain ⟨hsP₂, hsQ₂, hdOP₂⟩ := hsin_step x₂ q₂ hx₂_pos hx₂_lt1 hm hx₂_line
  refine ⟨hpart1, hpart2, ?_⟩
  rw [hsP₁, hsP₂, hsQ₁, hsQ₂, hdOP₁, hdOP₂]
  have h1q₁ : 0 < 1 + q₁ ^ 2 := by positivity
  have h1q₂ : 0 < 1 + q₂ ^ 2 := by positivity
  have hsq_m : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt h1m.le
  field_simp [(Real.sqrt_pos.mpr h1q₁).ne', (Real.sqrt_pos.mpr h1q₂).ne',
    (Real.sqrt_pos.mpr h1m).ne']
  rw [hsq_m]
  linear_combination -hx₁x₂_id

private lemma smul_planePt (c x y : ℝ) :
    c • planePt x y = planePt (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp [planePt_apply_zero, planePt_apply_one]

private lemma dist_smul_eq {c : ℝ} (hc : 0 < c) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (c • p) (c • q) = c * dist p q := by
  rw [dist_smul₀, Real.norm_of_nonneg hc.le]

private lemma smul_origin2 (c : ℝ) : c • origin2 = origin2 := by
  rw [origin2_def, smul_planePt, mul_zero]

private lemma smul_lemma3Pt {d u m q : ℝ} (hd : d ≠ 0) :
    d • planePt (lemma3Abscissa (u / d) m q) (q * lemma3Abscissa (u / d) m q) =
      planePt (lemma3Abscissa u m q) (q * lemma3Abscissa u m q) := by
  have hx : d * lemma3Abscissa (u / d) m q = lemma3Abscissa u m q := by
    dsimp [lemma3Abscissa]
    rw [← mul_div_assoc, mul_neg, mul_div_cancel₀ _ hd]
  rw [smul_planePt, ← hx]
  congr 1
  ring

private lemma lemma3_chord_unscale {d q₁ q₂ u m : ℝ} (hd : 0 < d)
    (hchord :
      dist (planePt (lemma3Abscissa u m q₁) (q₁ * lemma3Abscissa u m q₁))
        (planePt (lemma3Abscissa u m q₂) (q₂ * lemma3Abscissa u m q₂)) =
        dist (planePt d (d * q₁)) (planePt d (d * q₂))) :
    dist (planePt (lemma3Abscissa (u / d) m q₁) (q₁ * lemma3Abscissa (u / d) m q₁))
      (planePt (lemma3Abscissa (u / d) m q₂) (q₂ * lemma3Abscissa (u / d) m q₂)) =
      dist (planePt 1 q₁) (planePt 1 q₂) := by
  apply mul_left_cancel₀ hd.ne'
  rw [← dist_smul_eq hd, smul_lemma3Pt hd.ne', smul_lemma3Pt hd.ne',
    ← dist_smul_eq hd, smul_planePt, smul_planePt, mul_one]
  exact hchord

/-- **Lemma 3 (part 1, general separation `d > 0`, Section 4)**: For parallel lines `x = 0`
(through `O(0, 0)`) and `x = d` (through `Q_1(d, d q_1)` and `Q_2(d, d q_2)`) cut by a
transversal `Y = u + m X` at `U(0, u)`, `T(d, u + m d)`, and segments `OQ_1, OQ_2` at
`P_1, P_2` with `|P_1 P_2| = |Q_1 Q_2|`, we have `|OU| + |TQ_2| = |UP_1|` and
`|OU| + |TQ_1| = |UP_2|`. -/
theorem lemma3_part1_general {d q₁ q₂ u m : ℝ}
    (hd : 0 < d) (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m) (hum : -u < d * (m - q₂))
    (hchord :
      let x₁ := lemma3Abscissa u m q₁
      let x₂ := lemma3Abscissa u m q₂
      dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
        dist (planePt d (d * q₁)) (planePt d (d * q₂))) :
    let x₁ := lemma3Abscissa u m q₁
    let x₂ := lemma3Abscissa u m q₂
    let U := planePt 0 u
    let T := planePt d (u + m * d)
    let Q₁ := planePt d (d * q₁)
    let Q₂ := planePt d (d * q₂)
    let P₁ := planePt x₁ (q₁ * x₁)
    let P₂ := planePt x₂ (q₂ * x₂)
    dist origin2 U + dist T Q₂ = dist U P₁ ∧
    dist origin2 U + dist T Q₁ = dist U P₂ := by
  intro x₁ x₂ U T Q₁ Q₂ P₁ P₂
  have hum' : -(u / d) < m - q₂ := by
    rw [← neg_div, div_lt_iff₀ hd]
    linarith
  have hU_eq : d • planePt 0 (u / d) = U := by
    dsimp only [U]
    rw [smul_planePt, mul_zero, mul_div_cancel₀ _ hd.ne']
  have hT_eq : d • planePt 1 (u / d + m) = T := by
    dsimp only [T]
    rw [smul_planePt, mul_one, mul_add, mul_div_cancel₀ _ hd.ne', mul_comm d m]
  have hQ₁_eq : d • planePt 1 q₁ = Q₁ := by dsimp only [Q₁]; rw [smul_planePt, mul_one]
  have hQ₂_eq : d • planePt 1 q₂ = Q₂ := by dsimp only [Q₂]; rw [smul_planePt, mul_one]
  obtain ⟨h1, h2⟩ := lemma3_part1 hq (div_neg_of_neg_of_pos hu hd) hm hum'
    (lemma3_chord_unscale hd hchord)
  constructor
  · have hm1 := congrArg (d * ·) h1
    rwa [mul_add, ← dist_smul_eq hd, ← dist_smul_eq hd, ← dist_smul_eq hd,
      smul_origin2, hU_eq, hT_eq, hQ₂_eq, smul_lemma3Pt hd.ne'] at hm1
  · have hm2 := congrArg (d * ·) h2
    rwa [mul_add, ← dist_smul_eq hd, ← dist_smul_eq hd, ← dist_smul_eq hd,
      smul_origin2, hU_eq, hT_eq, hQ₁_eq, smul_lemma3Pt hd.ne'] at hm2

/-- **Lemma 3 (part 2, general separation `d > 0`, Section 4)**: For parallel lines `x = 0` and
`x = d` at arbitrary distance `d > 0`, the circumcircles through `(O, P_1, P_2)` and
`(O, Q_1, Q_2)` exist and have equal radii. -/
theorem lemma3_part2_general {d q₁ q₂ u m : ℝ}
    (hd : 0 < d) (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m)
    (hchord :
      let x₁ := lemma3Abscissa u m q₁
      let x₂ := lemma3Abscissa u m q₂
      dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
        dist (planePt d (d * q₁)) (planePt d (d * q₂))) :
    let x₁ := lemma3Abscissa u m q₁
    let x₂ := lemma3Abscissa u m q₂
    let Q₁ := planePt d (d * q₁)
    let Q₂ := planePt d (d * q₂)
    let P₁ := planePt x₁ (q₁ * x₁)
    let P₂ := planePt x₂ (q₂ * x₂)
    (∀ C_P C_Q : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C_P → P₁ ∈ C_P → P₂ ∈ C_P →
      origin2 ∈ C_Q → Q₁ ∈ C_Q → Q₂ ∈ C_Q →
      C_P.radius = C_Q.radius) ∧
    (∃ C_P C_Q : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C_P ∧ P₁ ∈ C_P ∧ P₂ ∈ C_P ∧
      origin2 ∈ C_Q ∧ Q₁ ∈ C_Q ∧ Q₂ ∈ C_Q) := by
  intro x₁ x₂ Q₁ Q₂ P₁ P₂
  have hQ₁_eq : d • planePt 1 q₁ = Q₁ := by dsimp only [Q₁]; rw [smul_planePt, mul_one]
  have hQ₂_eq : d • planePt 1 q₂ = Q₂ := by dsimp only [Q₂]; rw [smul_planePt, mul_one]
  obtain ⟨huniq, hex⟩ := lemma3_part2 hq (div_neg_of_neg_of_pos hu hd) hm
    (lemma3_chord_unscale hd hchord)
  have hmem_inv :
      ∀ (C : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
        (p : EuclideanSpace ℝ (Fin 2)),
        d • p ∈ C → p ∈ (⟨d⁻¹ • C.center, d⁻¹ * C.radius⟩ :
          EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
    intro C p hp
    rw [EuclideanGeometry.mem_sphere] at hp ⊢
    calc dist p (d⁻¹ • C.center)
        = dist (d⁻¹ • (d • p)) (d⁻¹ • C.center) := by rw [inv_smul_smul₀ hd.ne']
      _ = d⁻¹ * dist (d • p) C.center := dist_smul_eq (inv_pos.mpr hd) _ _
      _ = d⁻¹ * C.radius := by rw [hp]
  have hmem_fwd :
      ∀ (C : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
        (p : EuclideanSpace ℝ (Fin 2)),
        p ∈ C → d • p ∈ (⟨d • C.center, d * C.radius⟩ :
          EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
    intro C p hp
    rw [EuclideanGeometry.mem_sphere] at hp ⊢
    rw [dist_smul_eq hd, hp]
  refine ⟨?_, ?_⟩
  · intro C_P C_Q hOP hP₁ hP₂ hOQ hQ₁ hQ₂
    have hrad := huniq ⟨d⁻¹ • C_P.center, d⁻¹ * C_P.radius⟩
      ⟨d⁻¹ • C_Q.center, d⁻¹ * C_Q.radius⟩
      (hmem_inv C_P origin2 (by rw [smul_origin2]; exact hOP))
      (hmem_inv C_P _ (by dsimp only [P₁] at hP₁; rw [smul_lemma3Pt hd.ne']; exact hP₁))
      (hmem_inv C_P _ (by dsimp only [P₂] at hP₂; rw [smul_lemma3Pt hd.ne']; exact hP₂))
      (hmem_inv C_Q origin2 (by rw [smul_origin2]; exact hOQ))
      (hmem_inv C_Q _ (by rw [hQ₁_eq]; exact hQ₁))
      (hmem_inv C_Q _ (by rw [hQ₂_eq]; exact hQ₂))
    exact mul_left_cancel₀ (inv_ne_zero hd.ne') hrad
  · obtain ⟨C_P', C_Q', hOP', hP₁', hP₂', hOQ', hQ₁', hQ₂'⟩ := hex
    refine ⟨⟨d • C_P'.center, d * C_P'.radius⟩, ⟨d • C_Q'.center, d * C_Q'.radius⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← smul_origin2 d]; exact hmem_fwd C_P' origin2 hOP'
    · dsimp only [P₁]; rw [← smul_lemma3Pt hd.ne']; exact hmem_fwd C_P' _ hP₁'
    · dsimp only [P₂]; rw [← smul_lemma3Pt hd.ne']; exact hmem_fwd C_P' _ hP₂'
    · rw [← smul_origin2 d]; exact hmem_fwd C_Q' origin2 hOQ'
    · rw [← hQ₁_eq]; exact hmem_fwd C_Q' _ hQ₁'
    · rw [← hQ₂_eq]; exact hmem_fwd C_Q' _ hQ₂'

/-- Explicit non-vacuity witness showing that the hypotheses of Lemma 3
(`lemma3_part1`, `lemma3_part2`, and `lemma3_part3`) are jointly satisfiable. -/
theorem lemma3_witness :
    ∃ q₁ q₂ u m : ℝ,
      q₁ < q₂ ∧ u < 0 ∧ q₂ < m ∧ -u < m - q₂ ∧
      let x₁ := lemma3Abscissa u m q₁
      let x₂ := lemma3Abscissa u m q₂
      dist (planePt x₁ (q₁ * x₁)) (planePt x₂ (q₂ * x₂)) =
        dist (planePt 1 q₁) (planePt 1 q₂) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : -(2 / Real.sqrt 5) < 0 := neg_lt_zero.mpr (by positivity)
  refine ⟨0, 1, -(2 / Real.sqrt 5), 2, by norm_num, hu, by norm_num, ?_, ?_⟩
  · have hdiv : 2 / Real.sqrt 5 < 1 := (div_lt_one hs5).mpr h2_lt
    linarith
  · refine (@lemma3_chord_eq_iff 0 1 _ 2 (by norm_num) hu (by norm_num)).mpr ?_
    have hsq : Real.sqrt (1 + (2 : ℝ) ^ 2) = Real.sqrt 5 := by norm_num
    rw [hsq]
    field_simp [hs5.ne']
    ring

end Papers.arxiv_2305_07873
