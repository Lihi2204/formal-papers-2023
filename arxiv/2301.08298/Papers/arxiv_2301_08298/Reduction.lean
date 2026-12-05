module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.InvariantMeasure

/-!
# Circle Null-Measure, Joint Continuity, and $C$-Computability of $C^s(S)$ (Theorem 7)

This module completes Section 2.1 of Marta Llorente, María Eugenia Mera, and Manuel Morán,
*"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Null measure of Euclidean circles under $\mu^*$**:
   `sierpinskiMeasure_sphere_eq_zero` ($\mu^*(\partial B(x, d)) = 0$ for every $x \in \mathbb{R}^2$
   and $d \in \mathbb{R}$) and `sierpinskiMeasure_closedBall_eq_ball`
   ($\mu^*(B(x, d)) = \mu^*(U(x, d))$).
2. **Joint continuity of inverse density on $S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$**:
   `continuous_sierpinskiMeasure_closedBall`, `sierpinskiMeasure_closedBall_pos`, and
   `continuousOn_inv_closedBallDensity`.
3. **Theorem 7 ($C$-computability of $C^s(S)$, `\label{Reduction1}` / `\label{result-Cs}`)**:
   `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_cylinder_zero_one`,
   `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_Icc`, and
   `exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket` (existence of a minimizer
   $(x^*, d^*) \in S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$ attaining $C^s(S)$).

## Main declarations

- `sierpinskiMeasure_sphere_eq_zero`, `sierpinskiMeasure_closedBall_eq_ball`,
  `continuous_sierpinskiMeasure_closedBall`, `sierpinskiMeasure_closedBall_pos`,
  `invClosedBallDensityReal`, `continuousOn_inv_closedBallDensity`.
- `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_cylinder_zero_one`,
  `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_Icc`,
  `exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket`.

## Source correspondence

- Section 2.1: Theorem 7,
  symmetries $\pi_0, \pi_1, \pi_2, \pi_4$, internal homothety $h$, and attainment of the minimum
  on the compact domain $S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$.
- Section 2.2, item 4: $\mu^*(\partial B(x, d)) = 0$.

## Formalization Notes

None in Section 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Filter TopologicalSpace Metric
open scoped ENNReal NNReal Topology

/-! ### Circle Null-Measure and Joint Continuity of Inverse Closed-Ball Density -/

section CircleNullMeasureAndContinuity

lemma sierpinskiGasket_eq_iUnion_length (k : ℕ) :
    sierpinskiGasket =
      ⋃ (w : Word (Fin 3)) (_hw : w.length = k), sierpinskiCylinder w := by
  induction k with
  | zero =>
    ext z; simp only [mem_iUnion, List.length_eq_zero_iff, exists_prop]
    exact ⟨fun hz ↦ ⟨[], rfl, by simpa using hz⟩, by rintro ⟨_, rfl, hz⟩; simpa using hz⟩
  | succ k ih =>
    ext z; rw [ih]; simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨w, hw, hz⟩
      rw [sierpinskiCylinder_eq_union_children w] at hz
      rcases hz with (hz0 | hz1) | hz2
      · exact ⟨w ++ [0], by simp [hw], hz0⟩
      · exact ⟨w ++ [1], by simp [hw], hz1⟩
      · exact ⟨w ++ [2], by simp [hw], hz2⟩
    · rintro ⟨w', hw', hz'⟩
      have hne : w' ≠ [] := by intro h0; subst h0; simp at hw'
      refine ⟨w'.dropLast, by simp [hw'], ?_⟩
      have happ : w'.dropLast ++ [w'.getLast hne] = w' := List.dropLast_append_getLast hne
      rw [← happ] at hz'
      exact sierpinskiCylinder_append_subset _ _ hz'

lemma dist_le_half_pow_of_mem_sierpinskiCylinder {w : Word (Fin 3)}
    {p y : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ sierpinskiCylinder w) (hy : y ∈ sierpinskiCylinder w) :
    dist y p ≤ (1 / 2 : ℝ) ^ w.length := by
  rw [sierpinskiCylinder_eq_image_wordMap] at hp hy
  rcases hp with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  rw [dist_wordMap_sierpinskiSim]
  calc (1 / 2 : ℝ) ^ w.length * dist v u
      ≤ (1 / 2 : ℝ) ^ w.length * 1 := mul_le_mul_of_nonneg_left
          (dist_le_one_of_mem_sierpinskiTriangle
            (sierpinskiGasket_subset_sierpinskiTriangle hv)
            (sierpinskiGasket_subset_sierpinskiTriangle hu))
          (by positivity)
    _ = (1 / 2 : ℝ) ^ w.length := mul_one _

private lemma dist_sq_eq_coord_local (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [← dist_sq_euclideanVec2 (u 0) (u 1) (v 0) (v 1), euclideanVec2_eta, euclideanVec2_eta]

private lemma disjoint_cylinder_sphere_of_mem {w : Word (Fin 3)}
    {p x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hp : p ∈ sierpinskiCylinder w) (hfar : (1 / 2 : ℝ) ^ w.length < |dist p x - d|) :
    Disjoint (sierpinskiCylinder w) (Metric.sphere x d) := by
  rw [Set.disjoint_left]
  intro y hy hysph
  rw [Metric.mem_sphere] at hysph
  have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hp hy
  have h2 : |dist p x - d| ≤ dist y p := by
    rw [← hysph]
    calc |dist p x - dist y x| ≤ dist p y := abs_dist_sub_le p y x
      _ = dist y p := dist_comm p y
  linarith

private lemma mem_sierpinskiCylinder_replicate (i : Fin 3) (k : ℕ) :
    sierpinskiVertex i ∈ sierpinskiCylinder (List.replicate k i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, sierpinskiCylinder_cons]
    exact ⟨sierpinskiVertex i, ih, sierpinskiSim_vertex_self i⟩

private lemma exists_word_length_nine_disjoint_sphere
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ w : Word (Fin 3), w.length = 9 ∧
      Disjoint (sierpinskiCylinder w) (Metric.sphere x d) := by
  by_cases hd7 : d ≤ 7
  · let p₀ : EuclideanSpace ℝ (Fin 2) := sierpinskiVertex 0
    let p₁ : EuclideanSpace ℝ (Fin 2) := sierpinskiSim 0 (sierpinskiSim 0 (sierpinskiVertex 1))
    let p₂ : EuclideanSpace ℝ (Fin 2) := sierpinskiVertex 1
    let w₀ : Word (Fin 3) := List.replicate 9 0
    let w₁ : Word (Fin 3) := 0 :: 0 :: List.replicate 7 1
    let w₂ : Word (Fin 3) := List.replicate 9 1
    have hp₀_mem : p₀ ∈ sierpinskiCylinder w₀ := mem_sierpinskiCylinder_replicate 0 9
    have hp₁_mem : p₁ ∈ sierpinskiCylinder w₁ := by
      dsimp [p₁, w₁]; rw [sierpinskiCylinder_cons, sierpinskiCylinder_cons]
      exact ⟨_, ⟨_, mem_sierpinskiCylinder_replicate 1 7, rfl⟩, rfl⟩
    have hp₂_mem : p₂ ∈ sierpinskiCylinder w₂ := mem_sierpinskiCylinder_replicate 1 9
    have hp₁_coord : p₁ = euclideanVec2 (1 / 4) 0 := by
      rw [← euclideanVec2_eta p₁]
      apply euclideanVec2_eq_iff.mpr
      constructor
      · simp [p₁]; norm_num
      · simp [p₁]
    let q₀ : ℝ := dist p₀ x ^ 2 - d ^ 2
    let q₁ : ℝ := dist p₁ x ^ 2 - d ^ 2
    let q₂ : ℝ := dist p₂ x ^ 2 - d ^ 2
    have hq_id : 4 * q₁ - q₂ - 3 * q₀ = -(3 / 4 : ℝ) := by
      dsimp [q₀, q₁, q₂, p₀, p₂]
      rw [hp₁_coord, dist_sq_eq_coord_local, dist_sq_eq_coord_local, dist_sq_eq_coord_local]
      simp only [sierpinskiVertex_zero, sierpinskiVertex_one, euclideanVec2_apply_zero,
        euclideanVec2_apply_one]
      ring
    have hmax : (3 / 32 : ℝ) ≤ |q₀| ∨ (3 / 32 : ℝ) ≤ |q₁| ∨ (3 / 32 : ℝ) ≤ |q₂| := by
      have habs : (3 / 4 : ℝ) ≤ 4 * |q₁| + |q₂| + 3 * |q₀| := by
        have h1 : |4 * q₁ - q₂ - 3 * q₀| = 3 / 4 := by
          rw [hq_id, abs_neg, abs_of_pos (by norm_num)]
        calc (3 / 4 : ℝ) = |(4 * q₁ - q₂) - 3 * q₀| := h1.symm
          _ ≤ |4 * q₁ - q₂| + |3 * q₀| := abs_sub _ _
          _ ≤ (|4 * q₁| + |q₂|) + |3 * q₀| := add_le_add (abs_sub _ _) le_rfl
          _ = 4 * |q₁| + |q₂| + 3 * |q₀| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      by_contra hnot
      push Not at hnot
      linarith
    have hfar_of_q : ∀ p : EuclideanSpace ℝ (Fin 2),
        (3 / 32 : ℝ) ≤ |dist p x ^ 2 - d ^ 2| → (1 / 2 : ℝ) ^ 9 < |dist p x - d| := by
      intro p hq
      by_contra hle
      push Not at hle
      have hdist_le : dist p x ≤ d + (1 / 2 : ℝ) ^ 9 := by
        have := (le_abs_self (dist p x - d)).trans hle
        linarith
      have hsum_le : dist p x + d ≤ 15 := by linarith
      have hprod : |dist p x ^ 2 - d ^ 2| ≤ (1 / 2 : ℝ) ^ 9 * 15 := by
        have hfac : dist p x ^ 2 - d ^ 2 = (dist p x - d) * (dist p x + d) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist p x + d)]
        exact mul_le_mul hle hsum_le (by positivity) (by positivity)
      norm_num at hprod
      linarith
    rcases hmax with hq₀ | hq₁ | hq₂
    · exact ⟨w₀, by simp [w₀],
        disjoint_cylinder_sphere_of_mem hp₀_mem (by simpa [w₀] using hfar_of_q p₀ hq₀)⟩
    · exact ⟨w₁, by simp [w₁],
        disjoint_cylinder_sphere_of_mem hp₁_mem (by simpa [w₁] using hfar_of_q p₁ hq₁)⟩
    · exact ⟨w₂, by simp [w₂],
        disjoint_cylinder_sphere_of_mem hp₂_mem (by simpa [w₂] using hfar_of_q p₂ hq₂)⟩
  · push Not at hd7
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hsq3]
    have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hsq3]; norm_num
    let u₀ : ℝ := dist (sierpinskiVertex 0) x ^ 2 - d ^ 2
    let u₁ : ℝ := dist (sierpinskiVertex 1) x ^ 2 - d ^ 2
    let u₂ : ℝ := dist (sierpinskiVertex 2) x ^ 2 - d ^ 2
    have hcent_id : (u₁ - u₀) ^ 2 + (4 / 3 : ℝ) * (u₂ - (1 / 2 : ℝ) * u₀ - (1 / 2 : ℝ) * u₁) ^ 2 =
        4 * dist x sierpinskiBarycenter ^ 2 := by
      dsimp [u₀, u₁, u₂]
      rw [dist_sq_eq_coord_local, dist_sq_eq_coord_local, dist_sq_eq_coord_local,
        dist_sq_eq_coord_local]
      simp only [sierpinskiVertex_zero, sierpinskiVertex_one, sierpinskiVertex_two,
        sierpinskiBarycenter_apply_zero, sierpinskiBarycenter_apply_one,
        euclideanVec2_apply_zero, euclideanVec2_apply_one]
      ring_nf; rw [hsq3, hsq3_3, hsq3_4]; ring
    by_contra hall
    push Not at hall
    have hfar_all : ∀ i : Fin 3, |dist (sierpinskiVertex i) x - d| ≤ (1 / 2 : ℝ) ^ 9 := by
      intro i
      by_contra hgt
      push Not at hgt
      exact hall (List.replicate 9 i) (by simp)
        (disjoint_cylinder_sphere_of_mem (mem_sierpinskiCylinder_replicate i 9)
          (by simpa using hgt))
    have hu_bound : ∀ i : Fin 3,
        |dist (sierpinskiVertex i) x ^ 2 - d ^ 2| ≤ (1 / 2 : ℝ) ^ 9 * (2 * d + 1) := by
      intro i
      have hhi : dist (sierpinskiVertex i) x ≤ d + (1 / 2 : ℝ) ^ 9 := by
        have := (le_abs_self (dist (sierpinskiVertex i) x - d)).trans (hfar_all i)
        linarith
      have hsum : dist (sierpinskiVertex i) x + d ≤ 2 * d + 1 := by linarith
      have hfac : dist (sierpinskiVertex i) x ^ 2 - d ^ 2 =
          (dist (sierpinskiVertex i) x - d) * (dist (sierpinskiVertex i) x + d) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist (sierpinskiVertex i) x + d)]
      exact mul_le_mul (hfar_all i) hsum (by positivity) (by positivity)
    have hu₀ : |u₀| ≤ (1 / 2 : ℝ) ^ 9 * (2 * d + 1) := hu_bound 0
    have hu₁ : |u₁| ≤ (1 / 2 : ℝ) ^ 9 * (2 * d + 1) := hu_bound 1
    have hu₂ : |u₂| ≤ (1 / 2 : ℝ) ^ 9 * (2 * d + 1) := hu_bound 2
    have hlhs : (u₁ - u₀) ^ 2 + (4 / 3 : ℝ) * (u₂ - (1 / 2 : ℝ) * u₀ - (1 / 2 : ℝ) * u₁) ^ 2 ≤
        (1 / 1000 : ℝ) * (2 * d + 1) ^ 2 := by
      have ha : |u₁ - u₀| ≤ 2 * ((1 / 2 : ℝ) ^ 9 * (2 * d + 1)) := by
        calc |u₁ - u₀| ≤ |u₁| + |u₀| := abs_sub _ _
          _ ≤ (1 / 2 : ℝ) ^ 9 * (2 * d + 1) + (1 / 2 : ℝ) ^ 9 * (2 * d + 1) :=
              add_le_add hu₁ hu₀
          _ = 2 * ((1 / 2 : ℝ) ^ 9 * (2 * d + 1)) := by ring
      have hb : |u₂ - (1 / 2 : ℝ) * u₀ - (1 / 2 : ℝ) * u₁| ≤
          2 * ((1 / 2 : ℝ) ^ 9 * (2 * d + 1)) := by
        calc |u₂ - (1 / 2 : ℝ) * u₀ - (1 / 2 : ℝ) * u₁|
              ≤ |u₂ - (1 / 2 : ℝ) * u₀| + |(1 / 2 : ℝ) * u₁| := abs_sub _ _
          _ ≤ (|u₂| + |(1 / 2 : ℝ) * u₀|) + |(1 / 2 : ℝ) * u₁| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = |u₂| + (1 / 2 : ℝ) * |u₀| + (1 / 2 : ℝ) * |u₁| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ _ := by linarith
      have ha2 : (u₁ - u₀) ^ 2 ≤ (2 * ((1 / 2 : ℝ) ^ 9 * (2 * d + 1))) ^ 2 :=
        sq_le_sq.mpr (ha.trans (le_abs_self _))
      have hb2 : (u₂ - (1 / 2 : ℝ) * u₀ - (1 / 2 : ℝ) * u₁) ^ 2 ≤
          (2 * ((1 / 2 : ℝ) ^ 9 * (2 * d + 1))) ^ 2 :=
        sq_le_sq.mpr (hb.trans (le_abs_self _))
      nlinarith
    have hdist_xb : d - 2 ≤ dist x sierpinskiBarycenter := by
      have h0_lo : d - (1 / 2 : ℝ) ^ 9 ≤ dist (sierpinskiVertex 0) x := by
        have := (neg_le_abs (dist (sierpinskiVertex 0) x - d)).trans (hfar_all 0)
        linarith
      have hxb0 : dist (sierpinskiVertex 0) sierpinskiBarycenter ≤ 1 := by
        rw [dist_sierpinskiVertex_sierpinskiBarycenter]
        have : Real.sqrt 3 ≤ 2 := by
          rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        linarith
      have htri := dist_triangle (sierpinskiVertex 0) sierpinskiBarycenter x
      have hcomm := dist_comm sierpinskiBarycenter x
      have hpow9 : (1 / 2 : ℝ) ^ 9 ≤ 1 := by norm_num
      linarith
    have hrhs : 4 * (d - 2) ^ 2 ≤ 4 * dist x sierpinskiBarycenter ^ 2 := by nlinarith
    nlinarith

private lemma sphere_measure_le_of_exists_disjoint_word (k : ℕ)
    (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hw₀ : ∃ w₀ : Word (Fin 3), w₀.length = k ∧
      Disjoint (sierpinskiCylinder w₀) (Metric.sphere y r)) :
    (sierpinskiMeasure (Metric.sphere y r)).toReal ≤
      (1 - (1 / 3 : ℝ) ^ k) *
        ⨆ (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
          (sierpinskiMeasure (Metric.sphere z ρ)).toReal := by
  let M : ℝ := ⨆ (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
    (sierpinskiMeasure (Metric.sphere z ρ)).toReal
  have hM_bdd : ∀ z : EuclideanSpace ℝ (Fin 2),
      BddAbove (Set.range fun ρ : ℝ ↦ (sierpinskiMeasure (Metric.sphere z ρ)).toReal) := by
    intro z; refine ⟨1, ?_⟩; rintro _ ⟨ρ, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hM_outer_bdd : BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
      ⨆ ρ : ℝ, (sierpinskiMeasure (Metric.sphere z ρ)).toReal) := by
    refine ⟨1, ?_⟩; rintro _ ⟨z, rfl⟩
    refine ciSup_le fun ρ ↦ ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg
    ((le_ciSup (hM_bdd y) r).trans (le_ciSup hM_outer_bdd y))
  obtain ⟨w₀, hw₀_len, hw₀_disj⟩ := hw₀
  let f₀ : Fin k → Fin 3 := fun i ↦ w₀[i.1]'(hw₀_len ▸ i.2)
  have hf₀_eq : List.ofFn f₀ = w₀ := by
    apply List.ext_getElem (by simp [hw₀_len])
    intro i hi1 hi2
    simp [f₀]
  let F_k : Finset (Fin k → Fin 3) := Finset.univ
  have hsplit : Metric.sphere y r ⊆
      sierpinskiGasketᶜ ∪
        ⋃ f ∈ F_k.erase f₀, (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f)) := by
    intro z hz
    by_cases hzS : z ∈ sierpinskiGasket
    · refine Or.inr ?_
      rw [sierpinskiGasket_eq_iUnion_length k] at hzS
      simp only [mem_iUnion, exists_prop] at hzS ⊢
      rcases hzS with ⟨w, hw, hzw⟩
      let f : Fin k → Fin 3 := fun i ↦ w[i.1]'(hw ▸ i.2)
      have hf_eq : List.ofFn f = w := by
        apply List.ext_getElem (by simp [hw])
        intro i hi1 hi2
        simp [f]
      have hf_ne : f ≠ f₀ := by
        intro heq
        have hw_eq : w = w₀ := by rw [← hf_eq, heq, hf₀_eq]
        exact Set.disjoint_left.mp hw₀_disj (hw_eq ▸ hzw) hz
      exact ⟨f, Finset.mem_erase.mpr ⟨hf_ne, Finset.mem_univ f⟩, hz, hf_eq ▸ hzw⟩
    · exact Or.inl hzS
  have hmeas_le : sierpinskiMeasure (Metric.sphere y r) ≤
      ∑ f ∈ F_k.erase f₀,
        sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f)) := by
    calc sierpinskiMeasure (Metric.sphere y r)
        ≤ sierpinskiMeasure (sierpinskiGasketᶜ ∪
            ⋃ f ∈ F_k.erase f₀, (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f))) :=
          measure_mono hsplit
      _ ≤ sierpinskiMeasure sierpinskiGasketᶜ +
            sierpinskiMeasure
              (⋃ f ∈ F_k.erase f₀, (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f))) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ f ∈ F_k.erase f₀,
            sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f)) := by
          rw [sierpinskiMeasure_sierpinskiGasket_compl]
          exact add_le_add_right
            (MeasureTheory.measure_biUnion_finset_le (μ := sierpinskiMeasure) (F_k.erase f₀)
              (fun f ↦ Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f))) 0
      _ = ∑ f ∈ F_k.erase f₀,
            sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f)) :=
          zero_add _
  have hterm : ∀ f ∈ F_k.erase f₀,
      (sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f))).toReal ≤
        (1 / 3 : ℝ) ^ k * M := by
    intro f _
    let w : Word (Fin 3) := List.ofFn f
    have hw_len : w.length = k := by simp [w]
    have hbij_w : Function.Bijective (wordMap sierpinskiSim w) := by
      induction w with
      | nil => exact Function.bijective_id
      | cons i u ih => rw [wordMap_cons]; exact (bijective_sierpinskiSim i).comp ih
    have hdist_w : ∀ u v, dist (wordMap sierpinskiSim w u) (wordMap sierpinskiSim w v) =
        (1 / 2 : ℝ) ^ k * dist u v := fun u v ↦ by
      rw [dist_wordMap_sierpinskiSim, hw_len]
    have hrw_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨y', hy'⟩ := hbij_w.2 y
    have hsph_img : wordMap sierpinskiSim w '' Metric.sphere y' (r / (1 / 2 : ℝ) ^ k) =
        Metric.sphere y r := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Metric.mem_sphere, ← hy', hdist_w, Metric.mem_sphere.mp hu]
        field_simp
      · intro hz
        obtain ⟨u, rfl⟩ := hbij_w.2 z
        refine ⟨u, Metric.mem_sphere.mpr ?_, rfl⟩
        have h := Metric.mem_sphere.mp hz
        rw [← hy', hdist_w] at h
        field_simp; linarith
    have hinter_eq : Metric.sphere y r ∩ sierpinskiCylinder w =
        wordMap sierpinskiSim w ''
          (Metric.sphere y' (r / (1 / 2 : ℝ) ^ k) ∩ sierpinskiGasket) := by
      rw [sierpinskiCylinder_eq_image_wordMap, ← hsph_img, ← image_inter hbij_w.1]
    have hscale_w : sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder w) =
        ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ sierpinskiDim) *
          sierpinskiMeasure (Metric.sphere y' (r / (1 / 2 : ℝ) ^ k) ∩ sierpinskiGasket) := by
      rw [hinter_eq]
      refine sierpinskiMeasure_image_of_inter_eq hrw_pos hbij_w hdist_w ?_
      rw [Set.inter_eq_left.mpr inter_subset_right,
        Set.inter_eq_left.mpr ((image_mono inter_subset_right).trans
          (by rw [← sierpinskiCylinder_eq_image_wordMap]
              exact sierpinskiCylinder_subset_sierpinskiGasket w))]
    have hpowk : ((1 / 2 : ℝ) ^ k) ^ sierpinskiDim = (1 / 3 : ℝ) ^ k := by
      have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      calc ((1 / 2 : ℝ) ^ k) ^ sierpinskiDim
          = (1 / 2 : ℝ) ^ ((k : ℝ) * sierpinskiDim) :=
            (Real.rpow_natCast_mul hhalf k sierpinskiDim).symm
        _ = (1 / 2 : ℝ) ^ (sierpinskiDim * (k : ℝ)) := by rw [mul_comm]
        _ = ((1 / 2 : ℝ) ^ sierpinskiDim) ^ k :=
            Real.rpow_mul_natCast hhalf sierpinskiDim k
        _ = (1 / 3 : ℝ) ^ k := by rw [half_rpow_sierpinskiDim]
    have hle_sph : sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder w) ≤
        ENNReal.ofReal ((1 / 3 : ℝ) ^ k) *
          sierpinskiMeasure (Metric.sphere y' (r / (1 / 2 : ℝ) ^ k)) := by
      rw [hscale_w, hpowk]
      exact mul_le_mul_right (measure_mono inter_subset_left) _
    calc (sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder w)).toReal
        ≤ (ENNReal.ofReal ((1 / 3 : ℝ) ^ k) *
            sierpinskiMeasure (Metric.sphere y' (r / (1 / 2 : ℝ) ^ k))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            hle_sph
      _ = (1 / 3 : ℝ) ^ k *
            (sierpinskiMeasure (Metric.sphere y' (r / (1 / 2 : ℝ) ^ k))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      _ ≤ (1 / 3 : ℝ) ^ k * M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_ciSup (hM_bdd y') (r / (1 / 2 : ℝ) ^ k)).trans (le_ciSup hM_outer_bdd y')
  have hcard_erase : (F_k.erase f₀).card ≤ 3 ^ k - 1 := by
    have hcard_F : F_k.card = 3 ^ k := by simp [F_k]
    rw [Finset.card_erase_of_mem (Finset.mem_univ f₀), hcard_F]
  have hcard_r : ((F_k.erase f₀).card : ℝ) ≤ (3 : ℝ) ^ k - 1 := by
    have h1 : ((F_k.erase f₀).card : ℝ) + 1 ≤ (3 : ℝ) ^ k := by
      have h2 : (F_k.erase f₀).card + 1 ≤ 3 ^ k := by
        have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
        omega
      exact_mod_cast h2
    linarith
  calc (sierpinskiMeasure (Metric.sphere y r)).toReal
      ≤ (∑ f ∈ F_k.erase f₀,
          sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hmeas_le
    _ = ∑ f ∈ F_k.erase f₀,
          (sierpinskiMeasure (Metric.sphere y r ∩ sierpinskiCylinder (List.ofFn f))).toReal :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ _f ∈ F_k.erase f₀, ((1 / 3 : ℝ) ^ k * M) := Finset.sum_le_sum hterm
    _ = ((F_k.erase f₀).card : ℝ) * ((1 / 3 : ℝ) ^ k * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((3 : ℝ) ^ k - 1) * ((1 / 3 : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = (1 - (1 / 3 : ℝ) ^ k) * M := by
        have h3k : (3 : ℝ) ^ k * (1 / 3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        nlinarith

/-- Every Euclidean circle $\partial B(x, d)$ ($x \in \mathbb{R}^2$, $d \in \mathbb{R}$) has
$\mu^*$-measure zero: $\mu^*(\partial B(x, d)) = 0$. -/
theorem sierpinskiMeasure_sphere_eq_zero (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sierpinskiMeasure (Metric.sphere x d) = 0 := by
  have hempty_of_lt : ∀ (z : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}, ρ < 0 → Metric.sphere z ρ = ∅ := by
    intro z ρ hρ; ext w; simp only [Metric.mem_sphere, mem_empty_iff_false, iff_false]
    linarith [dist_nonneg (x := w) (y := z)]
  by_cases hd : d < 0
  · rw [hempty_of_lt x hd, measure_empty]
  push Not at hd
  let M : ℝ := ⨆ (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
    (sierpinskiMeasure (Metric.sphere y r)).toReal
  have hM_bdd : ∀ y : EuclideanSpace ℝ (Fin 2),
      BddAbove (Set.range fun r : ℝ ↦ (sierpinskiMeasure (Metric.sphere y r)).toReal) := by
    intro y; refine ⟨1, ?_⟩; rintro _ ⟨r, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hM_outer_bdd : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin 2) ↦
      ⨆ r : ℝ, (sierpinskiMeasure (Metric.sphere y r)).toReal) := by
    refine ⟨1, ?_⟩; rintro _ ⟨y, rfl⟩
    refine ciSup_le fun r ↦ ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg
    ((le_ciSup (hM_bdd x) d).trans (le_ciSup hM_outer_bdd x))
  have hM_le : M ≤ (1 - (1 / 3 : ℝ) ^ 9) * M := by
    refine ciSup_le fun y ↦ ciSup_le fun r ↦ ?_
    by_cases hr : r < 0
    · rw [hempty_of_lt y hr, measure_empty, ENNReal.toReal_zero]
      positivity
    · push Not at hr
      exact sphere_measure_le_of_exists_disjoint_word 9 y r
        (exists_word_length_nine_disjoint_sphere y hr)
  have hM_zero : M = 0 := by nlinarith
  have h0 : (sierpinskiMeasure (Metric.sphere x d)).toReal = 0 :=
    le_antisymm (hM_zero ▸ ((le_ciSup (hM_bdd x) d).trans (le_ciSup hM_outer_bdd x)))
      ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)

/-- Equality of open-ball and closed-ball $\mu^*$-measures: $\mu^*(B(x, d)) = \mu^*(U(x, d))$.
-/
theorem sierpinskiMeasure_closedBall_eq_ball (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sierpinskiMeasure (Metric.closedBall x d) = sierpinskiMeasure (Metric.ball x d) := by
  refine le_antisymm ?_ (measure_mono Metric.ball_subset_closedBall)
  calc sierpinskiMeasure (Metric.closedBall x d)
      = sierpinskiMeasure (Metric.ball x d ∪ Metric.sphere x d) := by
          rw [Metric.ball_union_sphere]
    _ ≤ sierpinskiMeasure (Metric.ball x d) + sierpinskiMeasure (Metric.sphere x d) :=
          measure_union_le _ _
    _ = sierpinskiMeasure (Metric.ball x d) := by
          rw [sierpinskiMeasure_sphere_eq_zero, add_zero]

/-- Joint continuity of $(x, d) \mapsto \mu^*(B(x, d))$ on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem continuous_sierpinskiMeasure_closedBall :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (sierpinskiMeasure (Metric.closedBall p.1 p.2)).toReal := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  have hx : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hu
  have hd : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hu
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun N ↦ ⋂ k ≥ N, Metric.closedBall (u k).1 (u k).2
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun N ↦ ⋃ k ≥ N, Metric.closedBall (u k).1 (u k).2
  have hA_mono : Monotone A := fun m n hmn y hy ↦
    mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hy k (hmn.trans hk)
  have hB_anti : Antitone B := fun m n hmn y hy ↦ by
    rcases mem_iUnion₂.mp hy with ⟨k, hk, hky⟩
    exact mem_iUnion₂.mpr ⟨k, hmn.trans hk, hky⟩
  have hball_sub_iUnion : Metric.ball p.1 p.2 ⊆ ⋃ N, A N := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have ht : Tendsto (fun k ↦ dist y (u k).1 - (u k).2) atTop (𝓝 (dist y p.1 - p.2)) :=
      (tendsto_const_nhds.dist hx).sub hd
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 0 (sub_neg.mpr hy))
    refine mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun k hk ↦ Metric.mem_closedBall.mpr ?_⟩
    linarith [hN k hk]
  have hiInter_sub_closedBall : (⋂ N, B N) ⊆ Metric.closedBall p.1 p.2 := by
    intro y hy
    rw [Metric.mem_closedBall]
    by_contra hgt
    push Not at hgt
    have ht : Tendsto (fun k ↦ dist y (u k).1 - (u k).2) atTop (𝓝 (dist y p.1 - p.2)) :=
      (tendsto_const_nhds.dist hx).sub hd
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).1 0 (sub_pos.mpr hgt))
    rcases mem_iUnion₂.mp (mem_iInter.mp hy N) with ⟨k, hk, hky⟩
    have := Metric.mem_closedBall.mp hky
    linarith [hN k hk]
  have hA_lim : Tendsto (fun N ↦ sierpinskiMeasure (A N)) atTop
      (𝓝 (sierpinskiMeasure (⋃ N, A N))) := tendsto_measure_iUnion_atTop hA_mono
  have hB_lim : Tendsto (fun N ↦ sierpinskiMeasure (B N)) atTop
      (𝓝 (sierpinskiMeasure (⋂ N, B N))) :=
    tendsto_measure_iInter_atTop (fun N ↦ (NullMeasurableSet.iUnion fun k ↦
      NullMeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.nullMeasurableSet))
      hB_anti ⟨0, measure_ne_top _ _⟩
  have hlo : sierpinskiMeasure (Metric.closedBall p.1 p.2) ≤ sierpinskiMeasure (⋃ N, A N) := by
    rw [sierpinskiMeasure_closedBall_eq_ball]; exact measure_mono hball_sub_iUnion
  have hhi : sierpinskiMeasure (⋂ N, B N) ≤ sierpinskiMeasure (Metric.closedBall p.1 p.2) :=
    measure_mono hiInter_sub_closedBall
  have hAB_le : sierpinskiMeasure (⋃ N, A N) ≤ sierpinskiMeasure (⋂ N, B N) :=
    measure_mono (iUnion_subset fun N ↦ subset_iInter fun M y hy ↦
      mem_iUnion₂.mpr ⟨max N M, le_max_right N M,
        mem_iInter₂.mp hy (max N M) (le_max_left N M)⟩)
  have hA_eq : sierpinskiMeasure (⋃ N, A N) = sierpinskiMeasure (Metric.closedBall p.1 p.2) :=
    le_antisymm (hAB_le.trans hhi) hlo
  have hB_eq : sierpinskiMeasure (⋂ N, B N) = sierpinskiMeasure (Metric.closedBall p.1 p.2) :=
    le_antisymm hhi (hlo.trans hAB_le)
  rw [hA_eq] at hA_lim
  rw [hB_eq] at hB_lim
  have h_enn : Tendsto (fun N ↦ sierpinskiMeasure (Metric.closedBall (u N).1 (u N).2)) atTop
      (𝓝 (sierpinskiMeasure (Metric.closedBall p.1 p.2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hA_lim.congr' (Eventually.of_forall fun _ ↦ rfl))
      (hB_lim.congr' (Eventually.of_forall fun _ ↦ rfl))
      (Eventually.of_forall fun N ↦ measure_mono fun y hy ↦ mem_iInter₂.mp hy N le_rfl)
      (Eventually.of_forall fun N ↦ measure_mono fun y hy ↦ mem_iUnion₂.mpr ⟨N, le_rfl, hy⟩)
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h_enn

/-- Every closed ball $B(x, d)$ centered at $x \in S$ with radius $d > 0$ has strictly positive
$\mu^*$-measure: $\mu^*(B(x, d)) > 0$. -/
theorem sierpinskiMeasure_closedBall_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) {d : ℝ} (hd : 0 < d) :
    0 < sierpinskiMeasure (Metric.closedBall x d) := by
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 d hd)
  have hdecomp := hx
  rw [sierpinskiGasket_eq_iUnion_length k] at hdecomp
  simp only [mem_iUnion, exists_prop] at hdecomp
  rcases hdecomp with ⟨w, hw, hxw⟩
  have hsub : sierpinskiCylinder w ⊆ Metric.closedBall x d := fun y hyw ↦ by
    rw [Metric.mem_closedBall]
    have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hxw hyw
    rw [hw] at h1
    linarith [hk k le_rfl]
  calc (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) :=
        ENNReal.ofReal_pos.mpr (by positivity)
    _ = sierpinskiMeasure (sierpinskiCylinder w) := (sierpinskiMeasure_sierpinskiCylinder w).symm
    _ ≤ sierpinskiMeasure (Metric.closedBall x d) := measure_mono hsub

/-- Real-valued inverse $s$-density $(x, d) \mapsto (\theta_{\mu^*}^s(x, d))^{-1}$ for $x \in S$ and
$d > 0$. -/
noncomputable def invClosedBallDensityReal (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  ((closedBallDensity sierpinskiMeasure sierpinskiDim p.1 p.2)⁻¹).toReal

lemma invClosedBallDensityReal_def (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    invClosedBallDensityReal p =
      ((closedBallDensity sierpinskiMeasure sierpinskiDim p.1 p.2)⁻¹).toReal := rfl

lemma invClosedBallDensityReal_eq_div {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d) :
    invClosedBallDensityReal (x, d) =
      (2 * d) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall x d)).toReal := by
  have h2d_pos : ENNReal.ofReal (2 * d) ^ sierpinskiDim ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  rw [invClosedBallDensityReal_def, closedBallDensity_def,
    ENNReal.inv_div (Or.inr (measure_ne_top _ _)) (Or.inl h2d_pos),
    ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

lemma ofReal_invClosedBallDensityReal {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (invClosedBallDensityReal (x, d)) =
      (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ := by
  have h2d_pos : ENNReal.ofReal (2 * d) ^ sierpinskiDim ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have h2d_top : ENNReal.ofReal (2 * d) ^ sierpinskiDim ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top
  rw [invClosedBallDensityReal_def, ENNReal.ofReal_toReal]
  rw [closedBallDensity_def, ENNReal.inv_div (Or.inr (measure_ne_top _ _)) (Or.inl h2d_pos)]
  exact ENNReal.div_ne_top h2d_top (sierpinskiMeasure_closedBall_pos hx hd).ne'

/-- Joint continuity of $(x, d) \mapsto (\theta_{\mu^*}^s(x, d))^{-1}$ on the compact domain
$S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$. -/
theorem continuousOn_inv_closedBallDensity :
    ContinuousOn invClosedBallDensityReal
      (sierpinskiCylinder [0, 1] ×ˢ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcont_num : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (2 * p.2) ^ sierpinskiDim :=
    (continuous_const.mul continuous_snd).rpow_const fun _ ↦ Or.inr sierpinskiDim_pos.le
  have hcont_quot : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (2 * p.2) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall p.1 p.2)).toReal)
      (sierpinskiCylinder [0, 1] ×ˢ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8)) := by
    refine hcont_num.continuousOn.div continuous_sierpinskiMeasure_closedBall.continuousOn ?_
    intro p hp
    have hxS : p.1 ∈ sierpinskiGasket := sierpinskiCylinder_subset_sierpinskiGasket [0, 1] hp.1
    have hd_pos : 0 < p.2 := by linarith [hp.2.1]
    exact (ENNReal.toReal_pos (sierpinskiMeasure_closedBall_pos hxS hd_pos).ne'
      (measure_ne_top _ _)).ne'
  refine hcont_quot.congr fun p hp ↦ ?_
  have hd_pos : 0 < p.2 := by linarith [hp.2.1]
  exact invClosedBallDensityReal_eq_div hd_pos

end CircleNullMeasureAndContinuity

/-! ### Section 2.1: Theorem 7 ($C$-Computability of $C^s(S)$) -/

section Theorem7Reduction

private lemma closedBallDensity_sierpinskiReflect (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    closedBallDensity sierpinskiMeasure sierpinskiDim (sierpinskiReflect i x) d =
      closedBallDensity sierpinskiMeasure sierpinskiDim x d := by
  have h1 := closedBallDensity_sierpinskiMeasure_eq_of_inter_eq
    zero_lt_one (bijective_sierpinskiReflect i)
    (fun u v ↦ by rw [dist_sierpinskiReflect, one_mul])
    (x := x) (d := d) (by
      rw [one_mul, image_inter (bijective_sierpinskiReflect i).1,
        image_sierpinskiReflect_closedBall, image_sierpinskiReflect_sierpinskiGasket])
  rwa [one_mul] at h1

private lemma mem_cylinder_zero_decomp {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder [0]) :
    x ∈ sierpinskiCylinder [0, 0] ∨ x ∈ sierpinskiCylinder [0, 1] ∨
      x ∈ sierpinskiCylinder [0, 2] := by
  rw [sierpinskiCylinder_eq_union_children [0]] at hx
  dsimp only [List.cons_append, List.nil_append] at hx
  simpa [or_assoc] using hx

private lemma exists_density_equiv_zero_zero_or_zero_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) (d : ℝ) :
    ∃ x' ∈ sierpinskiCylinder [0, 0] ∪ sierpinskiCylinder [0, 1],
      AreDensityEquivalent x d x' d := by
  have to_zero : ∀ y ∈ sierpinskiCylinder [0],
      ∃ x' ∈ sierpinskiCylinder [0, 0] ∪ sierpinskiCylinder [0, 1],
        AreDensityEquivalent y d x' d := by
    intro y hy
    have hyS : y ∈ sierpinskiGasket := sierpinskiCylinder_subset_sierpinskiGasket [0] hy
    rcases mem_cylinder_zero_decomp hy with hy00 | hy01 | hy02
    · exact ⟨y, Or.inl hy00, hyS, hyS, rfl⟩
    · exact ⟨y, Or.inr hy01, hyS, hyS, rfl⟩
    · refine ⟨sierpinskiReflect 0 y, Or.inr ?_, hyS, ?_,
        (closedBallDensity_sierpinskiReflect 0 y d).symm⟩
      · rw [← image_sierpinskiReflect_zero_zero_two]; exact ⟨y, hy02, rfl⟩
      · rw [← image_sierpinskiReflect_sierpinskiGasket 0]; exact ⟨y, hyS, rfl⟩
  rw [sierpinskiGasket_eq_union_three] at hx
  rcases hx with (hx0 | hx1) | hx2
  · exact to_zero x hx0
  · have hx1' : sierpinskiReflect 2 x ∈ sierpinskiCylinder [0] := by
      rw [← image_sierpinskiReflect_two_one]; exact ⟨x, hx1, rfl⟩
    obtain ⟨x', hx', heq'⟩ := to_zero _ hx1'
    refine ⟨x', hx', AreDensityEquivalent.trans ?_ heq'⟩
    exact ⟨sierpinskiCylinder_subset_sierpinskiGasket [1] hx1,
      sierpinskiCylinder_subset_sierpinskiGasket [0] hx1',
      (closedBallDensity_sierpinskiReflect 2 x d).symm⟩
  · have hx2' : sierpinskiReflect 1 x ∈ sierpinskiCylinder [0] := by
      rw [← image_sierpinskiReflect_one_two]; exact ⟨x, hx2, rfl⟩
    obtain ⟨x', hx', heq'⟩ := to_zero _ hx2'
    refine ⟨x', hx', AreDensityEquivalent.trans ?_ heq'⟩
    exact ⟨sierpinskiCylinder_subset_sierpinskiGasket [2] hx2,
      sierpinskiCylinder_subset_sierpinskiGasket [0] hx2',
      (closedBallDensity_sierpinskiReflect 1 x d).symm⟩

private lemma reflectH4_step_of_mem_zero_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder [0, 0]) (d : ℝ) :
    sierpinskiReflectH4 x ∈ sierpinskiCylinder [0, 1] ∧
      (closedBallDensity sierpinskiMeasure sierpinskiDim (sierpinskiReflectH4 x) d)⁻¹ ≤
        (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ := by
  refine ⟨by rw [← image_sierpinskiReflectH4_zero_zero]; exact ⟨x, hx, rfl⟩, ?_⟩
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin 2),
      Metric.closedBall z d ∩ sierpinskiGasket =
        (Metric.closedBall z d ∩ sierpinskiCylinder [0]) ∪
          (Metric.closedBall z d ∩ (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])) := by
    intro z; ext y
    simp only [mem_inter_iff, mem_union, sierpinskiGasket_eq_union_three]
    grind
  have hS_null : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
      sierpinskiMeasure A = sierpinskiMeasure (A ∩ sierpinskiGasket) := by
    intro A
    have h1 : A ⊆ (A ∩ sierpinskiGasket) ∪ sierpinskiGasketᶜ := fun y hy ↦ by
      by_cases hyS : y ∈ sierpinskiGasket; exacts [Or.inl ⟨hy, hyS⟩, Or.inr hyS]
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc sierpinskiMeasure A
        ≤ sierpinskiMeasure ((A ∩ sierpinskiGasket) ∪ sierpinskiGasketᶜ) := measure_mono h1
      _ ≤ sierpinskiMeasure (A ∩ sierpinskiGasket) + sierpinskiMeasure sierpinskiGasketᶜ :=
          measure_union_le _ _
      _ = sierpinskiMeasure (A ∩ sierpinskiGasket) := by
          rw [sierpinskiMeasure_sierpinskiGasket_compl, add_zero]
  have h0_eq : sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩
      sierpinskiCylinder [0]) =
      sierpinskiMeasure (Metric.closedBall x d ∩ sierpinskiCylinder [0]) := by
    have h1 := sierpinskiMeasure_closedBall_inter_image zero_lt_one bijective_sierpinskiReflectH4
      (fun u v ↦ by rw [dist_sierpinskiReflectH4, one_mul])
      (sierpinskiCylinder_subset_sierpinskiGasket [0])
      (by rw [image_sierpinskiReflectH4_zero]; exact sierpinskiCylinder_subset_sierpinskiGasket [0])
      x d
    rw [one_mul, image_sierpinskiReflectH4_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    exact h1
  have h12_sub : Metric.closedBall x d ∩ (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2]) ⊆
      Metric.closedBall (sierpinskiReflectH4 x) d ∩
        (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2]) := by
    rintro y ⟨hy_ball, hy12⟩
    refine ⟨Metric.mem_closedBall.mpr ?_, hy12⟩
    rw [dist_comm]
    exact (dist_sierpinskiReflectH4_le hx hy12).trans
      (by rw [dist_comm]; exact Metric.mem_closedBall.mp hy_ball)
  have hinter_null : sierpinskiMeasure
      ((Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiCylinder [0]) ∩
        (Metric.closedBall (sierpinskiReflectH4 x) d ∩
          (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2]))) = 0 := by
    have hsub2 :
        (Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiCylinder [0]) ∩
          (Metric.closedBall (sierpinskiReflectH4 x) d ∩
            (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])) ⊆
          Metric.sphere (sierpinskiSim 0 (sierpinskiVertex 1)) 0 ∪
            Metric.sphere (sierpinskiSim 0 (sierpinskiVertex 2)) 0 := by
      rintro y ⟨⟨_, hy0⟩, ⟨_, hy1 | hy2⟩⟩
      · have h01 : y ∈ sierpinskiCylinder [0] ∩ sierpinskiCylinder [1] := ⟨hy0, hy1⟩
        rw [sierpinskiCylinder_inter_eq_singleton (by decide : (0 : Fin 3) ≠ 1)] at h01
        exact Or.inl (by simpa using h01)
      · have h02 : y ∈ sierpinskiCylinder [0] ∩ sierpinskiCylinder [2] := ⟨hy0, hy2⟩
        rw [sierpinskiCylinder_inter_eq_singleton (by decide : (0 : Fin 3) ≠ 2)] at h02
        exact Or.inr (by simpa using h02)
    refine le_antisymm ((measure_mono hsub2).trans ?_) bot_le
    calc sierpinskiMeasure (Metric.sphere (sierpinskiSim 0 (sierpinskiVertex 1)) 0 ∪
            Metric.sphere (sierpinskiSim 0 (sierpinskiVertex 2)) 0)
        ≤ sierpinskiMeasure (Metric.sphere (sierpinskiSim 0 (sierpinskiVertex 1)) 0) +
            sierpinskiMeasure (Metric.sphere (sierpinskiSim 0 (sierpinskiVertex 2)) 0) :=
          measure_union_le _ _
      _ = 0 := by rw [sierpinskiMeasure_sphere_eq_zero, sierpinskiMeasure_sphere_eq_zero, add_zero]
  have hmeas_union_π4 :
      sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiGasket) =
        sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiCylinder [0]) +
          sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩
            (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])) := by
    rw [hdecomp]
    have ht_meas : MeasurableSet (Metric.closedBall (sierpinskiReflectH4 x) d ∩
        (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])) :=
      Metric.isClosed_closedBall.measurableSet.inter
        ((isCompact_sierpinskiCylinder [1]).isClosed.measurableSet.union
          (isCompact_sierpinskiCylinder [2]).isClosed.measurableSet)
    have hadd := measure_union_add_inter (μ := sierpinskiMeasure)
      (Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiCylinder [0]) ht_meas
    rw [hinter_null, add_zero] at hadd
    exact hadd
  have hμ_le : sierpinskiMeasure (Metric.closedBall x d) ≤
      sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d) := by
    calc sierpinskiMeasure (Metric.closedBall x d)
        = sierpinskiMeasure (Metric.closedBall x d ∩ sierpinskiGasket) := hS_null _
      _ ≤ sierpinskiMeasure (Metric.closedBall x d ∩ sierpinskiCylinder [0]) +
            sierpinskiMeasure (Metric.closedBall x d ∩
              (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])) := by
            rw [hdecomp]; exact measure_union_le _ _
      _ ≤ sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiCylinder [0]) +
            sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩
              (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])) :=
            add_le_add h0_eq.ge (measure_mono h12_sub)
      _ = sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d ∩ sierpinskiGasket) :=
            hmeas_union_π4.symm
      _ = sierpinskiMeasure (Metric.closedBall (sierpinskiReflectH4 x) d) := (hS_null _).symm
  refine ENNReal.inv_le_inv.mpr ?_
  rw [closedBallDensity_def, closedBallDensity_def]
  exact ENNReal.div_le_div_right hμ_le _

private lemma preimage_sierpinskiSim_zero_step {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiCylinder [0]) (d : ℝ) :
    ∃ x' ∈ sierpinskiGasket, sierpinskiSim 0 x' = x ∧
      (Metric.closedBall x d ∩ sierpinskiGasket ⊆ sierpinskiCylinder [0] →
        AreDensityEquivalent x d x' (2 * d)) := by
  obtain ⟨x', hx'eq⟩ := (bijective_sierpinskiSim 0).2 x
  have hx'S : x' ∈ sierpinskiGasket := by
    rw [sierpinskiCylinder_singleton] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hx'y : x' = y := injective_sierpinskiSim 0 (hx'eq.trans hyx.symm)
    rw [hx'y]; exact hy
  refine ⟨x', hx'S, hx'eq, fun hsub ↦ ?_⟩
  have h2d : (1 / 2 : ℝ) * (2 * d) = d := by ring
  have hball_eq : sierpinskiSim 0 '' (Metric.closedBall x' (2 * d) ∩ sierpinskiGasket) =
      Metric.closedBall (sierpinskiSim 0 x') ((1 / 2 : ℝ) * (2 * d)) ∩ sierpinskiGasket := by
    rw [image_inter (injective_sierpinskiSim 0), image_sierpinskiSim_closedBall, hx'eq, h2d,
      ← sierpinskiCylinder_singleton]
    exact Subset.antisymm
      (inter_subset_inter_right _ (sierpinskiCylinder_subset_sierpinskiGasket _))
      (fun y hy ↦ ⟨hy.1, hsub hy⟩)
  have hdens := closedBallDensity_sierpinskiMeasure_eq_of_inter_eq
    (by norm_num : (0 : ℝ) < 1 / 2) (bijective_sierpinskiSim 0)
    (dist_sierpinskiSim 0) hball_eq
  rw [hx'eq, h2d] at hdens
  exact ⟨sierpinskiCylinder_subset_sierpinskiGasket [0] hx, hx'S, hdens⟩

private lemma reduce_zero_zero_to_zero_one :
    ∀ (_k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (_hx : x ∈ sierpinskiCylinder [0, 0])
      {d : ℝ} (_hd : 0 < d),
      ∃ (x₁ : EuclideanSpace ℝ (Fin 2)) (d₁ : ℝ),
        x₁ ∈ sierpinskiCylinder [0, 1] ∧ d ≤ d₁ ∧
          (closedBallDensity sierpinskiMeasure sierpinskiDim x₁ d₁)⁻¹ ≤
            (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹
  | 0, x, hx, d, _ => by
    obtain ⟨hxπ4, hle⟩ := reflectH4_step_of_mem_zero_zero hx d
    exact ⟨sierpinskiReflectH4 x, d, hxπ4, le_rfl, hle⟩
  | k + 1, x, hx, d, hd => by
    by_cases hhit : (Metric.closedBall x d ∩
        (sierpinskiCylinder [1] ∪ sierpinskiCylinder [2])).Nonempty
    · obtain ⟨hxπ4, hle⟩ := reflectH4_step_of_mem_zero_zero hx d
      exact ⟨sierpinskiReflectH4 x, d, hxπ4, le_rfl, hle⟩
    · have hsub0 : Metric.closedBall x d ∩ sierpinskiGasket ⊆ sierpinskiCylinder [0] := by
        intro y ⟨hy_ball, hyS⟩
        rw [sierpinskiGasket_eq_union_three] at hyS
        rcases hyS with (hy0 | hy1) | hy2
        · exact hy0
        · exact absurd ⟨y, hy_ball, Or.inl hy1⟩ hhit
        · exact absurd ⟨y, hy_ball, Or.inr hy2⟩ hhit
      have hx0 : x ∈ sierpinskiCylinder [0] := sierpinskiCylinder_append_subset [0] [0] hx
      obtain ⟨x', _, hx'eq, hstep⟩ := preimage_sierpinskiSim_zero_step hx0 d
      have heq1 := hstep hsub0
      have hx'0 : x' ∈ sierpinskiCylinder [0] := by
        rw [sierpinskiCylinder_cons] at hx
        rcases hx with ⟨y, hy0, hyx⟩
        have hx'y : x' = y := injective_sierpinskiSim 0 (hx'eq.trans hyx.symm)
        rw [hx'y]; exact hy0
      rcases mem_cylinder_zero_decomp hx'0 with hx'00 | hx'01 | hx'02
      · obtain ⟨x₁, d₁, hx₁, hd₁_ge, hle'⟩ :=
          reduce_zero_zero_to_zero_one k hx'00 (by positivity : 0 < 2 * d)
        refine ⟨x₁, d₁, hx₁, by linarith, ?_⟩
        rw [heq1.2.2]; exact hle'
      · refine ⟨x', 2 * d, hx'01, by linarith, ?_⟩
        rw [heq1.2.2]
      · have hx'01 : sierpinskiReflect 0 x' ∈ sierpinskiCylinder [0, 1] := by
          rw [← image_sierpinskiReflect_zero_zero_two]; exact ⟨x', hx'02, rfl⟩
        refine ⟨sierpinskiReflect 0 x', 2 * d, hx'01, by linarith, ?_⟩
        rw [heq1.2.2, closedBallDensity_sierpinskiReflect 0 x' (2 * d)]

/-- Equation `\label{reduction1b}` in Theorem 7: the infimum of inverse closed-ball $s$-densities
over $x \in S$ and $d > 0$ equals the infimum restricted to centers $x \in S_{01}$ and $d > 0$:
$C^s(S) = \inf \{ (\theta_{\mu^*}^s(x, d))^{-1} : x \in S_{01},\ d > 0 \}$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_cylinder_zero_one :
    centeredHausdorffMeasure sierpinskiDim sierpinskiGasket =
      ⨅ (x : sierpinskiCylinder [0, 1]) (d > (0 : ℝ)),
        (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹ := by
  rw [centeredHausdorffMeasure_sierpinskiGasket_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hd ↦ ?_
    exact (iInf₂_le d hd).trans' (iInf_le (fun y : sierpinskiGasket ↦ ⨅ r > (0 : ℝ),
      (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹)
      ⟨x.1, sierpinskiCylinder_subset_sierpinskiGasket [0, 1] x.2⟩)
  · refine le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hd ↦ ?_
    obtain ⟨x', hx', heq⟩ := exists_density_equiv_zero_zero_or_zero_one x.2 d
    rcases hx' with hx'00 | hx'01
    · obtain ⟨x₁, d₁, hx₁, hd₁_ge, hle⟩ := reduce_zero_zero_to_zero_one 1 hx'00 hd
      calc (⨅ (y : sierpinskiCylinder [0, 1]) (r > (0 : ℝ)),
              (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹)
          ≤ (closedBallDensity sierpinskiMeasure sierpinskiDim x₁ d₁)⁻¹ :=
            (iInf₂_le d₁ (lt_of_lt_of_le hd hd₁_ge)).trans'
              (iInf_le (fun y : sierpinskiCylinder [0, 1] ↦ ⨅ r > (0 : ℝ),
                (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹) ⟨x₁, hx₁⟩)
        _ ≤ (closedBallDensity sierpinskiMeasure sierpinskiDim x' d)⁻¹ := hle
        _ = (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹ := by rw [heq.2.2]
    · calc (⨅ (y : sierpinskiCylinder [0, 1]) (r > (0 : ℝ)),
              (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹)
          ≤ (closedBallDensity sierpinskiMeasure sierpinskiDim x' d)⁻¹ :=
            (iInf₂_le d hd).trans'
              (iInf_le (fun y : sierpinskiCylinder [0, 1] ↦ ⨅ r > (0 : ℝ),
                (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹) ⟨x', hx'01⟩)
        _ = (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹ := by rw [heq.2.2]

private lemma reduce_large_radius_on_zero_one :
    ∀ (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (_hx : x ∈ sierpinskiCylinder [0, 1])
      {d : ℝ} (_hd : Real.sqrt 3 / 16 ≤ d) (_hk : (1 / 2 : ℝ) ^ k * d ≤ Real.sqrt 3 / 8),
      ∃ (x₁ : EuclideanSpace ℝ (Fin 2)) (d₁ : ℝ),
        x₁ ∈ sierpinskiCylinder [0, 1] ∧
          d₁ ∈ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8) ∧
          (closedBallDensity sierpinskiMeasure sierpinskiDim x₁ d₁)⁻¹ ≤
            (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹
  | 0, x, hx, d, hd, hk => by
    simp only [pow_zero, one_mul] at hk
    exact ⟨x, d, hx, ⟨hd, hk⟩, le_rfl⟩
  | k + 1, x, hx, d, hd, hk => by
    by_cases hd8 : d ≤ Real.sqrt 3 / 8
    · exact ⟨x, d, hx, ⟨hd, hd8⟩, le_rfl⟩
    · push Not at hd8
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hd_pos : 0 < d := by linarith
      let y₁ := sierpinskiSim 1 x
      let x' := sierpinskiReflect 2 y₁
      have hx' : x' ∈ sierpinskiCylinder [0, 1] := sierpinskiReflect_two_sierpinskiSim_one_mem hx
      have hd'_lo : Real.sqrt 3 / 16 ≤ d / 2 := by linarith
      have hk' : (1 / 2 : ℝ) ^ k * (d / 2) ≤ Real.sqrt 3 / 8 := by
        rw [pow_succ'] at hk; linarith
      have hS_null : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
          sierpinskiMeasure A = sierpinskiMeasure (A ∩ sierpinskiGasket) := by
        intro A
        have h1 : A ⊆ (A ∩ sierpinskiGasket) ∪ sierpinskiGasketᶜ := fun y hy ↦ by
          by_cases hyS : y ∈ sierpinskiGasket; exacts [Or.inl ⟨hy, hyS⟩, Or.inr hyS]
        refine le_antisymm ?_ (measure_mono inter_subset_left)
        calc sierpinskiMeasure A
            ≤ sierpinskiMeasure ((A ∩ sierpinskiGasket) ∪ sierpinskiGasketᶜ) := measure_mono h1
          _ ≤ sierpinskiMeasure (A ∩ sierpinskiGasket) + sierpinskiMeasure sierpinskiGasketᶜ :=
              measure_union_le _ _
          _ = sierpinskiMeasure (A ∩ sierpinskiGasket) := by
              rw [sierpinskiMeasure_sierpinskiGasket_compl, add_zero]
      have hstep_le :
          (closedBallDensity sierpinskiMeasure sierpinskiDim x' (d / 2))⁻¹ ≤
            (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ := by
        have hμ_f1 : sierpinskiMeasure (Metric.closedBall y₁ (d / 2) ∩ sierpinskiCylinder [1]) =
            ENNReal.ofReal ((1 / 2 : ℝ) ^ sierpinskiDim) *
              sierpinskiMeasure (Metric.closedBall x d) := by
          have h1 := sierpinskiMeasure_closedBall_inter_image (by norm_num : (0 : ℝ) < 1 / 2)
            (bijective_sierpinskiSim 1) (dist_sierpinskiSim 1)
            Subset.rfl (image_sierpinskiSim_sierpinskiGasket_subset 1) x d
          have h2 : (1 / 2 : ℝ) * d = d / 2 := by ring
          rw [h2, ← sierpinskiCylinder_singleton] at h1
          rwa [← hS_null] at h1
        have hμ_refl : sierpinskiMeasure (Metric.closedBall x' (d / 2)) =
            sierpinskiMeasure (Metric.closedBall y₁ (d / 2)) := by
          have hrefl := closedBallDensity_sierpinskiReflect 2 y₁ (d / 2)
          rw [closedBallDensity_def, closedBallDensity_def] at hrefl
          have hden_pos : ENNReal.ofReal (2 * (d / 2)) ^ sierpinskiDim ≠ 0 :=
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
          have hden_top : ENNReal.ofReal (2 * (d / 2)) ^ sierpinskiDim ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              ENNReal.ofReal_ne_top
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul] at hrefl
          exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr hden_top)
            (ENNReal.inv_ne_top.mpr hden_pos)).mp hrefl
        have hμ_ge : (1 / 3 : ℝ≥0∞) * sierpinskiMeasure (Metric.closedBall x d) ≤
            sierpinskiMeasure (Metric.closedBall x' (d / 2)) := by
          rw [hμ_refl]
          calc (1 / 3 : ℝ≥0∞) * sierpinskiMeasure (Metric.closedBall x d)
              = ENNReal.ofReal ((1 / 2 : ℝ) ^ sierpinskiDim) *
                  sierpinskiMeasure (Metric.closedBall x d) := by
                rw [half_rpow_sierpinskiDim, ENNReal.ofReal_div_of_pos (by norm_num),
                  ENNReal.ofReal_one]
                norm_num
            _ = sierpinskiMeasure (Metric.closedBall y₁ (d / 2) ∩ sierpinskiCylinder [1]) :=
                hμ_f1.symm
            _ ≤ sierpinskiMeasure (Metric.closedBall y₁ (d / 2)) :=
                measure_mono inter_subset_left
        have hnum_eq : ENNReal.ofReal (2 * (d / 2)) ^ sierpinskiDim =
            (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (2 * d) ^ sierpinskiDim := by
          have h2 : 2 * (d / 2) = (1 / 2 : ℝ) * (2 * d) := by ring
          rw [h2, ENNReal.ofReal_mul (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ sierpinskiDim_pos.le,
            ENNReal.ofReal_rpow_of_pos (by norm_num), half_rpow_sierpinskiDim,
            ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
          norm_num
        refine ENNReal.inv_le_inv.mpr ?_
        rw [closedBallDensity_def, closedBallDensity_def, hnum_eq]
        calc sierpinskiMeasure (Metric.closedBall x d) / ENNReal.ofReal (2 * d) ^ sierpinskiDim
            = ((1 / 3 : ℝ≥0∞) * sierpinskiMeasure (Metric.closedBall x d)) /
                ((1 / 3 : ℝ≥0∞) * ENNReal.ofReal (2 * d) ^ sierpinskiDim) :=
              (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm
          _ ≤ sierpinskiMeasure (Metric.closedBall x' (d / 2)) /
                ((1 / 3 : ℝ≥0∞) * ENNReal.ofReal (2 * d) ^ sierpinskiDim) :=
              ENNReal.div_le_div_right hμ_ge _
      obtain ⟨x₁, d₁, hx₁, hd₁_Icc, hle'⟩ :=
        reduce_large_radius_on_zero_one k hx' hd'_lo hk'
      exact ⟨x₁, d₁, hx₁, hd₁_Icc, hle'.trans hstep_le⟩

private lemma reduce_small_radius_on_zero_one :
    ∀ (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (_hx : x ∈ sierpinskiCylinder [0, 1])
      {d : ℝ} (_hd : 0 < d) (_hk : Real.sqrt 3 / 16 ≤ (2 : ℝ) ^ k * d),
      ∃ (x₁ : EuclideanSpace ℝ (Fin 2)) (d₁ : ℝ),
        x₁ ∈ sierpinskiCylinder [0, 1] ∧
          d₁ ∈ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8) ∧
          (closedBallDensity sierpinskiMeasure sierpinskiDim x₁ d₁)⁻¹ ≤
            (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹
  | 0, x, hx, d, _, hk => by
    simp only [pow_zero, one_mul] at hk
    by_cases hd8 : d ≤ Real.sqrt 3 / 8
    · exact ⟨x, d, hx, ⟨hk, hd8⟩, le_rfl⟩
    · push Not at hd8
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * d) atTop (𝓝 0) := by
        simpa using h0.mul_const d
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hlim).2 (Real.sqrt 3 / 8) (by positivity))
      exact reduce_large_radius_on_zero_one m hx hk (hm m le_rfl).le
  | k + 1, x, hx, d, hd, hk => by
    by_cases hd16 : Real.sqrt 3 / 16 ≤ d
    · exact reduce_small_radius_on_zero_one 0 hx hd (by simpa using hd16)
    · push Not at hd16
      by_cases hhit1 : (Metric.closedBall x d ∩ sierpinskiCylinder [1]).Nonempty
      · obtain ⟨hx011, hball_eq⟩ := mem_zero_one_one_and_closedBall_inter_eq hx hd16 hhit1
        have hh_img : sierpinskiHomothety '' (Metric.closedBall x d ∩ sierpinskiGasket) =
            Metric.closedBall (sierpinskiHomothety x) (2 * d) ∩ sierpinskiGasket := by
          rw [hball_eq, image_inter bijective_sierpinskiHomothety.1,
            image_sierpinskiHomothety_closedBall, image_union,
            image_sierpinskiHomothety_zero_one, image_sierpinskiHomothety_one_zero_zero]
          exact (closedBall_inter_eq_zero_union_one_zero
            (sierpinskiHomothety_mem_zero_one hx011) (by linarith)).symm
        have hdens := closedBallDensity_sierpinskiMeasure_eq_of_inter_eq
          (by norm_num : (0 : ℝ) < 2) bijective_sierpinskiHomothety
          dist_sierpinskiHomothety hh_img
        have hk' : Real.sqrt 3 / 16 ≤ (2 : ℝ) ^ k * (2 * d) := by
          rw [pow_succ'] at hk; linarith
        obtain ⟨x₁, d₁, hx₁, hd₁_Icc, hle'⟩ :=
          reduce_small_radius_on_zero_one k (sierpinskiHomothety_mem_zero_one hx011)
            (by positivity) hk'
        refine ⟨x₁, d₁, hx₁, hd₁_Icc, ?_⟩
        rw [← hdens]
        exact hle'
      · have hsub0 : Metric.closedBall x d ∩ sierpinskiGasket ⊆ sierpinskiCylinder [0] := by
          intro y hy
          rcases closedBall_inter_subset_zero_union_one hx hd16 hy with hy0 | hy1
          · exact hy0
          · exact absurd ⟨y, hy.1, hy1⟩ hhit1
        have hx0 : x ∈ sierpinskiCylinder [0] := sierpinskiCylinder_append_subset [0] [1] hx
        obtain ⟨x', _, hx'eq, hstep⟩ := preimage_sierpinskiSim_zero_step hx0 d
        have heq1 := hstep hsub0
        have hx'1 : x' ∈ sierpinskiCylinder [1] := by
          rw [sierpinskiCylinder_cons] at hx
          rcases hx with ⟨y, hy1, hyx⟩
          have hx'y : x' = y := injective_sierpinskiSim 0 (hx'eq.trans hyx.symm)
          rw [hx'y]; exact hy1
        have hx'0 : sierpinskiReflect 2 x' ∈ sierpinskiCylinder [0] := by
          rw [← image_sierpinskiReflect_two_one]; exact ⟨x', hx'1, rfl⟩
        have hrefl2 := closedBallDensity_sierpinskiReflect 2 x' (2 * d)
        have hk' : Real.sqrt 3 / 16 ≤ (2 : ℝ) ^ k * (2 * d) := by
          rw [pow_succ'] at hk; linarith
        rcases mem_cylinder_zero_decomp hx'0 with hx00 | hx01 | hx02
        · obtain ⟨x₂, d₂, hx₂, hd₂_ge, hle2⟩ :=
            reduce_zero_zero_to_zero_one 1 hx00 (by positivity : 0 < 2 * d)
          have hk₂ : Real.sqrt 3 / 16 ≤ (2 : ℝ) ^ k * d₂ := by
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            nlinarith
          obtain ⟨x₁, d₁, hx₁, hd₁_Icc, hle1⟩ :=
            reduce_small_radius_on_zero_one k hx₂ (lt_of_lt_of_le (by positivity) hd₂_ge) hk₂
          refine ⟨x₁, d₁, hx₁, hd₁_Icc, ?_⟩
          rw [heq1.2.2, ← hrefl2]
          exact hle1.trans hle2
        · obtain ⟨x₁, d₁, hx₁, hd₁_Icc, hle1⟩ :=
            reduce_small_radius_on_zero_one k hx01 (by positivity) hk'
          refine ⟨x₁, d₁, hx₁, hd₁_Icc, ?_⟩
          rw [heq1.2.2, ← hrefl2]
          exact hle1
        · have hx01 : sierpinskiReflect 0 (sierpinskiReflect 2 x') ∈ sierpinskiCylinder [0, 1] := by
            rw [← image_sierpinskiReflect_zero_zero_two]; exact ⟨_, hx02, rfl⟩
          have hrefl0 := closedBallDensity_sierpinskiReflect 0 (sierpinskiReflect 2 x') (2 * d)
          obtain ⟨x₁, d₁, hx₁, hd₁_Icc, hle1⟩ :=
            reduce_small_radius_on_zero_one k hx01 (by positivity) hk'
          refine ⟨x₁, d₁, hx₁, hd₁_Icc, ?_⟩
          rw [heq1.2.2, ← hrefl2, ← hrefl0]
          exact hle1

/-- Theorem 7 (`\label{Reduction1}` / `\label{result-Cs}`, infimum formulation): the centered
Hausdorff $s$-measure $C^s(S)$ of the Sierpinski gasket equals the infimum of the inverse
closed-ball $s$-density $(\theta_{\mu^*}^s(x, d))^{-1}$ over the compact domain
$(x, d) \in S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_Icc :
    centeredHausdorffMeasure sierpinskiDim sierpinskiGasket =
      ⨅ (x : sierpinskiCylinder [0, 1])
        (d : Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8)),
        (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d.1)⁻¹ := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_cylinder_zero_one]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun d ↦ ?_
    have hd_pos : 0 < d.1 := by linarith [d.2.1]
    exact (iInf₂_le d.1 hd_pos).trans'
      (iInf_le (fun y : sierpinskiCylinder [0, 1] ↦ ⨅ r > (0 : ℝ),
        (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹) x)
  · refine le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hd ↦ ?_
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hlim).2 ((16 / Real.sqrt 3) * d) (by positivity))
    have hk16 : Real.sqrt 3 / 16 ≤ (2 : ℝ) ^ k * d := by
      have h1 : (1 / 2 : ℝ) ^ k < (16 / Real.sqrt 3) * d := hk k le_rfl
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [hpow] at h2
      have hpos : (0 : ℝ) < 16 := by norm_num
      rw [div_le_iff₀ hpos]
      have h3 : (2 : ℝ) ^ k * ((16 / Real.sqrt 3) * d) * Real.sqrt 3 =
          (2 : ℝ) ^ k * d * 16 := by field_simp
      nlinarith [mul_lt_mul_of_pos_right h2 hs3]
    obtain ⟨x₁, d₁, hx₁, hd₁_Icc, hle⟩ := reduce_small_radius_on_zero_one k x.2 hd hk16
    calc (⨅ (y : sierpinskiCylinder [0, 1])
            (r : Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8)),
            (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r.1)⁻¹)
        ≤ (closedBallDensity sierpinskiMeasure sierpinskiDim x₁ d₁)⁻¹ :=
          (iInf_le (fun r : Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8) ↦
            (closedBallDensity sierpinskiMeasure sierpinskiDim x₁ r.1)⁻¹)
            ⟨d₁, hd₁_Icc⟩).trans'
            (iInf_le (fun y : sierpinskiCylinder [0, 1] ↦
              ⨅ r : Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8),
                (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r.1)⁻¹) ⟨x₁, hx₁⟩)
      _ ≤ (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹ := hle

/-- Theorem 7 (`\label{Reduction1}` / `\label{result-Cs}`, $C$-computability / attained minimum):
the real-valued centered Hausdorff measure $(C^s(S))_{\mathbb{R}}$ is the minimum of the
continuous inverse density function $(\theta_{\mu^*}^s(x, d))^{-1}$ on the nonempty compact
domain $S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$, and there exists a minimizer
$(x^*, d^*) \in S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$ attaining $C^s(S)$. -/
theorem exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket :
    ∃ (x_star : EuclideanSpace ℝ (Fin 2)) (d_star : ℝ),
      x_star ∈ sierpinskiCylinder [0, 1] ∧
        d_star ∈ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8) ∧
        IsMinOn invClosedBallDensityReal
          (sierpinskiCylinder [0, 1] ×ˢ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8))
          (x_star, d_star) ∧
        centeredHausdorffMeasure sierpinskiDim sierpinskiGasket =
          (closedBallDensity sierpinskiMeasure sierpinskiDim x_star d_star)⁻¹ := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    sierpinskiCylinder [0, 1] ×ˢ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8)
  have hK_comp : IsCompact K :=
    (isCompact_sierpinskiCylinder [0, 1]).prod isCompact_Icc
  have hK_ne : K.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := sierpinskiCylinder_nonempty [0, 1]
    exact ⟨(x₀, Real.sqrt 3 / 16), hx₀, le_rfl, by linarith⟩
  obtain ⟨⟨x_star, d_star⟩, hmem, hmin⟩ :=
    hK_comp.exists_isMinOn hK_ne continuousOn_inv_closedBallDensity
  refine ⟨x_star, d_star, hmem.1, hmem.2, hmin, ?_⟩
  rw [centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_Icc]
  refine le_antisymm ?_ ?_
  · exact (iInf_le (fun r : Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8) ↦
        (closedBallDensity sierpinskiMeasure sierpinskiDim x_star r.1)⁻¹)
        ⟨d_star, hmem.2⟩).trans'
      (iInf_le (fun y : sierpinskiCylinder [0, 1] ↦
        ⨅ r : Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8),
          (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r.1)⁻¹) ⟨x_star, hmem.1⟩)
  · refine le_iInf fun x ↦ le_iInf fun d ↦ ?_
    have hxS : x.1 ∈ sierpinskiGasket := sierpinskiCylinder_subset_sierpinskiGasket [0, 1] x.2
    have hxsS : x_star ∈ sierpinskiGasket :=
      sierpinskiCylinder_subset_sierpinskiGasket [0, 1] hmem.1
    have hd_pos : 0 < d.1 := by linarith [d.2.1]
    have hds_pos : 0 < d_star := by linarith [hmem.2.1]
    rw [← ofReal_invClosedBallDensityReal hxsS hds_pos,
      ← ofReal_invClosedBallDensityReal hxS hd_pos]
    exact ENNReal.ofReal_le_ofReal (hmin ⟨x.2, d.2⟩)

end Theorem7Reduction

end Papers.arxiv_2301_08298
