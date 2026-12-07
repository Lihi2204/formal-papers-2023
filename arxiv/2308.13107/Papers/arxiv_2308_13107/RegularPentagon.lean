module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyvindur A. Palsson, Edward Yu, "On Optimal
   Point Sets Determining Distinct Triangles", arXiv:2308.13107 (v2),
   https://arxiv.org/abs/2308.13107v2, DOI: https://doi.org/10.37236/12360. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13107.CaseSplitterHexagon

/-!
# Diameter-Configuration Exclusion Predicates and Regular Pentagon Sixth-Point Bound

Formalization of the diameter-kite and diameter-parallelogram exclusion predicates together with
the regular-pentagon sixth-point lemma used in Case 4 of `\label{thm.3-triangles}` in Section 2
of `DistinctTriangles.tex` (`arXiv:2308.13107v2`).

## Main declarations

* `Papers.arxiv_2308_13107.NoDiameterKite`,
  `Papers.arxiv_2308_13107.NoDiameterParallelogram`: absence of four-point kites or
  parallelograms on a diameter of a planar point set.
* `Papers.arxiv_2308_13107.regular_pentagon_add_point_four_triangles`: adding any sixth point
  outside a regular pentagon produces at least `4` distinct triangles.

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v2`):
* Section 2 (`\label{thm.3-triangles}`, Cases 3–4 reduction assumptions): `NoDiameterKite`,
  `NoDiameterParallelogram`.
* Section 2 (`\label{thm.3-triangles}`, Subsubcase 4b(ii)):
  `regular_pentagon_add_point_four_triangles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_13107

open AffineSubspace
open scoped Congruent InnerProductSpace EuclideanGeometry

/-! ### Section 1: Diameter-Kite and Diameter-Parallelogram Exclusion Predicates -/

/-- A planar point set `S` has no diameter kite if no diameter `(P, Q)` of `S` admits distinct
points `R, T ∈ S \ {P, Q}` with `T` equal to the reflection of `R` across the line `PQ`. -/
def NoDiameterKite (S : Set Plane) : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ T ∈ S,
    P ≠ Q → P ≠ R → P ≠ T → Q ≠ R → Q ≠ T → R ≠ T → IsDiameter S P Q →
      T ≠ EuclideanGeometry.reflection (affineSpan ℝ ({P, Q} : Set Plane)) R

/-- Definitional expansion of `NoDiameterKite`. -/
theorem noDiameterKite_def (S : Set Plane) :
    NoDiameterKite S =
      (∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ T ∈ S,
        P ≠ Q → P ≠ R → P ≠ T → Q ≠ R → Q ≠ T → R ≠ T → IsDiameter S P Q →
          T ≠ EuclideanGeometry.reflection (affineSpan ℝ ({P, Q} : Set Plane)) R) := by rfl

@[simp] theorem noDiameterKite_iff {S : Set Plane} :
    NoDiameterKite S ↔
      ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ T ∈ S,
        P ≠ Q → P ≠ R → P ≠ T → Q ≠ R → Q ≠ T → R ≠ T → IsDiameter S P Q →
          T ≠ EuclideanGeometry.reflection (affineSpan ℝ ({P, Q} : Set Plane)) R := by rfl

/-- A planar point set `S` has no diameter parallelogram if no diameter `(P, Q)` of `S` admits
distinct points `R, T ∈ S \ {P, Q}` with `T` equal to the point reflection of `R` across the
midpoint of `PQ`. -/
def NoDiameterParallelogram (S : Set Plane) : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ T ∈ S,
    P ≠ Q → P ≠ R → P ≠ T → Q ≠ R → Q ≠ T → R ≠ T → IsDiameter S P Q →
      T ≠ Equiv.pointReflection (midpoint ℝ P Q) R

/-- Definitional expansion of `NoDiameterParallelogram`. -/
theorem noDiameterParallelogram_def (S : Set Plane) :
    NoDiameterParallelogram S =
      (∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ T ∈ S,
        P ≠ Q → P ≠ R → P ≠ T → Q ≠ R → Q ≠ T → R ≠ T → IsDiameter S P Q →
          T ≠ Equiv.pointReflection (midpoint ℝ P Q) R) := by rfl

@[simp] theorem noDiameterParallelogram_iff {S : Set Plane} :
    NoDiameterParallelogram S ↔
      ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ T ∈ S,
        P ≠ Q → P ≠ R → P ≠ T → Q ≠ R → Q ≠ T → R ≠ T → IsDiameter S P Q →
          T ≠ Equiv.pointReflection (midpoint ℝ P Q) R := by rfl

/-! ### Section 2: Regular Pentagon Plus Sixth Point -/

private noncomputable def sqMs (P Q R : Plane) : Multiset ℝ :=
  {dist P Q ^ 2, dist Q R ^ 2, dist R P ^ 2}

private lemma areCongruent_iff_sqMs {a b c a' b' c' : Plane} :
    ({a, b, c} : Set Plane).AreCongruent {a', b', c'} ↔ sqMs a b c = sqMs a' b' c' := by
  rw [Set.areCongruent_triple_iff_multiset_dist]
  have hmap : ∀ u v w : Plane,
      sqMs u v w = ({dist u v, dist v w, dist w u} : Multiset ℝ).map (· ^ 2) := fun u v w ↦ by
    simp [sqMs, Multiset.insert_eq_cons]
  have hinv : ∀ u v w : Plane,
      (sqMs u v w).map Real.sqrt = {dist u v, dist v w, dist w u} := fun u v w ↦ by
    rw [hmap, Multiset.map_map]
    simp [Real.sqrt_sq dist_nonneg, Multiset.insert_eq_cons]
  refine ⟨fun h ↦ by rw [hmap, hmap, h], fun h ↦ ?_⟩
  rw [← hinv a b c, ← hinv a' b' c', h]

private lemma ms_pair_eq_iff {a b x y : ℝ} :
    ({a, b} : Multiset ℝ) = {x, y} ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : (a ::ₘ {b} : Multiset ℝ) = x ::ₘ {y} := by simpa [Multiset.insert_eq_cons] using h
    have ha : a ∈ (x ::ₘ {y} : Multiset ℝ) := h' ▸ Multiset.mem_cons_self a {b}
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h')⟩
    · have hay : a = y := Multiset.mem_singleton.mp ha'
      have hswap : (x ::ₘ {y} : Multiset ℝ) = y ::ₘ {x} := by
        simp only [← Multiset.singleton_add]; ac_rfl
      rw [hay] at h' ⊢
      exact Or.inr
        ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right y).mp (h'.trans hswap))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma ms3_swap12 (a b c : ℝ) : ({a, b, c} : Multiset ℝ) = {b, a, c} := by
  simpa only [Multiset.insert_eq_cons] using Multiset.cons_swap a b {c}

private lemma ms3_swap23 (a b c : ℝ) : ({a, b, c} : Multiset ℝ) = {a, c, b} := by
  simp only [Multiset.insert_eq_cons]
  exact congrArg (a ::ₘ ·) (Multiset.cons_swap b c 0)

private lemma ms3_rot (a b c : ℝ) : ({a, b, c} : Multiset ℝ) = {b, c, a} := by
  rw [ms3_swap12, ms3_swap23]

private lemma ms_triple_cancel_left {a b c x y : ℝ}
    (h : ({a, b, c} : Multiset ℝ) = {a, x, y}) :
    ({b, c} : Multiset ℝ) = {x, y} := by
  have h1 : (a ::ₘ {b, c} : Multiset ℝ) = a ::ₘ {x, y} := by
    simpa only [Multiset.insert_eq_cons] using h
  exact (Multiset.cons_inj_right a).mp h1

private lemma set3_swap12 (a b c : Plane) : ({a, b, c} : Set Plane) = {b, a, c} :=
  Set.insert_comm a b {c}

private lemma set3_swap23 (a b c : Plane) : ({a, b, c} : Set Plane) = {a, c, b} := by
  rw [Set.pair_comm b c]

private lemma set3_rot (a b c : Plane) : ({a, b, c} : Set Plane) = {b, c, a} := by
  rw [set3_swap12, set3_swap23]

private lemma four_ge_false_of_le {S : Set Plane} (hcount : S.distinctTriangleCount ≤ 3)
    (T₁ T₂ T₃ T₄ : Set.PointTriple S)
    (h12 : ¬ T₁.1.AreCongruent T₂.1) (h13 : ¬ T₁.1.AreCongruent T₃.1)
    (h14 : ¬ T₁.1.AreCongruent T₄.1) (h23 : ¬ T₂.1.AreCongruent T₃.1)
    (h24 : ¬ T₂.1.AreCongruent T₄.1) (h34 : ¬ T₃.1.AreCongruent T₄.1) : False := by
  have h4 := Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent T₁ T₂ T₃ T₄
    h12 h13 h14 h23 h24 h34
  exact absurd (h4.trans hcount) (by norm_num)

private lemma triple_not_cong {S : Set Plane} {a b c a' b' c' : Plane}
    {ha : a ∈ S} {hb : b ∈ S} {hc : c ∈ S} {ha' : a' ∈ S} {hb' : b' ∈ S} {hc' : c' ∈ S}
    {hab hbc hca hab' hbc' hca'}
    (h : ¬ ({a, b, c} : Set Plane).AreCongruent {a', b', c'}) :
    ¬ (Set.PointTriple.ofTriple ha hb hc hab hbc hca).1.AreCongruent
      (Set.PointTriple.ofTriple ha' hb' hc' hab' hbc' hca').1 := by
  rwa [Set.PointTriple.val_ofTriple, Set.PointTriple.val_ofTriple]

private lemma not_cong_of_sqMs_sum_ne {P Q R P' Q' R' : Plane} {a b c a' b' c' : ℝ}
    (h1 : sqMs P Q R = {a, b, c}) (h2 : sqMs P' Q' R' = {a', b', c'})
    (hsum : a + b + c ≠ a' + b' + c') :
    ¬ ({P, Q, R} : Set Plane).AreCongruent {P', Q', R'} := by
  rw [areCongruent_iff_sqMs, h1, h2]
  intro heq
  have hs := congrArg Multiset.sum heq
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
  exact hsum (by linarith)

private noncomputable def reflectY (P : Plane) : Plane := pt (P 0) (-P 1)

private lemma isometry_reflectY : Isometry reflectY := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [reflectY, pt_apply_zero, pt_apply_one, dist_pt_sq]; ring

private lemma triple_cong_of_isometry {f : Plane → Plane} (hf : Isometry f)
    {P Q R P' Q' R' : Plane} (h : ({P, Q, R} : Set Plane).AreCongruent {P', Q', R'}) :
    ({f P, f Q, f R} : Set Plane).AreCongruent {f P', f Q', f R'} := by
  have h1 := Set.AreCongruent.of_isometry hf hf.injective (X := ({P, Q, R} : Set Plane))
  have h2 := Set.AreCongruent.of_isometry hf hf.injective (X := ({P', Q', R'} : Set Plane))
  simp only [Set.image_insert_eq, Set.image_singleton] at h1 h2
  exact h1.symm.trans (h.trans h2)

private lemma unitPent_trig :
    Real.sqrt 5 ^ 2 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧
      0 < Real.sin (2 * Real.pi / 5) ∧
      Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 ∧
      Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 ∧
      Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 ∧
      Real.sin (4 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2 := by
  have hq_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq_gt : 2 < Real.sqrt 5 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (by rw [hq_sq]; norm_num)
  have hq_lt : Real.sqrt 5 < 3 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (by rw [hq_sq]; norm_num)
  have hc1 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    linear_combination (1 / 8 : ℝ) * hq_sq
  have hS1_pos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hS1_sq : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [hc1] at h
    linear_combination h - (1 / 16 : ℝ) * hq_sq
  have hc2 : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]
    ring
  have hs2 : Real.sin (4 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2 := by
    rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul, hc1]; ring
  exact ⟨hq_sq, hq_gt, hq_lt, hS1_pos, hS1_sq, hc1, hc2, hs2⟩

private lemma unitPent_vals (k : Fin 5) :
    Polygon.regular 5 0 1 0 k =
      ![pt 1 0,
        pt ((Real.sqrt 5 - 1) / 4) (Real.sin (2 * Real.pi / 5)),
        pt (-(Real.sqrt 5 + 1) / 4) (Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2),
        pt (-(Real.sqrt 5 + 1) / 4) (-(Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2)),
        pt ((Real.sqrt 5 - 1) / 4) (-Real.sin (2 * Real.pi / 5))] k := by
  obtain ⟨_, _, _, _, _, hc1, hc2, hs2⟩ := unitPent_trig
  have hc3 : Real.cos (6 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub, hc2]
  have hs3 : Real.sin (6 * Real.pi / 5) =
      -(Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2) := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub, hs2]
  have hc4 : Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub, hc1]
  have hs4 : Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hreg : ∀ j : Fin 5, Polygon.regular 5 0 1 0 j =
      pt (Real.cos (2 * Real.pi * (j : ℕ) / 5)) (Real.sin (2 * Real.pi * (j : ℕ) / 5)) := by
    intro j; ext i; fin_cases i <;> simp [Polygon.regular_apply]
  have h0 : Polygon.regular 5 0 1 0 0 = pt 1 0 := by rw [hreg]; simp
  have h1 : Polygon.regular 5 0 1 0 1 =
      pt ((Real.sqrt 5 - 1) / 4) (Real.sin (2 * Real.pi / 5)) := by
    rw [hreg]; simp [hc1]
  have h2 : Polygon.regular 5 0 1 0 2 =
      pt (-(Real.sqrt 5 + 1) / 4) (Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2) := by
    rw [hreg,
      show 2 * Real.pi * ((2 : Fin 5) : ℕ) / 5 = 4 * Real.pi / 5 by norm_num; ring, hc2, hs2]
  have h3 : Polygon.regular 5 0 1 0 3 =
      pt (-(Real.sqrt 5 + 1) / 4) (-(Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2)) := by
    rw [hreg,
      show 2 * Real.pi * ((3 : Fin 5) : ℕ) / 5 = 6 * Real.pi / 5 by norm_num; ring, hc3, hs3]
  have h4 : Polygon.regular 5 0 1 0 4 =
      pt ((Real.sqrt 5 - 1) / 4) (-Real.sin (2 * Real.pi / 5)) := by
    rw [hreg,
      show 2 * Real.pi * ((4 : Fin 5) : ℕ) / 5 = 8 * Real.pi / 5 by norm_num; ring, hc4, hs4]
  fin_cases k <;> simp only
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma unitPent_inj : Function.Injective (Polygon.regular 5 0 1 0) := by
  obtain ⟨_, hq_gt, hq_lt, hS1_pos, _⟩ := unitPent_trig
  have fin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := fun k ↦ by
    fin_cases k <;> simp
  intro i j hij
  rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5 j with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (rw [unitPent_vals, unitPent_vals] at hij
       have hx := congrArg (fun P : Plane ↦ P 0) hij
       have hy := congrArg (fun P : Plane ↦ P 1) hij
       simp at hx hy
       nlinarith)

private lemma unitPent_verts :
    Polygon.regular 5 0 1 0 0 = pt 1 0 ∧
      Polygon.regular 5 0 1 0 1 = pt ((Real.sqrt 5 - 1) / 4) (Real.sin (2 * Real.pi / 5)) ∧
      Polygon.regular 5 0 1 0 2 =
        pt (-(Real.sqrt 5 + 1) / 4) (Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2) ∧
      Polygon.regular 5 0 1 0 3 =
        pt (-(Real.sqrt 5 + 1) / 4) (-(Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2)) ∧
      Polygon.regular 5 0 1 0 4 = pt ((Real.sqrt 5 - 1) / 4) (-Real.sin (2 * Real.pi / 5)) :=
  ⟨unitPent_vals 0, unitPent_vals 1, unitPent_vals 2, unitPent_vals 3, unitPent_vals 4⟩

private lemma unitPent_ne_pairs :
    let p := Polygon.regular 5 0 1 0
    p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 ∧ p 2 ≠ p 3 ∧ p 0 ≠ p 3 ∧ p 0 ≠ p 4 :=
  ⟨unitPent_inj.ne (by decide), unitPent_inj.ne (by decide), unitPent_inj.ne (by decide),
   unitPent_inj.ne (by decide), unitPent_inj.ne (by decide), unitPent_inj.ne (by decide)⟩

private lemma unitPent_side_dists :
    let p := Polygon.regular 5 0 1 0
    let s₁ := (5 - Real.sqrt 5) / 2
    let s₂ := (5 + Real.sqrt 5) / 2
    dist (p 0) (p 1) ^ 2 = s₁ ∧ dist (p 1) (p 2) ^ 2 = s₁ ∧ dist (p 2) (p 3) ^ 2 = s₁ ∧
      dist (p 0) (p 4) ^ 2 = s₁ ∧ dist (p 0) (p 2) ^ 2 = s₂ ∧ dist (p 0) (p 3) ^ 2 = s₂ := by
  intro p s₁ s₂
  obtain ⟨hq_sq, _, _, _, hS1_sq, _⟩ := unitPent_trig
  have hq3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by linear_combination Real.sqrt 5 * hq_sq
  obtain ⟨h0, h1, h2, h3, h4⟩ := unitPent_verts
  have d01 : dist (p 0) (p 1) ^ 2 = s₁ := by
    rw [h0, h1, dist_pt_sq]; dsimp only [s₁]; linear_combination hS1_sq + (1 / 16 : ℝ) * hq_sq
  have d04 : dist (p 0) (p 4) ^ 2 = s₁ := by
    rw [h0, h4, dist_pt_sq]; dsimp only [s₁]; linear_combination hS1_sq + (1 / 16 : ℝ) * hq_sq
  have d12 : dist (p 1) (p 2) ^ 2 = s₁ := by
    rw [h1, h2, dist_pt_sq,
      show (Real.sin (2 * Real.pi / 5) -
          Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2) ^ 2 =
        Real.sin (2 * Real.pi / 5) ^ 2 * (1 - (Real.sqrt 5 - 1) / 2) ^ 2 by ring, hS1_sq]
    dsimp only [s₁]; ring_nf; rw [hq3, hq_sq]; ring
  have d23 : dist (p 2) (p 3) ^ 2 = s₁ := by
    rw [h2, h3, dist_pt_sq,
      show (Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2 -
          -(Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2)) ^ 2 =
        Real.sin (2 * Real.pi / 5) ^ 2 * (Real.sqrt 5 - 1) ^ 2 by ring, hS1_sq]
    dsimp only [s₁]; ring_nf; rw [hq3, hq_sq]; ring
  have d02 : dist (p 0) (p 2) ^ 2 = s₂ := by
    rw [h0, h2, dist_pt_sq,
      show (0 - Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2) ^ 2 =
        Real.sin (2 * Real.pi / 5) ^ 2 * (Real.sqrt 5 - 1) ^ 2 / 4 by ring, hS1_sq]
    dsimp only [s₂]; ring_nf; rw [hq3, hq_sq]; ring
  have d03 : dist (p 0) (p 3) ^ 2 = s₂ := by
    rw [h0, h3, dist_pt_sq,
      show (0 - -(Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2)) ^ 2 =
        Real.sin (2 * Real.pi / 5) ^ 2 * (Real.sqrt 5 - 1) ^ 2 / 4 by ring, hS1_sq]
    dsimp only [s₂]; ring_nf; rw [hq3, hq_sq]; ring
  exact ⟨d01, d12, d23, d04, d02, d03⟩

private lemma unitPent_dists (x y : ℝ) :
    let p := Polygon.regular 5 0 1 0
    let S₁ := Real.sin (2 * Real.pi / 5)
    let s₁ := (5 - Real.sqrt 5) / 2
    let s₂ := (5 + Real.sqrt 5) / 2
    sqMs (p 0) (p 1) (p 2) = {s₁, s₁, s₂} ∧
      sqMs (p 0) (p 2) (p 3) = {s₂, s₁, s₂} ∧
      dist (pt x y) (p 0) ^ 2 = (x - 1) ^ 2 + y ^ 2 ∧
      dist (pt x y) (p 1) ^ 2 = (x - 1) ^ 2 + y ^ 2 + s₁ * x - 2 * S₁ * y ∧
      dist (pt x y) (p 4) ^ 2 = (x - 1) ^ 2 + y ^ 2 + s₁ * x + 2 * S₁ * y ∧
      dist (pt x y) (p 2) ^ 2 = (x - 1) ^ 2 + y ^ 2 + s₂ * x - S₁ * (Real.sqrt 5 - 1) * y ∧
      dist (pt x y) (p 3) ^ 2 = (x - 1) ^ 2 + y ^ 2 + s₂ * x + S₁ * (Real.sqrt 5 - 1) * y := by
  intro p S₁ s₁ s₂
  obtain ⟨hq_sq, _, _, _, hS1_sq, _⟩ := unitPent_trig
  obtain ⟨d01, d12, d23, _, d02, d03⟩ := unitPent_side_dists
  have hq3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by linear_combination Real.sqrt 5 * hq_sq
  have h0 : p 0 = pt 1 0 := unitPent_vals 0
  have h1 : p 1 = pt ((Real.sqrt 5 - 1) / 4) S₁ := unitPent_vals 1
  have h2 : p 2 = pt (-(Real.sqrt 5 + 1) / 4) (S₁ * (Real.sqrt 5 - 1) / 2) := unitPent_vals 2
  have h3 : p 3 = pt (-(Real.sqrt 5 + 1) / 4) (-(S₁ * (Real.sqrt 5 - 1) / 2)) :=
    unitPent_vals 3
  have h4 : p 4 = pt ((Real.sqrt 5 - 1) / 4) (-S₁) := unitPent_vals 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqMs, d01, d12, dist_comm (p 2) (p 0), d02]
  · rw [sqMs, d02, d23, dist_comm (p 3) (p 0), d03]
  · rw [h0, dist_pt_sq]; ring
  · rw [h1, dist_pt_sq]; dsimp only [s₁]; linear_combination hS1_sq + (1 / 16 : ℝ) * hq_sq
  · rw [h4, dist_pt_sq]; dsimp only [s₁]; linear_combination hS1_sq + (1 / 16 : ℝ) * hq_sq
  · rw [h2, dist_pt_sq,
      show (y - S₁ * (Real.sqrt 5 - 1) / 2) ^ 2 =
        y ^ 2 - S₁ * (Real.sqrt 5 - 1) * y + S₁ ^ 2 * (Real.sqrt 5 - 1) ^ 2 / 4 by ring, hS1_sq]
    dsimp only [s₂]; ring_nf; rw [hq3, hq_sq]; ring
  · rw [h3, dist_pt_sq,
      show (y - -(S₁ * (Real.sqrt 5 - 1) / 2)) ^ 2 =
        y ^ 2 + S₁ * (Real.sqrt 5 - 1) * y + S₁ ^ 2 * (Real.sqrt 5 - 1) ^ 2 / 4 by ring, hS1_sq]
    dsimp only [s₂]; ring_nf; rw [hq3, hq_sq]; ring

private lemma pentagon_line_y0 {x : ℝ} (hx : x ≠ 1)
    (hcount : (insert (pt x 0) (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3) :
    False := by
  set p := Polygon.regular 5 0 1 0
  set F : Plane := pt x 0
  set S : Set Plane := insert F p.vertexSet
  obtain ⟨hq_sq, hq_gt, hq_lt, hS1_pos, _⟩ := unitPent_trig
  obtain ⟨d01, _, _, _, d02, _⟩ := unitPent_side_dists
  have h0 : p 0 = pt 1 0 := unitPent_vals 0
  have h1 : p 1 = pt ((Real.sqrt 5 - 1) / 4) (Real.sin (2 * Real.pi / 5)) := unitPent_vals 1
  have h2 : p 2 = pt (-(Real.sqrt 5 + 1) / 4)
      (Real.sin (2 * Real.pi / 5) * (Real.sqrt 5 - 1) / 2) := unitPent_vals 2
  set s₁ := (5 - Real.sqrt 5) / 2
  set s₂ := (5 + Real.sqrt 5) / 2
  set d₀ := (x - 1) ^ 2
  have hq3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by linear_combination Real.sqrt 5 * hq_sq
  have hs1_pos : 0 < s₁ := by dsimp only [s₁]; linarith
  have hs2_pos : 0 < s₂ := by dsimp only [s₂]; linarith
  have hs12 : s₁ ≠ s₂ := by dsimp only [s₁, s₂]; linarith
  have hF_mem : F ∈ S := Set.mem_insert F p.vertexSet
  have hp_mem : ∀ k : Fin 5, p k ∈ S := fun k ↦ Set.mem_insert_of_mem F ⟨k, rfl⟩
  have hF0 : F ≠ p 0 := fun h ↦
    hx (by have := congrArg (fun P : Plane ↦ P 0) h; rw [h0] at this; simpa [F] using this)
  have hF1 : F ≠ p 1 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 1) h; rw [h1] at this; simp [F] at this; linarith
  have hF2 : F ≠ p 2 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 1) h; rw [h2] at this; simp [F] at this; nlinarith
  obtain ⟨hp01, hp02, hp12, hp23, hp03, _⟩ := unitPent_ne_pairs
  obtain ⟨hT1, hT2, hd0, hd1, _, hd2, _⟩ := unitPent_dists x 0
  have hdF0 : dist F (p 0) ^ 2 = d₀ := by dsimp only [F, d₀] at hd0 ⊢; rw [hd0]; ring
  have hd1F : dist (p 1) F ^ 2 = d₀ + s₁ * x := by
    rw [dist_comm]; dsimp only [F, d₀, s₁] at hd1 ⊢; rw [hd1]; ring
  have hd2F : dist (p 2) F ^ 2 = d₀ + s₂ * x := by
    rw [dist_comm]; dsimp only [F, d₀, s₂] at hd2 ⊢; rw [hd2]; ring
  have hU1_ms : sqMs F (p 0) (p 1) = {d₀, s₁, d₀ + s₁ * x} := by rw [sqMs, d01, hdF0, hd1F]
  have hU2_ms : sqMs F (p 0) (p 2) = {d₀, s₂, d₀ + s₂ * x} := by rw [sqMs, d02, hdF0, hd2F]
  let T_sm := Set.PointTriple.ofTriple (hp_mem 0) (hp_mem 1) (hp_mem 2) hp01 hp12 hp02.symm
  let T_lg := Set.PointTriple.ofTriple (hp_mem 0) (hp_mem 2) (hp_mem 3) hp02 hp23 hp03.symm
  let U₁ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 1) hF0 hp01 hF1.symm
  let U₂ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 2) hF0 hp02 hF2.symm
  refine four_ge_false_of_le hcount T_sm T_lg U₁ U₂ ?_ ?_ ?_ ?_ ?_ ?_
  · exact triple_not_cong (not_cong_of_sqMs_sum_ne hT1 hT2 (by linarith))
  · refine triple_not_cong (fun heq ↦ ?_)
    rw [areCongruent_iff_sqMs, hT1, hU1_ms] at heq
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (heq.trans (ms3_swap12 _ _ _))) with
      ⟨hd, hdx⟩ | ⟨hd, hdx⟩
    · have hmul : s₁ * x = Real.sqrt 5 := by dsimp only [s₁, s₂] at *; linarith
      have hd' : (x - 1) ^ 2 = s₁ := hd.symm
      have hid : (s₁ * x - s₁) ^ 2 = s₁ ^ 3 := by linear_combination s₁ ^ 2 * hd'
      rw [hmul] at hid; dsimp only [s₁] at hid; ring_nf at hid; rw [hq3, hq_sq] at hid; linarith
    · have hmul : s₁ * x = -Real.sqrt 5 := by dsimp only [s₁, s₂] at *; linarith
      have hdx' : (x - 1) ^ 2 = s₂ := hdx.symm
      have hid : (s₁ * x - s₁) ^ 2 = s₁ ^ 2 * s₂ := by linear_combination s₁ ^ 2 * hdx'
      rw [hmul] at hid; dsimp only [s₁, s₂] at hid; ring_nf at hid; rw [hq3, hq_sq] at hid
      linarith
  · refine triple_not_cong (fun heq ↦ ?_)
    rw [areCongruent_iff_sqMs, hT1, hU2_ms] at heq
    have heq' := (ms3_rot _ _ _).trans (heq.trans (ms3_swap12 _ _ _))
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq') with ⟨hd, hdx⟩ | ⟨hd, hdx⟩ <;>
    · have hx0 : x = 0 := mul_left_cancel₀ hs2_pos.ne' (by dsimp only [s₁, s₂] at *; linarith)
      dsimp only [d₀] at hd; rw [hx0] at hd; linarith
  · refine triple_not_cong (fun heq ↦ ?_)
    rw [areCongruent_iff_sqMs, hT2, hU1_ms] at heq
    have heq' := (ms3_swap12 _ _ _).trans (heq.trans (ms3_swap12 _ _ _))
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq') with ⟨hd, hdx⟩ | ⟨hd, hdx⟩ <;>
    · have hx0 : x = 0 := mul_left_cancel₀ hs1_pos.ne' (by dsimp only [s₁, s₂] at *; linarith)
      dsimp only [d₀] at hd; rw [hx0] at hd; linarith
  · refine triple_not_cong (fun heq ↦ ?_)
    rw [areCongruent_iff_sqMs, hT2, hU2_ms] at heq
    have heq' := (ms3_swap23 _ _ _).trans (heq.trans (ms3_swap12 _ _ _))
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq') with ⟨hd, hdx⟩ | ⟨hd, hdx⟩
    · have hmul : s₂ * x = -Real.sqrt 5 := by dsimp only [s₁, s₂] at *; linarith
      have hd' : (x - 1) ^ 2 = s₂ := hd.symm
      have hid : (s₂ * x - s₂) ^ 2 = s₂ ^ 3 := by linear_combination s₂ ^ 2 * hd'
      rw [hmul] at hid; dsimp only [s₁, s₂] at hid; ring_nf at hid; rw [hq3, hq_sq] at hid
      linarith
    · have hmul : s₂ * x = Real.sqrt 5 := by dsimp only [s₁, s₂] at *; linarith
      have hdx' : (x - 1) ^ 2 = s₁ := hdx.symm
      have hid : (s₂ * x - s₂) ^ 2 = s₂ ^ 2 * s₁ := by linear_combination s₂ ^ 2 * hdx'
      rw [hmul] at hid; dsimp only [s₁, s₂] at hid; ring_nf at hid; rw [hq3, hq_sq] at hid
      linarith
  · refine triple_not_cong (fun heq ↦ ?_)
    rw [areCongruent_iff_sqMs, hU1_ms, hU2_ms] at heq
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq) with ⟨h12, _⟩ | ⟨h12, h21⟩
    · exact hs12 h12
    · have hmul : (s₂ - s₁) * (x + 1) = 0 := by linarith
      have hx1 : x = -1 := by
        have h := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hs12.symm)
        linarith
      dsimp only [d₀] at h12; rw [hx1] at h12; dsimp only [s₁, s₂] at h12; linarith

private lemma reflectY_unitPent_vertexSet :
    reflectY '' (Polygon.regular 5 0 1 0).vertexSet = (Polygon.regular 5 0 1 0).vertexSet := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := unitPent_verts
  ext P; simp only [Set.mem_image, Polygon.mem_vertexSet_iff]
  constructor
  · rintro ⟨Q, ⟨k, rfl⟩, rfl⟩
    fin_cases k <;> [exact ⟨0, by simp [reflectY, h0]⟩; exact ⟨4, by simp [reflectY, h1, h4]⟩;
      exact ⟨3, by simp [reflectY, h2, h3]⟩; exact ⟨2, by simp [reflectY, h2, h3]⟩;
      exact ⟨1, by simp [reflectY, h1, h4]⟩]
  · rintro ⟨k, rfl⟩
    fin_cases k <;> [exact ⟨Polygon.regular 5 0 1 0 0, ⟨0, rfl⟩, by simp [reflectY, h0]⟩;
      exact ⟨Polygon.regular 5 0 1 0 4, ⟨4, rfl⟩, by simp [reflectY, h1, h4]⟩;
      exact ⟨Polygon.regular 5 0 1 0 3, ⟨3, rfl⟩, by simp [reflectY, h2, h3]⟩;
      exact ⟨Polygon.regular 5 0 1 0 2, ⟨2, rfl⟩, by simp [reflectY, h2, h3]⟩;
      exact ⟨Polygon.regular 5 0 1 0 1, ⟨1, rfl⟩, by simp [reflectY, h1, h4]⟩]

private lemma pentagon_line_x1_pos {y : ℝ} (hy : 0 < y)
    (hcount : (insert (pt 1 y) (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3) :
    False := by
  set p := Polygon.regular 5 0 1 0
  set F : Plane := pt 1 y
  set S : Set Plane := insert F p.vertexSet
  obtain ⟨hq_sq, hq_gt, hq_lt, hS1_pos, hS1_sq, _⟩ := unitPent_trig
  obtain ⟨d01, _, d23, d04, _, _⟩ := unitPent_side_dists
  obtain ⟨h0, h1, h2, h3, h4⟩ := unitPent_verts
  set S₁ := Real.sin (2 * Real.pi / 5)
  set s₁ := (5 - Real.sqrt 5) / 2
  set s₂ := (5 + Real.sqrt 5) / 2
  have hF_mem : F ∈ S := Set.mem_insert F p.vertexSet
  have hp_mem : ∀ k : Fin 5, p k ∈ S := fun k ↦ Set.mem_insert_of_mem F ⟨k, rfl⟩
  have hF0 : F ≠ p 0 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 1) h; rw [h0] at this; simp [F] at this; linarith
  have hF1 : F ≠ p 1 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h1] at this; simp [F] at this; linarith
  have hF2 : F ≠ p 2 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h2] at this; simp [F] at this; linarith
  have hF3 : F ≠ p 3 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h3] at this; simp [F] at this; linarith
  have hF4 : F ≠ p 4 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h4] at this; simp [F] at this; linarith
  obtain ⟨hp01, hp02, hp12, hp23, hp03, hp04⟩ := unitPent_ne_pairs
  obtain ⟨hT1, hT2, hd0, hd1, hd4, hd2, hd3⟩ := unitPent_dists 1 y
  have hdF0 : dist F (p 0) ^ 2 = y ^ 2 := by dsimp only [F] at hd0 ⊢; rw [hd0]; ring
  have hd1F : dist (p 1) F ^ 2 = s₁ + y ^ 2 - 2 * S₁ * y := by
    rw [dist_comm]; dsimp only [F, s₁, S₁] at hd1 ⊢; rw [hd1]; ring
  have hd4F : dist (p 4) F ^ 2 = s₁ + y ^ 2 + 2 * S₁ * y := by
    rw [dist_comm]; dsimp only [F, s₁, S₁] at hd4 ⊢; rw [hd4]; ring
  have hV1_ms : sqMs F (p 0) (p 1) = {y ^ 2, s₁, s₁ + y ^ 2 - 2 * S₁ * y} := by
    rw [sqMs, d01, hdF0, hd1F]
  have hV4_ms : sqMs F (p 0) (p 4) = {y ^ 2, s₁, s₁ + y ^ 2 + 2 * S₁ * y} := by
    rw [sqMs, d04, hdF0, hd4F]
  let T_sm := Set.PointTriple.ofTriple (hp_mem 0) (hp_mem 1) (hp_mem 2) hp01 hp12 hp02.symm
  let T_lg := Set.PointTriple.ofTriple (hp_mem 0) (hp_mem 2) (hp_mem 3) hp02 hp23 hp03.symm
  let V₁ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 1) hF0 hp01 hF1.symm
  let V₄ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 4) hF0 hp04 hF4.symm
  have h_sm_lg : ¬ ({p 0, p 1, p 2} : Set Plane).AreCongruent {p 0, p 2, p 3} :=
    not_cong_of_sqMs_sum_ne hT1 hT2 (by linarith)
  have h_sm_V4 : ¬ ({p 0, p 1, p 2} : Set Plane).AreCongruent {F, p 0, p 4} := fun heq ↦ by
    rw [areCongruent_iff_sqMs, hT1, hV4_ms] at heq
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (heq.trans (ms3_swap12 _ _ _))) with
      ⟨hy1, hsum⟩ | ⟨hy2, _⟩
    · dsimp only [s₁, s₂] at hy1 hsum
      have h2Sy : 2 * S₁ * y = (3 * Real.sqrt 5 - 5) / 2 := by linarith
      have hsq : (2 * S₁ * y) ^ 2 = ((3 * Real.sqrt 5 - 5) / 2) ^ 2 := by rw [h2Sy]
      have hL : (2 * S₁ * y) ^ 2 = ((5 + Real.sqrt 5) / 2) * ((5 - Real.sqrt 5) / 2) := by
        calc (2 * S₁ * y) ^ 2 = 4 * S₁ ^ 2 * y ^ 2 := by ring
          _ = 4 * ((5 + Real.sqrt 5) / 8) * ((5 - Real.sqrt 5) / 2) := by
            dsimp only [S₁]; rw [hS1_sq, ← hy1]
          _ = ((5 + Real.sqrt 5) / 2) * ((5 - Real.sqrt 5) / 2) := by ring
      rw [hL] at hsq; ring_nf at hsq; rw [hq_sq] at hsq; linarith
    · dsimp only [s₁, s₂] at hy2
      linarith [pow_pos hy 2, mul_pos hS1_pos hy]
  have h_lg_V4 : ¬ ({p 0, p 2, p 3} : Set Plane).AreCongruent {F, p 0, p 4} := fun heq ↦ by
    rw [areCongruent_iff_sqMs, hT2, hV4_ms] at heq
    have heq' := (ms3_swap12 _ _ _).trans (heq.trans (ms3_swap12 _ _ _))
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq') with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
    · dsimp only [s₁, s₂] at h1 h2'
      linarith [mul_pos hS1_pos hy, hq_lt]
  have h_V1_V4 : ¬ ({F, p 0, p 1} : Set Plane).AreCongruent {F, p 0, p 4} :=
    not_cong_of_sqMs_sum_ne hV1_ms hV4_ms (by have := mul_pos hS1_pos hy; linarith)
  have h_lg_V1 : ¬ ({p 0, p 2, p 3} : Set Plane).AreCongruent {F, p 0, p 1} := fun heq ↦ by
    rw [areCongruent_iff_sqMs, hT2, hV1_ms] at heq
    have heq' := (ms3_swap12 _ _ _).trans (heq.trans (ms3_swap12 _ _ _))
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq') with ⟨hy2, hsum⟩ | ⟨hy2, hsum⟩
    · have h2Sy : 2 * S₁ * y = s₁ := by dsimp only [s₁, s₂] at *; linarith
      have hsq : (2 * S₁ * y) ^ 2 = s₁ ^ 2 := by rw [h2Sy]
      have hL : (2 * S₁ * y) ^ 2 = s₂ ^ 2 := by
        calc (2 * S₁ * y) ^ 2 = 4 * S₁ ^ 2 * y ^ 2 := by ring
          _ = 4 * ((5 + Real.sqrt 5) / 8) * s₂ := by dsimp only [S₁, s₂]; rw [hS1_sq, ← hy2]
          _ = s₂ ^ 2 := by dsimp only [s₂]; ring
      rw [hL] at hsq; dsimp only [s₁, s₂] at hsq
      have hsqrt : 5 * Real.sqrt 5 = 0 := by linear_combination hsq
      linarith [hq_gt]
    · have h2Sy : 2 * S₁ * y = s₁ := by dsimp only [s₁, s₂] at *; linarith
      have hsq : (2 * S₁ * y) ^ 2 = s₁ ^ 2 := by rw [h2Sy]
      have hsum' : y ^ 2 = s₂ := by dsimp only [s₁, s₂] at *; linarith
      have hL : (2 * S₁ * y) ^ 2 = s₂ ^ 2 := by
        calc (2 * S₁ * y) ^ 2 = 4 * S₁ ^ 2 * y ^ 2 := by ring
          _ = 4 * ((5 + Real.sqrt 5) / 8) * s₂ := by dsimp only [S₁]; rw [hS1_sq, hsum']
          _ = s₂ ^ 2 := by dsimp only [s₂]; ring
      rw [hL] at hsq; dsimp only [s₁, s₂] at hsq
      have hsqrt : 5 * Real.sqrt 5 = 0 := by linear_combination hsq
      linarith [hq_gt]
  by_cases hV1_sm : ({p 0, p 1, p 2} : Set Plane).AreCongruent {F, p 0, p 1}
  · rw [areCongruent_iff_sqMs, hT1, hV1_ms] at hV1_sm
    have hy_eq : y = 2 * S₁ := by
      rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (hV1_sm.trans (ms3_swap12 _ _ _))) with
        ⟨hy1, hsum⟩ | ⟨hy2, hsum⟩
      · dsimp only [s₁, s₂] at hy1 hsum
        have : 0 < S₁ * y := mul_pos hS1_pos hy; linarith
      · have h2Sy : 2 * S₁ * y = s₂ := by dsimp only [s₁, s₂] at *; linarith
        have h4S : 4 * S₁ ^ 2 = s₂ := by dsimp only [S₁, s₂]; rw [hS1_sq]; ring
        have hfac : 2 * S₁ * (y - 2 * S₁) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by linarith))
    let W := Set.PointTriple.ofTriple hF_mem (hp_mem 2) (hp_mem 3) hF2 hp23 hF3.symm
    have hdF2 : dist F (p 2) ^ 2 = 5 := by
      dsimp only [F] at hd2 ⊢; rw [hd2, hy_eq]
      rw [show (1 - 1) ^ 2 + (2 * S₁) ^ 2 + (5 + Real.sqrt 5) / 2 * 1 -
          S₁ * (Real.sqrt 5 - 1) * (2 * S₁) =
          S₁ ^ 2 * (6 - 2 * Real.sqrt 5) + (5 + Real.sqrt 5) / 2 by dsimp only [S₁]; ring]
      dsimp only [S₁]; rw [hS1_sq]; ring_nf; rw [hq_sq]; ring
    have hd3F : dist (p 3) F ^ 2 = 5 + 2 * Real.sqrt 5 := by
      rw [dist_comm]; dsimp only [F] at hd3 ⊢; rw [hd3, hy_eq]
      rw [show (1 - 1) ^ 2 + (2 * S₁) ^ 2 + (5 + Real.sqrt 5) / 2 * 1 +
          S₁ * (Real.sqrt 5 - 1) * (2 * S₁) =
          S₁ ^ 2 * (2 + 2 * Real.sqrt 5) + (5 + Real.sqrt 5) / 2 by dsimp only [S₁]; ring]
      dsimp only [S₁]; rw [hS1_sq]; ring_nf; rw [hq_sq]; ring
    have hW_ms : sqMs F (p 2) (p 3) = {5, s₁, 5 + 2 * Real.sqrt 5} := by
      rw [sqMs, d23, hdF2, hd3F]
    have hV4_eq : sqMs F (p 0) (p 4) = {s₂, s₁, s₁ + 2 * s₂} := by
      rw [hV4_ms, hy_eq]
      have h4S : (2 * S₁) ^ 2 = s₂ := by dsimp only [S₁, s₂]; rw [mul_pow, hS1_sq]; ring
      have h2S : 2 * S₁ * (2 * S₁) = s₂ := by rw [← h4S]; ring
      rw [h4S, h2S, show s₁ + s₂ + s₂ = s₁ + 2 * s₂ by ring]
    refine four_ge_false_of_le hcount T_sm T_lg V₄ W (triple_not_cong h_sm_lg)
      (triple_not_cong h_sm_V4) ?_ (triple_not_cong h_lg_V4) ?_ ?_
    · exact triple_not_cong (not_cong_of_sqMs_sum_ne hT1 hW_ms (by dsimp only [s₁]; linarith))
    · exact triple_not_cong (not_cong_of_sqMs_sum_ne hT2 hW_ms (by dsimp only [s₁]; linarith))
    · exact triple_not_cong (not_cong_of_sqMs_sum_ne hV4_eq hW_ms
        (by dsimp only [s₁, s₂]; linarith))
  · exact four_ge_false_of_le hcount T_sm T_lg V₁ V₄ (triple_not_cong h_sm_lg)
      (triple_not_cong hV1_sm) (triple_not_cong h_sm_V4) (triple_not_cong h_lg_V1)
      (triple_not_cong h_lg_V4) (triple_not_cong h_V1_V4)

private lemma pentagon_line_x1 {y : ℝ} (hy : y ≠ 0)
    (hcount : (insert (pt 1 y) (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3) :
    False := by
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have himg : reflectY '' insert (pt 1 y) (Polygon.regular 5 0 1 0).vertexSet =
        insert (pt 1 (-y)) (Polygon.regular 5 0 1 0).vertexSet := by
      rw [Set.image_insert_eq, reflectY_unitPent_vertexSet]; simp [reflectY]
    have hcount' : (insert (pt 1 (-y))
        (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3 := by
      rw [← himg, isometry_reflectY.distinctTriangleCount_image]; exact hcount
    exact pentagon_line_x1_pos (neg_pos.mpr hy_neg) hcount'
  · exact pentagon_line_x1_pos hy_pos hcount

private lemma pentagon_line_xint_pos {y : ℝ} (hy : 0 < y)
    (hcount : (insert (pt (-(3 + Real.sqrt 5) / 2) y)
      (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3) : False := by
  set p := Polygon.regular 5 0 1 0
  set F : Plane := pt (-(3 + Real.sqrt 5) / 2) y
  set S : Set Plane := insert F p.vertexSet
  obtain ⟨hq_sq, hq_gt, hq_lt, hS1_pos, _⟩ := unitPent_trig
  obtain ⟨d01, _, _, d04, _, _⟩ := unitPent_side_dists
  have h0 : p 0 = pt 1 0 := unitPent_vals 0
  have h1 : p 1 = pt ((Real.sqrt 5 - 1) / 4) (Real.sin (2 * Real.pi / 5)) := unitPent_vals 1
  have h4 : p 4 = pt ((Real.sqrt 5 - 1) / 4) (-Real.sin (2 * Real.pi / 5)) := unitPent_vals 4
  set S₁ := Real.sin (2 * Real.pi / 5)
  set s₁ := (5 - Real.sqrt 5) / 2
  set s₂ := (5 + Real.sqrt 5) / 2
  have hF_mem : F ∈ S := Set.mem_insert F p.vertexSet
  have hp_mem : ∀ k : Fin 5, p k ∈ S := fun k ↦ Set.mem_insert_of_mem F ⟨k, rfl⟩
  have hF0 : F ≠ p 0 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h0] at this; simp [F] at this; linarith
  have hF1 : F ≠ p 1 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h1] at this; simp [F] at this; linarith
  have hF4 : F ≠ p 4 := fun h ↦ by
    have := congrArg (fun P : Plane ↦ P 0) h; rw [h4] at this; simp [F] at this; linarith
  obtain ⟨hp01, hp02, hp12, hp23, hp03, hp04⟩ := unitPent_ne_pairs
  obtain ⟨hT1, hT2, hd0, hd1, hd4, _, _⟩ := unitPent_dists (-(3 + Real.sqrt 5) / 2) y
  have hd0_gt : s₂ < dist F (p 0) ^ 2 := by
    dsimp only [F, s₂] at hd0 ⊢; rw [hd0]
    rw [show (-(3 + Real.sqrt 5) / 2 - 1) ^ 2 =
        (15 + 5 * Real.sqrt 5) / 2 + (1 / 4 : ℝ) * (Real.sqrt 5 ^ 2 - 5) by ring, hq_sq]
    nlinarith
  have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith
  let T_sm := Set.PointTriple.ofTriple (hp_mem 0) (hp_mem 1) (hp_mem 2) hp01 hp12 hp02.symm
  let T_lg := Set.PointTriple.ofTriple (hp_mem 0) (hp_mem 2) (hp_mem 3) hp02 hp23 hp03.symm
  let V₁ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 1) hF0 hp01 hF1.symm
  let V₄ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 4) hF0 hp04 hF4.symm
  have hnot_d0 : ∀ {a b c : ℝ} {X Y Z : Plane}, a ≤ s₂ → b ≤ s₂ → c ≤ s₂ →
      sqMs X Y Z = {a, b, c} → ∀ W : Plane,
        ¬ ({X, Y, Z} : Set Plane).AreCongruent {F, p 0, W} := by
    intro a b c X Y Z ha hb hc hms W heq
    rw [areCongruent_iff_sqMs, hms] at heq
    have hmem : dist F (p 0) ^ 2 ∈ ({a, b, c} : Multiset ℝ) := by rw [heq]; simp [sqMs]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> linarith
  refine four_ge_false_of_le hcount T_sm T_lg V₁ V₄
    (triple_not_cong (not_cong_of_sqMs_sum_ne hT1 hT2 (by linarith)))
    (triple_not_cong (hnot_d0 hs12.le hs12.le le_rfl hT1 (p 1)))
    (triple_not_cong (hnot_d0 hs12.le hs12.le le_rfl hT1 (p 4)))
    (triple_not_cong (hnot_d0 le_rfl hs12.le le_rfl hT2 (p 1)))
    (triple_not_cong (hnot_d0 le_rfl hs12.le le_rfl hT2 (p 4))) ?_
  refine triple_not_cong (fun heq ↦ ?_)
  rw [areCongruent_iff_sqMs, sqMs, sqMs, d01, d04, dist_comm (p 1) F, dist_comm (p 4) F] at heq
  dsimp only [F] at heq; rw [hd1, hd4] at heq
  have hs := congrArg Multiset.sum heq
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
  have : 0 < S₁ * y := mul_pos hS1_pos hy; linarith

private lemma pentagon_line_xint {y : ℝ} (hy : y ≠ 0)
    (hcount : (insert (pt (-(3 + Real.sqrt 5) / 2) y)
      (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3) : False := by
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have himg : reflectY '' insert (pt (-(3 + Real.sqrt 5) / 2) y)
        (Polygon.regular 5 0 1 0).vertexSet =
        insert (pt (-(3 + Real.sqrt 5) / 2) (-y)) (Polygon.regular 5 0 1 0).vertexSet := by
      rw [Set.image_insert_eq, reflectY_unitPent_vertexSet]; simp [reflectY]
    have hcount' : (insert (pt (-(3 + Real.sqrt 5) / 2) (-y))
        (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3 := by
      rw [← himg, isometry_reflectY.distinctTriangleCount_image]; exact hcount
    exact pentagon_line_xint_pos (neg_pos.mpr hy_neg) hcount'
  · exact pentagon_line_xint_pos hy_pos hcount

private lemma rotateOrigin_unitPent (m k : Fin 5) :
    rotateOrigin (2 * Real.pi * (m : ℕ) / 5) (Polygon.regular 5 0 1 0 k) =
      Polygon.regular 5 0 1 0 (k + m) := by
  have hk : Polygon.regular 5 0 1 0 k =
      pt (Real.cos (2 * Real.pi * (k : ℕ) / 5)) (Real.sin (2 * Real.pi * (k : ℕ) / 5)) := by
    ext i; fin_cases i <;> simp [Polygon.regular_apply]
  have hkm : Polygon.regular 5 0 1 0 (k + m) =
      pt (Real.cos (2 * Real.pi * ((k + m : Fin 5) : ℕ) / 5))
        (Real.sin (2 * Real.pi * ((k + m : Fin 5) : ℕ) / 5)) := by
    ext i; fin_cases i <;> simp [Polygon.regular_apply]
  rw [hk, rotateOrigin_pt, hkm]
  have hcos : Real.cos (2 * Real.pi * (k : ℕ) / 5) * Real.cos (2 * Real.pi * (m : ℕ) / 5) -
      Real.sin (2 * Real.pi * (k : ℕ) / 5) * Real.sin (2 * Real.pi * (m : ℕ) / 5) =
      Real.cos (2 * Real.pi * (k : ℕ) / 5 + 2 * Real.pi * (m : ℕ) / 5) :=
    (Real.cos_add _ _).symm
  have hsin : Real.cos (2 * Real.pi * (k : ℕ) / 5) * Real.sin (2 * Real.pi * (m : ℕ) / 5) +
      Real.sin (2 * Real.pi * (k : ℕ) / 5) * Real.cos (2 * Real.pi * (m : ℕ) / 5) =
      Real.sin (2 * Real.pi * (k : ℕ) / 5 + 2 * Real.pi * (m : ℕ) / 5) := by
    rw [Real.sin_add]; ring
  rw [hcos, hsin]
  have hmod : ∃ q : ℤ, 2 * Real.pi * (k : ℕ) / 5 + 2 * Real.pi * (m : ℕ) / 5 =
      2 * Real.pi * ((k + m : Fin 5) : ℕ) / 5 + q * (2 * Real.pi) := by
    by_cases hlt : (k : ℕ) + (m : ℕ) < 5
    · exact ⟨0, by rw [Fin.val_add_eq_ite, ite_eq_right (by omega)]; push_cast; ring⟩
    · have hv : ((k + m : Fin 5) : ℕ) = (k : ℕ) + (m : ℕ) - 5 := by
        rw [Fin.val_add_eq_ite, ite_eq_left (by omega)]
      exact ⟨1, by rw [hv, Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring⟩
  obtain ⟨q, hq⟩ := hmod
  rw [hq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma pentagon_unit_adj {F : Plane} (hF : F ∉ (Polygon.regular 5 0 1 0).vertexSet)
    (hcount : (insert F (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3)
    (hcong : ({F, Polygon.regular 5 0 1 0 0, Polygon.regular 5 0 1 0 1} :
      Set Plane).AreCongruent {F, Polygon.regular 5 0 1 0 0, Polygon.regular 5 0 1 0 4}) :
    False := by
  set p := Polygon.regular 5 0 1 0
  obtain ⟨_, _, hq_lt, hS1_pos, _⟩ := unitPent_trig
  have h0 : p 0 = pt 1 0 := unitPent_vals 0
  have h1 : p 1 = pt ((Real.sqrt 5 - 1) / 4) (Real.sin (2 * Real.pi / 5)) := unitPent_vals 1
  have h4 : p 4 = pt ((Real.sqrt 5 - 1) / 4) (-Real.sin (2 * Real.pi / 5)) := unitPent_vals 4
  have hcong' : ({p 0, p 1, F} : Set Plane).AreCongruent {p 0, p 4, F} := by
    rwa [← set3_rot F (p 0) (p 1), ← set3_rot F (p 0) (p 4)]
  have harea := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
    hcong'
  rw [← pt_eta F, h0, h1, h4] at harea
  simp only [pt_sub, areaForm_pt] at harea
  set q := Real.sqrt 5
  set S₁ := Real.sin (2 * Real.pi / 5)
  have hsq : ((q - 5) / 4 * F 1 - S₁ * (F 0 - 1)) ^ 2 =
      ((q - 5) / 4 * F 1 + S₁ * (F 0 - 1)) ^ 2 := by
    have ha := congrArg (· ^ 2) harea
    rw [sq_abs, sq_abs] at ha
    convert ha using 2 <;> ring
  have hmul : ((q - 5) / 4 * F 1) * (S₁ * (F 0 - 1)) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · have hF1 : F 1 = 0 := (mul_eq_zero.mp h).resolve_left (by linarith)
    have hF_eq : F = pt (F 0) 0 := plane_ext (by simp) (by simp [hF1])
    have hx : F 0 ≠ 1 := fun h1' ↦ hF ⟨0, by rw [h0, hF_eq, h1']⟩
    exact pentagon_line_y0 hx (by rwa [← hF_eq])
  · have hF0 : F 0 = 1 := by
      have := (mul_eq_zero.mp h).resolve_left hS1_pos.ne'; linarith
    have hF_eq : F = pt 1 (F 1) := plane_ext (by simp [hF0]) (by simp)
    have hy : F 1 ≠ 0 := fun h0' ↦ hF ⟨0, by rw [h0, hF_eq, h0']⟩
    exact pentagon_line_x1 hy (by rwa [← hF_eq])

private lemma pentagon_unit_opp {F : Plane} (hF : F ∉ (Polygon.regular 5 0 1 0).vertexSet)
    (hcount : (insert F (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3)
    (hcong : ({F, Polygon.regular 5 0 1 0 1, Polygon.regular 5 0 1 0 2} :
      Set Plane).AreCongruent {F, Polygon.regular 5 0 1 0 3, Polygon.regular 5 0 1 0 4}) :
    False := by
  set p := Polygon.regular 5 0 1 0
  obtain ⟨hq_sq, _, _, hS1_pos, _⟩ := unitPent_trig
  obtain ⟨h0, h1, h2, h3, h4⟩ := unitPent_verts
  have hcong' : ({p 1, p 2, F} : Set Plane).AreCongruent {p 3, p 4, F} := by
    rwa [← set3_rot F (p 1) (p 2), ← set3_rot F (p 3) (p 4)]
  have harea := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
    hcong'
  rw [← pt_eta F, h1, h2, h3, h4] at harea
  simp only [pt_sub, areaForm_pt] at harea
  set q := Real.sqrt 5
  set S₁ := Real.sin (2 * Real.pi / 5)
  set A := S₁ * (1 - (q - 3) / 2 * F 0)
  set B := q / 2 * F 1
  have hL : (-(q + 1) / 4 - (q - 1) / 4) * (F 1 - S₁) -
      (S₁ * (q - 1) / 2 - S₁) * (F 0 - (q - 1) / 4) = A - B := by
    dsimp only [A, B]; ring_nf; linear_combination S₁ * (1 / 8 : ℝ) * hq_sq
  have hR : ((q - 1) / 4 - -(q + 1) / 4) * (F 1 - -(S₁ * (q - 1) / 2)) -
      (-S₁ - -(S₁ * (q - 1) / 2)) * (F 0 - -(q + 1) / 4) = A + B := by
    dsimp only [A, B]; ring_nf; linear_combination S₁ * (1 / 8 : ℝ) * hq_sq
  rw [hL, hR] at harea
  have hsq : (A - B) ^ 2 = (A + B) ^ 2 := by
    have ha := congrArg (· ^ 2) harea; rwa [sq_abs, sq_abs] at ha
  have hmul : A * B = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hA | hB
  · have hA' : 1 - (q - 3) / 2 * F 0 = 0 := (mul_eq_zero.mp hA).resolve_left hS1_pos.ne'
    have hF0 : F 0 = -(3 + q) / 2 := by
      have hfac : (q ^ 2 - 9) * F 0 = 2 * (q + 3) := by linear_combination -2 * (q + 3) * hA'
      rw [hq_sq] at hfac; linarith
    have hF_eq : F = pt (-(3 + q) / 2) (F 1) := plane_ext (by simp [hF0]) (by simp)
    by_cases h0' : F 1 = 0
    · have hF_y0 : F = pt (F 0) 0 := plane_ext (by simp) (by simp [h0'])
      have hx : F 0 ≠ 1 := fun h1' ↦ hF ⟨0, by rw [h0, hF_y0, h1']⟩
      exact pentagon_line_y0 hx (by rwa [← hF_y0])
    · exact pentagon_line_xint h0' (by rwa [← hF_eq])
  · have hF1 : F 1 = 0 := (mul_eq_zero.mp hB).resolve_left (by linarith)
    have hF_eq : F = pt (F 0) 0 := plane_ext (by simp) (by simp [hF1])
    have hx : F 0 ≠ 1 := fun h1' ↦ hF ⟨0, by rw [h0, hF_eq, h1']⟩
    exact pentagon_line_y0 hx (by rwa [← hF_eq])

private lemma pentagon_unit_four_triangles {F : Plane}
    (hF : F ∉ (Polygon.regular 5 0 1 0).vertexSet) :
    4 ≤ (insert F (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount := by
  by_contra! hle
  have hcount : (insert F (Polygon.regular 5 0 1 0).vertexSet).distinctTriangleCount ≤ 3 :=
    Order.le_of_lt_succ hle
  set p := Polygon.regular 5 0 1 0
  set S : Set Plane := insert F p.vertexSet
  have hF_mem : F ∈ S := Set.mem_insert F p.vertexSet
  have hp_mem : ∀ k : Fin 5, p k ∈ S := fun k ↦ Set.mem_insert_of_mem F ⟨k, rfl⟩
  have hFk : ∀ k : Fin 5, F ≠ p k := fun k h ↦ hF ⟨k, h.symm⟩
  let T₀ := Set.PointTriple.ofTriple hF_mem (hp_mem 0) (hp_mem 1)
    (hFk 0) (unitPent_inj.ne (by decide)) (hFk 1).symm
  let T₁ := Set.PointTriple.ofTriple hF_mem (hp_mem 1) (hp_mem 2)
    (hFk 1) (unitPent_inj.ne (by decide)) (hFk 2).symm
  let T₂ := Set.PointTriple.ofTriple hF_mem (hp_mem 2) (hp_mem 3)
    (hFk 2) (unitPent_inj.ne (by decide)) (hFk 3).symm
  let T₃ := Set.PointTriple.ofTriple hF_mem (hp_mem 3) (hp_mem 4)
    (hFk 3) (unitPent_inj.ne (by decide)) (hFk 4).symm
  have hrot_step : ∀ (m : Fin 5),
      let r := rotateOrigin (2 * Real.pi * (m : ℕ) / 5)
      r F ∉ p.vertexSet ∧ (insert (r F) p.vertexSet).distinctTriangleCount ≤ 3 := by
    intro m r
    have hvp : r '' p.vertexSet = p.vertexSet := by
      ext P; simp only [Set.mem_image, Polygon.mem_vertexSet_iff]
      constructor
      · rintro ⟨Q, ⟨k, rfl⟩, rfl⟩
        exact ⟨k + m, (rotateOrigin_unitPent m k).symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨p (k - m), ⟨k - m, rfl⟩, by
          dsimp only [r]; rw [rotateOrigin_unitPent, sub_add_cancel]⟩
    have hrnot : r F ∉ p.vertexSet := fun ⟨k, hk⟩ ↦ hF ⟨k - m,
      (isometry_rotateOrigin _).injective (by rw [rotateOrigin_unitPent, sub_add_cancel, hk])⟩
    have hrcount : (insert (r F) p.vertexSet).distinctTriangleCount ≤ 3 := by
      rw [← hvp, ← Set.image_insert_eq, (isometry_rotateOrigin _).distinctTriangleCount_image]
      exact hcount
    exact ⟨hrnot, hrcount⟩
  refine four_ge_false_of_le hcount T₀ T₁ T₂ T₃ ?_ ?_ ?_ ?_ ?_ ?_
  · refine triple_not_cong (fun hcong ↦ ?_)
    have hc := triple_cong_of_isometry
      (isometry_rotateOrigin (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5)) hcong
    dsimp only [p] at hc; simp only [rotateOrigin_unitPent] at hc
    rw [show (0 : Fin 5) + 4 = 4 by decide, show (1 : Fin 5) + 4 = 0 by decide,
      show (2 : Fin 5) + 4 = 1 by decide, set3_swap23 _ (p 4) (p 0)] at hc
    exact pentagon_unit_adj (hrot_step 4).1 (hrot_step 4).2 hc.symm
  · refine triple_not_cong (fun hcong ↦ ?_)
    have hc := triple_cong_of_isometry
      (isometry_rotateOrigin (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5)) hcong
    dsimp only [p] at hc; simp only [rotateOrigin_unitPent] at hc
    rw [show (0 : Fin 5) + 1 = 1 by decide, show (1 : Fin 5) + 1 = 2 by decide,
      show (2 : Fin 5) + 1 = 3 by decide, show (3 : Fin 5) + 1 = 4 by decide] at hc
    exact pentagon_unit_opp (hrot_step 1).1 (hrot_step 1).2 hc
  · refine triple_not_cong (fun hcong ↦ ?_)
    have hc := triple_cong_of_isometry
      (isometry_rotateOrigin (2 * Real.pi * ((3 : Fin 5) : ℕ) / 5)) hcong
    dsimp only [p] at hc; simp only [rotateOrigin_unitPent] at hc
    rw [show (0 : Fin 5) + 3 = 3 by decide, show (1 : Fin 5) + 3 = 4 by decide,
      show (3 : Fin 5) + 3 = 1 by decide, show (4 : Fin 5) + 3 = 2 by decide] at hc
    exact pentagon_unit_opp (hrot_step 3).1 (hrot_step 3).2 hc.symm
  · refine triple_not_cong (fun hcong ↦ ?_)
    have hc := triple_cong_of_isometry
      (isometry_rotateOrigin (2 * Real.pi * ((3 : Fin 5) : ℕ) / 5)) hcong
    dsimp only [p] at hc; simp only [rotateOrigin_unitPent] at hc
    rw [show (1 : Fin 5) + 3 = 4 by decide, show (2 : Fin 5) + 3 = 0 by decide,
      show (3 : Fin 5) + 3 = 1 by decide, set3_swap23 _ (p 4) (p 0)] at hc
    exact pentagon_unit_adj (hrot_step 3).1 (hrot_step 3).2 hc.symm
  · exact triple_not_cong (pentagon_unit_opp hF hcount)
  · refine triple_not_cong (fun hcong ↦ ?_)
    have hc := triple_cong_of_isometry
      (isometry_rotateOrigin (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5)) hcong
    dsimp only [p] at hc; simp only [rotateOrigin_unitPent] at hc
    rw [show (2 : Fin 5) + 2 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide,
      show (4 : Fin 5) + 2 = 1 by decide, set3_swap23 _ (p 4) (p 0)] at hc
    exact pentagon_unit_adj (hrot_step 2).1 (hrot_step 2).2 hc.symm

/-- Adding any sixth point outside a regular pentagon produces at least `4` distinct
triangles. -/
theorem regular_pentagon_add_point_four_triangles (c : Plane) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {F : Plane} (hF : F ∉ (Polygon.regular 5 c r θ₀).vertexSet) :
    4 ≤ (insert F (Polygon.regular 5 c r θ₀).vertexSet).distinctTriangleCount := by
  let g : Plane → Plane := fun x ↦ r⁻¹ • rotateOrigin (-θ₀) (x - c)
  have hg_inj : Function.Injective g := fun x y h ↦ by
    have h1 := congrArg (r • ·) h
    simp only [g, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h1
    exact sub_left_inj.mp ((isometry_rotateOrigin (-θ₀)).injective h1)
  have hg_vert : ∀ k : Fin 5, g (Polygon.regular 5 c r θ₀ k) = Polygon.regular 5 0 1 0 k :=
    fun k ↦ by
      have hpt : Polygon.regular 5 c r θ₀ k - c =
          r • pt (Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 5))
            (Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 5)) := by
        ext i; fin_cases i <;> simp [Polygon.regular_apply]
      dsimp only [g]
      rw [hpt, rotateOrigin_def, map_smul, ← rotateOrigin_def, rotateOrigin_pt]
      have hcos : Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 5) * Real.cos (-θ₀) -
          Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 5) * Real.sin (-θ₀) =
          Real.cos (0 + 2 * Real.pi * (k : ℕ) / 5) := by rw [← Real.cos_add]; congr 1; ring
      have hsin : Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 5) * Real.sin (-θ₀) +
          Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 5) * Real.cos (-θ₀) =
          Real.sin (0 + 2 * Real.pi * (k : ℕ) / 5) := by
        rw [add_comm (Real.cos _ * _), ← Real.sin_add]; congr 1; ring
      rw [hcos, hsin, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      ext i; fin_cases i <;> simp [Polygon.regular_apply]
  have hg_set : g '' (Polygon.regular 5 c r θ₀).vertexSet =
      (Polygon.regular 5 0 1 0).vertexSet := by
    ext P; simp only [Set.mem_image, Polygon.mem_vertexSet_iff]
    constructor
    · rintro ⟨Q, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (hg_vert k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨Polygon.regular 5 c r θ₀ k, ⟨k, rfl⟩, hg_vert k⟩
  have hg_not : g F ∉ (Polygon.regular 5 0 1 0).vertexSet := by
    rw [← hg_set]; exact fun ⟨Q, hQ, hQg⟩ ↦ hF (hg_inj hQg ▸ hQ)
  have hcount_eq : (g '' insert F (Polygon.regular 5 c r θ₀).vertexSet).distinctTriangleCount =
      (insert F (Polygon.regular 5 c r θ₀).vertexSet).distinctTriangleCount := by
    have hcomp : g '' insert F (Polygon.regular 5 c r θ₀).vertexSet =
        (r⁻¹ • ·) '' (rotateOrigin (-θ₀) '' ((· + -c) ''
          insert F (Polygon.regular 5 c r θ₀).vertexSet)) := by
      ext P; simp only [Set.mem_image, g]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨rotateOrigin (-θ₀) (x - c), ⟨x - c, ⟨x, hx, sub_eq_add_neg x c⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [sub_eq_add_neg]⟩
    rw [hcomp, Set.distinctTriangleCount_image_smul (inv_ne_zero hr.ne'),
      (isometry_rotateOrigin (-θ₀)).distinctTriangleCount_image,
      Set.distinctTriangleCount_image_add]
  rw [← hcount_eq, Set.image_insert_eq, hg_set]
  exact pentagon_unit_four_triangles hg_not

end Papers.arxiv_2308_13107
