module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.BarycentricSpherical

/-!
# Certified Numerical Bounds for Eq. (34), Table 1, and Example 16

This module formalizes rigorous, kernel-verified numerical bounds from
Marta Llorente, María Eugenia Mera, and Manuel Morán, *"On the Centred Hausdorff Measure of
the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Exact triangular lattice parameterization and pure-`Nat` cylinder-tree bounds**:
   `triPt`, `wordCoord`, `cylLower`, and `cylUpper`, reducing Euclidean distance tests on
   subtriangles $T_w$ and balls centered at $x_b$ or $f_{010}(z_2)$ to exact `Nat` arithmetic.
2. **Eq. (34) and Section 3 bounds on $C_{\mathrm{sph}}(x_b)$ and
   $\mathcal{H}_{\mathrm{sph}}^s(S)$**:
   `barycentricSphericalMaxDensity_ge`, `barycentricSphericalMaxDensity_le`,
   `inv_barycentricSphericalMaxDensity_ge`, `inv_barycentricSphericalMaxDensity_le`, and
   `sphericalHausdorffMeasure_sierpinskiGasket_le_08619`
   ($0.8610 \le (C_{\mathrm{sph}}(x_b))^{-1} \le 0.8619$ and
   $\mathcal{H}_{\mathrm{sph}}^s(S) \le 0.8619$).
3. **Table 1 / abstract $k = 14$ upper bound on $C^s(S)$**:
   `centeredHausdorffMeasure_sierpinskiGasket_le_1005611` ($C^s(S) \le 1.005611$).
4. **Example 16**:
   `sierpinskiMeasure_closedBall_barycenter_03108_bounds`,
   `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_le`, and
   `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge_of_lower`.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section TriangularLatticeAndTrees

/-- Affine parameterization of the equilateral triangle $T = \mathrm{conv}\{z_0, z_1, z_2\}$:
$\mathrm{triPt}(u, v) = (u + v / 2,\, \frac{\sqrt{3}}{2} v) = u z_1 + v z_2$. -/
noncomputable def triPt (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanVec2 (u + v / 2) ((Real.sqrt 3 / 2) * v)

lemma triPt_inj {u₁ v₁ u₂ v₂ : ℝ} (h : triPt u₁ v₁ = triPt u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [triPt, triPt, euclideanVec2_eq_iff] at h
  have hv : v₁ = v₂ := by nlinarith [h.2]
  exact ⟨by linarith [h.1], hv⟩

lemma triPt_zero_zero : triPt 0 0 = sierpinskiVertex 0 := by
  ext k; fin_cases k <;> simp [triPt]

lemma triPt_one_zero : triPt 1 0 = sierpinskiVertex 1 := by
  ext k; fin_cases k <;> simp [triPt]

lemma triPt_zero_one : triPt 0 1 = sierpinskiVertex 2 := by
  ext k; fin_cases k <;> simp [triPt]

lemma sierpinskiBarycenter_eq_triPt :
    sierpinskiBarycenter = triPt (1 / 3) (1 / 3) := by
  ext k; fin_cases k <;> simp [sierpinskiBarycenter_def, triPt] <;> ring

lemma f010_z2_eq_triPt :
    wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 2) = triPt (1 / 4) (1 / 8) := by
  ext k; fin_cases k <;>
    simp [wordMap, sierpinskiSim_def, sierpinskiShift_def, triPt] <;> ring

lemma sierpinskiSim_triPt (i : Fin 3) (u v : ℝ) :
    sierpinskiSim i (triPt u v) = match i with
      | 0 => triPt (u / 2) (v / 2)
      | 1 => triPt (u / 2 + 1 / 2) (v / 2)
      | 2 => triPt (u / 2) (v / 2 + 1 / 2) := by
  rcases fin3_eq_local i with rfl | rfl | rfl
  · conv_lhs => rw [← euclideanVec2_eta (sierpinskiSim 0 (triPt u v))]
    dsimp only
    conv_rhs => rw [triPt]
    rw [euclideanVec2_eq_iff]
    simp only [sierpinskiSim_apply_coord, sierpinskiShift_zero, euclideanVec2_apply_zero,
      euclideanVec2_apply_one, triPt]
    exact ⟨by ring, by ring⟩
  · conv_lhs => rw [← euclideanVec2_eta (sierpinskiSim 1 (triPt u v))]
    dsimp only
    conv_rhs => rw [triPt]
    rw [euclideanVec2_eq_iff]
    simp only [sierpinskiSim_apply_coord, sierpinskiShift_one, euclideanVec2_apply_zero,
      euclideanVec2_apply_one, triPt]
    exact ⟨by ring, by ring⟩
  · conv_lhs => rw [← euclideanVec2_eta (sierpinskiSim 2 (triPt u v))]
    dsimp only
    conv_rhs => rw [triPt]
    rw [euclideanVec2_eq_iff]
    simp only [sierpinskiSim_apply_coord, sierpinskiShift_two, euclideanVec2_apply_zero,
      euclideanVec2_apply_one, triPt]
    exact ⟨by ring, by ring⟩

/-- Exact rational quadratic form for squared Euclidean distance in `triPt` coordinates:
$\mathrm{dist}(\mathrm{triPt}(u_1, v_1), \mathrm{triPt}(u_2, v_2))^2 =
(u_1 - u_2)^2 + (u_1 - u_2)(v_1 - v_2) + (v_1 - v_2)^2$. -/
theorem dist_sq_triPt (u₁ v₁ u₂ v₂ : ℝ) :
    dist (triPt u₁ v₁) (triPt u₂ v₂) ^ 2 =
      (u₁ - u₂) ^ 2 + (u₁ - u₂) * (v₁ - v₂) + (v₁ - v₂) ^ 2 := by
  rw [triPt, triPt, dist_sq_euclideanVec2]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc ((u₁ + v₁ / 2) - (u₂ + v₂ / 2)) ^ 2 +
        (Real.sqrt 3 / 2 * v₁ - Real.sqrt 3 / 2 * v₂) ^ 2
      = (u₁ - u₂ + (v₁ - v₂) / 2) ^ 2 + Real.sqrt 3 ^ 2 * ((v₁ - v₂) / 2) ^ 2 := by ring
    _ = (u₁ - u₂ + (v₁ - v₂) / 2) ^ 2 + 3 * ((v₁ - v₂) / 2) ^ 2 := by rw [hsq]
    _ = (u₁ - u₂) ^ 2 + (u₁ - u₂) * (v₁ - v₂) + (v₁ - v₂) ^ 2 := by ring

/-- Integer lattice origin $(a, b)$ of a word $w \in \{0, 1, 2\}^*$ at scale $2^{|w|}$. -/
@[expose]
def wordCoord : Word (Fin 3) → ℕ × ℕ
  | [] => (0, 0)
  | 0 :: w => wordCoord w
  | 1 :: w => (2 ^ w.length + (wordCoord w).1, (wordCoord w).2)
  | 2 :: w => ((wordCoord w).1, 2 ^ w.length + (wordCoord w).2)

lemma wordCoord_nil : wordCoord [] = (0, 0) := rfl

lemma wordMap_triPt (w : Word (Fin 3)) (u v : ℝ) :
    wordMap sierpinskiSim w (triPt u v) =
      triPt (((wordCoord w).1 + u) / (2 : ℝ) ^ w.length)
        (((wordCoord w).2 + v) / (2 : ℝ) ^ w.length) := by
  induction w with
  | nil => simp [wordCoord]
  | cons i w ih =>
    change sierpinskiSim i (wordMap sierpinskiSim w (triPt u v)) = _
    rw [ih, sierpinskiSim_triPt]
    rcases fin3_eq_local i with rfl | rfl | rfl
    · simp only [wordCoord, List.length_cons, pow_succ]
      congr 1 <;> ring
    · simp only [wordCoord, List.length_cons, pow_succ, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 1
      · field_simp; ring
      · field_simp
    · simp only [wordCoord, List.length_cons, pow_succ, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 1
      · field_simp
      · field_simp; ring

lemma wordCoord_append_zero (w : Word (Fin 3)) :
    wordCoord (w ++ [0]) = (2 * (wordCoord w).1, 2 * (wordCoord w).2) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases fin3_eq_local i with rfl | rfl | rfl
    · simpa [wordCoord] using ih
    · simp only [List.cons_append, wordCoord, List.length_append, List.length_singleton, pow_succ]
      rw [ih]; exact Prod.ext (by ring) rfl
    · simp only [List.cons_append, wordCoord, List.length_append, List.length_singleton, pow_succ]
      rw [ih]; exact Prod.ext rfl (by ring)

lemma wordCoord_append_one (w : Word (Fin 3)) :
    wordCoord (w ++ [1]) = (2 * (wordCoord w).1 + 1, 2 * (wordCoord w).2) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases fin3_eq_local i with rfl | rfl | rfl
    · simpa [wordCoord] using ih
    · simp only [List.cons_append, wordCoord, List.length_append, List.length_singleton, pow_succ]
      rw [ih]; exact Prod.ext (by ring) rfl
    · simp only [List.cons_append, wordCoord, List.length_append, List.length_singleton, pow_succ]
      rw [ih]; exact Prod.ext rfl (by ring)

lemma wordCoord_append_two (w : Word (Fin 3)) :
    wordCoord (w ++ [2]) = (2 * (wordCoord w).1, 2 * (wordCoord w).2 + 1) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases fin3_eq_local i with rfl | rfl | rfl
    · simpa [wordCoord] using ih
    · simp only [List.cons_append, wordCoord, List.length_append, List.length_singleton, pow_succ]
      rw [ih]; exact Prod.ext (by ring) rfl
    · simp only [List.cons_append, wordCoord, List.length_append, List.length_singleton, pow_succ]
      rw [ih]; exact Prod.ext rfl (by ring)

lemma mem_sierpinskiTriangle_triPt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiTriangle) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ x = triPt u v := by
  obtain ⟨hx0, hx1, hx2⟩ := mem_sierpinskiTriangle_iff.mp hx
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨x 0 - x 1 / Real.sqrt 3, 2 * x 1 / Real.sqrt 3, ?_, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hs3]; linarith
  · positivity
  · have h1 : x 1 / Real.sqrt 3 ≤ 1 - x 0 := (div_le_iff₀' hs3).mpr (by linarith)
    have hsum : x 0 - x 1 / Real.sqrt 3 + 2 * x 1 / Real.sqrt 3 =
        x 0 + x 1 / Real.sqrt 3 := by ring
    linarith
  · conv_lhs => rw [← euclideanVec2_eta x]
    rw [triPt, euclideanVec2_eq_iff]
    constructor
    · field_simp; ring
    · field_simp

lemma sierpinskiSubtriangle_subset_closedBall_of_vertices
    {w : Word (Fin 3)} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h0 : dist (wordMap sierpinskiSim w (sierpinskiVertex 0)) c ≤ r)
    (h1 : dist (wordMap sierpinskiSim w (sierpinskiVertex 1)) c ≤ r)
    (h2 : dist (wordMap sierpinskiSim w (sierpinskiVertex 2)) c ≤ r) :
    sierpinskiSubtriangle w ⊆ Metric.closedBall c r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := mem_sierpinskiTriangle_triPt hx
  rw [Metric.mem_closedBall]
  have hlin : wordMap sierpinskiSim w (triPt u v) - c =
      (1 - u - v) • (wordMap sierpinskiSim w (sierpinskiVertex 0) - c) +
      u • (wordMap sierpinskiSim w (sierpinskiVertex 1) - c) +
      v • (wordMap sierpinskiSim w (sierpinskiVertex 2) - c) := by
    rw [← triPt_zero_zero, ← triPt_one_zero, ← triPt_zero_one,
      wordMap_triPt, wordMap_triPt, wordMap_triPt, wordMap_triPt, ← euclideanVec2_eta c]
    simp only [triPt, euclideanVec2_sub, smul_euclideanVec2, euclideanVec2_add,
      euclideanVec2_eq_iff]
    constructor <;> ring
  rw [dist_eq_norm, hlin]
  have h0' : ‖wordMap sierpinskiSim w (sierpinskiVertex 0) - c‖ ≤ r := by
    rwa [← dist_eq_norm]
  have h1' : ‖wordMap sierpinskiSim w (sierpinskiVertex 1) - c‖ ≤ r := by
    rwa [← dist_eq_norm]
  have h2' : ‖wordMap sierpinskiSim w (sierpinskiVertex 2) - c‖ ≤ r := by
    rwa [← dist_eq_norm]
  calc ‖(1 - u - v) • (wordMap sierpinskiSim w (sierpinskiVertex 0) - c) +
        u • (wordMap sierpinskiSim w (sierpinskiVertex 1) - c) +
        v • (wordMap sierpinskiSim w (sierpinskiVertex 2) - c)‖
      ≤ ‖(1 - u - v) • (wordMap sierpinskiSim w (sierpinskiVertex 0) - c) +
          u • (wordMap sierpinskiSim w (sierpinskiVertex 1) - c)‖ +
        ‖v • (wordMap sierpinskiSim w (sierpinskiVertex 2) - c)‖ := norm_add_le _ _
    _ ≤ ‖(1 - u - v) • (wordMap sierpinskiSim w (sierpinskiVertex 0) - c)‖ +
        ‖u • (wordMap sierpinskiSim w (sierpinskiVertex 1) - c)‖ +
        ‖v • (wordMap sierpinskiSim w (sierpinskiVertex 2) - c)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = (1 - u - v) * ‖wordMap sierpinskiSim w (sierpinskiVertex 0) - c‖ +
        u * ‖wordMap sierpinskiSim w (sierpinskiVertex 1) - c‖ +
        v * ‖wordMap sierpinskiSim w (sierpinskiVertex 2) - c‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ (1 - u - v) * r + u * r + v * r := by
        have hw0 : 0 ≤ 1 - u - v := by linarith
        gcongr
    _ = r := by ring

lemma sierpinskiCylinder_disjoint_closedBall_of_dist_vertex_gt
    {w : Word (Fin 3)} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hgt : r + (1 / 2 : ℝ) ^ w.length <
      dist (wordMap sierpinskiSim w (sierpinskiVertex 0)) c) :
    Disjoint (sierpinskiCylinder w) (Metric.closedBall c r) := by
  rw [Set.disjoint_left]
  intro y hy hyB
  rw [Metric.mem_closedBall] at hyB
  have h0_mem : wordMap sierpinskiSim w (sierpinskiVertex 0) ∈ sierpinskiCylinder w :=
    ⟨sierpinskiVertex 0, sierpinskiVertex_mem_sierpinskiGasket 0, rfl⟩
  have hdy : dist (wordMap sierpinskiSim w (sierpinskiVertex 0)) y ≤ (1 / 2 : ℝ) ^ w.length := by
    calc dist (wordMap sierpinskiSim w (sierpinskiVertex 0)) y
        ≤ Metric.diam (sierpinskiCylinder w) :=
          Metric.dist_le_diam_of_mem (isCompact_sierpinskiCylinder w).isBounded h0_mem hy
      _ = (1 / 2 : ℝ) ^ w.length := diam_sierpinskiCylinder w
  linarith [dist_triangle (wordMap sierpinskiSim w (sierpinskiVertex 0)) y c]

/-- Pure `Nat` squared difference $|x - y|^2$. -/
@[expose]
def natDiffSq (x y : ℕ) : ℕ :=
  let d := if x ≤ y then y - x else x - y
  d * d

/-- Pure `Nat` quadratic form $2(du^2 + du \cdot dv + dv^2) = du^2 + dv^2 + (du + dv)^2$
where $du = u_1 - u_2$ and $dv = v_1 - v_2$. -/
@[expose]
def triNormSqTwo (u₁ u₂ v₁ v₂ : ℕ) : ℕ :=
  natDiffSq u₁ u₂ + natDiffSq v₁ v₂ + natDiffSq (u₁ + v₁) (u₂ + v₂)

private lemma natDiffSq_cast (x y : ℕ) :
    ((natDiffSq x y : ℕ) : ℤ) = ((x : ℤ) - y) ^ 2 := by
  rw [natDiffSq, Nat.cast_mul]
  split_ifs with h
  · rw [Int.ofNat_sub h]; ring
  · rw [Int.ofNat_sub (Nat.le_of_not_ge h)]; ring

lemma triNormSqTwo_cast (u₁ u₂ v₁ v₂ : ℕ) :
    ((triNormSqTwo u₁ u₂ v₁ v₂ : ℕ) : ℤ) =
      2 * (((u₁ : ℤ) - u₂) ^ 2 + ((u₁ : ℤ) - u₂) * ((v₁ : ℤ) - v₂) +
        ((v₁ : ℤ) - v₂) ^ 2) := by
  dsimp [triNormSqTwo]
  simp only [Nat.cast_add, natDiffSq_cast]
  ring

/-- Pure `Nat` test whether all three vertices of subtriangle $(a, b)$ at scale `p2` ($= 2^k$)
lie in the closed ball centered at $\mathrm{triPt}(cu/cd, cv/cd)$ of radius $rn/rd$. -/
@[expose]
def insideTest (cu cv cd rn rd : ℕ) (a b p2 : ℕ) : Bool :=
  let rd2 := rd * rd
  let rhs := 2 * (rn * rn) * ((p2 * cd) * (p2 * cd))
  let acd := a * cd
  let bcd := b * cd
  let cup := cu * p2
  let cvp := cv * p2
  triNormSqTwo acd cup bcd cvp * rd2 ≤ rhs &&
  triNormSqTwo (acd + cd) cup bcd cvp * rd2 ≤ rhs &&
  triNormSqTwo acd cup (bcd + cd) cvp * rd2 ≤ rhs

/-- Pure `Nat` test whether subtriangle $(a, b)$ at scale `p2` ($= 2^k$) is disjoint from the
closed ball centered at $\mathrm{triPt}(cu/cd, cv/cd)$ of radius $rn/rd$. -/
@[expose]
def disjointTest (cu cv cd rn rd : ℕ) (a b p2 : ℕ) : Bool :=
  let rhs := (rn * p2 + rd) * cd
  2 * (rhs * rhs) < triNormSqTwo (a * cd) (cu * p2) (b * cd) (cv * p2) * (rd * rd)

/-- Recursive $3$-ary cylinder-tree lower counter returning $3^{\text{depth}}$ times a lower
bound on $\mu^*(S_w \cap B)$, with `disjointTest` pruning. -/
@[expose]
def cylLower (cu cv cd rn rd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, a, b, p2 =>
    if insideTest cu cv cd rn rd a b p2 then 3 ^ fuel
    else if disjointTest cu cv cd rn rd a b p2 then 0
    else match fuel with
      | 0 => 0
      | fuel' + 1 =>
          cylLower cu cv cd rn rd fuel' (2 * a) (2 * b) (2 * p2) +
          cylLower cu cv cd rn rd fuel' (2 * a + 1) (2 * b) (2 * p2) +
          cylLower cu cv cd rn rd fuel' (2 * a) (2 * b + 1) (2 * p2)

/-- Recursive $3$-ary cylinder-tree upper counter returning $3^{\text{depth}}$ times an upper
bound on $\mu^*(S_w \cap B)$. -/
@[expose]
def cylUpper (cu cv cd rn rd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, a, b, p2 =>
    if disjointTest cu cv cd rn rd a b p2 then 0
    else if insideTest cu cv cd rn rd a b p2 then 3 ^ fuel
    else match fuel with
      | 0 => 1
      | fuel' + 1 =>
          cylUpper cu cv cd rn rd fuel' (2 * a) (2 * b) (2 * p2) +
          cylUpper cu cv cd rn rd fuel' (2 * a + 1) (2 * b) (2 * p2) +
          cylUpper cu cv cd rn rd fuel' (2 * a) (2 * b + 1) (2 * p2)

lemma cylUpper_zero (cu cv cd rn rd a b p2 : ℕ) :
    cylUpper cu cv cd rn rd 0 a b p2 =
      if disjointTest cu cv cd rn rd a b p2 then 0
      else if insideTest cu cv cd rn rd a b p2 then 1
      else 1 := rfl

lemma cylUpper_succ (cu cv cd rn rd fuel a b p2 : ℕ) :
    cylUpper cu cv cd rn rd (fuel + 1) a b p2 =
      if disjointTest cu cv cd rn rd a b p2 then 0
      else if insideTest cu cv cd rn rd a b p2 then 3 ^ (fuel + 1)
      else
        cylUpper cu cv cd rn rd fuel (2 * a) (2 * b) (2 * p2) +
        cylUpper cu cv cd rn rd fuel (2 * a + 1) (2 * b) (2 * p2) +
        cylUpper cu cv cd rn rd fuel (2 * a) (2 * b + 1) (2 * p2) := rfl

lemma dist_sq_vertex_eq {cu cv cd : ℕ} (hcd : 0 < cd)
    (w : Word (Fin 3)) (da db : ℕ) :
    let u := (((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length
    let v := (((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length
    let q := triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
      (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length)
    2 * dist (triPt u v) (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 =
      (q : ℝ) / (((2 : ℝ) ^ w.length * cd) ^ 2) := by
  intro u v q
  rw [dist_sq_triPt]
  have h2 : (2 : ℝ) ^ w.length ≠ 0 := by positivity
  have hcd0 : (cd : ℝ) ≠ 0 := by positivity
  have hq : (q : ℝ) = ((triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
      (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) : ℤ) : ℝ) := by
    norm_cast
  rw [hq, triNormSqTwo_cast]
  push_cast
  have hdu : u - (cu : ℝ) / cd =
      ((((wordCoord w).1 + da : ℕ) : ℝ) * cd - cu * (2 : ℝ) ^ w.length) /
        ((2 : ℝ) ^ w.length * cd) := by
    dsimp [u]; push_cast; field_simp
  have hdv : v - (cv : ℝ) / cd =
      ((((wordCoord w).2 + db : ℕ) : ℝ) * cd - cv * (2 : ℝ) ^ w.length) /
        ((2 : ℝ) ^ w.length * cd) := by
    dsimp [v]; push_cast; field_simp
  rw [hdu, hdv]
  field_simp
  push_cast
  ring

private lemma subset_closedBall_of_insideTest {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) (w : Word (Fin 3))
    (htest : insideTest cu cv cd rn rd (wordCoord w).1 (wordCoord w).2 (2 ^ w.length) = true) :
    sierpinskiCylinder w ⊆
      Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd) := by
  refine (sierpinskiCylinder_subset_sierpinskiSubtriangle w).trans ?_
  simp only [insideTest, Bool.and_eq_true, decide_eq_true_eq] at htest
  rcases htest with ⟨⟨h00, h10⟩, h01⟩
  have hpt : ∀ (da db : ℕ),
      triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
        (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) * (rd * rd) ≤
          2 * (rn * rn) * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) →
      dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
          ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
        (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ≤ (rn : ℝ) / rd := by
    intro da db hle
    have hleR : (triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
        (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) : ℝ) * (rd : ℝ) ^ 2 ≤
        2 * (rn : ℝ) ^ 2 * ((2 : ℝ) ^ w.length * cd) ^ 2 := by
      have hle' : ((triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
          (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) * (rd * rd) : ℕ) : ℝ) ≤
          ((2 * (rn * rn) * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) : ℕ) : ℝ) := by
        exact_mod_cast hle
      push_cast at hle'
      linarith
    have hsq : dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
        ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
        (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 ≤ ((rn : ℝ) / rd) ^ 2 := by
      have h2eq := dist_sq_vertex_eq hcd (cu := cu) (cv := cv) w da db
      dsimp only at h2eq
      have h2le : 2 * dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
          ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
          (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 ≤ 2 * ((rn : ℝ) / rd) ^ 2 := by
        rw [h2eq, div_le_iff₀ (by positivity)]
        calc (triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
              (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) : ℝ)
            ≤ 2 * (rn : ℝ) ^ 2 * ((2 : ℝ) ^ w.length * cd) ^ 2 / (rd : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]; exact hleR
          _ = 2 * ((rn : ℝ) / rd) ^ 2 * ((2 : ℝ) ^ w.length * cd) ^ 2 := by ring
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  refine sierpinskiSubtriangle_subset_closedBall_of_vertices ?_ ?_ ?_
  · rw [← triPt_zero_zero, wordMap_triPt]; simpa using hpt 0 0 h00
  · rw [← triPt_one_zero, wordMap_triPt]
    simpa [Nat.cast_add, Nat.cast_one] using hpt 1 0 (by simpa [Nat.add_mul] using h10)
  · rw [← triPt_zero_one, wordMap_triPt]
    simpa [Nat.cast_add, Nat.cast_zero] using hpt 0 1 (by simpa [Nat.add_mul] using h01)

lemma disjoint_closedBall_of_disjointTest {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) (w : Word (Fin 3))
    (htest : disjointTest cu cv cd rn rd (wordCoord w).1 (wordCoord w).2 (2 ^ w.length) = true) :
    Disjoint (sierpinskiCylinder w)
      (Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd)) := by
  simp only [disjointTest, decide_eq_true_eq] at htest
  refine sierpinskiCylinder_disjoint_closedBall_of_dist_vertex_gt ?_
  rw [← triPt_zero_zero, wordMap_triPt]
  simp only [add_zero]
  have hltR : 2 * (((rn : ℝ) * (2 : ℝ) ^ w.length + rd) * cd) ^ 2 <
      (triNormSqTwo ((wordCoord w).1 * cd) (cu * 2 ^ w.length)
        ((wordCoord w).2 * cd) (cv * 2 ^ w.length) : ℝ) * (rd : ℝ) ^ 2 := by
    have hlt' : ((2 * (((rn * 2 ^ w.length + rd) * cd) *
        ((rn * 2 ^ w.length + rd) * cd)) : ℕ) : ℝ) <
        ((triNormSqTwo ((wordCoord w).1 * cd) (cu * 2 ^ w.length)
          ((wordCoord w).2 * cd) (cv * 2 ^ w.length) * (rd * rd) : ℕ) : ℝ) := by
      exact_mod_cast htest
    push_cast at hlt'
    linarith
  have hgt_sq : ((rn : ℝ) / rd + (1 / 2 : ℝ) ^ w.length) ^ 2 <
      dist (triPt ((wordCoord w).1 / (2 : ℝ) ^ w.length) ((wordCoord w).2 / (2 : ℝ) ^ w.length))
        (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 := by
    have h00 := dist_sq_vertex_eq (cu := cu) (cv := cv) hcd w 0 0
    simp only [add_zero] at h00
    have h2lt : 2 * ((rn : ℝ) / rd + (1 / 2 : ℝ) ^ w.length) ^ 2 <
        2 * dist (triPt ((wordCoord w).1 / (2 : ℝ) ^ w.length)
            ((wordCoord w).2 / (2 : ℝ) ^ w.length))
          (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 := by
      rw [h00, lt_div_iff₀ (by positivity)]
      calc 2 * ((rn : ℝ) / rd + (1 / 2 : ℝ) ^ w.length) ^ 2 * ((2 : ℝ) ^ w.length * cd) ^ 2
          = 2 * (((rn : ℝ) * (2 : ℝ) ^ w.length + rd) * cd) ^ 2 / (rd : ℝ) ^ 2 := by
            rw [one_div, inv_pow]; field_simp
        _ < (triNormSqTwo ((wordCoord w).1 * cd) (cu * 2 ^ w.length)
              ((wordCoord w).2 * cd) (cv * 2 ^ w.length) : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]; exact hltR
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hgt_sq

private lemma injective_wordMap_sierpinskiSim :
    ∀ w : Word (Fin 3), Function.Injective (wordMap sierpinskiSim w)
  | [] => fun _ _ h ↦ h
  | a :: w => fun _ _ h ↦ injective_wordMap_sierpinskiSim w ((injective_sierpinskiSim a) h)

private lemma sierpinskiMeasure_cylinder_inter_split (w : Word (Fin 3))
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    sierpinskiMeasure (sierpinskiCylinder w ∩ B) =
      sierpinskiMeasure (sierpinskiCylinder (w ++ [0]) ∩ B) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [1]) ∩ B) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [2]) ∩ B) := by
  have hsplit : sierpinskiCylinder w ∩ B =
      (sierpinskiCylinder (w ++ [0]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [1]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [2]) ∩ B) := by
    rw [sierpinskiCylinder_eq_union_children w]
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hm : ∀ i : Fin 3, MeasurableSet (sierpinskiCylinder (w ++ [i]) ∩ B) := fun i ↦
    (isCompact_sierpinskiCylinder _).isClosed.measurableSet.inter hB
  have hsub : ∀ i j : Fin 3, i ≠ j →
      (sierpinskiCylinder (w ++ [i]) ∩ sierpinskiCylinder (w ++ [j])).Subsingleton := by
    intro i j hij
    have hinj := injective_wordMap_sierpinskiSim w
    rw [sierpinskiCylinder_append, sierpinskiCylinder_append, ← Set.image_inter hinj,
      sierpinskiCylinder_inter_eq_singleton hij]
    exact Set.subsingleton_singleton.image _
  have hnull : ∀ i j : Fin 3, i ≠ j →
      sierpinskiMeasure ((sierpinskiCylinder (w ++ [i]) ∩ B) ∩
        (sierpinskiCylinder (w ++ [j]) ∩ B)) = 0 := by
    intro i j hij
    rcases (hsub i j hij).eq_empty_or_singleton with h0 | ⟨p, hp⟩
    · have hemp : (sierpinskiCylinder (w ++ [i]) ∩ B) ∩
          (sierpinskiCylinder (w ++ [j]) ∩ B) = ∅ :=
        Set.eq_empty_of_subset_empty (fun x hx ↦ h0 ▸ ⟨hx.1.1, hx.2.1⟩)
      rw [hemp, measure_empty]
    · have hpt : sierpinskiMeasure {p} = 0 := by
        rw [← Metric.sphere_zero (x := p)]
        exact sierpinskiMeasure_sphere_eq_zero p 0
      exact measure_mono_null (fun x hx ↦ hp ▸ Set.mem_inter hx.1.1 hx.2.1) hpt
  have h01 : sierpinskiMeasure ((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [1]) ∩ B)) =
      sierpinskiMeasure (sierpinskiCylinder (w ++ [0]) ∩ B) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [1]) ∩ B) := by
    have h := measure_union_add_inter (μ := sierpinskiMeasure)
      (sierpinskiCylinder (w ++ [0]) ∩ B) (hm 1)
    rw [hnull 0 1 (by decide), add_zero] at h
    exact h
  have h012 : sierpinskiMeasure (((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [1]) ∩ B)) ∪
      (sierpinskiCylinder (w ++ [2]) ∩ B)) =
      sierpinskiMeasure ((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
        (sierpinskiCylinder (w ++ [1]) ∩ B)) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [2]) ∩ B) := by
    have h := measure_union_add_inter (μ := sierpinskiMeasure)
      ((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
        (sierpinskiCylinder (w ++ [1]) ∩ B)) (hm 2)
    have hinter0 : sierpinskiMeasure (((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
        (sierpinskiCylinder (w ++ [1]) ∩ B)) ∩ (sierpinskiCylinder (w ++ [2]) ∩ B)) = 0 := by
      rw [Set.union_inter_distrib_right]
      exact measure_union_null (hnull 0 2 (by decide)) (hnull 1 2 (by decide))
    rw [hinter0, add_zero] at h
    exact h
  rw [hsplit, h012, h01]

lemma cylLower_le_sierpinskiMeasure {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) :
    ∀ (fuel : ℕ) (w : Word (Fin 3)),
      ENNReal.ofReal ((cylLower cu cv cd rn rd fuel (wordCoord w).1 (wordCoord w).2
          (2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ (w.length + fuel)) ≤
        sierpinskiMeasure (sierpinskiCylinder w ∩
          Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w
    dsimp [cylLower]
    split_ifs with hi hd
    · have hsub := subset_closedBall_of_insideTest hcd hrd w hi
      rw [Set.inter_eq_left.mpr hsub, sierpinskiMeasure_sierpinskiCylinder]
      simp [Nat.cast_one, one_mul]
    · simp
    · simp
  | succ fuel ih =>
    intro w
    dsimp [cylLower]
    split_ifs with hi hd
    · have hsub := subset_closedBall_of_insideTest hcd hrd w hi
      rw [Set.inter_eq_left.mpr hsub, sierpinskiMeasure_sierpinskiCylinder]
      have heq : ((3 : ℝ) ^ (fuel + 1)) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1)) =
          (1 / 3 : ℝ) ^ w.length := by
        rw [one_div, inv_pow, inv_pow]
        field_simp
        rw [← pow_add, add_comm (fuel + 1) w.length]
      rw [Nat.cast_pow, Nat.cast_ofNat, heq]
    · simp
    · rw [sierpinskiMeasure_cylinder_inter_split w Metric.isClosed_closedBall.measurableSet]
      have h0 := ih (w ++ [0])
      have h1 := ih (w ++ [1])
      have h2 := ih (w ++ [2])
      rw [wordCoord_append_zero] at h0
      rw [wordCoord_append_one] at h1
      rw [wordCoord_append_two] at h2
      have hlen0 : (w ++ [0]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hlen1 : (w ++ [1]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hlen2 : (w ++ [2]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hp2 : (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [pow_succ']
      rw [hlen0, List.length_append, List.length_singleton, hp2] at h0
      rw [hlen1, List.length_append, List.length_singleton, hp2] at h1
      rw [hlen2, List.length_append, List.length_singleton, hp2] at h2
      have hsum_nn : ∀ a b c : ℕ,
          ENNReal.ofReal ((((a + b + c : ℕ) : ℝ)) *
            (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) =
            ENNReal.ofReal ((a : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) +
            ENNReal.ofReal ((b : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) +
            ENNReal.ofReal ((c : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) := by
        intro a b c
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; push_cast; ring
      rw [hsum_nn]
      exact add_le_add (add_le_add h0 h1) h2

lemma sierpinskiMeasure_le_cylUpper {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) :
    ∀ (fuel : ℕ) (w : Word (Fin 3)),
      sierpinskiMeasure (sierpinskiCylinder w ∩
          Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd)) ≤
        ENNReal.ofReal ((cylUpper cu cv cd rn rd fuel (wordCoord w).1 (wordCoord w).2
          (2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ (w.length + fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w
    dsimp [cylUpper]
    split_ifs with hd hi
    · have hdisj := disjoint_closedBall_of_disjointTest hcd hrd w hd
      rw [hdisj.inter_eq]; simp
    · calc sierpinskiMeasure (sierpinskiCylinder w ∩ _)
          ≤ sierpinskiMeasure (sierpinskiCylinder w) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := sierpinskiMeasure_sierpinskiCylinder w
        _ = _ := by simp
    · calc sierpinskiMeasure (sierpinskiCylinder w ∩ _)
          ≤ sierpinskiMeasure (sierpinskiCylinder w) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := sierpinskiMeasure_sierpinskiCylinder w
        _ = _ := by simp
  | succ fuel ih =>
    intro w
    dsimp [cylUpper]
    split_ifs with hd hi
    · have hdisj := disjoint_closedBall_of_disjointTest hcd hrd w hd
      rw [hdisj.inter_eq]; simp
    · have heq : ((3 : ℝ) ^ (fuel + 1)) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1)) =
          (1 / 3 : ℝ) ^ w.length := by
        rw [one_div, inv_pow, inv_pow]
        field_simp
        rw [← pow_add, add_comm (fuel + 1) w.length]
      rw [Nat.cast_pow, Nat.cast_ofNat, heq, ← sierpinskiMeasure_sierpinskiCylinder w]
      exact measure_mono Set.inter_subset_left
    · rw [sierpinskiMeasure_cylinder_inter_split w Metric.isClosed_closedBall.measurableSet]
      have h0 := ih (w ++ [0])
      have h1 := ih (w ++ [1])
      have h2 := ih (w ++ [2])
      rw [wordCoord_append_zero] at h0
      rw [wordCoord_append_one] at h1
      rw [wordCoord_append_two] at h2
      have hlen0 : (w ++ [0]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hlen1 : (w ++ [1]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hlen2 : (w ++ [2]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hp2 : (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [pow_succ']
      rw [hlen0, List.length_append, List.length_singleton, hp2] at h0
      rw [hlen1, List.length_append, List.length_singleton, hp2] at h1
      rw [hlen2, List.length_append, List.length_singleton, hp2] at h2
      have hsum_nn : ∀ a b c : ℕ,
          ENNReal.ofReal ((((a + b + c : ℕ) : ℝ)) *
            (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) =
            ENNReal.ofReal ((a : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) +
            ENNReal.ofReal ((b : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) +
            ENNReal.ofReal ((c : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) := by
        intro a b c
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; push_cast; ring
      rw [hsum_nn]
      exact add_le_add (add_le_add h0 h1) h2

end TriangularLatticeAndTrees

section SixFoldBarycentricSymmetry

private lemma sierpinskiMeasure_reflect_cylinder_inter_ball (i : Fin 3)
    (w : Word (Fin 3)) (r : ℝ) :
    sierpinskiMeasure (sierpinskiCylinder w ∩ Metric.closedBall sierpinskiBarycenter r) =
      sierpinskiMeasure ((sierpinskiReflect i '' sierpinskiCylinder w) ∩
        Metric.closedBall sierpinskiBarycenter r) := by
  have hball : sierpinskiReflect i '' Metric.closedBall sierpinskiBarycenter r =
      Metric.closedBall sierpinskiBarycenter r := by
    rw [image_sierpinskiReflect_closedBall, sierpinskiReflect_sierpinskiBarycenter]
  have him : sierpinskiReflect i ''
      (sierpinskiCylinder w ∩ Metric.closedBall sierpinskiBarycenter r) =
      (sierpinskiReflect i '' sierpinskiCylinder w) ∩
        Metric.closedBall sierpinskiBarycenter r := by
    rw [Set.image_inter (bijective_sierpinskiReflect i).1, hball]
  have hAS : sierpinskiReflect i ''
      ((sierpinskiCylinder w ∩ Metric.closedBall sierpinskiBarycenter r) ∩ sierpinskiGasket) =
      (sierpinskiReflect i '' (sierpinskiCylinder w ∩ Metric.closedBall sierpinskiBarycenter r)) ∩
        sierpinskiGasket := by
    rw [Set.image_inter (bijective_sierpinskiReflect i).1,
      image_sierpinskiReflect_sierpinskiGasket]
  have hsc := sierpinskiMeasure_image_of_inter_eq (by norm_num : (0 : ℝ) < 1)
    (fun u v ↦ by rw [one_mul]; exact dist_sierpinskiReflect i u v) hAS
  rw [him] at hsc
  simpa using hsc.symm

lemma sierpinskiCylinder_two_two_disjoint_barycenter_ball {r : ℝ}
    (hr : r < 5 * Real.sqrt 3 / 24) :
    Disjoint (sierpinskiCylinder [2, 2]) (Metric.closedBall sierpinskiBarycenter r) := by
  rw [Set.disjoint_left]
  intro y hy hyB
  rw [Metric.mem_closedBall] at hyB
  rcases hy with ⟨z, hzS, rfl⟩
  have hzT : z ∈ sierpinskiTriangle := sierpinskiGasket_subset_sierpinskiTriangle hzS
  have hz1 : 0 ≤ z 1 := (mem_sierpinskiTriangle_iff.mp hzT).1
  have hy1 : 3 * Real.sqrt 3 / 8 ≤
      (wordMap sierpinskiSim [2, 2] z) 1 := by
    simp only [wordMap_cons, wordMap_nil, Function.comp_apply, id_eq,
      sierpinskiSim_apply_coord, sierpinskiShift_two, euclideanVec2_apply_one]
    linarith
  have hd1 : |((wordMap sierpinskiSim [2, 2] z) 1 - sierpinskiBarycenter 1)| ≤
      dist (wordMap sierpinskiSim [2, 2] z) sierpinskiBarycenter := by
    have hsq : dist (wordMap sierpinskiSim [2, 2] z) sierpinskiBarycenter ^ 2 =
        ((wordMap sierpinskiSim [2, 2] z) 0 - sierpinskiBarycenter 0) ^ 2 +
        ((wordMap sierpinskiSim [2, 2] z) 1 - sierpinskiBarycenter 1) ^ 2 := by
      rw [← dist_sq_euclideanVec2, euclideanVec2_eta, euclideanVec2_eta]
    calc |((wordMap sierpinskiSim [2, 2] z) 1 - sierpinskiBarycenter 1)|
        ≤ Real.sqrt (((wordMap sierpinskiSim [2, 2] z) 0 - sierpinskiBarycenter 0) ^ 2 +
            ((wordMap sierpinskiSim [2, 2] z) 1 - sierpinskiBarycenter 1) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((wordMap sierpinskiSim [2, 2] z) 0 -
            sierpinskiBarycenter 0)])
      _ = dist (wordMap sierpinskiSim [2, 2] z) sierpinskiBarycenter := by
          rw [← hsq, Real.sqrt_sq dist_nonneg]
  have hxb : sierpinskiBarycenter 1 = Real.sqrt 3 / 6 := rfl
  rw [hxb] at hd1
  linarith [le_abs_self ((wordMap sierpinskiSim [2, 2] z) 1 - Real.sqrt 3 / 6)]

private lemma image_sierpinskiReflect_zero_two :
    sierpinskiReflect 0 '' sierpinskiCylinder [2] = sierpinskiCylinder [1] := by
  have hcomm : ∀ x, sierpinskiReflect 0 (sierpinskiSim 2 x) =
      sierpinskiSim 1 (sierpinskiReflect 0 x) := by
    intro x
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    conv_lhs => rw [← euclideanVec2_eta (sierpinskiReflect 0 (sierpinskiSim 2 x))]
    conv_rhs => rw [← euclideanVec2_eta (sierpinskiSim 1 (sierpinskiReflect 0 x))]
    rw [euclideanVec2_eq_iff]
    simp only [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord, sierpinskiShift_one,
      sierpinskiShift_two, euclideanVec2_apply_zero, euclideanVec2_apply_one]
    constructor
    · calc 1 / 2 * (1 / 2 * x 0 + 1 / 4) + Real.sqrt 3 / 2 * (1 / 2 * x 1 + Real.sqrt 3 / 4)
          = 1 / 2 * (1 / 2 * x 0 + Real.sqrt 3 / 2 * x 1) + 1 / 8 +
            Real.sqrt 3 ^ 2 / 8 := by ring
        _ = 1 / 2 * (1 / 2 * x 0 + Real.sqrt 3 / 2 * x 1) + 1 / 2 := by rw [hsq]; ring
    · ring
  ext y; constructor
  · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
    change sierpinskiReflect 0 (sierpinskiSim 2 x) ∈ _
    rw [hcomm]
    refine ⟨sierpinskiReflect 0 x, ?_, rfl⟩
    rw [← image_sierpinskiReflect_sierpinskiGasket 0]
    exact ⟨x, hxS, rfl⟩
  · rintro ⟨x, hxS, rfl⟩
    have hx' : sierpinskiReflect 0 x ∈ sierpinskiGasket := by
      rw [← image_sierpinskiReflect_sierpinskiGasket 0]
      exact ⟨x, hxS, rfl⟩
    refine ⟨sierpinskiSim 2 (sierpinskiReflect 0 x), ⟨_, hx', rfl⟩, ?_⟩
    rw [hcomm, involutive_sierpinskiReflect 0]; rfl

private lemma image_sierpinskiReflect_two_two_zero :
    sierpinskiReflect 2 '' sierpinskiCylinder [2, 0] = sierpinskiCylinder [2, 1] := by
  have hcomm0 : ∀ x, sierpinskiReflect 2 (sierpinskiSim 0 x) =
      sierpinskiSim 1 (sierpinskiReflect 2 x) := by
    intro x
    conv_lhs => rw [← euclideanVec2_eta (sierpinskiReflect 2 (sierpinskiSim 0 x))]
    conv_rhs => rw [← euclideanVec2_eta (sierpinskiSim 1 (sierpinskiReflect 2 x))]
    rw [euclideanVec2_eq_iff]
    simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord]
    ring
  have hcomm2 : ∀ x, sierpinskiReflect 2 (sierpinskiSim 2 x) =
      sierpinskiSim 2 (sierpinskiReflect 2 x) := by
    intro x
    conv_lhs => rw [← euclideanVec2_eta (sierpinskiReflect 2 (sierpinskiSim 2 x))]
    conv_rhs => rw [← euclideanVec2_eta (sierpinskiSim 2 (sierpinskiReflect 2 x))]
    rw [euclideanVec2_eq_iff]
    simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord]
    ring
  ext y; constructor
  · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
    change sierpinskiReflect 2 (sierpinskiSim 2 (sierpinskiSim 0 x)) ∈ _
    rw [hcomm2, hcomm0]
    refine ⟨sierpinskiReflect 2 x, ?_, rfl⟩
    rw [← image_sierpinskiReflect_sierpinskiGasket 2]
    exact ⟨x, hxS, rfl⟩
  · rintro ⟨x, hxS, rfl⟩
    have hx' : sierpinskiReflect 2 x ∈ sierpinskiGasket := by
      rw [← image_sierpinskiReflect_sierpinskiGasket 2]
      exact ⟨x, hxS, rfl⟩
    refine ⟨wordMap sierpinskiSim [2, 0] (sierpinskiReflect 2 x), ⟨_, hx', rfl⟩, ?_⟩
    change sierpinskiReflect 2 (sierpinskiSim 2 (sierpinskiSim 0 (sierpinskiReflect 2 x))) = _
    rw [hcomm2, hcomm0, involutive_sierpinskiReflect 2]; rfl

/-- Six-fold symmetry of $\mu^*(B(x_b, r))$ for radii $r < 5\sqrt{3}/24$:
$\mu^*(B(x_b, r)) = 6\,\mu^*(S_{20} \cap B(x_b, r))$. -/
theorem sierpinskiMeasure_closedBall_barycenter_eq_six_mul {r : ℝ}
    (hr : r < 5 * Real.sqrt 3 / 24) :
    sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter r) =
      6 * sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
        Metric.closedBall sierpinskiBarycenter r) := by
  let B := Metric.closedBall sierpinskiBarycenter r
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hS : sierpinskiMeasure B = sierpinskiMeasure (sierpinskiGasket ∩ B) := by
    have hnull : sierpinskiMeasure (B \ sierpinskiGasket) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) sierpinskiMeasure_sierpinskiGasket_compl
    have hdiff := measure_inter_add_sdiff B isClosed_sierpinskiGasket.measurableSet
      (μ := sierpinskiMeasure)
    rw [hnull, add_zero, Set.inter_comm] at hdiff
    exact hdiff.symm
  have h012 := sierpinskiMeasure_cylinder_inter_split [] hB
  simp only [sierpinskiCylinder_nil, List.nil_append] at h012
  have h_s0 : sierpinskiMeasure (sierpinskiCylinder [0] ∩ B) =
      sierpinskiMeasure (sierpinskiCylinder [2] ∩ B) := by
    rw [sierpinskiMeasure_reflect_cylinder_inter_ball 1 [2] r, image_sierpinskiReflect_one_two]
  have h_s1 : sierpinskiMeasure (sierpinskiCylinder [1] ∩ B) =
      sierpinskiMeasure (sierpinskiCylinder [2] ∩ B) := by
    rw [sierpinskiMeasure_reflect_cylinder_inter_ball 0 [2] r, image_sierpinskiReflect_zero_two]
  have h2_split := sierpinskiMeasure_cylinder_inter_split [2] hB
  simp only [List.cons_append, List.nil_append] at h2_split
  have h_21 : sierpinskiMeasure (sierpinskiCylinder [2, 1] ∩ B) =
      sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩ B) := by
    rw [sierpinskiMeasure_reflect_cylinder_inter_ball 2 [2, 0] r,
      image_sierpinskiReflect_two_two_zero]
  have h_22 : sierpinskiMeasure (sierpinskiCylinder [2, 2] ∩ B) = 0 := by
    rw [(sierpinskiCylinder_two_two_disjoint_barycenter_ball hr).inter_eq, measure_empty]
  rw [hS, h012, h_s0, h_s1, h2_split, h_21, h_22, add_zero]
  ring

end SixFoldBarycentricSymmetry

section CertifiedNumericalBounds

/-- Lower and upper bounds on the similarity dimension $s = \log 3 / \log 2$:
$84 / 53 < s < 233 / 147$. -/
theorem sierpinskiDim_rational_bounds :
    (84 / 53 : ℝ) < sierpinskiDim ∧ sierpinskiDim < (233 / 147 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
  have hhi : (3 : ℝ) ^ (147 : ℕ) < (2 : ℝ) ^ (233 : ℕ) := by norm_num
  constructor
  · rw [sierpinskiDim_def, lt_div_iff₀ hlog2]
    have hlog := Real.log_lt_log (by positivity) hlo
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  · rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
    have hlog := Real.log_lt_log (by positivity) hhi
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith

lemma sqrt3_bounds :
    (17320508 / 10000000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (17320509 / 10000000 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by positivity)).mpr (by norm_num)

private lemma cylLower_xb_val :
    cylLower 1 1 3 777 2500 12 0 2 4 = 435397 := by rfl

private lemma cylUpper_xb_val :
    cylUpper 1 1 3 777 2500 12 0 2 4 = 435597 := by rfl

private lemma cylLower_x14_val :
    cylLower 2 1 8 145957 1000000 14 0 0 1 = 675844 := by rfl

/-- Certified bounds on $\mu^*(B(x_b, 0.3108))$ (Example 16):
$0.546184 \le \mu^*(B(x_b, 0.3108)) \le 0.546436$. -/
theorem sierpinskiMeasure_closedBall_barycenter_03108_bounds :
    (546184 / 1000000 : ℝ) ≤
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal ∧
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal ≤
        (546436 / 1000000 : ℝ) := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hr : (3108 / 10000 : ℝ) < 5 * Real.sqrt 3 / 24 := by linarith
  have hsym := sierpinskiMeasure_closedBall_barycenter_eq_six_mul hr
  have hxb : sierpinskiBarycenter = triPt (((1 : ℕ) : ℝ) / (3 : ℕ)) (((1 : ℕ) : ℝ) / (3 : ℕ)) := by
    simpa using sierpinskiBarycenter_eq_triPt
  have hr_eq : (3108 / 10000 : ℝ) = ((777 : ℕ) : ℝ) / (2500 : ℕ) := by norm_num
  have hlo := cylLower_le_sierpinskiMeasure (cu := 1) (cv := 1) (cd := 3) (rn := 777) (rd := 2500)
    (by decide) (by decide) 12 [2, 0]
  have hhi := sierpinskiMeasure_le_cylUpper (cu := 1) (cv := 1) (cd := 3) (rn := 777) (rd := 2500)
    (by decide) (by decide) 12 [2, 0]
  have hcoord : wordCoord [2, 0] = (0, 2) := rfl
  have hlen : ([2, 0] : Word (Fin 3)).length = 2 := rfl
  rw [hcoord, hlen] at hlo hhi
  change ENNReal.ofReal ((cylLower 1 1 3 777 2500 12 0 2 4 : ℝ) * (1 / 3 : ℝ) ^ 14) ≤ _ at hlo
  change _ ≤ ENNReal.ofReal ((cylUpper 1 1 3 777 2500 12 0 2 4 : ℝ) * (1 / 3 : ℝ) ^ 14) at hhi
  rw [cylLower_xb_val, ← hxb, ← hr_eq] at hlo
  rw [cylUpper_xb_val, ← hxb, ← hr_eq] at hhi
  have hne_top : sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
      Metric.closedBall sierpinskiBarycenter (3108 / 10000)) ≠ ⊤ := measure_ne_top _ _
  have h6_toReal :
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal =
      6 * (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
        Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal := by
    rw [hsym, ENNReal.toReal_mul]; norm_num
  have hloR : (435397 : ℝ) * (1 / 3 : ℝ) ^ 14 ≤
      (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
        Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal := by
    have := ENNReal.toReal_mono hne_top hlo
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hhiR : (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
      Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal ≤
      (435597 : ℝ) * (1 / 3 : ℝ) ^ 14 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  rw [h6_toReal]
  constructor
  · linarith [show (546184 / 1000000 : ℝ) ≤ 6 * ((435397 : ℝ) * (1 / 3 : ℝ) ^ 14) by norm_num]
  · linarith [show 6 * ((435597 : ℝ) * (1 / 3 : ℝ) ^ 14) ≤ (546436 / 1000000 : ℝ) by norm_num]

/-- Lower bound on the continuous barycentric spherical maximum density (Section 3):
$1.160235 \le C_{\mathrm{sph}}(x_b)$. -/
theorem barycentricSphericalMaxDensity_ge :
    (1160235 / 1000000 : ℝ) ≤ barycentricSphericalMaxDensity := by
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hd_mem : (3108 / 10000 : ℝ) ∈ Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3) := by
    constructor <;> linarith
  have hd_pos : (0 : ℝ) < 3108 / 10000 := by norm_num
  have h2d_lt : (2 * (3108 / 10000 : ℝ)) < 1 := by norm_num
  have h2d_pos : (0 : ℝ) < 2 * (3108 / 10000 : ℝ) := by norm_num
  have hs_lo : (84 / 53 : ℝ) < sierpinskiDim := sierpinskiDim_rational_bounds.1
  have hrpow_le : (2 * (3108 / 10000 : ℝ)) ^ sierpinskiDim ≤
      (2 * (3108 / 10000 : ℝ)) ^ (84 / 53 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h2d_pos h2d_lt.le hs_lo.le
  have hrpow_rat : (2 * (3108 / 10000 : ℝ)) ^ (84 / 53 : ℝ) ≤
      ((1000000 / 1160235 : ℝ) * (546184 / 1000000 : ℝ)) := by
    have hpow : (2 * (3108 / 10000 : ℝ)) ^ (84 : ℕ) ≤
        ((1000000 / 1160235 : ℝ) * (546184 / 1000000 : ℝ)) ^ (53 : ℕ) := by norm_num
    have hpow' : ((2 * (3108 / 10000 : ℝ)) ^ (84 : ℝ)) ^ (1 / 53 : ℝ) ≤
        (((1000000 / 1160235 : ℝ) * (546184 / 1000000 : ℝ)) ^ (53 : ℝ)) ^ (1 / 53 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa using hpow) (by positivity)
    have hl : ((2 * (3108 / 10000 : ℝ)) ^ (84 : ℝ)) ^ (1 / 53 : ℝ) =
        (2 * (3108 / 10000 : ℝ)) ^ (84 / 53 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hr : (((1000000 / 1160235 : ℝ) * (546184 / 1000000 : ℝ)) ^ (53 : ℝ)) ^ (1 / 53 : ℝ) =
        (1000000 / 1160235 : ℝ) * (546184 / 1000000 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hμ_lo : (546184 / 1000000 : ℝ) ≤
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal :=
    sierpinskiMeasure_closedBall_barycenter_03108_bounds.1
  have hdens_ge : (1160235 / 1000000 : ℝ) ≤
      (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter
        (3108 / 10000)).toReal := by
    rw [closedBallDensity_def, ENNReal.toReal_div,
      ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos h2d_pos _)]
    calc (1160235 / 1000000 : ℝ) * (2 * (3108 / 10000 : ℝ)) ^ sierpinskiDim
        ≤ (1160235 / 1000000 : ℝ) *
            ((1000000 / 1160235 : ℝ) * (546184 / 1000000 : ℝ)) := by
          gcongr; exact hrpow_le.trans hrpow_rat
      _ = 546184 / 1000000 := by norm_num
      _ ≤ (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal :=
          hμ_lo
  obtain ⟨D, _, hD_max, hCsph_eq⟩ := exists_isMaxOn_barycentricSphericalMaxDensity
  rw [hCsph_eq]
  exact hdens_ge.trans (hD_max hd_mem)

/-- Inverse barycentric spherical density bound (Eq. (34)):
$(C_{\mathrm{sph}}(x_b))^{-1} \le 0.8619$. -/
theorem inv_barycentricSphericalMaxDensity_le :
    barycentricSphericalMaxDensity⁻¹ ≤ (8619 / 10000 : ℝ) := by
  have hge := barycentricSphericalMaxDensity_ge
  have hinv : barycentricSphericalMaxDensity⁻¹ ≤ (1160235 / 1000000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hge
  linarith [show (1160235 / 1000000 : ℝ)⁻¹ ≤ 8619 / 10000 by norm_num]

/-- Eq. (34) and Abstract numeric upper bound on the spherical Hausdorff measure of the
Sierpinski gasket: $\mathcal{H}_{\mathrm{sph}}^s(S) \le 0.8619$. -/
theorem sphericalHausdorffMeasure_sierpinskiGasket_le_08619 :
    sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket ≤
      ENNReal.ofReal (8619 / 10000) :=
  sphericalHausdorffMeasure_sierpinskiGasket_le_inv_barycentric.trans
    (ENNReal.ofReal_le_ofReal inv_barycentricSphericalMaxDensity_le)

lemma sierpinskiDim_tight_bounds :
    (19 / 12 : ℝ) < sierpinskiDim ∧ sierpinskiDim < (65 / 41 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have hhi : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) := by norm_num
  constructor
  · rw [sierpinskiDim_def, lt_div_iff₀ hlog2]
    have hlog := Real.log_lt_log (by positivity) hlo
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  · rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
    have hlog := Real.log_lt_log (by positivity) hhi
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith

/-- Verified natural-number interval checker certifying that the closed-ball `s`-density at the
barycenter on `[loN / 100000, hiN / 100000]` is at most `1161408 / 1000000`. -/
@[expose]
def baryCheckInterval (loN hiN fuel : ℕ) : Bool :=
  loN < hiN && 2 ≤ fuel &&
  let D := 100000
  let cnt := if hiN ≤ 36084 then 6 * cylUpper 1 1 3 hiN D (fuel - 2) 0 2 4
    else cylUpper 1 1 3 hiN D fuel 0 0 1
  if 2 * loN < D then
    (cnt * 1000000) ^ 41 * D ^ 65 ≤ (1161408 * 3 ^ fuel) ^ 41 * (2 * loN) ^ 65
  else
    (cnt * 1000000) ^ 12 * D ^ 19 ≤ (1161408 * 3 ^ fuel) ^ 12 * (2 * loN) ^ 19

private def baryCert1 : List (ℕ × ℕ) :=
  [ (19845, 8), (22551, 8), (25258, 8), (27964, 14), (28640, 8), (29317, 10), (29655, 10),
    (29994, 12), (30163, 10), (30332, 12), (30501, 14), (30586, 12), (30671, 12), (30755, 13),
    (30797, 12) ]

private def baryCert2 : List (ℕ × ℕ) :=
  [ (30840, 13), (30882, 14), (30903, 12), (30924, 13), (30945, 13), (30966, 13), (30987, 14),
    (30998, 13), (31009, 14), (31019, 14), (31024, 14), (31030, 14), (31035, 14), (31040, 14),
    (31045, 14) ]

private def baryCert3 : List (ℕ × ℕ) :=
  [ (31048, 14), (31051, 14), (31053, 14), (31056, 14), (31058, 14), (31061, 14), (31063, 14),
    (31066, 14), (31069, 14), (31072, 14), (31074, 14), (31077, 14), (31079, 14), (31082, 14),
    (31084, 14) ]

private def baryCert4 : List (ℕ × ℕ) :=
  [ (31087, 14), (31090, 14), (31093, 14), (31095, 14), (31098, 14), (31103, 14), (31108, 14),
    (31114, 14), (31119, 14), (31124, 14), (31129, 14), (31135, 14), (31140, 14), (31145, 14),
    (31150, 14) ]

private def baryCert5 : List (ℕ × ℕ) :=
  [ (31156, 14), (31161, 14), (31167, 14), (31178, 14), (31188, 14), (31199, 14), (31209, 13),
    (31220, 13), (31241, 14), (31262, 13), (31304, 13), (31347, 12), (31431, 14), (31516, 13),
    (31600, 12) ]

private def baryCert6 : List (ℕ × ℕ) :=
  [ (31685, 12), (31769, 12), (31854, 12), (32024, 12), (32193, 10), (32362, 10), (32531, 10),
    (32700, 10), (33038, 12), (33377, 12), (33715, 10), (34053, 10), (34730, 12), (36084, 12),
    (36760, 10) ]

private def baryCert7 : List (ℕ × ℕ) :=
  [ (37437, 10), (38113, 12), (38790, 10), (39466, 10), (40143, 8), (41497, 8), (44203, 10),
    (46910, 6), (57736, 6) ]

private def baryCheckRange (cur target : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (target ≤ cur)
  | (hiN, fuel) :: rest =>
    if baryCheckInterval cur hiN fuel then baryCheckRange hiN target rest else false

private lemma baryCert1_valid : baryCheckRange 14433 30797 baryCert1 = true := by
  dsimp only [baryCheckRange, baryCert1]; rfl
private lemma baryCert2_valid : baryCheckRange 30797 31045 baryCert2 = true := by
  dsimp only [baryCheckRange, baryCert2]; rfl
private lemma baryCert3_valid : baryCheckRange 31045 31084 baryCert3 = true := by
  dsimp only [baryCheckRange, baryCert3]; rfl
private lemma baryCert4_valid : baryCheckRange 31084 31150 baryCert4 = true := by
  dsimp only [baryCheckRange, baryCert4]; rfl
private lemma baryCert5_valid : baryCheckRange 31150 31600 baryCert5 = true := by
  dsimp only [baryCheckRange, baryCert5]; rfl
private lemma baryCert6_valid : baryCheckRange 31600 36760 baryCert6 = true := by
  dsimp only [baryCheckRange, baryCert6]; rfl
private lemma baryCert7_valid : baryCheckRange 36760 57736 baryCert7 = true := by
  dsimp only [baryCheckRange, baryCert7]; rfl

private lemma baryCheckInterval_sound {loN hiN fuel : ℕ} (hlo_pos : 0 < loN)
    (hchk : baryCheckInterval loN hiN fuel = true) {d : ℝ}
    (hd_lo : (loN : ℝ) / 100000 ≤ d) (hd_hi : d ≤ (hiN : ℝ) / 100000) :
    (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal ≤
      (1161408 / 1000000 : ℝ) := by
  dsimp [baryCheckInterval] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hfuel⟩, h_ineq⟩
  have hxb : sierpinskiBarycenter = triPt (((1 : ℕ) : ℝ) / (3 : ℕ)) (((1 : ℕ) : ℝ) / (3 : ℕ)) := by
    simpa using sierpinskiBarycenter_eq_triPt
  let cnt : ℕ := if hiN ≤ 36084 then 6 * cylUpper 1 1 3 hiN 100000 (fuel - 2) 0 2 4
    else cylUpper 1 1 3 hiN 100000 fuel 0 0 1
  have hμ_ub :
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter d)).toReal ≤
        (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel := by
    have hmono : sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter d) ≤
        sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) :=
      measure_mono (Metric.closedBall_subset_closedBall hd_hi)
    have hmonoR : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter d)).toReal ≤
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmono
    refine hmonoR.trans ?_
    by_cases h36 : hiN ≤ 36084
    · have h36R : (hiN : ℝ) / 100000 < 5 * Real.sqrt 3 / 24 := by
        have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
        have hle : (hiN : ℝ) ≤ 36084 := by exact_mod_cast h36
        linarith
      have hsym := sierpinskiMeasure_closedBall_barycenter_eq_six_mul h36R
      have hhi := sierpinskiMeasure_le_cylUpper (cu := 1) (cv := 1) (cd := 3)
        (rn := hiN) (rd := 100000) (by decide) (by decide) (fuel - 2) [2, 0]
      have hcoord : wordCoord [2, 0] = (0, 2) := rfl
      have hlen : ([2, 0] : Word (Fin 3)).length = 2 := rfl
      have hflen : 2 + (fuel - 2) = fuel := by omega
      rw [hcoord, hlen, hflen, ← hxb] at hhi
      have hhiR : (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
          Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000))).toReal ≤
          (cylUpper 1 1 3 hiN 100000 (fuel - 2) 0 2 4 : ℝ) * (1 / 3 : ℝ) ^ fuel := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have h6_toReal :
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000))).toReal =
          6 * (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
            Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000))).toReal := by
        rw [hsym, ENNReal.toReal_mul]; norm_num
      rw [h6_toReal]
      dsimp [cnt]
      simp only [h36, ↓reduceIte]
      push_cast
      linarith
    · have hS_sub : Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000) ⊆
          (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) ∪
            sierpinskiGasketᶜ := by
        intro y hy
        by_cases hyS : y ∈ sierpinskiGasket
        · exact Or.inl ⟨hyS, hy⟩
        · exact Or.inr hyS
      have hμ_le_S : sierpinskiMeasure
          (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) ≤
          sierpinskiMeasure (sierpinskiGasket ∩
            Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) := by
        calc sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000))
            ≤ sierpinskiMeasure ((sierpinskiGasket ∩
                Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) ∪
                sierpinskiGasketᶜ) := measure_mono hS_sub
          _ ≤ sierpinskiMeasure (sierpinskiGasket ∩
                Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) +
                sierpinskiMeasure sierpinskiGasketᶜ := measure_union_le _ _
          _ = sierpinskiMeasure (sierpinskiGasket ∩
                Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) := by
              rw [sierpinskiMeasure_sierpinskiGasket_compl, add_zero]
      have hhi := sierpinskiMeasure_le_cylUpper (cu := 1) (cv := 1) (cd := 3)
        (rn := hiN) (rd := 100000) (by decide) (by decide) fuel []
      simp only [wordCoord, List.length_nil, pow_zero, zero_add, sierpinskiCylinder_nil] at hhi
      rw [← hxb] at hhi
      have hle_ofReal := hμ_le_S.trans hhi
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal
      rw [ENNReal.toReal_ofReal (by positivity)] at this
      dsimp [cnt]
      simp only [h36, ↓reduceIte]
      exact this
  have hlo_R : (0 : ℝ) < (loN : ℝ) / 100000 := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le hlo_R hd_lo
  have h2d_pos : 0 < 2 * d := by positivity
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / 100000) := by positivity
  have h2d_pow : (2 * ((loN : ℝ) / 100000)) ^ sierpinskiDim ≤ (2 * d) ^ sierpinskiDim :=
    Real.rpow_le_rpow h2lo_pos.le (by linarith) sierpinskiDim_pos.le
  have hdens_eq :
      (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal =
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter d)).toReal /
          (2 * d) ^ sierpinskiDim := by
    rw [closedBallDensity_def, ENNReal.toReal_div,
      ENNReal.ofReal_rpow_of_pos h2d_pos, ENNReal.toReal_ofReal (by positivity)]
  rw [hdens_eq, div_le_iff₀ (Real.rpow_pos_of_pos h2d_pos _)]
  refine hμ_ub.trans ?_
  by_cases h2lo : 2 * loN < 100000
  · simp only [h2lo, ↓reduceIte, decide_eq_true_eq] at h_ineq
    have h_ineqR : ((cnt * 1000000 : ℝ)) ^ 41 * (100000 : ℝ) ^ 65 ≤
        ((1161408 * (3 : ℝ) ^ fuel)) ^ 41 * ((2 * (loN : ℝ)) ^ 65) := by
      exact_mod_cast h_ineq
    have hpow41 : ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) ^ (41 : ℕ) ≤
        ((1161408 / 1000000 : ℝ) * (2 * ((loN : ℝ) / 100000)) ^ (65 / 41 : ℝ)) ^ (41 : ℕ) := by
      have h65 : (((2 * ((loN : ℝ) / 100000)) ^ (65 / 41 : ℝ)) ^ (41 : ℕ)) =
          (2 * ((loN : ℝ) / 100000)) ^ (65 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2lo_pos.le,
          show (65 / 41 : ℝ) * (41 : ℕ) = (65 : ℕ) by norm_num, Real.rpow_natCast]
      have h1 : (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel = (cnt : ℝ) / (3 : ℝ) ^ fuel := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      rw [h1, div_pow, mul_pow, div_pow, h65]
      have hden1 : (0 : ℝ) < ((3 : ℝ) ^ fuel) ^ 41 := by positivity
      have hden2 : (0 : ℝ) < (1000000 : ℝ) ^ 41 := by positivity
      have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 65 := by positivity
      have h2eq : (2 * ((loN : ℝ) / 100000)) ^ 65 = (2 * (loN : ℝ)) ^ 65 / (100000 : ℝ) ^ 65 := by
        rw [← mul_div_assoc, div_pow]
      rw [h2eq, div_mul_div_comm, div_le_div_iff₀ hden1 (mul_pos hden2 hden3)]
      calc (cnt : ℝ) ^ 41 * ((1000000 : ℝ) ^ 41 * (100000 : ℝ) ^ 65)
          = (cnt * 1000000 : ℝ) ^ 41 * (100000 : ℝ) ^ 65 := by ring
        _ ≤ (1161408 * (3 : ℝ) ^ fuel) ^ 41 * (2 * (loN : ℝ)) ^ 65 := h_ineqR
        _ = (1161408 : ℝ) ^ 41 * (2 * (loN : ℝ)) ^ 65 * ((3 : ℝ) ^ fuel) ^ 41 := by ring
    have hr41 : (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel ≤
        (1161408 / 1000000 : ℝ) * (2 * ((loN : ℝ) / 100000)) ^ (65 / 41 : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow41
    have h2lo_lt : 2 * ((loN : ℝ) / 100000) < 1 := by
      have : (2 * loN : ℝ) < 100000 := by exact_mod_cast h2lo
      linarith
    have hrpow_le : (2 * ((loN : ℝ) / 100000)) ^ (65 / 41 : ℝ) ≤
        (2 * ((loN : ℝ) / 100000)) ^ sierpinskiDim :=
      Real.rpow_le_rpow_of_exponent_ge h2lo_pos h2lo_lt.le sierpinskiDim_tight_bounds.2.le
    calc (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel
        ≤ (1161408 / 1000000 : ℝ) * (2 * ((loN : ℝ) / 100000)) ^ (65 / 41 : ℝ) := hr41
      _ ≤ (1161408 / 1000000 : ℝ) * (2 * d) ^ sierpinskiDim := by
          gcongr; exact hrpow_le.trans h2d_pow
  · simp only [h2lo, ↓reduceIte, decide_eq_true_eq] at h_ineq
    have h_ineqR : ((cnt * 1000000 : ℝ)) ^ 12 * (100000 : ℝ) ^ 19 ≤
        ((1161408 * (3 : ℝ) ^ fuel)) ^ 12 * ((2 * (loN : ℝ)) ^ 19) := by
      exact_mod_cast h_ineq
    have hpow12 : ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) ^ (12 : ℕ) ≤
        ((1161408 / 1000000 : ℝ) * (2 * ((loN : ℝ) / 100000)) ^ (19 / 12 : ℝ)) ^ (12 : ℕ) := by
      have h19 : (((2 * ((loN : ℝ) / 100000)) ^ (19 / 12 : ℝ)) ^ (12 : ℕ)) =
          (2 * ((loN : ℝ) / 100000)) ^ (19 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2lo_pos.le,
          show (19 / 12 : ℝ) * (12 : ℕ) = (19 : ℕ) by norm_num, Real.rpow_natCast]
      have h1 : (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel = (cnt : ℝ) / (3 : ℝ) ^ fuel := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      rw [h1, div_pow, mul_pow, div_pow, h19]
      have hden1 : (0 : ℝ) < ((3 : ℝ) ^ fuel) ^ 12 := by positivity
      have hden2 : (0 : ℝ) < (1000000 : ℝ) ^ 12 := by positivity
      have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 19 := by positivity
      have h2eq : (2 * ((loN : ℝ) / 100000)) ^ 19 = (2 * (loN : ℝ)) ^ 19 / (100000 : ℝ) ^ 19 := by
        rw [← mul_div_assoc, div_pow]
      rw [h2eq, div_mul_div_comm, div_le_div_iff₀ hden1 (mul_pos hden2 hden3)]
      calc (cnt : ℝ) ^ 12 * ((1000000 : ℝ) ^ 12 * (100000 : ℝ) ^ 19)
          = (cnt * 1000000 : ℝ) ^ 12 * (100000 : ℝ) ^ 19 := by ring
        _ ≤ (1161408 * (3 : ℝ) ^ fuel) ^ 12 * (2 * (loN : ℝ)) ^ 19 := h_ineqR
        _ = (1161408 : ℝ) ^ 12 * (2 * (loN : ℝ)) ^ 19 * ((3 : ℝ) ^ fuel) ^ 12 := by ring
    have hr12 : (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel ≤
        (1161408 / 1000000 : ℝ) * (2 * ((loN : ℝ) / 100000)) ^ (19 / 12 : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow12
    have h2lo_ge : 1 ≤ 2 * ((loN : ℝ) / 100000) := by
      have : (100000 : ℝ) ≤ 2 * loN := by exact_mod_cast Nat.le_of_not_lt h2lo
      linarith
    have hrpow_le : (2 * ((loN : ℝ) / 100000)) ^ (19 / 12 : ℝ) ≤
        (2 * ((loN : ℝ) / 100000)) ^ sierpinskiDim :=
      Real.rpow_le_rpow_of_exponent_le h2lo_ge sierpinskiDim_tight_bounds.1.le
    calc (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel
        ≤ (1161408 / 1000000 : ℝ) * (2 * ((loN : ℝ) / 100000)) ^ (19 / 12 : ℝ) := hr12
      _ ≤ (1161408 / 1000000 : ℝ) * (2 * d) ^ sierpinskiDim := by
          gcongr; exact hrpow_le.trans h2d_pow

private lemma baryCheckRange_sound (target : ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (cur : ℕ), 14433 ≤ cur → baryCheckRange cur target xs = true →
      ∀ {d : ℝ}, (cur : ℝ) / 100000 ≤ d → d < (target : ℝ) / 100000 →
        (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal ≤
          (1161408 / 1000000 : ℝ)
  | [], cur, _, hchk, d, hd_lo, hd_hi => by
    dsimp [baryCheckRange] at hchk
    have hge : (target : ℝ) ≤ cur := by exact_mod_cast of_decide_eq_true hchk
    linarith
  | (hiN, fuel) :: rest, cur, hcur, hchk, d, hd_lo, hd_hi => by
    dsimp [baryCheckRange] at hchk
    split_ifs at hchk with hint
    by_cases hle : d ≤ (hiN : ℝ) / 100000
    · exact baryCheckInterval_sound (by omega) hint hd_lo hle
    · have hlt_cur : cur < hiN := by
        dsimp [baryCheckInterval] at hint
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hint
        exact hint.1.1
      exact baryCheckRange_sound target rest hiN (by omega) hchk (le_of_not_ge hle) hd_hi

/-- Upper bound on the continuous barycentric spherical maximum density (Section 3):
$C_{\mathrm{sph}}(x_b) \le 1.161408$. -/
theorem barycentricSphericalMaxDensity_le :
    barycentricSphericalMaxDensity ≤ (1161408 / 1000000 : ℝ) := by
  obtain ⟨D, hD_mem, _, hCsph_eq⟩ := exists_isMaxOn_barycentricSphericalMaxDensity
  rw [hCsph_eq]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hD_lo : ((14433 : ℕ) : ℝ) / 100000 ≤ D := by
    have := hD_mem.1; norm_num; linarith
  have hD_hi : D < (57736 : ℝ) / 100000 := by
    have := hD_mem.2; linarith
  by_cases h1 : D < (30797 : ℝ) / 100000
  · exact baryCheckRange_sound 30797 baryCert1 14433 le_rfl baryCert1_valid hD_lo h1
  · by_cases h2 : D < (31045 : ℝ) / 100000
    · exact baryCheckRange_sound 31045 baryCert2 30797 (by decide) baryCert2_valid
        (le_of_not_gt h1) h2
    · by_cases h3 : D < (31084 : ℝ) / 100000
      · exact baryCheckRange_sound 31084 baryCert3 31045 (by decide) baryCert3_valid
          (le_of_not_gt h2) h3
      · by_cases h4 : D < (31150 : ℝ) / 100000
        · exact baryCheckRange_sound 31150 baryCert4 31084 (by decide) baryCert4_valid
            (le_of_not_gt h3) h4
        · by_cases h5 : D < (31600 : ℝ) / 100000
          · exact baryCheckRange_sound 31600 baryCert5 31150 (by decide) baryCert5_valid
              (le_of_not_gt h4) h5
          · by_cases h6 : D < (36760 : ℝ) / 100000
            · exact baryCheckRange_sound 36760 baryCert6 31600 (by decide) baryCert6_valid
                (le_of_not_gt h5) h6
            · exact baryCheckRange_sound 57736 baryCert7 36760 (by decide) baryCert7_valid
                (le_of_not_gt h6) hD_hi

/-- Lower bound on the inverse barycentric spherical maximum density (Section 3):
$0.8610 \le (C_{\mathrm{sph}}(x_b))^{-1}$. -/
theorem inv_barycentricSphericalMaxDensity_ge :
    (8610 / 10000 : ℝ) ≤ barycentricSphericalMaxDensity⁻¹ := by
  have hle := barycentricSphericalMaxDensity_le
  have hpos : (0 : ℝ) < barycentricSphericalMaxDensity :=
    lt_of_lt_of_le (by norm_num) barycentricSphericalMaxDensity_ge
  have hinv : (1161408 / 1000000 : ℝ)⁻¹ ≤ barycentricSphericalMaxDensity⁻¹ :=
    inv_anti₀ hpos hle
  linarith [show (8610 / 10000 : ℝ) ≤ (1161408 / 1000000 : ℝ)⁻¹ by norm_num]

/-- Abstract and Table 1 ($k = 14$) upper bound on the centered Hausdorff measure of the
Sierpinski gasket: $C^s(S) \le 1.005611$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_le_1005611 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤ (1005611 / 1000000 : ℝ) := by
  let x14 : EuclideanSpace ℝ (Fin 2) := wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 2)
  have hx14_S : x14 ∈ sierpinskiGasket := by
    have : x14 ∈ sierpinskiCylinder [0, 1, 0] :=
      ⟨sierpinskiVertex 2, sierpinskiVertex_mem_sierpinskiGasket 2, rfl⟩
    exact sierpinskiCylinder_subset_sierpinskiGasket [0, 1, 0] this
  have hx14_tri : x14 = triPt (((2 : ℕ) : ℝ) / (8 : ℕ)) (((1 : ℕ) : ℝ) / (8 : ℕ)) := by
    rw [show x14 = wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 2) from rfl,
      f010_z2_eq_triPt]
    norm_num
  have hd_pos : (0 : ℝ) < 145957 / 1000000 := by norm_num
  have hd_eq : (145957 / 1000000 : ℝ) = ((145957 : ℕ) : ℝ) / (1000000 : ℕ) := by norm_num
  have hlo := cylLower_le_sierpinskiMeasure (cu := 2) (cv := 1) (cd := 8)
    (rn := 145957) (rd := 1000000) (by decide) (by decide) 14 []
  simp only [wordCoord, List.length_nil, pow_zero, zero_add, sierpinskiCylinder_nil] at hlo
  change ENNReal.ofReal ((cylLower 2 1 8 145957 1000000 14 0 0 1 : ℝ) * (1 / 3 : ℝ) ^ 14) ≤ _ at hlo
  rw [cylLower_x14_val, ← hx14_tri, ← hd_eq] at hlo
  have hS_inter : sierpinskiGasket ∩ Metric.closedBall x14 (145957 / 1000000) ⊆
      Metric.closedBall x14 (145957 / 1000000) := Set.inter_subset_right
  have hμ_le : ENNReal.ofReal ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14) ≤
      sierpinskiMeasure (Metric.closedBall x14 (145957 / 1000000)) :=
    hlo.trans (measure_mono hS_inter)
  have hμ_toReal : (675844 : ℝ) * (1 / 3 : ℝ) ^ 14 ≤
      (sierpinskiMeasure (Metric.closedBall x14 (145957 / 1000000))).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hμ_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hμ_pos : 0 < sierpinskiMeasure (Metric.closedBall x14 (145957 / 1000000)) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hμ_le
  have hCs_le : centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≤
      (closedBallDensity sierpinskiMeasure sierpinskiDim x14 (145957 / 1000000))⁻¹ := by
    rw [centeredHausdorffMeasure_sierpinskiGasket_eq_iInf]
    exact (iInf₂_le (145957 / 1000000 : ℝ) hd_pos).trans'
      (iInf_le (fun x : sierpinskiGasket ↦ ⨅ d > (0 : ℝ),
        (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹) ⟨x14, hx14_S⟩)
  have hdens_ne_top : (closedBallDensity sierpinskiMeasure sierpinskiDim x14
      (145957 / 1000000))⁻¹ ≠ ⊤ := by
    rw [closedBallDensity_def, ENNReal.inv_div (Or.inr (measure_ne_top _ _))
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne')]
    exact ENNReal.div_ne_top
      (ENNReal.rpow_ne_top_of_nonneg sierpinskiDim_pos.le ENNReal.ofReal_ne_top) hμ_pos.ne'
  have hCs_toReal : (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      ((closedBallDensity sierpinskiMeasure sierpinskiDim x14 (145957 / 1000000))⁻¹).toReal :=
    ENNReal.toReal_mono hdens_ne_top hCs_le
  have h2d_pos : (0 : ℝ) < 2 * (145957 / 1000000 : ℝ) := by norm_num
  have h2d_lt : (2 * (145957 / 1000000 : ℝ)) ≤ 1 := by norm_num
  have hrpow_le : (2 * (145957 / 1000000 : ℝ)) ^ sierpinskiDim ≤
      (2 * (145957 / 1000000 : ℝ)) ^ (84 / 53 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h2d_pos h2d_lt sierpinskiDim_rational_bounds.1.le
  have hrpow_rat : (2 * (145957 / 1000000 : ℝ)) ^ (84 / 53 : ℝ) ≤
      (1005611 / 1000000 : ℝ) * ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14) := by
    have hpow : (2 * (145957 / 1000000 : ℝ)) ^ (84 : ℕ) ≤
        ((1005611 / 1000000 : ℝ) * ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14)) ^ (53 : ℕ) := by norm_num
    have hpow' : ((2 * (145957 / 1000000 : ℝ)) ^ (84 : ℝ)) ^ (1 / 53 : ℝ) ≤
        (((1005611 / 1000000 : ℝ) * ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14)) ^ (53 : ℝ)) ^
          (1 / 53 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa using hpow) (by positivity)
    have hl : ((2 * (145957 / 1000000 : ℝ)) ^ (84 : ℝ)) ^ (1 / 53 : ℝ) =
        (2 * (145957 / 1000000 : ℝ)) ^ (84 / 53 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hr : (((1005611 / 1000000 : ℝ) * ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14)) ^ (53 : ℝ)) ^
        (1 / 53 : ℝ) = (1005611 / 1000000 : ℝ) * ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hinv_eq : ((closedBallDensity sierpinskiMeasure sierpinskiDim x14
      (145957 / 1000000))⁻¹).toReal =
      (2 * (145957 / 1000000 : ℝ)) ^ sierpinskiDim /
        (sierpinskiMeasure (Metric.closedBall x14 (145957 / 1000000))).toReal := by
    rw [closedBallDensity_def, ENNReal.inv_div (Or.inr (measure_ne_top _ _))
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne'),
      ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  refine hCs_toReal.trans ?_
  rw [hinv_eq, div_le_iff₀ (lt_of_lt_of_le (by positivity) hμ_toReal)]
  calc (2 * (145957 / 1000000 : ℝ)) ^ sierpinskiDim
      ≤ (1005611 / 1000000 : ℝ) * ((675844 : ℝ) * (1 / 3 : ℝ) ^ 14) := hrpow_le.trans hrpow_rat
    _ ≤ (1005611 / 1000000 : ℝ) *
          (sierpinskiMeasure (Metric.closedBall x14 (145957 / 1000000))).toReal := by
        gcongr

/-- ENNReal form of `centeredHausdorffMeasure_sierpinskiGasket_le_1005611`:
$C^s(S) \le 1.005611$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_le_ofReal_1005611 :
    centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≤
      ENNReal.ofReal (1005611 / 1000000) := by
  have hne_top : centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≠ ⊤ :=
    centeredHausdorffMeasure_sierpinskiGasket_pos_and_lt_top.2.ne
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal centeredHausdorffMeasure_sierpinskiGasket_le_1005611

/-- Example 16 (unconditional upper bound):
$C^s\lfloor_S(B(x_b, 0.3108)) \le 0.549513$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_le :
    (centeredHausdorffMeasure sierpinskiDim
      (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal ≤
      (549513 / 1000000 : ℝ) := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hCs : (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      1005611 / 1000000 :=
    centeredHausdorffMeasure_sierpinskiGasket_le_1005611
  have hμ : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal ≤
      546436 / 1000000 :=
    sierpinskiMeasure_closedBall_barycenter_03108_bounds.2
  calc (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal
      ≤ (1005611 / 1000000 : ℝ) * (546436 / 1000000 : ℝ) :=
        mul_le_mul hCs hμ ENNReal.toReal_nonneg (by positivity)
    _ ≤ 549513 / 1000000 := by norm_num

/-- Example 16 (lower bound derived from the $k = 14$ lower bound $C_{14}^{\inf} = 1.003109$):
if $1.003109 \le C^s(S)$, then $0.547803 \le C^s\lfloor_S(B(x_b, 0.3108))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge_of_lower
    (hCs_ge : (1003109 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal) :
    (547803 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim
        (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hμ : (546184 / 1000000 : ℝ) ≤
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal :=
    sierpinskiMeasure_closedBall_barycenter_03108_bounds.1
  calc (547803 / 1000000 : ℝ)
      ≤ (1003109 / 1000000 : ℝ) * (546184 / 1000000 : ℝ) := by norm_num
    _ ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal :=
        mul_le_mul hCs_ge hμ (by positivity) ENNReal.toReal_nonneg

end CertifiedNumericalBounds

end Papers.arxiv_2301_08298
