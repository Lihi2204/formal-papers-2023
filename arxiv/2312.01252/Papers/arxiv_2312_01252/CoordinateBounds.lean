module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01252.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Section 3 (Part 2): Strict Coordinate Bounds, Intrinsic Interiority, and Extreme Leaves

This module formalizes Lemma 3.2, Corollary 3.3, and Lemma 3.4 (`arxiv.tex:253-299`) of
Fleischmann, Gamboa, Karthik C. S., Matějka, and Petr, *On Steiner Trees of the Regular Simplex*
(`arXiv:2312.01252`), proved under standard Lean axioms:

1. **Lemma 3.2 (`\label{lem: strict coordinate bounds}`, `arxiv.tex:253-258`) and Corollary 3.3
   (`\label{cor: strict containment in Convex Hull}`, `arxiv.tex:276-278`)**:
   sharp full-tree theorems (`lem_3_2_strict_coord_bounds_of_isFull`,
   `cor_3_3_mem_intrinsicInterior_convexHull_of_isFull`) together with the `3`-dimensional
   non-full `4`-terminal tetrahedron counterexample
   (`lem_3_2_and_cor_3_3_counterexample_nonfull_tetrahedron`) demonstrating that when an optimal
   Steiner tree decomposes across a terminal of degree `2`, its Steiner point lies on a
   lower-dimensional face of `convexHull ℝ P`.
2. **Lemma 3.4 (`\label{lem: max pt prop}`, `arxiv.tex:290-292`)**:
   any terminal `p ∈ P ⊆ ℝ^d` (`2 ≤ P.card`) attaining the coordinatewise maximum or minimum of `P`
   in every coordinate `i : Fin d` is a leaf (`vertexDegree = 1`) in every optimal Steiner tree of
   `P` (`lem_3_4_extreme_coord_terminal_is_leaf`), together with non-vacuity witnesses.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry

private lemma euclideanSpace_sum_smul_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (w : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ x ∈ s, w x • f x) i = ∑ x ∈ s, w x * f x i := by
  change (WithLp.ofLp (∑ x ∈ s, w x • f x)) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-! ### 1. Lemma 3.2 and Corollary 3.3: Strict Coordinate Bounds and Non-Full Counterexample -/

/-- **Lemma 3.2 (Repaired for Full Steiner Trees; `\label{lem: strict coordinate bounds}`,
`arxiv.tex:253-258`)**:
let `P ⊆ ℝ^d` be a finite point set such that for every coordinate `i : Fin d` there exist
`p, q ∈ P` with `p i ≠ q i`. Then for every Steiner point `s` of a full optimal (or full
candidate-optimal) Steiner tree `T` of `P` and every `i : Fin d`,
`min_{p ∈ P} p_i < s_i < max_{p ∈ P} p_i`. -/
theorem lem_3_2_strict_coord_bounds_of_isFull {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty)
    (hvary : ∀ i : Fin d, ∃ p ∈ P, ∃ q ∈ P, p i ≠ q i)
    (T : SteinerTree P) (hfull : T.IsFull) (hopt : T.IsOptimal)
    {s : ↥T.vertices} (hsP : (s : EuclideanSpace ℝ (Fin d)) ∉ P) (i : Fin d) :
    P.inf' hP (fun p ↦ p i) < (s : EuclideanSpace ℝ (Fin d)) i ∧
      (s : EuclideanSpace ℝ (Fin d)) i < P.sup' hP (fun p ↦ p i) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hvary i
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i).toLinearMap
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · obtain ⟨h1, h2⟩ := T.inf_lt_apply_lt_sup_of_isFull hfull (hopt.isCandidateOptimal hP) hsP φ
      hp hq hlt
    exact ⟨(Finset.inf'_lt_iff hP).mpr ((Finset.inf'_lt_iff ⟨p, hp⟩).mp h1),
      (Finset.lt_sup'_iff hP).mpr ((Finset.lt_sup'_iff ⟨p, hp⟩).mp h2)⟩
  · obtain ⟨h1, h2⟩ := T.inf_lt_apply_lt_sup_of_isFull hfull (hopt.isCandidateOptimal hP) hsP φ
      hq hp hgt
    exact ⟨(Finset.inf'_lt_iff hP).mpr ((Finset.inf'_lt_iff ⟨q, hq⟩).mp h1),
      (Finset.lt_sup'_iff hP).mpr ((Finset.lt_sup'_iff ⟨q, hq⟩).mp h2)⟩

/-- **Corollary 3.3 (Repaired for Full Steiner Trees;
`\label{cor: strict containment in Convex Hull}`, `arxiv.tex:276-278`)**:
for any full optimal Steiner tree `T` on a finite terminal configuration `P ⊆ ℝ^d`, every Steiner
point of `T` lies in `intrinsicInterior ℝ (convexHull ℝ (P : Set _))`. -/
theorem cor_3_3_mem_intrinsicInterior_convexHull_of_isFull {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (T : SteinerTree P) (hfull : T.IsFull) (hopt : T.IsOptimal)
    {s : ↥T.vertices} (hsP : (s : EuclideanSpace ℝ (Fin d)) ∉ P) :
    (s : EuclideanSpace ℝ (Fin d)) ∈
      intrinsicInterior ℝ (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hP : P.Nonempty := Finset.card_pos.mp (by have := hfull.1; omega)
  exact T.mem_intrinsicInterior_convexHull_of_isFull hfull (hopt.isCandidateOptimal hP) hsP

/-- Helper for the non-full `4`-terminal counterexample: if `s` meets `A` and `B` at angle
`2π / 3`, then `1 / 2 < ⟪unitVec B A, unitVec B s⟫`. -/
private lemma half_lt_inner_unitVec_of_two_pi_div_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s A B : E} (hsA : s ≠ A) (hsB : s ≠ B) (hAB : A ≠ B)
    (hang : ∠ A s B = 2 * Real.pi / 3) :
    1 / 2 < ⟪unitVec B A, unitVec B s⟫ := by
  let uA : E := unitVec s A
  let uB : E := unitVec s B
  let a : ℝ := dist s A
  let b : ℝ := dist s B
  have ha_pos : 0 < a := dist_pos.mpr hsA
  have hb_pos : 0 < b := dist_pos.mpr hsB
  have huA_norm : ‖uA‖ = 1 := norm_unitVec hsA
  have huB_norm : ‖uB‖ = 1 := norm_unitVec hsB
  have hinner : ⟪uA, uB⟫ = -(1 / 2) := by
    rw [inner_unitVec_eq_cos_angle hsA hsB, hang,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hA_sub : A - s = a • uA := by
    simp only [a, uA, unitVec_eq_smul_sub, smul_smul,
      mul_inv_cancel₀ ha_pos.ne', one_smul]
  have hB_sub : B - s = b • uB := by
    simp only [b, uB, unitVec_eq_smul_sub, smul_smul,
      mul_inv_cancel₀ hb_pos.ne', one_smul]
  have hAB_vec : A - B = a • uA - b • uB := by
    calc A - B = (A - s) - (B - s) := by abel
      _ = a • uA - b • uB := by rw [hA_sub, hB_sub]
  have hsB_vec : s - B = -(b • uB) := by
    calc s - B = -(B - s) := by abel
      _ = -(b • uB) := by rw [hB_sub]
  have hAB_sq : ‖A - B‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    rw [hAB_vec, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha_pos.le,
      Real.norm_of_nonneg hb_pos.le, huA_norm, huB_norm, real_inner_smul_left,
      real_inner_smul_right, hinner]
    ring
  have hsB_norm : ‖s - B‖ = b := by
    rw [hsB_vec, norm_neg, norm_smul, Real.norm_of_nonneg hb_pos.le, huB_norm, mul_one]
  have hinner_AB_sB : ⟪A - B, s - B⟫ = b * (a / 2 + b) := by
    rw [hAB_vec, hsB_vec, inner_neg_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hinner,
      real_inner_self_eq_norm_sq, huB_norm]
    ring
  have hAB_pos : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  have hhalf_lt : ‖A - B‖ / 2 < a / 2 + b := by
    have hsq : (‖A - B‖ / 2) ^ 2 < (a / 2 + b) ^ 2 := by
      rw [div_pow, hAB_sq]
      nlinarith [mul_pos ha_pos hb_pos, sq_pos_of_pos hb_pos]
    by_contra! hge
    have := pow_le_pow_left₀ (by positivity) hge 2
    linarith
  rw [inner_unitVec_eq_cos_angle hAB.symm hsB.symm, _root_.EuclideanGeometry.angle,
    InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, hsB_norm, hinner_AB_sB,
    lt_div_iff₀ (mul_pos hAB_pos hb_pos)]
  nlinarith

private lemma mem2_1 {α : Type*} [DecidableEq α] (a b : α) : a ∈ ({a, b} : Finset α) :=
  Finset.mem_insert_self a {b}

private lemma mem2_2 {α : Type*} [DecidableEq α] (a b : α) : b ∈ ({a, b} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self b)

private lemma mem3_1 {α : Type*} [DecidableEq α] (a b c : α) : a ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_self a _

private lemma mem3_2 {α : Type*} [DecidableEq α] (a b c : α) : b ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self b _)

private lemma mem3_3 {α : Type*} [DecidableEq α] (a b c : α) : c ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
    Finset.card_pair hbc]

private lemma card_quad_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac, had⟩),
    card_triple_of_ne hbc hbd hcd]

private lemma ce_coords_le_one
    (mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmk3_norm_sq : ∀ x y z : ℝ, ‖mk3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (hmk3_eta : ∀ v : EuclideanSpace ℝ (Fin 3), v = mk3 (v 0) (v 1) (v 2))
    (x : EuclideanSpace ℝ (Fin 3)) (hx_norm : ‖x‖ ≤ 1) :
    x 1 ≤ 1 ∧ x 2 ≤ 1 := by
  have hx_repr : x = mk3 (x 0) (x 1) (x 2) := hmk3_eta x
  have hx_coords_sq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 := by
    have h1 : ‖x‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    conv_lhs at h1 => rw [hx_repr, hmk3_norm_sq]
    linarith
  refine ⟨?_, ?_⟩
  · by_contra! hgt
    have hsq : 1 ^ 2 < (x 1) ^ 2 :=
      pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0)
    linarith [hx_coords_sq, sq_nonneg (x 0), sq_nonneg (x 2), hsq]
  · by_contra! hgt
    have hsq : 1 ^ 2 < (x 2) ^ 2 :=
      pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0)
    linarith [hx_coords_sq, sq_nonneg (x 0), sq_nonneg (x 1), hsq]

private lemma ce_p2_angle_contradiction
    (mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmk3_0 : ∀ x y z : ℝ, mk3 x y z 0 = x)
    (hmk3_1 : ∀ x y z : ℝ, mk3 x y z 1 = y)
    (hmk3_2 : ∀ x y z : ℝ, mk3 x y z 2 = z)
    (hmk3_norm_sq : ∀ x y z : ℝ, ‖mk3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (hmk3_sub : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      mk3 x₁ y₁ z₁ - mk3 x₂ y₂ z₂ = mk3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂))
    (hmk3_eta : ∀ v : EuclideanSpace ℝ (Fin 3), v = mk3 (v 0) (v 1) (v 2))
    (hsqrt3_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < (174 : ℝ) / 100)
    {p2 p3 : EuclideanSpace ℝ (Fin 3)}
    (hp2_def : p2 = mk3 0 (Real.sqrt 3) 0)
    (hp3_def : p3 = mk3 0 (Real.sqrt 3 + 1 / 10) (1 / 100))
    (hp23 : p2 ≠ p3) (hdist23_lt : dist p2 p3 < 11 / 100)
    (x y : EuclideanSpace ℝ (Fin 3)) (hx_norm : ‖x‖ ≤ 1)
    (hx_ne_p2 : x ≠ p2) (hy_ne_p2 : y ≠ p2) (hy_ne_p3 : y ≠ p3) (hy_ne_x : y ≠ x)
    (hang_yx2 : ∠ x y p2 = 2 * Real.pi / 3)
    (hang_3y2 : ∠ p3 y p2 = 2 * Real.pi / 3) : False := by
  have hex_ey : 1 / 2 < ⟪unitVec p2 x, unitVec p2 y⟫ :=
    half_lt_inner_unitVec_of_two_pi_div_three hy_ne_x hy_ne_p2 hx_ne_p2 hang_yx2
  have he3_ey : 1 / 2 < ⟪unitVec p2 p3, unitVec p2 y⟫ :=
    half_lt_inner_unitVec_of_two_pi_div_three hy_ne_p3 hy_ne_p2 hp23.symm hang_3y2
  obtain ⟨hy_le1, hz_le1⟩ := ce_coords_le_one mk3 hmk3_norm_sq hmk3_eta x hx_norm
  have hx_repr : x = mk3 (x 0) (x 1) (x 2) := hmk3_eta x
  have hinner_p2 : ⟪x - p2, p3 - p2⟫ =
      (x 1 - Real.sqrt 3) * (1 / 10) + x 2 * (1 / 100) := by
    conv_lhs => rw [hx_repr, hp2_def, hp3_def, hmk3_sub, hmk3_sub]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, hmk3_0, hmk3_1, hmk3_2]
    ring
  have hnorm_p32_le : ‖p3 - p2‖ ≤ 11 / 100 := by
    rw [← dist_eq_norm, dist_comm]; exact hdist23_lt.le
  have hnorm_xp2_sq : ‖x - p2‖ ^ 2 ≤ 4 - 2 * Real.sqrt 3 * x 1 := by
    have hp2_norm_sq : ‖p2‖ ^ 2 = 3 := by
      rw [hp2_def, hmk3_norm_sq,
        show (0 : ℝ) ^ 2 + Real.sqrt 3 ^ 2 + 0 ^ 2 = Real.sqrt 3 ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
    have hip : ⟪x, p2⟫ = Real.sqrt 3 * x 1 := by
      conv_lhs => rw [hx_repr, hp2_def]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, hmk3_0, hmk3_1, hmk3_2]
      ring
    rw [norm_sub_sq_real, hp2_norm_sq, hip]
    have : ‖x‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    linarith
  have hnorm_xp2_lt : ‖x - p2‖ < (3 / 2) * (Real.sqrt 3 - x 1) := by
    have hpos_rhs : 0 < (3 / 2) * (Real.sqrt 3 - x 1) :=
      mul_pos (by norm_num) (by linarith [hsqrt3_bounds.1, hy_le1])
    have hsq_lt : ‖x - p2‖ ^ 2 < ((3 / 2) * (Real.sqrt 3 - x 1)) ^ 2 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h1 : 4 - 2 * Real.sqrt 3 * x 1 < ((3 / 2) * (Real.sqrt 3 - x 1)) ^ 2 := by
        have hid : ((3 / 2) * (Real.sqrt 3 - x 1)) ^ 2 - (4 - 2 * Real.sqrt 3 * x 1) =
            ((3 / 2) * (Real.sqrt 3 - x 1) - (2 / 3) * Real.sqrt 3) ^ 2 +
              (14 / 9) * (Real.sqrt 3 ^ 2 - 3) + 2 / 3 := by
          ring
        rw [hsq3] at hid
        have hsq_nn : 0 ≤ ((3 / 2) * (Real.sqrt 3 - x 1) - (2 / 3) * Real.sqrt 3) ^ 2 :=
          sq_nonneg _
        linarith
      linarith
    by_contra! hge
    have := pow_le_pow_left₀ hpos_rhs.le hge 2
    linarith
  have hex_e3 : ⟪unitVec p2 x, unitVec p2 p3⟫ < -(1 / 2) := by
    rw [inner_unitVec_eq_cos_angle hx_ne_p2.symm hp23, _root_.EuclideanGeometry.angle,
      InnerProductGeometry.cos_angle]
    simp only [vsub_eq_sub]
    have hpos_den : 0 < ‖x - p2‖ * ‖p3 - p2‖ :=
      mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne_p2))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hp23.symm))
    rw [div_lt_iff₀ hpos_den]
    have hprod_le : ‖x - p2‖ * ‖p3 - p2‖ ≤
        (3 / 2) * (Real.sqrt 3 - x 1) * (11 / 100) :=
      mul_le_mul hnorm_xp2_lt.le hnorm_p32_le (norm_nonneg _)
        (by linarith [hsqrt3_bounds.1, hy_le1])
    linarith [hinner_p2, hprod_le, hsqrt3_bounds.1, hy_le1, hz_le1]
  have hnn : 0 ≤ ‖(unitVec p2 x + unitVec p2 p3) - unitVec p2 y‖ ^ 2 := sq_nonneg _
  have hexp : ‖(unitVec p2 x + unitVec p2 p3) - unitVec p2 y‖ ^ 2 =
      3 + 2 * ⟪unitVec p2 x, unitVec p2 p3⟫ -
        2 * ⟪unitVec p2 x, unitVec p2 y⟫ - 2 * ⟪unitVec p2 p3, unitVec p2 y⟫ := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left,
      norm_unitVec hx_ne_p2.symm, norm_unitVec hp23, norm_unitVec hy_ne_p2.symm]
    ring
  linarith [hnn, hexp, hex_ey, he3_ey, hex_e3]

private lemma not_mem_intrinsicInterior_of_coord_zero
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {p3 s_val : EuclideanSpace ℝ (Fin 3)}
    (hp3 : p3 ∈ P) (hp3_z : 0 < p3 2) (hP_nn : ∀ p ∈ P, 0 ≤ p 2) (hs_z0 : s_val 2 = 0) :
    s_val ∉ intrinsicInterior ℝ (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro hint
  let C : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨y, hy_int, hy_eq⟩ := mem_intrinsicInterior.mp hint
  have hp3_aff : p3 ∈ affineSpan ℝ C :=
    subset_affineSpan ℝ C (subset_convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) hp3)
  have hs_aff : s_val ∈ affineSpan ℝ C := hy_eq ▸ y.2
  let γ_path : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 + t) • s_val - t • p3
  have hγ_cont : Continuous γ_path := by fun_prop
  have hγ_aff : ∀ t : ℝ, γ_path t ∈ affineSpan ℝ C := by
    intro t
    have : γ_path t = AffineMap.lineMap p3 s_val (1 + t) := by
      simp [γ_path, AffineMap.lineMap_apply_module]
      module
    rw [this]
    exact AffineMap.lineMap_mem (1 + t) hp3_aff hs_aff
  let sub_map : ℝ → ↥(affineSpan ℝ C) := fun t ↦ ⟨γ_path t, hγ_aff t⟩
  have hsub_cont : Continuous sub_map := hγ_cont.subtype_mk _
  have hsub0 : sub_map 0 = y := Subtype.ext (by simp [sub_map, γ_path, hy_eq])
  have h0_pre : (0 : ℝ) ∈ sub_map ⁻¹' interior ((↑) ⁻¹' C : Set ↥(affineSpan ℝ C)) := by
    rw [Set.mem_preimage, hsub0]
    exact hy_int
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hsub_cont) 0 h0_pre
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have ht₀_conv : γ_path t₀ ∈ C := by
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp [t₀]; linarith
    have ht₀_int : sub_map t₀ ∈ interior ((↑) ⁻¹' C : Set ↥(affineSpan ℝ C)) := hδ_ball ht₀_ball
    have ht₀_pre : sub_map t₀ ∈ ((↑) ⁻¹' C : Set ↥(affineSpan ℝ C)) := interior_subset ht₀_int
    exact ht₀_pre
  obtain ⟨w, hw_nn, _, hw_eq⟩ := Finset.mem_convexHull'.mp ht₀_conv
  have hz_nn : 0 ≤ (γ_path t₀) 2 := by
    rw [← hw_eq, euclideanSpace_sum_smul_apply]
    exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw_nn p hp) (hP_nn p hp)
  have hz_neg : (γ_path t₀) 2 < 0 := by
    simp only [γ_path, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hs_z0, mul_zero, zero_sub]
    nlinarith [ht₀_pos, hp3_z]
  linarith

private lemma erase3_1 {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α).erase a = {b, c} := by
  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
    by rintro (rfl | rfl); exacts [⟨hab.symm, Or.inr (Or.inl rfl)⟩, ⟨hac.symm,
      Or.inr (Or.inr rfl)⟩]⟩

private lemma erase3_2 {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exacts [Or.inl rfl, (hne rfl).elim, Or.inr rfl],
    by rintro (rfl | rfl); exacts [⟨hab, Or.inl rfl⟩, ⟨hbc.symm, Or.inr (Or.inr rfl)⟩]⟩

private lemma erase3_3 {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl, (hne rfl).elim],
    by rintro (rfl | rfl); exacts [⟨hac, Or.inl rfl⟩, ⟨hbc, Or.inr (Or.inl rfl)⟩]⟩

private lemma ce_card_ne_two
    (mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmk3_0 : ∀ x y z : ℝ, mk3 x y z 0 = x)
    (hmk3_1 : ∀ x y z : ℝ, mk3 x y z 1 = y)
    (hmk3_2 : ∀ x y z : ℝ, mk3 x y z 2 = z)
    (hmk3_norm_sq : ∀ x y z : ℝ, ‖mk3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (hmk3_sub : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      mk3 x₁ y₁ z₁ - mk3 x₂ y₂ z₂ = mk3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂))
    (hmk3_eta : ∀ v : EuclideanSpace ℝ (Fin 3), v = mk3 (v 0) (v 1) (v 2))
    (hsqrt3_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < (174 : ℝ) / 100)
    {p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 3)}
    (hp2_def : p2 = mk3 0 (Real.sqrt 3) 0)
    (hp3_def : p3 = mk3 0 (Real.sqrt 3 + 1 / 10) (1 / 100))
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp03 : p0 ≠ p3)
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp23 : p2 ≠ p3)
    (hdist02 : dist p0 p2 = 2) (hdist12 : dist p1 p2 = 2)
    (hdist03 : 2 < dist p0 p3) (hdist13 : 2 < dist p1 p3)
    (hdist23_lt : dist p2 p3 < 11 / 100)
    (hnorm_le_one_of_p0_p1 : ∀ x : EuclideanSpace ℝ (Fin 3),
      x ≠ p0 → x ≠ p1 → ∠ p0 x p1 = 2 * Real.pi / 3 → ‖x‖ ≤ 1)
    (T : SteinerTree ({p0, p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 3))))
    (hP_card : ({p0, p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 3))).card = 4)
    (hcand : T.IsCandidateOptimal) (hT_lt4 : T.cost < 4) :
    T.steinerPoints.card ≠ 2 := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2, p3}
  intro h2
  have hfull : T.IsFull := ⟨by rw [hP_card]; decide, by rw [hP_card]; exact h2⟩
  have hleaf_P : ∀ v : ↥T.vertices, v.1 ∈ P → T.vertexDegree v = 1 :=
    (T.isFull_iff_forall_terminal_vertexDegree_eq_one (by rw [hP_card]; decide) hcand.2).mp hfull
  obtain ⟨sa_val, sb_val, hsab_ne, hSP_eq⟩ := Finset.card_eq_two.mp h2
  have hsa_in : sa_val ∈ T.steinerPoints := hSP_eq ▸ Finset.mem_insert_self _ _
  have hsb_in : sb_val ∈ T.steinerPoints :=
    hSP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let sa : ↥T.vertices := ⟨sa_val, (T.mem_steinerPoints.mp hsa_in).1⟩
  let sb : ↥T.vertices := ⟨sb_val, (T.mem_steinerPoints.mp hsb_in).1⟩
  let q0 : ↥T.vertices := ⟨p0, T.subset_vertices (by simp)⟩
  let q1 : ↥T.vertices := ⟨p1, T.subset_vertices (by simp)⟩
  let q2 : ↥T.vertices := ⟨p2, T.subset_vertices (by simp)⟩
  let q3 : ↥T.vertices := ⟨p3, T.subset_vertices (by simp)⟩
  have hterm_nbr_steiner : ∀ q : ↥T.vertices, q.1 ∈ P →
      T.graph.Adj q sa ∨ T.graph.Adj q sb := by
    intro q hqP
    have hdeg1 : (T.graph.neighborFinset q).card = 1 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hleaf_P q hqP
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdeg1
    have hqw : T.graph.Adj q w :=
      (T.graph.mem_neighborFinset _ _).mp (hw_eq ▸ Finset.mem_singleton_self w)
    by_cases hwP : w.1 ∈ P
    · have hw_deg1 : (T.graph.neighborFinset w).card = 1 := by
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hleaf_P w hwP
      have hw_nbr : T.graph.neighborFinset w = {q} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(T.graph.mem_neighborFinset _ _).mpr hqw.symm, fun z hz ↦
            Finset.card_le_one_iff.mp hw_deg1.le hz
              ((T.graph.mem_neighborFinset _ _).mpr hqw.symm)⟩
      obtain ⟨wk⟩ := T.isTree.connected q sa
      have hstay :
          ∀ x y : ↥T.vertices, T.graph.Walk x y → (x = q ∨ x = w) → (y = q ∨ y = w) := by
        intro x y walk hx
        induction walk with
        | nil => exact hx
        | @cons z₁ z₂ _ hz₁₂ _ ih =>
          rcases hx with rfl | rfl
          · have : z₂ = w := Finset.mem_singleton.mp
              (hw_eq ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂)
            exact ih (Or.inr this)
          · have : z₂ = q := Finset.mem_singleton.mp
              (hw_nbr ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂)
            exact ih (Or.inl this)
      rcases hstay q sa wk (Or.inl rfl) with hsa_q | hsa_w
      · have hval : sa_val = q.1 := congrArg Subtype.val hsa_q
        rw [← hval] at hqP
        exact ((T.mem_steinerPoints.mp hsa_in).2 hqP).elim
      · have hval : sa_val = w.1 := congrArg Subtype.val hsa_w
        rw [← hval] at hwP
        exact ((T.mem_steinerPoints.mp hsa_in).2 hwP).elim
    · have hw_sp : w.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨w.2, hwP⟩
      rw [hSP_eq, Finset.mem_insert, Finset.mem_singleton] at hw_sp
      rcases hw_sp with hw_a | hw_b
      · exact Or.inl ((Subtype.ext hw_a : w = sa) ▸ hqw)
      · exact Or.inr ((Subtype.ext hw_b : w = sb) ▸ hqw)
  have horient_s : ∃ sL sR : ↥T.vertices,
      sL ≠ sR ∧ sL.1 ∉ P ∧ sR.1 ∉ P ∧
      (∀ q : ↥T.vertices, q.1 ∈ P →
        (T.graph.Adj q sL ∧ ¬ T.graph.Adj q sR) ∨ (T.graph.Adj q sR ∧ ¬ T.graph.Adj q sL)) ∧
      T.graph.Adj q3 sR := by
    have huniq_s : ∀ (q s₁' s₂' : ↥T.vertices), q.1 ∈ P → s₁' ≠ s₂' →
        T.graph.Adj q s₁' → ¬ T.graph.Adj q s₂' := by
      intro q s₁' s₂' hqP hne12 ha1 ha2
      have hdeg1 : (T.graph.neighborFinset q).card = 1 := by
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hleaf_P q hqP
      exact hne12 (Finset.card_le_one_iff.mp hdeg1.le
        ((T.graph.mem_neighborFinset _ _).mpr ha1) ((T.graph.mem_neighborFinset _ _).mpr ha2))
    have hsa_ne_sb : sa ≠ sb := fun h ↦ hsab_ne (congrArg Subtype.val h)
    rcases hterm_nbr_steiner q3 (by simp [q3, P]) with hq3a | hq3b
    · refine ⟨sb, sa, hsa_ne_sb.symm, (T.mem_steinerPoints.mp hsb_in).2,
        (T.mem_steinerPoints.mp hsa_in).2, fun q hqP ↦ ?_, hq3a⟩
      rcases hterm_nbr_steiner q hqP with hqa | hqb
      · exact Or.inr ⟨hqa, huniq_s q sa sb hqP hsa_ne_sb hqa⟩
      · exact Or.inl ⟨hqb, huniq_s q sb sa hqP hsa_ne_sb.symm hqb⟩
    · refine ⟨sa, sb, hsa_ne_sb, (T.mem_steinerPoints.mp hsa_in).2,
        (T.mem_steinerPoints.mp hsb_in).2, fun q hqP ↦ ?_, hq3b⟩
      rcases hterm_nbr_steiner q hqP with hqa | hqb
      · exact Or.inl ⟨hqa, huniq_s q sa sb hqP hsa_ne_sb hqa⟩
      · exact Or.inr ⟨hqb, huniq_s q sb sa hqP hsa_ne_sb.symm hqb⟩
  obtain ⟨sL, sR, hsLR_ne, hsLP, hsRP, hpart_q, hq3R⟩ := horient_s
  have hsLR_adj : T.graph.Adj sL sR := by
    by_contra hnot_adj
    have hsubL : T.graph.neighborFinset sL ⊆ {q0, q1, q2} := by
      intro z hz
      have hadj_z := (T.graph.mem_neighborFinset _ _).mp hz
      by_cases hzP : z.1 ∈ P
      · have hz_cases : z.1 ∈ ({p0, p1, p2, p3} : Finset _) := hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_cases
        rcases hz_cases with h | h | h | h
        · exact (Subtype.ext h : z = q0).symm ▸ mem3_1 q0 q1 q2
        · exact (Subtype.ext h : z = q1).symm ▸ mem3_2 q0 q1 q2
        · exact (Subtype.ext h : z = q2).symm ▸ mem3_3 q0 q1 q2
        · have hzq3 : z = q3 := Subtype.ext h; subst hzq3
          rcases hpart_q q3 (by simp [q3, P]) with ⟨_, hno⟩ | ⟨_, hno⟩
          · exact (hno hq3R).elim
          · exact (hno hadj_z.symm).elim
      · have hsp : z.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨z.2, hzP⟩
        have hsL_sp : sL.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨sL.2, hsLP⟩
        have hsR_sp : sR.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨sR.2, hsRP⟩
        have hpair : T.steinerPoints = {sL.1, sR.1} :=
          (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption)
            (by rw [h2, Finset.card_pair (fun h ↦ hsLR_ne (Subtype.ext h))])).symm
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp with h1 | h2
        · exact (T.graph.ne_of_adj hadj_z (Subtype.ext h1).symm).elim
        · exact (hnot_adj ((Subtype.ext h2 : z = sR) ▸ hadj_z)).elim
    have hcardL : (T.graph.neighborFinset sL).card = 3 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hcand.2 sL hsLP
    have hN_L_eq : T.graph.neighborFinset sL = {q0, q1, q2} :=
      Finset.eq_of_subset_of_card_le hsubL (by
        have : ({q0, q1, q2} : Finset ↥T.vertices).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)
        omega)
    have hsubR : T.graph.neighborFinset sR ⊆ {q3} := by
      intro z hz
      have hadj_z := (T.graph.mem_neighborFinset _ _).mp hz
      by_cases hzP : z.1 ∈ P
      · have hz_cases : z.1 ∈ ({p0, p1, p2, p3} : Finset _) := hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_cases
        rcases hz_cases with h | h | h | h
        · have hzq0 : z = q0 := Subtype.ext h; subst hzq0
          have hq0_N : q0 ∈ T.graph.neighborFinset sL := by rw [hN_L_eq]; exact mem3_1 q0 q1 q2
          have hq0L : T.graph.Adj q0 sL := ((T.graph.mem_neighborFinset _ _).mp hq0_N).symm
          rcases hpart_q q0 (by simp [q0, P]) with ⟨_, hno⟩ | ⟨_, hno⟩
          · exact (hno hadj_z.symm).elim
          · exact (hno hq0L).elim
        · have hzq1 : z = q1 := Subtype.ext h; subst hzq1
          have hq1_N : q1 ∈ T.graph.neighborFinset sL := by rw [hN_L_eq]; exact mem3_2 q0 q1 q2
          have hq1L : T.graph.Adj q1 sL := ((T.graph.mem_neighborFinset _ _).mp hq1_N).symm
          rcases hpart_q q1 (by simp [q1, P]) with ⟨_, hno⟩ | ⟨_, hno⟩
          · exact (hno hadj_z.symm).elim
          · exact (hno hq1L).elim
        · have hzq2 : z = q2 := Subtype.ext h; subst hzq2
          have hq2_N : q2 ∈ T.graph.neighborFinset sL := by rw [hN_L_eq]; exact mem3_3 q0 q1 q2
          have hq2L : T.graph.Adj q2 sL := ((T.graph.mem_neighborFinset _ _).mp hq2_N).symm
          rcases hpart_q q2 (by simp [q2, P]) with ⟨_, hno⟩ | ⟨_, hno⟩
          · exact (hno hadj_z.symm).elim
          · exact (hno hq2L).elim
        · exact Finset.mem_singleton.mpr (Subtype.ext h)
      · have hsp : z.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨z.2, hzP⟩
        have hsL_sp : sL.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨sL.2, hsLP⟩
        have hsR_sp : sR.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨sR.2, hsRP⟩
        have hpair : T.steinerPoints = {sL.1, sR.1} :=
          (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption)
            (by rw [h2, Finset.card_pair (fun h ↦ hsLR_ne (Subtype.ext h))])).symm
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp with h1 | h2
        · exact (hnot_adj ((Subtype.ext h1 : z = sL) ▸ hadj_z).symm).elim
        · exact (T.graph.ne_of_adj hadj_z (Subtype.ext h2).symm).elim
    have hcardR : (T.graph.neighborFinset sR).card = 3 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hcand.2 sR hsRP
    have := Finset.card_le_card hsubR
    rw [hcardR, Finset.card_singleton] at this; omega
  have hSP_pair : T.steinerPoints = {sL.1, sR.1} :=
    (Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact T.mem_steinerPoints.mpr ⟨sL.2, hsLP⟩
        · exact T.mem_steinerPoints.mpr ⟨sR.2, hsRP⟩)
      (by rw [h2, Finset.card_pair (fun h ↦ hsLR_ne (Subtype.ext h))])).symm
  have hfour_cost_P : ∀ a b c : ↥T.vertices,
      a.1 ∈ P → b.1 ∈ P → c.1 ∈ P →
      a ≠ b → c ≠ q3 → T.graph.Adj a sL → T.graph.Adj b sL → T.graph.Adj c sR →
      dist a.1 b.1 + dist c.1 q3.1 ≤ T.cost := by
    intro a b c haP hbP hcP hab hcq3 haL hbL hcR
    have ha_sL : a ≠ sL := fun h ↦ hsLP (h ▸ haP)
    have ha_sR : a ≠ sR := fun h ↦ hsRP (h ▸ haP)
    have hb_sR : b ≠ sR := fun h ↦ hsRP (h ▸ hbP)
    have hc_sR : c ≠ sR := fun h ↦ hsRP (h ▸ hcP)
    have hac : a ≠ c := fun h ↦ by
      subst h
      rcases hpart_q a haP with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno hcR
      · exact hno haL
    have haq3 : a ≠ q3 := fun h ↦ by
      rcases hpart_q q3 (h ▸ haP) with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno hq3R
      · exact hno (h ▸ haL)
    have hbc : b ≠ c := fun h ↦ by
      subst h
      rcases hpart_q b hbP with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno hcR
      · exact hno hbL
    have hbq3 : b ≠ q3 := fun h ↦ by
      rcases hpart_q q3 (h ▸ hbP) with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno hq3R
      · exact hno (h ▸ hbL)
    let E4 : Finset (Sym2 ↥T.vertices) := {s(a, sL), s(b, sL), s(c, sR), s(q3, sR)}
    have hE4_sub : E4 ⊆ T.graph.edgeFinset := by
      intro e he; simp only [E4, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact T.graph.mem_edgeFinset.mpr haL
      · exact T.graph.mem_edgeFinset.mpr hbL
      · exact T.graph.mem_edgeFinset.mpr hcR
      · exact T.graph.mem_edgeFinset.mpr hq3R
    have hn1 : s(a, sL) ∉ ({s(b, sL), s(c, sR), s(q3, sR)} : Finset _) := by
      simp [hab, ha_sL, hac, ha_sR, hsLR_ne, haq3]
    have hn2 : s(b, sL) ∉ ({s(c, sR), s(q3, sR)} : Finset _) := by
      simp [hbc, hb_sR, hsLR_ne, hbq3]
    have hn3 : s(c, sR) ∉ ({s(q3, sR)} : Finset _) := by
      simp [hcq3, hc_sR]
    calc dist a.1 b.1 + dist c.1 q3.1
        ≤ (dist a.1 sL.1 + dist sL.1 b.1) +
            (dist c.1 sR.1 + dist sR.1 q3.1) :=
          add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ = ∑ e ∈ E4, edgeLength (Subtype.val : ↥T.vertices → _) e := by
          simp only [E4]
          rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
            Finset.sum_singleton]
          simp only [edgeLength_mk, dist_comm sL.1 b.1, dist_comm sR.1 q3.1]
          ring
      _ ≤ T.cost := (Finset.sum_le_sum_of_subset_of_nonneg hE4_sub
          fun e _ _ ↦ edgeLength_nonneg _ e).trans_eq T.cost_eq_sum.symm
  have hex_cR : ∃ c ∈ ({q0, q1, q2} : Finset ↥T.vertices), T.graph.Adj c sR := by
    have hcardR : (T.graph.neighborFinset sR).card = 3 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hcand.2 sR hsRP
    by_contra! hnone
    have hsubR : T.graph.neighborFinset sR ⊆ {sL, q3} := by
      intro z hz
      have hadj_z := (T.graph.mem_neighborFinset _ _).mp hz
      by_cases hzP : z.1 ∈ P
      · have hz_cases : z.1 ∈ ({p0, p1, p2, p3} : Finset _) := hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_cases
        rcases hz_cases with h | h | h | h
        · exact (hnone q0 (mem3_1 q0 q1 q2) ((Subtype.ext h : z = q0) ▸ hadj_z.symm)).elim
        · exact (hnone q1 (mem3_2 q0 q1 q2) ((Subtype.ext h : z = q1) ▸ hadj_z.symm)).elim
        · exact (hnone q2 (mem3_3 q0 q1 q2) ((Subtype.ext h : z = q2) ▸ hadj_z.symm)).elim
        · exact (Subtype.ext h : z = q3).symm ▸ mem2_2 sL q3
      · have hsp : z.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨z.2, hzP⟩
        rw [hSP_pair, Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp with h1 | h2
        · exact (Subtype.ext h1 : z = sL).symm ▸ mem2_1 sL q3
        · exact (T.graph.ne_of_adj hadj_z (Subtype.ext h2).symm).elim
    have := (Finset.card_le_card hsubR).trans Finset.card_le_two
    omega
  obtain ⟨cR, hcR_mem, hcR_adj⟩ := hex_cR
  have hsubL : (T.graph.neighborFinset sL).erase sR ⊆ {q0, q1, q2} := by
    intro z hz
    obtain ⟨hne_R, hz_in⟩ := Finset.mem_erase.mp hz
    have hadj_z := (T.graph.mem_neighborFinset _ _).mp hz_in
    by_cases hzP : z.1 ∈ P
    · have hz_cases : z.1 ∈ ({p0, p1, p2, p3} : Finset _) := hzP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_cases
      rcases hz_cases with h | h | h | h
      · exact (Subtype.ext h : z = q0).symm ▸ mem3_1 q0 q1 q2
      · exact (Subtype.ext h : z = q1).symm ▸ mem3_2 q0 q1 q2
      · exact (Subtype.ext h : z = q2).symm ▸ mem3_3 q0 q1 q2
      · have hzq3 : z = q3 := Subtype.ext h; subst hzq3
        rcases hpart_q q3 (by simp [q3, P]) with ⟨_, hno⟩ | ⟨_, hno⟩
        · exact (hno hq3R).elim
        · exact (hno hadj_z.symm).elim
    · have hsp : z.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨z.2, hzP⟩
      rw [hSP_pair, Finset.mem_insert, Finset.mem_singleton] at hsp
      rcases hsp with h1 | h2
      · exact (T.graph.ne_of_adj hadj_z (Subtype.ext h1).symm).elim
      · exact (hne_R (Subtype.ext h2)).elim
  have hcard_erL : ((T.graph.neighborFinset sL).erase sR).card = 2 := by
    have h1 : (T.graph.neighborFinset sL).card = 3 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hcand.2 sL hsLP
    have h2 := Finset.card_erase_add_one ((T.graph.mem_neighborFinset _ _).mpr hsLR_adj)
    omega
  have hnot_cR_erL : cR ∉ (T.graph.neighborFinset sL).erase sR := by
    intro hm
    have hadj_L := ((T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hm).2).symm
    have hcR_P : cR.1 ∈ P := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcR_mem
      rcases hcR_mem with rfl | rfl | rfl <;> simp [q0, q1, q2, P]
    rcases hpart_q cR hcR_P with ⟨_, hno⟩ | ⟨_, hno⟩
    · exact hno hcR_adj
    · exact hno hadj_L
  have hsubL_er : (T.graph.neighborFinset sL).erase sR ⊆ ({q0, q1, q2} : Finset _).erase cR :=
    fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnot_cR_erL (h ▸ hz), hsubL hz⟩
  have hne_q01 : q0 ≠ q1 := fun h ↦ hp01 (congrArg Subtype.val h)
  have hne_q02 : q0 ≠ q2 := fun h ↦ hp02 (congrArg Subtype.val h)
  have hne_q03 : q0 ≠ q3 := fun h ↦ hp03 (congrArg Subtype.val h)
  have hne_q12 : q1 ≠ q2 := fun h ↦ hp12 (congrArg Subtype.val h)
  have hne_q13 : q1 ≠ q3 := fun h ↦ hp13 (congrArg Subtype.val h)
  have hne_q23 : q2 ≠ q3 := fun h ↦ hp23 (congrArg Subtype.val h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcR_mem
  rcases hcR_mem with rfl | rfl | rfl
  · have her_eq : (T.graph.neighborFinset sL).erase sR = {q1, q2} := by
      rw [erase3_1 hne_q01 hne_q02] at hsubL_er
      exact Finset.eq_of_subset_of_card_le hsubL_er (by rw [Finset.card_pair hne_q12, hcard_erL])
    have hq1_er : q1 ∈ (T.graph.neighborFinset sL).erase sR := by rw [her_eq]; exact mem2_1 q1 q2
    have hq2_er : q2 ∈ (T.graph.neighborFinset sL).erase sR := by rw [her_eq]; exact mem2_2 q1 q2
    have hq1L : T.graph.Adj q1 sL :=
      ((T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hq1_er).2).symm
    have hq2L : T.graph.Adj q2 sL :=
      ((T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hq2_er).2).symm
    have hge := hfour_cost_P q1 q2 q0 (by simp [q1, P]) (by simp [q2, P]) (by simp [q0, P])
      hne_q12 hne_q03 hq1L hq2L hcR_adj
    change dist p1 p2 + dist p0 p3 ≤ T.cost at hge
    linarith [hge, hdist12, hdist03, hT_lt4]
  · have her_eq : (T.graph.neighborFinset sL).erase sR = {q0, q2} := by
      rw [erase3_2 hne_q01 hne_q12] at hsubL_er
      exact Finset.eq_of_subset_of_card_le hsubL_er (by rw [Finset.card_pair hne_q02, hcard_erL])
    have hq0_er : q0 ∈ (T.graph.neighborFinset sL).erase sR := by rw [her_eq]; exact mem2_1 q0 q2
    have hq2_er : q2 ∈ (T.graph.neighborFinset sL).erase sR := by rw [her_eq]; exact mem2_2 q0 q2
    have hq0L : T.graph.Adj q0 sL :=
      ((T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hq0_er).2).symm
    have hq2L : T.graph.Adj q2 sL :=
      ((T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hq2_er).2).symm
    have hge := hfour_cost_P q0 q2 q1 (by simp [q0, P]) (by simp [q2, P]) (by simp [q1, P])
      hne_q02 hne_q13 hq0L hq2L hcR_adj
    change dist p0 p2 + dist p1 p3 ≤ T.cost at hge
    linarith [hge, hdist02, hdist13, hT_lt4]
  · have her_eq : (T.graph.neighborFinset sL).erase sR = {q0, q1} := by
      rw [erase3_3 hne_q02 hne_q12] at hsubL_er
      exact Finset.eq_of_subset_of_card_le hsubL_er (by rw [Finset.card_pair hne_q01, hcard_erL])
    have hq0_er : q0 ∈ (T.graph.neighborFinset sL).erase sR := by rw [her_eq]; exact mem2_1 q0 q1
    have hq1_er : q1 ∈ (T.graph.neighborFinset sL).erase sR := by rw [her_eq]; exact mem2_2 q0 q1
    have hq0L : T.graph.Adj sL q0 :=
      (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hq0_er).2
    have hq1L : T.graph.Adj sL q1 :=
      (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hq1_er).2
    have hq0_val : (q0 : EuclideanSpace ℝ (Fin 3)) = p0 := rfl
    have hq1_val : (q1 : EuclideanSpace ℝ (Fin 3)) = p1 := rfl
    have hq2_val : (q2 : EuclideanSpace ℝ (Fin 3)) = p2 := rfl
    have hq3_val : (q3 : EuclideanSpace ℝ (Fin 3)) = p3 := rfl
    have hang01 :=
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsLP hq0L hq1L hne_q01
    rw [hq0_val, hq1_val] at hang01
    have hsL_norm : ‖sL.1‖ ≤ 1 :=
      hnorm_le_one_of_p0_p1 sL.1
        (fun h ↦ hsLP (by rw [h]; simp [P])) (fun h ↦ hsLP (by rw [h]; simp [P])) hang01
    have hsL_ne_p2 : sL.1 ≠ p2 := fun h ↦ hsLP (by rw [h]; simp [P])
    have hsR_ne_p2 : sR.1 ≠ p2 := fun h ↦ hsRP (by rw [h]; simp [P])
    have hsR_ne_p3 : sR.1 ≠ p3 := fun h ↦ hsRP (by rw [h]; simp [P])
    have hsR_ne_sL : sR.1 ≠ sL.1 := fun h ↦ hsLR_ne (Subtype.ext h.symm)
    have hang_R_L2 :=
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsRP hsLR_adj.symm hcR_adj.symm
        (fun h ↦ hsL_ne_p2 (congrArg Subtype.val h))
    rw [hq2_val] at hang_R_L2
    have hang_R_32 :=
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsRP hq3R.symm hcR_adj.symm
        hne_q23.symm
    rw [hq2_val, hq3_val] at hang_R_32
    exact ce_p2_angle_contradiction mk3 hmk3_0 hmk3_1 hmk3_2 hmk3_norm_sq hmk3_sub hmk3_eta
      hsqrt3_bounds hp2_def hp3_def hp23 hdist23_lt sL.1 sR.1 hsL_norm hsL_ne_p2 hsR_ne_p2 hsR_ne_p3
      hsR_ne_sL hang_R_L2 hang_R_32

private lemma ce_fermat_tri
    (mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmk3_0 : ∀ x y z : ℝ, mk3 x y z 0 = x)
    (hmk3_1 : ∀ x y z : ℝ, mk3 x y z 1 = y)
    (hmk3_2 : ∀ x y z : ℝ, mk3 x y z 2 = z)
    (hmk3_sub : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      mk3 x₁ y₁ z₁ - mk3 x₂ y₂ z₂ = mk3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂))
    (hmk3_eta : ∀ v : EuclideanSpace ℝ (Fin 3), v = mk3 (v 0) (v 1) (v 2))
    (hsqrt3_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < (174 : ℝ) / 100)
    {p0 p1 p2 f₀ : EuclideanSpace ℝ (Fin 3)}
    (hp0_def : p0 = mk3 (-1) 0 0) (hp1_def : p1 = mk3 1 0 0)
    (hp2_def : p2 = mk3 0 (Real.sqrt 3) 0) (hf0_def : f₀ = mk3 0 (Real.sqrt 3 / 3) 0)
    (hdf₀ : dist f₀ p0 = 2 / Real.sqrt 3 ∧ dist f₀ p1 = 2 / Real.sqrt 3 ∧
      dist f₀ p2 = 2 / Real.sqrt 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    2 * Real.sqrt 3 ≤ dist x p0 + dist x p1 + dist x p2 := by
  let u0 := unitVec f₀ p0
  let u1 := unitVec f₀ p1
  let u2 := unitVec f₀ p2
  have hf0_ne0 : f₀ ≠ p0 := fun h ↦ by
    have := congrArg (· 0) h; norm_num [hf0_def, hp0_def, hmk3_0] at this
  have hf0_ne1 : f₀ ≠ p1 := fun h ↦ by
    have := congrArg (· 0) h; norm_num [hf0_def, hp1_def, hmk3_0] at this
  have hf0_ne2 : f₀ ≠ p2 := fun h ↦ by
    have := congrArg (· 1) h; simp [hf0_def, hp2_def, hmk3_1] at this; linarith [hsqrt3_bounds.1]
  have hu_sum : u0 + u1 + u2 = 0 := by
    have hc0 : (u0 + u1 + u2) 0 = 0 := by
      dsimp only [u0, u1, u2]
      rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, unitVec_eq_smul_sub,
        hdf₀.1, hdf₀.2.1, hdf₀.2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hf0_def, hp0_def, hp1_def, hp2_def, hmk3_0]
      ring
    have hc1 : (u0 + u1 + u2) 1 = 0 := by
      dsimp only [u0, u1, u2]
      rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, unitVec_eq_smul_sub,
        hdf₀.1, hdf₀.2.1, hdf₀.2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hf0_def, hp0_def, hp1_def, hp2_def, hmk3_1]
      ring
    have hc2 : (u0 + u1 + u2) 2 = 0 := by
      dsimp only [u0, u1, u2]
      rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, unitVec_eq_smul_sub,
        hdf₀.1, hdf₀.2.1, hdf₀.2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hf0_def, hp0_def, hp1_def, hp2_def, hmk3_2]
      ring
    have hmk3_zero : mk3 0 0 0 = 0 := by
      have hz := hmk3_sub 0 0 0 0 0 0
      rw [sub_self, sub_zero] at hz
      exact hz.symm
    rw [hmk3_eta (u0 + u1 + u2), hc0, hc1, hc2, hmk3_zero]
  have hproj : ∀ q : EuclideanSpace ℝ (Fin 3), f₀ ≠ q → ⟪q - x, unitVec f₀ q⟫ ≤ dist x q :=
    fun q hfq ↦ (real_inner_le_norm _ _).trans_eq
      (by rw [norm_unitVec hfq, mul_one, dist_comm, dist_eq_norm])
  have h0_le := hproj p0 hf0_ne0
  have h1_le := hproj p1 hf0_ne1
  have h2_le := hproj p2 hf0_ne2
  have hf0_eq : ∀ q : EuclideanSpace ℝ (Fin 3), f₀ ≠ q → ⟪q - f₀, unitVec f₀ q⟫ = dist f₀ q := by
    intro q hfq
    have hsub : q - f₀ = dist f₀ q • unitVec f₀ q := by
      simp only [unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ (dist_pos.mpr hfq).ne', one_smul]
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitVec hfq]; ring
  have hsum_ip : ⟪p0 - x, u0⟫ + ⟪p1 - x, u1⟫ + ⟪p2 - x, u2⟫ = 2 * Real.sqrt 3 := by
    have hsplit : ∀ q u : EuclideanSpace ℝ (Fin 3), ⟪q - x, u⟫ = ⟪q - f₀, u⟫ + ⟪f₀ - x, u⟫ :=
      fun q u ↦ by rw [← inner_add_left, sub_add_sub_cancel]
    rw [hsplit p0 u0, hsplit p1 u1, hsplit p2 u2, hf0_eq p0 hf0_ne0, hf0_eq p1 hf0_ne1,
      hf0_eq p2 hf0_ne2, hdf₀.1, hdf₀.2.1, hdf₀.2.2]
    have hcancel : ⟪f₀ - x, u0⟫ + ⟪f₀ - x, u1⟫ + ⟪f₀ - x, u2⟫ = 0 := by
      rw [← inner_add_right, ← inner_add_right, hu_sum, inner_zero_right]
    have h3 : (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
    have hsum3 : 2 / Real.sqrt 3 + 2 / Real.sqrt 3 + 2 / Real.sqrt 3 = 2 * Real.sqrt 3 := by
      field_simp; linarith [h3]
    linarith
  linarith

private lemma ce_card_eq_one_z0
    (mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmk3_0 : ∀ x y z : ℝ, mk3 x y z 0 = x)
    (hmk3_1 : ∀ x y z : ℝ, mk3 x y z 1 = y)
    (hmk3_2 : ∀ x y z : ℝ, mk3 x y z 2 = z)
    (hmk3_norm_sq : ∀ x y z : ℝ, ‖mk3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (hmk3_sub : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      mk3 x₁ y₁ z₁ - mk3 x₂ y₂ z₂ = mk3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂))
    (hmk3_eta : ∀ v : EuclideanSpace ℝ (Fin 3), v = mk3 (v 0) (v 1) (v 2))
    (hsqrt3_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < (174 : ℝ) / 100)
    {p0 p1 p2 p3 f₀ : EuclideanSpace ℝ (Fin 3)}
    (hp0_def : p0 = mk3 (-1) 0 0) (hp1_def : p1 = mk3 1 0 0)
    (hp2_def : p2 = mk3 0 (Real.sqrt 3) 0)
    (hp3_def : p3 = mk3 0 (Real.sqrt 3 + 1 / 10) (1 / 100))
    (hf0_def : f₀ = mk3 0 (Real.sqrt 3 / 3) 0)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp03 : p0 ≠ p3)
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp23 : p2 ≠ p3)
    (hdist01 : dist p0 p1 = 2) (hdist02 : dist p0 p2 = 2) (hdist12 : dist p1 p2 = 2)
    (hdist03 : 2 < dist p0 p3) (hdist13 : 2 < dist p1 p3) (hdist23_lt : dist p2 p3 < 11 / 100)
    (hdf₀ : dist f₀ p0 = 2 / Real.sqrt 3 ∧ dist f₀ p1 = 2 / Real.sqrt 3 ∧
      dist f₀ p2 = 2 / Real.sqrt 3)
    (hnorm_le_one_of_p0_p1 : ∀ x : EuclideanSpace ℝ (Fin 3),
      x ≠ p0 → x ≠ p1 → ∠ p0 x p1 = 2 * Real.pi / 3 → ‖x‖ ≤ 1)
    (T₁ T : SteinerTree ({p0, p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 3))))
    (hP_card : ({p0, p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 3))).card = 4)
    (hT₁_cost : T₁.cost ≤ 2 * Real.sqrt 3 + dist p2 p3)
    (hopt : T.IsOptimal) (hcand : T.IsCandidateOptimal) (hT_lt4 : T.cost < 4)
    {s_val : EuclideanSpace ℝ (Fin 3)} (hSP_single : T.steinerPoints = {s_val}) :
    s_val 2 = 0 := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2, p3}
  have hs_in_SP : s_val ∈ T.steinerPoints := by rw [hSP_single]; exact Finset.mem_singleton_self _
  let s : ↥T.vertices := ⟨s_val, (T.mem_steinerPoints.mp hs_in_SP).1⟩
  have hsP : s.1 ∉ P := (T.mem_steinerPoints.mp hs_in_SP).2
  let q0 : ↥T.vertices := ⟨p0, T.subset_vertices (by simp)⟩
  let q1 : ↥T.vertices := ⟨p1, T.subset_vertices (by simp)⟩
  let q2 : ↥T.vertices := ⟨p2, T.subset_vertices (by simp)⟩
  let q3 : ↥T.vertices := ⟨p3, T.subset_vertices (by simp)⟩
  have hs_val : (s : EuclideanSpace ℝ (Fin 3)) = s_val := rfl
  have hq0_val : (q0 : EuclideanSpace ℝ (Fin 3)) = p0 := rfl
  have hq1_val : (q1 : EuclideanSpace ℝ (Fin 3)) = p1 := rfl
  have hq2_val : (q2 : EuclideanSpace ℝ (Fin 3)) = p2 := rfl
  have hq3_val : (q3 : EuclideanSpace ℝ (Fin 3)) = p3 := rfl
  have hne_q01 : q0 ≠ q1 := fun h ↦ hp01 (congrArg Subtype.val h)
  have hne_q02 : q0 ≠ q2 := fun h ↦ hp02 (congrArg Subtype.val h)
  have hne_q03 : q0 ≠ q3 := fun h ↦ hp03 (congrArg Subtype.val h)
  have hne_q12 : q1 ≠ q2 := fun h ↦ hp12 (congrArg Subtype.val h)
  have hne_q13 : q1 ≠ q3 := fun h ↦ hp13 (congrArg Subtype.val h)
  have hne_q23 : q2 ≠ q3 := fun h ↦ hp23 (congrArg Subtype.val h)
  have hs_ne_q0 : s ≠ q0 := fun h ↦ hsP (by rw [h, hq0_val]; simp [P])
  have hs_ne_q1 : s ≠ q1 := fun h ↦ hsP (by rw [h, hq1_val]; simp [P])
  have hs_ne_q2 : s ≠ q2 := fun h ↦ hsP (by rw [h, hq2_val]; simp [P])
  have hs_ne_q3 : s ≠ q3 := fun h ↦ hsP (by rw [h, hq3_val]; simp [P])
  have hN_sub_P : T.graph.neighborFinset s ⊆ {q0, q1, q2, q3} := by
    intro z hz
    have hadj_z := (T.graph.mem_neighborFinset _ _).mp hz
    by_cases hzP : z.1 ∈ P
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with h | h | h | h
      · rw [(Subtype.ext h : z = q0)]; exact Finset.mem_insert_self q0 _
      · rw [(Subtype.ext h : z = q1)]; exact Finset.mem_insert_of_mem (mem3_1 q1 q2 q3)
      · rw [(Subtype.ext h : z = q2)]; exact Finset.mem_insert_of_mem (mem3_2 q1 q2 q3)
      · rw [(Subtype.ext h : z = q3)]; exact Finset.mem_insert_of_mem (mem3_3 q1 q2 q3)
    · have hsp : z.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨z.2, hzP⟩
      rw [hSP_single, Finset.mem_singleton] at hsp
      exact (T.graph.ne_of_adj hadj_z (Subtype.ext hsp : z = s).symm).elim
  have hN_card3 : (T.graph.neighborFinset s).card = 3 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hcand.2 s hsP
  have hq3_not_N : q3 ∉ T.graph.neighborFinset s := by
    intro hq3N
    have hnot_all4 : ¬ ({q0, q1, q2, q3} : Finset ↥T.vertices) ⊆ T.graph.neighborFinset s := by
      intro hsub4
      have hc4 := card_quad_of_ne hne_q01 hne_q02 hne_q03 hne_q12 hne_q13 hne_q23
      have := Finset.card_le_card hsub4; omega
    have hex_miss : q0 ∉ T.graph.neighborFinset s ∨ q1 ∉ T.graph.neighborFinset s ∨
        q2 ∉ T.graph.neighborFinset s := by
      by_contra! hall3; apply hnot_all4; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl; exacts [hall3.1, hall3.2.1, hall3.2.2, hq3N]
    have hmiss_edge : ∀ r : ↥T.vertices, r ∉ T.graph.neighborFinset s →
        ∃ w : ↥T.vertices, w.1 ∈ P ∧ w ≠ r ∧ T.graph.Adj r w := by
      intro r hr_not
      have hV2 : 2 ≤ T.vertices.card :=
        (by rw [hP_card]; decide : 2 ≤ P.card).trans (Finset.card_le_card T.subset_vertices)
      have hpos_r : 0 < (T.graph.neighborFinset r).card := by
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact T.one_le_vertexDegree_of_two_le_card hV2 r
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hpos_r
      have hrw : T.graph.Adj r w := (T.graph.mem_neighborFinset _ _).mp hw_mem
      have hws : w ≠ s :=
        fun h ↦ hr_not ((T.graph.mem_neighborFinset _ _).mpr (by rw [← h]; exact hrw.symm))
      have hwP : w.1 ∈ P := by
        by_contra hw_notP
        have hsp : w.1 ∈ T.steinerPoints := T.mem_steinerPoints.mpr ⟨w.2, hw_notP⟩
        rw [hSP_single, Finset.mem_singleton] at hsp
        exact hws (Subtype.ext hsp)
      exact ⟨w, hwP, T.graph.ne_of_adj hrw.symm, hrw⟩
    rcases hex_miss with hq0_not | hq1_not | hq2_not
    · have hN_eq : T.graph.neighborFinset s = {q1, q2, q3} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
          (by rw [card_triple_of_ne hne_q12 hne_q13 hne_q23, hN_card3])
        have hz4 := hN_sub_P hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
        rcases hz4 with rfl | rfl | rfl | rfl
        exacts [(hq0_not hz).elim, mem3_1 q1 q2 q3, mem3_2 q1 q2 q3, mem3_3 q1 q2 q3]
      obtain ⟨w, hwP, hwr, hq0w⟩ := hmiss_edge q0 hq0_not
      have hdist_q0w : 2 ≤ dist q0.1 w.1 := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with hw | hw | hw | hw
        · exact (hwr (Subtype.ext hw)).elim
        · rw [hq0_val, hw]; linarith [hdist01]
        · rw [hq0_val, hw]; linarith [hdist02]
        · rw [hq0_val, hw]; linarith [hdist03]
      have hs1 : T.graph.Adj s q1 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_1 _ _ _)
      have hs2 : T.graph.Adj s q2 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_2 _ _ _)
      let E3 : Finset (Sym2 ↥T.vertices) := {s(s, q1), s(s, q2), s(q0, w)}
      have hE3_sub : E3 ⊆ T.graph.edgeFinset := by
        intro e he; simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        exacts [T.graph.mem_edgeFinset.mpr hs1, T.graph.mem_edgeFinset.mpr hs2,
          T.graph.mem_edgeFinset.mpr hq0w]
      have hs_ne_w : s ≠ w := fun h ↦ hsP (by rw [h]; exact hwP)
      have hn1 : s(s, q1) ∉ ({s(s, q2), s(q0, w)} : Finset _) := by
        simp [hne_q12, hs_ne_q2, hs_ne_q0, hs_ne_w]
      have hn2 : s(s, q2) ∉ ({s(q0, w)} : Finset _) := by simp [hs_ne_q0, hs_ne_w]
      have hge4 : 4 ≤ T.cost := by
        calc (4 : ℝ) ≤ (dist q1.1 s.1 + dist s.1 q2.1) + dist q0.1 w.1 := by
              rw [hq1_val, hq2_val]
              linarith [dist_triangle p1 s.1 p2, hdist12, hdist_q0w]
          _ = ∑ e ∈ E3, edgeLength (Subtype.val : ↥T.vertices → _) e := by
              simp only [E3]; rw [Finset.sum_insert hn1, Finset.sum_insert hn2,
                Finset.sum_singleton]
              simp only [edgeLength_mk, dist_comm s.1 q1.1]; ring
          _ ≤ T.cost := (Finset.sum_le_sum_of_subset_of_nonneg hE3_sub
              fun e _ _ ↦ edgeLength_nonneg _ e).trans_eq T.cost_eq_sum.symm
      linarith
    · have hN_eq : T.graph.neighborFinset s = {q0, q2, q3} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
          (by rw [card_triple_of_ne hne_q02 hne_q03 hne_q23, hN_card3])
        have hz4 := hN_sub_P hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
        rcases hz4 with rfl | rfl | rfl | rfl
        exacts [mem3_1 q0 q2 q3, (hq1_not hz).elim, mem3_2 q0 q2 q3, mem3_3 q0 q2 q3]
      obtain ⟨w, hwP, hwr, hq1w⟩ := hmiss_edge q1 hq1_not
      have hdist_q1w : 2 ≤ dist q1.1 w.1 := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with hw | hw | hw | hw
        · rw [hq1_val, hw, dist_comm p1 p0]; linarith [hdist01]
        · exact (hwr (Subtype.ext hw)).elim
        · rw [hq1_val, hw]; linarith [hdist12]
        · rw [hq1_val, hw]; linarith [hdist13]
      have hs0 : T.graph.Adj s q0 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_1 _ _ _)
      have hs2 : T.graph.Adj s q2 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_2 _ _ _)
      let E3 : Finset (Sym2 ↥T.vertices) := {s(s, q0), s(s, q2), s(q1, w)}
      have hE3_sub : E3 ⊆ T.graph.edgeFinset := by
        intro e he; simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        exacts [T.graph.mem_edgeFinset.mpr hs0, T.graph.mem_edgeFinset.mpr hs2,
          T.graph.mem_edgeFinset.mpr hq1w]
      have hs_ne_w : s ≠ w := fun h ↦ hsP (by rw [h]; exact hwP)
      have hn1 : s(s, q0) ∉ ({s(s, q2), s(q1, w)} : Finset _) := by
        simp [hne_q02, hs_ne_q2, hs_ne_q1, hs_ne_w]
      have hn2 : s(s, q2) ∉ ({s(q1, w)} : Finset _) := by simp [hs_ne_q1, hs_ne_w]
      have hge4 : 4 ≤ T.cost := by
        calc (4 : ℝ) ≤ (dist q0.1 s.1 + dist s.1 q2.1) + dist q1.1 w.1 := by
              rw [hq0_val, hq2_val]
              linarith [dist_triangle p0 s.1 p2, hdist02, hdist_q1w]
          _ = ∑ e ∈ E3, edgeLength (Subtype.val : ↥T.vertices → _) e := by
              simp only [E3]; rw [Finset.sum_insert hn1, Finset.sum_insert hn2,
                Finset.sum_singleton]
              simp only [edgeLength_mk, dist_comm s.1 q0.1]; ring
          _ ≤ T.cost := (Finset.sum_le_sum_of_subset_of_nonneg hE3_sub
              fun e _ _ ↦ edgeLength_nonneg _ e).trans_eq T.cost_eq_sum.symm
      linarith
    · have hN_eq : T.graph.neighborFinset s = {q0, q1, q3} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
          (by rw [card_triple_of_ne hne_q01 hne_q03 hne_q13, hN_card3])
        have hz4 := hN_sub_P hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
        rcases hz4 with rfl | rfl | rfl | rfl
        exacts [mem3_1 q0 q1 q3, mem3_2 q0 q1 q3, (hq2_not hz).elim, mem3_3 q0 q1 q3]
      have hs0 : T.graph.Adj s q0 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_1 _ _ _)
      have hs1 : T.graph.Adj s q1 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_2 _ _ _)
      have hs3 : T.graph.Adj s q3 :=
        (T.graph.mem_neighborFinset _ _).mp (by rw [hN_eq]; exact mem3_3 _ _ _)
      have hang01 := T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsP hs0 hs1 hne_q01
      rw [hq0_val, hq1_val] at hang01
      have hs_norm : ‖s.1‖ ≤ 1 :=
        hnorm_le_one_of_p0_p1 s.1 (fun h ↦ hsP (by rw [h]; simp [P]))
          (fun h ↦ hsP (by rw [h]; simp [P])) hang01
      obtain ⟨hs_1, hs_2⟩ := ce_coords_le_one mk3 hmk3_norm_sq hmk3_eta s_val
        (by rwa [hs_val] at hs_norm)
      have hs_repr : s_val = mk3 (s_val 0) (s_val 1) (s_val 2) := hmk3_eta s_val
      have hdist_s_p3_gt : dist s.1 p2 < dist s.1 p3 := by
        rw [hs_val, dist_comm s_val p2, dist_comm s_val p3, dist_eq_norm, dist_eq_norm,
          ← Real.sqrt_sq (norm_nonneg (p2 - s_val)), ← Real.sqrt_sq (norm_nonneg (p3 - s_val))]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        conv_lhs => rw [hp2_def, hs_repr, hmk3_sub, hmk3_norm_sq]
        conv_rhs => rw [hp3_def, hs_repr, hmk3_sub, hmk3_norm_sq]
        have hdiff_lin :
            (0 - s_val 0) ^ 2 + (Real.sqrt 3 + 1 / 10 - s_val 1) ^ 2 + (1 / 100 - s_val 2) ^ 2 -
            ((0 - s_val 0) ^ 2 + (Real.sqrt 3 - s_val 1) ^ 2 + (0 - s_val 2) ^ 2) =
            (1 / 5) * (Real.sqrt 3 - s_val 1) + (101 / 10000 - (1 / 50) * s_val 2) := by ring
        linarith [hdiff_lin, hsqrt3_bounds.1, hs_1, hs_2]
      have hfermat_tri : 2 * Real.sqrt 3 ≤ dist s.1 p0 + dist s.1 p1 + dist s.1 p2 :=
        ce_fermat_tri mk3 hmk3_0 hmk3_1 hmk3_2 hmk3_sub hmk3_eta hsqrt3_bounds
          hp0_def hp1_def hp2_def hf0_def hdf₀ s.1
      obtain ⟨w, hwP, hwr, hq2w⟩ := hmiss_edge q2 hq2_not
      have hdist_q2w : dist p2 p3 ≤ dist q2.1 w.1 := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hwP
        rcases hwP with hw | hw | hw | hw
        · rw [hq2_val, hw, dist_comm p2 p0]; linarith [hdist02, hdist23_lt]
        · rw [hq2_val, hw, dist_comm p2 p1]; linarith [hdist12, hdist23_lt]
        · exact (hwr (Subtype.ext hw)).elim
        · rw [hq2_val, hw]
      let E4 : Finset (Sym2 ↥T.vertices) := {s(s, q0), s(s, q1), s(s, q3), s(q2, w)}
      have hE4_sub : E4 ⊆ T.graph.edgeFinset := by
        intro e he; simp only [E4, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        exacts [T.graph.mem_edgeFinset.mpr hs0, T.graph.mem_edgeFinset.mpr hs1,
          T.graph.mem_edgeFinset.mpr hs3, T.graph.mem_edgeFinset.mpr hq2w]
      have hs_ne_w : s ≠ w := fun h ↦ hsP (by rw [h]; exact hwP)
      have hn1 : s(s, q0) ∉ ({s(s, q1), s(s, q3), s(q2, w)} : Finset _) := by
        simp [hne_q01, hne_q03, hs_ne_q1, hs_ne_q3, hs_ne_q2, hs_ne_w]
      have hn2 : s(s, q1) ∉ ({s(s, q3), s(q2, w)} : Finset _) := by
        simp [hne_q13, hs_ne_q3, hs_ne_q2, hs_ne_w]
      have hn3 : s(s, q3) ∉ ({s(q2, w)} : Finset _) := by simp [hs_ne_q2, hs_ne_w]
      have hgt_T₁ : 2 * Real.sqrt 3 + dist p2 p3 < T.cost := by
        calc 2 * Real.sqrt 3 + dist p2 p3
            < (dist s.1 p0 + dist s.1 p1 + dist s.1 p3) + dist q2.1 w.1 := by
              linarith [hfermat_tri, hdist_s_p3_gt, hdist_q2w]
          _ = ∑ e ∈ E4, edgeLength (Subtype.val : ↥T.vertices → _) e := by
              simp only [E4]
              rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
                Finset.sum_singleton]
              simp only [edgeLength_mk, hq0_val, hq1_val, hq3_val]; ring
          _ ≤ T.cost := (Finset.sum_le_sum_of_subset_of_nonneg hE4_sub
              fun e _ _ ↦ edgeLength_nonneg _ e).trans_eq T.cost_eq_sum.symm
      exact not_lt_of_ge (hopt.1 T₁) (hT₁_cost.trans_lt hgt_T₁)
  have hN_eq_012 : T.graph.neighborFinset s = {q0, q1, q2} := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
      (by rw [card_triple_of_ne hne_q01 hne_q02 hne_q12, hN_card3])
    have hz4 := hN_sub_P hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
    rcases hz4 with rfl | rfl | rfl | rfl
    exacts [mem3_1 q0 q1 q2, mem3_2 q0 q1 q2, mem3_3 q0 q1 q2, (hq3_not_N hz).elim]
  obtain ⟨α, _, hα_zero, _, hα_eq⟩ := T.exists_pos_neighbor_combo_of_isCandidateOptimal hcand hsP
  have hsub_eq : ∑ z ∈ T.graph.neighborFinset s, α z • (z : EuclideanSpace ℝ (Fin 3)) =
      (s : EuclideanSpace ℝ (Fin 3)) := by
    rw [← hα_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    rw [hα_zero z (fun h ↦ hz ((T.graph.mem_neighborFinset _ _).mpr h)), zero_smul]
  rw [hN_eq_012, Finset.sum_insert
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_q01, hne_q02⟩),
    Finset.sum_pair hne_q12, hs_val, hq0_val, hq1_val, hq2_val] at hsub_eq
  have hz2 := congrArg (· 2) hsub_eq.symm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0_def, hp1_def, hp2_def, hmk3_2,
    mul_zero, add_zero] at hz2
  exact hz2

/-- **Counterexample to Literal Unconditional Lemma 3.2 and Corollary 3.3
(`arxiv.tex:253-258, 276-278`)**:
in `ℝ^3` (`EuclideanSpace ℝ (Fin 3)`), on the `4` affinely independent terminals
`P = {(-1, 0, 0), (1, 0, 0), (0, √3, 0), (0, √3 + 1/10, 1/100)}` (which vary in every coordinate
`i ∈ {0, 1, 2}` and span `ℝ^3`), every optimal Steiner tree `T` has a nonempty set of Steiner
points, and **every** Steiner point `s ∈ T.steinerPoints` satisfies `s 2 = 0 = min_{p ∈ P} p 2` and
`s ∉ intrinsicInterior ℝ (convexHull ℝ (P : Set _))`. -/
theorem lem_3_2_and_cor_3_3_counterexample_nonfull_tetrahedron :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty),
      P.card = 4 ∧
      AffineIndependent ℝ (Subtype.val : ↥P → EuclideanSpace ℝ (Fin 3)) ∧
      (∀ i : Fin 3, ∃ p ∈ P, ∃ q ∈ P, p i ≠ q i) ∧
      (∃ T : SteinerTree P, T.IsOptimal) ∧
      ∀ T : SteinerTree P, T.IsOptimal →
        T.steinerPoints.Nonempty ∧
        ∀ s ∈ T.steinerPoints,
          s 2 = P.inf' hP (fun p ↦ p 2) ∧
          s ∉ intrinsicInterior ℝ (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  obtain ⟨mk3, hmk3_0, hmk3_1, hmk3_2, hmk3_norm_sq, hmk3_sub, hmk3_eta⟩ :
      ∃ mk3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ x y z : ℝ, mk3 x y z 0 = x) ∧
        (∀ x y z : ℝ, mk3 x y z 1 = y) ∧
        (∀ x y z : ℝ, mk3 x y z 2 = z) ∧
        (∀ x y z : ℝ, ‖mk3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) ∧
        (∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
          mk3 x₁ y₁ z₁ - mk3 x₂ y₂ z₂ = mk3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂)) ∧
        (∀ v : EuclideanSpace ℝ (Fin 3), v = mk3 (v 0) (v 1) (v 2)) := by
    refine ⟨fun x y z ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z],
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩
    · intro x y z
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    · intro x₁ y₁ z₁ x₂ y₂ z₂
      ext i; fin_cases i <;> rfl
    · intro v
      ext i; fin_cases i <;> rfl
  have hsqrt3_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < (174 : ℝ) / 100 := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let p0 := mk3 (-1) 0 0
  let p1 := mk3 1 0 0
  let p2 := mk3 0 (Real.sqrt 3) 0
  let p3 := mk3 0 (Real.sqrt 3 + 1 / 10) (1 / 100)
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg (· 0) h; norm_num [p0, p1, hmk3_0] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by have := congrArg (· 0) h; norm_num [p0, p2, hmk3_0] at this
  have hp03 : p0 ≠ p3 := fun h ↦ by have := congrArg (· 0) h; norm_num [p0, p3, hmk3_0] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by have := congrArg (· 0) h; norm_num [p1, p2, hmk3_0] at this
  have hp13 : p1 ≠ p3 := fun h ↦ by have := congrArg (· 0) h; norm_num [p1, p3, hmk3_0] at this
  have hp23 : p2 ≠ p3 := fun h ↦ by have := congrArg (· 2) h; norm_num [p2, p3, hmk3_2] at this
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2, p3}
  have hP_ne : P.Nonempty := ⟨p0, by simp [P]⟩
  have hP_card : P.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hp01, hp02, hp03]),
      Finset.card_insert_of_notMem (by simp [hp12, hp13]),
      Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
  have hdist01 : dist p0 p1 = 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hmk3_sub, hmk3_norm_sq,
      show (-1 - 1) ^ 2 + (0 - 0) ^ 2 + (0 - 0 : ℝ) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdist02 : dist p0 p2 = 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hmk3_sub, hmk3_norm_sq]
    have : (-1 - 0) ^ 2 + (0 - Real.sqrt 3) ^ 2 + (0 - 0 : ℝ) ^ 2 = 2 ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [this, Real.sqrt_sq (by norm_num)]
  have hdist12 : dist p1 p2 = 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hmk3_sub, hmk3_norm_sq]
    have : (1 - 0) ^ 2 + (0 - Real.sqrt 3) ^ 2 + (0 - 0 : ℝ) ^ 2 = 2 ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [this, Real.sqrt_sq (by norm_num)]
  have hdist03 : 2 < dist p0 p3 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [hmk3_sub, hmk3_norm_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsqrt3_bounds.1]
  have hdist13 : 2 < dist p1 p3 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [hmk3_sub, hmk3_norm_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsqrt3_bounds.1]
  have hdist23_lt : dist p2 p3 < 11 / 100 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 100),
      ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [hmk3_sub, hmk3_norm_sq]
    norm_num
  let f₀ := mk3 0 (Real.sqrt 3 / 3) 0
  have hdf₀ : dist f₀ p0 = 2 / Real.sqrt 3 ∧ dist f₀ p1 = 2 / Real.sqrt 3 ∧
      dist f₀ p2 = 2 / Real.sqrt 3 := by
    have hpos : 0 < 2 / Real.sqrt 3 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_eq_norm, ← Real.sqrt_sq hpos.le, ← Real.sqrt_sq (norm_nonneg _)]
      congr 1; rw [hmk3_sub, hmk3_norm_sq, div_pow, hsq3]; nlinarith [hsq3]
    · rw [dist_eq_norm, ← Real.sqrt_sq hpos.le, ← Real.sqrt_sq (norm_nonneg _)]
      congr 1; rw [hmk3_sub, hmk3_norm_sq, div_pow, hsq3]; nlinarith [hsq3]
    · rw [dist_eq_norm, ← Real.sqrt_sq hpos.le, ← Real.sqrt_sq (norm_nonneg _)]
      congr 1; rw [hmk3_sub, hmk3_norm_sq, div_pow, hsq3]; nlinarith [hsq3]
  have hex_T₁ : ∃ T₁ : SteinerTree P, T₁.cost ≤ 2 * Real.sqrt 3 + dist p2 p3 := by
    let g_fn : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![p0, p1, p2, p3, f₀]
    let E₁ : Finset (Sym2 (Fin 5)) := {s(0, 4), s(1, 4), s(2, 4), s(2, 3)}
    let H₁ : _root_.SimpleGraph (Fin 5) :=
      _root_.SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin 5)))
    have hH₁_conn : H₁.Connected := by
      have hadj : ∀ i j : Fin 5, i ≠ j → s(i, j) ∈ E₁ → H₁.Adj i j :=
        fun i j hij hm ↦ (_root_.SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr hm, hij⟩
      have hr4 : ∀ i : Fin 5, H₁.Reachable 4 i := by
        intro i; fin_cases i
        · exact (hadj 4 0 (by decide) (by rw [Sym2.eq_swap]; simp [E₁])).reachable
        · exact (hadj 4 1 (by decide) (by rw [Sym2.eq_swap]; simp [E₁])).reachable
        · exact (hadj 4 2 (by decide) (by rw [Sym2.eq_swap]; simp [E₁])).reachable
        · exact (hadj 4 2 (by decide) (by rw [Sym2.eq_swap]; simp [E₁])).reachable.trans
            (hadj 2 3 (by decide) (by simp [E₁])).reachable
        · exact _root_.SimpleGraph.Reachable.refl 4
      exact { preconnected := fun a b ↦ (hr4 a).symm.trans (hr4 b), nonempty := ⟨4⟩ }
    have hgP : ∀ p ∈ P, ∃ i : Fin 5, g_fn i = p := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨T₁, _, hT₁_le⟩ := exists_steinerTree_le_edge_sum H₁ hH₁_conn g_fn hgP
    have hH₁_sub : ∀ (inst : Fintype H₁.edgeSet),
        @_root_.SimpleGraph.edgeFinset _ H₁ inst ⊆ E₁ :=
      fun inst e he ↦ by
        induction e using Sym2.ind with | _ i j =>
          rw [@_root_.SimpleGraph.mem_edgeFinset _ H₁ s(i, j) inst] at he
          exact Finset.mem_coe.mp ((_root_.SimpleGraph.fromEdgeSet_adj _).mp he).1
    refine ⟨T₁, (hT₁_le.trans (Finset.sum_le_sum_of_subset_of_nonneg (hH₁_sub _)
      fun e _ _ ↦ edgeLength_nonneg g_fn e)).trans_eq ?_⟩
    calc ∑ e ∈ E₁, edgeLength g_fn e
        = dist p0 f₀ + dist p1 f₀ + dist p2 f₀ + dist p2 p3 := by
          dsimp only [E₁]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [edgeLength_mk, g_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
      _ = 2 * Real.sqrt 3 + dist p2 p3 := by
          rw [dist_comm p0 f₀, dist_comm p1 f₀, dist_comm p2 f₀, hdf₀.1, hdf₀.2.1, hdf₀.2.2]
          have h3 : (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 :=
            (Real.mul_self_sqrt (by norm_num)).symm
          field_simp
          linarith [h3]
  obtain ⟨T₁, hT₁_cost⟩ := hex_T₁
  have hT₁_lt_four : T₁.cost < 4 := by linarith [hT₁_cost, hsqrt3_bounds.2, hdist23_lt]
  have haff : AffineIndependent ℝ (Subtype.val : ↥P → EuclideanSpace ℝ (Fin 3)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0] at hw_vsub
    have hsum0 : ∑ q : ↥P, w q • (q : EuclideanSpace ℝ (Fin 3)) = 0 := by
      simpa [Finset.weightedVSubOfPoint_apply] using hw_vsub
    let q0 : ↥P := ⟨p0, by simp [P]⟩
    let q1 : ↥P := ⟨p1, by simp [P]⟩
    let q2 : ↥P := ⟨p2, by simp [P]⟩
    let q3 : ↥P := ⟨p3, by simp [P]⟩
    have huniv : (Finset.univ : Finset ↥P) = {q0, q1, q2, q3} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff, q0, q1, q2, q3]
      simpa [P] using hx
    have hne01 : q0 ≠ q1 := fun h ↦ hp01 (congrArg Subtype.val h)
    have hne02 : q0 ≠ q2 := fun h ↦ hp02 (congrArg Subtype.val h)
    have hne03 : q0 ≠ q3 := fun h ↦ hp03 (congrArg Subtype.val h)
    have hne12 : q1 ≠ q2 := fun h ↦ hp12 (congrArg Subtype.val h)
    have hne13 : q1 ≠ q3 := fun h ↦ hp13 (congrArg Subtype.val h)
    have hne23 : q2 ≠ q3 := fun h ↦ hp23 (congrArg Subtype.val h)
    change ∑ q ∈ (Finset.univ : Finset ↥P), w q = 0 at hw_sum
    change ∑ q ∈ (Finset.univ : Finset ↥P), w q • (q : EuclideanSpace ℝ (Fin 3)) = 0 at hsum0
    rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton] at hw_sum hsum0
    have hc0 := congrArg (· 0) hsum0
    have hc1 := congrArg (· 1) hsum0
    have hc2 := congrArg (· 2) hsum0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      q0, q1, q2, q3, p0, p1, p2, p3, hmk3_0, hmk3_1, hmk3_2] at hc0 hc1 hc2
    have hw3 : w q3 = 0 := by linarith
    have hw2 : w q2 = 0 := by rw [hw3] at hc1; nlinarith [hsqrt3_bounds.1]
    have hw1 : w q1 = 0 := by linarith
    have hw0 : w q0 = 0 := by linarith
    intro q
    have hq_mem : q ∈ ({q0, q1, q2, q3} : Finset ↥P) := huniv ▸ Finset.mem_univ q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl <;> simp [hw0, hw1, hw2, hw3]
  have hvary : ∀ i : Fin 3, ∃ p ∈ P, ∃ q ∈ P, p i ≠ q i := by
    intro i; fin_cases i
    · exact ⟨p0, by simp [P], p1, by simp [P], by dsimp; simp only [p0, p1, hmk3_0]; norm_num⟩
    · exact ⟨p0, by simp [P], p2, by simp [P], by
        dsimp; simp only [p0, p2, hmk3_1]; linarith [hsqrt3_bounds.1]⟩
    · exact ⟨p0, by simp [P], p3, by simp [P], by dsimp; simp only [p0, p3, hmk3_2]; norm_num⟩
  refine ⟨P, hP_ne, hP_card, haff, hvary, exists_isOptimal_steinerTree hP_ne, fun T hopt ↦ ?_⟩
  have hT_lt4 : T.cost < 4 := (hopt.1 T₁).trans_lt hT₁_lt_four
  have hcand : T.IsCandidateOptimal := hopt.isCandidateOptimal hP_ne
  have hcard_le2 : T.steinerPoints.card ≤ 2 := by
    have := T.card_steinerPoints_le_of_isOptimal (by rw [hP_card]; decide) hopt
    rw [hP_card] at this; exact this
  -- Step A: T.steinerPoints.card ≠ 0 (every spanning tree on P has cost ≥ 4)
  have hcard_ne0 : T.steinerPoints.card ≠ 0 := by
    intro h0
    have hV_eq : T.vertices = P := by
      have h1 := T.card_vertices_eq_add
      rw [h0, add_zero] at h1
      exact (Finset.eq_of_subset_of_card_le T.subset_vertices h1.le).symm
    have hedge_card : T.graph.edgeFinset.card = 3 := by
      have := T.isTree.card_edgeFinset
      have hcard_V : Fintype.card ↥T.vertices = 4 := by rw [Fintype.card_coe, hV_eq, hP_card]
      omega
    let e23 : Sym2 ↥T.vertices :=
      s(⟨p2, T.subset_vertices (by simp [P])⟩, ⟨p3, T.subset_vertices (by simp [P])⟩)
    have hother_ge2 : ∀ e ∈ T.graph.edgeFinset.erase e23,
        2 ≤ edgeLength (Subtype.val : ↥T.vertices → EuclideanSpace ℝ (Fin 3)) e := by
      intro e he
      obtain ⟨hne23, he_in⟩ := Finset.mem_erase.mp he
      rw [_root_.SimpleGraph.mem_edgeFinset] at he_in
      induction e using Sym2.ind with
      | _ u v =>
        have huP : (u : EuclideanSpace ℝ (Fin 3)) ∈ P := hV_eq.le u.2
        have hvP : (v : EuclideanSpace ℝ (Fin 3)) ∈ P := hV_eq.le v.2
        have huv_ne : (u : EuclideanSpace ℝ (Fin 3)) ≠ (v : EuclideanSpace ℝ (Fin 3)) :=
          fun h ↦ T.graph.ne_of_adj he_in (Subtype.ext h)
        have hnot_pair : ¬ ((u.1 = p2 ∧ v.1 = p3) ∨ (u.1 = p3 ∧ v.1 = p2)) := by
          rintro (⟨hu2, hv3⟩ | ⟨hu3, hv2⟩)
          · exact hne23 (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu2, Subtype.ext hv3⟩))
          · exact hne23 (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hu3, Subtype.ext hv2⟩))
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP hvP
        simp only [edgeLength_mk]
        rcases huP with hu | hu | hu | hu <;> rcases hvP with hv | hv | hv | hv
        all_goals rw [hu, hv] at huv_ne hnot_pair ⊢
        all_goals try exact (huv_ne rfl).elim
        all_goals try exact (hnot_pair (Or.inl ⟨rfl, rfl⟩)).elim
        all_goals try exact (hnot_pair (Or.inr ⟨rfl, rfl⟩)).elim
        all_goals first | linarith [hdist01, hdist02, hdist12, hdist03, hdist13] |
          (rw [dist_comm]; linarith [hdist01, hdist02, hdist12, hdist03, hdist13])
    have her_card : 2 ≤ (T.graph.edgeFinset.erase e23).card := by
      have := Finset.pred_card_le_card_erase (s := T.graph.edgeFinset) (a := e23)
      omega
    have hcost_ge4 : 4 ≤ T.cost := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ ((T.graph.edgeFinset.erase e23).card : ℝ) * 2 := by
            have : (2 : ℝ) ≤ ((T.graph.edgeFinset.erase e23).card : ℝ) := by
              exact_mod_cast her_card
            linarith
        _ = ∑ _ ∈ T.graph.edgeFinset.erase e23, (2 : ℝ) := by simp
        _ ≤ ∑ e ∈ T.graph.edgeFinset.erase e23,
              edgeLength (Subtype.val : ↥T.vertices → _) e := Finset.sum_le_sum hother_ge2
        _ ≤ T.cost := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun e _ _ ↦ edgeLength_nonneg _ e).trans_eq T.cost_eq_sum.symm
    linarith
  -- Helper: if ∠ p0 s p1 = 2π / 3, then ‖s‖ ≤ 1
  have hnorm_le_one_of_p0_p1 : ∀ x : EuclideanSpace ℝ (Fin 3),
      x ≠ p0 → x ≠ p1 → ∠ p0 x p1 = 2 * Real.pi / 3 → ‖x‖ ≤ 1 := by
    intro x hx0 hx1 hang
    let u0 := unitVec x p0
    let u1 := unitVec x p1
    have hinner : ⟪u0, u1⟫ = -(1 / 2) := by
      rw [inner_unitVec_eq_cos_angle hx0 hx1, hang,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hp0_sub : p0 - x = dist x p0 • u0 := by
      simp only [u0, unitVec_eq_smul_sub, smul_smul,
        mul_inv_cancel₀ (dist_pos.mpr hx0).ne', one_smul]
    have hp1_sub : p1 - x = dist x p1 • u1 := by
      simp only [u1, unitVec_eq_smul_sub, smul_smul,
        mul_inv_cancel₀ (dist_pos.mpr hx1).ne', one_smul]
    have h4 : ‖p0 - p1‖ ^ 2 = 4 := by rw [← dist_eq_norm, hdist01]; norm_num
    have hdiff_law : ‖p0 - p1‖ ^ 2 =
        dist x p0 ^ 2 + dist x p0 * dist x p1 + dist x p1 ^ 2 := by
      have : p0 - p1 = (p0 - x) - (p1 - x) := by abel
      rw [this, hp0_sub, hp1_sub, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg dist_nonneg,
        norm_unitVec hx0, norm_unitVec hx1,
        real_inner_smul_left, real_inner_smul_right, hinner]
      ring
    have hpara : dist x p0 ^ 2 + dist x p1 ^ 2 = 2 + 2 * ‖x‖ ^ 2 := by
      rw [dist_comm x p0, dist_comm x p1, dist_eq_norm, dist_eq_norm]
      have hp0_add_p1 : p0 + p1 = 0 := by
        ext i; fin_cases i <;> simp [p0, p1, hmk3_0, hmk3_1, hmk3_2]
      have hp1_neg : p1 = -p0 :=
        eq_neg_of_add_eq_zero_left ((add_comm p1 p0).trans hp0_add_p1)
      have hp0_norm : ‖p0‖ ^ 2 = 1 := by rw [hmk3_norm_sq]; norm_num
      rw [hp1_neg, show -p0 - x = -(p0 + x) by abel, norm_neg, norm_sub_sq_real, norm_add_sq_real,
        hp0_norm]
      ring
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by
      have hnn : 0 ≤ dist x p0 * dist x p1 := mul_nonneg dist_nonneg dist_nonneg
      linarith [h4, hdiff_law, hpara, hnn]
    by_contra! hgt
    have hgt_sq : 1 ^ 2 < ‖x‖ ^ 2 :=
      pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0)
    linarith [hx_sq, hgt_sq]
  -- Step B: T.steinerPoints.card ≠ 2
  have hcard_ne2 : T.steinerPoints.card ≠ 2 :=
    ce_card_ne_two mk3 hmk3_0 hmk3_1 hmk3_2 hmk3_norm_sq hmk3_sub hmk3_eta hsqrt3_bounds
      rfl rfl hp01 hp02 hp03 hp12 hp13 hp23 hdist02 hdist12 hdist03 hdist13 hdist23_lt
      hnorm_le_one_of_p0_p1 T hP_card hcand hT_lt4
  -- Step C: Hence T.steinerPoints.card = 1!
  have hcard_eq1 : T.steinerPoints.card = 1 := by omega
  obtain ⟨s_val, hSP_single⟩ := Finset.card_eq_one.mp hcard_eq1
  have hs_in_SP : s_val ∈ T.steinerPoints := by rw [hSP_single]; exact Finset.mem_singleton_self _
  refine ⟨⟨s_val, hs_in_SP⟩, fun s' hs'_mem ↦ ?_⟩
  have hs'_eq : s' = s_val := Finset.mem_singleton.mp (by rwa [hSP_single] at hs'_mem)
  subst s'
  have hs_z0 : s_val 2 = 0 :=
    ce_card_eq_one_z0 mk3 hmk3_0 hmk3_1 hmk3_2 hmk3_norm_sq hmk3_sub hmk3_eta hsqrt3_bounds
      rfl rfl rfl rfl rfl hp01 hp02 hp03 hp12 hp13 hp23 hdist01 hdist02 hdist12 hdist03 hdist13
      hdist23_lt hdf₀ hnorm_le_one_of_p0_p1 T₁ T hP_card hT₁_cost hopt hcand hT_lt4 hSP_single
  have hinf_z0 : P.inf' hP_ne (fun p ↦ p 2) = 0 := by
    apply le_antisymm
    · exact (Finset.inf'_le (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) (by simp [P] : p0 ∈ P)).trans
        (by simp [p0, hmk3_2])
    · refine (Finset.le_inf'_iff hP_ne _).mpr fun p hp ↦ ?_
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num [p0, p1, p2, p3, hmk3_2]
  refine ⟨hs_z0.trans hinf_z0.symm,
    not_mem_intrinsicInterior_of_coord_zero (by simp [P] : p3 ∈ P) (by norm_num [p3, hmk3_2])
      (fun p hp ↦ by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num [p0, p1, p2, p3, hmk3_2])
      hs_z0⟩

/-! ### 2. Lemma 3.4: Extreme-Coordinate Terminals Are Leaves -/

/-- **Lemma 3.4 (`\label{lem: max pt prop}`, `arxiv.tex:290-292`)**:
let `P ⊆ ℝ^d` (`2 ≤ P.card`) and suppose `p ∈ P` attains either `max_{q ∈ P} q_i` or
`min_{q ∈ P} q_i` in every coordinate `i : Fin d`. Then `p` is a leaf (`vertexDegree = 1`) in every
cost-minimizing (and in particular every optimal) Steiner tree `T` of `P`. -/
theorem lem_3_4_extreme_coord_terminal_is_leaf {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : 2 ≤ P.card)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P)
    (hext : ∀ i : Fin d, (∀ q ∈ P, q i ≤ p i) ∨ (∀ q ∈ P, p i ≤ q i))
    (T : SteinerTree P) (hmin : ∀ T' : SteinerTree P, T.cost ≤ T'.cost) :
    T.vertexDegree ⟨p, T.subset_vertices hp⟩ = 1 := by
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hconv := T.vertices_subset_convexHull hP_ne hmin
  have hv_ext : ∀ i : Fin d,
      (∀ v : ↥T.vertices, (v : EuclideanSpace ℝ (Fin d)) i ≤ p i) ∨
      (∀ v : ↥T.vertices, p i ≤ (v : EuclideanSpace ℝ (Fin d)) i) := by
    intro i
    rcases hext i with hmax | hmin_i
    · refine Or.inl fun v ↦ ?_
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp (hconv v.2)
      rw [← hw_eq, euclideanSpace_sum_smul_apply]
      calc ∑ q ∈ P, w q * q i ≤ ∑ q ∈ P, w q * p i :=
            Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hmax q hq) (hw_nn q hq)
        _ = p i := by rw [← Finset.sum_mul, hw_sum, one_mul]
    · refine Or.inr fun v ↦ ?_
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp (hconv v.2)
      rw [← hw_eq, euclideanSpace_sum_smul_apply]
      calc p i = ∑ q ∈ P, w q * p i := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ ≤ ∑ q ∈ P, w q * q i :=
            Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hmin_i q hq) (hw_nn q hq)
  refine T.vertexDegree_eq_one_of_inner_nonneg hP
    (fun u w huv hvw huw ↦ T.two_pi_div_three_le_angle hmin huv hvw huw)
    (fun u w _ _ _ ↦ ?_)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [star_trivial, PiLp.sub_apply]
  rcases hv_ext i with hmax | hmin_i
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmax w)) (sub_nonpos.mpr (hmax u))
  · exact mul_nonneg (sub_nonneg.mpr (hmin_i w)) (sub_nonneg.mpr (hmin_i u))

/-- Non-vacuity witness for Section 3 (Lemma 3.2, Corollary 3.3, and Lemma 3.4) on the
`3`-terminal regular simplex in `ℝ^3`. -/
theorem nonvacuity_section_3_regularSimplex_three :
    ∃ T : SteinerTree (regularSimplexTerminals 3),
      T.IsOptimal ∧
      T.IsFull ∧
      T.steinerPoints.Nonempty ∧
      ∀ p (hp : p ∈ regularSimplexTerminals 3),
        T.vertexDegree ⟨p, T.subset_vertices hp⟩ = 1 := by
  have hne := regularSimplexTerminals_nonempty (d := 3) (by decide)
  obtain ⟨T, hopt⟩ := exists_isOptimal_steinerTree hne
  have hcard2 : 2 ≤ (regularSimplexTerminals 3).card := by
    rw [card_regularSimplexTerminals]; decide
  have hleaf : ∀ v : ↥T.vertices, v.1 ∈ regularSimplexTerminals 3 → T.vertexDegree v = 1 := by
    intro v hvP
    obtain ⟨k, hk⟩ := mem_regularSimplexTerminals_iff.mp hvP
    have hkP : simplexVertex 3 k ∈ regularSimplexTerminals 3 := hk.symm ▸ hvP
    have hv_eq : v = ⟨simplexVertex 3 k, T.subset_vertices hkP⟩ := Subtype.ext hk.symm
    rw [hv_eq]
    refine lem_3_4_extreme_coord_terminal_is_leaf hcard2 hkP (fun i ↦ ?_) T hopt.1
    by_cases hik : i = k
    · refine Or.inl fun q hq ↦ ?_
      obtain ⟨j, rfl⟩ := mem_regularSimplexTerminals_iff.mp hq
      subst hik
      simp only [simplexVertex_apply]
      split_ifs <;> norm_num
    · refine Or.inr fun q hq ↦ ?_
      obtain ⟨j, rfl⟩ := mem_regularSimplexTerminals_iff.mp hq
      simp only [simplexVertex_apply, hik, ↓reduceIte]
      split_ifs <;> norm_num
  have hfull : T.IsFull :=
    (T.isFull_iff_forall_terminal_vertexDegree_eq_one hcard2
      (hopt.isCandidateOptimal hne).2).mpr hleaf
  have hsp_ne : T.steinerPoints.Nonempty := by
    apply Finset.card_pos.mp
    rw [hfull.2, card_regularSimplexTerminals]
    decide
  exact ⟨T, hopt, hfull, hsp_ne, fun p hp ↦ hleaf ⟨p, T.subset_vertices hp⟩ hp⟩

end Papers.arxiv_2312_01252
