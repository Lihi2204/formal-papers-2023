module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.UpperBoundRules

import Mathlib.Analysis.InnerProductSpace.Convex
import all Papers.arxiv_2306_11059.Orbifold
import all Papers.arxiv_2306_11059.ExpandedCutLocus
import all Papers.arxiv_2306_11059.Symmetry
import all Papers.arxiv_2306_11059.UpperBoundDefs
import all Papers.arxiv_2306_11059.UpperBoundRules

/-!
# Section 3 Complement Piece $E'_2$ and Right-Hand Geodesic Rule for `arXiv:2306.11059`

Formalizes the complement piece `E2'` of the 5-piece decomposition in Section 3
(`\label{upsec}`, Theorem `\label{upthm}`) of `arXiv:2306.11059v1`:
1. Local compactness of `E2'` (`locallyCompactSpace_E2'`),
2. $A_4$- and reflection-invariance of `E1'` and `E2'`,
3. Exact Voronoi bisector inequalities and half-turn uniqueness on `E2'` outside `Vset`.
-/

public section

open Filter Function Metric MulAction PaperLib Set Topology
open scoped unitInterval

namespace Papers.arxiv_2306_11059

private theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3

private theorem sqrt3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [sqrt3_sq]

private theorem iso_refl_apply (z : EuclideanSpace ℝ (Fin 2)) :
    (IsometryEquiv.refl (EuclideanSpace ℝ (Fin 2))) z = z := rfl

private def c3ConjLocal : Fin 3 → Fin 4 → Fin 4
  | 0, v => v | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 2

private def a4Mul (a b : TetraA4) : TetraA4 :=
  ⟨a.c3 + b.c3, v4Mul a.v4 (c3ConjLocal a.c3 b.v4)⟩

private theorem forall3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ c, P c := by
  rintro ⟨_ | _ | _ | k, hk⟩; exacts [h0, h1, h2, by omega]

private theorem forall4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ v, P v := by
  rintro ⟨_ | _ | _ | _ | k, hk⟩; exacts [h0, h1, h2, h3, by omega]

private theorem applyC3_two' (q : TetraOrbifold) : applyC3 2 q = applyC3 1 (applyC3 1 q) := by
  induction q using Quotient.inductionOn with
  | h z => rw [applyC3_apply, applyC3Planar_two, IsometryEquiv.trans_apply,
      ← applyC3Planar_one, ← applyC3_apply 1, ← applyC3_apply 1]

private theorem applyC3_one_eq (q : TetraOrbifold) : applyC3 1 q = orbRot120C q := by
  induction q using Quotient.inductionOn with
  | h z => rw [applyC3_apply, applyC3Planar_one, orbRot120C_apply]

private theorem applyC3_add (c₁ c₂ : Fin 3) (q : TetraOrbifold) :
    applyC3 c₁ (applyC3 c₂ q) = applyC3 (c₁ + c₂) q := by
  have h12 : applyC3 1 (applyC3 2 q) = applyC3 (1 + 2) q := by
    rw [applyC3_two', applyC3_one_eq, applyC3_one_eq, applyC3_one_eq, orbRot120C_cube]
    exact (applyC3_zero q).symm
  have h21 : applyC3 2 (applyC3 1 q) = applyC3 (2 + 1) q := by
    rw [applyC3_two', applyC3_one_eq, applyC3_one_eq, applyC3_one_eq, orbRot120C_cube]
    exact (applyC3_zero q).symm
  have h22 : applyC3 2 (applyC3 2 q) = applyC3 (2 + 2) q := by
    rw [applyC3_two' (applyC3 2 q), h12, show (1 + 2 : Fin 3) = 0 from rfl, applyC3_zero]
    rfl
  revert c₁ c₂
  exact forall3 (forall3 (by rw [applyC3_zero]; rfl) (by rw [applyC3_zero]; rfl)
      (by rw [applyC3_zero]; rfl))
    (forall3 (by rw [applyC3_zero]; rfl) (applyC3_two' q).symm h12)
    (forall3 (by rw [applyC3_zero]; rfl) h21 h22)

private theorem applyC3_applyV4' (c : Fin 3) (v : Fin 4) (q : TetraOrbifold) :
    applyC3 c (applyV4 v q) = applyV4 (c3ConjLocal c v) (applyC3 c q) := by
  have h1 : ∀ u (x : TetraOrbifold),
      applyC3 1 (applyV4 u x) = applyV4 (c3ConjLocal 1 u) (applyC3 1 x) := fun u x ↦ by
    induction x using Quotient.inductionOn with
    | h z =>
      revert u; refine forall4 (by dsimp [c3ConjLocal]; rw [applyV4_zero, applyV4_zero])
        (by simp only [applyC3_apply, applyC3Planar_one, applyV4_apply, applyV4Planar_one,
              applyV4Planar_two, c3ConjLocal]; congr 1
            (apply vec2_ext <;> simp [symRot120C_apply, symRot180BC_apply, symRot180M_apply]) <;>
              ring)
        (by simp only [applyC3_apply, applyC3Planar_one, applyV4_apply, applyV4Planar_two,
              applyV4Planar_three, c3ConjLocal]; congr 1; apply vec2_ext <;>
              simp only [symRot120C_apply, symRot180M_apply, symRot180AB_apply,
                vec2_zero, vec2_one] <;> ring_nf; simp only [sqrt3_sq]; ring)
        (by simp only [applyC3_apply, applyC3Planar_one, applyV4_apply, applyV4Planar_three,
              applyV4Planar_one, c3ConjLocal]; congr 1; apply vec2_ext <;>
              simp only [symRot120C_apply, symRot180AB_apply, symRot180BC_apply,
                vec2_zero, vec2_one] <;> ring_nf; simp only [sqrt3_sq]; ring)
  revert c; refine forall3 (by rw [applyC3_zero, applyC3_zero]; rfl) (h1 v q) ?_
  rw [applyC3_two', h1 v q, h1, ← applyC3_two']
  rw [show c3ConjLocal 1 (c3ConjLocal 1 v) = c3ConjLocal 2 v by fin_cases v <;> rfl]

private theorem applyA4_applyA4 (a b : TetraA4) (q : TetraOrbifold) :
    applyA4 a (applyA4 b q) = applyA4 (a4Mul a b) q := by
  rw [applyA4_def, applyA4_def, applyA4_def, a4Mul]
  simp only [IsometryEquiv.trans_apply, applyC3_applyV4', applyC3_add, applyV4_applyV4]

private theorem applyA4_prod_mem_ClosedE5Star_iff (a : TetraA4)
    (q : TetraOrbifold × TetraOrbifold) :
    applyA4_prod a q ∈ ClosedE5Star ↔ q ∈ ClosedE5Star := by
  have hm_eq : applyA4 ⟨0, 2⟩ = orbRot180M := by
    ext x; induction x using Quotient.inductionOn with
    | h z => rw [applyA4_apply, applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_zero,
        iso_refl_apply, applyV4Planar_two, orbRot180M_apply]
  have hm : ∀ x ∈ ClosedE5Star0, applyA4_prod ⟨0, 2⟩ x ∈ ClosedE5Star0 := by
    rintro x hx; rw [ClosedE5Star0_def, Set.mem_range] at hx; obtain ⟨⟨t, b₁, b₂⟩, rfl⟩ := hx
    rw [ClosedE5Star0_def, Set.mem_range]; refine ⟨(t, !b₁, b₂), ?_⟩
    rw [applyA4_prod_apply, hm_eq, e5Eval_def, e5Eval_def]; dsimp only
    rw [Prod.mk.injEq]; refine ⟨?_, ?_⟩
    · rw [orbRot180M_apply]; congr 1
      cases b₁
      · simp only [Bool.not_false, Bool.false_eq_true, e5P_def, ↓reduceIte]
      · (apply vec2_ext <;>
          simp only [Bool.not_true, e5P_def, ↓reduceIte, Bool.false_eq_true, symRot180M_apply,
            vec2_zero, vec2_one]) <;> ring
    · rw [orbRot180M_apply]; refine Quotient.sound ⟨trans 0 (-1), ?_⟩
      cases b₁ <;> (apply vec2_ext <;> simp [e5Q_def, symRot180M_apply, trans_smul] <;> ring)
  have hcos : ∀ (c₃ : Fin 3) (v₄ : Fin 4) (i : Fin 6), ∃ j : Fin 6,
      a4Mul ⟨c₃, v₄⟩ (edgeCoset i) = edgeCoset j ∨
        a4Mul ⟨c₃, v₄⟩ (edgeCoset i) = a4Mul (edgeCoset j) ⟨0, 2⟩ := by decide
  have fwd : ∀ (c : TetraA4) {x : TetraOrbifold × TetraOrbifold},
      x ∈ ClosedE5Star → applyA4_prod c x ∈ ClosedE5Star := by
    intro c x hx; rw [ClosedE5Star_def, mem_iUnion] at hx ⊢
    obtain ⟨i, y, hy, rfl⟩ := hx; obtain ⟨j, hj | hj⟩ := hcos c.c3 c.v4 i
    · refine ⟨j, y, hy, ?_⟩; ext <;> simp only [applyA4_prod_apply, applyA4_applyA4, hj]
    · refine ⟨j, applyA4_prod ⟨0, 2⟩ y, hm y hy, ?_⟩
      ext <;> simp only [applyA4_prod_apply, applyA4_applyA4, hj]
  refine ⟨fun h ↦ ?_, fwd a⟩
  have heq : q = applyA4_prod (a4Inv a) (applyA4_prod a q) := Prod.ext
    (by rw [applyA4_prod_apply, applyA4_prod_apply]; dsimp only; rw [applyA4_a4Inv])
    (by rw [applyA4_prod_apply, applyA4_prod_apply]; dsimp only; rw [applyA4_a4Inv])
  rw [heq]; exact fwd (a4Inv a) h


/-! ### Complement Piece $E'_2$ and Local Compactness -/

/-- Repaired piece $E'_2$: the complement of $E'_1 \cup E'_3 \cup E'_4 \cup E'_5$ in
`TetraOrbifold × TetraOrbifold`. -/
noncomputable def E2' : Set (TetraOrbifold × TetraOrbifold) :=
  (E1' ∪ E3' ∪ E4' ∪ E5')ᶜ

/-- Definitional unfolding of `E2'`. -/
theorem E2'_def : E2' = (E1' ∪ E3' ∪ E4' ∪ E5')ᶜ := by rw [E2']

private noncomputable def U3 : Set (TetraOrbifold × TetraOrbifold) :=
  ⋃ a : TetraA4, applyA4_prod a '' ClosedPiece0

private theorem isClosed_U3 : IsClosed U3 := isClosed_E3'_union

private theorem closedULParam_zero_one_y {y : ℝ} (hy0 : 1 / 3 ≤ y) (hy1 : y ≤ 1) :
    (0, 1, y) ∈ ClosedULParam := by
  rw [ClosedULParam_def, Set.mem_ofPred]; dsimp only; simp only [abs_zero]
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num, hy1⟩

private theorem closedULParam_zero_alpha_one {α : ℝ} (hα0 : 1 / 3 ≤ α) (hα1 : α ≤ 1) :
    (0, α, 1) ∈ ClosedULParam := by
  rw [ClosedULParam_def, Set.mem_ofPred]; dsimp only; simp only [abs_zero]
  exact ⟨by norm_num, by linarith, by linarith, by linarith, by norm_num, le_rfl⟩

private theorem a4_fix_ptA_mem_oppYTreeA (a : TetraA4)
    (ha : a = ⟨0, 0⟩ ∨ a = ⟨1, 3⟩ ∨ a = ⟨2, 2⟩) {y : ℝ} (hy0 : 1 / 3 ≤ y) (hy1 : y ≤ 1) :
    applyA4 a ⟦vec2 2 (y * Real.sqrt 3)⟧ ∈ oppYTreeA := by
  let t : I := ⟨(3 * y - 1) / 2, by linarith, by linarith⟩
  have hy_eq : y = (1 + 2 * (t : ℝ)) / 3 := by dsimp [t]; ring
  rw [oppYTreeA_def, applyA4_apply]
  rcases ha with rfl | rfl | rfl
  · right; refine ⟨t, Set.mem_univ _, ?_⟩; dsimp only
    rw [applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_zero, applyV4Planar_zero,
      iso_refl_apply, iso_refl_apply]
    refine Quotient.sound ⟨halfTurn 0 0, ?_⟩
    apply vec2_ext <;> simp only [halfTurn_smul, PiLp.sub_apply, PiLp.add_apply,
      tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, AffineMap.lineMap_apply_module',
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ptCentroidBCD_def, ptD_def, vec2_zero,
      vec2_one, hy_eq] <;> ring
  · left; right; refine ⟨t, Set.mem_univ _, ?_⟩; dsimp only
    refine congrArg Quotient.mk'' ?_
    apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_one,
      applyV4Planar_three, symRot120C_apply, symRot180AB_apply, AffineMap.lineMap_apply_module',
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ptCentroidBCD_def, ptC_def,
      vec2_zero, vec2_one, hy_eq] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring
  · left; left; refine ⟨t, Set.mem_univ _, ?_⟩; dsimp only
    refine Quotient.sound ⟨trans 0 (-1), ?_⟩
    apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_two,
      applyV4Planar_two, symRot120C_apply, symRot180M_apply, trans_smul, PiLp.add_apply,
      tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, AffineMap.lineMap_apply_module',
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ptCentroidBCD_def, ptB_def, vec2_zero,
      vec2_one, hy_eq] <;>
      (rw [← sub_eq_zero]; ring_nf; (try rw [sqrt3_cube]); (try rw [sqrt3_sq]); ring)

private theorem applyA4_ptA_eq_of_stab (a : TetraA4)
    (ha : a = ⟨0, 0⟩ ∨ a = ⟨1, 3⟩ ∨ a = ⟨2, 2⟩) :
    applyA4 a ⟦ptA⟧ = ⟦ptA⟧ := by
  have h0 : v4Mul 0 (c3V4Vert 0 0) = 0 := rfl
  have h1 : v4Mul 3 (c3V4Vert 1 0) = 0 := rfl
  have h2 : v4Mul 2 (c3V4Vert 2 0) = 0 := rfl
  rcases ha with rfl | rfl | rfl <;>
    (nth_rw 1 [← applyV4_zero ⟦ptA⟧]; rw [applyA4_applyV4_ptA]; simp only [h0, h1, h2]
     exact applyV4_zero _)

private theorem ptA_oppYTreeA_subset_U3 :
    ({(⟦ptA⟧ : TetraOrbifold)} ×ˢ oppYTreeA) ⊆ U3 := by
  have hP0 : pointP 0 1 = ptA := by apply vec2_ext <;> simp [pointP_zero, pointP_one, ptA_def]
  rintro ⟨P, Q⟩ ⟨hP, hQ⟩
  rw [Set.mem_singleton_iff] at hP; subst hP
  rw [oppYTreeA_def] at hQ
  have mkU3 : ∀ (a : TetraA4) (t : I), (a = ⟨0, 0⟩ ∨ a = ⟨1, 3⟩ ∨ a = ⟨2, 2⟩) →
      applyA4 a ⟦vec2 2 (((1 + 2 * (t : ℝ)) / 3) * Real.sqrt 3)⟧ = Q →
      ((⟦ptA⟧ : TetraOrbifold), Q) ∈ U3 := fun a t ha hQa ↦ by
    rw [U3, mem_iUnion]
    refine ⟨a, ulEval (0, 1, (1 + 2 * (t : ℝ)) / 3), ?_, ?_⟩
    · rw [ClosedPiece0_def]
      exact ⟨_, closedULParam_zero_one_y (by linarith [t.2.1]) (by linarith [t.2.2]), rfl⟩
    · rw [applyA4_prod_apply, ulEval_def]; dsimp only
      rw [add_zero, hP0, applyA4_ptA_eq_of_stab a ha, hQa]
  rcases hQ with (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩
  · refine mkU3 ⟨2, 2⟩ t (Or.inr (Or.inr rfl)) ?_
    rw [applyA4_apply]; refine Quotient.sound ⟨trans 0 1, ?_⟩
    apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_two,
      applyV4Planar_two, symRot120C_apply, symRot180M_apply, trans_smul, PiLp.add_apply,
      tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, AffineMap.lineMap_apply_module',
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ptCentroidBCD_def, ptB_def, vec2_zero,
      vec2_one] <;>
      (rw [← sub_eq_zero]; ring_nf; (try rw [sqrt3_cube]); (try rw [sqrt3_sq]); ring)
  · refine mkU3 ⟨1, 3⟩ t (Or.inr (Or.inl rfl)) ?_
    rw [applyA4_apply]; refine congrArg Quotient.mk'' ?_
    apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_one,
      applyV4Planar_three, symRot120C_apply, symRot180AB_apply, AffineMap.lineMap_apply_module',
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ptCentroidBCD_def, ptC_def,
      vec2_zero, vec2_one] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring
  · refine mkU3 ⟨0, 0⟩ t (Or.inl rfl) ?_
    rw [applyA4_zero]
    refine Quotient.sound ⟨halfTurn 0 0, ?_⟩
    apply vec2_ext <;> simp [halfTurn_smul, AffineMap.lineMap_apply_module', ptCentroidBCD_def,
      ptD_def]; ring

private theorem applyA4_prod_mem_U3_iff (a : TetraA4) (q : TetraOrbifold × TetraOrbifold) :
    applyA4_prod a q ∈ U3 ↔ q ∈ U3 := by
  have fwd : ∀ (b : TetraA4) {x : TetraOrbifold × TetraOrbifold}, x ∈ U3 →
      applyA4_prod b x ∈ U3 := fun b x hx ↦ by
    rw [U3, mem_iUnion] at hx ⊢; obtain ⟨c, y, hy, rfl⟩ := hx
    exact ⟨a4Mul b c, y, hy, Prod.ext (applyA4_applyA4 b c y.1).symm
      (applyA4_applyA4 b c y.2).symm⟩
  refine ⟨fun h ↦ ?_, fwd a⟩
  have heq : q = applyA4_prod (a4Inv a) (applyA4_prod a q) :=
    Prod.ext (applyA4_a4Inv a q.1).symm (applyA4_a4Inv a q.2).symm
  rw [heq]; exact fwd (a4Inv a) h

private theorem vertex_oppYTree_subset_U3 (v : Fin 4) :
    ({applyV4 v ⟦ptA⟧} ×ˢ oppYTree v) ⊆ U3 := by
  rintro ⟨P, Q⟩ ⟨hP, hQ⟩
  rw [Set.mem_singleton_iff] at hP; subst hP
  rw [oppYTree_def] at hQ; obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
  have hv : ∀ x : TetraOrbifold, applyV4 v x = applyA4 ⟨0, v⟩ x := fun x ↦ by
    rw [applyA4_def, IsometryEquiv.trans_apply, applyC3_zero]
  rw [hv, hv]
  have hm := (applyA4_prod_mem_U3_iff ⟨0, v⟩ (⟦ptA⟧, Q₀)).mpr (ptA_oppYTreeA_subset_U3 ⟨rfl, hQ₀⟩)
  rwa [applyA4_prod_apply] at hm

private theorem oppYTree_vertex_subset_U3 (v : Fin 4) :
    (oppYTree v ×ˢ {applyV4 v ⟦ptA⟧}) ⊆ U3 := by
  have hv : ∀ (u : Fin 4) (x : TetraOrbifold), applyV4 u x = applyA4 ⟨0, u⟩ x := fun u x ↦ by
    rw [applyA4_def, IsometryEquiv.trans_apply, applyC3_zero]
  have hD0 : ∀ t : I, ((⟦AffineMap.lineMap ptCentroidBCD ptD (t : ℝ)⟧ : TetraOrbifold),
      (⟦ptA⟧ : TetraOrbifold)) ∈ U3 := fun t ↦ by
    let α := (1 + 2 * (t : ℝ)) / 3
    rw [U3, mem_iUnion]
    refine ⟨⟨0, 1⟩, ulEval (0, α, 1), ?_, ?_⟩
    · rw [ClosedPiece0_def]
      exact ⟨_, closedULParam_zero_alpha_one
        (by dsimp [α]; linarith [t.2.1]) (by dsimp [α]; linarith [t.2.2]), rfl⟩
    · rw [applyA4_prod_apply, ulEval_def]; dsimp only
      rw [← hv 1, ← hv 1, applyV4_apply, applyV4_apply, applyV4Planar_one]
      refine Prod.ext (congrArg Quotient.mk'' ?_) (Quotient.sound ⟨halfTurn (-1) 0, ?_⟩)
      · apply vec2_ext <;> simp only [symRot180BC_apply, pointP_zero, pointP_one,
          AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, ptCentroidBCD_def, ptD_def, vec2_zero, vec2_one, α] <;> ring
      · apply vec2_ext <;> simp only [halfTurn_smul, PiLp.sub_apply, PiLp.add_apply,
          tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, symRot180BC_apply, ptA_def,
          vec2_zero, vec2_one] <;> ring
  have h0 : (oppYTreeA ×ˢ {(⟦ptA⟧ : TetraOrbifold)}) ⊆ U3 := by
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩
    rw [Set.mem_singleton_iff] at hQ; subst hQ; rw [oppYTreeA_def] at hP
    rcases hP with (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩
    · have hmem := (applyA4_prod_mem_U3_iff ⟨2, 2⟩ _).mpr (hD0 t)
      rwa [applyA4_prod_apply, applyA4_ptA_eq_of_stab ⟨2, 2⟩ (Or.inr (Or.inr rfl)),
        show applyA4 ⟨2, 2⟩ ⟦AffineMap.lineMap ptCentroidBCD ptD (t : ℝ)⟧ =
          ⟦AffineMap.lineMap ptCentroidBCD ptB (t : ℝ)⟧ from by
            rw [applyA4_apply]; refine Quotient.sound ⟨halfTurn 0 0, ?_⟩
            apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
              applyC3Planar_two, applyV4Planar_two, symRot120C_apply, symRot180M_apply,
              halfTurn_smul, PiLp.sub_apply, PiLp.add_apply, tetraLatticeVec_apply_zero,
              tetraLatticeVec_apply_one, AffineMap.lineMap_apply_module', PiLp.smul_apply,
              smul_eq_mul, ptCentroidBCD_def, ptD_def, ptB_def, vec2_zero, vec2_one] <;>
              (rw [← sub_eq_zero]; ring_nf; (try rw [sqrt3_cube]); (try rw [sqrt3_sq]); ring)] at
        hmem
    · have hmem := (applyA4_prod_mem_U3_iff ⟨1, 3⟩ _).mpr (hD0 t)
      rwa [applyA4_prod_apply, applyA4_ptA_eq_of_stab ⟨1, 3⟩ (Or.inr (Or.inl rfl)),
        show applyA4 ⟨1, 3⟩ ⟦AffineMap.lineMap ptCentroidBCD ptD (t : ℝ)⟧ =
          ⟦AffineMap.lineMap ptCentroidBCD ptC (t : ℝ)⟧ from by
            rw [applyA4_apply]; refine Quotient.sound ⟨halfTurn (-1) 0, ?_⟩
            apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
              applyC3Planar_one, applyV4Planar_three, symRot120C_apply, symRot180AB_apply,
              halfTurn_smul, PiLp.sub_apply, PiLp.add_apply, tetraLatticeVec_apply_zero,
              tetraLatticeVec_apply_one, AffineMap.lineMap_apply_module', PiLp.smul_apply,
              smul_eq_mul, ptCentroidBCD_def, ptD_def, ptC_def, vec2_zero, vec2_one] <;>
              (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring] at hmem
    · exact hD0 t
  rintro ⟨P, Q⟩ ⟨hP, hQ⟩
  rw [Set.mem_singleton_iff] at hQ; subst hQ
  rw [oppYTree_def] at hP; obtain ⟨P₀, hP₀, rfl⟩ := hP
  rw [hv v P₀, hv v ⟦ptA⟧]
  have hm := (applyA4_prod_mem_U3_iff ⟨0, v⟩ (P₀, ⟦ptA⟧)).mpr (h0 ⟨hP₀, rfl⟩)
  rwa [applyA4_prod_apply] at hm

private theorem E3'_union_E4'_union_E5'_eq :
    E3' ∪ E4' ∪ E5' = U3 ∪ E4' ∪ ClosedE5Star ∪ (Vset ×ˢ Set.univ) := by
  ext q; constructor
  · rintro ((hq3 | hq4) | hq5)
    · rw [E3'_def] at hq3; exact Or.inl (Or.inl (Or.inl hq3.1))
    · exact Or.inl (Or.inl (Or.inr hq4))
    · rw [E5'_def, E5Star_def] at hq5
      rcases hq5 with ⟨hqS, -⟩ | hqF
      · exact Or.inl (Or.inr hqS)
      · rw [mem_iUnion] at hqF; obtain ⟨v, hv1, -⟩ := hqF
        refine Or.inr ⟨?_, trivial⟩
        rw [Set.mem_singleton_iff.mp hv1]
        exact (mem_Vset_iff_exists_applyV4 _).mpr ⟨v, rfl⟩
  · have hU3 : ∀ x ∈ U3, x ∈ E3' ∪ E4' ∪ E5' := fun x hx ↦ by
      by_cases h4 : x ∈ E4'
      · exact Or.inl (Or.inr h4)
      · by_cases h5 : x ∈ ClosedE5Star
        · exact Or.inr (Or.inl ⟨h5, h4⟩)
        · exact Or.inl (Or.inl ⟨hx, fun h ↦ h.elim h4 h5⟩)
    rintro (((hqU | hq4) | hqS) | ⟨hqV, -⟩)
    · exact hU3 q hqU
    · exact Or.inl (Or.inr hq4)
    · by_cases h4 : q ∈ E4'
      · exact Or.inl (Or.inr h4)
      · exact Or.inr (Or.inl ⟨hqS, h4⟩)
    · obtain ⟨v, hv⟩ := (mem_Vset_iff_exists_applyV4 q.1).mp hqV
      by_cases hT : q.2 ∈ oppYTree v
      · exact hU3 q (vertex_oppYTree_subset_U3 v ⟨hv, hT⟩)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨v, hv, trivial, hT⟩))

private theorem isClosed_E3'_E4'_E5' : IsClosed (E3' ∪ E4' ∪ E5') := by
  rw [E3'_union_E4'_union_E5'_eq]
  exact ((isClosed_U3.union isClosed_E4').union isClosed_ClosedE5Star).union
    (isClosed_Vset.prod isClosed_univ)

/-- `E2'` is locally compact (closed $\cap$ open in `TetraOrbifold × TetraOrbifold`). -/
theorem locallyCompactSpace_E2' : LocallyCompactSpace E2' := by
  have heq : E2' = E1'ᶜ ∩ (E3' ∪ E4' ∪ E5')ᶜ := by
    ext q; simp only [E2'_def, mem_compl_iff, mem_inter_iff, mem_union]; tauto
  rw [heq]
  exact (isOpen_E1'.isClosed_compl.isLocallyClosed.inter
    isClosed_E3'_E4'_E5'.isOpen_compl.isLocallyClosed).locallyCompactSpace

private theorem mem_E2'_iff_notMem (q : TetraOrbifold × TetraOrbifold) :
    q ∈ E2' ↔ q ∉ E1' ∧ q ∉ U3 ∧ q ∉ E4' ∧ q ∉ ClosedE5Star ∧ q.1 ∉ Vset := by
  have heq : E1' ∪ E3' ∪ E4' ∪ E5' = E1' ∪ (E3' ∪ E4' ∪ E5') := by
    ext x; simp only [mem_union]; tauto
  rw [E2'_def, heq, E3'_union_E4'_union_E5'_eq]
  simp only [mem_compl_iff, mem_union, mem_prod, mem_univ, and_true]
  tauto

/-! ### Symmetry Invariance of $E'_1$ and $E'_2$ -/

private noncomputable def orbReflY_prod :
    (TetraOrbifold × TetraOrbifold) ≃ₜ (TetraOrbifold × TetraOrbifold) :=
  orbReflY.toHomeomorph.prodCongr orbReflY.toHomeomorph

private theorem iso_preserves_geodesicPaths (e : TetraOrbifold ≃ᵢ TetraOrbifold)
    (γ : C(I, TetraOrbifold)) :
    (⟨e, e.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ ∈
      TauCeti.geodesicPaths TetraOrbifold ↔
      γ ∈ TauCeti.geodesicPaths TetraOrbifold := by
  simp only [TauCeti.mem_geodesicPaths_iff, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    e.dist_eq]

private theorem iso_prod_mem_E1'_iff (e : TetraOrbifold ≃ᵢ TetraOrbifold)
    (heV : ∀ x, e x ∈ Vset ↔ x ∈ Vset) (q : TetraOrbifold × TetraOrbifold) :
    (e q.1, e q.2) ∈ E1' ↔ q ∈ E1' := by
  have fwd : ∀ (f : TetraOrbifold ≃ᵢ TetraOrbifold), (∀ x, f x ∈ Vset ↔ x ∈ Vset) →
      ∀ p : TetraOrbifold × TetraOrbifold, p ∈ E1' → (f p.1, f p.2) ∈ E1' := by
    intro f hfV p ⟨h1, h2, γ₀, ⟨hγ₀, h0, h1'⟩, huniq⟩
    refine ⟨mt (hfV p.1).mp h1, mt (hfV p.2).mp h2,
      (⟨f, f.continuous⟩ : C(_, _)).comp γ₀,
      ⟨(iso_preserves_geodesicPaths f γ₀).mpr hγ₀, by simp [h0], by simp [h1']⟩,
      fun η ⟨hη, hη0, hη1⟩ ↦ ?_⟩
    have hpre := huniq ((⟨f.symm, f.symm.continuous⟩ : C(_, _)).comp η)
      ⟨(iso_preserves_geodesicPaths f.symm η).mpr hη,
        by simp [hη0], by simp [hη1]⟩
    ext t; calc η t = f (f.symm (η t)) := (f.apply_symm_apply _).symm
      _ = f (γ₀ t) := congrArg f (DFunLike.congr_fun hpre t)
  refine ⟨fun h ↦ ?_, fwd e heV q⟩
  have hsymmV : ∀ x, e.symm x ∈ Vset ↔ x ∈ Vset := fun x ↦ by
    rw [← heV (e.symm x), e.apply_symm_apply]
  simpa using fwd e.symm hsymmV (e q.1, e q.2) h

private def reflYV4 : Fin 4 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2

private theorem orbReflY_applyC3 (c : Fin 3) (q : TetraOrbifold) :
    orbReflY (applyC3 c q) = applyC3 (-c) (orbReflY q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    revert c; refine forall3 (by rw [applyC3_zero]; exact (applyC3_zero _).symm) ?_ ?_
    · rw [applyC3_apply, applyC3Planar_one, show (-1 : Fin 3) = 2 by decide,
        orbReflY_apply, orbReflY_apply, applyC3_apply, applyC3Planar_two,
        IsometryEquiv.trans_apply, symRot120C_sq_eq_symm]
      congr 1
      apply vec2_ext <;> simp [symReflY_apply, symRot120C_apply, symRot120C_symm_apply] <;> ring
    · rw [applyC3_apply, applyC3Planar_two, show (-2 : Fin 3) = 1 by decide,
        orbReflY_apply, orbReflY_apply, applyC3_apply, applyC3Planar_one,
        IsometryEquiv.trans_apply, symRot120C_sq_eq_symm]
      congr 1
      apply vec2_ext <;> simp [symReflY_apply, symRot120C_apply, symRot120C_symm_apply] <;> ring

private theorem orbReflY_applyV4 (v : Fin 4) (q : TetraOrbifold) :
    orbReflY (applyV4 v q) = applyV4 (reflYV4 v) (orbReflY q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    revert v; refine forall4 ?_ ?_ ?_ ?_ <;> dsimp [reflYV4]
    · rw [applyV4_zero, applyV4_zero]
    · simp only [applyV4_apply, applyV4Planar_one, orbReflY_apply]
      congr 1; apply vec2_ext <;> simp [symReflY_apply, symRot180BC_apply]
    · simp only [applyV4_apply, applyV4Planar_two, applyV4Planar_three, orbReflY_apply]
      congr 1; (apply vec2_ext <;> simp [symReflY_apply, symRot180M_apply, symRot180AB_apply]); ring
    · simp only [applyV4_apply, applyV4Planar_three, applyV4Planar_two, orbReflY_apply]
      congr 1; (apply vec2_ext <;> simp [symReflY_apply, symRot180M_apply, symRot180AB_apply]); ring

private theorem orbReflY_applyA4 (a : TetraA4) (q : TetraOrbifold) :
    orbReflY (applyA4 a q) = applyA4 ⟨-a.c3, reflYV4 a.v4⟩ (orbReflY q) := by
  rw [applyA4_def, applyA4_def, IsometryEquiv.trans_apply, IsometryEquiv.trans_apply,
    orbReflY_applyV4, orbReflY_applyC3]

private theorem orbReflY_prod_involutive (q : TetraOrbifold × TetraOrbifold) :
    orbReflY_prod (orbReflY_prod q) = q :=
  Prod.ext
    (by change orbReflY (orbReflY q.1) = q.1; nth_rw 1 [← orbReflY_symm]
        exact orbReflY.symm_apply_apply q.1)
    (by change orbReflY (orbReflY q.2) = q.2; nth_rw 1 [← orbReflY_symm]
        exact orbReflY.symm_apply_apply q.2)

private theorem orbReflY_prod_mem_iff_of_mapsTo {S : Set (TetraOrbifold × TetraOrbifold)}
    (fwd : ∀ p ∈ S, orbReflY_prod p ∈ S) (q : TetraOrbifold × TetraOrbifold) :
    orbReflY_prod q ∈ S ↔ q ∈ S :=
  ⟨fun h ↦ orbReflY_prod_involutive q ▸ fwd _ h, fwd q⟩

private theorem orbReflY_prod_mem_U3_iff (q : TetraOrbifold × TetraOrbifold) :
    orbReflY_prod q ∈ U3 ↔ q ∈ U3 := by
  have hpiece : ∀ x ∈ ClosedPiece0, orbReflY_prod x ∈ ClosedPiece0 := by
    rintro x hx; rw [ClosedPiece0_def, mem_image] at hx ⊢
    obtain ⟨⟨x₀, α, y⟩, hp, rfl⟩ := hx
    refine ⟨(-x₀, α, y), ?_, ?_⟩
    · rw [ClosedULParam_def] at hp ⊢; simpa [abs_neg] using hp
    · change (ulEval (-x₀, α, y)) =
        (orbReflY (ulEval (x₀, α, y)).1, orbReflY (ulEval (x₀, α, y)).2)
      rw [ulEval_def, ulEval_def]; dsimp only; rw [orbReflY_apply, orbReflY_apply]
      refine Prod.ext
        (congrArg Quotient.mk'' (by apply vec2_ext <;> simp [pointP_zero, pointP_one]))
        (Quotient.sound ⟨trans 1 0, ?_⟩)
      apply vec2_ext <;> simp [trans_smul, symReflY_apply]; ring
  have fwd : ∀ p ∈ U3, orbReflY_prod p ∈ U3 := by
    intro p hp; rw [U3, mem_iUnion] at hp ⊢; obtain ⟨a, x, hx, rfl⟩ := hp
    refine ⟨⟨-a.c3, reflYV4 a.v4⟩, orbReflY_prod x, hpiece x hx, ?_⟩
    exact Prod.ext (orbReflY_applyA4 a x.1).symm (orbReflY_applyA4 a x.2).symm
  exact orbReflY_prod_mem_iff_of_mapsTo fwd q

private theorem orbReflY_prod_mem_E4'_iff (q : TetraOrbifold × TetraOrbifold) :
    orbReflY_prod q ∈ E4' ↔ q ∈ E4' := by
  have hA : orbReflY ⟦ptA⟧ = ⟦ptA⟧ := by rw [orbReflY_apply, symReflY_ptA]
  have hC : orbReflY ⟦ptCentroidBCD⟧ = ⟦ptCentroidBCD⟧ := by
    rw [orbReflY_apply]; congr 1; apply vec2_ext <;> simp [ptCentroidBCD_def]
  have fwd : ∀ p ∈ E4', orbReflY_prod p ∈ E4' := by
    rintro p (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
    · left; refine ⟨reflYV4 v, Set.mem_univ _, ?_⟩
      change (applyV4 (reflYV4 v) ⟦ptA⟧, applyV4 (reflYV4 v) ⟦ptCentroidBCD⟧) =
        (orbReflY (applyV4 v ⟦ptA⟧), orbReflY (applyV4 v ⟦ptCentroidBCD⟧))
      rw [orbReflY_applyV4, orbReflY_applyV4, hA, hC]
    · right; refine ⟨reflYV4 v, Set.mem_univ _, ?_⟩
      change (applyV4 (reflYV4 v) ⟦ptCentroidBCD⟧, applyV4 (reflYV4 v) ⟦ptA⟧) =
        (orbReflY (applyV4 v ⟦ptCentroidBCD⟧), orbReflY (applyV4 v ⟦ptA⟧))
      rw [orbReflY_applyV4, orbReflY_applyV4, hA, hC]
  exact orbReflY_prod_mem_iff_of_mapsTo fwd q

private theorem orbReflY_prod_mem_ClosedE5Star_iff (q : TetraOrbifold × TetraOrbifold) :
    orbReflY_prod q ∈ ClosedE5Star ↔ q ∈ ClosedE5Star := by
  have hm_eq : applyA4 ⟨0, 2⟩ = orbRot180M := by
    ext x; induction x using Quotient.inductionOn with
    | h z => rw [applyA4_apply, applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_zero,
        iso_refl_apply, applyV4Planar_two, orbRot180M_apply]
  have hbase : ∀ (t : I) (b₂ : Bool), orbReflY_prod (e5Eval (t, false, b₂)) ∈ ClosedE5Star := by
    intro t b₂; rw [ClosedE5Star_def, mem_iUnion]
    refine ⟨2, e5Eval (t, !b₂, b₂), ⟨(t, !b₂, b₂), rfl⟩, ?_⟩
    change (applyA4 (edgeCoset 2) (e5Eval (t, !b₂, b₂)).1,
      applyA4 (edgeCoset 2) (e5Eval (t, !b₂, b₂)).2) =
      (orbReflY (e5Eval (t, false, b₂)).1, orbReflY (e5Eval (t, false, b₂)).2)
    rw [show edgeCoset 2 = ⟨1, 0⟩ from rfl, e5Eval_def, e5Eval_def]; dsimp only
    rw [applyA4_apply, applyA4_apply, orbReflY_apply, orbReflY_apply]
    cases b₂
    · refine Prod.ext (congrArg Quotient.mk'' ?_) (Quotient.sound ⟨halfTurn 0 0, ?_⟩)
      · apply vec2_ext <;> simp only [Bool.not_false, applyA4Planar_def, IsometryEquiv.trans_apply,
          applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply,
          symRot180M_apply, symReflY_apply, e5P_def, e5P0_def, ↓reduceIte, Bool.false_eq_true,
          vec2_zero, vec2_one] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring
      · apply vec2_ext <;> simp only [Bool.not_false, applyA4Planar_def, IsometryEquiv.trans_apply,
          applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply,
          symRot180M_apply, symReflY_apply, trans_smul, halfTurn_smul, PiLp.sub_apply,
          PiLp.add_apply, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, e5Q_def,
          e5Q0_def, ↓reduceIte, Bool.false_eq_true, vec2_zero, vec2_one] <;>
          (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring
    · refine Prod.ext (congrArg Quotient.mk'' ?_) (Quotient.sound ⟨halfTurn 0 0, ?_⟩)
      · apply vec2_ext <;> simp only [Bool.not_true, applyA4Planar_def, IsometryEquiv.trans_apply,
          applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply, symReflY_apply,
          e5P_def, e5P0_def, ↓reduceIte, Bool.false_eq_true, vec2_zero, vec2_one] <;>
          (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring
      · apply vec2_ext <;> simp only [Bool.not_true, applyA4Planar_def, IsometryEquiv.trans_apply,
          applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply, symReflY_apply,
          halfTurn_smul, PiLp.sub_apply, PiLp.add_apply, tetraLatticeVec_apply_zero,
          tetraLatticeVec_apply_one, e5Q_def, e5Q0_def, ↓reduceIte, Bool.false_eq_true,
          vec2_zero, vec2_one] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring
  have h0 : ∀ x ∈ ClosedE5Star0, orbReflY_prod x ∈ ClosedE5Star := by
    rintro x hx; rw [ClosedE5Star0_def, Set.mem_range] at hx; obtain ⟨⟨t, b₁, b₂⟩, rfl⟩ := hx
    cases b₁
    · exact hbase t b₂
    · have hrel : e5Eval (t, true, b₂) = applyA4_prod ⟨0, 2⟩ (e5Eval (t, false, b₂)) := by
        rw [applyA4_prod_apply, hm_eq, e5Eval_def, e5Eval_def]; dsimp only
        rw [orbRot180M_apply, orbRot180M_apply, Prod.mk.injEq]
        refine ⟨by simp [e5P_def], Quotient.sound ⟨trans 0 (-1), ?_⟩⟩
        apply vec2_ext <;> simp [e5Q_def, symRot180M_apply, trans_smul]
      rw [hrel]
      have heq : orbReflY_prod (applyA4_prod ⟨0, 2⟩ (e5Eval (t, false, b₂))) =
          applyA4_prod ⟨0, reflYV4 2⟩ (orbReflY_prod (e5Eval (t, false, b₂))) :=
        Prod.ext (orbReflY_applyA4 ⟨0, 2⟩ _) (orbReflY_applyA4 ⟨0, 2⟩ _)
      rw [heq, applyA4_prod_mem_ClosedE5Star_iff]
      exact hbase t b₂
  have fwd : ∀ p ∈ ClosedE5Star, orbReflY_prod p ∈ ClosedE5Star := by
    intro p hp; rw [ClosedE5Star_def, mem_iUnion] at hp; obtain ⟨i, x, hx, rfl⟩ := hp
    have heq : orbReflY_prod (applyA4_prod (edgeCoset i) x) =
        applyA4_prod ⟨-(edgeCoset i).c3, reflYV4 (edgeCoset i).v4⟩ (orbReflY_prod x) :=
      Prod.ext (orbReflY_applyA4 _ _) (orbReflY_applyA4 _ _)
    rw [heq, applyA4_prod_mem_ClosedE5Star_iff]
    exact h0 x hx
  exact orbReflY_prod_mem_iff_of_mapsTo fwd q

private theorem applyA4_prod_mem_E1'_iff (a : TetraA4) (q : TetraOrbifold × TetraOrbifold) :
    applyA4_prod a q ∈ E1' ↔ q ∈ E1' :=
  iso_prod_mem_E1'_iff (applyA4 a) (applyA4_mem_Vset_iff a) q

private theorem applyA4_prod_mem_E2'_iff (a : TetraA4) (q : TetraOrbifold × TetraOrbifold) :
    applyA4_prod a q ∈ E2' ↔ q ∈ E2' := by
  simp only [mem_E2'_iff_notMem, applyA4_prod_mem_E1'_iff, applyA4_prod_mem_U3_iff,
    applyA4_prod_mem_E4'_iff, applyA4_prod_mem_ClosedE5Star_iff]
  rw [applyA4_prod_apply, applyA4_mem_Vset_iff]

private theorem orbReflY_prod_mem_E2'_iff (q : TetraOrbifold × TetraOrbifold) :
    orbReflY_prod q ∈ E2' ↔ q ∈ E2' := by
  have he1 : orbReflY_prod q ∈ E1' ↔ q ∈ E1' :=
    iso_prod_mem_E1'_iff orbReflY orbReflY_mem_Vset_iff q
  simp only [mem_E2'_iff_notMem, he1, orbReflY_prod_mem_U3_iff, orbReflY_prod_mem_E4'_iff,
    orbReflY_prod_mem_ClosedE5Star_iff]
  have hfst : (orbReflY_prod q).1 = orbReflY q.1 := rfl
  rw [hfst, orbReflY_mem_Vset_iff]

/-! ### Voronoi Two-Lift Classification on $E'_2$ -/

private theorem exists_inClosedHexagon_mk_eq (x α : ℝ) (Q : TetraOrbifold) :
    ∃ z : EuclideanSpace ℝ (Fin 2), inClosedHexagon x α z ∧ (⟦z⟧ : TetraOrbifold) = Q := by
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep Q
  obtain ⟨g₀, hg₀⟩ := exists_smul_dist_eq_orbitDist q₀ (pointP x α)
  let z := g₀ • q₀
  have hmin : ∀ g : TetraGroup, dist z (pointP x α) ^ 2 ≤ dist z (g • pointP x α) ^ 2 := fun g ↦ by
    have h1 : dist z (pointP x α) ≤ dist z (g • pointP x α) := by
      rw [show dist z (pointP x α) = dist (g₀ • q₀) (pointP x α) from rfl, hg₀,
        ← tetraOrbifold_dist_eq_orbitDist, hq₀, dist_comm z (g • pointP x α),
        ← dist_smul g⁻¹ (g • pointP x α) z, inv_smul_smul]
      calc dist Q ⟦pointP x α⟧
          = MulAction.orbitDist TetraGroup (⟦g⁻¹ • z⟧ : TetraOrbifold) ⟦pointP x α⟧ := by
            rw [MulAction.orbitRel.Quotient.quotient_smul_eq,
              MulAction.orbitRel.Quotient.quotient_smul_eq, hq₀, tetraOrbifold_dist_eq_orbitDist]
        _ ≤ dist (pointP x α) (g⁻¹ • z) :=
          (MulAction.orbitDist_mk_le_dist _ _).trans_eq (dist_comm _ _)
    exact sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr h1
  have t1 := hmin (trans (-1) 0); rw [← sub_nonneg, dist_sq_trans_neg_one_zero] at t1
  have t2 := hmin (trans 1 0); rw [← sub_nonneg, dist_sq_trans_one_zero] at t2
  have t3 := hmin (halfTurn (-1) 1); rw [← sub_nonneg, dist_sq_halfTurn_neg_one_one] at t3
  have t4 := hmin (halfTurn 0 1); rw [← sub_nonneg, dist_sq_halfTurn_zero_one] at t4
  have t5 := hmin (halfTurn (-1) 0); rw [← sub_nonneg, dist_sq_halfTurn_neg_one_zero] at t5
  have t6 := hmin (halfTurn 0 0); rw [← sub_nonneg, dist_sq_halfTurn_zero_zero] at t6
  exact ⟨z, ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    MulAction.orbitRel.Quotient.quotient_smul_eq.trans hq₀⟩

private theorem e2_hexagon_strict_x {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z)
    (hnotU3 : ((⟦pointP x α⟧ : TetraOrbifold), (⟦z⟧ : TetraOrbifold)) ∉ U3) :
    x - 2 < z 0 ∧ z 0 < x + 2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  rcases hz with ⟨hz_lo, hz_hi, h1, h2, h5, h6⟩
  let y := z 1 / Real.sqrt 3
  have hz1 : z 1 = y * Real.sqrt 3 := (div_mul_cancel₀ _ sqrt3_ne_zero).symm
  have hmul : z 1 * Real.sqrt 3 = 3 * y := by
    rw [hz1]; calc (y * Real.sqrt 3) * Real.sqrt 3 = y * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 3 * y := by rw [hsq]; ring
  rw [hmul] at h1 h2 h5 h6
  have mkParam : x * (2 - x) ≤ 3 * (1 - α) * (1 - y) → 1 - x ^ 2 ≤ 3 * α * y →
      (x, α, y) ∈ ClosedULParam := fun ha hb ↦ by
    rw [ClosedULParam_def, Set.mem_ofPred]; dsimp only; rw [abs_of_nonneg hx0]
    have hy1 : y ≤ 1 := by
      by_contra hgt; have : 3 * (1 - α) * (1 - y) < 0 := by nlinarith
      nlinarith
    exact ⟨hx1, hα_lo, hα_hi, hb, ha, hy1⟩
  refine ⟨lt_of_le_of_ne hz_lo fun heq ↦ hnotU3 ?_, lt_of_le_of_ne hz_hi fun heq ↦ hnotU3 ?_⟩
  · rw [← heq] at h1 h5
    rw [U3, mem_iUnion]; refine ⟨⟨0, 0⟩, ulEval (x, α, y), ?_, ?_⟩
    · rw [ClosedPiece0_def]
      exact ⟨_, mkParam (by linarith) (by nlinarith), rfl⟩
    · rw [applyA4_prod_apply, applyA4_zero, applyA4_zero, ulEval_def]; dsimp only
      refine Prod.ext rfl (Quotient.sound ⟨trans 1 0, ?_⟩)
      (apply vec2_ext <;> simp [trans_smul, ← heq, hz1]); ring
  · rw [heq] at h2 h6
    rw [U3, mem_iUnion]; refine ⟨⟨0, 0⟩, ulEval (x, α, y), ?_, ?_⟩
    · rw [ClosedPiece0_def]
      exact ⟨_, mkParam (by linarith) (by nlinarith), rfl⟩
    · rw [applyA4_prod_apply, applyA4_zero, applyA4_zero, ulEval_def]; dsimp only
      exact Prod.ext rfl
        (congrArg Quotient.mk'' (by (apply vec2_ext <;> simp [heq, hz1]); ring))

private theorem e2_not_uZero_e5 {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lt : α < 1) {z : EuclideanSpace ℝ (Fin 2)}
    (hedg : (3 * α - 1 - x) * (1 - α - x) = 0) (hz0 : z 0 = 2 - x)
    (h1 : z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0) :
    ((⟦pointP x α⟧ : TetraOrbifold), (⟦z⟧ : TetraOrbifold)) ∈ ClosedE5Star := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  let t : I := ⟨1 - 2 * x, by linarith, by linarith⟩
  have hx_eq : x = (1 - (t : ℝ)) / 2 := by dsimp [t]; ring
  rw [ClosedE5Star_def, mem_iUnion]
  rcases mul_eq_zero.mp hedg with ha | hb
  · have hα_eq : α = (3 - (t : ℝ)) / 6 := by linarith
    have hz1 : z 1 = ((3 - (t : ℝ)) / 2) * Real.sqrt 3 := by
      have hmul : (z 1 * Real.sqrt 3 - 3 * (3 - (t : ℝ)) / 2) * ((3 + (t : ℝ)) / 6) = 0 := by
        rw [hz0, hx_eq, hα_eq] at h1; linarith
      have hne : (3 + (t : ℝ)) / 6 ≠ 0 := by linarith [t.2.1]
      have hz1s : z 1 * Real.sqrt 3 = 3 * (3 - (t : ℝ)) / 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
      exact mul_right_cancel₀ sqrt3_ne_zero (by
        calc z 1 * Real.sqrt 3 = 3 * (3 - (t : ℝ)) / 2 := hz1s
          _ = ((3 - (t : ℝ)) / 2) * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq]; ring
          _ = (((3 - (t : ℝ)) / 2) * Real.sqrt 3) * Real.sqrt 3 := by ring)
    refine ⟨0, e5Eval (t, false, true), ⟨(t, false, true), rfl⟩, ?_⟩
    rw [applyA4_prod_apply, show edgeCoset 0 = ⟨0, 0⟩ from rfl, applyA4_zero, applyA4_zero,
      e5Eval_def]; dsimp only
    refine Prod.ext (congrArg Quotient.mk'' (by apply vec2_ext <;>
        simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hx_eq, hα_eq]))
      (Quotient.sound ⟨trans 0 (-1), ?_⟩)
    apply vec2_ext <;> simp [e5Q_def, e5Q0_def, trans_smul, hz0, hx_eq, hz1] <;> ring
  · have hα_eq : α = (1 + (t : ℝ)) / 2 := by linarith
    have ht_lt : (t : ℝ) < 1 := by linarith
    have hz1 : z 1 = ((9 + (t : ℝ)) / 6) * Real.sqrt 3 := by
      have hmul : (z 1 * Real.sqrt 3 - (9 + (t : ℝ)) / 2) * ((1 - (t : ℝ)) / 2) = 0 := by
        rw [hz0, hx_eq, hα_eq] at h1; linarith
      have hne : (1 - (t : ℝ)) / 2 ≠ 0 := by linarith
      have hz1s : z 1 * Real.sqrt 3 = (9 + (t : ℝ)) / 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
      exact mul_right_cancel₀ sqrt3_ne_zero (by
        calc z 1 * Real.sqrt 3 = (9 + (t : ℝ)) / 2 := hz1s
          _ = ((9 + (t : ℝ)) / 6) * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq]; ring
          _ = (((9 + (t : ℝ)) / 6) * Real.sqrt 3) * Real.sqrt 3 := by ring)
    refine ⟨0, e5Eval (t, false, false), ⟨(t, false, false), rfl⟩, ?_⟩
    rw [applyA4_prod_apply, show edgeCoset 0 = ⟨0, 0⟩ from rfl, applyA4_zero, applyA4_zero,
      e5Eval_def]; dsimp only
    refine Prod.ext (congrArg Quotient.mk'' (by apply vec2_ext <;>
        simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hx_eq, hα_eq]))
      (Quotient.sound ⟨trans 0 (-1), ?_⟩)
    apply vec2_ext <;> simp [e5Q_def, e5Q0_def, trans_smul, hz0, hx_eq, hz1] <;> ring

private theorem e2_not_lZero_e5 {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hedg : (3 * α - 1 - x) * (1 - x - α) = 0) (hz0 : z 0 = -x)
    (h5 : (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0) :
    ((⟦pointP x α⟧ : TetraOrbifold), (⟦z⟧ : TetraOrbifold)) ∈ ClosedE5Star := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  let t : I := ⟨1 - 2 * x, by linarith, by linarith⟩
  have hx_eq : x = (1 - (t : ℝ)) / 2 := by dsimp [t]; ring
  rw [ClosedE5Star_def, mem_iUnion]
  rcases mul_eq_zero.mp hedg with ha | hb
  · have hα_eq : α = (3 - (t : ℝ)) / 6 := by linarith
    have hz1 : z 1 = Real.sqrt 3 * (-((t : ℝ) + 1) / 2) := by
      have hmul : (z 1 * Real.sqrt 3 + 3 * ((t : ℝ) + 1) / 2) * ((3 - (t : ℝ)) / 6) = 0 := by
        rw [hz0, hx_eq, hα_eq] at h5; linarith
      have hne : (3 - (t : ℝ)) / 6 ≠ 0 := by linarith [t.2.2]
      have hz1s : z 1 * Real.sqrt 3 = -3 * ((t : ℝ) + 1) / 2 := by
        linarith [(mul_eq_zero.mp hmul).resolve_right hne]
      exact mul_right_cancel₀ sqrt3_ne_zero (by
        calc z 1 * Real.sqrt 3 = -3 * ((t : ℝ) + 1) / 2 := hz1s
          _ = (-((t : ℝ) + 1) / 2) * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq]; ring
          _ = (Real.sqrt 3 * (-((t : ℝ) + 1) / 2)) * Real.sqrt 3 := by ring)
    refine ⟨0, e5Eval (t, false, true), ⟨(t, false, true), rfl⟩, ?_⟩
    rw [applyA4_prod_apply, show edgeCoset 0 = ⟨0, 0⟩ from rfl, applyA4_zero, applyA4_zero,
      e5Eval_def]; dsimp only
    exact Prod.ext (congrArg Quotient.mk'' (by apply vec2_ext <;>
        simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hx_eq, hα_eq]))
      (congrArg Quotient.mk'' (by
        (apply vec2_ext <;> simp [e5Q_def, e5Q0_def, hz0, hx_eq, hz1]); ring))
  · have hα_eq : α = (1 + (t : ℝ)) / 2 := by linarith
    have hz1 : z 1 = Real.sqrt 3 * (((t : ℝ) - 3) / 6) := by
      have hmul : (z 1 * Real.sqrt 3 - 3 * ((t : ℝ) - 3) / 6) * ((1 + (t : ℝ)) / 2) = 0 := by
        rw [hz0, hx_eq, hα_eq] at h5; linarith
      have hne : (1 + (t : ℝ)) / 2 ≠ 0 := by linarith [t.2.1]
      have hz1s : z 1 * Real.sqrt 3 = 3 * ((t : ℝ) - 3) / 6 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
      exact mul_right_cancel₀ sqrt3_ne_zero (by
        calc z 1 * Real.sqrt 3 = 3 * ((t : ℝ) - 3) / 6 := hz1s
          _ = (((t : ℝ) - 3) / 6) * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq]; ring
          _ = (Real.sqrt 3 * (((t : ℝ) - 3) / 6)) * Real.sqrt 3 := by ring)
    refine ⟨0, e5Eval (t, false, false), ⟨(t, false, false), rfl⟩, ?_⟩
    rw [applyA4_prod_apply, show edgeCoset 0 = ⟨0, 0⟩ from rfl, applyA4_zero, applyA4_zero,
      e5Eval_def]; dsimp only
    exact Prod.ext (congrArg Quotient.mk'' (by apply vec2_ext <;>
        simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hx_eq, hα_eq]))
      (congrArg Quotient.mk'' (by
        (apply vec2_ext <;> simp [e5Q_def, e5Q0_def, hz0, hx_eq, hz1]); ring))

private theorem e2_hexagon_y_bounds {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) (hz_notV : z ∉ vertexLattice) :
    -3 < z 1 * Real.sqrt 3 ∧ z 1 * Real.sqrt 3 < 5 ∧
      0 ≤ (1 - x ^ 2) + z 1 * Real.sqrt 3 * α ∧
      0 ≤ x * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
  rcases hz with ⟨_, _, h1, h2, h5, h6⟩
  have hlow_sum : 0 ≤ (1 - x ^ 2) + z 1 * Real.sqrt 3 * α := by
    have hcomb : 0 ≤ (1 - x) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
        (1 + x) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) :=
      add_nonneg (mul_nonneg (by linarith) h5) (mul_nonneg (by linarith) h6)
    linarith [show (1 - x) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
        (1 + x) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) =
        2 * ((1 - x ^ 2) + z 1 * Real.sqrt 3 * α) by ring]
  have hup_sum : 0 ≤ x * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
    have hcomb : 0 ≤ (2 - x) * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        x * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) :=
      add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg hx0 h2)
    linarith [show (2 - x) * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        x * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) =
        2 * (x * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) by ring]
  have hy_lo : -3 < z 1 * Real.sqrt 3 := by
    by_contra hle; push Not at hle
    have hα_pos : 0 < α := by linarith
    have hmul : z 1 * Real.sqrt 3 * α ≤ (-3) * α := mul_le_mul_of_nonneg_right hle hα_pos.le
    have hxx2 : x + x ^ 2 ≤ 0 := by linarith
    have hx_z : x = 0 := le_antisymm (by nlinarith [sq_nonneg x]) hx0
    subst hx_z
    have hα_3 : α = 1 / 3 := by linarith
    have hz1_s : z 1 * Real.sqrt 3 = -3 := by rw [hα_3] at hlow_sum; linarith
    have hz0_z : z 0 = 0 := by rw [hz1_s, hα_3] at h5 h6; linarith
    have hz_ptD : z = ptD := by
      apply vec2_ext
      · simp [ptD_def, hz0_z]
      · exact mul_right_cancel₀ sqrt3_ne_zero (by
          rw [hz1_s, ptD_def, vec2_one, neg_mul, ← sq, sq_sqrt3])
    exact hz_notV (hz_ptD ▸ ptD_mem_vertexLattice)
  have hy_hi : z 1 * Real.sqrt 3 < 5 := by
    by_contra hge; push Not at hge
    have h1α : 0 < 1 - α := by linarith
    have hmul : (3 - z 1 * Real.sqrt 3) * (1 - α) ≤ (-2) * (1 - α) :=
      mul_le_mul_of_nonneg_right (by linarith) h1α.le
    have hx_pos : 0 < 2 * (1 - α - x) + x ^ 2 := by
      rcases eq_or_lt_of_le hx0 with rfl | hxp
      · linarith
      · exact add_pos_of_nonneg_of_pos (by linarith) (sq_pos_of_pos hxp)
    linarith [show 2 * (1 - α) - x * (2 - x) = 2 * (1 - α - x) + x ^ 2 by ring]
  exact ⟨hy_lo, hy_hi, hlow_sum, hup_sum⟩

private theorem e2_voronoi_strict_trans {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z)
    (hz_notV : z ∉ vertexLattice) (hz_x : x - 2 < z 0 ∧ z 0 < x + 2)
    (hnotE5 : ((⟦pointP x α⟧ : TetraOrbifold), (⟦z⟧ : TetraOrbifold)) ∉ ClosedE5Star)
    {p q : ℤ} (hne : ¬(q = 0 ∧ (p = 0 ∨ p = -1 ∨ p = 1))) :
    0 < (2 * (p : ℝ) + q) * (2 * p + q + x - z 0) +
      3 * (q : ℝ) * (q + α - z 1 * Real.sqrt 3 / 3) := by
  obtain ⟨hy_lo, hy_hi, _, _⟩ := e2_hexagon_y_bounds hx0 hx1 hα_lo hα_hi hα_lt hz hz_notV
  rcases hz_x with ⟨hzx_lo, hzx_hi⟩
  rcases hz with ⟨hz0_lo, hz0_hi, h1, h2, h5, h6⟩
  have h1α : 0 < 1 - α := by linarith
  have hα_pos : 0 < α := by linarith
  have h3a : 0 ≤ 3 * α - 1 - x := by linarith
  have h1ax : 0 ≤ 1 - α - x := by linarith
  have h1xa : 0 ≤ 1 - x - α := by linarith
  rcases eq_or_ne q 0 with rfl | hq0
  · push Not at hne
    rcases show p ≤ -2 ∨ 2 ≤ p by omega with hp | hp
    · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
      push_cast; simp only [add_zero, zero_add, mul_zero, zero_mul]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
      push_cast; simp only [add_zero, zero_add, mul_zero, zero_mul]
      exact mul_pos (by linarith) (by linarith)
  · rcases eq_or_ne q 1 with rfl | hq1
    · push_cast
      have hq1_bound : -1 < 3 * (1 : ℝ) * (1 + α - z 1 * Real.sqrt 3 / 3) := by linarith
      rcases show p ≤ -2 ∨ p = -1 ∨ p = 0 ∨ 1 ≤ p by omega with hp | rfl | rfl | hp
      · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
        have h1m : 2 * (p : ℝ) + 1 ≤ -3 := by linarith
        have hmul : (-3 : ℝ) * (-1) ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
          calc (-3 : ℝ) * (-1) ≤ (-3) * (2 * (p : ℝ) + 1 + x - z 0) := by linarith
            _ ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
              mul_le_mul_of_nonpos_right h1m (by linarith)
        linarith
      · push_cast
        have hpos : 0 < (z 0 - (x - 2)) * (1 - α - x) + (1 - α) * (3 * α - 1) + x * (2 - x) := by
          rcases eq_or_lt_of_le h1ax with h0 | hgt
          · have hx_pos : 0 < x := by linarith
            exact add_pos_of_nonneg_of_pos
              (add_nonneg (mul_nonneg (by linarith) h1ax) (mul_nonneg h1α.le (by linarith)))
              (mul_pos hx_pos (by linarith))
          · exact add_pos_of_pos_of_nonneg
              (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hgt)
                (mul_nonneg h1α.le (by linarith)))
              (mul_nonneg hx0 (by linarith))
        have hid : (1 - α) * ((2 * (-1 : ℝ) + 1) * (2 * (-1) + 1 + x - z 0) +
            3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) =
            (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
            ((z 0 - (x - 2)) * (1 - α - x) + (1 - α) * (3 * α - 1) + x * (2 - x)) := by ring
        exact pos_of_mul_pos_right (a := 1 - α) (by rw [hid]; linarith) h1α.le
      · push_cast
        rcases le_or_gt (z 0) (2 - x) with hz_le | hz_gt
        · have hid : (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) =
              (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
              (2 - x - z 0) * (1 - α + x) + (3 * α - 1 - x) * (1 - α - x) := by ring
          have hnn : 0 ≤ (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) := by
            rw [hid]; exact add_nonneg (add_nonneg h1 (mul_nonneg (by linarith) (by linarith)))
              (mul_nonneg h3a h1ax)
          refine pos_of_mul_pos_right (lt_of_le_of_ne hnn fun heq ↦ hnotE5 ?_) h1α.le
          rw [hid] at heq
          have t1 : 0 ≤ (2 - x - z 0) * (1 - α + x) := mul_nonneg (by linarith) (by linarith)
          have t2 : 0 ≤ (3 * α - 1 - x) * (1 - α - x) := mul_nonneg h3a h1ax
          have hz_eq : z 0 = 2 - x := by
            have : (2 - x - z 0) * (1 - α + x) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_right (by linarith : 1 - α + x ≠ 0)]
          exact e2_not_uZero_e5 hx0 hx1 hα_lt (by linarith) hz_eq (by linarith)
        · have hid : (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) =
              ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
              (z 0 - (2 - x)) * (1 + α - x) + (3 * α - 1 - x) * (1 - α - x) := by ring
          have hpos : 0 < (z 0 - (2 - x)) * (1 + α - x) := mul_pos (by linarith) (by linarith)
          have t2 : 0 ≤ (3 * α - 1 - x) * (1 - α - x) := mul_nonneg h3a h1ax
          exact pos_of_mul_pos_right (a := 1 - α) (by rw [hid]; linarith) h1α.le
      · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
        have h1m : 3 ≤ 2 * (p : ℝ) + 1 := by linarith
        have hmul : (3 : ℝ) * 1 ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
          calc (3 : ℝ) * 1 ≤ 3 * (2 * (p : ℝ) + 1 + x - z 0) := by linarith
            _ ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
              mul_le_mul_of_nonneg_right h1m (by linarith)
        linarith
    · rcases eq_or_ne q (-1) with rfl | hqm1
      · push_cast
        have hqm1_bound : -3 < 3 * (-1 : ℝ) * (-1 + α - z 1 * Real.sqrt 3 / 3) := by linarith
        rcases show p ≤ -1 ∨ p = 0 ∨ p = 1 ∨ 2 ≤ p by omega with hp | rfl | rfl | hp
        · have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast hp
          have h1m : 2 * (p : ℝ) + -1 ≤ -3 := by linarith
          have hmul : (-3 : ℝ) * (-1) ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
            calc (-3 : ℝ) * (-1) ≤ (-3) * (2 * (p : ℝ) + -1 + x - z 0) := by linarith
              _ ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
                mul_le_mul_of_nonpos_right h1m (by linarith)
          linarith
        · push_cast
          rcases le_or_gt (z 0) (-x) with hz_le | hz_gt
          · have hid : α * ((2 * (0 : ℝ) + -1) * (2 * 0 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
                (-x - z 0) * (1 + x - α) + (3 * α - 1 - x) * (1 - x - α) := by ring
            have t1 : 0 ≤ (-x - z 0) * (1 + x - α) := mul_nonneg (by linarith) (by linarith)
            have t2 : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg h3a h1xa
            refine pos_of_mul_pos_right (lt_of_le_of_ne (by rw [hid]; linarith)
              fun heq ↦ hnotE5 ?_) hα_pos.le
            rw [hid] at heq
            have hz_eq : z 0 = -x := by
              have : (-x - z 0) * (1 + x - α) = 0 := by linarith
              linarith [(mul_eq_zero.mp this).resolve_right (by linarith : 1 + x - α ≠ 0)]
            exact e2_not_lZero_e5 hx0 hx1 (by linarith) hz_eq (by linarith)
          · have hid : α * ((2 * (0 : ℝ) + -1) * (2 * 0 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) +
                (z 0 + x) * (1 - x + α) + (3 * α - 1 - x) * (1 - x - α) := by ring
            have hpos : 0 < (z 0 + x) * (1 - x + α) := mul_pos (by linarith) (by linarith)
            have t2 : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg h3a h1xa
            exact pos_of_mul_pos_right (a := α) (by rw [hid]; linarith) hα_pos.le
        · push_cast
          rcases le_or_gt (z 0) (-x) with hz_le | hz_gt
          · have hid : α * ((2 * (1 : ℝ) + -1) * (2 * 1 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
                (-x - z 0) * (1 + x + α) + (3 * α - 1 - x) * (1 - x - α) + 4 * α * x := by ring
            have t1 : 0 ≤ (-x - z 0) * (1 + x + α) := mul_nonneg (by linarith) (by linarith)
            have t2 : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg h3a h1xa
            have t3 : 0 ≤ 4 * α * x := by positivity
            refine pos_of_mul_pos_right (lt_of_le_of_ne (by rw [hid]; linarith)
              fun heq ↦ hz_notV ?_) hα_pos.le
            rw [hid] at heq
            have hx_z : x = 0 := by
              have h4x : 4 * α * x = 0 := by linarith
              exact (mul_eq_zero.mp h4x).resolve_left (by positivity)
            subst hx_z
            have hα_3 : α = 1 / 3 := by
              have : (3 * α - 1 - 0) * (1 - 0 - α) = 0 := by linarith
              linarith [(mul_eq_zero.mp this).resolve_right (by linarith : 1 - 0 - α ≠ 0)]
            have hz0_z : z 0 = 0 := by
              have : (-0 - z 0) * (1 + 0 + α) = 0 := by linarith
              linarith [(mul_eq_zero.mp this).resolve_right (by linarith : 1 + 0 + α ≠ 0)]
            have hz1_s : z 1 * Real.sqrt 3 = -3 := by
              have : (z 0 + 1) * (1 + 0) + z 1 * Real.sqrt 3 * α = 0 := by linarith
              rw [hz0_z, hα_3] at this; linarith
            have hz_ptD : z = ptD := by
              apply vec2_ext
              · simp [ptD_def, hz0_z]
              · exact mul_right_cancel₀ sqrt3_ne_zero (by
                  rw [hz1_s, ptD_def, vec2_one, neg_mul, ← sq, sq_sqrt3])
            exact hz_ptD ▸ ptD_mem_vertexLattice
          · have hid : α * ((2 * (1 : ℝ) + -1) * (2 * 1 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) +
                (z 0 + x) * (1 - x - α) + (3 * α - 1 - x) * (1 - x - α) + 4 * α * x := by ring
            have hpos : 0 < (z 0 + x) * (1 - x - α) + 4 * α * x := by
              rcases eq_or_lt_of_le hx0 with rfl | hx_p
              · simpa using mul_pos (by linarith : 0 < z 0) h1α
              · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1xa) (by positivity)
            have t2 : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg h3a h1xa
            exact pos_of_mul_pos_right (a := α) (by rw [hid]; linarith) hα_pos.le
        · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
          have h1m : 3 ≤ 2 * (p : ℝ) + -1 := by linarith
          have hmul : (3 : ℝ) * 1 ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
            calc (3 : ℝ) * 1 ≤ 3 * (2 * (p : ℝ) + -1 + x - z 0) := by linarith
              _ ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
                mul_le_mul_of_nonneg_right h1m (by linarith)
          linarith
      · have hm_bound := neg_one_le_mul_add_sub_of_mem_Icc (k := 2 * (p : ℝ) + q) hz0_lo hz0_hi
        rcases show q ≤ -3 ∨ q = -2 ∨ q = 2 ∨ 3 ≤ q by omega with hq3 | rfl | rfl | hq3'
        · have hq' : (q : ℝ) ≤ -3 := by exact_mod_cast hq3
          have hmul : (-3 : ℝ) * (-3) ≤ (q : ℝ) * (3 * q + 3 * α - z 1 * Real.sqrt 3) :=
            calc (-3 : ℝ) * (-3) ≤ (-3) * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) := by linarith
              _ ≤ (q : ℝ) * (3 * q + 3 * α - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonpos_right hq' (by linarith)
          linarith [show 3 * (q : ℝ) * (q + α - z 1 * Real.sqrt 3 / 3) =
            q * (3 * q + 3 * α - z 1 * Real.sqrt 3) by ring]
        · push_cast
          have hm0 : 0 ≤ (2 * (p : ℝ) + -2) * (2 * p + -2 + x - z 0) := by
            rcases show p ≤ 0 ∨ p = 1 ∨ 2 ≤ p by omega with hp | rfl | hp
            · have hp' : (p : ℝ) ≤ 0 := by exact_mod_cast hp
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            · push_cast; ring_nf; norm_num
            · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
              exact mul_nonneg (by linarith) (by linarith)
          linarith [show 3 * (-2 : ℝ) * (-2 + α - z 1 * Real.sqrt 3 / 3) =
            2 * (6 - 3 * α + z 1 * Real.sqrt 3) by ring]
        · push_cast
          have hm0 : 0 ≤ (2 * (p : ℝ) + 2) * (2 * p + 2 + x - z 0) := by
            rcases show p ≤ -2 ∨ p = -1 ∨ 0 ≤ p by omega with hp | rfl | hp
            · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            · push_cast; ring_nf; norm_num
            · have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
              exact mul_nonneg (by linarith) (by linarith)
          linarith [show 3 * (2 : ℝ) * (2 + α - z 1 * Real.sqrt 3 / 3) =
            2 * (6 + 3 * α - z 1 * Real.sqrt 3) by ring]
        · have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq3'
          have hmul : (3 : ℝ) * 4 ≤ (q : ℝ) * (3 * q + 3 * α - z 1 * Real.sqrt 3) :=
            calc (3 : ℝ) * 4 ≤ 3 * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) := by linarith
              _ ≤ (q : ℝ) * (3 * q + 3 * α - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonneg_right hq' (by linarith)
          linarith [show 3 * (q : ℝ) * (q + α - z 1 * Real.sqrt 3 / 3) =
            q * (3 * q + 3 * α - z 1 * Real.sqrt 3) by ring]

private theorem e2_voronoi_strict_halfTurn {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z)
    (hz_notV : z ∉ vertexLattice) (hz_x : x - 2 < z 0 ∧ z 0 < x + 2)
    {p q : ℤ} (hne : ¬((q = 0 ∨ q = 1) ∧ (p = -1 ∨ p = 0))) :
    0 < (2 * (p : ℝ) + q + 1 - x) * (2 * p + q + 1 - z 0) +
      3 * ((q : ℝ) - α) * (q - z 1 * Real.sqrt 3 / 3) := by
  obtain ⟨hy_lo, hy_hi, hlow_sum, hup_sum⟩ :=
    e2_hexagon_y_bounds hx0 hx1 hα_lo hα_hi hα_lt hz hz_notV
  rcases hz_x with ⟨hzx_lo, hzx_hi⟩
  rcases hz with ⟨hz0_lo, hz0_hi, h1, h2, h5, h6⟩
  have h1α : 0 < 1 - α := by linarith
  have hα_pos : 0 < α := by linarith
  have h3a : 0 ≤ 3 * α - 1 - x := by linarith
  have h1ax : 0 ≤ 1 - α - x := by linarith
  have hm_bound := neg_one_le_mul_sub_of_mem_Icc (k := 2 * (p : ℝ) + q + 1) hz0_lo hz0_hi
  rcases eq_or_ne q 0 with rfl | hq0
  · push_cast
    have hid0 : 3 * ((0 : ℝ) - α) * (0 - z 1 * Real.sqrt 3 / 3) = z 1 * Real.sqrt 3 * α := by ring
    rcases show p ≤ -2 ∨ 1 ≤ p by omega with hp | hp
    · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
      have hmul : (-3 - x) * (-1 - x) ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
        calc (-3 - x) * (-1 - x) ≤ (-3 - x) * (2 * (p : ℝ) + 0 + 1 - z 0) :=
              mul_le_mul_of_nonpos_left (by linarith) (by linarith)
          _ ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
              mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      have hgap : 0 < 2 * (1 + x) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
      linarith
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hmul : (3 - x) * (1 - x) ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
        calc (3 - x) * (1 - x) ≤ (3 - x) * (2 * (p : ℝ) + 0 + 1 - z 0) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hgap : 0 < 2 * (1 - x) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
      linarith
  · rcases eq_or_ne q 1 with rfl | hq1
    · push_cast
      have hid1 : 3 * ((1 : ℝ) - α) * (1 - z 1 * Real.sqrt 3 / 3) =
          (3 - z 1 * Real.sqrt 3) * (1 - α) := by ring
      rcases show p ≤ -2 ∨ 1 ≤ p by omega with hp | hp
      · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
        rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · have hpos1 : 0 < (2 * (p : ℝ) + 1 + 1 - 0) * (2 * p + 1 + 1 - z 0) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          linarith
        · have hmul : (-2 - x) * (-x) ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
            calc (-2 - x) * (-x) ≤ (-2 - x) * (2 * (p : ℝ) + 1 + 1 - z 0) :=
                  mul_le_mul_of_nonpos_left (by linarith) (by linarith)
              _ ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
                  mul_le_mul_of_nonpos_right (by linarith) (by linarith)
          have hgap : 0 < 2 * x ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hx_pos)
          linarith
      · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
        have hmul : (4 - x) * (2 - x) ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
          calc (4 - x) * (2 - x) ≤ (4 - x) * (2 * (p : ℝ) + 1 + 1 - z 0) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
                mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hgap : 0 < 2 * (2 - x) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
        linarith
    · rcases eq_or_ne q (-1) with rfl | hqm1
      · push_cast
        have hy_a : 0 < 3 * α + z 1 * Real.sqrt 3 * α := by
          have hge : 0 ≤ 3 * α + z 1 * Real.sqrt 3 * α := by
            have : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
            nlinarith
          refine lt_of_le_of_ne hge fun heq ↦ hz_notV ?_
          have hx_z : x = 0 := by
            have : x * (1 - x) ≤ 0 := by nlinarith
            rcases eq_or_lt_of_le hx0 with rfl | hxp
            · rfl
            · exfalso; nlinarith [mul_pos hxp (by linarith : 0 < 1 - x)]
          subst hx_z
          have hα_3 : α = 1 / 3 := by linarith
          have hz1_s : z 1 * Real.sqrt 3 = -3 := by rw [hα_3] at heq; linarith
          have hz0_z : z 0 = 0 := by rw [hz1_s, hα_3] at h5 h6; linarith
          have hz_ptD : z = ptD := by
            apply vec2_ext
            · simp [ptD_def, hz0_z]
            · exact mul_right_cancel₀ sqrt3_ne_zero (by
                rw [hz1_s, ptD_def, vec2_one, neg_mul, ← sq, sq_sqrt3])
          exact hz_ptD ▸ ptD_mem_vertexLattice
        have hsec : 0 < 3 * ((-1 : ℝ) - α) * (-1 - z 1 * Real.sqrt 3 / 3) := by
          have hid : α * (3 * ((-1 : ℝ) - α) * (-1 - z 1 * Real.sqrt 3 / 3)) =
              (1 + α) * (3 * α + z 1 * Real.sqrt 3 * α) := by ring
          exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos (by linarith) hy_a) hα_pos.le
        rcases show p ≤ -1 ∨ p = 0 ∨ p = 1 ∨ 2 ≤ p by omega with hp | rfl | rfl | hp
        · have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast hp
          exact add_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hsec
        · push_cast
          rcases le_or_gt (z 0) 0 with hz_le | hz_gt
          · have hid : α * ((2 * (0 : ℝ) + -1 + 1 - x) * (2 * 0 + -1 + 1 - z 0) +
                3 * (-1 - α) * (-1 - z 1 * Real.sqrt 3 / 3)) =
                (1 + α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
                (-z 0) * (1 + α + x) + (1 + α) * (3 * α - 1 - x) := by ring
            have t1 : 0 ≤ (1 + α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) :=
              mul_nonneg (by linarith) h5
            have t2 : 0 ≤ (-z 0) * (1 + α + x) := mul_nonneg (by linarith) (by linarith)
            have t3 : 0 ≤ (1 + α) * (3 * α - 1 - x) := mul_nonneg (by linarith) h3a
            refine pos_of_mul_pos_right (lt_of_le_of_ne (by rw [hid]; linarith)
              fun heq ↦ hz_notV ?_) hα_pos.le
            rw [hid] at heq
            have hz0_z : z 0 = 0 := by
              have : (-z 0) * (1 + α + x) = 0 := by linarith
              linarith [(mul_eq_zero.mp this).resolve_right (by linarith : 1 + α + x ≠ 0)]
            have h3a_z : 3 * α = 1 + x := by
              have : (1 + α) * (3 * α - 1 - x) = 0 := by linarith
              linarith [(mul_eq_zero.mp this).resolve_left (by linarith : 1 + α ≠ 0)]
            have hz1_s : z 1 * Real.sqrt 3 = -3 := by
              have : (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0 := by
                have h0' : (1 + α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) = 0 := by
                  linarith
                exact (mul_eq_zero.mp h0').resolve_left (by linarith)
              rw [hz0_z, ← h3a_z] at this
              have hm : (3 + z 1 * Real.sqrt 3) * α = 0 := by linarith
              linarith [(mul_eq_zero.mp hm).resolve_right hα_pos.ne']
            have hz_ptD : z = ptD := by
              apply vec2_ext
              · simp [ptD_def, hz0_z]
              · exact mul_right_cancel₀ sqrt3_ne_zero (by
                  rw [hz1_s, ptD_def, vec2_one, neg_mul, ← sq, sq_sqrt3])
            exact hz_ptD ▸ ptD_mem_vertexLattice
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) hsec
        · push_cast
          rcases le_or_gt (z 0) 2 with hz_le | hz_gt
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) hsec
          · have hid : α * ((2 * (1 : ℝ) + -1 + 1 - x) * (2 * 1 + -1 + 1 - z 0) +
                3 * (-1 - α) * (-1 - z 1 * Real.sqrt 3 / 3)) =
                (1 + α) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) +
                (z 0 - 2) * (1 - α - x) + (1 + α) * (3 * α + 1 - x) := by ring
            have t1 : 0 ≤ (1 + α) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) :=
              mul_nonneg (by linarith) h6
            have t2 : 0 ≤ (z 0 - 2) * (1 - α - x) := mul_nonneg (by linarith) h1ax
            have t3 : 0 < (1 + α) * (3 * α + 1 - x) := mul_pos (by linarith) (by linarith)
            exact pos_of_mul_pos_right (a := α) (by rw [hid]; linarith) hα_pos.le
        · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
          exact add_pos (mul_pos (by linarith) (by linarith)) hsec
      · rcases show q ≤ -2 ∨ q = 2 ∨ 3 ≤ q by omega with hq2 | rfl | hq3
        · have hq' : (q : ℝ) ≤ -2 := by exact_mod_cast hq2
          have hmul : (-7 / 3 : ℝ) * (-3) ≤ ((q : ℝ) - α) * (3 * q - z 1 * Real.sqrt 3) :=
            calc (-7 / 3 : ℝ) * (-3) ≤ (-7 / 3) * (3 * (q : ℝ) - z 1 * Real.sqrt 3) := by linarith
              _ ≤ ((q : ℝ) - α) * (3 * q - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonpos_right (by linarith) (by linarith)
          linarith [show 3 * ((q : ℝ) - α) * (q - z 1 * Real.sqrt 3 / 3) =
            (q - α) * (3 * q - z 1 * Real.sqrt 3) by ring]
        · push_cast
          have hpos : 0 < (2 - α) * (1 - x - α) * (1 - x + α) + (1 - α) ^ 2 * (3 - α) :=
            add_pos_of_nonneg_of_pos
              (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
              (mul_pos (sq_pos_of_pos h1α) (by linarith))
          have hstep : (1 - α) < (2 - α) * (3 * (1 - α) - x * (2 - x)) := by
            linarith [show (2 - α) * (3 * (1 - α) - x * (2 - x)) - (1 - α) =
              (2 - α) * (1 - x - α) * (1 - x + α) + (1 - α) ^ 2 * (3 - α) by ring]
          have hmul : (2 - α) * (3 * (1 - α) - x * (2 - x)) ≤
              (2 - α) * (3 * (1 - α) + (3 - z 1 * Real.sqrt 3) * (1 - α)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have hid : (1 - α) * (3 * (2 - α) * (2 - z 1 * Real.sqrt 3 / 3)) =
              (2 - α) * (3 * (1 - α) + (3 - z 1 * Real.sqrt 3) * (1 - α)) := by ring
          have hid2 : -(1 - α) ≤
              (1 - α) * ((2 * (p : ℝ) + 2 + 1 - x) * (2 * p + 2 + 1 - z 0)) := by
            have hb : -1 ≤ (2 * (p : ℝ) + 2 + 1 - x) * (2 * p + 2 + 1 - z 0) := by
              simpa [add_assoc] using hm_bound
            simpa [mul_neg_one] using mul_le_mul_of_nonneg_left hb h1α.le
          exact pos_of_mul_pos_right (a := 1 - α) (by rw [mul_add]; linarith) h1α.le
        · have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
          have hmul : (2 : ℝ) * 4 ≤ ((q : ℝ) - α) * (3 * q - z 1 * Real.sqrt 3) :=
            calc (2 : ℝ) * 4 ≤ 2 * (3 * (q : ℝ) - z 1 * Real.sqrt 3) := by linarith
              _ ≤ ((q : ℝ) - α) * (3 * q - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith [show 3 * ((q : ℝ) - α) * (q - z 1 * Real.sqrt 3 / 3) =
            (q - α) * (3 * q - z 1 * Real.sqrt 3) by ring]

private theorem e2_voronoi_eq_cases {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z)
    (hz_notV : z ∉ vertexLattice) (hz_x : x - 2 < z 0 ∧ z 0 < x + 2)
    (hnotE5 : ((⟦pointP x α⟧ : TetraOrbifold), (⟦z⟧ : TetraOrbifold)) ∉ ClosedE5Star)
    {g : TetraGroup} (hd : dist z (g • pointP x α) = dist z (pointP x α)) :
    g = 1 ∨ g = halfTurn (-1) 1 ∨ g = halfTurn 0 1 ∨
      g = halfTurn (-1) 0 ∨ g = halfTurn 0 0 := by
  have hsq_eq : dist z (g • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by rw [hd]
  cases hrot : g.rot
  · by_cases hcase : g.q = 0 ∧ (g.p = 0 ∨ g.p = -1 ∨ g.p = 1)
    · rcases hcase with ⟨hq0, hp0 | hpm1 | hp1⟩
      · left; ext <;> simp [hp0, hq0, hrot]
      · exfalso; have hg : g = trans (-1) 0 := by ext <;> simp [hpm1, hq0, hrot]
        rw [hg] at hsq_eq; linarith [dist_sq_trans_neg_one_zero x α z, hz_x.1]
      · exfalso; have hg : g = trans 1 0 := by ext <;> simp [hp1, hq0, hrot]
        rw [hg] at hsq_eq; linarith [dist_sq_trans_one_zero x α z, hz_x.2]
    · exfalso
      have hgt := e2_voronoi_strict_trans hx0 hx1 hα_lo hα_hi hα_lt hz hz_notV hz_x hnotE5 hcase
      have hg_eq : g • pointP x α =
          vec2 (x + 4 * (g.p : ℝ) + 2 * (g.q : ℝ)) ((α + 2 * (g.q : ℝ)) * Real.sqrt 3) := by
        apply vec2_ext <;> simp [smul_def, hrot, pointP_zero, pointP_one] <;> ring
      rw [hg_eq] at hsq_eq; linarith [dist_sq_sub_trans_smul x α g.p g.q z]
  · by_cases hcase : (g.q = 0 ∨ g.q = 1) ∧ (g.p = -1 ∨ g.p = 0)
    · rcases hcase with ⟨hq0 | hq1, hpm1 | hp0⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> simp [hpm1, hq0, hrot]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> simp [hp0, hq0, hrot]))))
      · exact Or.inr (Or.inl (by ext <;> simp [hpm1, hq1, hrot]))
      · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [hp0, hq1, hrot])))
    · exfalso
      have hgt := e2_voronoi_strict_halfTurn hx0 hx1 hα_lo hα_hi hα_lt hz hz_notV hz_x hcase
      have hg_eq : g • pointP x α =
          vec2 (2 + 4 * (g.p : ℝ) + 2 * (g.q : ℝ) - x) ((2 * (g.q : ℝ) - α) * Real.sqrt 3) := by
        apply vec2_ext <;> simp [smul_def, hrot, pointP_zero, pointP_one] <;> ring
      rw [hg_eq] at hsq_eq; linarith [dist_sq_sub_halfTurn_smul x α g.p g.q z]

private theorem e2_no_two_halfTurns {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z)
    (hz_x : x - 2 < z 0 ∧ z 0 < x + 2)
    (hnotU3 : ((⟦pointP x α⟧ : TetraOrbifold), (⟦z⟧ : TetraOrbifold)) ∉ U3)
    {g₁ g₂ : TetraGroup}
    (hg₁ : g₁ = halfTurn (-1) 1 ∨ g₁ = halfTurn 0 1 ∨ g₁ = halfTurn (-1) 0 ∨ g₁ = halfTurn 0 0)
    (hg₂ : g₂ = halfTurn (-1) 1 ∨ g₂ = halfTurn 0 1 ∨ g₂ = halfTurn (-1) 0 ∨ g₂ = halfTurn 0 0)
    (hd₁ : dist z (g₁ • pointP x α) = dist z (pointP x α))
    (hd₂ : dist z (g₂ • pointP x α) = dist z (pointP x α)) : g₁ = g₂ := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  rcases hz with ⟨_, _, c1, c2, c3, c4⟩
  have eq1 : g₁ = halfTurn (-1) 1 → z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 := fun h ↦ by
    have hs : dist z (halfTurn (-1) 1 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
      rw [← h, hd₁]
    linarith [dist_sq_halfTurn_neg_one_one x α z]
  have eq2 : g₁ = halfTurn 0 1 → (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 :=
    fun h ↦ by
      have hs : dist z (halfTurn 0 1 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
        rw [← h, hd₁]
      linarith [dist_sq_halfTurn_zero_one x α z]
  have eq3 : g₁ = halfTurn (-1) 0 → (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0 := fun h ↦ by
    have hs : dist z (halfTurn (-1) 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
      rw [← h, hd₁]
    linarith [dist_sq_halfTurn_neg_one_zero x α z]
  have eq4 : g₁ = halfTurn 0 0 → (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α = 0 := fun h ↦ by
    have hs : dist z (halfTurn 0 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
      rw [← h, hd₁]
    linarith [dist_sq_halfTurn_zero_zero x α z]
  have eq1' : g₂ = halfTurn (-1) 1 → z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 := fun h ↦ by
    have hs : dist z (halfTurn (-1) 1 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
      rw [← h, hd₂]
    linarith [dist_sq_halfTurn_neg_one_one x α z]
  have eq2' : g₂ = halfTurn 0 1 → (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 :=
    fun h ↦ by
      have hs : dist z (halfTurn 0 1 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
        rw [← h, hd₂]
      linarith [dist_sq_halfTurn_zero_one x α z]
  have eq3' : g₂ = halfTurn (-1) 0 → (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0 := fun h ↦ by
    have hs : dist z (halfTurn (-1) 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
      rw [← h, hd₂]
    linarith [dist_sq_halfTurn_neg_one_zero x α z]
  have eq4' : g₂ = halfTurn 0 0 → (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α = 0 := fun h ↦ by
    have hs : dist z (halfTurn 0 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
      rw [← h, hd₂]
    linarith [dist_sq_halfTurn_zero_zero x α z]
  have not12 : z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 →
      (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 → False := fun e1 e2 ↦ by
    have hz0 : z 0 = 2 - x := by linarith
    let y := 1 - x * (2 - x) / (3 * (1 - α))
    have h1a_ne : 1 - α ≠ 0 := by linarith
    have hz_u : z = uZero x α := by
      apply vec2_ext
      · rw [hz0, uZero_zero]
      · have hs : z 1 * Real.sqrt 3 = 3 * (1 + x * (2 - x) / (3 * (1 - α))) := by
          rw [hz0] at e1; field_simp [h1a_ne] at e1 ⊢; linarith
        exact mul_right_cancel₀ sqrt3_ne_zero (by
          rw [hs, uZero_one]; calc 3 * (1 + x * (2 - x) / (3 * (1 - α)))
              = (Real.sqrt 3 * Real.sqrt 3) * (1 + x * (2 - x) / (3 * (1 - α))) := by rw [hsq]
            _ = (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α)))) * Real.sqrt 3 := by ring)
    apply hnotU3; rw [U3, mem_iUnion]
    refine ⟨⟨0, 0⟩, ulEval (x, α, y), ?_, ?_⟩
    · rw [ClosedPiece0_def]; refine ⟨_, ?_, rfl⟩
      rw [ClosedULParam_def, Set.mem_ofPred]; dsimp only; rw [abs_of_nonneg hx0]
      have hy_ub : y ≤ 1 := sub_le_self 1 (div_nonneg (by nlinarith) (by linarith))
      have hprod2 : x * (2 - x) ≤ 3 * (1 - α) * (1 - y) := by
        dsimp [y]; field_simp [h1a_ne]; linarith
      have hprod1 : 1 - x ^ 2 ≤ 3 * α * y := by
        have hid : 3 * (1 - α) * (3 * α * y - (1 - x ^ 2)) =
            3 * (3 * α - 1 - x) * (1 - x - α) := by dsimp [y]; field_simp [h1a_ne]; ring
        have hnn : 0 ≤ 3 * (1 - α) * (3 * α * y - (1 - x ^ 2)) := by
          rw [hid]; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        nlinarith [show 0 < 3 * (1 - α) by linarith]
      exact ⟨hx1, hα_lo, hα_hi, hprod1, hprod2, hy_ub⟩
    · rw [applyA4_prod_apply, applyA4_zero, applyA4_zero, ulEval_def]; dsimp only; rw [hz_u]
      refine Prod.ext rfl ?_
      rw [show vec2 (2 + x) (y * Real.sqrt 3) = uPlus x α from by
        (apply vec2_ext <;> simp [uPlus_zero, uPlus_one, y]); ring,
        ← halfTurn_zero_one_smul_uZero]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq
  have not34 : (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0 →
      (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α = 0 → False := fun e3 e4 ↦ by
    have hz0 : z 0 = -x := by linarith
    let y := (1 - x ^ 2) / (3 * α)
    have ha_ne : α ≠ 0 := by linarith
    have hz_l : z = lZero x α := by
      apply vec2_ext
      · rw [hz0, lZero_zero]
      · have hs : z 1 * Real.sqrt 3 = 3 * ((x ^ 2 - 1) / (3 * α)) := by
          rw [hz0] at e3; field_simp [ha_ne] at e3 ⊢; linarith
        exact mul_right_cancel₀ sqrt3_ne_zero (by
          rw [hs, lZero_one]; calc 3 * ((x ^ 2 - 1) / (3 * α))
              = (Real.sqrt 3 * Real.sqrt 3) * ((x ^ 2 - 1) / (3 * α)) := by rw [hsq]
            _ = (Real.sqrt 3 * ((x ^ 2 - 1) / (3 * α))) * Real.sqrt 3 := by ring)
    apply hnotU3; rw [U3, mem_iUnion]
    refine ⟨⟨0, 0⟩, ulEval (x, α, y), ?_, ?_⟩
    · rw [ClosedPiece0_def]; refine ⟨_, ?_, rfl⟩
      rw [ClosedULParam_def, Set.mem_ofPred]; dsimp only; rw [abs_of_nonneg hx0]
      have hy_ub : y ≤ 1 := by dsimp [y]; rw [div_le_one (by linarith)]; nlinarith
      have hprod1 : 1 - x ^ 2 ≤ 3 * α * y := by dsimp [y]; field_simp [ha_ne]; exact le_rfl
      have hprod2 : x * (2 - x) ≤ 3 * (1 - α) * (1 - y) := by
        have hid : 3 * α * (3 * (1 - α) * (1 - y) - x * (2 - x)) =
            3 * (3 * α - 1 - x) * (1 - x - α) := by dsimp [y]; field_simp [ha_ne]; ring
        have hnn : 0 ≤ 3 * α * (3 * (1 - α) * (1 - y) - x * (2 - x)) := by
          rw [hid]; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        nlinarith [show 0 < 3 * α by linarith]
      exact ⟨hx1, hα_lo, hα_hi, hprod1, hprod2, hy_ub⟩
    · rw [applyA4_prod_apply, applyA4_zero, applyA4_zero, ulEval_def]; dsimp only; rw [hz_l]
      refine Prod.ext rfl ?_
      rw [show vec2 (2 + x) (y * Real.sqrt 3) = lPlus x α from by
        (apply vec2_ext <;> simp [lPlus_zero, lPlus_one, y]); ring,
        ← halfTurn_zero_zero_smul_lZero]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq
  have not13 : z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 →
      (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0 → False := fun e1 e3 ↦ by
    have hid : α * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        (1 - α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) =
        (1 - α + x) * (z 0 - (x - 2)) + (3 * α - 1 - x) * (1 - x - α) := by ring
    have hpos : 0 < (1 - α + x) * (z 0 - (x - 2)) := mul_pos (by linarith) (by linarith)
    have hnn : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg (by linarith) (by linarith)
    rw [e1, e3] at hid; linarith
  have not24 : (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 →
      (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α = 0 → False := fun e2 e4 ↦ by
    have hid : α * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        (1 - α) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) =
        (1 - x + α) * (x + 2 - z 0) + (3 * α - 1 - x) * (1 - x - α) := by ring
    have hpos : 0 < (1 - x + α) * (x + 2 - z 0) := mul_pos (by linarith) (by linarith)
    have hnn : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg (by linarith) (by linarith)
    rw [e2, e4] at hid; linarith
  have not14 : z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 →
      (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α = 0 → False := fun e1 e4 ↦ by
    have hz_le : z 0 ≤ 2 - x := by linarith
    have hid : α * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        (1 - α) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) =
        (1 - x - α) * (2 - x - z 0) + (3 * α - 1 - x) * (1 - x - α) +
          2 * x * (1 - x + α) := by ring
    rw [e1, e4] at hid
    have t1 : 0 ≤ (1 - x - α) * (2 - x - z 0) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (3 * α - 1 - x) * (1 - x - α) := mul_nonneg (by linarith) (by linarith)
    have t3 : 0 ≤ 2 * x * (1 - x + α) := mul_nonneg (by linarith) (by linarith)
    have hx_z : x = 0 := by
      have : 2 * x * (1 - x + α) = 0 := by linarith
      rcases mul_eq_zero.mp this with h2x | ha' <;> linarith
    subst hx_z
    have : (1 - 0 - α) * (2 - 0 - z 0) = 0 := by linarith
    have hz2 : z 0 = 2 := by
      linarith [(mul_eq_zero.mp this).resolve_left (by linarith : 1 - 0 - α ≠ 0)]
    linarith [hz_x.2]
  have not23 : (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 →
      (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α = 0 → False := fun e2 e3 ↦ by
    have hid : α * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        (1 - α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) =
        (3 * α - 1 - x) * (x + 2 - z 0) + 3 * (1 - x - α) * (1 + x + α) +
          4 * x * (1 + x) := by ring
    rw [e2, e3] at hid
    have t1 : 0 ≤ (3 * α - 1 - x) * (x + 2 - z 0) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ 3 * (1 - x - α) * (1 + x + α) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have t3 : 0 ≤ 4 * x * (1 + x) := mul_nonneg (by linarith) (by linarith)
    have hx_z : x = 0 := by
      have : 4 * x * (1 + x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h4x | hx' <;> linarith
    subst hx_z; nlinarith
  rcases hg₁ with rfl | rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl | rfl
  · rfl
  · exact (not12 (eq1 rfl) (eq2' rfl)).elim
  · exact (not13 (eq1 rfl) (eq3' rfl)).elim
  · exact (not14 (eq1 rfl) (eq4' rfl)).elim
  · exact (not12 (eq1' rfl) (eq2 rfl)).elim
  · rfl
  · exact (not23 (eq2 rfl) (eq3' rfl)).elim
  · exact (not24 (eq2 rfl) (eq4' rfl)).elim
  · exact (not13 (eq1' rfl) (eq3 rfl)).elim
  · exact (not23 (eq2' rfl) (eq3 rfl)).elim
  · rfl
  · exact (not34 (eq3 rfl) (eq4' rfl)).elim
  · exact (not14 (eq1' rfl) (eq4 rfl)).elim
  · exact (not24 (eq2' rfl) (eq4 rfl)).elim
  · exact (not34 (eq3' rfl) (eq4 rfl)).elim
  · rfl

end Papers.arxiv_2306_11059
