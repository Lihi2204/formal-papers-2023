module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Papers.arxiv_2306_00010.BoundaryConsistency

import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Shared Geometric Helpers

Shared 1D/2D geometric helpers (`pt1`, `pt2`, `affineIndependent_pair`, `affineIndependent_tri2`,
`simplexComplex`, `K_ex`) and the concrete counterexample to the unguarded statement of Lemma 3
(`\label{lemma:smnn-optimo}`, Section 3, lines 504–524):
- `lemma3_unguarded_counterexample` and `lemma3_1d_isDelaunay`: pure 1D Delaunay complexes
  `K_U_1d` on `{-2, 2}` and `K_V_1d` on `{-2, -1, 0, 1, 2}` with labels `(0, 0, 1, 0, 0)`
  satisfying adjacency agreement while $\arg\max \varphi_U(0) = \{0\} \ne \{1\} = \arg\max
  \varphi(0)$.

See `WorkedExamples.lean`, `NonVacuityWitnesses.lean`, and `RepairCounterexamples.lean` for
Worked Example 1, explainability witnesses, joint non-vacuity, and Section 3 counterexamples.

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`): Lemma 3
  (`\label{lemma:smnn-optimo}`, lines 504–524).
-/

public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators

section Helpers

/-- Construct a 1D point in `Euc 1`. -/
@[expose] noncomputable def pt1 (a : ℝ) : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ a

/-- Coordinate evaluation of `pt1 a`. -/
@[simp] theorem pt1_apply (a : ℝ) (i : Fin 1) : pt1 a i = a := rfl

/-- Construct a 2D point in `Euc 2`. -/
@[expose] noncomputable def pt2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 ![a, b]

/-- Zero-th coordinate evaluation of `pt2 a b`. -/
@[simp] theorem pt2_apply_zero (a b : ℝ) : pt2 a b 0 = a := rfl

/-- First coordinate evaluation of `pt2 a b`. -/
@[simp] theorem pt2_apply_one (a b : ℝ) : pt2 a b 1 = b := rfl

/-- Distinct real coordinates yield distinct points in `Euc 1`. -/
theorem pt1_ne {a b : ℝ} (h : a ≠ b) : pt1 a ≠ pt1 b :=
  fun e ↦ h (congr_arg (fun z : Euc 1 ↦ z 0) e)

/-- Distinct first coordinates yield distinct points in `Euc 2`. -/
theorem pt2_ne0 {a b c d : ℝ} (h : a ≠ c) : pt2 a b ≠ pt2 c d :=
  fun e ↦ h (congr_arg (fun z : Euc 2 ↦ z 0) e)

/-- Distinct second coordinates yield distinct points in `Euc 2`. -/
theorem pt2_ne1 {a b c d : ℝ} (h : b ≠ d) : pt2 a b ≠ pt2 c d :=
  fun e ↦ h (congr_arg (fun z : Euc 2 ↦ z 1) e)

/-- Case split for a nonempty subset of a 2-element finset. -/
theorem subset_pair_cases {α : Type*} [DecidableEq α] {a b : α} {s : Finset α}
    (hne : s.Nonempty) (hsub : s ⊆ {a, b}) : s = {a} ∨ s = {b} ∨ s = {a, b} := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · exact Or.inr (Or.inr (Finset.Subset.antisymm hsub
      (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)))
  · exact Or.inl (Finset.Subset.antisymm (fun x hx ↦ by
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxb <;>
        [exact Finset.mem_singleton_self _; exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb])
      (Finset.singleton_subset_iff.mpr ha))
  · exact Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ by
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxb <;>
        [exact absurd hx ha; exact hxb]) (Finset.singleton_subset_iff.mpr hb)))
  · obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hxb <;>
      [exact absurd hx ha; exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb]

/-- Any two distinct points in `Euc 1` are affinely independent. -/
theorem affineIndependent_pair {a b : Euc 1} (hab : a ≠ b) :
    AffineIndependent ℝ (Subtype.val : ↥(({a, b} : Finset (Euc 1)) : Set (Euc 1)) → Euc 1) := by
  have hrng : (({a, b} : Finset (Euc 1)) : Set (Euc 1)) = Set.range ![a, b] := by
    ext v; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      Set.mem_range]
    exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  rw [hrng]
  refine AffineIndependent.range ?_
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hsum j
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 a,
    Finset.weightedVSubOfPoint_apply] at hsum
  simp only [vsub_eq_sub, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, sub_self,
    smul_zero, Matrix.cons_val_one, zero_add] at hsum hw0
  have h0 := congr_arg (fun z : Euc 1 ↦ z 0) hsum
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
    WithLp.ofLp_sub, Pi.sub_apply] at h0
  have hba0 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (by ext m; fin_cases m; exact h.symm)
  have hw1 : w 1 = 0 := (mul_eq_zero.mp (by linear_combination h0 :
    w 1 * (b 0 - a 0) = 0)).resolve_right hba0
  fin_cases j <;> dsimp <;> linarith

/-- Construct the full simplex `SimplicialComplex` on an affinely independent `Finset`. -/
@[expose] noncomputable def simplexComplex {n : ℕ} (S : Finset (Euc n))
    (hS : AffineIndependent ℝ (Subtype.val : ↥(S : Set (Euc n)) → Euc n)) :
    SimplicialComplex ℝ (Euc n) :=
  SimplicialComplex.ofAffineIndependent
    { faces := {s : Finset (Euc n) | s.Nonempty ∧ s ⊆ S}
      isRelLowerSet_faces := fun _ ⟨hsne, hsS⟩ ↦
        ⟨hsne, fun _ hts ht ↦ ⟨ht, hts.trans hsS⟩⟩ }
    (hS.mono fun _ hx ↦ by
      simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_coe] at hx
      obtain ⟨_, ⟨_, hsS⟩, hxs⟩ := hx; exact hsS hxs)

/-- Characterization of faces of `simplexComplex S hS`. -/
theorem mem_simplexComplex_faces {n : ℕ} {S : Finset (Euc n)}
    {hS : AffineIndependent ℝ (Subtype.val : ↥(S : Set (Euc n)) → Euc n)}
    {s : Finset (Euc n)} :
    s ∈ (simplexComplex S hS).faces ↔ s.Nonempty ∧ s ⊆ S := Iff.rfl

/-- The geometric realization of `simplexComplex S hS` equals `convexHull ℝ S`. -/
theorem simplexComplex_space_eq {n : ℕ} {S : Finset (Euc n)} (hSne : S.Nonempty)
    (hS : AffineIndependent ℝ (Subtype.val : ↥(S : Set (Euc n)) → Euc n)) :
    (simplexComplex S hS).space = convexHull ℝ (S : Set (Euc n)) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (SimplicialComplex.convexHull_subset_space
      (mem_simplexComplex_faces.mpr ⟨hSne, Finset.Subset.rfl⟩))
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs

/-- The vertex set of `simplexComplex S hS` equals `S`. -/
theorem simplexComplex_vertices_eq {n : ℕ} {S : Finset (Euc n)}
    (hS : AffineIndependent ℝ (Subtype.val : ↥(S : Set (Euc n)) → Euc n)) :
    (simplexComplex S hS).vertices = (S : Set (Euc n)) := by
  ext v; simp [SimplicialComplex.vertices, mem_simplexComplex_faces]

/-- Any three non-collinear points in `Euc 2` (nonzero 2D determinant) are affinely
independent. -/
theorem affineIndependent_tri2 {a b c : Euc 2}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) ≠ 0) :
    AffineIndependent ℝ
      (Subtype.val : ↥(({a, b, c} : Finset (Euc 2)) : Set (Euc 2)) → Euc 2) := by
  have hω : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw0 hsum j
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 a,
      Finset.weightedVSubOfPoint_apply] at hsum
    simp only [vsub_eq_sub, Fin.sum_univ_three] at hsum hw0
    have h0 := congr_arg (fun q : Euc 2 ↦ q 0) hsum
    have h1 := congr_arg (fun q : Euc 2 ↦ q 1) hsum
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, sub_self,
      smul_zero, Matrix.cons_val_one, zero_add, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hw1 : w 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination (c 1 - a 1) * h0 - (c 0 - a 0) * h1 :
        ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) * w 1 = 0)).resolve_left hdet
    have hw2 : w 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -(b 1 - a 1) * h0 + (b 0 - a 0) * h1 :
        ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) * w 2 = 0)).resolve_left hdet
    fin_cases j <;> dsimp <;> [linarith; exact hw1; exact hw2]
  have hrng : (({a, b, c} : Finset (Euc 2)) : Set (Euc 2)) = Set.range ![a, b, c] := by
    ext v
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  rw [hrng]; exact hω.range

/-- Convex combination weights on 3 distinct vertices `a, b, c` in `Euc 2`. -/
theorem tri_combo_props {a b c x : Euc 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {wa wb wc : ℝ} (ha0 : 0 ≤ wa) (hb0 : 0 ≤ wb) (hc0 : 0 ≤ wc)
    (hsum : wa + wb + wc = 1) (hx : wa • a + wb • b + wc • c = x) :
    let w : Euc 2 → ℝ := fun v ↦ if v = a then wa else if v = b then wb else if v = c then wc else 0
    x ∈ convexHull ℝ (({a, b, c} : Finset (Euc 2)) : Set (Euc 2)) ∧
      (∑ v ∈ ({a, b, c} : Finset (Euc 2)), w v = 1) ∧
      (∑ v ∈ ({a, b, c} : Finset (Euc 2)), w v • v = x) := by
  intro w
  have hw0 : ∀ v ∈ ({a, b, c} : Finset (Euc 2)), 0 ≤ w v := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp [w, ha0]
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · simp [w, hab.symm, hb0]
      · rw [Finset.mem_singleton.mp hv'']; simp [w, hac.symm, hbc.symm, hc0]
  have hw1 : ∑ v ∈ ({a, b, c} : Finset (Euc 2)), w v = 1 := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]; linarith
  have hwx : ∑ v ∈ ({a, b, c} : Finset (Euc 2)), w v • v = x := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]; rw [← add_assoc]; exact hx
  exact ⟨Finset.mem_convexHull'.mpr ⟨w, hw0, hw1, hwx⟩, hw1, hwx⟩

/-- Global barycentric coordinates of `x` in a 3-vertex face `{a, b, c} ∈ K.faces`. -/
theorem baryCoordComplex_tri {K : SimplicialComplex ℝ (Euc 2)}
    {a b c x : Euc 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ({a, b, c} : Finset (Euc 2)) ∈ K.faces)
    {wa wb wc : ℝ} (ha0 : 0 ≤ wa) (hb0 : 0 ≤ wb) (hc0 : 0 ≤ wc)
    (hsum : wa + wb + wc = 1) (hx : wa • a + wb • b + wc • c = x) :
    baryCoordComplex K x a = wa ∧ baryCoordComplex K x b = wb ∧
      baryCoordComplex K x c = wc ∧
      ∀ v ∉ ({a, b, c} : Finset (Euc 2)), baryCoordComplex K x v = 0 := by
  let w : Euc 2 → ℝ := fun v ↦ if v = a then wa else if v = b then wb else if v = c then wc else 0
  obtain ⟨hhull, hw1, hwx⟩ := tri_combo_props hab hac hbc ha0 hb0 hc0 hsum hx
  have hw0 : ∀ v ∉ ({a, b, c} : Finset (Euc 2)), w v = 0 := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [w, hv.1, hv.2.1, hv.2.2]
  rw [← baryCoordComplex_unique_on_face hs hhull hw1 hwx hw0]
  exact ⟨by simp only [↓reduceIte], by simp only [hab.symm, ↓reduceIte],
    by simp only [hac.symm, hbc.symm, ↓reduceIte], hw0⟩

private lemma mem_convexHull_triEx_halfspace {σ : ℝ} {c : Euc 2}
    (hc : 0 < σ * (c 0 + c 1)) {s : Finset (Euc 2)}
    (hs : s ⊆ {c, pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)})
    {x : Euc 2} (hx : x ∈ convexHull ℝ (s : Set (Euc 2))) :
    0 ≤ σ * (x 0 + x 1) ∧ (x 0 + x 1 = 0 →
      x ∈ convexHull ℝ
        ((s ∩ {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)} :
          Finset (Euc 2)) : Set (Euc 2))) := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hge : ∀ v ∈ s, 0 ≤ σ * (v 0 + v 1) := fun v hv ↦ by
    rcases Finset.mem_insert.mp (hs hv) with rfl | hv'
    · exact hc.le
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · norm_num [pt2]
      · rw [Finset.mem_singleton.mp hv'']; norm_num [pt2]
  have hsum_add : σ * (x 0 + x 1) = ∑ v ∈ s, w v * (σ * (v 0 + v 1)) := by
    rw [← hwx]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hsum_add ▸ Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw0 v hv) (hge v hv), fun heq ↦ ?_⟩
  have hzero : ∀ v ∈ s, w v * (σ * (v 0 + v 1)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦ mul_nonneg (hw0 v hv) (hge v hv)).mp
      (by rw [← hsum_add, heq, mul_zero])
  have hdrop : ∀ v ∈ s, v ∉ s ∩ {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)} → w v = 0 := by
    intro v hv hnot
    have hvc : v = c := by
      rcases Finset.mem_insert.mp (hs hv) with rfl | hv'
      · rfl
      · exact absurd (Finset.mem_inter.mpr ⟨hv, by simpa using hv'⟩) hnot
    subst hvc; exact (mul_eq_zero.mp (hzero _ hv)).resolve_right hc.ne'
  rw [Finset.mem_convexHull']
  refine ⟨w, fun v hv ↦ hw0 v (Finset.inter_subset_left hv), ?_, ?_⟩
  · rw [Finset.sum_subset Finset.inter_subset_left hdrop]; exact hw1
  · rw [Finset.sum_subset Finset.inter_subset_left fun v hv hnot ↦ by
      rw [hdrop v hv hnot, zero_smul]]; exact hwx

private lemma inter_convexHull_diag {s t : Finset (Euc 2)}
    (hs : s ⊆ {pt2 (-1 / 4) (-1 / 4), pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)})
    (ht : t ⊆ {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4), pt2 (1 / 4) (1 / 4)})
    {x : Euc 2} (hxs : x ∈ convexHull ℝ (s : Set (Euc 2)))
    (hxt : x ∈ convexHull ℝ (t : Set (Euc 2))) :
    x ∈ convexHull ℝ ((s ∩ t : Finset (Euc 2)) : Set (Euc 2)) := by
  let d : Finset (Euc 2) := {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)}
  have h1 := mem_convexHull_triEx_halfspace (σ := -1) (c := pt2 (-1 / 4) (-1 / 4))
    (by norm_num [pt2]) hs hxs
  have ht' : t ⊆ {pt2 (1 / 4) (1 / 4), pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)} :=
    ht.trans (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)
  have h2 := mem_convexHull_triEx_halfspace (σ := 1) (c := pt2 (1 / 4) (1 / 4))
    (by norm_num [pt2]) ht' hxt
  have heq : x 0 + x 1 = 0 := by linarith [h1.1, h2.1]
  have hind : AffineIndependent ℝ (Subtype.val : ↥((s ∩ d ∪ t ∩ d : Finset (Euc 2)) :
      Set (Euc 2)) → Euc 2) := by
    refine (affineIndependent_tri2 (a := pt2 (-1 / 4) (-1 / 4)) (b := pt2 (-1 / 4) (1 / 4))
      (c := pt2 (1 / 4) (-1 / 4)) (by norm_num [pt2])).mono (Finset.coe_subset.mpr fun v hv ↦ ?_)
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hs (Finset.inter_subset_left hv1)
    · have hv' := Finset.inter_subset_right hv2
      simp only [d, Finset.mem_insert, Finset.mem_singleton] at hv' ⊢; tauto
  refine convexHull_mono (Finset.coe_subset.mpr (Finset.inter_subset_inter
    (Finset.inter_subset_left (s₂ := d)) (Finset.inter_subset_left (s₂ := d)))) ?_
  rw [Finset.coe_inter, hind.convexHull_inter Finset.subset_union_left Finset.subset_union_right]
  exact ⟨h1.2 heq, h2.2 heq⟩

/-- Two-triangle Delaunay complex `K_ex` on the translated square
`{(-1/4, -1/4), (-1/4, 1/4), (1/4, -1/4), (1/4, 1/4)}` of Worked Example 1. -/
noncomputable def K_ex : SimplicialComplex ℝ (Euc 2) :=
  let t₁ : Finset (Euc 2) := {pt2 (-1 / 4) (-1 / 4), pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)}
  let t₂ : Finset (Euc 2) := {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4), pt2 (1 / 4) (1 / 4)}
  have hind₁ : AffineIndependent ℝ (Subtype.val : ↥(t₁ : Set (Euc 2)) → Euc 2) :=
    affineIndependent_tri2 (by norm_num [pt2])
  have hind₂ : AffineIndependent ℝ (Subtype.val : ↥(t₂ : Set (Euc 2)) → Euc 2) :=
    affineIndependent_tri2 (by norm_num [pt2])
  SimplicialComplex.ofErase
    (faces := {s : Finset (Euc 2) | s ⊆ t₁ ∨ s ⊆ t₂})
    (indep := fun _ h ↦ h.elim (fun hs ↦ hind₁.mono (Finset.coe_subset.mpr hs))
      (fun hs ↦ hind₂.mono (Finset.coe_subset.mpr hs)))
    (down_closed := show IsLowerSet {s : Finset (Euc 2) | s ⊆ t₁ ∨ s ⊆ t₂} from
      fun _ _ hts h ↦ h.elim (fun hs ↦ Or.inl (hts.trans hs)) (fun hs ↦ Or.inr (hts.trans hs)))
    (inter_subset_convexHull := by
      rintro s (hs | hs) t (ht | ht) x ⟨hxs, hxt⟩
      · rw [(hind₁.mono (Finset.coe_subset.mpr (Finset.union_subset hs ht))).convexHull_inter
          Finset.subset_union_left Finset.subset_union_right]; exact ⟨hxs, hxt⟩
      · rw [← Finset.coe_inter]; exact inter_convexHull_diag hs ht hxs hxt
      · rw [← Finset.coe_inter, Finset.inter_comm]; exact inter_convexHull_diag ht hs hxt hxs
      · rw [(hind₂.mono (Finset.coe_subset.mpr (Finset.union_subset hs ht))).convexHull_inter
          Finset.subset_union_left Finset.subset_union_right]; exact ⟨hxs, hxt⟩)

/-- Characterization of faces of `K_ex`. -/
theorem mem_K_ex_faces {s : Finset (Euc 2)} :
    s ∈ K_ex.faces ↔
      (s ⊆ {pt2 (-1 / 4) (-1 / 4), pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)} ∨
        s ⊆ {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4), pt2 (1 / 4) (1 / 4)}) ∧
        s.Nonempty := by
  dsimp only [K_ex]
  rw [SimplicialComplex.ofErase_faces]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty]

end Helpers

section Lemma3Counterexample

/-- The `i`-th unit interval edge `{pt1 (i - 2), pt1 (i - 1)}` for `i : Fin 4`. -/
noncomputable def unitEdge1d (i : Fin 4) : Finset (Euc 1) :=
  {pt1 ((i.1 : ℝ) - 2), pt1 ((i.1 : ℝ) - 1)}

/-- Each 1D unit interval edge `unitEdge1d i` is affinely independent. -/
theorem affineIndependent_unitEdge1d (i : Fin 4) :
    AffineIndependent ℝ (Subtype.val : ↥(unitEdge1d i : Set (Euc 1)) → Euc 1) :=
  affineIndependent_pair (pt1_ne (by linarith))

/-- Identify endpoints of `unitEdge1d i` from shifted coordinate equalities. -/
theorem mem_unitEdge1d_of_eq {i : Fin 4} {r : ℝ}
    (hr : r + 2 = (i.1 : ℝ) ∨ r + 1 = (i.1 : ℝ)) :
    pt1 r = pt1 ((i.1 : ℝ) - 2) ∨ pt1 r = pt1 ((i.1 : ℝ) - 1) := by
  rcases hr with h | h <;> [left; right] <;> congr 1 <;> linarith

/-- Any point in the convex hull of a subface of `unitEdge1d i` lies in `[i - 2, i - 1]`. -/
theorem mem_convexHull_unitEdge1d {i : Fin 4} {s : Finset (Euc 1)} (hs : s ⊆ unitEdge1d i)
    {x : Euc 1} (hx : x ∈ convexHull ℝ (s : Set (Euc 1))) :
    (i.1 : ℝ) - 2 ≤ x 0 ∧ x 0 ≤ (i.1 : ℝ) - 1 := by
  have hx' : x ∈ convexHull ℝ (unitEdge1d i : Set (Euc 1)) :=
    convexHull_mono (Finset.coe_subset.mpr hs) hx
  rw [Finset.mem_convexHull'] at hx'
  obtain ⟨w, hw0, hw1, hwx⟩ := hx'
  have hne : pt1 ((i.1 : ℝ) - 2) ≠ pt1 ((i.1 : ℝ) - 1) := pt1_ne (by linarith)
  rw [← hwx]
  simp only [unitEdge1d, Finset.sum_pair hne, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pt1_apply] at hw1 ⊢
  have hwa : 0 ≤ w (pt1 ((i.1 : ℝ) - 2)) := hw0 _ (by simp [unitEdge1d])
  have hwb : 0 ≤ w (pt1 ((i.1 : ℝ) - 1)) := hw0 _ (by simp [unitEdge1d])
  constructor <;> nlinarith

/-- An endpoint of `unitEdge1d i` belonging to `convexHull ℝ s` belongs to `s`. -/
theorem mem_of_mem_convexHull_of_subset_unitEdge1d {i : Fin 4} {s : Finset (Euc 1)}
    (hs : s ⊆ unitEdge1d i) {x : Euc 1} (hx : x ∈ convexHull ℝ (s : Set (Euc 1)))
    (hx_eq : x = pt1 ((i.1 : ℝ) - 2) ∨ x = pt1 ((i.1 : ℝ) - 1)) :
    x ∈ s := by
  rcases subset_pair_cases (convexHull_nonempty_iff.mp ⟨x, hx⟩) hs with hs_eq | hs_eq | hs_eq <;>
    rw [hs_eq] at hx ⊢
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx; simp [hx]
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx; simp [hx]
  · rcases hx_eq with rfl | rfl <;> simp

/-- Four-interval 1D Delaunay complex `K_V` on `{-2, -1, 0, 1, 2} ⊂ ℝ¹`. -/
noncomputable def K_V_1d : SimplicialComplex ℝ (Euc 1) :=
  SimplicialComplex.ofErase
    (faces := {s : Finset (Euc 1) | ∃ i : Fin 4, s ⊆ unitEdge1d i})
    (indep := fun _ ⟨i, hs⟩ ↦ (affineIndependent_unitEdge1d i).mono (Finset.coe_subset.mpr hs))
    (down_closed := fun _ _ hts ⟨i, hs⟩ ↦ ⟨i, hts.trans hs⟩)
    (inter_subset_convexHull := by
      have hcross : ∀ {i j : Fin 4}, i.1 < j.1 → ∀ {s t : Finset (Euc 1)},
          s ⊆ unitEdge1d i → t ⊆ unitEdge1d j → ∀ {x : Euc 1},
          x ∈ convexHull ℝ (s : Set (Euc 1)) → x ∈ convexHull ℝ (t : Set (Euc 1)) →
          x ∈ convexHull ℝ ((s ∩ t : Finset (Euc 1)) : Set (Euc 1)) := by
        intro i j hij s t hs ht x hxs hxt
        have hxi := mem_convexHull_unitEdge1d hs hxs
        have hxj := mem_convexHull_unitEdge1d ht hxt
        have hj1 : j.1 = i.1 + 1 := by
          have : j.1 ≤ i.1 + 1 := by exact_mod_cast (by linarith : (j.1 : ℝ) ≤ i.1 + 1)
          omega
        have hjR : (j.1 : ℝ) = i.1 + 1 := by exact_mod_cast hj1
        have hx_pt : x = pt1 ((i.1 : ℝ) - 1) := by
          ext m; fin_cases m; simp only [pt1_apply, Fin.zero_eta]; linarith
        have hx_pt' : pt1 ((i.1 : ℝ) - 1) = pt1 ((j.1 : ℝ) - 2) := by congr 1; linarith
        subst hx_pt
        exact subset_convexHull ℝ _ (Finset.mem_inter.mpr
          ⟨mem_of_mem_convexHull_of_subset_unitEdge1d hs hxs (Or.inr rfl),
           mem_of_mem_convexHull_of_subset_unitEdge1d ht hxt (Or.inl hx_pt')⟩)
      rintro s ⟨i, hs⟩ t ⟨j, ht⟩ x ⟨hxs, hxt⟩
      rcases lt_trichotomy i.1 j.1 with hij | hij | hij
      · rw [← Finset.coe_inter]; exact hcross hij hs ht hxs hxt
      · have hij' : i = j := Fin.ext hij; subst hij'
        rw [((affineIndependent_unitEdge1d i).mono (Finset.coe_subset.mpr
          (Finset.union_subset hs ht))).convexHull_inter
          Finset.subset_union_left Finset.subset_union_right]; exact ⟨hxs, hxt⟩
      · rw [← Finset.coe_inter, Finset.inter_comm]; exact hcross hij ht hs hxt hxs)

/-- Single-edge 1D complex `K_U` on `U = {-2, 2} ⊂ ℝ¹`. -/
noncomputable def K_U_1d : SimplicialComplex ℝ (Euc 1) :=
  simplexComplex {pt1 (-2), pt1 2}
    (affineIndependent_pair fun h ↦ by
      have := congr_arg (fun z : Euc 1 ↦ z 0) h; norm_num at this)

/-- Binary class labels on `ℝ¹`: `0` on `{-2, -1, 1, 2}` and `1` at `0`. -/
noncomputable def label_1d (x : Euc 1) : Fin 2 :=
  if x 0 = 0 then 1 else 0

/-- **Counterexample to unguarded Lemma 3 (`\label{lemma:smnn-optimo}`, Section 3, lines 504–524)**:
with $V = \{-2, -1, 0, 1, 2\}$, $U = \{-2, 2\}$, and labels $(0, 0, 1, 0, 0)$, adjacent vertices in
`K_V_1d` agree in label yet $\arg\max \varphi_U(0) = \{0\} \ne \{1\} = \arg\max \varphi(0)$. -/
theorem lemma3_unguarded_counterexample :
    let ωU : Fin 2 → Euc 1 := ![pt1 (-2), pt1 2]
    let V : Finset (Euc 1) := {pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2}
    (∀ u ∈ ({pt1 (-2), pt1 2} : Finset (Euc 1)),
      ∀ v ∈ V, ({v, u} : Finset (Euc 1)) ∈ K_V_1d.faces → label_1d v = label_1d u) ∧
    (0 : Euc 1) ∈ K_U_1d.space ∧
    argmaxSet (smnnPhiU K_U_1d 3 ωU
      (smnnWeightMatrix ωU (fun u ↦ oneHotVec (label_1d u))) 0) ≠
    {j : Fin 2 | j.succ ∈ argmaxSet (fun h : Fin 3 ↦
      simplicialMap K_V_1d V (classificationVertexMap V label_1d) 0 h)} := by
  intro ωU V
  have hne_m2_2 : pt1 (-2) ≠ pt1 2 := pt1_ne (by norm_num)
  have h0_eq : (0 : Euc 1) = pt1 0 := by ext i; fin_cases i; simp [pt1]
  have h0s : (0 : Euc 1) ∈ convexHull ℝ (({pt1 (-2), pt1 2} : Finset (Euc 1)) : Set (Euc 1)) := by
    rw [Finset.mem_convexHull']
    refine ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, by simp [Finset.sum_pair hne_m2_2]; norm_num, ?_⟩
    ext i; fin_cases i
    simp only [Finset.sum_pair hne_m2_2, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, pt1_apply, WithLp.ofLp_zero, Pi.zero_apply]; norm_num
  have hs_face : ({pt1 (-2), pt1 2} : Finset (Euc 1)) ∈ K_U_1d.faces :=
    mem_simplexComplex_faces.mpr ⟨Finset.insert_nonempty _ _, Finset.Subset.rfl⟩
  have h0_mem : (0 : Euc 1) ∈ K_U_1d.space :=
    SimplicialComplex.convexHull_subset_space hs_face h0s
  refine ⟨?_, h0_mem, ?_⟩
  · intro u hu v _ hedge
    obtain ⟨⟨i, hsub⟩, _⟩ := hedge
    have hvu := hsub (Finset.mem_insert_self v {u})
    have huu := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [unitEdge1d, Finset.mem_insert, Finset.mem_singleton] at hvu huu
    have hu0 : u 0 = -2 ∨ u 0 = 2 := by rcases hu with rfl | rfl <;> simp [pt1_apply]
    have hvu0 : v 0 = (i.1 : ℝ) - 2 ∨ v 0 = (i.1 : ℝ) - 1 := by
      rcases hvu with rfl | rfl <;> simp [pt1_apply]
    have huu0 : u 0 = (i.1 : ℝ) - 2 ∨ u 0 = (i.1 : ℝ) - 1 := by
      rcases huu with rfl | rfl <;> simp [pt1_apply]
    have hu_ne0 : u 0 ≠ 0 := by rcases hu0 with h | h <;> linarith
    have hv_ne0 : v 0 ≠ 0 := by
      rcases hu0 with h0 | h0 <;> rcases hvu0 with h1 | h1 <;> rcases huu0 with h2 | h2 <;> linarith
    simp [label_1d, hv_ne0, hu_ne0]
  · intro heq
    have hVsub : K_V_1d.vertices ⊆ (V : Set (Euc 1)) := fun z ⟨⟨i, hsub⟩, _⟩ ↦ by
      have hzi := hsub (Finset.mem_singleton_self z)
      simp only [unitEdge1d, Finset.mem_insert, Finset.mem_singleton] at hzi
      fin_cases i <;> rcases hzi with rfl | rfl <;> norm_num [V, pt1]
    have hvert0 : pt1 0 ∈ K_V_1d.vertices :=
      ⟨⟨1, fun z hz ↦ by rw [Finset.mem_singleton] at hz; subst hz; simp [unitEdge1d]⟩, by simp⟩
    have hphi_val : ∀ h : Fin 3,
        simplicialMap K_V_1d V (classificationVertexMap V label_1d) 0 h =
          if h = 2 then 1 else 0 := fun h ↦ by
      rw [h0_eq, simplicialMap_vertex hVsub _ hvert0]
      simp [classificationVertexMap_of_mem label_1d (by simp [V] : pt1 0 ∈ V), label_1d]
    have h1_in_rhs : (1 : Fin 2) ∈
        {j : Fin 2 | j.succ ∈ argmaxSet (fun h : Fin 3 ↦
          simplicialMap K_V_1d V (classificationVertexMap V label_1d) 0 h)} := fun h ↦ by
      dsimp only; fin_cases h <;> simp [hphi_val]
    rw [← heq, smnnPhiU_def, argmaxSet_softmax] at h1_in_rhs
    have hle0 := h1_in_rhs 0
    have hinjU : Function.Injective ωU :=
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [ωU]
    have hUsub : K_U_1d.vertices ⊆ (Finset.univ.image ωU : Set (Euc 1)) := by
      simp only [K_U_1d, simplexComplex_vertices_eq, Finset.coe_image,
        Finset.coe_insert, Finset.coe_singleton]
      rintro z (rfl | rfl) <;> [exact ⟨0, Finset.mem_univ _, rfl⟩; exact ⟨1, Finset.mem_univ _,
        rfl⟩]
    have hfeat : smnnExtFeatureVec K_U_1d 3 ωU 0 = smnnFeatureVec K_U_1d ωU 0 := by
      ext t; exact congr_fun (extBaryCoord_eq_of_mem_space K_U_1d 3 h0_mem) (ωU t)
    have heval := smnnEval_eq_simplicialMap K_U_1d ωU hinjU (fun u ↦ oneHotVec (label_1d u)) 0
    have hlogit0 :
        ((smnnWeightMatrix ωU (fun u ↦ oneHotVec (label_1d u))).mulVec
          (smnnExtFeatureVec K_U_1d 3 ωU 0)) 0 = 1 := by
      have he0 := congr_arg (fun y : Euc 2 ↦ y 0) heval
      simp only [smnnEval_apply] at he0
      rw [hfeat, he0, simplicialMap_eq_sum_face hUsub _ hs_face h0s, Finset.sum_pair hne_m2_2]
      have hsum_b : baryCoordFace {pt1 (-2), pt1 2} (K_U_1d.indep hs_face) h0s (pt1 (-2)) +
          baryCoordFace {pt1 (-2), pt1 2} (K_U_1d.indep hs_face) h0s (pt1 2) = 1 := by
        simpa [Finset.sum_pair hne_m2_2] using sum_baryCoordFace_eq_one (K_U_1d.indep hs_face) h0s
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        label_1d, pt1_apply, oneHotVec_apply]; norm_num; exact hsum_b
    have hlogit1 :
        ((smnnWeightMatrix ωU (fun u ↦ oneHotVec (label_1d u))).mulVec
          (smnnExtFeatureVec K_U_1d 3 ωU 0)) 1 = 0 := by
      have he1 := congr_arg (fun y : Euc 2 ↦ y 1) heval
      simp only [smnnEval_apply] at he1
      rw [hfeat, he1, simplicialMap_eq_sum_face hUsub _ hs_face h0s, Finset.sum_pair hne_m2_2]
      simp [label_1d, pt1]
    linarith

private lemma dist_pt1 (a b : ℝ) : dist (pt1 a) (pt1 b) = |a - b| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [pt1_apply, Real.sqrt_sq_eq_abs]

private lemma isDelaunaySimplex_singleton_int (V : Finset (Euc 1))
    (hV : ∀ w ∈ V, ∃ m : ℤ, w = pt1 m) {a : ℤ} (ha : pt1 (a : ℝ) ∈ V) :
    IsDelaunaySimplex V {pt1 (a : ℝ)} := by
  refine ⟨Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty _,
    affineIndependent_of_subsingleton ℝ _, pt1 ((a : ℝ) + 1 / 4), 1 / 4, by norm_num, ?_, ?_⟩
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; rw [dist_pt1]; norm_num [abs_of_neg]
  · intro w hw hwnot
    obtain ⟨m, rfl⟩ := hV w hw
    have hne : m ≠ a := fun h ↦ hwnot (by simp [h])
    rw [dist_pt1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (m : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hm : (a : ℝ) + 1 ≤ m := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith

private lemma isDelaunaySimplex_unitEdge_int (V : Finset (Euc 1))
    (hV : ∀ w ∈ V, ∃ m : ℤ, w = pt1 m) {k : ℤ}
    (hk0 : pt1 (k : ℝ) ∈ V) (hk1 : pt1 ((k : ℝ) + 1) ∈ V) :
    IsDelaunaySimplex V {pt1 (k : ℝ), pt1 ((k : ℝ) + 1)} := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨hk0, Finset.singleton_subset_iff.mpr hk1⟩,
    Finset.insert_nonempty _ _, affineIndependent_pair (pt1_ne (by linarith)),
    pt1 ((k : ℝ) + 1 / 2), 1 / 2, by norm_num, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> rw [dist_pt1] <;> norm_num [abs_of_neg, abs_of_pos]
  · intro w hw hwnot
    obtain ⟨m, rfl⟩ := hV w hw
    have hmk : m ≠ k := fun h ↦ hwnot (by simp [h])
    have hmk1 : m ≠ k + 1 := fun h ↦ hwnot (by simp [h])
    rw [dist_pt1]
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · have hm : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hm : (k : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : k + 2 ≤ m)
      rw [abs_of_pos (by linarith)]; linarith

private lemma dist_pt1_c (x c : Euc 1) : dist x c = |x 0 - c 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma singleton_mem_K_V_1d {x : ℝ}
    (hx : pt1 x ∈ ({pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2} : Finset (Euc 1))) :
    ({pt1 x} : Finset (Euc 1)) ∈ K_V_1d.faces := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h <;> rw [h]
  · exact ⟨⟨0, Finset.singleton_subset_iff.mpr (by norm_num [unitEdge1d])⟩,
      Finset.singleton_ne_empty _⟩
  · exact ⟨⟨1, Finset.singleton_subset_iff.mpr (by norm_num [unitEdge1d])⟩,
      Finset.singleton_ne_empty _⟩
  · exact ⟨⟨2, Finset.singleton_subset_iff.mpr (by norm_num [unitEdge1d])⟩,
      Finset.singleton_ne_empty _⟩
  · exact ⟨⟨3, Finset.singleton_subset_iff.mpr (by norm_num [unitEdge1d])⟩,
      Finset.singleton_ne_empty _⟩
  · exact ⟨⟨3, Finset.singleton_subset_iff.mpr (by norm_num [unitEdge1d])⟩,
      Finset.singleton_ne_empty _⟩

private lemma pair_mem_K_V_1d_of_bounds {a b : ℝ} (hab : a < b)
    (ha : pt1 a ∈ ({pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2} : Finset (Euc 1)))
    (hb : pt1 b ∈ ({pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2} : Finset (Euc 1)))
    (hgap : ∀ m : ℝ, pt1 m ∈ ({pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2} : Finset (Euc 1)) →
      a < m → m < b → False) :
    ({pt1 a, pt1 b} : Finset (Euc 1)) ∈ K_V_1d.faces := by
  have hmem_coord : ∀ t : ℝ,
      pt1 t ∈ ({pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2} : Finset (Euc 1)) →
      t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h | h <;>
      [left; right; right; right; right]
    · exact by simpa [pt1_apply] using congr_arg (fun z : Euc 1 ↦ z 0) h
    · left; exact by simpa [pt1_apply] using congr_arg (fun z : Euc 1 ↦ z 0) h
    · right; left; exact by simpa [pt1_apply] using congr_arg (fun z : Euc 1 ↦ z 0) h
    · right; right; left; exact by simpa [pt1_apply] using congr_arg (fun z : Euc 1 ↦ z 0) h
    · right; right; right; exact by simpa [pt1_apply] using congr_arg (fun z : Euc 1 ↦ z 0) h
  have ha' := hmem_coord a ha
  have hb' := hmem_coord b hb
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl
  · exfalso; linarith
  · exact ⟨⟨0, by norm_num [unitEdge1d]⟩, Finset.insert_ne_empty _ _⟩
  · exfalso; exact hgap (-1) (by simp) (by norm_num) (by norm_num)
  · exfalso; exact hgap (-1) (by simp) (by norm_num) (by norm_num)
  · exfalso; exact hgap (-1) (by simp) (by norm_num) (by norm_num)
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨⟨1, by norm_num [unitEdge1d]⟩, Finset.insert_ne_empty _ _⟩
  · exfalso; exact hgap 0 (by simp) (by norm_num) (by norm_num)
  · exfalso; exact hgap 0 (by simp) (by norm_num) (by norm_num)
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨⟨2, by norm_num [unitEdge1d]⟩, Finset.insert_ne_empty _ _⟩
  · exfalso; exact hgap 1 (by simp) (by norm_num) (by norm_num)
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨⟨3, by norm_num [unitEdge1d]⟩, Finset.insert_ne_empty _ _⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

/-- **Pure 1D Delaunay verification for Lemma 3 counterexample**:
`K_V_1d` and `K_U_1d` are the exact pure 1D Delaunay complexes on `V` and `U`, satisfying all
standing Section 3 hypotheses (`centerOfMass V = 0`, `‖v‖ < 3`, `Convex ℝ K_U_1d.space`,
`K_U_1d.space ∈ nhds 0`, `K_U_1d.space ⊆ Metric.ball 0 3`) and matching labels on `U`. -/
theorem lemma3_1d_isDelaunay :
    let V : Finset (Euc 1) := {pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2}
    let U : Finset (Euc 1) := {pt1 (-2), pt1 2}
    centerOfMass V = 0 ∧
    (∀ v ∈ V, ‖v‖ < 3) ∧
    Convex ℝ K_U_1d.space ∧
    K_U_1d.space ∈ nhds (0 : Euc 1) ∧
    K_U_1d.space ⊆ Metric.ball 0 3 ∧
    IsPureComplex K_V_1d 1 ∧
    IsPureComplex K_U_1d 1 ∧
    (∀ s, s ∈ K_V_1d.faces ↔ IsDelaunaySimplex V s) ∧
    (∀ s, s ∈ K_U_1d.faces ↔ IsDelaunaySimplex U s) ∧
    (∀ u ∈ U, ∀ j : Fin 2,
      oneHotVec (label_1d u) j = classificationVertexMap V label_1d u j.succ) := by
  intro V U
  have hV_int : ∀ w ∈ V, ∃ m : ℤ, w = pt1 m := fun w hw ↦ by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨-2, by norm_num⟩; exact ⟨-1, by norm_num⟩;
       exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩; exact ⟨2, by norm_num⟩]
  have hU_int : ∀ w ∈ U, ∃ m : ℤ, w = pt1 m := fun w hw ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> [exact ⟨-2, by norm_num⟩; exact ⟨2, by norm_num⟩]
  have hne_m2_2 : pt1 (-2) ≠ pt1 2 := pt1_ne (by norm_num)
  have hV_ne : V.Nonempty := ⟨pt1 0, by simp [V]⟩
  have h12 : pt1 (-2) ≠ pt1 (-1) := pt1_ne (by norm_num)
  have h13 : pt1 (-2) ≠ pt1 0 := pt1_ne (by norm_num)
  have h14 : pt1 (-2) ≠ pt1 1 := pt1_ne (by norm_num)
  have h15 : pt1 (-2) ≠ pt1 2 := pt1_ne (by norm_num)
  have h23 : pt1 (-1) ≠ pt1 0 := pt1_ne (by norm_num)
  have h24 : pt1 (-1) ≠ pt1 1 := pt1_ne (by norm_num)
  have h25 : pt1 (-1) ≠ pt1 2 := pt1_ne (by norm_num)
  have h34 : pt1 0 ≠ pt1 1 := pt1_ne (by norm_num)
  have h35 : pt1 0 ≠ pt1 2 := pt1_ne (by norm_num)
  have h45 : pt1 1 ≠ pt1 2 := pt1_ne (by norm_num)
  have hV_com : centerOfMass V = 0 := by
    have hcard : V.card = 5 := by
      simp [V, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    have hsum : ∑ v ∈ V, v = 0 := by
      rw [show V = {pt1 (-2), pt1 (-1), pt1 0, pt1 1, pt1 2} from rfl,
        Finset.sum_insert (by simp [h12, h13, h14, h15]),
        Finset.sum_insert (by simp [h23, h24, h25]),
        Finset.sum_insert (by simp [h34, h35]),
        Finset.sum_insert (by simp [h45]),
        Finset.sum_singleton]
      ext i; rcases Fin.eq_zero i with rfl; simp [pt1]
    rw [centerOfMass_def hV_ne, hcard, hsum, smul_zero]
  have hV_norm : ∀ v ∈ V, ‖v‖ < 3 := fun v hv ↦ by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
        norm_num [pt1_apply]
  have hKU_space : K_U_1d.space = convexHull ℝ (U : Set (Euc 1)) :=
    simplexComplex_space_eq ⟨pt1 (-2), by simp⟩
      (affineIndependent_pair (pt1_ne (by norm_num)))
  have hKU_conv : Convex ℝ K_U_1d.space := hKU_space ▸ convex_convexHull ℝ _
  have hKU_nhds : K_U_1d.space ∈ nhds (0 : Euc 1) := by
    rw [mem_nhds_iff]
    refine ⟨Metric.ball (0 : Euc 1) 1, fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 : |x 0| < 1 := (PiLp.norm_apply_le x 0).trans_lt hx
    rw [hKU_space, Finset.mem_convexHull']
    let w : Euc 1 → ℝ := fun v ↦ if v = pt1 (-2) then (2 - x 0) / 4 else (x 0 + 2) / 4
    have h0 := abs_lt.mp hx0
    refine ⟨w, fun v hv ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [w, ↓reduceIte]; linarith
      · rw [Finset.mem_singleton.mp hv']; simp only [w, hne_m2_2.symm, ↓reduceIte]; linarith
    · rw [Finset.sum_pair hne_m2_2]; simp only [w, ↓reduceIte, hne_m2_2.symm]; ring
    · ext i; rcases Fin.eq_zero i with rfl
      simp only [U, Finset.sum_pair hne_m2_2, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, w, ↓reduceIte, hne_m2_2.symm, pt1_apply]
      ring
  have hKU_ball : K_U_1d.space ⊆ Metric.ball (0 : Euc 1) 3 := fun x hx ↦ by
    rw [hKU_space, Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_one, Fin.isValue, Real.sqrt_sq_eq_abs]
    simp only [U, Finset.sum_pair hne_m2_2, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, pt1_apply] at hw1 ⊢
    have ha := hw0 (pt1 (-2)) (by simp [U])
    have hb := hw0 (pt1 2) (by simp [U])
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  refine ⟨hV_com, hV_norm, hKU_conv, hKU_nhds, hKU_ball, ?_, ?_, ?_, ?_, ?_⟩
  · exact PreAbstractSimplicialComplex.isPure_iff.mpr fun s ⟨⟨i, hsub⟩, _⟩ ↦
      ⟨unitEdge1d i, ⟨⟨i, Finset.Subset.rfl⟩, by simp [unitEdge1d]⟩,
        hsub, Finset.card_pair (pt1_ne (by linarith))⟩
  · exact PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦
      ⟨U, mem_simplexComplex_faces.mpr ⟨Finset.insert_nonempty _ _, Finset.Subset.rfl⟩,
        (mem_simplexComplex_faces.mp hs).2, Finset.card_pair hne_m2_2⟩
  · intro s
    constructor
    · intro hs
      have hne := K_V_1d.nonempty_of_mem_faces hs
      obtain ⟨⟨i, hsub⟩, _⟩ := hs
      rcases subset_pair_cases hne hsub with hs_eq | hs_eq | hs_eq <;> rw [hs_eq]
      · rw [show (i.1 : ℝ) - 2 = (((i.1 : ℤ) - 2 : ℤ) : ℝ) by push_cast; ring]
        exact isDelaunaySimplex_singleton_int V hV_int (by fin_cases i <;> norm_num [V, pt1])
      · rw [show (i.1 : ℝ) - 1 = (((i.1 : ℤ) - 1 : ℤ) : ℝ) by push_cast; ring]
        exact isDelaunaySimplex_singleton_int V hV_int (by fin_cases i <;> norm_num [V, pt1])
      · rw [show (i.1 : ℝ) - 2 = (((i.1 : ℤ) - 2 : ℤ) : ℝ) by push_cast; ring,
          show (i.1 : ℝ) - 1 = ((((i.1 : ℤ) - 2 : ℤ) : ℝ) + 1) by push_cast; ring]
        exact isDelaunaySimplex_unitEdge_int V hV_int
          (by fin_cases i <;> norm_num [V, pt1]) (by fin_cases i <;> norm_num [V, pt1])
    · rintro ⟨hsV, hsne, -, c, r, hr, hsurf, hout⟩
      have hs_pair : s ⊆ {pt1 (c 0 - r), pt1 (c 0 + r)} := by
        intro v hv
        have hd := hsurf v hv
        rw [dist_pt1_c] at hd
        rcases (abs_eq hr.le).mp hd with h | h
        · have hv0 : v 0 = c 0 + r := by linarith
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
            ext i; fin_cases i; exact hv0))
        · have hv0 : v 0 = c 0 - r := by linarith
          exact Finset.mem_insert.mpr (Or.inl (by
            ext i; fin_cases i; exact hv0))
      rcases subset_pair_cases hsne hs_pair with hs_eq | hs_eq | hs_eq <;> rw [hs_eq]
      · exact singleton_mem_K_V_1d (hsV (hs_eq ▸ Finset.mem_singleton_self _))
      · exact singleton_mem_K_V_1d (hsV (hs_eq ▸ Finset.mem_singleton_self _))
      · refine pair_mem_K_V_1d_of_bounds (by linarith)
          (hsV (hs_eq ▸ Finset.mem_insert_self _ _))
          (hsV (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (fun m hmV hm1 hm2 ↦ ?_)
        have hm_not : pt1 m ∉ s := by
          rw [hs_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pt1_ne hm1.ne', pt1_ne hm2.ne⟩
        have hlt := hout (pt1 m) hmV hm_not
        rw [dist_pt1_c, pt1_apply] at hlt
        have hlt' : |m - c 0| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
  · intro s
    constructor
    · intro hs
      have hind := K_U_1d.indep hs
      have hne := K_U_1d.nonempty_of_mem_faces hs
      rcases subset_pair_cases hne (mem_simplexComplex_faces.mp hs).2 with hs_eq | hs_eq | hs_eq <;>
        rw [hs_eq]
      · rw [show pt1 (-2) = pt1 ((-2 : ℤ) : ℝ) by norm_num]
        exact isDelaunaySimplex_singleton_int U hU_int (a := -2) (by norm_num [U])
      · rw [show pt1 2 = pt1 ((2 : ℤ) : ℝ) by norm_num]
        exact isDelaunaySimplex_singleton_int U hU_int (a := 2) (by norm_num [U])
      · refine ⟨Finset.Subset.rfl, hs_eq ▸ hne, hs_eq ▸ hind, pt1 0, 2, by norm_num, fun v hv ↦ ?_,
          fun _ hw hwnot ↦ absurd hw hwnot⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> rw [dist_pt1] <;> norm_num
    · rintro ⟨hsU, hsne, -⟩
      exact mem_simplexComplex_faces.mpr ⟨hsne, hsU⟩
  · intro u hu j
    have huV : u ∈ V := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [V]
    simp [classificationVertexMap_of_mem label_1d huV]

end Lemma3Counterexample

end Papers.arxiv_2306_00010
