module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.DifferentialGraded.Formality
public import PaperLib.Algebra.DifferentialGraded.TripleMassey
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2304_10296.ExteriorCDGA

/-!
# Quadruple Massey Products Vanishing Under Field Extension (Section 3.2)

This module formalizes Section 3.2 and Theorem 1.1(3) of Milivojevic
(`arXiv:2304.10296`):

1. **Mixed polynomial-exterior CDGA `quadrupleExampleCDGA K θ`**:
   Over any field `K` of characteristic `≠ 2` and any parameter `θ ∈ K`, the commutative
   differential graded `K`-algebra
   $$\Lambda(x_2, y_3, a_4, b_4, u_6, v_6, w_7), \quad
     dx = dy = db = 0,\ da = xy,\ du = ay,\ dv = by,\ dw = 2xu - a^2 + \theta b^2$$
   modeled as the Koszul graded tensor product
   `MvPolynomial (Fin 5) K ⊗[K] ExteriorAlgebra K (Fin 2 → K)` with polynomial weights
   `(2, 4, 4, 6, 6)` for `(x, a, b, u, v)` and exterior weights `(3, 7)` for `(y, w)`.
2. **Non-triviality when `-θ` is not a square
   (`quadrupleExample_not_masseyTrivial_of_not_isSquare`)** and **triviality when `-θ` is a square
   (`quadrupleExample_masseyTrivial_of_isSquare`)**:
   The quadruple Massey product `⟨[x], [y], [y], [x]⟩` is well-defined over any such `K`,
   non-trivial whenever `-θ` is not a square in `K` (in particular over `ℝ` for `θ = -1`), and
   trivial whenever `-θ` is a square in `K` (in particular over `ℂ` and over `K(√(-θ))`).
3. **Non-trivial triple Massey product (`quadrupleExample_tripleMassey_xyb_not_trivial`)**:
   On the unextended CDGA, the triple Massey product `⟨[x], [y], [b]⟩` is well-defined and
   non-trivial.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

/-! ### Grading on `ExteriorAlgebra K (Fin 2 → K)` with weights `|y| = 3` and `|w| = 7` -/

section ExtTwoGrading

/-- `ℤ`-grading on `ExteriorAlgebra K (Fin 2 → K)` placing `1` in degree `0`, `y = e_0` in
degree `3`, `w = e_1` in degree `7`, and `y * w` in degree `10`. -/
noncomputable def extTwoGrading (K : Type*) [CommRing K] (p : ℤ) :
    Submodule K (ExteriorAlgebra K (Fin 2 → K)) :=
  if p = 0 then Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))}
  else if p = 3 then Submodule.span K {extGen K 2 0}
  else if p = 7 then Submodule.span K {extGen K 2 1}
  else if p = 10 then Submodule.span K {extGen K 2 0 * extGen K 2 1}
  else ⊥

private lemma extTwoBasis_eq_empty (K : Type*) [CommRing K] :
    stdExteriorBasis K 2 ∅ = 1 := by simp

private lemma extTwoBasis_eq_zero (K : Type*) [CommRing K] :
    stdExteriorBasis K 2 {0} = extGen K 2 0 := by simp

private lemma extTwoBasis_eq_one (K : Type*) [CommRing K] :
    stdExteriorBasis K 2 {1} = extGen K 2 1 := by simp

private lemma extTwoBasis_eq_pair (K : Type*) [CommRing K] :
    stdExteriorBasis K 2 {0, 1} = extGen K 2 0 * extGen K 2 1 :=
  (extGen_mul_extGen_of_lt K 2 (by decide : (0 : Fin 2) < 1)).symm

/-- Degree-`0` piece of `extTwoGrading K`. -/
lemma extTwoGrading_zero (K : Type*) [CommRing K] :
    extTwoGrading K 0 = Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
  simp [extTwoGrading]

/-- Degree-`3` piece of `extTwoGrading K`. -/
lemma extTwoGrading_three (K : Type*) [CommRing K] :
    extTwoGrading K 3 = Submodule.span K {extGen K 2 0} := by
  simp [extTwoGrading]

/-- Degree-`7` piece of `extTwoGrading K`. -/
lemma extTwoGrading_seven (K : Type*) [CommRing K] :
    extTwoGrading K 7 = Submodule.span K {extGen K 2 1} := by
  simp [extTwoGrading]

/-- Degree-`10` piece of `extTwoGrading K`. -/
lemma extTwoGrading_ten (K : Type*) [CommRing K] :
    extTwoGrading K 10 = Submodule.span K {extGen K 2 0 * extGen K 2 1} := by
  simp [extTwoGrading]

/-- All degrees other than `0, 3, 7, 10` of `extTwoGrading K` are `⊥`. -/
lemma extTwoGrading_other (K : Type*) [CommRing K] {p : ℤ}
    (hp0 : p ≠ 0) (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hp10 : p ≠ 10) :
    extTwoGrading K p = ⊥ := by
  simp [extTwoGrading, hp0, hp3, hp7, hp10]

lemma extTwo_mem_zero (K : Type*) [CommRing K] :
    (1 : ExteriorAlgebra K (Fin 2 → K)) ∈ extTwoGrading K 0 := by
  rw [extTwoGrading_zero]; exact Submodule.subset_span (Set.mem_singleton _)

lemma extTwo_mem_three (K : Type*) [CommRing K] :
    extGen K 2 0 ∈ extTwoGrading K 3 := by
  rw [extTwoGrading_three]; exact Submodule.subset_span (Set.mem_singleton _)

lemma extTwo_mem_seven (K : Type*) [CommRing K] :
    extGen K 2 1 ∈ extTwoGrading K 7 := by
  rw [extTwoGrading_seven]; exact Submodule.subset_span (Set.mem_singleton _)

lemma extTwo_mem_ten (K : Type*) [CommRing K] :
    extGen K 2 0 * extGen K 2 1 ∈ extTwoGrading K 10 := by
  rw [extTwoGrading_ten]; exact Submodule.subset_span (Set.mem_singleton _)

private lemma extTwo_mul_mem {K : Type*} [CommRing K] {p q : ℤ}
    {a b : ExteriorAlgebra K (Fin 2 → K)}
    (ha : a ∈ extTwoGrading K p) (hb : b ∈ extTwoGrading K q) :
    a * b ∈ extTwoGrading K (p + q) := by
  have hy2 : extGen K 2 0 * extGen K 2 0 = 0 := extGen_mul_self K 2 0
  have hw2 : extGen K 2 1 * extGen K 2 1 = 0 := extGen_mul_self K 2 1
  have hwy : extGen K 2 1 * extGen K 2 0 = -(extGen K 2 0 * extGen K 2 1) :=
    extGen_mul_swap K 2 1 0
  by_cases hp0 : p = 0
  · subst hp0
    rw [extTwoGrading_zero, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [zero_add, Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem (extTwoGrading K q) c (by rwa [one_mul])
  by_cases hp3 : p = 3
  · subst hp3
    rw [extTwoGrading_three, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    by_cases hq0 : q = 0
    · subst hq0
      rw [extTwoGrading_zero, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [add_zero, smul_mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ (extTwo_mem_three K)
    by_cases hq3 : q = 3
    · subst hq3
      rw [extTwoGrading_three, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, hy2, smul_zero]
      exact zero_mem _
    by_cases hq7 : q = 7
    · subst hq7
      rw [extTwoGrading_seven, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm]
      exact Submodule.smul_mem _ _ (extTwo_mem_ten K)
    by_cases hq10 : q = 10
    · subst hq10
      rw [extTwoGrading_ten, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, ← mul_assoc, hy2, zero_mul, smul_zero]
      exact zero_mem _
    rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at hb
    rw [hb, mul_zero]; exact zero_mem _
  by_cases hp7 : p = 7
  · subst hp7
    rw [extTwoGrading_seven, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    by_cases hq0 : q = 0
    · subst hq0
      rw [extTwoGrading_zero, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [add_zero, smul_mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ (extTwo_mem_seven K)
    by_cases hq3 : q = 3
    · subst hq3
      rw [extTwoGrading_three, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, hwy, smul_neg]
      exact neg_mem (Submodule.smul_mem _ _ (extTwo_mem_ten K))
    by_cases hq7 : q = 7
    · subst hq7
      rw [extTwoGrading_seven, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, hw2, smul_zero]
      exact zero_mem _
    by_cases hq10 : q = 10
    · subst hq10
      rw [extTwoGrading_ten, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, ← mul_assoc, hwy, neg_mul, mul_assoc, hw2, mul_zero, neg_zero,
        smul_zero]
      exact zero_mem _
    rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at hb
    rw [hb, mul_zero]; exact zero_mem _
  by_cases hp10 : p = 10
  · subst hp10
    rw [extTwoGrading_ten, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    by_cases hq0 : q = 0
    · subst hq0
      rw [extTwoGrading_zero, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [add_zero, smul_mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ (extTwo_mem_ten K)
    by_cases hq3 : q = 3
    · subst hq3
      rw [extTwoGrading_three, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, mul_assoc, hwy, mul_neg, ← mul_assoc, hy2, zero_mul, neg_zero,
        smul_zero]
      exact zero_mem _
    by_cases hq7 : q = 7
    · subst hq7
      rw [extTwoGrading_seven, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, mul_assoc, hw2, mul_zero, smul_zero]
      exact zero_mem _
    by_cases hq10 : q = 10
    · subst hq10
      rw [extTwoGrading_ten, Submodule.mem_span_singleton] at hb
      obtain ⟨d, rfl⟩ := hb
      rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (extGen K 2 1), hwy, neg_mul, mul_assoc,
        hw2, mul_zero, neg_zero, mul_zero, smul_zero]
      exact zero_mem _
    rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at hb
    rw [hb, mul_zero]; exact zero_mem _
  rw [extTwoGrading_other K hp0 hp3 hp7 hp10, Submodule.mem_bot] at ha
  rw [ha, zero_mul]; exact zero_mem _

instance instGradedMonoidExtTwoGrading (K : Type*) [CommRing K] :
    SetLike.GradedMonoid (extTwoGrading K) where
  one_mem := extTwo_mem_zero K
  mul_mem _ _ _ _ ha hb := extTwo_mul_mem ha hb

/-- `DirectSum.Decomposition` for `extTwoGrading K` via the 4-element subset basis
`stdExteriorBasis K 2`. -/
noncomputable def extTwoDecompose (K : Type*) [CommRing K]
    (a : ExteriorAlgebra K (Fin 2 → K)) : ⨁ p : ℤ, ↥(extTwoGrading K p) :=
  DirectSum.of (fun p : ℤ ↦ ↥(extTwoGrading K p)) 0
      ⟨(stdExteriorBasis K 2).coord ∅ a • 1, Submodule.smul_mem _ _ (extTwo_mem_zero K)⟩ +
    DirectSum.of (fun p : ℤ ↦ ↥(extTwoGrading K p)) 3
      ⟨(stdExteriorBasis K 2).coord {0} a • extGen K 2 0,
        Submodule.smul_mem _ _ (extTwo_mem_three K)⟩ +
    DirectSum.of (fun p : ℤ ↦ ↥(extTwoGrading K p)) 7
      ⟨(stdExteriorBasis K 2).coord {1} a • extGen K 2 1,
        Submodule.smul_mem _ _ (extTwo_mem_seven K)⟩ +
    DirectSum.of (fun p : ℤ ↦ ↥(extTwoGrading K p)) 10
      ⟨(stdExteriorBasis K 2).coord {0, 1} a • (extGen K 2 0 * extGen K 2 1),
        Submodule.smul_mem _ _ (extTwo_mem_ten K)⟩

private lemma extTwo_univ_subsets :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

private lemma extTwo_sum_basis (K : Type*) [CommRing K]
    (a : ExteriorAlgebra K (Fin 2 → K)) :
    a = (stdExteriorBasis K 2).coord ∅ a • (1 : ExteriorAlgebra K (Fin 2 → K)) +
      (stdExteriorBasis K 2).coord {0} a • extGen K 2 0 +
      (stdExteriorBasis K 2).coord {1} a • extGen K 2 1 +
      (stdExteriorBasis K 2).coord {0, 1} a • (extGen K 2 0 * extGen K 2 1) := by
  conv_lhs => rw [← (stdExteriorBasis K 2).sum_repr a]
  rw [extTwo_univ_subsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Module.Basis.coord_apply, extTwoBasis_eq_empty, extTwoBasis_eq_zero,
    extTwoBasis_eq_one, extTwoBasis_eq_pair]
  abel

private lemma coe_directSum_of_extTwo (K : Type*) [CommRing K] (q p : ℤ)
    (y : ↥(extTwoGrading K q)) :
    ((DirectSum.of (fun i : ℤ ↦ ↥(extTwoGrading K i)) q y p : ↥(extTwoGrading K p)) :
      ExteriorAlgebra K (Fin 2 → K)) =
      if q = p then (y : ExteriorAlgebra K (Fin 2 → K)) else 0 := by
  rw [DirectSum.of_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma extTwoDecompose_zero (K : Type*) [CommRing K] :
    extTwoDecompose K 0 = 0 := by
  ext p
  simp only [extTwoDecompose, map_zero, DirectSum.add_apply, DirectSum.zero_apply,
    Submodule.coe_add, Submodule.coe_zero, coe_directSum_of_extTwo, zero_smul]
  split_ifs <;> simp

private lemma extTwoDecompose_add (K : Type*) [CommRing K]
    (a b : ExteriorAlgebra K (Fin 2 → K)) :
    extTwoDecompose K (a + b) = extTwoDecompose K a + extTwoDecompose K b := by
  ext p
  simp only [extTwoDecompose, map_add, DirectSum.add_apply, Submodule.coe_add,
    coe_directSum_of_extTwo, add_smul]
  split_ifs <;> abel

private lemma extTwoDecompose_of (K : Type*) [CommRing K] (q : ℤ)
    (x : ↥(extTwoGrading K q)) :
    extTwoDecompose K (x : ExteriorAlgebra K (Fin 2 → K)) =
      DirectSum.of (fun p : ℤ ↦ ↥(extTwoGrading K p)) q x := by
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hx : (x : ExteriorAlgebra K (Fin 2 → K)) = c • stdExteriorBasis K 2 ∅ := by
      rw [extTwoBasis_eq_empty, ← hc]
    ext p
    simp only [extTwoDecompose, hx, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {0}),
      ite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {1}),
      ite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {0, 1}),
      mul_one, mul_zero, zero_smul, DirectSum.add_apply, Submodule.coe_add,
      coe_directSum_of_extTwo, ite_self, add_zero]
    rw [extTwoBasis_eq_empty]
  by_cases hq3 : q = 3
  · subst hq3
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hx : (x : ExteriorAlgebra K (Fin 2 → K)) = c • stdExteriorBasis K 2 {0} := by
      rw [extTwoBasis_eq_zero, ← hc]
    ext p
    simp only [extTwoDecompose, hx, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ ∅),
      ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}),
      ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {0, 1}),
      mul_one, mul_zero, zero_smul, DirectSum.add_apply, Submodule.coe_add,
      coe_directSum_of_extTwo, ite_self, zero_add, add_zero]
    rw [extTwoBasis_eq_zero]
  by_cases hq7 : q = 7
  · subst hq7
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hx : (x : ExteriorAlgebra K (Fin 2 → K)) = c • stdExteriorBasis K 2 {1} := by
      rw [extTwoBasis_eq_one, ← hc]
    ext p
    simp only [extTwoDecompose, hx, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right (by decide : ({1} : Finset (Fin 2)) ≠ ∅),
      ite_eq_right (by decide : ({1} : Finset (Fin 2)) ≠ {0}),
      ite_eq_right (by decide : ({1} : Finset (Fin 2)) ≠ {0, 1}),
      mul_one, mul_zero, zero_smul, DirectSum.add_apply, Submodule.coe_add,
      coe_directSum_of_extTwo, ite_self, zero_add, add_zero]
    rw [extTwoBasis_eq_one]
  by_cases hq10 : q = 10
  · subst hq10
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hx : (x : ExteriorAlgebra K (Fin 2 → K)) = c • stdExteriorBasis K 2 {0, 1} := by
      rw [extTwoBasis_eq_pair, ← hc]
    ext p
    simp only [extTwoDecompose, hx, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right (by decide : ({0, 1} : Finset (Fin 2)) ≠ ∅),
      ite_eq_right (by decide : ({0, 1} : Finset (Fin 2)) ≠ {0}),
      ite_eq_right (by decide : ({0, 1} : Finset (Fin 2)) ≠ {1}),
      mul_one, mul_zero, zero_smul, DirectSum.add_apply, Submodule.coe_add,
      coe_directSum_of_extTwo, ite_self, zero_add]
    rw [extTwoBasis_eq_pair]
  have hbot : extTwoGrading K q = ⊥ := extTwoGrading_other K hq0 hq3 hq7 hq10
  have hmem0 : (x : ExteriorAlgebra K (Fin 2 → K)) ∈ (⊥ : Submodule K _) := hbot ▸ x.2
  have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot K).mp hmem0)
  subst hx0
  simp [extTwoDecompose_zero]

noncomputable instance instGradedAlgebraExtTwoGrading (K : Type*) [CommRing K] :
    GradedAlgebra (extTwoGrading K) where
  decompose' := extTwoDecompose K
  left_inv a := by
    dsimp [extTwoDecompose]
    simp only [DirectSum.coeAddMonoidHom_of, map_add]
    exact (extTwo_sum_basis K a).symm
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => exact extTwoDecompose_zero K
    | of q x => simp [extTwoDecompose_of]
    | add d₁ d₂ ih₁ ih₂ => rw [map_add, extTwoDecompose_add, ih₁, ih₂]

private lemma zunits_pow_of_even {n : ℤ} (hn : Even n) : n.negOnePow = 1 := by
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul, Int.negOnePow_two_mul]

private lemma zunits_pow_of_odd {n : ℤ} (hn : Odd n) : n.negOnePow = -1 := by
  rcases hn with ⟨k, rfl⟩
  have h1 : (1 : ℤ).negOnePow = -1 := by decide
  rw [Int.negOnePow_add, Int.negOnePow_two_mul, h1, one_mul]

instance instIsGradedCommutativeExtTwoGrading (K : Type*) [CommRing K] :
    TauCeti.IsGradedCommutative (extTwoGrading K) where
  mul_comm_koszul {p q a b} ha hb := by
    have hy2 : extGen K 2 0 * extGen K 2 0 = 0 := extGen_mul_self K 2 0
    have hw2 : extGen K 2 1 * extGen K 2 1 = 0 := extGen_mul_self K 2 1
    have hwy : extGen K 2 1 * extGen K 2 0 = -(extGen K 2 0 * extGen K 2 1) :=
      extGen_mul_swap K 2 1 0
    by_cases hp0 : p = 0
    · subst hp0
      rw [extTwoGrading_zero, Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [zunits_pow_of_even (by simp), one_smul, Algebra.smul_def,
        mul_one, Algebra.commutes]
    by_cases hp3 : p = 3
    · subst hp3
      rw [extTwoGrading_three, Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      by_cases hq0 : q = 0
      · subst hq0
        rw [extTwoGrading_zero, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_even (by simp), one_smul, smul_mul_smul_comm, smul_mul_smul_comm,
          mul_one, one_mul, mul_comm c d]
      by_cases hq3 : q = 3
      · subst hq3
        rw [extTwoGrading_three, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_odd (by decide : Odd ((3 : ℤ) * 3)), Units.neg_smul, one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, hy2, smul_zero, smul_zero, neg_zero]
      by_cases hq7 : q = 7
      · subst hq7
        rw [extTwoGrading_seven, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_odd (by decide : Odd ((3 : ℤ) * 7)), Units.neg_smul, one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, hwy, smul_neg, neg_neg, mul_comm c d]
      by_cases hq10 : q = 10
      · subst hq10
        rw [extTwoGrading_ten, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        have h1 : extGen K 2 0 * (extGen K 2 0 * extGen K 2 1) = 0 := by
          rw [← mul_assoc, hy2, zero_mul]
        have h2 : (extGen K 2 0 * extGen K 2 1) * extGen K 2 0 = 0 := by
          rw [mul_assoc, hwy, mul_neg, ← mul_assoc, hy2, zero_mul, neg_zero]
        rw [zunits_pow_of_even (by decide : Even ((3 : ℤ) * 10)), one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, smul_zero, smul_zero]
      rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at hb
      rw [hb, mul_zero, zero_mul, smul_zero]
    by_cases hp7 : p = 7
    · subst hp7
      rw [extTwoGrading_seven, Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      by_cases hq0 : q = 0
      · subst hq0
        rw [extTwoGrading_zero, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_even (by simp), one_smul, smul_mul_smul_comm, smul_mul_smul_comm,
          mul_one, one_mul, mul_comm c d]
      by_cases hq3 : q = 3
      · subst hq3
        rw [extTwoGrading_three, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_odd (by decide : Odd ((7 : ℤ) * 3)), Units.neg_smul, one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, hwy, smul_neg, mul_comm c d]
      by_cases hq7 : q = 7
      · subst hq7
        rw [extTwoGrading_seven, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_odd (by decide : Odd ((7 : ℤ) * 7)), Units.neg_smul, one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, hw2, smul_zero, smul_zero, neg_zero]
      by_cases hq10 : q = 10
      · subst hq10
        rw [extTwoGrading_ten, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        have h1 : extGen K 2 1 * (extGen K 2 0 * extGen K 2 1) = 0 := by
          rw [← mul_assoc, hwy, neg_mul, mul_assoc, hw2, mul_zero, neg_zero]
        have h2 : (extGen K 2 0 * extGen K 2 1) * extGen K 2 1 = 0 := by
          rw [mul_assoc, hw2, mul_zero]
        rw [zunits_pow_of_even (by decide : Even ((7 : ℤ) * 10)), one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, smul_zero, smul_zero]
      rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at hb
      rw [hb, mul_zero, zero_mul, smul_zero]
    by_cases hp10 : p = 10
    · subst hp10
      rw [extTwoGrading_ten, Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      by_cases hq0 : q = 0
      · subst hq0
        rw [extTwoGrading_zero, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        rw [zunits_pow_of_even (by simp), one_smul, smul_mul_smul_comm, smul_mul_smul_comm,
          mul_one, one_mul, mul_comm c d]
      by_cases hq3 : q = 3
      · subst hq3
        rw [extTwoGrading_three, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        have h1 : (extGen K 2 0 * extGen K 2 1) * extGen K 2 0 = 0 := by
          rw [mul_assoc, hwy, mul_neg, ← mul_assoc, hy2, zero_mul, neg_zero]
        have h2 : extGen K 2 0 * (extGen K 2 0 * extGen K 2 1) = 0 := by
          rw [← mul_assoc, hy2, zero_mul]
        rw [zunits_pow_of_even (by decide : Even ((10 : ℤ) * 3)), one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, smul_zero, smul_zero]
      by_cases hq7 : q = 7
      · subst hq7
        rw [extTwoGrading_seven, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        have h1 : (extGen K 2 0 * extGen K 2 1) * extGen K 2 1 = 0 := by
          rw [mul_assoc, hw2, mul_zero]
        have h2 : extGen K 2 1 * (extGen K 2 0 * extGen K 2 1) = 0 := by
          rw [← mul_assoc, hwy, neg_mul, mul_assoc, hw2, mul_zero, neg_zero]
        rw [zunits_pow_of_even (by decide : Even ((10 : ℤ) * 7)), one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, smul_zero, smul_zero]
      by_cases hq10 : q = 10
      · subst hq10
        rw [extTwoGrading_ten, Submodule.mem_span_singleton] at hb
        obtain ⟨d, rfl⟩ := hb
        have h1 : (extGen K 2 0 * extGen K 2 1) * (extGen K 2 0 * extGen K 2 1) = 0 := by
          rw [mul_assoc, ← mul_assoc (extGen K 2 1), hwy, neg_mul, mul_assoc, hw2,
            mul_zero, neg_zero, mul_zero]
        rw [zunits_pow_of_even (by decide : Even ((10 : ℤ) * 10)), one_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, h1, smul_zero, smul_zero]
      rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at hb
      rw [hb, mul_zero, zero_mul, smul_zero]
    rw [extTwoGrading_other K hp0 hp3 hp7 hp10, Submodule.mem_bot] at ha
    rw [ha, zero_mul, mul_zero, smul_zero]

end ExtTwoGrading

/-! ### Polynomial grading and mixed CDGA `quadrupleExampleCDGA K θ` -/

section QuadrupleModel

open MvPolynomial

/-- Weights `(2, 4, 4, 6, 6)` for the even polynomial generators `(x, a, b, u, v)`. -/
def quadPolyWeights : Fin 5 → ℤ := ![2, 4, 4, 6, 6]

/-- Weighted homogeneous grading on `MvPolynomial (Fin 5) K` for `(x, a, b, u, v)`. -/
noncomputable abbrev quadPolyGrading (K : Type*) [CommRing K] :
    ℤ → Submodule K (MvPolynomial (Fin 5) K) :=
  MvPolynomial.weightedHomogeneousSubmodule K quadPolyWeights

noncomputable instance instGradedAlgebraQuadPolyGrading (K : Type*) [CommRing K] :
    GradedAlgebra (quadPolyGrading K) :=
  MvPolynomial.weightedGradedAlgebra K quadPolyWeights

private lemma even_weight_quadPoly (m : Fin 5 →₀ ℕ) :
    Even (Finsupp.weight quadPolyWeights m) := by
  refine ⟨(m 0 : ℤ) + 2 * (m 1 : ℤ) + 2 * (m 2 : ℤ) + 3 * (m 3 : ℤ) + 3 * (m 4 : ℤ), ?_⟩
  rw [Finsupp.weight_apply,
    Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.sum_univ_five]
  have w0 : quadPolyWeights 0 = 2 := rfl
  have w1 : quadPolyWeights 1 = 4 := rfl
  have w2 : quadPolyWeights 2 = 4 := rfl
  have w3 : quadPolyWeights 3 = 6 := rfl
  have w4 : quadPolyWeights 4 = 6 := rfl
  simp only [w0, w1, w2, w3, w4]
  ring

private lemma eq_zero_of_mem_quadPolyGrading_of_odd {K : Type*} [CommRing K] {p : ℤ}
    (hp : Odd p) {P : MvPolynomial (Fin 5) K} (hP : P ∈ quadPolyGrading K p) : P = 0 := by
  ext m
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hm
  have hw : Finsupp.weight quadPolyWeights m = p :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p P).mp hP hm
  exact absurd (hw ▸ even_weight_quadPoly m) (Int.not_even_iff_odd.mpr hp)

instance instIsGradedCommutativeQuadPolyGrading (K : Type*) [CommRing K] :
    TauCeti.IsGradedCommutative (quadPolyGrading K) where
  mul_comm_koszul {p q a b} ha hb := by
    by_cases hp : Odd p
    · rw [eq_zero_of_mem_quadPolyGrading_of_odd hp ha, zero_mul, mul_zero, smul_zero]
    by_cases hq : Odd q
    · rw [eq_zero_of_mem_quadPolyGrading_of_odd hq hb, mul_zero, zero_mul, smul_zero]
    have hev : Even (p * q) := (Int.not_odd_iff_even.mp hp).mul_right q
    rw [zunits_pow_of_even hev, one_smul, mul_comm]

/-- Underlying graded algebra of `Λ(x₂, y₃, a₄, b₄, u₆, v₆, w₇)` modeled as the Koszul graded
tensor product `(quadPolyGrading K) ᵍ⊗[K] (extTwoGrading K)`. -/
abbrev QuadrupleAlgebra (K : Type*) [CommRing K] :=
  (quadPolyGrading K) ᵍ⊗[K] (extTwoGrading K)

/-- Total `ℤ`-grading on `QuadrupleAlgebra K`. -/
noncomputable abbrev quadrupleGrading (K : Type*) [CommRing K] :
    ℤ → Submodule K (QuadrupleAlgebra K) :=
  TauCeti.gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)

/-- Polynomial derivation `x ∂_a + a ∂_u + b ∂_v` of weight `-2`. -/
noncomputable def quadPolyDeriv (K : Type*) [CommRing K] :
    Derivation K (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K) :=
  (X (0 : Fin 5) : MvPolynomial (Fin 5) K) • MvPolynomial.pderiv (1 : Fin 5) +
    (X (1 : Fin 5) : MvPolynomial (Fin 5) K) • MvPolynomial.pderiv (3 : Fin 5) +
    (X (2 : Fin 5) : MvPolynomial (Fin 5) K) • MvPolynomial.pderiv (4 : Fin 5)

lemma quadPolyDeriv_def (K : Type*) [CommRing K] :
    quadPolyDeriv K =
      (X (0 : Fin 5) : MvPolynomial (Fin 5) K) • MvPolynomial.pderiv (1 : Fin 5) +
        (X (1 : Fin 5) : MvPolynomial (Fin 5) K) • MvPolynomial.pderiv (3 : Fin 5) +
        (X (2 : Fin 5) : MvPolynomial (Fin 5) K) • MvPolynomial.pderiv (4 : Fin 5) := rfl

/-- The quadratic relation polynomial `2 x u - a^2 + θ b^2` of weight `8`. -/
noncomputable def quadRelPoly (K : Type*) [CommRing K] (θ : K) : MvPolynomial (Fin 5) K :=
  C 2 * X 0 * X 3 - X 1 ^ 2 + C θ * X 2 ^ 2

/-- Exterior contraction map `1 ↦ 0, y ↦ 0, w ↦ 1, y w ↦ -y` of degree `-7`. -/
noncomputable def extTwoDelta (K : Type*) [CommRing K] :
    ExteriorAlgebra K (Fin 2 → K) →ₗ[K] ExteriorAlgebra K (Fin 2 → K) where
  toFun e :=
    (stdExteriorBasis K 2).coord {1} e • (1 : ExteriorAlgebra K (Fin 2 → K)) -
      (stdExteriorBasis K 2).coord {0, 1} e • extGen K 2 0
  map_add' e₁ e₂ := by simp only [map_add, add_smul]; abel
  map_smul' c e := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]

/-- The CDGA differential `d_θ` on `QuadrupleAlgebra K` satisfying `dx = dy = db = 0`,
`da = x y`, `du = a y`, `dv = b y`, and `dw = 2 x u - a^2 + θ b^2`. -/
noncomputable def quadDiff (K : Type*) [CommRing K] (θ : K) :
    QuadrupleAlgebra K →ₗ[K] QuadrupleAlgebra K :=
  TensorProduct.lift
    { toFun := fun P ↦
        { toFun := fun e ↦
            (quadPolyDeriv K P) ᵍ⊗ₜ[K] (extGen K 2 0 * e) +
              (quadRelPoly K θ * P) ᵍ⊗ₜ[K] (extTwoDelta K e)
          map_add' := fun e₁ e₂ ↦ by
            dsimp [GradedTensorProduct.tmul]
            simp only [mul_add, map_add, TensorProduct.tmul_add]
            abel
          map_smul' := fun c e ↦ by
            dsimp [GradedTensorProduct.tmul]
            simp only [mul_smul_comm, map_smul, TensorProduct.tmul_smul, smul_add] }
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun e ↦ by
        dsimp [GradedTensorProduct.tmul]
        simp only [map_add, mul_add, TensorProduct.add_tmul]
        abel
      map_smul' := fun c P ↦ LinearMap.ext fun e ↦ by
        dsimp [GradedTensorProduct.tmul]
        rw [(quadPolyDeriv K).map_smul, mul_smul_comm, ← TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul', map_smul, map_smul, smul_add] }

@[simp]
private lemma quadDiff_tmul (K : Type*) [CommRing K] (θ : K)
    (P : MvPolynomial (Fin 5) K) (e : ExteriorAlgebra K (Fin 2 → K)) :
    quadDiff K θ (P ᵍ⊗ₜ[K] e) =
      (quadPolyDeriv K P) ᵍ⊗ₜ[K] (extGen K 2 0 * e) +
        (quadRelPoly K θ * P) ᵍ⊗ₜ[K] (extTwoDelta K e) := rfl

private lemma quadPolyDeriv_X (K : Type*) [CommRing K] (i : Fin 5) :
    quadPolyDeriv K (X i) =
      if i = 1 then X 0 else if i = 3 then X 1 else if i = 4 then X 2 else 0 := by
  dsimp [quadPolyDeriv]
  simp only [add_apply, smul_apply, MvPolynomial.pderiv_X, smul_eq_mul]
  fin_cases i <;> simp

private lemma quadPolyDeriv_C (K : Type*) [CommRing K] (c : K) :
    quadPolyDeriv K (C c) = 0 := by
  rw [← algebraMap_eq]
  exact Derivation.map_algebraMap _ c

private lemma quadPolyDeriv_one (K : Type*) [CommRing K] :
    quadPolyDeriv K 1 = 0 := by
  rw [← C_1]
  exact quadPolyDeriv_C K 1

private lemma quadPolyDeriv_quadRelPoly (K : Type*) [CommRing K] (θ : K) :
    quadPolyDeriv K (quadRelPoly K θ) = 0 := by
  dsimp [quadRelPoly]
  simp only [map_add, map_sub, Derivation.leibniz, quadPolyDeriv_C,
    quadPolyDeriv_X, sq, Fin.reduceEq, ↓reduceIte]
  rw [map_ofNat]
  ring

private lemma quadPolyDeriv_mem {K : Type*} [CommRing K] {p : ℤ} {P : MvPolynomial (Fin 5) K}
    (hP : P ∈ quadPolyGrading K p) :
    quadPolyDeriv K P ∈ quadPolyGrading K (p - 2) := by
  have hpderiv (i : Fin 5) (w_i : ℤ) (hwi : quadPolyWeights i = w_i)
      (Q : MvPolynomial (Fin 5) K) (hQ : Q ∈ quadPolyGrading K p) :
      MvPolynomial.pderiv i Q ∈ quadPolyGrading K (p - w_i) := by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hQ ⊢
    intro m hm
    have hne : (MvPolynomial.pderiv i Q).coeff m ≠ 0 := hm
    rw [MvPolynomial.coeff_pderiv] at hne
    have hcoeff_ne : Q.coeff (m + Finsupp.single i 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hne
      exact hne rfl
    have hw := hQ hcoeff_ne
    rw [Finsupp.weight_apply] at hw ⊢
    rw [Finsupp.sum_add_index (by simp)
        (fun _ _ _ _ ↦ by simp only [nsmul_eq_mul, Nat.cast_add, add_mul]),
      Finsupp.sum_single_index (by simp), one_smul, hwi] at hw
    omega
  have hX (j : Fin 5) : X j ∈ quadPolyGrading K (quadPolyWeights j) :=
    MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights j
  have h0 : X 0 * MvPolynomial.pderiv 1 P ∈ quadPolyGrading K (p - 2) := by
    have h1 := SetLike.mul_mem_graded (hX 0) (hpderiv 1 4 rfl P hP)
    have hdeg : quadPolyWeights 0 + (p - 4) = p - 2 := by
      simp [quadPolyWeights]; omega
    rwa [hdeg] at h1
  have h1 : X 1 * MvPolynomial.pderiv 3 P ∈ quadPolyGrading K (p - 2) := by
    have h2 := SetLike.mul_mem_graded (hX 1) (hpderiv 3 6 rfl P hP)
    have hdeg : quadPolyWeights 1 + (p - 6) = p - 2 := by
      simp [quadPolyWeights]; omega
    rwa [hdeg] at h2
  have h2 : X 2 * MvPolynomial.pderiv 4 P ∈ quadPolyGrading K (p - 2) := by
    have h3 := SetLike.mul_mem_graded (hX 2) (hpderiv 4 6 rfl P hP)
    have hdeg : quadPolyWeights 2 + (p - 6) = p - 2 := by
      simp [quadPolyWeights]; omega
    rwa [hdeg] at h3
  dsimp [quadPolyDeriv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact add_mem (add_mem h0 h1) h2

private lemma quadRelPoly_mem (K : Type*) [CommRing K] (θ : K) :
    quadRelPoly K θ ∈ quadPolyGrading K 8 := by
  have hX (j : Fin 5) : X j ∈ quadPolyGrading K (quadPolyWeights j) :=
    MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights j
  have hC (c : K) : C c ∈ quadPolyGrading K 0 :=
    MvPolynomial.isWeightedHomogeneous_C quadPolyWeights c
  have h1 : C (2 : K) * X 0 * X 3 ∈ quadPolyGrading K 8 := by
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hC 2) (hX 0)) (hX 3)
    simpa [quadPolyWeights] using this
  have h2 : X 1 ^ 2 ∈ quadPolyGrading K 8 := by
    rw [sq]
    have := SetLike.mul_mem_graded (hX 1) (hX 1)
    simpa [quadPolyWeights] using this
  have h3 : C θ * X 2 ^ 2 ∈ quadPolyGrading K 8 := by
    rw [sq]
    have := SetLike.mul_mem_graded (hC θ) (SetLike.mul_mem_graded (hX 2) (hX 2))
    simpa [quadPolyWeights] using this
  exact add_mem (sub_mem h1 h2) h3

private lemma extTwoDelta_mem {K : Type*} [CommRing K] {q : ℤ}
    {e : ExteriorAlgebra K (Fin 2 → K)} (he : e ∈ extTwoGrading K q) :
    extTwoDelta K e ∈ extTwoGrading K (q - 7) := by
  dsimp [extTwoDelta]
  by_cases hq7 : q = 7
  · subst hq7
    rw [extTwoGrading_seven, Submodule.mem_span_singleton] at he
    obtain ⟨c, rfl⟩ := he
    have h01 : (stdExteriorBasis K 2).coord {0, 1} (c • extGen K 2 1) = 0 := by
      rw [← extTwoBasis_eq_one, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (by decide), smul_zero]
    rw [h01, zero_smul, sub_zero]
    exact Submodule.smul_mem _ _ (extTwo_mem_zero K)
  by_cases hq10 : q = 10
  · subst hq10
    rw [extTwoGrading_ten, Submodule.mem_span_singleton] at he
    obtain ⟨c, rfl⟩ := he
    have h1 : (stdExteriorBasis K 2).coord {1} (c • (extGen K 2 0 * extGen K 2 1)) = 0 := by
      rw [← extTwoBasis_eq_pair, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (by decide), smul_zero]
    rw [h1, zero_smul, zero_sub]
    exact neg_mem (Submodule.smul_mem _ _ (extTwo_mem_three K))
  have h1 : (stdExteriorBasis K 2).coord {1} e = 0 := by
    by_cases hq0 : q = 0
    · subst hq0
      rw [extTwoGrading_zero, Submodule.mem_span_singleton] at he
      obtain ⟨c, rfl⟩ := he
      rw [← extTwoBasis_eq_empty, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (by decide), smul_zero]
    by_cases hq3 : q = 3
    · subst hq3
      rw [extTwoGrading_three, Submodule.mem_span_singleton] at he
      obtain ⟨c, rfl⟩ := he
      rw [← extTwoBasis_eq_zero, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (by decide), smul_zero]
    rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at he
    rw [he, map_zero]
  have h01 : (stdExteriorBasis K 2).coord {0, 1} e = 0 := by
    by_cases hq0 : q = 0
    · subst hq0
      rw [extTwoGrading_zero, Submodule.mem_span_singleton] at he
      obtain ⟨c, rfl⟩ := he
      rw [← extTwoBasis_eq_empty, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (by decide), smul_zero]
    by_cases hq3 : q = 3
    · subst hq3
      rw [extTwoGrading_three, Submodule.mem_span_singleton] at he
      obtain ⟨c, rfl⟩ := he
      rw [← extTwoBasis_eq_zero, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (by decide), smul_zero]
    rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at he
    rw [he, map_zero]
  rw [h1, h01, zero_smul, zero_smul, sub_zero]
  exact zero_mem _

lemma extTwoDelta_one (K : Type*) [CommRing K] : extTwoDelta K 1 = 0 := by
  dsimp [extTwoDelta]
  rw [← extTwoBasis_eq_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  simp

lemma extTwoDelta_y (K : Type*) [CommRing K] : extTwoDelta K (extGen K 2 0) = 0 := by
  dsimp [extTwoDelta]
  rw [← extTwoBasis_eq_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  simp

private lemma extTwoDelta_w (K : Type*) [CommRing K] : extTwoDelta K (extGen K 2 1) = 1 := by
  dsimp [extTwoDelta]
  rw [← extTwoBasis_eq_one, Module.Basis.coord_apply, Module.Basis.repr_self,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_apply, ite_eq_right (by decide)]
  simp

private lemma extTwoDelta_yw (K : Type*) [CommRing K] :
    extTwoDelta K (extGen K 2 0 * extGen K 2 1) = -extGen K 2 0 := by
  dsimp [extTwoDelta]
  rw [← extTwoBasis_eq_pair, Module.Basis.coord_apply, Module.Basis.repr_self,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    ite_eq_right (by decide), Finsupp.single_eq_same]
  simp

private lemma extTwoDelta_anticomm_y (K : Type*) [CommRing K]
    (e : ExteriorAlgebra K (Fin 2 → K)) :
    extGen K 2 0 * extTwoDelta K e + extTwoDelta K (extGen K 2 0 * e) = 0 := by
  rw [extTwo_sum_basis K e]
  simp only [mul_add, mul_smul_comm, map_add, map_smul, map_zero, extTwoDelta_one, extTwoDelta_y,
    extTwoDelta_w, extTwoDelta_yw, extGen_mul_self, mul_one, mul_zero,
    ← mul_assoc (extGen K 2 0) (extGen K 2 0), zero_mul, smul_zero, smul_neg, mul_neg]
  abel

private lemma extTwoDelta_comp_self (K : Type*) [CommRing K]
    (e : ExteriorAlgebra K (Fin 2 → K)) :
    extTwoDelta K (extTwoDelta K e) = 0 := by
  rw [extTwo_sum_basis K e]
  simp only [map_add, map_smul, map_zero, extTwoDelta_one, extTwoDelta_y, extTwoDelta_w,
    extTwoDelta_yw, map_neg, smul_zero, neg_zero]
  abel

private lemma extTwoDelta_leibniz (K : Type*) [CommRing K] {q₁ : ℤ}
    {e₁ : ExteriorAlgebra K (Fin 2 → K)} (he₁ : e₁ ∈ extTwoGrading K q₁)
    (e₂ : ExteriorAlgebra K (Fin 2 → K)) :
    extTwoDelta K (e₁ * e₂) =
      extTwoDelta K e₁ * e₂ + (q₁.negOnePow : K) • (e₁ * extTwoDelta K e₂) := by
  rw [extTwo_sum_basis K e₂]
  have hy2 : extGen K 2 0 * extGen K 2 0 = 0 := extGen_mul_self K 2 0
  have hw2 : extGen K 2 1 * extGen K 2 1 = 0 := extGen_mul_self K 2 1
  have hwy : extGen K 2 1 * extGen K 2 0 = -(extGen K 2 0 * extGen K 2 1) :=
    extGen_mul_swap K 2 1 0
  by_cases hq0 : q₁ = 0
  · subst hq0
    rw [extTwoGrading_zero, Submodule.mem_span_singleton] at he₁
    obtain ⟨c, rfl⟩ := he₁
    simp only [map_add, map_smul, mul_add, smul_mul_smul_comm, mul_one, one_mul,
      extTwoDelta_one, extTwoDelta_y, extTwoDelta_w, extTwoDelta_yw, Int.negOnePow_zero,
      Units.val_one, Int.cast_one, one_smul, smul_zero, zero_mul, zero_add]
  by_cases hq3 : q₁ = 3
  · subst hq3
    rw [extTwoGrading_three, Submodule.mem_span_singleton] at he₁
    obtain ⟨c, rfl⟩ := he₁
    have hpow : (((3 : ℤ).negOnePow : ℤ) : K) = -1 := by
      rw [show (3 : ℤ).negOnePow = -1 by decide, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one]
    simp only [map_add, map_smul, map_zero, mul_add, smul_mul_smul_comm, mul_one,
      extTwoDelta_one, extTwoDelta_y, extTwoDelta_w, extTwoDelta_yw,
      hy2, ← mul_assoc (extGen K 2 0) (extGen K 2 0), zero_mul,
      hpow, neg_smul, one_smul, smul_zero, zero_add, smul_neg, mul_neg]
    abel
  by_cases hq7 : q₁ = 7
  · subst hq7
    rw [extTwoGrading_seven, Submodule.mem_span_singleton] at he₁
    obtain ⟨c, rfl⟩ := he₁
    have hpow : (((7 : ℤ).negOnePow : ℤ) : K) = -1 := by
      rw [show (7 : ℤ).negOnePow = -1 by decide, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one]
    have hw_yw : extGen K 2 1 * (extGen K 2 0 * extGen K 2 1) = 0 := by
      rw [← mul_assoc, hwy, neg_mul, mul_assoc, hw2, mul_zero, neg_zero]
    simp [map_add, map_smul, mul_add,
      extTwoDelta_one, extTwoDelta_y, extTwoDelta_w, extTwoDelta_yw,
      hwy, hw2, hw_yw, hpow]
    abel
  by_cases hq10 : q₁ = 10
  · subst hq10
    rw [extTwoGrading_ten, Submodule.mem_span_singleton] at he₁
    obtain ⟨c, rfl⟩ := he₁
    have hpow : (((10 : ℤ).negOnePow : ℤ) : K) = 1 := by
      rw [show (10 : ℤ).negOnePow = 1 by decide, Units.val_one, Int.cast_one]
    have hyw_y : (extGen K 2 0 * extGen K 2 1) * extGen K 2 0 = 0 := by
      rw [mul_assoc, hwy, mul_neg, ← mul_assoc, hy2, zero_mul, neg_zero]
    have hyw_w : (extGen K 2 0 * extGen K 2 1) * extGen K 2 1 = 0 := by
      rw [mul_assoc, hw2, mul_zero]
    have hyw_yw : (extGen K 2 0 * extGen K 2 1) * (extGen K 2 0 * extGen K 2 1) = 0 := by
      rw [mul_assoc, ← mul_assoc (extGen K 2 1), hwy, neg_mul, mul_assoc, hw2,
        mul_zero, neg_zero, mul_zero]
    have hy_yw : extGen K 2 0 * (extGen K 2 0 * extGen K 2 1) = 0 := by
      rw [← mul_assoc, hy2, zero_mul]
    simp [map_add, map_smul, mul_add,
      extTwoDelta_one, extTwoDelta_y, extTwoDelta_w, extTwoDelta_yw,
      hyw_y, hyw_w, hyw_yw, hy_yw, hpow]
  rw [extTwoGrading_other K hq0 hq3 hq7 hq10, Submodule.mem_bot] at he₁
  simp [he₁]

/-- `quadDiff K θ` turns `QuadrupleAlgebra K` into a differential graded `K`-algebra. -/
theorem isDGAlgebra_quadruple (K : Type*) [CommRing K] (θ : K) :
    TauCeti.IsDGAlgebra (quadrupleGrading K) (quadDiff K θ) where
  map_mem {n x} hx := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K)
      (C := Submodule.comap (quadDiff K θ) (quadrupleGrading K (n + 1))) ?_ hx
    intro p P hP e he
    simp only [Submodule.mem_comap, quadDiff_tmul]
    refine add_mem ?_ ?_
    · have h1 := TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
        (quadPolyDeriv_mem hP) (extTwo_mul_mem (extTwo_mem_three K) he)
      have hdeg : p - 2 + (3 + (n - p)) = n + 1 := by omega
      rwa [hdeg] at h1
    · have h2 := TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
        (SetLike.mul_mem_graded (quadRelPoly_mem K θ) hP) (extTwoDelta_mem he)
      have hdeg : 8 + p + (n - p - 7) = n + 1 := by omega
      rwa [hdeg] at h2
  sq_zero x := by
    refine (Submodule.mem_bot K).mp ?_
    have hmem : x ∈ (⊤ : Submodule K (QuadrupleAlgebra K)) := trivial
    rw [← TauCeti.gradedTensor_eq_top_of_tmul_mem (quadPolyGrading K) (extTwoGrading K)
      (C := LinearMap.ker (quadDiff K θ ∘ₗ quadDiff K θ)) (fun p q P _ e _ ↦ ?_)] at hmem
    · exact hmem
    · simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, quadDiff_tmul,
        map_add, Derivation.leibniz, quadPolyDeriv_quadRelPoly, smul_eq_mul, mul_zero,
        extTwoDelta_comp_self, TauCeti.gradedTensor_tmul_zero, add_zero]
      have hy2 : extGen K 2 0 * (extGen K 2 0 * e) = 0 := by
        rw [← mul_assoc, extGen_mul_self, zero_mul]
      rw [hy2, TauCeti.gradedTensor_tmul_zero, zero_add,
        ← TauCeti.gradedTensor_tmul_add, add_comm, extTwoDelta_anticomm_y,
        TauCeti.gradedTensor_tmul_zero]
  leibniz {n a} ha b := by
    have hmul_tmul_even {q₁ p₂ : ℤ} (P₁ : MvPolynomial (Fin 5) K)
        {e₁ : ExteriorAlgebra K (Fin 2 → K)} (he₁ : e₁ ∈ extTwoGrading K q₁)
        {P₂ : MvPolynomial (Fin 5) K} (hP₂ : P₂ ∈ quadPolyGrading K p₂)
        (e₂ : ExteriorAlgebra K (Fin 2 → K)) :
        ((P₁ ᵍ⊗ₜ[K] e₁ : QuadrupleAlgebra K) * (P₂ ᵍ⊗ₜ[K] e₂ : QuadrupleAlgebra K)) =
          ((P₁ * P₂) ᵍ⊗ₜ[K] (e₁ * e₂) : QuadrupleAlgebra K) := by
      by_cases hp₂_even : Even p₂
      · have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul (quadPolyGrading K) (extTwoGrading K)
          P₁ (⟨e₁, he₁⟩ : ↥(extTwoGrading K q₁)) (⟨P₂, hP₂⟩ : ↥(quadPolyGrading K p₂)) e₂
        rcases hp₂_even with ⟨k, rfl⟩
        have hpow : (-1 : ℤˣ) ^ (q₁ * (k + k)) = 1 := by
          rw [← two_mul, mul_left_comm, mul_comm q₁ k, zpow_mul,
            show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow]
        rw [hpow, one_smul] at hmul
        exact hmul
      · have hP0 := eq_zero_of_mem_quadPolyGrading_of_odd (Int.not_even_iff_odd.mp hp₂_even) hP₂
        rw [hP0, TauCeti.gradedTensor_zero_tmul, mul_zero, mul_zero,
          TauCeti.gradedTensor_zero_tmul]
    have hleib_tmul (p q p₂ : ℤ) (P₁ : MvPolynomial (Fin 5) K) (hP₁ : P₁ ∈ quadPolyGrading K p)
        (e₁ : ExteriorAlgebra K (Fin 2 → K)) (he₁ : e₁ ∈ extTwoGrading K q)
        (P₂ : MvPolynomial (Fin 5) K) (hP₂ : P₂ ∈ quadPolyGrading K p₂)
        (e₂ : ExteriorAlgebra K (Fin 2 → K)) :
        quadDiff K θ ((P₁ ᵍ⊗ₜ[K] e₁) * (P₂ ᵍ⊗ₜ[K] e₂)) =
          quadDiff K θ (P₁ ᵍ⊗ₜ[K] e₁) * (P₂ ᵍ⊗ₜ[K] e₂) +
            (((p + q).negOnePow : ℤ) : K) • ((P₁ ᵍ⊗ₜ[K] e₁) * quadDiff K θ (P₂ ᵍ⊗ₜ[K] e₂)) := by
      by_cases hp_even : Even p
      · have hsign_pq : ((p + q).negOnePow : ℤ) = (q.negOnePow : ℤ) := by
          rcases hp_even with ⟨k, rfl⟩
          rw [← two_mul, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]
        have hcomm_y : extGen K 2 0 * e₁ = ((q.negOnePow : ℤ) : K) • (e₁ * extGen K 2 0) := by
          have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (extTwo_mem_three K) he₁
          have hpow : ((3 : ℤ) * q).negOnePow = q.negOnePow := by
            rw [Int.negOnePow_def, Int.negOnePow_def, show (3 : ℤ) * q = 2 * q + q by ring,
              zpow_add, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow, one_mul]
          rwa [hpow, Units.smul_def, ← Int.cast_smul_eq_zsmul K] at hc
        rw [hmul_tmul_even P₁ he₁ hP₂ e₂, quadDiff_tmul, quadDiff_tmul, quadDiff_tmul,
          add_mul, mul_add, smul_add,
          hmul_tmul_even (quadPolyDeriv K P₁) (extTwo_mul_mem (extTwo_mem_three K) he₁) hP₂ e₂,
          hmul_tmul_even (quadRelPoly K θ * P₁) (extTwoDelta_mem he₁) hP₂ e₂,
          hmul_tmul_even P₁ he₁ (quadPolyDeriv_mem hP₂) (extGen K 2 0 * e₂),
          hmul_tmul_even P₁ he₁ (SetLike.mul_mem_graded (quadRelPoly_mem K θ) hP₂)
            (extTwoDelta K e₂),
          Derivation.leibniz, extTwoDelta_leibniz K he₁ e₂, smul_eq_mul, smul_eq_mul,
          ← mul_assoc (extGen K 2 0) e₁ e₂,
          hcomm_y, smul_mul_assoc, mul_comm P₂ (quadPolyDeriv K P₁),
          mul_left_comm P₁ (quadRelPoly K θ) P₂, mul_assoc (quadRelPoly K θ) P₁ P₂, hsign_pq]
        dsimp [GradedTensorProduct.tmul]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          map_add, map_smul, smul_add, add_assoc, mul_assoc e₁ (extGen K 2 0) e₂]
        nth_rw 1 [add_left_comm]
        congr 1
        rw [add_left_comm]
      · have hP0 := eq_zero_of_mem_quadPolyGrading_of_odd (Int.not_even_iff_odd.mp hp_even) hP₁
        rw [hP0, TauCeti.gradedTensor_zero_tmul, zero_mul, map_zero, zero_mul, zero_mul,
          smul_zero, add_zero]
    have hstep1 : ∀ p P₁ (hP₁ : P₁ ∈ quadPolyGrading K p) e₁ (he₁ : e₁ ∈ extTwoGrading K (n - p)),
        quadDiff K θ ((P₁ ᵍ⊗ₜ[K] e₁) * b) =
          quadDiff K θ (P₁ ᵍ⊗ₜ[K] e₁) * b +
            ((n.negOnePow : ℤ) : K) • ((P₁ ᵍ⊗ₜ[K] e₁) * quadDiff K θ b) := by
      intro p P₁ hP₁ e₁ he₁
      have hmem : b ∈ (⊤ : Submodule K (QuadrupleAlgebra K)) := trivial
      let mL := GradedTensorProduct.mulHom (quadPolyGrading K) (extTwoGrading K) (P₁ ᵍ⊗ₜ[K] e₁)
      let mdL := GradedTensorProduct.mulHom (quadPolyGrading K) (extTwoGrading K)
        (quadDiff K θ (P₁ ᵍ⊗ₜ[K] e₁))
      rw [← TauCeti.gradedTensor_eq_top_of_tmul_mem (quadPolyGrading K) (extTwoGrading K)
        (C := LinearMap.eqLocus (quadDiff K θ ∘ₗ mL)
          (mdL + ((n.negOnePow : ℤ) : K) • (mL ∘ₗ quadDiff K θ)))
        (fun p₂ _ P₂ hP₂ e₂ _ ↦ ?_)] at hmem
      · simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, mL, mdL, ← GradedTensorProduct.mul_def] using hmem
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, mL, mdL, ← GradedTensorProduct.mul_def]
        have hn : p + (n - p) = n := by omega
        have hl := hleib_tmul p (n - p) p₂ P₁ hP₁ e₁ he₁ P₂ hP₂ e₂
        rwa [hn] at hl
    let mR := (GradedTensorProduct.mulHom (quadPolyGrading K) (extTwoGrading K)).flip b
    let mdR := (GradedTensorProduct.mulHom (quadPolyGrading K) (extTwoGrading K)).flip
      (quadDiff K θ b)
    have hmem_a := TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K)
      (C := LinearMap.eqLocus (quadDiff K θ ∘ₗ mR)
        (mR ∘ₗ quadDiff K θ + ((n.negOnePow : ℤ) : K) • mdR))
      (fun p P₁ hP₁ e₁ he₁ ↦ by
        simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.flip_apply, mR, mdR, ← GradedTensorProduct.mul_def]
          using hstep1 p P₁ hP₁ e₁ he₁) ha
    simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, mR, mdR, ← GradedTensorProduct.mul_def,
      Units.smul_def, Int.cast_smul_eq_zsmul K]
      using hmem_a

/-- `quadDiff K θ` makes `QuadrupleAlgebra K` a commutative differential graded `K`-algebra. -/
theorem isCommDGAlgebra_quadruple (K : Type*) [CommRing K] (θ : K) :
    TauCeti.IsCommDGAlgebra (quadrupleGrading K) (quadDiff K θ) :=
  ⟨isDGAlgebra_quadruple K θ, inferInstance⟩

/-! ### The seven generators `(x, y, a, b, u, v, w)` and their differential relations -/

/-- Generator `x` of degree `2`. -/
noncomputable def quadX (K : Type*) [CommRing K] : QuadrupleAlgebra K := X 0 ᵍ⊗ₜ[K] 1

/-- Generator `y` of degree `3`. -/
noncomputable def quadY (K : Type*) [CommRing K] : QuadrupleAlgebra K := 1 ᵍ⊗ₜ[K] extGen K 2 0

/-- Generator `a` of degree `4`. -/
noncomputable def quadA (K : Type*) [CommRing K] : QuadrupleAlgebra K := X 1 ᵍ⊗ₜ[K] 1

/-- Generator `b` of degree `4`. -/
noncomputable def quadB (K : Type*) [CommRing K] : QuadrupleAlgebra K := X 2 ᵍ⊗ₜ[K] 1

/-- Generator `u` of degree `6`. -/
noncomputable def quadU (K : Type*) [CommRing K] : QuadrupleAlgebra K := X 3 ᵍ⊗ₜ[K] 1

/-- Generator `v` of degree `6`. -/
noncomputable def quadV (K : Type*) [CommRing K] : QuadrupleAlgebra K := X 4 ᵍ⊗ₜ[K] 1

/-- Generator `w` of degree `7`. -/
noncomputable def quadW (K : Type*) [CommRing K] : QuadrupleAlgebra K := 1 ᵍ⊗ₜ[K] extGen K 2 1

lemma quadX_def (K : Type*) [CommRing K] : quadX K = X 0 ᵍ⊗ₜ[K] 1 := rfl
lemma quadY_def (K : Type*) [CommRing K] : quadY K = 1 ᵍ⊗ₜ[K] extGen K 2 0 := rfl
lemma quadA_def (K : Type*) [CommRing K] : quadA K = X 1 ᵍ⊗ₜ[K] 1 := rfl
lemma quadB_def (K : Type*) [CommRing K] : quadB K = X 2 ᵍ⊗ₜ[K] 1 := rfl
lemma quadU_def (K : Type*) [CommRing K] : quadU K = X 3 ᵍ⊗ₜ[K] 1 := rfl
lemma quadV_def (K : Type*) [CommRing K] : quadV K = X 4 ᵍ⊗ₜ[K] 1 := rfl

lemma quadX_mem (K : Type*) [CommRing K] : quadX K ∈ quadrupleGrading K 2 := by
  simpa [quadX, quadPolyWeights] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights (0 : Fin 5)) (extTwo_mem_zero K)

lemma quadY_mem (K : Type*) [CommRing K] : quadY K ∈ quadrupleGrading K 3 := by
  simpa [quadY] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_one K quadPolyWeights) (extTwo_mem_three K)

lemma quadA_mem (K : Type*) [CommRing K] : quadA K ∈ quadrupleGrading K 4 := by
  simpa [quadA, quadPolyWeights] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights (1 : Fin 5)) (extTwo_mem_zero K)

lemma quadB_mem (K : Type*) [CommRing K] : quadB K ∈ quadrupleGrading K 4 := by
  simpa [quadB, quadPolyWeights] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights (2 : Fin 5)) (extTwo_mem_zero K)

lemma quadU_mem (K : Type*) [CommRing K] : quadU K ∈ quadrupleGrading K 6 := by
  simpa [quadU, quadPolyWeights] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights (3 : Fin 5)) (extTwo_mem_zero K)

lemma quadV_mem (K : Type*) [CommRing K] : quadV K ∈ quadrupleGrading K 6 := by
  simpa [quadV, quadPolyWeights] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights (4 : Fin 5)) (extTwo_mem_zero K)

lemma quadW_mem (K : Type*) [CommRing K] : quadW K ∈ quadrupleGrading K 7 := by
  simpa [quadW] using
    TauCeti.tmul_mem_gradedTensorGrading (quadPolyGrading K) (extTwoGrading K)
      (MvPolynomial.isWeightedHomogeneous_one K quadPolyWeights) (extTwo_mem_seven K)

lemma poly_tmul_one_mul_one_tmul_ext (K : Type*) [CommRing K]
    (P : MvPolynomial (Fin 5) K) (e : ExteriorAlgebra K (Fin 2 → K)) :
    (P ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) *
      ((1 : MvPolynomial (Fin 5) K) ᵍ⊗ₜ[K] e : QuadrupleAlgebra K) =
      (P ᵍ⊗ₜ[K] e : QuadrupleAlgebra K) :=
  GradedTensorProduct.tmul_one_mul_one_tmul (quadPolyGrading K) (extTwoGrading K) P e

@[simp]
lemma quadDiff_quadX (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadX K) = 0 := by
  rw [quadX, quadDiff_tmul, quadPolyDeriv_X, extTwoDelta_one]
  simp

@[simp]
lemma quadDiff_quadY (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadY K) = 0 := by
  rw [quadY, quadDiff_tmul, quadPolyDeriv_one, extGen_mul_self, extTwoDelta_y]
  simp

@[simp]
lemma quadDiff_quadB (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadB K) = 0 := by
  rw [quadB, quadDiff_tmul, quadPolyDeriv_X, extTwoDelta_one]
  simp

@[simp]
lemma quadDiff_quadA (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadA K) = quadX K * quadY K := by
  rw [quadA, quadX, quadY, quadDiff_tmul, quadPolyDeriv_X, extTwoDelta_one,
    poly_tmul_one_mul_one_tmul_ext]
  simp

@[simp]
lemma quadDiff_quadU (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadU K) = quadA K * quadY K := by
  rw [quadU, quadA, quadY, quadDiff_tmul, quadPolyDeriv_X, extTwoDelta_one,
    poly_tmul_one_mul_one_tmul_ext]
  simp

@[simp]
lemma quadDiff_quadV (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadV K) = quadB K * quadY K := by
  rw [quadV, quadB, quadY, quadDiff_tmul, quadPolyDeriv_X, extTwoDelta_one,
    poly_tmul_one_mul_one_tmul_ext]
  simp

@[simp]
lemma quadDiff_quadW (K : Type*) [CommRing K] (θ : K) :
    quadDiff K θ (quadW K) =
      (2 : K) • (quadX K * quadU K) - quadA K ^ 2 + θ • quadB K ^ 2 := by
  have hmul (P Q : MvPolynomial (Fin 5) K) :
      (P ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) *
        (Q ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) =
        ((P * Q) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) :=
    ((GradedTensorProduct.includeLeftRingHom (quadPolyGrading K) (extTwoGrading K)).map_mul
      P Q).symm
  have h2smul : (2 : K) • ((X 0 * X 3) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) :
      QuadrupleAlgebra K) =
      ((C (2 : K) * (X 0 * X 3)) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) :
        QuadrupleAlgebra K) := by
    rw [← TauCeti.gradedTensor_smul_tmul, smul_eq_C_mul]
  have hθsmul : θ • ((X 2 * X 2) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) :
      QuadrupleAlgebra K) =
      ((C θ * (X 2 * X 2)) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) :
        QuadrupleAlgebra K) := by
    rw [← TauCeti.gradedTensor_smul_tmul, smul_eq_C_mul]
  rw [quadW, quadX, quadU, quadA, quadB, quadDiff_tmul, quadPolyDeriv_one,
    TauCeti.gradedTensor_zero_tmul, zero_add, mul_one, extTwoDelta_w, quadRelPoly]
  simp only [sq]
  rw [hmul (X 0) (X 3), hmul (X 1) (X 1), hmul (X 2) (X 2), h2smul, hθsmul]
  dsimp [GradedTensorProduct.tmul]
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.neg_tmul,
    map_add, map_neg, mul_assoc]

end QuadrupleModel

end Papers.arxiv_2304_10296
