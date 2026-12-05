module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2304_10296.QuadrupleMassey

/-!
# Quadruple Massey Vanishing & Triple Massey Persistence in `quadrupleExample` (Section 3.2)

This module proves the main theorems of Section 3.2 and Theorem 1.1(3)
of Milivojevic (`arXiv:2304.10296`) on the commutative differential graded `K`-algebra
`Λ(x₂, y₃, a₄, b₄, u₆, v₆, w₇)` with `dw = 2xu - a^2 + θ b^2` (`QuadrupleMassey.lean`):

1. `quadrupleExample_masseyDefined`: the quadruple Massey product `⟨[x], [y], [y], [x]⟩` is
   well-defined over any field `K` and any `θ : K`.
2. `quadrupleExample_masseyTrivial_of_isSquare`: whenever `IsSquare θ` in `K` (in particular over
   `ℂ` when `θ = -1`, or over `K(√θ)`), `⟨[x], [y], [y], [x]⟩` is trivial.
3. `quadrupleExample_not_masseyTrivial_of_not_isSquare`: whenever `(2 : K) ≠ 0` and `¬ IsSquare θ`
   in `K` (in particular over `ℝ` when `θ = -1`), `⟨[x], [y], [y], [x]⟩` is non-trivial.
4. `quadrupleExample_tripleMassey_xyb_not_trivial`: over any field `K` and any `θ : K`, the triple
   Massey product `⟨[x], [y], [b]⟩` on the unextended CDGA is well-defined and non-trivial.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

section CoordinateExtraction

open MvPolynomial

/-- Scalar coordinate functional on `QuadrupleAlgebra K` extracting the coefficient of
`monomial m 1 ᵍ⊗ₜ stdExteriorBasis K 2 s`. -/
noncomputable def quadCoord (K : Type*) [CommRing K] (m : Fin 5 →₀ ℕ)
    (s : Finset (Fin 2)) : QuadrupleAlgebra K →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun P ↦ (P.coeff m) • ((stdExteriorBasis K 2).coord s)
      map_add' := fun P₁ P₂ ↦ by simp [add_smul]
      map_smul' := fun c P ↦ by simp [mul_smul] }

@[simp]
lemma quadCoord_tmul (K : Type*) [CommRing K] (m : Fin 5 →₀ ℕ)
    (s : Finset (Fin 2)) (P : MvPolynomial (Fin 5) K) (e : ExteriorAlgebra K (Fin 2 → K)) :
    quadCoord K m s (P ᵍ⊗ₜ[K] e) = P.coeff m * (stdExteriorBasis K 2).coord s e :=
  rfl

private lemma weight_quadPolyWeights_eq (m : Fin 5 →₀ ℕ) :
    Finsupp.weight quadPolyWeights m =
      2 * (m 0 : ℤ) + 4 * (m 1 : ℤ) + 4 * (m 2 : ℤ) + 6 * (m 3 : ℤ) + 6 * (m 4 : ℤ) := by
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

private lemma even_weight_quadPoly' (m : Fin 5 →₀ ℕ) :
    Even (Finsupp.weight quadPolyWeights m) := by
  refine ⟨(m 0 : ℤ) + 2 * (m 1 : ℤ) + 2 * (m 2 : ℤ) + 3 * (m 3 : ℤ) + 3 * (m 4 : ℤ), ?_⟩
  rw [weight_quadPolyWeights_eq]
  ring

lemma quadPoly_eq_zero_of_odd {K : Type*} [CommRing K] {p : ℤ} (hp : Odd p)
    {P : MvPolynomial (Fin 5) K} (hP : P ∈ quadPolyGrading K p) : P = 0 := by
  ext m
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hm
  have hw : Finsupp.weight quadPolyWeights m = p :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p P).mp hP hm
  exact absurd (hw ▸ even_weight_quadPoly' m) (Int.not_even_iff_odd.mpr hp)

lemma quadPoly_eq_zero_of_lt_zero {K : Type*} [CommRing K] {p : ℤ} (hp : p < 0)
    {P : MvPolynomial (Fin 5) K} (hP : P ∈ quadPolyGrading K p) : P = 0 := by
  ext m
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hm
  have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p P).mp hP hm
  rw [weight_quadPolyWeights_eq] at hw
  omega

lemma quadPoly_eq_C_of_zero {K : Type*} [CommRing K]
    {P : MvPolynomial (Fin 5) K} (hP : P ∈ quadPolyGrading K 0) :
    P = C (P.coeff 0) := by
  ext m
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [coeff_C, ite_eq_right (Ne.symm hm0)]
    by_contra hm
    have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights 0 P).mp hP hm
    rw [weight_quadPolyWeights_eq] at hw
    have h0 : m 0 = 0 := by omega
    have h1 : m 1 = 0 := by omega
    have h2 : m 2 = 0 := by omega
    have h3 : m 3 = 0 := by omega
    have h4 : m 4 = 0 := by omega
    apply hm0
    ext i; fin_cases i <;> assumption

private lemma quadDiff_tmul' {K : Type*} [CommRing K] (θ : K)
    (P : MvPolynomial (Fin 5) K) (e : ExteriorAlgebra K (Fin 2 → K)) :
    quadDiff K θ (P ᵍ⊗ₜ[K] e) =
      (quadPolyDeriv K P) ᵍ⊗ₜ[K] (extGen K 2 0 * e) +
        (quadRelPoly K θ * P) ᵍ⊗ₜ[K] extTwoDelta K e :=
  rfl

private lemma extTwoDelta_one' (K : Type*) [CommRing K] : extTwoDelta K 1 = 0 :=
  extTwoDelta_one K

private lemma extTwoDelta_y' (K : Type*) [CommRing K] : extTwoDelta K (extGen K 2 0) = 0 :=
  extTwoDelta_y K

lemma quadrupleGrading_one_eq_bot (K : Type*) [CommRing K] :
    quadrupleGrading K 1 = ⊥ := by
  rw [eq_bot_iff]
  refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
  intro p P hP e he
  by_cases hp : p < 0
  · rw [quadPoly_eq_zero_of_lt_zero hp hP, TauCeti.gradedTensor_zero_tmul]; exact zero_mem _
  · by_cases hq0 : 1 - p = 0
    · have hp1 : p = 1 := by omega
      subst hp1
      rw [quadPoly_eq_zero_of_odd (by decide : Odd (1 : ℤ)) hP,
        TauCeti.gradedTensor_zero_tmul]
      exact zero_mem _
    by_cases hq3 : 1 - p = 3
    · have : p < 0 := by omega
      exact absurd this hp
    by_cases hq7 : 1 - p = 7
    · have : p < 0 := by omega
      exact absurd this hp
    by_cases hq10 : 1 - p = 10
    · have : p < 0 := by omega
      exact absurd this hp
    have he0 : e = 0 := by
      have hbot : extTwoGrading K (1 - p) = ⊥ := by rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
      exact (Submodule.mem_bot K).mp (hbot ▸ he)
    rw [he0, TauCeti.gradedTensor_tmul_zero]; exact zero_mem _

lemma quadDiff_eq_zero_of_mem_two {K : Type*} [CommRing K] (θ : K)
    {z : QuadrupleAlgebra K} (hz : z ∈ quadrupleGrading K 2) :
    quadDiff K θ z = 0 := by
  refine (Submodule.mem_bot K).mp ?_
  have hle : quadrupleGrading K 2 ≤ LinearMap.ker (quadDiff K θ) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p P hP e he
    simp only [LinearMap.mem_ker]
    by_cases hp : p < 0
    · rw [quadPoly_eq_zero_of_lt_zero hp hP, TauCeti.gradedTensor_zero_tmul, map_zero]
    by_cases hp0 : p = 0
    · subst hp0
      have he0 : e = 0 := by
        have hbot : extTwoGrading K (2 - (0 : ℤ)) = ⊥ := by
          rw [extTwoGrading_other K (by omega) (by omega) (by omega) (by omega)]
        exact (Submodule.mem_bot K).mp (hbot ▸ he)
      rw [he0, TauCeti.gradedTensor_tmul_zero, map_zero]
    by_cases hp1 : p = 1
    · subst hp1
      rw [quadPoly_eq_zero_of_odd (by decide : Odd (1 : ℤ)) hP,
        TauCeti.gradedTensor_zero_tmul, map_zero]
    by_cases hp2 : p = 2
    · subst hp2
      have he0 : e ∈ Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
        have hsp : extTwoGrading K (2 - (2 : ℤ)) =
            Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
          simpa using extTwoGrading_zero K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      have hP2 : P = C (P.coeff (Finsupp.single 0 1)) * X 0 := by
        ext m
        rw [coeff_C_mul, coeff_X]
        split_ifs with hm0
        · subst hm0; simp
        · simp only [mul_zero]
          by_contra hnz
          have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights 2 P).mp hP hnz
          rw [weight_quadPolyWeights_eq] at hw
          have h0 : m 0 = 1 := by omega
          have h1 : m 1 = 0 := by omega
          have h2 : m 2 = 0 := by omega
          have h3 : m 3 = 0 := by omega
          have h4 : m 4 = 0 := by omega
          apply hm0
          ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
      rw [hP2, quadDiff_tmul', map_smul, extTwoDelta_one', smul_zero,
        TauCeti.gradedTensor_tmul_zero, add_zero]
      have hderiv : quadPolyDeriv K (C (P.coeff (Finsupp.single 0 1)) * X 0) = 0 := by
        rw [quadPolyDeriv_def]
        simp [Derivation.leibniz, pderiv_X]
      rw [hderiv, TauCeti.gradedTensor_zero_tmul]
    have hq0 : 2 - p ≠ 0 := by omega
    have hq3 : 2 - p ≠ 3 := by omega
    have hq7 : 2 - p ≠ 7 := by omega
    have hq10 : 2 - p ≠ 10 := by omega
    have he0 : e = 0 := by
      have hbot : extTwoGrading K (2 - p) = ⊥ := by rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
      exact (Submodule.mem_bot K).mp (hbot ▸ he)
    rw [he0, TauCeti.gradedTensor_tmul_zero, map_zero]
  exact hle hz

lemma quadDiff_eq_zero_of_mem_three {K : Type*} [CommRing K] (θ : K)
    {z : QuadrupleAlgebra K} (hz : z ∈ quadrupleGrading K 3) :
    quadDiff K θ z = 0 := by
  refine (Submodule.mem_bot K).mp ?_
  have hle : quadrupleGrading K 3 ≤ LinearMap.ker (quadDiff K θ) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p P hP e he
    simp only [LinearMap.mem_ker]
    by_cases hp : p < 0
    · rw [quadPoly_eq_zero_of_lt_zero hp hP, TauCeti.gradedTensor_zero_tmul, map_zero]
    by_cases hp0 : p = 0
    · subst hp0
      have he0 : e ∈ Submodule.span K {extGen K 2 0} := by
        have hsp : extTwoGrading K (3 - (0 : ℤ)) = Submodule.span K {extGen K 2 0} := by
          simpa using extTwoGrading_three K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      rw [quadPoly_eq_C_of_zero hP, quadDiff_tmul', map_smul, extTwoDelta_y', smul_zero,
        TauCeti.gradedTensor_tmul_zero, add_zero, mul_smul_comm, extGen_mul_self, smul_zero,
        TauCeti.gradedTensor_tmul_zero]
    by_cases hp3 : p = 3
    · subst hp3
      rw [quadPoly_eq_zero_of_odd (by decide : Odd (3 : ℤ)) hP,
        TauCeti.gradedTensor_zero_tmul, map_zero]
    have hq0 : 3 - p ≠ 0 := by omega
    have hq3 : 3 - p ≠ 3 := by omega
    have hq7 : 3 - p ≠ 7 := by omega
    have hq10 : 3 - p ≠ 10 := by omega
    have he0 : e = 0 := by
      have hbot : extTwoGrading K (3 - p) = ⊥ := by rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
      exact (Submodule.mem_bot K).mp (hbot ▸ he)
    rw [he0, TauCeti.gradedTensor_tmul_zero, map_zero]
  exact hle hz

/-- In `quadrupleGrading K 4`, the `quadA`-coefficient of `z` equals the `x y`-coefficient of
`quadDiff K θ z`. -/
lemma coord_a_eq_coord_xy_quadDiff {K : Type*} [CommRing K] (θ : K)
    {z : QuadrupleAlgebra K} (hz : z ∈ quadrupleGrading K 4) :
    quadCoord K (Finsupp.single 1 1) ∅ z =
      quadCoord K (Finsupp.single 0 1) {0} (quadDiff K θ z) := by
  have hle : quadrupleGrading K 4 ≤ LinearMap.ker
      (quadCoord K (Finsupp.single 1 1) ∅ -
        quadCoord K (Finsupp.single 0 1) {0} ∘ₗ quadDiff K θ) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p P hP e he
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    by_cases hp4 : p = 4
    · subst hp4
      have he0 : e ∈ Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
        have hsp : extTwoGrading K (4 - (4 : ℤ)) =
            Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
          simpa using extTwoGrading_zero K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      rw [quadDiff_tmul', map_smul, extTwoDelta_one', smul_zero, TauCeti.gradedTensor_tmul_zero,
        add_zero, mul_smul_comm, mul_one, quadCoord_tmul, quadCoord_tmul]
      rw [← stdExteriorBasis_empty K 2, ← stdExteriorBasis_singleton K 2 0,
        map_smul, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [quadPolyDeriv_def]
      simp only [add_apply, smul_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_X_mul', smul_eq_mul]
      simp [MvPolynomial.coeff_pderiv]
    · by_cases hp1 : p = 1
      · subst hp1
        rw [quadPoly_eq_zero_of_odd (by decide : Odd (1 : ℤ)) hP,
          TauCeti.gradedTensor_zero_tmul]
        simp
      by_cases hp_lt : p < 0
      · rw [quadPoly_eq_zero_of_lt_zero hp_lt hP, TauCeti.gradedTensor_zero_tmul]
        simp
      · have hq0 : 4 - p ≠ 0 := by omega
        have hq3 : 4 - p ≠ 3 := by omega
        have hq7 : 4 - p ≠ 7 := by omega
        have hq10 : 4 - p ≠ 10 := by omega
        have he0 : e = 0 := by
          have hbot : extTwoGrading K (4 - p) = ⊥ := by rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
          exact (Submodule.mem_bot K).mp (hbot ▸ he)
        rw [he0, TauCeti.gradedTensor_tmul_zero]
        simp
  exact sub_eq_zero.mp (hle hz)

/-- In `quadrupleGrading K 6`, the `quadU`-coefficient of `z` equals the `a y`-coefficient of
`quadDiff K θ z`, and the `quadV`-coefficient of `z` equals the `b y`-coefficient of
`quadDiff K θ z`. -/
lemma coord_uv_eq_coord_quadDiff {K : Type*} [CommRing K] (θ : K)
    {z : QuadrupleAlgebra K} (hz : z ∈ quadrupleGrading K 6) :
    quadCoord K (Finsupp.single 3 1) ∅ z =
        quadCoord K (Finsupp.single 1 1) {0} (quadDiff K θ z) ∧
      quadCoord K (Finsupp.single 4 1) ∅ z =
        quadCoord K (Finsupp.single 2 1) {0} (quadDiff K θ z) := by
  have hle : quadrupleGrading K 6 ≤ LinearMap.ker
      (quadCoord K (Finsupp.single 3 1) ∅ -
        quadCoord K (Finsupp.single 1 1) {0} ∘ₗ quadDiff K θ) ⊓
      LinearMap.ker
      (quadCoord K (Finsupp.single 4 1) ∅ -
        quadCoord K (Finsupp.single 2 1) {0} ∘ₗ quadDiff K θ) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p P hP e he
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      sub_eq_zero]
    by_cases hp6 : p = 6
    · subst hp6
      have he0 : e ∈ Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
        have hsp : extTwoGrading K (6 - (6 : ℤ)) =
            Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
          simpa using extTwoGrading_zero K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      rw [quadDiff_tmul', map_smul, extTwoDelta_one', smul_zero, TauCeti.gradedTensor_tmul_zero,
        add_zero, mul_smul_comm, mul_one, quadCoord_tmul, quadCoord_tmul, quadCoord_tmul,
        quadCoord_tmul]
      rw [← stdExteriorBasis_empty K 2, ← stdExteriorBasis_singleton K 2 0,
        map_smul, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [quadPolyDeriv_def]
      simp only [add_apply, smul_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_X_mul', smul_eq_mul]
      constructor
      · simp [MvPolynomial.coeff_pderiv]
      · simp [MvPolynomial.coeff_pderiv]
    · by_cases hp3 : p = 3
      · subst hp3
        rw [quadPoly_eq_zero_of_odd (by decide : Odd (3 : ℤ)) hP, TauCeti.gradedTensor_zero_tmul]
        simp
      by_cases hp_lt : p < 0
      · rw [quadPoly_eq_zero_of_lt_zero hp_lt hP, TauCeti.gradedTensor_zero_tmul]
        simp
      · have hq0 : 6 - p ≠ 0 := by omega
        have hq3 : 6 - p ≠ 3 := by omega
        have hq7 : 6 - p ≠ 7 := by omega
        have hq10 : 6 - p ≠ 10 := by omega
        have he0 : e = 0 := by
          have hbot : extTwoGrading K (6 - p) = ⊥ := by rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
          exact (Submodule.mem_bot K).mp (hbot ▸ he)
        rw [he0, TauCeti.gradedTensor_tmul_zero]
        simp
  obtain ⟨h1, h2⟩ := hle hz
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- Every element in `quadrupleGrading K 7` has differential proportional to
`quadDiff K θ (quadW K) = 2 x u - a^2 + θ b^2`. -/
lemma exists_smul_quadDiff_quadW_of_mem_seven {K : Type*} [CommRing K] (θ : K)
    {z : QuadrupleAlgebra K} (hz : z ∈ quadrupleGrading K 7) :
    ∃ lam : K, quadDiff K θ z = lam • quadDiff K θ (quadW K) := by
  have hle : quadrupleGrading K 7 ≤ Submodule.comap (quadDiff K θ)
      (Submodule.span K {quadDiff K θ (quadW K)}) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p P hP e he
    simp only [Submodule.mem_comap]
    by_cases hp0 : p = 0
    · subst hp0
      have he0 : e ∈ Submodule.span K {extGen K 2 1} := by
        have hsp : extTwoGrading K (7 - (0 : ℤ)) = Submodule.span K {extGen K 2 1} := by
          simpa using extTwoGrading_seven K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      rw [quadPoly_eq_C_of_zero hP]
      have hterm : C (P.coeff 0) ᵍ⊗ₜ[K] (c • extGen K 2 1) =
          (P.coeff 0 * c) • quadW K := by
        rw [C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
          TauCeti.gradedTensor_smul_tmul, TauCeti.gradedTensor_tmul_smul, smul_smul]
        rfl
      rw [hterm, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    by_cases hp4 : p = 4
    · subst hp4
      have he0 : e ∈ Submodule.span K {extGen K 2 0} := by
        have hsp : extTwoGrading K (7 - (4 : ℤ)) = Submodule.span K {extGen K 2 0} := by
          simpa using extTwoGrading_three K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      rw [quadDiff_tmul', map_smul, extTwoDelta_y', smul_zero, TauCeti.gradedTensor_tmul_zero,
        add_zero, mul_smul_comm, extGen_mul_self, smul_zero, TauCeti.gradedTensor_tmul_zero]
      exact zero_mem _
    by_cases hp7 : p = 7
    · subst hp7
      rw [quadPoly_eq_zero_of_odd (by decide : Odd (7 : ℤ)) hP,
        TauCeti.gradedTensor_zero_tmul, map_zero]
      exact zero_mem _
    by_cases hp_lt : p < 0
    · rw [quadPoly_eq_zero_of_lt_zero hp_lt hP,
        TauCeti.gradedTensor_zero_tmul, map_zero]
      exact zero_mem _
    · have hq0 : 7 - p ≠ 0 := by omega
      have hq3 : 7 - p ≠ 3 := by omega
      have hq7 : 7 - p ≠ 7 := by omega
      have hq10 : 7 - p ≠ 10 := by omega
      have he0 : e = 0 := by
        have hbot : extTwoGrading K (7 - p) = ⊥ := by rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
        exact (Submodule.mem_bot K).mp (hbot ▸ he)
      rw [he0, TauCeti.gradedTensor_tmul_zero, map_zero]
      exact zero_mem _
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hle hz)
  exact ⟨lam, hlam.symm⟩

end CoordinateExtraction

/-! ### Main Theorems of Section 3.2 -/

section QuadrupleTheorems

open MvPolynomial

/-- Degree tuple `(2, 3, 3, 2)` for the quadruple Massey product `⟨[x], [y], [y], [x]⟩`. -/
def quadDegVec : Fin 4 → ℤ := ![2, 3, 3, 2]

lemma quadDegVec_def : quadDegVec = ![2, 3, 3, 2] := rfl
@[simp] lemma quadDegVec_zero : quadDegVec 0 = 2 := rfl
@[simp] lemma quadDegVec_one : quadDegVec 1 = 3 := rfl
@[simp] lemma quadDegVec_two : quadDegVec 2 = 3 := rfl
@[simp] lemma quadDegVec_three : quadDegVec 3 = 2 := rfl

/-- Cohomology tuple `([x], [y], [y], [x])` in `Λ(x, y, a, b, u, v, w)`. -/
noncomputable def quadClassVec (K : Type*) [Field K] (θ : K) :
    Fin 4 → (isDGAlgebra_quadruple K θ).Cohomology :=
  ![Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
      ⟨quadX K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadX K θ)⟩,
    Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
      ⟨quadY K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadY K θ)⟩,
    Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
      ⟨quadY K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadY K θ)⟩,
    Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
      ⟨quadX K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadX K θ)⟩]

/-- Two-parameter family of defining systems for `⟨[x], [y], [y], [x]⟩` indexed by
`(k₁, k₃) ∈ K²`. -/
noncomputable def quadParamSystem (K : Type*) [Field K] (k₁ k₃ : K) :
    Fin 4 → Fin 4 → QuadrupleAlgebra K :=
  fun i j ↦
    match i.val, j.val with
    | 0, 0 => quadX K
    | 1, 1 => quadY K
    | 2, 2 => quadY K
    | 3, 3 => quadX K
    | 0, 1 => quadA K + k₁ • quadB K
    | 1, 2 => 0
    | 2, 3 => -quadA K + k₃ • quadB K
    | 0, 2 => quadU K + k₁ • quadV K
    | 1, 3 => quadU K - k₃ • quadV K
    | _, _ => 0

lemma quadParamSystem_isDefining (K : Type*) [Field K] (θ k₁ k₃ : K) :
    (isDGAlgebra_quadruple K θ).IsMasseyDefiningSystem (by omega : 2 ≤ 4)
      quadDegVec (quadClassVec K θ) (quadParamSystem K k₁ k₃) := by
  have hyx : quadY K * quadX K = quadX K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 6 = 1 := by decide
    simpa [hpow] using hc
  have hya : quadY K * quadA K = quadA K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadA_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hyb : quadY K * quadB K = quadB K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadB_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hnot
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, le_refl, zero_le,
        Fin.reduceLE, not_true_eq_false, and_true, true_and,
        quadParamSystem, quadDegVec,
        TauCeti.IsDGAlgebra.masseyDegree_def] at hij hnot ⊢
    · exact quadX_mem K
    · exact add_mem (quadA_mem K) (Submodule.smul_mem _ _ (quadB_mem K))
    · exact add_mem (quadU_mem K) (Submodule.smul_mem _ _ (quadV_mem K))
    · exact quadY_mem K
    · exact zero_mem _
    · exact sub_mem (quadU_mem K) (Submodule.smul_mem _ _ (quadV_mem K))
    · exact quadY_mem K
    · exact add_mem (neg_mem (quadA_mem K)) (Submodule.smul_mem _ _ (quadB_mem K))
    · exact quadX_mem K
  · intro i
    fin_cases i
    · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadX K θ), rfl⟩
    · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadY K θ), rfl⟩
    · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadY K θ), rfl⟩
    · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadX K θ), rfl⟩
  · intro i j hij hnot
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lt_self_iff_false, Fin.zero_lt_one,
        Fin.reduceLT, not_true_eq_false, and_true, true_and] at hij hnot ⊢
    · have hIco : Finset.Ico (0 : Fin 4) 1 = {0} := by decide
      simp [hIco, quadParamSystem, TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
    · have hIco : Finset.Ico (0 : Fin 4) 2 = {0, 1} := by decide
      have hIcc : Finset.Icc (0 : Fin 4) 1 = {0, 1} := by decide
      dsimp only [quadParamSystem]; simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
      rw [hIco, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      rw [Finset.Icc_self, hIcc]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_singleton,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub,
        show min 1 3 = 1 by decide, show min 2 3 = 2 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        quadDiff_quadU, quadDiff_quadV, map_add, map_smul, add_mul, smul_mul_assoc,
        zero_add]
      have hs1 : (((((2 - ((0 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
      have hs2 : (((((2 + 3 - ((1 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
      rw [hs1, hs2]
      simp only [Int.cast_one, one_smul, mul_zero, smul_zero, zero_add]
    · have hIco : Finset.Ico (1 : Fin 4) 2 = {1} := by decide
      have hy2 : quadY K * quadY K = 0 := by
        change GradedTensorProduct.includeRight (quadPolyGrading K) (extTwoGrading K)
            (extGen K 2 0) *
          GradedTensorProduct.includeRight (quadPolyGrading K) (extTwoGrading K)
            (extGen K 2 0) = 0
        rw [← map_mul, extGen_mul_self, map_zero]
      simp [hIco, hy2, quadParamSystem, TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
    · have hIco : Finset.Ico (1 : Fin 4) 3 = {1, 2} := by decide
      have hIcc : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
      dsimp only [quadParamSystem]; simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
      rw [hIco, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      rw [Finset.Icc_self, hIcc]
      simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.sum_singleton,
        Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
        Nat.reduceAdd, Nat.reduceSub, show min 2 3 = 2 by decide,
        Matrix.cons_val_one, Matrix.cons_val,
        quadDiff_quadU, quadDiff_quadV, map_sub, map_smul,
        zero_mul, smul_zero, add_zero, sub_self, sub_zero,
        mul_add, mul_neg, mul_smul_comm, hya, hyb]
      have hs : (((Int.negOnePow 3 : ℤˣ) : ℤ)) = -1 := by decide
      rw [hs]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_add_rev, neg_neg]
      abel
    · have hIco : Finset.Ico (2 : Fin 4) 3 = {2} := by decide
      dsimp only [quadParamSystem]; simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
      rw [hIco, Finset.sum_singleton]
      rw [Finset.Icc_self]
      simp only [Finset.sum_singleton, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
        Nat.reduceAdd, Nat.reduceSub, show min 3 3 = 3 by decide, Matrix.cons_val,
        quadDiff_quadA, quadDiff_quadB, map_add, map_neg, map_smul,
        add_zero, smul_zero, hyx, sub_self, sub_zero]
      have hs : (((Int.negOnePow 3 : ℤˣ) : ℤ)) = -1 := by decide
      rw [hs]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]

private lemma quadParamSystem_cocycle (K : Type*) [Field K] (θ k₁ k₃ : K) :
    (isDGAlgebra_quadruple K θ).masseyCocycle (by omega : 2 ≤ 4) quadDegVec
        (quadParamSystem K k₁ k₃) =
      (2 : K) • (quadX K * quadU K) - quadA K ^ 2 + (k₁ * k₃) • quadB K ^ 2 +
        (k₁ - k₃) • (quadX K * quadV K - quadA K * quadB K) := by
  have hIco : Finset.Ico (⟨0, by decide⟩ : Fin 4) ⟨4 - 1, by decide⟩ = {0, 1, 2} := by decide
  have hIcc0 : Finset.Icc (⟨0, by decide⟩ : Fin 4) 0 = {0} := by decide
  have hIcc1 : Finset.Icc (⟨0, by decide⟩ : Fin 4) 1 = {0, 1} := by decide
  have hIcc2 : Finset.Icc (⟨0, by decide⟩ : Fin 4) 2 = {0, 1, 2} := by decide
  have hxu : quadU K * quadX K = quadX K * quadU K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadU_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hxv : quadV K * quadX K = quadX K * quadV K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadV_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hab : quadB K * quadA K = quadA K * quadB K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadB_mem K) (quadA_mem K)
    have hpow : Int.negOnePow 16 = 1 := by decide
    simpa [hpow] using hc
  rw [TauCeti.IsDGAlgebra.masseyCocycle_def, hIco]
  dsimp only [quadParamSystem]; simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
  have hv2 : (![2, 3, 3, 2] : Fin 4 → ℤ) 2 = 3 := rfl
  rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
  rw [hIcc0, hIcc1, hIcc2]
  simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.sum_singleton,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub,
    Nat.min_eq_left, Nat.one_le_ofNat, show (2 : ℕ) ≤ 3 by omega, show min 3 3 = 3 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_sub, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, hxu,
    sq, two_smul, sub_smul, smul_sub, smul_add, mul_neg]
  rw [hv2]
  have hs0 : (((((2 - ((0 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
  have hs1 : (((((∑ r ∈ ({0, 1} : Finset (Fin 4)), ![2, 3, 3, 2] r -
      ((1 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 :=
    by decide
  have hs2 : (((((2 + (3 + 3) - ((2 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
  rw [hs0, hs1, hs2]
  simp only [Int.cast_one, one_smul, one_mul, hxv, hab, mul_comm k₃ k₁]
  abel_nf

/-- Over any field `K` and any `θ : K`, the quadruple Massey product `⟨[x], [y], [y], [x]⟩` in
`quadrupleExample` is well-defined (`IsMasseyDefined`). -/
theorem quadrupleExample_masseyDefined (K : Type*) [Field K] (θ : K) :
    (isDGAlgebra_quadruple K θ).IsMasseyDefined (by omega : 2 ≤ 4)
      quadDegVec (quadClassVec K θ) := by
  rw [(isDGAlgebra_quadruple K θ).isMasseyDefined_iff]
  exact ⟨quadParamSystem K 0 0, quadParamSystem_isDefining K θ 0 0⟩

/-- **Vanishing under square root extension (Section 3.2)**: whenever `IsSquare θ` in `K`
(in particular over `ℂ` for `θ = -1`, or over `K(√θ)`), the quadruple Massey product
`⟨[x], [y], [y], [x]⟩` is trivial. -/
theorem quadrupleExample_masseyTrivial_of_isSquare (K : Type*) [Field K] (θ : K)
    (hθ : IsSquare θ) :
    (isDGAlgebra_quadruple K θ).IsMasseyTrivial (by omega : 2 ≤ 4)
      quadDegVec (quadClassVec K θ) := by
  obtain ⟨r, hr⟩ := hθ
  rw [TauCeti.IsDGAlgebra.isMasseyTrivial_iff]
  refine ⟨quadParamSystem K r r, quadParamSystem_isDefining K θ r r, ⟨quadW K, ?_⟩⟩
  rw [quadDiff_quadW, quadParamSystem_cocycle, ← hr, sub_self, zero_smul, add_zero]

/-- Specialization to `ℂ` (`θ = -1`): `⟨[x], [y], [y], [x]⟩` is trivial over `ℂ`. -/
theorem quadrupleExample_complex_masseyTrivial :
    (isDGAlgebra_quadruple ℂ (-1)).IsMasseyTrivial (by omega : 2 ≤ 4)
      quadDegVec (quadClassVec ℂ (-1)) :=
  quadrupleExample_masseyTrivial_of_isSquare ℂ (-1) ⟨Complex.I, by simp⟩

private noncomputable def quadBaseChangeParamSystem (K F : Type*) [Field K] [Field F]
    [Algebra K F] (r : F) : Fin 4 → Fin 4 → F ⊗[K] QuadrupleAlgebra K :=
  fun i j ↦
    match i.val, j.val with
    | 0, 0 => (1 : F) ⊗ₜ[K] quadX K
    | 1, 1 => (1 : F) ⊗ₜ[K] quadY K
    | 2, 2 => (1 : F) ⊗ₜ[K] quadY K
    | 3, 3 => (1 : F) ⊗ₜ[K] quadX K
    | 0, 1 => (1 : F) ⊗ₜ[K] quadA K + r ⊗ₜ[K] quadB K
    | 1, 2 => 0
    | 2, 3 => -((1 : F) ⊗ₜ[K] quadA K) + r ⊗ₜ[K] quadB K
    | 0, 2 => (1 : F) ⊗ₜ[K] quadU K + r ⊗ₜ[K] quadV K
    | 1, 3 => (1 : F) ⊗ₜ[K] quadU K - r ⊗ₜ[K] quadV K
    | _, _ => 0

private lemma quadBaseChangeParamSystem_isDefining (K F : Type*) [Field K] [Field F]
    [Algebra K F] (θ : K) (r : F) :
    ((isDGAlgebra_quadruple K θ).baseChange F).IsMasseyDefiningSystem (by omega : 2 ≤ 4)
      quadDegVec
      (fun i ↦ (isDGAlgebra_quadruple K θ).baseChangeCohomologyMap F (quadClassVec K θ i))
      (quadBaseChangeParamSystem K F r) := by
  have hyx : quadY K * quadX K = quadX K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 6 = 1 := by decide
    simpa [hpow] using hc
  have hya : quadY K * quadA K = quadA K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadA_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hyb : quadY K * quadB K = quadB K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadB_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hnot
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, le_refl, zero_le,
        Fin.reduceLE, not_true_eq_false, and_true, true_and,
        quadBaseChangeParamSystem, quadDegVec,
        TauCeti.IsDGAlgebra.masseyDegree_def] at hij hnot ⊢
    · exact Submodule.tmul_mem_baseChange_of_mem _ (quadX_mem K)
    · exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ (quadA_mem K))
        (Submodule.tmul_mem_baseChange_of_mem _ (quadB_mem K))
    · exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ (quadU_mem K))
        (Submodule.tmul_mem_baseChange_of_mem _ (quadV_mem K))
    · exact Submodule.tmul_mem_baseChange_of_mem _ (quadY_mem K)
    · exact zero_mem _
    · exact sub_mem (Submodule.tmul_mem_baseChange_of_mem _ (quadU_mem K))
        (Submodule.tmul_mem_baseChange_of_mem _ (quadV_mem K))
    · exact Submodule.tmul_mem_baseChange_of_mem _ (quadY_mem K)
    · exact add_mem (neg_mem (Submodule.tmul_mem_baseChange_of_mem _ (quadA_mem K)))
        (Submodule.tmul_mem_baseChange_of_mem _ (quadB_mem K))
    · exact Submodule.tmul_mem_baseChange_of_mem _ (quadX_mem K)
  · intro i
    fin_cases i <;>
      · refine ⟨((isDGAlgebra_quadruple K θ).baseChange F).mem_cycles.mpr
          (by simp [quadBaseChangeParamSystem, LinearMap.baseChange_tmul]), ?_⟩
        simp only [quadBaseChangeParamSystem, quadClassVec, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk]
  · intro i j hij hnot
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lt_self_iff_false, Fin.zero_lt_one,
        Fin.reduceLT, not_true_eq_false, and_true, true_and] at hij hnot ⊢
    · have hIco : Finset.Ico (0 : Fin 4) 1 = {0} := by decide
      simp [hIco, quadBaseChangeParamSystem, TauCeti.IsDGAlgebra.masseyDegree_def,
        quadDegVec_def, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    · have hIco : Finset.Ico (0 : Fin 4) 2 = {0, 1} := by decide
      have hIcc : Finset.Icc (0 : Fin 4) 1 = {0, 1} := by decide
      dsimp only [quadBaseChangeParamSystem]
      simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
      rw [hIco, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.Icc_self, hIcc]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_singleton,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub,
        show min 1 3 = 1 by decide, show min 2 3 = 2 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, LinearMap.baseChange_tmul, quadDiff_quadU, quadDiff_quadV,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, add_mul, zero_add]
      have hs1 : (((((2 - ((0 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
      have hs2 : (((((2 + 3 - ((1 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
      rw [hs1, hs2]
      simp only [Int.cast_one, one_smul, mul_zero, zero_add]
    · have hIco : Finset.Ico (1 : Fin 4) 2 = {1} := by decide
      have hy2 : quadY K * quadY K = 0 := by
        change GradedTensorProduct.includeRight (quadPolyGrading K) (extTwoGrading K)
            (extGen K 2 0) *
          GradedTensorProduct.includeRight (quadPolyGrading K) (extTwoGrading K)
            (extGen K 2 0) = 0
        rw [← map_mul, extGen_mul_self, map_zero]
      simp [hIco, hy2, quadBaseChangeParamSystem, TauCeti.IsDGAlgebra.masseyDegree_def,
        quadDegVec_def, Algebra.TensorProduct.tmul_mul_tmul]
    · have hIco : Finset.Ico (1 : Fin 4) 3 = {1, 2} := by decide
      have hIcc : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
      dsimp only [quadBaseChangeParamSystem]
      simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
      rw [hIco, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.Icc_self, hIcc]
      simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.sum_singleton,
        Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
        Nat.reduceAdd, Nat.reduceSub, show min 2 3 = 2 by decide,
        Matrix.cons_val_one, Matrix.cons_val,
        map_sub, LinearMap.baseChange_tmul, quadDiff_quadU, quadDiff_quadV,
        zero_mul, sub_self, sub_zero,
        mul_add, mul_neg, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        hya, hyb]
      have hs : (((Int.negOnePow 3 : ℤˣ) : ℤ)) = -1 := by decide
      rw [hs]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_add_rev, neg_neg]
      abel
    · have hIco : Finset.Ico (2 : Fin 4) 3 = {2} := by decide
      dsimp only [quadBaseChangeParamSystem]
      simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
      rw [hIco, Finset.sum_singleton, Finset.Icc_self]
      simp only [Finset.sum_singleton, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
        Nat.reduceAdd, Nat.reduceSub, show min 3 3 = 3 by decide, Matrix.cons_val,
        map_add, map_neg, LinearMap.baseChange_tmul, quadDiff_quadA, quadDiff_quadB,
        sub_self, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        hyx, sub_eq_add_neg]
      have hs : ((((3 + -0 : ℤ).negOnePow : ℤˣ) : ℤ)) = -1 := by decide
      rw [hs]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, TensorProduct.tmul_zero,
        add_zero]

private lemma quadBaseChangeParamSystem_cocycle (K F : Type*) [Field K] [Field F]
    [Algebra K F] (θ : K) {r : F} (hr : r * r = algebraMap K F θ) :
    ((isDGAlgebra_quadruple K θ).baseChange F).masseyCocycle (by omega : 2 ≤ 4) quadDegVec
        (quadBaseChangeParamSystem K F r) =
      ((quadDiff K θ).baseChange F) ((1 : F) ⊗ₜ[K] quadW K) := by
  have hIco : Finset.Ico (⟨0, by decide⟩ : Fin 4) ⟨4 - 1, by decide⟩ = {0, 1, 2} := by decide
  have hIcc0 : Finset.Icc (⟨0, by decide⟩ : Fin 4) 0 = {0} := by decide
  have hIcc1 : Finset.Icc (⟨0, by decide⟩ : Fin 4) 1 = {0, 1} := by decide
  have hIcc2 : Finset.Icc (⟨0, by decide⟩ : Fin 4) 2 = {0, 1, 2} := by decide
  have hxu : quadU K * quadX K = quadX K * quadU K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadU_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hxv : quadV K * quadX K = quadX K * quadV K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadV_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hab : quadB K * quadA K = quadA K * quadB K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadB_mem K) (quadA_mem K)
    have hpow : Int.negOnePow 16 = 1 := by decide
    simpa [hpow] using hc
  have hr2 : (r * r) ⊗ₜ[K] (quadB K * quadB K) =
      (1 : F) ⊗ₜ[K] (θ • (quadB K * quadB K)) := by
    rw [hr, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  rw [TauCeti.IsDGAlgebra.masseyCocycle_def, hIco]
  dsimp only [quadBaseChangeParamSystem]
  simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def]
  have hv2 : (![2, 3, 3, 2] : Fin 4 → ℤ) 2 = 3 := rfl
  rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hIcc0, hIcc1, hIcc2]
  simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.sum_singleton,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub,
    Nat.min_eq_left, Nat.one_le_ofNat, show (2 : ℕ) ≤ 3 by omega, show min 3 3 = 3 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_sub, mul_add, add_mul, mul_neg,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hxu, hxv, hab, hr2]
  rw [hv2]
  have hs0 : (((((2 - ((0 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
  have hs1 : (((((∑ r ∈ ({0, 1} : Finset (Fin 4)), ![2, 3, 3, 2] r -
      ((1 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
  have hs2 : (((((2 + (3 + 3) - ((2 : ℕ) - (0 : ℕ)) : ℤ).negOnePow : ℤˣ) : ℤ))) = 1 := by decide
  rw [hs0, hs1, hs2]
  simp only [Int.cast_one, one_smul]
  rw [LinearMap.baseChange_tmul, quadDiff_quadW]
  simp only [sq, two_smul, sub_eq_add_neg, TensorProduct.tmul_add, TensorProduct.tmul_neg]
  abel

/-- **Base-change vanishing under square-root field extension (Section 3.2, Theorem 1.1(3))**:
for any field extension `K ⊂ F` and any `θ : K` whose image `algebraMap K F θ` is a square in `F`
(in particular for `F = K(√θ)`, or `K = ℝ`, `F = ℂ`, `θ = -1`), the quadruple Massey product
`⟨[1 ⊗ x], [1 ⊗ y], [1 ⊗ y], [1 ⊗ x]⟩` becomes trivial on
`(isDGAlgebra_quadruple K θ).baseChange F`. -/
theorem quadrupleExample_baseChange_masseyTrivial_of_isSquare
    (K F : Type*) [Field K] [Field F] [Algebra K F] (θ : K)
    (hθ : IsSquare (algebraMap K F θ)) :
    ((isDGAlgebra_quadruple K θ).baseChange F).IsMasseyTrivial (by omega : 2 ≤ 4)
      quadDegVec
      (fun i ↦ (isDGAlgebra_quadruple K θ).baseChangeCohomologyMap F (quadClassVec K θ i)) := by
  obtain ⟨r, hr⟩ := hθ
  rw [TauCeti.IsDGAlgebra.isMasseyTrivial_iff]
  refine ⟨quadBaseChangeParamSystem K F r, quadBaseChangeParamSystem_isDefining K F θ r,
    ⟨(1 : F) ⊗ₜ[K] quadW K, ?_⟩⟩
  exact (quadBaseChangeParamSystem_cocycle K F θ hr.symm).symm

/-- Specialization of `quadrupleExample_baseChange_masseyTrivial_of_isSquare` to `ℝ ⊂ ℂ` and
`θ = -1`: `⟨[1 ⊗ x], [1 ⊗ y], [1 ⊗ y], [1 ⊗ x]⟩` is trivial on
`(isDGAlgebra_quadruple ℝ (-1)).baseChange ℂ`. -/
theorem quadrupleExample_baseChange_complex_masseyTrivial :
    ((isDGAlgebra_quadruple ℝ (-1)).baseChange ℂ).IsMasseyTrivial (by omega : 2 ≤ 4)
      quadDegVec
      (fun i ↦ (isDGAlgebra_quadruple ℝ (-1)).baseChangeCohomologyMap ℂ
        (quadClassVec ℝ (-1) i)) :=
  quadrupleExample_baseChange_masseyTrivial_of_isSquare ℝ ℂ (-1)
    ⟨Complex.I, by simp⟩

end QuadrupleTheorems

end Papers.arxiv_2304_10296
