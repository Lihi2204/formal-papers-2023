module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2304_10296.QuadrupleMasseyTheorems

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Non-Triviality of the Quadruple Massey Product when `θ` Is Not a Square (Section 3.2)

This module proves the non-triviality results of Section 3.2 and
Theorem 1.1(3) of Milivojevic (`arXiv:2304.10296`) on `Λ(x₂, y₃, a₄, b₄, u₆, v₆, w₇)` with
`dw = 2xu - a^2 + θ b^2`:

1. `quadrupleExample_not_masseyTrivial_of_not_isSquare`: whenever `(2 : K) ≠ 0` and `¬ IsSquare θ`
   in `K`, the quadruple Massey product `⟨[x], [y], [y], [x]⟩` is non-trivial.
2. `quadrupleExample_real_not_masseyTrivial`: specialization to `ℝ` (`θ = -1`).
3. `quadrupleExample_tripleMassey_xyb_not_trivial`: over any field `K` and any `θ : K`, the triple
   Massey product `⟨[x], [y], [b]⟩` on the unextended CDGA is well-defined and non-trivial.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

section QuadrupleObstruction

open MvPolynomial

private lemma proj_quadDiff_succ {K : Type*} [Field K] (θ : K) (p : ℤ)
    (x : QuadrupleAlgebra K) :
    GradedRing.proj (quadrupleGrading K) (p + 1) (quadDiff K θ x) =
      quadDiff K θ (GradedRing.proj (quadrupleGrading K) p x) := by
  classical
  have hdecomp : x = ∑ i ∈ (DirectSum.decompose (quadrupleGrading K) x).support,
      (DirectSum.decompose (quadrupleGrading K) x i : QuadrupleAlgebra K) :=
    (DirectSum.sum_support_decompose (quadrupleGrading K) x).symm
  conv_lhs => rw [hdecomp, map_sum, map_sum]
  rw [GradedRing.proj_apply]
  by_cases hmem : p ∈ (DirectSum.decompose (quadrupleGrading K) x).support
  · rw [Finset.sum_eq_single p]
    · rw [GradedRing.proj_apply,
        DirectSum.decompose_of_mem_same (quadrupleGrading K)
          ((isDGAlgebra_quadruple K θ).map_mem
            (DirectSum.decompose (quadrupleGrading K) x p).2)]
    · intro i _ hne
      rw [GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne (quadrupleGrading K)
          ((isDGAlgebra_quadruple K θ).map_mem
            (DirectSum.decompose (quadrupleGrading K) x i).2) (by omega)]
    · intro hnot; exact absurd hmem hnot
  · have hzero : DirectSum.decompose (quadrupleGrading K) x p = 0 :=
      DFinsupp.notMem_support_iff.mp hmem
    rw [hzero, ZeroMemClass.coe_zero, map_zero, Finset.sum_eq_zero]
    intro i hi
    have hne : i ≠ p := fun h ↦ hmem (h ▸ hi)
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne (quadrupleGrading K)
        ((isDGAlgebra_quadruple K θ).map_mem
          (DirectSum.decompose (quadrupleGrading K) x i).2) (by omega)]

private lemma quad_tmul_mul_tmul {K : Type*} [CommRing K] {q₁ p₂ : ℤ}
    (P₁ : MvPolynomial (Fin 5) K)
    {e₁ : ExteriorAlgebra K (Fin 2 → K)} (he₁ : e₁ ∈ extTwoGrading K q₁)
    {P₂ : MvPolynomial (Fin 5) K} (hP₂ : P₂ ∈ quadPolyGrading K p₂)
    (e₂ : ExteriorAlgebra K (Fin 2 → K)) :
    ((P₁ ᵍ⊗ₜ[K] e₁ : QuadrupleAlgebra K) * (P₂ ᵍ⊗ₜ[K] e₂ : QuadrupleAlgebra K)) =
      ((P₁ * P₂) ᵍ⊗ₜ[K] (e₁ * e₂) : QuadrupleAlgebra K) := by
  rcases Int.even_or_odd p₂ with ⟨k, rfl⟩ | hodd
  · have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul (quadPolyGrading K) (extTwoGrading K)
      P₁ (⟨e₁, he₁⟩ : ↥(extTwoGrading K q₁)) (⟨P₂, hP₂⟩ : ↥(quadPolyGrading K (k + k))) e₂
    have hpow : (-1 : ℤˣ) ^ (q₁ * (k + k)) = 1 := by
      rw [← two_mul, mul_left_comm, mul_comm q₁ k, zpow_mul,
        show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow]
    rw [hpow, one_smul] at hmul
    exact hmul
  · rw [quadPoly_eq_zero_of_odd hodd hP₂, TauCeti.gradedTensor_zero_tmul, mul_zero, mul_zero,
      TauCeti.gradedTensor_zero_tmul]

private lemma quadPolyWeight_eq (m : Fin 5 →₀ ℕ) :
    Finsupp.weight quadPolyWeights m =
      (m 0 : ℤ) * 2 + (m 1 : ℤ) * 4 + (m 2 : ℤ) * 4 + (m 3 : ℤ) * 6 + (m 4 : ℤ) * 6 := by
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

private lemma quadCoord_b2_mul_of_mem_four (K : Type*) [Field K]
    {u v : QuadrupleAlgebra K} (hu : u ∈ quadrupleGrading K 4) (hv : v ∈ quadrupleGrading K 4) :
    quadCoord K (Finsupp.single 2 2) ∅ (u * v) =
      quadCoord K (Finsupp.single 2 1) ∅ u * quadCoord K (Finsupp.single 2 1) ∅ v := by
  have hle2 : quadrupleGrading K 4 ≤ LinearMap.ker
      (quadCoord K (Finsupp.single 2 2) ∅ ∘ₗ LinearMap.mulLeft K u -
        (quadCoord K (Finsupp.single 2 1) ∅ u) • quadCoord K (Finsupp.single 2 1) ∅) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p₂ P₂ hP₂ e₂ he₂
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
    have hle1 : quadrupleGrading K 4 ≤ LinearMap.ker
        (quadCoord K (Finsupp.single 2 2) ∅ ∘ₗ
          LinearMap.mulRight K (P₂ ᵍ⊗ₜ[K] e₂) -
          (quadCoord K (Finsupp.single 2 1) ∅ (P₂ ᵍ⊗ₜ[K] e₂)) •
            quadCoord K (Finsupp.single 2 1) ∅) := by
      refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
      intro p₁ P₁ hP₁ e₁ he₁
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
      by_cases he1_0 : e₁ = 0
      · simp [he1_0, TauCeti.gradedTensor_tmul_zero]
      by_cases he2_0 : e₂ = 0
      · simp [he2_0, TauCeti.gradedTensor_tmul_zero]
      rw [quad_tmul_mul_tmul P₁ he₁ hP₂ e₂,
        quadCoord_tmul, quadCoord_tmul, quadCoord_tmul, MvPolynomial.coeff_mul]
      have hsum_single :
          (∑ ab ∈ Finset.antidiagonal (Finsupp.single (2 : Fin 5) 2),
            P₁.coeff ab.1 * P₂.coeff ab.2) =
          P₂.coeff (Finsupp.single (2 : Fin 5) 1) * P₁.coeff (Finsupp.single (2 : Fin 5) 1) := by
        rw [Finset.sum_eq_single (Finsupp.single (2 : Fin 5) 1, Finsupp.single (2 : Fin 5) 1)]
        · ring
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          have hsum2 : ab.1 2 + ab.2 2 = 2 := by
            have h2 := congrFun (congrArg DFunLike.coe hab) 2
            simpa [Finsupp.single_apply] using h2
          have hsum_ne (j : Fin 5) (hj : j ≠ 2) : ab.1 j + ab.2 j = 0 := by
            have h := congrFun (congrArg DFunLike.coe hab) j
            simpa [Finsupp.single_apply, hj] using h
          by_cases hs1 : ab.1 ∈ P₁.support
          · have hw1 :=
              (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p₁ P₁).mp hP₁
                (MvPolynomial.mem_support_iff.mp hs1)
            have hp1_le : p₁ ≤ 4 := by
              by_contra hgt
              have hq0 : 4 - p₁ ≠ 0 := by omega
              have hq3 : 4 - p₁ ≠ 3 := by omega
              have hq7 : 4 - p₁ ≠ 7 := by omega
              have hq10 : 4 - p₁ ≠ 10 := by omega
              have he0 : e₁ = 0 := by
                have hbot : extTwoGrading K (4 - p₁) = ⊥ := by
                  rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
                exact (Submodule.mem_bot K).mp (hbot ▸ he₁)
              exact absurd he0 he1_0
            by_cases hs2 : ab.2 ∈ P₂.support
            · have hw2 :=
                (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p₂ P₂).mp hP₂
                  (MvPolynomial.mem_support_iff.mp hs2)
              have hp2_le : p₂ ≤ 4 := by
                by_contra hgt
                have hq0 : 4 - p₂ ≠ 0 := by omega
                have hq3 : 4 - p₂ ≠ 3 := by omega
                have hq7 : 4 - p₂ ≠ 7 := by omega
                have hq10 : 4 - p₂ ≠ 10 := by omega
                have he0 : e₂ = 0 := by
                  have hbot : extTwoGrading K (4 - p₂) = ⊥ := by
                    rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
                  exact (Submodule.mem_bot K).mp (hbot ▸ he₂)
                exact absurd he0 he2_0
              rw [quadPolyWeight_eq] at hw1 hw2
              have h1_eq1 : ab.1 2 = 1 := by omega
              have h2_eq1 : ab.2 2 = 1 := by omega
              have h0 := hsum_ne 0 (by decide)
              have h1 := hsum_ne 1 (by decide)
              have h3 := hsum_ne 3 (by decide)
              have h4 := hsum_ne 4 (by decide)
              exfalso
              apply hne
              ext i
              · fin_cases i <;> simp [h1_eq1] <;> omega
              · fin_cases i <;> simp [h2_eq1] <;> omega
            · simp [Finsupp.notMem_support_iff.mp hs2]
          · simp [Finsupp.notMem_support_iff.mp hs1]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (Finsupp.single_add (2 : Fin 5) 1 1).symm) hnot
      rw [hsum_single]
      by_cases hp1_4 : p₁ = 4
      · subst hp1_4
        by_cases hp2_4 : p₂ = 4
        · have he1' : e₁ ∈ Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
            have hsp : extTwoGrading K (4 - (4 : ℤ)) =
                Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
              simpa using extTwoGrading_zero K
            rwa [hsp] at he₁
          have he2' : e₂ ∈ Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
            have hsp : extTwoGrading K (4 - p₂) =
                Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
              rw [hp2_4]; simpa using extTwoGrading_zero K
            rwa [hsp] at he₂
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp he1'
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp he2'
          rw [smul_mul_smul_comm, mul_one, ← stdExteriorBasis_empty K 2]
          simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_same, mul_one]
          ring
        · by_cases hP2_0 : P₂ = 0
          · subst hP2_0; simp
          · exfalso
            have hp2_ne : p₂ ≠ 4 := hp2_4
            have hq0 : 4 - p₂ ≠ 0 := by omega
            have hq3 : 4 - p₂ ≠ 3 := by
              intro h3
              have hp2_eq1 : p₂ = 1 := by omega
              rw [hp2_eq1] at hP₂
              exact hP2_0 (quadPoly_eq_zero_of_odd (by decide : Odd (1 : ℤ)) hP₂)
            have hq7 : 4 - p₂ ≠ 7 := by
              intro h7; have : p₂ < 0 := by omega
              exact hP2_0 (quadPoly_eq_zero_of_lt_zero this hP₂)
            have hq10 : 4 - p₂ ≠ 10 := by
              intro h10; have : p₂ < 0 := by omega
              exact hP2_0 (quadPoly_eq_zero_of_lt_zero this hP₂)
            have he0 : e₂ = 0 := by
              have hbot : extTwoGrading K (4 - p₂) = ⊥ := by
                rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
              exact (Submodule.mem_bot K).mp (hbot ▸ he₂)
            exact absurd he0 he2_0
      · by_cases hP1_0 : P₁ = 0
        · subst hP1_0; simp
        · exfalso
          have hp1_ne : p₁ ≠ 4 := hp1_4
          have hq0 : 4 - p₁ ≠ 0 := by omega
          have hq3 : 4 - p₁ ≠ 3 := by
            intro h3
            have hp1_eq1 : p₁ = 1 := by omega
            rw [hp1_eq1] at hP₁
            exact hP1_0 (quadPoly_eq_zero_of_odd (by decide : Odd (1 : ℤ)) hP₁)
          have hq7 : 4 - p₁ ≠ 7 := by
            intro h7; have : p₁ < 0 := by omega
            exact hP1_0 (quadPoly_eq_zero_of_lt_zero this hP₁)
          have hq10 : 4 - p₁ ≠ 10 := by
            intro h10; have : p₁ < 0 := by omega
            exact hP1_0 (quadPoly_eq_zero_of_lt_zero this hP₁)
          have he0 : e₁ = 0 := by
            have hbot : extTwoGrading K (4 - p₁) = ⊥ := by
              rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
            exact (Submodule.mem_bot K).mp (hbot ▸ he₁)
          exact absurd he0 he1_0
    have h1 := LinearMap.mem_ker.mp (hle1 hu)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at h1
    rw [mul_comm] at h1
    exact h1
  have h2 := LinearMap.mem_ker.mp (hle2 hv)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at h2
  exact h2

private lemma quadCoord_mul_quadY_of_mem_four (K : Type*) [Field K] (j : Fin 5)
    {w : QuadrupleAlgebra K} (hw : w ∈ quadrupleGrading K 4) :
    quadCoord K (Finsupp.single j 1) {0} (w * quadY K) =
      quadCoord K (Finsupp.single j 1) ∅ w := by
  have hle : quadrupleGrading K 4 ≤ LinearMap.ker
      (quadCoord K (Finsupp.single j 1) {0} ∘ₗ LinearMap.mulRight K (quadY K) -
        quadCoord K (Finsupp.single j 1) ∅) := by
    refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
    intro p P hP e he
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, sub_eq_zero, quadY_def]
    rw [quad_tmul_mul_tmul P he (MvPolynomial.isWeightedHomogeneous_one K quadPolyWeights)
        (extGen K 2 0),
      mul_one, quadCoord_tmul, quadCoord_tmul]
    by_cases hp4 : p = 4
    · subst hp4
      have he0 : e ∈ Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
        have hsp : extTwoGrading K (4 - (4 : ℤ)) =
            Submodule.span K {(1 : ExteriorAlgebra K (Fin 2 → K))} := by
          simpa using extTwoGrading_zero K
        rwa [hsp] at he
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he0
      have he_empty : c • (1 : ExteriorAlgebra K (Fin 2 → K)) = c • stdExteriorBasis K 2 ∅ := by
        rw [stdExteriorBasis_empty]
      have he1 : (c • (1 : ExteriorAlgebra K (Fin 2 → K))) * extGen K 2 0 =
          c • stdExteriorBasis K 2 {0} := by
        rw [smul_mul_assoc, one_mul, stdExteriorBasis_singleton]
      rw [he1, he_empty, map_smul, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_same]
    · by_cases hP0 : P = 0
      · subst hP0; simp
      · have hq0 : 4 - p ≠ 0 := by omega
        have hq3 : 4 - p ≠ 3 := by
          intro h3; have hp1 : p = (1 : ℤ) := by omega
          exact hP0 (quadPoly_eq_zero_of_odd (by decide : Odd (1 : ℤ)) (hp1 ▸ hP))
        have hq7 : 4 - p ≠ 7 := by
          intro h7; have : p < 0 := by omega
          exact hP0 (quadPoly_eq_zero_of_lt_zero this hP)
        have hq10 : 4 - p ≠ 10 := by
          intro h10; have : p < 0 := by omega
          exact hP0 (quadPoly_eq_zero_of_lt_zero this hP)
        have he0 : e = 0 := by
          have hbot : extTwoGrading K (4 - p) = ⊥ := by
            rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
          exact (Submodule.mem_bot K).mp (hbot ▸ he)
        rw [he0, zero_mul, map_zero, map_zero, mul_zero]
  exact sub_eq_zero.mp (hle hw)

/-- **Non-triviality when `θ` is not a square (Section 3.2 & Theorem 1.1(3))**: over any field `K`
with `(2 : K) ≠ 0`, if `¬ IsSquare θ` (in particular over `ℝ` with `θ = -1`), then the quadruple
Massey product `⟨[x], [y], [y], [x]⟩` is non-trivial. -/
theorem quadrupleExample_not_masseyTrivial_of_not_isSquare (K : Type*) [Field K] (θ : K)
    (h2 : (2 : K) ≠ 0) (hθ : ¬ IsSquare θ) :
    ¬ (isDGAlgebra_quadruple K θ).IsMasseyTrivial (by omega : 2 ≤ 4)
        quadDegVec (quadClassVec K θ) := by
  classical
  rw [TauCeti.IsDGAlgebra.isMasseyTrivial_iff]
  rintro ⟨a, hS, z, hz⟩
  have hdiag (i : Fin 4) (p : ℤ) (x₀ : QuadrupleAlgebra K)
      (hp : p = quadDegVec i) (hx₀ : x₀ = quadParamSystem K 0 0 i i)
      (hd_van : ∀ s ∈ quadrupleGrading K (p - 1), quadDiff K θ s = 0) :
      a i i = x₀ := by
    have hcl : Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
        ⟨a i i, hS.diag_mem_cycles i⟩ =
      Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
        ⟨x₀, hx₀ ▸ (quadParamSystem_isDefining K θ 0 0).diag_mem_cycles i⟩ := by
      have hx₀_eq : (⟨x₀, hx₀ ▸ (quadParamSystem_isDefining K θ 0 0).diag_mem_cycles i⟩ :
          (isDGAlgebra_quadruple K θ).cycles) =
          ⟨quadParamSystem K 0 0 i i, (quadParamSystem_isDefining K θ 0 0).diag_mem_cycles i⟩ :=
        Subtype.ext hx₀
      rw [hS.diag_class i, hx₀_eq, (quadParamSystem_isDefining K θ 0 0).diag_class i]
    rw [Ideal.Quotient.eq] at hcl
    have hcl' : ⟨a i i, hS.diag_mem_cycles i⟩ -
        ⟨x₀, hx₀ ▸ (quadParamSystem_isDefining K θ 0 0).diag_mem_cycles i⟩ ∈
        (isDGAlgebra_quadruple K θ).boundaries :=
      TwoSidedIdeal.mem_asIdeal.mp hcl
    rw [(isDGAlgebra_quadruple K θ).mem_boundaries] at hcl'
    obtain ⟨β, hβ⟩ := hcl'
    have hβ' : quadDiff K θ β = a i i - x₀ := hβ
    have hmem_p : a i i - x₀ ∈ quadrupleGrading K p := by
      have ha_m := hS.mem_grading (i := i) (j := i) le_rfl (by omega)
      have hx_m : x₀ ∈ quadrupleGrading K p := by
        rw [hx₀]
        have hx_m' := (quadParamSystem_isDefining K θ 0 0).mem_grading (i := i) (j := i) le_rfl
          (by omega)
        rwa [TauCeti.IsDGAlgebra.masseyDegree_self, ← hp] at hx_m'
      rw [TauCeti.IsDGAlgebra.masseyDegree_self, ← hp] at ha_m
      exact sub_mem ha_m hx_m
    have hproj : GradedRing.proj (quadrupleGrading K) p (quadDiff K θ β) =
        quadDiff K θ (GradedRing.proj (quadrupleGrading K) (p - 1) β) := by
      have hcomm := proj_quadDiff_succ θ (p - 1) β
      have hp1 : p - 1 + 1 = p := by omega
      rwa [hp1] at hcomm
    have hsub0 : a i i - x₀ = 0 := by
      calc
        a i i - x₀ = GradedRing.proj (quadrupleGrading K) p (a i i - x₀) := by
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same (quadrupleGrading K) hmem_p]
        _ = GradedRing.proj (quadrupleGrading K) p (quadDiff K θ β) := by rw [← hβ']
        _ = quadDiff K θ (GradedRing.proj (quadrupleGrading K) (p - 1) β) := hproj
        _ = 0 := hd_van _ (DirectSum.decompose (quadrupleGrading K) β (p - 1)).2
    exact sub_eq_zero.mp hsub0
  have ha00 : a 0 0 = quadX K :=
    hdiag 0 2 (quadX K) rfl rfl (fun s hs ↦ by
      rw [show (2 : ℤ) - 1 = 1 by decide, quadrupleGrading_one_eq_bot, Submodule.mem_bot] at hs
      rw [hs, map_zero])
  have ha11 : a 1 1 = quadY K :=
    hdiag 1 3 (quadY K) rfl rfl (fun s hs ↦ by
      rw [show (3 : ℤ) - 1 = 2 by decide] at hs
      exact quadDiff_eq_zero_of_mem_two θ hs)
  have ha22 : a 2 2 = quadY K :=
    hdiag 2 3 (quadY K) rfl rfl (fun s hs ↦ by
      rw [show (3 : ℤ) - 1 = 2 by decide] at hs
      exact quadDiff_eq_zero_of_mem_two θ hs)
  have ha33 : a 3 3 = quadX K :=
    hdiag 3 2 (quadX K) rfl rfl (fun s hs ↦ by
      rw [show (2 : ℤ) - 1 = 1 by decide, quadrupleGrading_one_eq_bot, Submodule.mem_bot] at hs
      rw [hs, map_zero])
  have hyx : quadY K * quadX K = quadX K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadX_mem K)
    have hpow : Int.negOnePow 6 = 1 := by decide
    simpa [hpow] using hc
  have ha01_mem : a 0 1 ∈ quadrupleGrading K 4 := by
    have := hS.mem_grading (i := 0) (j := 1) (by decide) (by decide)
    have h1 : Finset.Icc (0 : Fin 4) 1 = {0, 1} := by decide
    simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this
  have ha23_mem : a 2 3 ∈ quadrupleGrading K 4 := by
    have := hS.mem_grading (i := 2) (j := 3) (by decide) (by decide)
    have h1 : Finset.Icc (2 : Fin 4) 3 = {2, 3} := by decide
    simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this
  have ha02_mem : a 0 2 ∈ quadrupleGrading K 6 := by
    have := hS.mem_grading (i := 0) (j := 2) (by decide) (by decide)
    have h1 : Finset.Icc (0 : Fin 4) 2 = {0, 1, 2} := by decide
    simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this
  have ha13_mem : a 1 3 ∈ quadrupleGrading K 6 := by
    have := hS.mem_grading (i := 1) (j := 3) (by decide) (by decide)
    have h1 : Finset.Icc (1 : Fin 4) 3 = {1, 2, 3} := by decide
    simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this
  have hda01 : quadDiff K θ (a 0 1) = quadX K * quadY K := by
    have hd := hS.d_val (i := 0) (j := 1) (by decide) (by decide)
    have hIco : Finset.Ico (0 : Fin 4) 1 = {0} := by decide
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 0 0 = 2 := by
      simp [quadDegVec_def]
    have hmin : (⟨min ((0 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 1 := rfl
    simp only [hIco, Finset.sum_singleton, hdeg,
      Int.negOnePow_even _ (by decide : Even (2 : ℤ)), Units.val_one, Int.cast_one,
      one_smul, hmin, ha00, ha11] at hd
    exact hd
  have hda23 : quadDiff K θ (a 2 3) = -(quadX K * quadY K) := by
    have hd := hS.d_val (i := 2) (j := 3) (by decide) (by decide)
    have hIco : Finset.Ico (2 : Fin 4) 3 = {2} := by decide
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 2 2 = 3 := by
      simp [quadDegVec_def]
    have hmin : (⟨min ((2 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 3 := rfl
    simp only [hIco, Finset.sum_singleton, hdeg,
      Int.negOnePow_odd _ (by decide : Odd (3 : ℤ)), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul, hmin, ha22, ha33, hyx] at hd
    exact hd
  have ha01_a : quadCoord K (Finsupp.single 1 1) ∅ (a 0 1) = 1 := by
    rw [coord_a_eq_coord_xy_quadDiff θ ha01_mem, hda01, quadX_def, quadY_def,
      poly_tmul_one_mul_one_tmul_ext, quadCoord_tmul, MvPolynomial.coeff_X,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      ← stdExteriorBasis_singleton K 2 0, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have ha23_a : quadCoord K (Finsupp.single 1 1) ∅ (a 2 3) = -1 := by
    rw [coord_a_eq_coord_xy_quadDiff θ ha23_mem, hda23, quadX_def, quadY_def,
      poly_tmul_one_mul_one_tmul_ext, map_neg, quadCoord_tmul, MvPolynomial.coeff_X,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_mul, ← stdExteriorBasis_singleton K 2 0, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  let k₁ : K := quadCoord K (Finsupp.single 2 1) ∅ (a 0 1)
  let k₃ : K := quadCoord K (Finsupp.single 2 1) ∅ (a 2 3)
  have hda02 : quadDiff K θ (a 0 2) = quadX K * a 1 2 + a 0 1 * quadY K := by
    have hd := hS.d_val (i := 0) (j := 2) (by decide) (by decide)
    have hIco : Finset.Ico (0 : Fin 4) 2 = {0, 1} := by decide
    have hd0 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 0 0 = 2 := by
      simp [quadDegVec_def]
    have hd1 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 0 1 = 4 := by
      have h1 : Finset.Icc (0 : Fin 4) 1 = {0, 1} := by decide
      simp [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1]
    have hmin1 : (⟨min ((0 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 1 := rfl
    have hmin2 : (⟨min ((1 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 2 := rfl
    simp only [hIco, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), hd0, hd1,
      Int.negOnePow_even _ (by decide : Even (2 : ℤ)),
      Int.negOnePow_even _ (by decide : Even (4 : ℤ)),
      Units.val_one, Int.cast_one, one_smul, hmin1, hmin2, ha00, ha22] at hd
    exact hd
  have hda13 : quadDiff K θ (a 1 3) = -(quadY K * a 2 3) - a 1 2 * quadX K := by
    have hd := hS.d_val (i := 1) (j := 3) (by decide) (by decide)
    have hIco : Finset.Ico (1 : Fin 4) 3 = {1, 2} := by decide
    have hd1 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 1 1 = 3 := by
      simp [quadDegVec_def]
    have hd2 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 1 2 = 5 := by
      have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
      simp [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1]
    have hmin1 : (⟨min ((1 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 2 := rfl
    have hmin2 : (⟨min ((2 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 3 := rfl
    simp only [hIco, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hd1, hd2,
      Int.negOnePow_odd _ (by decide : Odd (3 : ℤ)),
      Int.negOnePow_odd _ (by decide : Odd (5 : ℤ)),
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, hmin1, hmin2, ha11, ha33] at hd
    rw [hd]; abel
  -- Compare `quadDiff K θ z` against `quadDiff K θ (quadW K)`
  obtain ⟨lam, hlam⟩ := exists_smul_quadDiff_quadW_of_mem_seven θ
    (DirectSum.decompose (quadrupleGrading K) z 7).2
  have hz7 : quadDiff K θ z = lam • quadDiff K θ (quadW K) := by
    have hmem8 : (isDGAlgebra_quadruple K θ).masseyCocycle (by omega : 2 ≤ 4) quadDegVec a ∈
        quadrupleGrading K 8 := by
      have := hS.cocycle_mem_grading
      have h1 : Finset.Icc (0 : Fin 4) 3 = {0, 1, 2, 3} := by decide
      simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this
    have hcomm := proj_quadDiff_succ θ 7 z
    have h71 : (7 : ℤ) + 1 = 8 := by omega
    rw [h71] at hcomm
    have hproj8 : GradedRing.proj (quadrupleGrading K) 8 (quadDiff K θ z) = quadDiff K θ z := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same (quadrupleGrading K) (hz ▸ hmem8)]
    rw [← hproj8, hcomm, GradedRing.proj_apply, ← hlam]
  have hcoc_eq : (isDGAlgebra_quadruple K θ).masseyCocycle (by omega : 2 ≤ 4) quadDegVec a =
      lam • ((2 : K) • (quadX K * quadU K) - quadA K ^ 2 + θ • quadB K ^ 2) := by
    rw [← hz, hz7, quadDiff_quadW K θ]
  -- Extract coordinates along `x u`, `x v`, and `b^2` in `hcoc_eq`
  have ha02_u : quadCoord K (Finsupp.single 3 1) ∅ (a 0 2) = 1 := by
    rw [(coord_uv_eq_coord_quadDiff θ ha02_mem).1, hda02, map_add]
    have h1 : quadCoord K (Finsupp.single 1 1) {0} (quadX K * a 1 2) = 0 := by
      have ha12_m := hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
      have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
      simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] at ha12_m
      have hle : quadrupleGrading K 5 ≤ LinearMap.ker
          (quadCoord K (Finsupp.single 1 1) {0} ∘ₗ LinearMap.mulLeft K (quadX K)) := by
        refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
        intro p P hP e he
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, quadX_def]
        rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul, quadCoord_tmul,
          MvPolynomial.coeff_X_mul']
        simp
      exact hle ha12_m
    rw [h1, quadCoord_mul_quadY_of_mem_four K 1 ha01_mem, zero_add, ha01_a]
  have hcoc_expand : (isDGAlgebra_quadruple K θ).masseyCocycle (by omega : 2 ≤ 4) quadDegVec a =
      quadX K * a 1 3 + a 0 1 * a 2 3 + a 0 2 * quadX K := by
    have hd0 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 0 0 = 2 := by
      simp [quadDegVec_def]
    have hd1 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 0 1 = 4 := by
      have h1 : Finset.Icc (0 : Fin 4) 1 = {0, 1} := by decide
      simp [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1]
    have hd2 : TauCeti.IsDGAlgebra.masseyDegree quadDegVec 0 2 = 6 := by
      have h1 : Finset.Icc (0 : Fin 4) 2 = {0, 1, 2} := by decide
      simp [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1]
    have hIco : Finset.Ico (⟨0, by omega⟩ : Fin 4) ⟨4 - 1, by omega⟩ = {0, 1, 2} := by decide
    rw [TauCeti.IsDGAlgebra.masseyCocycle_def, hIco,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hm0 : (⟨min ((0 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 1 := rfl
    have hm1 : (⟨min ((1 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 2 := rfl
    have hm2 : (⟨min ((2 : Fin 4).val + 1) (4 - 1), by omega⟩ : Fin 4) = 3 := rfl
    have hz0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    have h3 : (⟨4 - 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [hz0, h3, hm0, hm1, hm2, hd0, hd1, hd2,
      Int.negOnePow_even _ (by decide : Even (2 : ℤ)),
      Int.negOnePow_even _ (by decide : Even (4 : ℤ)),
      Int.negOnePow_even _ (by decide : Even (6 : ℤ)),
      Units.val_one, Int.cast_one, one_smul, ha00, ha33, add_assoc]
  -- Derive `2 = 2 * lam` (so `lam = 1`), `k₁ - k₃ = 0`, and `k₁ * k₃ = θ`
  have hlam_eq : lam = 1 := by
    have hrhs : quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅
        (lam • ((2 : K) • (quadX K * quadU K) - quadA K ^ 2 + θ • quadB K ^ 2)) =
        lam * 2 := by
      have hmul (P Q : MvPolynomial (Fin 5) K) :
          (P ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) *
            (Q ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) =
            ((P * Q) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) :=
        ((GradedTensorProduct.includeLeftRingHom (quadPolyGrading K) (extTwoGrading K)).map_mul
          P Q).symm
      simp only [quadX_def, quadU_def, quadA_def, quadB_def, sq, hmul, map_smul, map_add,
        map_sub, quadCoord_tmul, smul_eq_mul]
      simp only [← stdExteriorBasis_empty K 2, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
        MvPolynomial.coeff_X_mul']
      simp
    -- Evaluate `quadCoord K (single 0 1 + single 3 1) ∅` on the LHS `masseyCocycle`
    have hlhs : quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅
        ((isDGAlgebra_quadruple K θ).masseyCocycle (by omega : 2 ≤ 4) quadDegVec a) = 2 := by
      rw [hcoc_expand, map_add, map_add]
      have hx_mul_left (w : QuadrupleAlgebra K) (hw : w ∈ quadrupleGrading K 6) :
          quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅ (quadX K * w) =
            quadCoord K (Finsupp.single 3 1) ∅ w := by
        have hle : quadrupleGrading K 6 ≤ LinearMap.ker
            (quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅ ∘ₗ
              LinearMap.mulLeft K (quadX K) - quadCoord K (Finsupp.single 3 1) ∅) := by
          refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
          intro p P hP e he
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.mulLeft_apply, sub_eq_zero, quadX_def]
          rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul, quadCoord_tmul,
            quadCoord_tmul, MvPolynomial.coeff_X_mul',
            ite_eq_left (by simp)]
          have hsub : Finsupp.single (0 : Fin 5) 1 + Finsupp.single 3 1 - Finsupp.single 0 1 =
              Finsupp.single 3 1 := by simp
          rw [hsub]
        exact sub_eq_zero.mp (hle hw)
      have hx_mul_right (w : QuadrupleAlgebra K) (hw : w ∈ quadrupleGrading K 6) :
          quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅ (w * quadX K) =
            quadCoord K (Finsupp.single 3 1) ∅ w := by
        have hc := TauCeti.IsGradedCommutative.mul_comm_koszul hw (quadX_mem K)
        have hpow : Int.negOnePow (6 * 2) = 1 := by decide
        rw [hpow, one_smul] at hc
        rw [hc]
        exact hx_mul_left w hw
      have hmid : quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅ (a 0 1 * a 2 3) = 0 := by
        have hle2 : quadrupleGrading K 4 ≤ LinearMap.ker
            (quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅ ∘ₗ
              LinearMap.mulLeft K (a 0 1)) := by
          refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
          intro p₂ P₂ hP₂ e₂ he₂
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
          have hle1 : quadrupleGrading K 4 ≤ LinearMap.ker
              (quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅ ∘ₗ
                LinearMap.mulRight K (P₂ ᵍ⊗ₜ[K] e₂)) := by
            refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
            intro p₁ P₁ hP₁ e₁ he₁
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply]
            by_cases he1_0 : e₁ = 0
            · simp [he1_0, TauCeti.gradedTensor_tmul_zero]
            by_cases he2_0 : e₂ = 0
            · simp [he2_0, TauCeti.gradedTensor_tmul_zero]
            rw [quad_tmul_mul_tmul P₁ he₁ hP₂ e₂, quadCoord_tmul, MvPolynomial.coeff_mul,
              Finset.sum_eq_zero, zero_mul]
            intro ab hab
            rw [Finset.mem_antidiagonal] at hab
            have hsum3 : ab.1 3 + ab.2 3 = 1 := by
              have h3 := congrFun (congrArg DFunLike.coe hab) 3
              simpa [Finsupp.single_apply] using h3
            by_cases h1_3 : ab.1 3 ≠ 0
            · by_cases hs1 : ab.1 ∈ P₁.support
              · have hw :=
                  (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p₁ P₁).mp hP₁
                    (MvPolynomial.mem_support_iff.mp hs1)
                have hp1_le : p₁ ≤ 4 := by
                  by_contra hgt
                  have hq0 : 4 - p₁ ≠ 0 := by omega
                  have hq3 : 4 - p₁ ≠ 3 := by omega
                  have hq7 : 4 - p₁ ≠ 7 := by omega
                  have hq10 : 4 - p₁ ≠ 10 := by omega
                  have he0 : e₁ = 0 := by
                    have hbot : extTwoGrading K (4 - p₁) = ⊥ := by
                      rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
                    exact (Submodule.mem_bot K).mp (hbot ▸ he₁)
                  exact absurd he0 he1_0
                rw [quadPolyWeight_eq] at hw
                omega
              · simp [Finsupp.notMem_support_iff.mp hs1]
            · have h2_3 : ab.2 3 ≠ 0 := by omega
              by_cases hs2 : ab.2 ∈ P₂.support
              · have hw :=
                  (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p₂ P₂).mp hP₂
                    (MvPolynomial.mem_support_iff.mp hs2)
                have hp2_le : p₂ ≤ 4 := by
                  by_contra hgt
                  have hq0 : 4 - p₂ ≠ 0 := by omega
                  have hq3 : 4 - p₂ ≠ 3 := by omega
                  have hq7 : 4 - p₂ ≠ 7 := by omega
                  have hq10 : 4 - p₂ ≠ 10 := by omega
                  have he0 : e₂ = 0 := by
                    have hbot : extTwoGrading K (4 - p₂) = ⊥ := by
                      rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
                    exact (Submodule.mem_bot K).mp (hbot ▸ he₂)
                  exact absurd he0 he2_0
                rw [quadPolyWeight_eq] at hw
                omega
              · simp [Finsupp.notMem_support_iff.mp hs2]
          exact hle1 ha01_mem
        exact hle2 ha23_mem
      -- Similarly `a 1 3` has `quadU`-coefficient `1`
      have ha13_u : quadCoord K (Finsupp.single 3 1) ∅ (a 1 3) = 1 := by
        rw [(coord_uv_eq_coord_quadDiff θ ha13_mem).1, hda13, map_sub, map_neg]
        have h1 : quadCoord K (Finsupp.single 1 1) {0} (a 1 2 * quadX K) = 0 := by
          have hc := TauCeti.IsGradedCommutative.mul_comm_koszul
            (by have := hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
                have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
                simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this)
            (quadX_mem K)
          have hpow : Int.negOnePow (5 * 2) = 1 := by decide
          rw [hpow, one_smul] at hc
          rw [hc]
          have ha12_m := hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
          have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
          simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] at ha12_m
          have hle : quadrupleGrading K 5 ≤ LinearMap.ker
              (quadCoord K (Finsupp.single 1 1) {0} ∘ₗ LinearMap.mulLeft K (quadX K)) := by
            refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
            intro p P hP e he
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, quadX_def]
            rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul, quadCoord_tmul,
              MvPolynomial.coeff_X_mul']
            simp
          exact hle ha12_m
        have h2 : quadCoord K (Finsupp.single 1 1) {0} (quadY K * a 2 3) =
            quadCoord K (Finsupp.single 1 1) ∅ (a 2 3) := by
          have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) ha23_mem
          have hpow : Int.negOnePow (3 * 4) = 1 := by decide
          rw [hpow, one_smul] at hc
          rw [hc]
          exact quadCoord_mul_quadY_of_mem_four K 1 ha23_mem
        rw [h1, h2, ha23_a]; ring
      rw [hx_mul_left _ ha13_mem, hmid, hx_mul_right _ ha02_mem, ha13_u, ha02_u]
      norm_num
    have h2eq : (2 : K) = lam * 2 := by
      have := congrArg (quadCoord K (Finsupp.single 0 1 + Finsupp.single 3 1) ∅) hcoc_eq
      rwa [hlhs, hrhs] at this
    exact mul_right_cancel₀ h2 (by linear_combination -h2eq)
  -- Next compare `x v` and `b^2` coordinates using `lam = 1`
  subst hlam_eq
  rw [one_smul] at hcoc_eq
  have hmul_poly (P Q : MvPolynomial (Fin 5) K) :
      (P ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) *
        (Q ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) =
        ((P * Q) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) :=
    ((GradedTensorProduct.includeLeftRingHom (quadPolyGrading K) (extTwoGrading K)).map_mul
      P Q).symm
  have hx_mul_v_left (w : QuadrupleAlgebra K) (hw : w ∈ quadrupleGrading K 6) :
      quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅ (quadX K * w) =
        quadCoord K (Finsupp.single 4 1) ∅ w := by
    have hle : quadrupleGrading K 6 ≤ LinearMap.ker
        (quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅ ∘ₗ
          LinearMap.mulLeft K (quadX K) - quadCoord K (Finsupp.single 4 1) ∅) := by
      refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
      intro p P hP e he
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, sub_eq_zero, quadX_def]
      rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul, quadCoord_tmul,
        quadCoord_tmul, MvPolynomial.coeff_X_mul',
        ite_eq_left (by simp)]
      have hsub : Finsupp.single (0 : Fin 5) 1 + Finsupp.single 4 1 - Finsupp.single 0 1 =
          Finsupp.single 4 1 := by simp
      rw [hsub]
    exact sub_eq_zero.mp (hle hw)
  have hx_mul_v_right (w : QuadrupleAlgebra K) (hw : w ∈ quadrupleGrading K 6) :
      quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅ (w * quadX K) =
        quadCoord K (Finsupp.single 4 1) ∅ w := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul hw (quadX_mem K)
    have hpow : Int.negOnePow (6 * 2) = 1 := by decide
    rw [hpow, one_smul] at hc
    rw [hc]
    exact hx_mul_v_left w hw
  have ha02_v : quadCoord K (Finsupp.single 4 1) ∅ (a 0 2) = k₁ := by
    rw [(coord_uv_eq_coord_quadDiff θ ha02_mem).2, hda02, map_add]
    have h1 : quadCoord K (Finsupp.single 2 1) {0} (quadX K * a 1 2) = 0 := by
      have ha12_m := hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
      have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
      simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] at ha12_m
      have hle : quadrupleGrading K 5 ≤ LinearMap.ker
          (quadCoord K (Finsupp.single 2 1) {0} ∘ₗ LinearMap.mulLeft K (quadX K)) := by
        refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
        intro p P hP e he
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, quadX_def]
        rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul, quadCoord_tmul,
          MvPolynomial.coeff_X_mul']
        simp
      exact hle ha12_m
    rw [h1, quadCoord_mul_quadY_of_mem_four K 2 ha01_mem, zero_add]
  have ha13_v : quadCoord K (Finsupp.single 4 1) ∅ (a 1 3) = -k₃ := by
    rw [(coord_uv_eq_coord_quadDiff θ ha13_mem).2, hda13, map_sub, map_neg]
    have h1 : quadCoord K (Finsupp.single 2 1) {0} (a 1 2 * quadX K) = 0 := by
      have hc := TauCeti.IsGradedCommutative.mul_comm_koszul
        (by have := hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
            have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
            simpa [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] using this)
        (quadX_mem K)
      have hpow : Int.negOnePow (5 * 2) = 1 := by decide
      rw [hpow, one_smul] at hc
      rw [hc]
      have ha12_m := hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
      have h1 : Finset.Icc (1 : Fin 4) 2 = {1, 2} := by decide
      simp only [TauCeti.IsDGAlgebra.masseyDegree_def, quadDegVec_def, h1] at ha12_m
      have hle : quadrupleGrading K 5 ≤ LinearMap.ker
          (quadCoord K (Finsupp.single 2 1) {0} ∘ₗ LinearMap.mulLeft K (quadX K)) := by
        refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
        intro p P hP e he
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, quadX_def]
        rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul, quadCoord_tmul,
          MvPolynomial.coeff_X_mul']
        simp
      exact hle ha12_m
    have h2 : quadCoord K (Finsupp.single 2 1) {0} (quadY K * a 2 3) = k₃ := by
      have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) ha23_mem
      have hpow : Int.negOnePow (3 * 4) = 1 := by decide
      rw [hpow, one_smul] at hc
      rw [hc]
      exact quadCoord_mul_quadY_of_mem_four K 2 ha23_mem
    rw [h1, h2]; ring
  have hk13 : k₁ = k₃ := by
    have hmid_xv : quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅ (a 0 1 * a 2 3) = 0 := by
      have hle2 : quadrupleGrading K 4 ≤ LinearMap.ker
          (quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅ ∘ₗ
            LinearMap.mulLeft K (a 0 1)) := by
        refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
        intro p₂ P₂ hP₂ e₂ he₂
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
        have hle1 : quadrupleGrading K 4 ≤ LinearMap.ker
            (quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅ ∘ₗ
              LinearMap.mulRight K (P₂ ᵍ⊗ₜ[K] e₂)) := by
          refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
          intro p₁ P₁ hP₁ e₁ he₁
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply]
          by_cases he1_0 : e₁ = 0
          · simp [he1_0, TauCeti.gradedTensor_tmul_zero]
          by_cases he2_0 : e₂ = 0
          · simp [he2_0, TauCeti.gradedTensor_tmul_zero]
          rw [quad_tmul_mul_tmul P₁ he₁ hP₂ e₂, quadCoord_tmul, MvPolynomial.coeff_mul,
            Finset.sum_eq_zero (fun ab hab ↦ ?_), zero_mul]
          rw [Finset.mem_antidiagonal] at hab
          have hsum4 : ab.1 4 + ab.2 4 = 1 := by
            have h4 := congrFun (congrArg DFunLike.coe hab) 4
            simpa [Finsupp.single_apply] using h4
          by_cases hs1 : ab.1 ∈ P₁.support
          · have hw :=
              (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p₁ P₁).mp hP₁
                (MvPolynomial.mem_support_iff.mp hs1)
            have hp1_le : p₁ ≤ 4 := by
              by_contra hgt
              have hq0 : 4 - p₁ ≠ 0 := by omega
              have hq3 : 4 - p₁ ≠ 3 := by omega
              have hq7 : 4 - p₁ ≠ 7 := by omega
              have hq10 : 4 - p₁ ≠ 10 := by omega
              have he0 : e₁ = 0 := by
                have hbot : extTwoGrading K (4 - p₁) = ⊥ := by
                  rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
                exact (Submodule.mem_bot K).mp (hbot ▸ he₁)
              exact absurd he0 he1_0
            by_cases hs2 : ab.2 ∈ P₂.support
            · have hw2 :=
                (MvPolynomial.mem_weightedHomogeneousSubmodule K quadPolyWeights p₂ P₂).mp hP₂
                  (MvPolynomial.mem_support_iff.mp hs2)
              have hp2_le : p₂ ≤ 4 := by
                by_contra hgt
                have hq0 : 4 - p₂ ≠ 0 := by omega
                have hq3 : 4 - p₂ ≠ 3 := by omega
                have hq7 : 4 - p₂ ≠ 7 := by omega
                have hq10 : 4 - p₂ ≠ 10 := by omega
                have he0 : e₂ = 0 := by
                  have hbot : extTwoGrading K (4 - p₂) = ⊥ := by
                    rw [extTwoGrading_other K hq0 hq3 hq7 hq10]
                  exact (Submodule.mem_bot K).mp (hbot ▸ he₂)
                exact absurd he0 he2_0
              rw [quadPolyWeight_eq] at hw hw2
              omega
            · simp [Finsupp.notMem_support_iff.mp hs2]
          · simp [Finsupp.notMem_support_iff.mp hs1]
        exact hle1 ha01_mem
      exact hle2 ha23_mem
    have hlhs := congrArg (quadCoord K (Finsupp.single 0 1 + Finsupp.single 4 1) ∅) hcoc_eq
    rw [hcoc_expand, map_add, map_add,
      hx_mul_v_left _ ha13_mem, hmid_xv, hx_mul_v_right _ ha02_mem, ha13_v, ha02_v] at hlhs
    simp only [map_add, map_sub, map_smul, quadX_def, quadU_def, quadA_def, quadB_def,
      sq, hmul_poly, quadCoord_tmul, smul_eq_mul] at hlhs
    simp only [← stdExteriorBasis_empty K 2, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at hlhs
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
      MvPolynomial.coeff_X_mul'] at hlhs
    simp at hlhs
    linear_combination hlhs
  -- Finally extract `b^2` coordinate to get `k₁ * k₃ = θ`
  have hmul_b2 : k₁ * k₃ = θ := by
    have hx_b2_left (w : QuadrupleAlgebra K) (hw : w ∈ quadrupleGrading K 6) :
        quadCoord K (Finsupp.single 2 2) ∅ (quadX K * w) = 0 := by
      have hle : quadrupleGrading K 6 ≤ LinearMap.ker
          (quadCoord K (Finsupp.single 2 2) ∅ ∘ₗ LinearMap.mulLeft K (quadX K)) := by
        refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
        intro p P hP e he
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, quadX_def]
        rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul,
          quadCoord_tmul, MvPolynomial.coeff_X_mul']
        simp
      exact hle hw
    have hx_b2_right (w : QuadrupleAlgebra K) (hw : w ∈ quadrupleGrading K 6) :
        quadCoord K (Finsupp.single 2 2) ∅ (w * quadX K) = 0 := by
      have hc := TauCeti.IsGradedCommutative.mul_comm_koszul hw (quadX_mem K)
      have hpow : Int.negOnePow (6 * 2) = 1 := by decide
      rw [hpow, one_smul] at hc
      rw [hc]
      exact hx_b2_left w hw
    have hmid_b2 : quadCoord K (Finsupp.single 2 2) ∅ (a 0 1 * a 2 3) = k₁ * k₃ :=
      quadCoord_b2_mul_of_mem_four K ha01_mem ha23_mem
    have hlhs := congrArg (quadCoord K (Finsupp.single 2 2) ∅) hcoc_eq
    rw [hcoc_expand, map_add, map_add,
      hx_b2_left _ ha13_mem, hmid_b2, hx_b2_right _ ha02_mem] at hlhs
    simp only [map_add, map_sub, map_smul, quadX_def, quadU_def, quadA_def, quadB_def,
      sq, hmul_poly, quadCoord_tmul, smul_eq_mul] at hlhs
    simp only [← stdExteriorBasis_empty K 2, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at hlhs
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
      MvPolynomial.coeff_X_mul'] at hlhs
    have hsub : Finsupp.single (2 : Fin 5) 2 - Finsupp.single 2 1 = Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp
    simpa [hsub] using hlhs
  exact hθ ⟨k₃, (hk13 ▸ hmul_b2).symm⟩

/-- Specialization to `ℝ` (`θ = -1`): the quadruple Massey product `⟨[x], [y], [y], [x]⟩` is
non-trivial over `ℝ`. -/
theorem quadrupleExample_real_not_masseyTrivial :
    ¬ (isDGAlgebra_quadruple ℝ (-1)).IsMasseyTrivial (by omega : 2 ≤ 4)
        quadDegVec (quadClassVec ℝ (-1)) :=
  quadrupleExample_not_masseyTrivial_of_not_isSquare ℝ (-1) (by norm_num)
    (by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r])

/-- **Non-trivial triple Massey product `⟨[x], [y], [b]⟩` (Section 3.2)**: over any field `K` and
any parameter `θ : K`, the triple Massey product `⟨[x], [y], [b]⟩` on the unextended CDGA is
well-defined (`IsMasseyDefined`) and non-trivial (`¬ IsMasseyTrivial`). -/
theorem quadrupleExample_tripleMassey_xyb_not_trivial (K : Type*) [Field K] (θ : K) :
    let xCl : (isDGAlgebra_quadruple K θ).Cohomology :=
      Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
        ⟨quadX K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadX K θ)⟩
    let yCl : (isDGAlgebra_quadruple K θ).Cohomology :=
      Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
        ⟨quadY K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadY K θ)⟩
    let bCl : (isDGAlgebra_quadruple K θ).Cohomology :=
      Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
        ⟨quadB K, (isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadB K θ)⟩
    (isDGAlgebra_quadruple K θ).IsMasseyDefined (by omega : 2 ≤ 3) ![2, 3, 4] ![xCl, yCl, bCl] ∧
      ¬ (isDGAlgebra_quadruple K θ).IsMasseyTrivial (by omega : 2 ≤ 3) ![2, 3, 4]
          ![xCl, yCl, bCl] := by
  classical
  intro xCl yCl bCl
  have hyb : quadY K * quadB K = quadB K * quadY K := by
    have hc := TauCeti.IsGradedCommutative.mul_comm_koszul (quadY_mem K) (quadB_mem K)
    have hpow : Int.negOnePow 12 = 1 := by decide
    simpa [hpow] using hc
  have hSys0 : (isDGAlgebra_quadruple K θ).IsMasseyDefiningSystem (by omega : 2 ≤ 3)
      ![2, 3, 4] ![xCl, yCl, bCl]
      (fun i j ↦ match i.val, j.val with
        | 0, 0 => quadX K | 1, 1 => quadY K | 2, 2 => quadB K
        | 0, 1 => quadA K | 1, 2 => -quadV K | _, _ => 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hnot
      fin_cases i <;> fin_cases j <;> dsimp only at hij hnot ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, le_refl, zero_le,
          Fin.reduceLE, not_true_eq_false, and_true, true_and,
          TauCeti.IsDGAlgebra.masseyDegree_def] at hij hnot ⊢
      · exact quadX_mem K
      · exact quadA_mem K
      · exact quadY_mem K
      · exact neg_mem (quadV_mem K)
      · exact quadB_mem K
    · intro i; fin_cases i
      · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadX K θ), rfl⟩
      · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadY K θ), rfl⟩
      · exact ⟨(isDGAlgebra_quadruple K θ).mem_cycles.mpr (quadDiff_quadB K θ), rfl⟩
    · intro i j hij hnot
      fin_cases i <;> fin_cases j <;> dsimp only at hij hnot ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lt_self_iff_false, Fin.zero_lt_one,
          Fin.reduceLT, not_true_eq_false, and_true, true_and] at hij hnot ⊢
      · have hIco : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
        simp [hIco, quadDiff_quadA]
      · have hIco : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
        have hdeg1 : TauCeti.IsDGAlgebra.masseyDegree ![2, 3, 4] 1 1 = 3 := by
          simp
        have hmin : min ((1 : Fin 3).val + 1) (3 - 1) = 2 := by decide
        have hv1 : (1 : Fin 3).val = 1 := rfl
        rw [hIco, Finset.sum_singleton, hdeg1, hmin, hv1,
          Int.negOnePow_odd _ (by decide : Odd (3 : ℤ))]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
          map_neg, quadDiff_quadV, hyb]
  refine ⟨?_, ?_⟩
  · rw [(isDGAlgebra_quadruple K θ).isMasseyDefined_iff]
    exact ⟨_, hSys0⟩
  rw [(isDGAlgebra_quadruple K θ).isTripleMasseyTrivial_iff_exists]
  rintro ⟨a₁, a₂, a₃, u, v, hT, z, hz⟩
  rcases hT with ⟨ha₁_m, ha₂_m, ha₃_m, hu_m, hv_m, ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩,
    hdu, hdv⟩
  have hdiag (p : ℤ) (a₀ x₀ : QuadrupleAlgebra K) (ha_m : a₀ ∈ quadrupleGrading K p)
      (hx_m : x₀ ∈ quadrupleGrading K p)
      (da₀ : quadDiff K θ a₀ = 0) (dx₀ : quadDiff K θ x₀ = 0)
      (hcl : Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
          ⟨a₀, (isDGAlgebra_quadruple K θ).mem_cycles.mpr da₀⟩ =
        Ideal.Quotient.mk (isDGAlgebra_quadruple K θ).boundaries.asIdeal
          ⟨x₀, (isDGAlgebra_quadruple K θ).mem_cycles.mpr dx₀⟩)
      (hd_van : ∀ s ∈ quadrupleGrading K (p - 1), quadDiff K θ s = 0) :
      a₀ = x₀ := by
    rw [Ideal.Quotient.eq] at hcl
    have hcl' : ⟨a₀, (isDGAlgebra_quadruple K θ).mem_cycles.mpr da₀⟩ -
        ⟨x₀, (isDGAlgebra_quadruple K θ).mem_cycles.mpr dx₀⟩ ∈
        (isDGAlgebra_quadruple K θ).boundaries :=
      TwoSidedIdeal.mem_asIdeal.mp hcl
    rw [(isDGAlgebra_quadruple K θ).mem_boundaries] at hcl'
    obtain ⟨β, hβ⟩ := hcl'
    have hβ' : quadDiff K θ β = a₀ - x₀ := hβ
    have hproj : GradedRing.proj (quadrupleGrading K) p (quadDiff K θ β) =
        quadDiff K θ (GradedRing.proj (quadrupleGrading K) (p - 1) β) := by
      have hcomm := proj_quadDiff_succ θ (p - 1) β
      have hp1 : p - 1 + 1 = p := by omega
      rwa [hp1] at hcomm
    have hsub0 : a₀ - x₀ = 0 := by
      calc
        a₀ - x₀ = GradedRing.proj (quadrupleGrading K) p (a₀ - x₀) := by
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same (quadrupleGrading K)
            (sub_mem ha_m hx_m)]
        _ = GradedRing.proj (quadrupleGrading K) p (quadDiff K θ β) := by rw [← hβ']
        _ = quadDiff K θ (GradedRing.proj (quadrupleGrading K) (p - 1) β) := hproj
        _ = 0 := hd_van _ (DirectSum.decompose (quadrupleGrading K) β (p - 1)).2
    exact sub_eq_zero.mp hsub0
  have ha₁_eq : a₁ = quadX K :=
    hdiag 2 a₁ (quadX K) ha₁_m (quadX_mem K) da₁ (quadDiff_quadX K θ) cla₁ (fun s hs ↦ by
      rw [show (2 : ℤ) - 1 = 1 by decide, quadrupleGrading_one_eq_bot, Submodule.mem_bot] at hs
      rw [hs, map_zero])
  have ha₃_eq : a₃ = quadB K :=
    hdiag 4 a₃ (quadB K) ha₃_m (quadB_mem K) da₃ (quadDiff_quadB K θ) cla₃ (fun s hs ↦ by
      rw [show (4 : ℤ) - 1 = 3 by decide] at hs
      exact quadDiff_eq_zero_of_mem_three θ hs)
  have ha₂_eq : a₂ = quadY K :=
    hdiag 3 a₂ (quadY K) ha₂_m (quadY_mem K) da₂ (quadDiff_quadY K θ) cla₂ (fun s hs ↦ by
      rw [show (3 : ℤ) - 1 = 2 by decide] at hs
      exact quadDiff_eq_zero_of_mem_two θ hs)
  subst ha₁_eq ha₂_eq ha₃_eq
  have hu_m4 : u ∈ quadrupleGrading K 4 := by
    have : (2 : ℤ) + 3 - 1 = 4 := by omega
    rwa [this] at hu_m
  have hv_m6 : v ∈ quadrupleGrading K 6 := by
    have : (3 : ℤ) + 4 - 1 = 6 := by omega
    rwa [this] at hv_m
  have hu_a : quadCoord K (Finsupp.single 1 1) ∅ u = 1 := by
    rw [coord_a_eq_coord_xy_quadDiff θ hu_m4, hdu]
    simp only [Int.negOnePow_even _ (by decide : Even (2 : ℤ)), Units.val_one, Int.cast_one,
      one_smul, quadX_def, quadY_def, poly_tmul_one_mul_one_tmul_ext, quadCoord_tmul,
      MvPolynomial.coeff_X, ite_true, one_mul,
      ← stdExteriorBasis_singleton K 2 0,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  obtain ⟨lam, hlam⟩ := exists_smul_quadDiff_quadW_of_mem_seven θ
    (DirectSum.decompose (quadrupleGrading K) z 7).2
  have hz7 : quadDiff K θ z = lam • quadDiff K θ (quadW K) := by
    have hmem8 : (isDGAlgebra_quadruple K θ).tripleMasseyCocycle 2 3 (quadX K) (quadB K) u v ∈
        quadrupleGrading K 8 := by
      rw [(isDGAlgebra_quadruple K θ).tripleMasseyCocycle_def]
      refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · have h := SetLike.mul_mem_graded (quadX_mem K) hv_m6
        have : (2 : ℤ) + 6 = 8 := by omega
        rwa [this] at h
      · have h := SetLike.mul_mem_graded hu_m4 (quadB_mem K)
        have : (4 : ℤ) + 4 = 8 := by omega
        rwa [this] at h
    have hcomm := proj_quadDiff_succ θ 7 z
    have h71 : (7 : ℤ) + 1 = 8 := by omega
    rw [h71] at hcomm
    have hproj8 : GradedRing.proj (quadrupleGrading K) 8 (quadDiff K θ z) = quadDiff K θ z := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same (quadrupleGrading K) (hz ▸ hmem8)]
    rw [← hproj8, hcomm, GradedRing.proj_apply, ← hlam]
  have hcoc_eq := congrArg (quadCoord K (Finsupp.single 1 1 + Finsupp.single 2 1) ∅)
    (hz.symm.trans (hz7.trans (by rw [quadDiff_quadW K θ])))
  have hx_ab : quadCoord K (Finsupp.single 1 1 + Finsupp.single 2 1) ∅ (quadX K * v) = 0 := by
    have hle : quadrupleGrading K 6 ≤ LinearMap.ker
        (quadCoord K (Finsupp.single 1 1 + Finsupp.single 2 1) ∅ ∘ₗ
          LinearMap.mulLeft K (quadX K)) := by
      refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
      intro p P hP e he
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, quadX_def]
      rw [quad_tmul_mul_tmul (X 0) (extTwo_mem_zero K) hP e, one_mul,
        quadCoord_tmul, MvPolynomial.coeff_X_mul']
      simp
    exact hle hv_m6
  have hu_ab : quadCoord K (Finsupp.single 1 1 + Finsupp.single 2 1) ∅ (u * quadB K) = 1 := by
    rw [← hu_a]
    have hle : quadrupleGrading K 4 ≤ LinearMap.ker
        (quadCoord K (Finsupp.single 1 1 + Finsupp.single 2 1) ∅ ∘ₗ
          LinearMap.mulRight K (quadB K) - quadCoord K (Finsupp.single 1 1) ∅) := by
      refine TauCeti.gradedTensorGrading_le (quadPolyGrading K) (extTwoGrading K) ?_
      intro p P hP e he
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, sub_eq_zero, quadB_def]
      rw [quad_tmul_mul_tmul P he (MvPolynomial.isWeightedHomogeneous_X K quadPolyWeights 2) 1,
        mul_one, quadCoord_tmul, quadCoord_tmul, mul_comm P (X 2), MvPolynomial.coeff_X_mul',
        ite_eq_left (by simp)]
      have hsub : Finsupp.single (1 : Fin 5) 1 + Finsupp.single 2 1 - Finsupp.single 2 1 =
          Finsupp.single 1 1 := by simp
      rw [hsub]
    exact sub_eq_zero.mp (hle hu_m4)
  have hmul_poly (P Q : MvPolynomial (Fin 5) K) :
      (P ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) *
        (Q ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) =
        ((P * Q) ᵍ⊗ₜ[K] (1 : ExteriorAlgebra K (Fin 2 → K)) : QuadrupleAlgebra K) :=
    ((GradedTensorProduct.includeLeftRingHom (quadPolyGrading K) (extTwoGrading K)).map_mul
      P Q).symm
  rw [(isDGAlgebra_quadruple K θ).tripleMasseyCocycle_def] at hcoc_eq
  simp only [Int.negOnePow_even _ (by decide : Even (2 : ℤ)),
    Int.negOnePow_even _ (by decide : Even ((2 : ℤ) + 3 - 1)),
    Units.val_one, Int.cast_one, one_smul] at hcoc_eq
  rw [map_add, hx_ab, hu_ab, zero_add] at hcoc_eq
  simp only [map_add, map_sub, map_smul, quadX_def, quadU_def, quadA_def, quadB_def,
    sq, hmul_poly, quadCoord_tmul, smul_eq_mul] at hcoc_eq
  simp only [← stdExteriorBasis_empty K 2, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one] at hcoc_eq
  rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul',
    MvPolynomial.coeff_X_mul'] at hcoc_eq
  simp at hcoc_eq

end QuadrupleObstruction

end Papers.arxiv_2304_10296
