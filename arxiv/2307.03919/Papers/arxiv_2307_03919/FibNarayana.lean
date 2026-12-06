module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2307_03919.KPellTheory
public import Papers.arxiv_2307_03919.LogBounds
public import Papers.arxiv_2307_03919.Narayana
public import Papers.arxiv_2307_03919.ReductionLemmas

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Odd-Index Fibonacci vs. Narayana Terms and the Number Field $\mathbb{Q}(\varphi, \alpha)$

Constructs the degree-$6$ real number field $L = \mathbb{Q}(\varphi, \alpha) \subseteq \mathbb{R}$,
computes the exact absolute logarithmic heights of $\varphi$, $\alpha$, and $\sqrt{5}$, constructs
the $\mathbb{Q}$-algebra embedding $\sigma : L \to \mathbb{C}$ fixing $\varphi$ and mapping
$\alpha \mapsto \beta$, and proves $F_{2n - 1} \ne N_m$ ($n \ge 5$) and $P_n^{(k)} \ne N_m$
($5 \le n \le k + 1$) from Section 3 of Tripathy and Patel (`arXiv:2307.03919v1`, lines 235–240).

## Main declarations

* `phiAlphaField`, `phiAlphaField_def`, `goldenRatio_mem_phiAlphaField`,
  `supergoldenRatio_mem_phiAlphaField`, `sqrt_five_mem_phiAlphaField`,
  `cAlphaReal_mem_phiAlphaField`, `finrank_phiAlphaField_eq`
* `absLogHeight₁_goldenRatio`, `absLogHeight₁_supergoldenRatio`, `absLogHeight₁_sqrt_five`
* `exists_algHom_phiAlphaField_fix_phi_map_alpha`
* `fib_odd_ne_narayana`, `no_solution_mid_range`

## Source correspondence

* `main.tex`, Section 3 (lines 235–240) and Section 3.4.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_03919

open Finset NumberField Polynomial Real
open scoped IntermediateField

@[expose] public section

/-! ### 1. The Number Field $\mathbb{Q}(\varphi, \alpha)$, Degree, Heights, and Galois Embedding -/

/-- The degree-$6$ real number field $\mathbb{Q}(\varphi, \alpha) \subseteq \mathbb{R}$ generated
over $\mathbb{Q}$ by `Real.goldenRatio` ($\varphi$) and `Real.supergoldenRatio` ($\alpha$). -/
noncomputable def phiAlphaField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({Real.goldenRatio, Real.supergoldenRatio} : Set ℝ)

/-- Definitional unfolding of `phiAlphaField`. -/
theorem phiAlphaField_def :
    phiAlphaField =
      IntermediateField.adjoin ℚ ({Real.goldenRatio, Real.supergoldenRatio} : Set ℝ) := rfl

/-- The golden ratio $\varphi$ belongs to `phiAlphaField`. -/
theorem goldenRatio_mem_phiAlphaField : Real.goldenRatio ∈ phiAlphaField :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

/-- The supergolden ratio $\alpha$ belongs to `phiAlphaField`. -/
theorem supergoldenRatio_mem_phiAlphaField : Real.supergoldenRatio ∈ phiAlphaField :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

/-- $\sqrt{5} = 2\varphi - 1$ belongs to `phiAlphaField`. -/
theorem sqrt_five_mem_phiAlphaField : Real.sqrt 5 ∈ phiAlphaField := by
  rw [show Real.sqrt 5 = 2 * Real.goldenRatio - 1 by rw [Real.goldenRatio]; ring]
  exact phiAlphaField.sub_mem
    (phiAlphaField.mul_mem (phiAlphaField.algebraMap_mem 2) goldenRatio_mem_phiAlphaField)
    phiAlphaField.one_mem

/-- The Narayana leading Binet coefficient $c_\alpha = (\alpha^3 + 2)^{-1}$ belongs to
`phiAlphaField`. -/
theorem cAlphaReal_mem_phiAlphaField : cAlphaReal ∈ phiAlphaField := by
  rw [cAlphaReal_def]
  exact phiAlphaField.div_mem phiAlphaField.one_mem
    (phiAlphaField.add_mem (phiAlphaField.pow_mem supergoldenRatio_mem_phiAlphaField 3)
      (phiAlphaField.algebraMap_mem 2))

private lemma minpoly_rat_goldenRatio : minpoly ℚ Real.goldenRatio = X ^ 2 - X - 1 := by
  set P : ℚ[X] := X ^ 2 - X - 1
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hirr : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr ↦ by
      have hrR : (r : ℝ) ^ 2 - (r : ℝ) - 1 = 0 := by
        exact_mod_cast (by simpa [P, IsRoot.def] using hr : r ^ 2 - r - 1 = 0)
      have hfac : ((r : ℝ) - Real.goldenRatio) * ((r : ℝ) - Real.goldenConj) = 0 := by
        linear_combination hrR + (r : ℝ) * Real.goldenRatio_add_goldenConj +
          Real.goldenRatio_mul_goldenConj
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Real.goldenRatio_irrational ⟨r, sub_eq_zero.mp h1⟩
      · exact Real.goldenConj_irrational ⟨r, sub_eq_zero.mp h2⟩
  exact (minpoly.eq_of_irreducible_of_monic hirr
    (by dsimp [P]; simp only [map_sub, map_pow, aeval_X, map_one]; linarith [Real.goldenRatio_sq])
    (by dsimp [P]; monicity!)).symm

private lemma isIntegral_int_goldenRatio : IsIntegral ℤ Real.goldenRatio :=
  ⟨X ^ 2 - X - 1, by monicity!, by simp [Real.goldenRatio_sq]⟩

private lemma minpoly_int_goldenRatio : minpoly ℤ Real.goldenRatio = X ^ 2 - X - 1 := by
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_int_goldenRatio
  rw [minpoly_rat_goldenRatio,
    show (X ^ 2 - X - 1 : ℚ[X]) = (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) by simp] at hmap
  exact Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) hmap.symm

private lemma minpoly_rat_sqrt_five : minpoly ℚ (Real.sqrt 5) = X ^ 2 - 5 := by
  set P : ℚ[X] := X ^ 2 - 5
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hirr : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr ↦ by
      have hrR : (r : ℝ) ^ 2 - 5 = 0 := by
        exact_mod_cast (by simpa [P, IsRoot.def] using hr : r ^ 2 - 5 = 0)
      have hfac : ((r : ℝ) - Real.sqrt 5) * ((r : ℝ) + Real.sqrt 5) = 0 := by nlinarith [hsq5]
      have hirr5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num)
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hirr5 ⟨r, sub_eq_zero.mp h1⟩
      · exact hirr5 ⟨-r, by push_cast; linarith⟩
  exact (minpoly.eq_of_irreducible_of_monic hirr
    (by dsimp [P]; simp only [map_sub, map_pow, aeval_X, map_ofNat, hsq5]; ring)
    (by dsimp [P]; monicity!)).symm

private lemma isIntegral_int_sqrt_five : IsIntegral ℤ (Real.sqrt 5) :=
  ⟨X ^ 2 - 5, by monicity!, by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sub_self]⟩

private lemma minpoly_int_sqrt_five : minpoly ℤ (Real.sqrt 5) = X ^ 2 - 5 := by
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_int_sqrt_five
  rw [minpoly_rat_sqrt_five,
    show (X ^ 2 - 5 : ℚ[X]) = (X ^ 2 - 5 : ℤ[X]).map (algebraMap ℤ ℚ) by simp] at hmap
  exact Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) hmap.symm

private lemma phiAlphaField_eq_sup :
    phiAlphaField = ℚ⟮Real.goldenRatio⟯ ⊔ ℚ⟮Real.supergoldenRatio⟯ := by
  rw [phiAlphaField_def, show ({Real.goldenRatio, Real.supergoldenRatio} : Set ℝ) =
    {Real.goldenRatio} ∪ {Real.supergoldenRatio} by ext x; simp [or_comm],
    IntermediateField.adjoin_union]

private lemma finrank_adjoin_goldenRatio : Module.finrank ℚ ℚ⟮Real.goldenRatio⟯ = 2 := by
  rw [IntermediateField.adjoin.finrank isIntegral_int_goldenRatio.tower_top,
    minpoly_rat_goldenRatio]; compute_degree!

private lemma finrank_adjoin_supergoldenRatio :
    Module.finrank ℚ ℚ⟮Real.supergoldenRatio⟯ = 3 := by
  rw [IntermediateField.adjoin.finrank Real.isIntegral_supergoldenRatio.tower_top,
    Real.minpoly_rat_supergoldenRatio, Polynomial.monic_supergoldenPoly.natDegree_map,
    Polynomial.natDegree_supergoldenPoly]

private instance finiteDimensional_phiAlphaField : FiniteDimensional ℚ phiAlphaField := by
  have h1 : FiniteDimensional ℚ ℚ⟮Real.goldenRatio⟯ :=
    IntermediateField.adjoin.finiteDimensional isIntegral_int_goldenRatio.tower_top
  have h2 : FiniteDimensional ℚ ℚ⟮Real.supergoldenRatio⟯ :=
    IntermediateField.adjoin.finiteDimensional Real.isIntegral_supergoldenRatio.tower_top
  exact phiAlphaField_eq_sup ▸
    IntermediateField.finiteDimensional_sup ℚ⟮Real.goldenRatio⟯ ℚ⟮Real.supergoldenRatio⟯

/-- The field $\mathbb{Q}(\varphi, \alpha)$ has degree $6$ over $\mathbb{Q}$. -/
theorem finrank_phiAlphaField_eq : Module.finrank ℚ phiAlphaField = 6 := by
  have h1 : FiniteDimensional ℚ ℚ⟮Real.goldenRatio⟯ :=
    IntermediateField.adjoin.finiteDimensional isIntegral_int_goldenRatio.tower_top
  have h2 : FiniteDimensional ℚ ℚ⟮Real.supergoldenRatio⟯ :=
    IntermediateField.adjoin.finiteDimensional Real.isIntegral_supergoldenRatio.tower_top
  have hle : Module.finrank ℚ phiAlphaField ≤ 6 := by
    have hsup := IntermediateField.finrank_sup_le ℚ⟮Real.goldenRatio⟯ ℚ⟮Real.supergoldenRatio⟯
    rw [← phiAlphaField_eq_sup, finrank_adjoin_goldenRatio, finrank_adjoin_supergoldenRatio] at hsup
    omega
  have hdvd : ∀ (K : IntermediateField ℚ ℝ), K ≤ phiAlphaField →
      Module.finrank ℚ K ∣ Module.finrank ℚ phiAlphaField := fun K hleK ↦ by
    let F := K.restrict hleK
    have := FiniteDimensional.left ℚ F phiAlphaField
    have := FiniteDimensional.right ℚ F phiAlphaField
    have hmul := Module.finrank_mul_finrank ℚ F phiAlphaField
    rw [(IntermediateField.restrictAlgEquiv hleK).symm.toLinearEquiv.finrank_eq] at hmul
    exact ⟨Module.finrank F phiAlphaField, hmul.symm⟩
  have hdvd2 : 2 ∣ Module.finrank ℚ phiAlphaField := finrank_adjoin_goldenRatio ▸
    hdvd _ (IntermediateField.adjoin_simple_le_iff.mpr goldenRatio_mem_phiAlphaField)
  have hdvd3 : 3 ∣ Module.finrank ℚ phiAlphaField := finrank_adjoin_supergoldenRatio ▸
    hdvd _ (IntermediateField.adjoin_simple_le_iff.mpr supergoldenRatio_mem_phiAlphaField)
  have hpos : 0 < Module.finrank ℚ phiAlphaField := Module.finrank_pos
  omega

/-- Exact absolute logarithmic height of the golden ratio:
`NumberField.absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio / 2`. -/
theorem absLogHeight₁_goldenRatio :
    NumberField.absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio / 2 := by
  have hmahler : TauCeti.mahlerMeasure Real.goldenRatio = Real.goldenRatio := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
      TauCeti.primitiveMinpoly_eq_minpoly_int isIntegral_int_goldenRatio, minpoly_int_goldenRatio,
      (by monicity! : (X ^ 2 - X - 1 : ℤ[X]).Monic).leadingCoeff, Int.cast_one, one_mul,
      minpoly_rat_goldenRatio]
    have hfac : ((X ^ 2 - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)) =
        (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
      have hsum : (Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ) = 1 := by
        exact_mod_cast Real.goldenRatio_add_goldenConj
      have hmul : (Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ) = -1 := by
        exact_mod_cast Real.goldenRatio_mul_goldenConj
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
      have hcalc : (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) =
          X ^ 2 - C ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) * X +
            C ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) := by
        simp only [map_add, map_mul]; ring
      rw [hcalc, hsum, hmul, map_one, map_neg, map_one]; ring
    rw [aroots_def, hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real]
    have hψ : ‖Real.goldenConj‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨Real.neg_one_lt_goldenConj.le, Real.goldenConj_neg.le.trans zero_le_one⟩
    rw [Real.norm_of_nonneg Real.goldenRatio_pos.le,
      max_eq_right Real.one_lt_goldenRatio.le, max_eq_left hψ, mul_one]
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ Real.goldenRatio
  have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hmahler, minpoly_rat_goldenRatio, hdeg, Nat.cast_ofNat] at hlog; linarith

/-- Exact absolute logarithmic height of the supergolden ratio:
`NumberField.absLogHeight₁ Real.supergoldenRatio = Real.log Real.supergoldenRatio / 3`. -/
theorem absLogHeight₁_supergoldenRatio :
    NumberField.absLogHeight₁ Real.supergoldenRatio = Real.log Real.supergoldenRatio / 3 := by
  set α : ℝ := Real.supergoldenRatio
  have hmahler : TauCeti.mahlerMeasure α = α := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
      TauCeti.primitiveMinpoly_eq_minpoly_int Real.isIntegral_supergoldenRatio,
      Real.minpoly_int_supergoldenRatio, Polynomial.monic_supergoldenPoly.leadingCoeff,
      Int.cast_one, one_mul,
      show (minpoly ℚ α).aroots ℂ = (Polynomial.supergoldenPoly.map (Int.castRingHom ℂ)).roots by
        rw [Real.minpoly_rat_supergoldenRatio, Polynomial.aroots_def, Polynomial.map_map]; rfl,
      Polynomial.supergoldenPoly_map_complex_eq_mul_linear]
    have hne1 : (X - C (α : ℂ)) * (X - C Complex.supergoldenConj) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    rw [roots_mul (mul_ne_zero hne1 (X_sub_C_ne_zero _)), roots_mul hne1, roots_X_sub_C,
      roots_X_sub_C, roots_X_sub_C, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
      Multiset.prod_add]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real,
      Complex.norm_conj]
    rw [Real.norm_of_nonneg Real.supergoldenRatio_pos.le,
      max_eq_right Real.one_lt_supergoldenRatio.le,
      max_eq_left Complex.norm_supergoldenConj_lt_one.le, mul_one, mul_one]
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α
  rw [hmahler, Real.minpoly_rat_supergoldenRatio, Polynomial.monic_supergoldenPoly.natDegree_map,
    Polynomial.natDegree_supergoldenPoly, Nat.cast_ofNat] at hlog; linarith

/-- Exact absolute logarithmic height of $\sqrt{5}$:
`NumberField.absLogHeight₁ (Real.sqrt 5) = Real.log 5 / 2`. -/
theorem absLogHeight₁_sqrt_five :
    NumberField.absLogHeight₁ (Real.sqrt 5) = Real.log 5 / 2 := by
  have hmahler : TauCeti.mahlerMeasure (Real.sqrt 5) = 5 := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
      TauCeti.primitiveMinpoly_eq_minpoly_int isIntegral_int_sqrt_five, minpoly_int_sqrt_five,
      (by monicity! : (X ^ 2 - 5 : ℤ[X]).Monic).leadingCoeff, Int.cast_one, one_mul,
      minpoly_rat_sqrt_five]
    have hfac : ((X ^ 2 - 5 : ℚ[X]).map (algebraMap ℚ ℂ)) =
        (X - C (Real.sqrt 5 : ℂ)) * (X - C (-(Real.sqrt 5 : ℂ))) := by
      have hsq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
      have hcalc : (X - C (Real.sqrt 5 : ℂ)) * (X - C (-(Real.sqrt 5 : ℂ))) =
          X ^ 2 - C ((Real.sqrt 5 : ℂ) ^ 2) := by simp only [map_neg, map_pow]; ring
      rw [hcalc, hsq, map_ofNat]
    rw [aroots_def, hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, norm_neg, Complex.norm_real]
    have hs1 : 1 ≤ Real.sqrt 5 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg 5), max_eq_right hs1]
    exact Real.mul_self_sqrt (by norm_num)
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (Real.sqrt 5)
  have hdeg : (X ^ 2 - 5 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hmahler, minpoly_rat_sqrt_five, hdeg, Nat.cast_ofNat] at hlog; linarith

/-- There exists a $\mathbb{Q}$-algebra embedding $\sigma : \mathbb{Q}(\varphi, \alpha) \to
\mathbb{C}$ fixing $\varphi$ and mapping $\alpha$ to `Complex.supergoldenConj` ($\beta$). -/
theorem exists_algHom_phiAlphaField_fix_phi_map_alpha :
    ∃ σ : phiAlphaField →ₐ[ℚ] ℂ,
      σ ⟨Real.goldenRatio, goldenRatio_mem_phiAlphaField⟩ = (Real.goldenRatio : ℂ) ∧
        σ ⟨Real.supergoldenRatio, supergoldenRatio_mem_phiAlphaField⟩ =
          Complex.supergoldenConj := by
  set φ : ℝ := Real.goldenRatio
  set α : ℝ := Real.supergoldenRatio
  set K : IntermediateField ℚ ℝ := ℚ⟮φ⟯
  have hnotMem : α ∉ K := fun hmem ↦ by
    have : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional isIntegral_int_goldenRatio.tower_top
    have hle := Submodule.finrank_mono (show ℚ⟮α⟯.toSubalgebra.toSubmodule ≤
      K.toSubalgebra.toSubmodule from IntermediateField.adjoin_simple_le_iff.mpr hmem)
    change Module.finrank ℚ ℚ⟮α⟯ ≤ Module.finrank ℚ K at hle
    rw [finrank_adjoin_supergoldenRatio, finrank_adjoin_goldenRatio] at hle; omega
  let P : K[X] := Polynomial.supergoldenPoly.map (algebraMap ℤ K)
  have hP_mon : P.Monic := Polynomial.monic_supergoldenPoly.map (algebraMap ℤ K)
  have hP_deg : P.natDegree = 3 := by
    rw [Polynomial.monic_supergoldenPoly.natDegree_map, Polynomial.natDegree_supergoldenPoly]
  have hP_irred : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hP_deg]; decide) fun r hr ↦ by
      have h1 : aeval (r : ℝ) Polynomial.supergoldenPoly = 0 := by
        have h2 : aeval r Polynomial.supergoldenPoly = 0 := by
          rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
        change aeval (algebraMap K ℝ r) Polynomial.supergoldenPoly = 0
        rw [Polynomial.aeval_algebraMap_apply, h2, map_zero]
      rw [Polynomial.supergoldenPoly_def] at h1
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at h1
      have hreq : (r : ℝ) = α := Real.pow_three_eq_sq_add_one_iff.mp (by linarith)
      exact hnotMem (hreq ▸ r.prop)
  have hP_aeval : aeval α P = 0 := by
    have h1 := Polynomial.aeval_supergoldenRatio_supergoldenPoly
    rw [Polynomial.supergoldenPoly_def] at h1
    simpa only [P, Polynomial.supergoldenPoly_def, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_sub, map_pow, Polynomial.aeval_X, map_one] using h1
  have hminpoly_α : minpoly K α = P :=
    (minpoly.eq_of_irreducible_of_monic hP_irred hP_aeval hP_mon).symm
  have hint_αK : IsIntegral K α := ⟨P, hP_mon, hP_aeval⟩
  let pb : PowerBasis K K⟮α⟯ := IntermediateField.adjoin.powerBasis hint_αK
  let _ : Algebra K ℂ := RingHom.toAlgebra (Complex.ofRealHom.comp K.val.toRingHom)
  have hroot_conj : aeval Complex.supergoldenConj (minpoly K pb.gen) = 0 := by
    have hmin_gen : minpoly K pb.gen = P := by
      rw [IntermediateField.adjoin.powerBasis_gen hint_αK, ← hminpoly_α,
        ← IntermediateField.AdjoinSimple.algebraMap_gen K α]
      exact (minpoly.algHom_eq (IsScalarTower.toAlgHom K K⟮α⟯ ℝ) K⟮α⟯.val.injective _).symm
    rw [hmin_gen]
    have hconj : Complex.supergoldenConj ^ 3 - Complex.supergoldenConj ^ 2 - 1 = 0 := by
      have heval := congrArg (Polynomial.eval Complex.supergoldenConj)
        Polynomial.supergoldenPoly_map_complex_eq_mul_linear
      simpa [Polynomial.supergoldenPoly_def] using heval
    simpa [P, Polynomial.supergoldenPoly_def] using hconj
  let σK : K⟮α⟯ →ₐ[K] ℂ := pb.lift Complex.supergoldenConj hroot_conj
  have hsub : ∀ x : ℝ, x ∈ phiAlphaField → x ∈ K⟮α⟯.restrictScalars ℚ := by
    have hadj : phiAlphaField ≤ K⟮α⟯.restrictScalars ℚ := by
      rw [phiAlphaField_def, IntermediateField.adjoin_le_iff]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact K⟮α⟯.algebraMap_mem ⟨φ, IntermediateField.mem_adjoin_simple_self ℚ φ⟩
      · rw [Set.mem_singleton_iff.mp hx']; exact IntermediateField.mem_adjoin_simple_self K α
    exact fun x hx ↦ hadj hx
  refine ⟨{ toFun := fun x ↦ σK ⟨x.1, hsub x.1 x.2⟩
            map_one' := σK.map_one
            map_mul' := fun x y ↦ σK.map_mul ⟨x.1, hsub x.1 x.2⟩ ⟨y.1, hsub y.1 y.2⟩
            map_zero' := σK.map_zero
            map_add' := fun x y ↦ σK.map_add ⟨x.1, hsub x.1 x.2⟩ ⟨y.1, hsub y.1 y.2⟩
            commutes' := fun q ↦ by
              have hqK : (⟨(algebraMap ℚ phiAlphaField q : ℝ),
                  hsub _ (algebraMap ℚ phiAlphaField q).2⟩ : K⟮α⟯) =
                  algebraMap K K⟮α⟯ (algebraMap ℚ K q) := by ext; simp
              change σK ⟨(algebraMap ℚ phiAlphaField q : ℝ), _⟩ = algebraMap ℚ ℂ q
              rw [hqK, σK.commutes]
              change Complex.ofRealHom (K.val (algebraMap ℚ K q)) = algebraMap ℚ ℂ q; simp },
    ?_, ?_⟩
  · have hι : (⟨φ, hsub φ goldenRatio_mem_phiAlphaField⟩ : K⟮α⟯) =
        algebraMap K K⟮α⟯ ⟨φ, IntermediateField.mem_adjoin_simple_self ℚ φ⟩ := by ext; rfl
    change σK ⟨φ, hsub φ goldenRatio_mem_phiAlphaField⟩ = (φ : ℂ); rw [hι, σK.commutes]; rfl
  · have hι : (⟨α, hsub α supergoldenRatio_mem_phiAlphaField⟩ : K⟮α⟯) = pb.gen := by
      ext; exact (IntermediateField.AdjoinSimple.algebraMap_gen K α).symm
    change σK ⟨α, hsub α supergoldenRatio_mem_phiAlphaField⟩ = Complex.supergoldenConj
    rw [hι, pb.lift_gen Complex.supergoldenConj hroot_conj]

/-! ### 2. Finite Verification for $5 \le n \le 44$ -/

private def checkNarayanaList : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, a, b, c, targets =>
      !(targets.contains a) && checkNarayanaList k b c (c + a) targets

private lemma checkNarayanaList_sound :
    ∀ k m a b c (targets : List ℕ),
      a = narayana m → b = narayana (m + 1) → c = narayana (m + 2) →
      checkNarayanaList k a b c targets = true →
      ∀ j < k, ∀ t ∈ targets, t ≠ narayana (m + j)
  | 0, _, _, _, _, _, _, _, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, a, b, c, targets, ha, hb, hc, hchk, j, hj, t, ht => by
      dsimp only [checkNarayanaList] at hchk
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      rcases j with _ | j'
      · rw [Nat.add_zero, ← ha]; rintro rfl
        have hmem : targets.contains t = true := List.contains_iff_mem.mpr ht
        rw [hchk.1] at hmem; cases hmem
      · have hc' : c + a = narayana (m + 1 + 2) := by
          rw [hc, ha, show m + 1 + 2 = m + 3 by omega, narayana_add_three]
        have hrec := checkNarayanaList_sound k (m + 1) b c (c + a) targets hb
          (by simpa [Nat.add_assoc] using hc) hc' hchk.2 j' (by omega) t ht
        rwa [show m + 1 + j' = m + (j' + 1) by omega] at hrec

private def oddFibListAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, f0, f1 => f1 :: oddFibListAux k (f0 + f1) (f1 + (f0 + f1))

private lemma oddFibListAux_spec :
    ∀ k r f0 f1, f0 = Nat.fib r → f1 = Nat.fib (r + 1) →
      ∀ i < k, Nat.fib (r + 2 * i + 1) ∈ oddFibListAux k f0 f1
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, r, f0, f1, hf0, hf1, i, hi => by
      dsimp only [oddFibListAux]
      rcases i with _ | i'
      · rw [Nat.mul_zero, Nat.add_zero, ← hf1]; exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        have hf2 : f0 + f1 = Nat.fib (r + 2) := by rw [hf0, hf1, ← Nat.fib_add_two]
        have hf3 : f1 + (f0 + f1) = Nat.fib (r + 2 + 1) := by
          rw [hf2, hf1, show r + 2 + 1 = (r + 1) + 2 by omega, show r + 2 = (r + 1) + 1 by omega,
            ← Nat.fib_add_two]
        have hrec := oddFibListAux_spec k (r + 2) (f0 + f1) (f1 + (f0 + f1)) hf2 hf3 i' (by omega)
        rwa [show r + 2 + 2 * i' + 1 = r + 2 * (i' + 1) + 1 by omega] at hrec

private def narayanaAtAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, _, _ => a
  | k + 1, a, b, c => narayanaAtAux k b c (c + a)

private lemma narayanaAtAux_eq :
    ∀ k m a b c, a = narayana m → b = narayana (m + 1) → c = narayana (m + 2) →
      narayanaAtAux k a b c = narayana (m + k)
  | 0, m, a, _, _, ha, _, _ => by dsimp only [narayanaAtAux]; simpa using ha
  | k + 1, m, a, b, c, ha, hb, hc => by
      dsimp only [narayanaAtAux]
      have hc' : c + a = narayana (m + 1 + 2) := by
        rw [hc, ha, show m + 1 + 2 = m + 3 by omega, narayana_add_three]
      rw [narayanaAtAux_eq k (m + 1) b c (c + a) hb (by simpa [Nat.add_assoc] using hc) hc',
        show m + 1 + k = m + (k + 1) by omega]

private lemma fib_87_lt_narayana_109 : Nat.fib 87 < narayana 109 := by
  rw [← narayanaAtAux_eq 109 0 1 1 1 rfl rfl rfl]; norm_num [Nat.fib]; decide

private lemma narayana_100_lt_fib_88 : narayana 100 < Nat.fib 88 := by
  rw [← narayanaAtAux_eq 100 0 1 1 1 rfl rfl rfl]; norm_num [Nat.fib]; decide

private lemma fib_odd_ne_narayana_small {n m : ℕ} (hn5 : 5 ≤ n) (hn44 : n ≤ 44) :
    Nat.fib (2 * n - 1) ≠ narayana m := by
  rcases lt_or_ge m 109 with hm_lt | hm_ge
  · have hmem : Nat.fib (2 * n - 1) ∈ oddFibListAux 40 21 34 := by
      have h := oddFibListAux_spec 40 8 21 34 (by decide) (by decide) (n - 5) (by omega)
      rwa [show 8 + 2 * (n - 5) + 1 = 2 * n - 1 by omega] at h
    have hchk : checkNarayanaList 109 1 1 1 (oddFibListAux 40 21 34) = true := by decide
    simpa using checkNarayanaList_sound 109 0 1 1 1 (oddFibListAux 40 21 34) rfl rfl rfl
      hchk m hm_lt (Nat.fib (2 * n - 1)) hmem
  · exact ne_of_lt (lt_of_le_of_lt (Nat.fib_mono (by omega : 2 * n - 1 ≤ 87))
      (lt_of_lt_of_le fib_87_lt_narayana_109 (narayana_mono hm_ge)))

/-! ### 3. Analytic Bounds, Matveev Elimination, and Dujella–Pethő Reduction for $n \ge 45$ -/

private lemma sqrt_five_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.25 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma abs_goldenConj_pow_div_sqrt5_lt {r : ℕ} (hr : 88 ≤ r) :
    |Real.goldenConj ^ r / Real.sqrt 5| < 0.01 := by
  have hφ_gt : (3 : ℝ) / 2 < Real.goldenRatio := by
    have h := phi_lo_lt; rw [phi_lo_def] at h; linarith
  have hψ_lt : |Real.goldenConj| < 2 / 3 := by
    rw [abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio,
      inv_lt_comm₀ Real.goldenRatio_pos (by norm_num)]; linarith
  have hpow := (pow_le_pow_left₀ (abs_nonneg _) hψ_lt.le r).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
  have hs5 := sqrt_five_bounds.1
  rw [abs_div, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt 5),
    div_lt_iff₀ (by linarith)]
  linarith [show ((2 : ℝ) / 3) ^ 88 < 0.02 by norm_num]

private lemma index_bounds_of_fib_eq_narayana {r m : ℕ} (hr : 88 ≤ r)
    (hsol : Nat.fib r = narayana m) : (m : ℝ) < 1.3 * (r : ℝ) ∧ m + 3 ≤ 2 * r := by
  have hm100 : 100 ≤ m := by
    by_contra! hm_lt
    exact absurd hsol (ne_of_gt (lt_of_le_of_lt (narayana_mono (by omega : m ≤ 100))
      (lt_of_lt_of_le narayana_100_lt_fib_88 (Nat.fib_mono hr))))
  set φ : ℝ := Real.goldenRatio; set α : ℝ := Real.supergoldenRatio
  have hfib_hi : (Nat.fib r : ℝ) ≤ φ ^ (r - 1) := by
    have hφ_lt : φ < 33 / 20 := by have h := lt_phi_hi; rw [phi_hi_def] at h; linarith
    have hs5_gt := sqrt_five_bounds.1
    have hbinet : |(Nat.fib r : ℝ) - φ ^ r / Real.sqrt 5| < 0.01 := by
      rw [Real.coe_fib_eq r, sub_div, sub_sub_cancel_left, abs_neg]
      exact abs_goldenConj_pow_div_sqrt5_lt hr
    have hsplit : φ ^ r = φ ^ (r - 1) * φ := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    have hratio : φ / Real.sqrt 5 < 0.8 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have h1 : φ ^ r / Real.sqrt 5 + 0.01 < φ ^ (r - 1) := by
      rw [hsplit, mul_div_assoc]; nlinarith [one_le_pow₀ Real.one_lt_goldenRatio.le (n := r - 1)]
    linarith [(abs_sub_lt_iff.mp hbinet).1]
  have hsolR : (Nat.fib r : ℝ) = (narayana m : ℝ) := by exact_mod_cast hsol
  have hlog_le := Real.log_le_log (pow_pos Real.supergoldenRatio_pos _)
    (by linarith [pow_sub_two_le_narayana (by omega : 2 ≤ m)] : α ^ (m - 2) ≤ φ ^ (r - 1))
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hlog_le
  have hlogα : (0.3822 : ℝ) < Real.log α := by
    have h := logAlpha_lo_lt; rw [logAlpha_lo_def] at h; linarith
  have hlogφ : Real.log φ < 0.4813 := by have h := lt_logPhi_hi; rw [logPhi_hi_def] at h; linarith
  have hrR : (88 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm100
  push_cast at hlog_le
  have hm_lt : (m : ℝ) < 1.3 * (r : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlogα.le (by linarith : (0 : ℝ) ≤ (m : ℝ) - 2)
    have h2 := mul_le_mul_of_nonneg_left hlogφ.le (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)
    linarith
  exact ⟨hm_lt, by exact_mod_cast (by linarith : (m : ℝ) + 3 ≤ 2 * (r : ℝ))⟩

private noncomputable def lambdaFib (r m : ℕ) : ℝ :=
  (cAlphaReal * Real.sqrt 5) * Real.supergoldenRatio ^ (m + 3 : ℤ) *
    Real.goldenRatio ^ (-(r : ℤ)) - 1

private lemma abs_lambdaFib_lt {r m : ℕ} (hr : 88 ≤ r) (hsol : Nat.fib r = narayana m) :
    |lambdaFib r m| < 1.2 * Real.goldenRatio ^ (-(r : ℤ)) := by
  set φ : ℝ := Real.goldenRatio; set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hs5 := sqrt_five_bounds; have hs5_pos : 0 < Real.sqrt 5 := by linarith
  have hsolR : (Nat.fib r : ℝ) = (narayana m : ℝ) := by exact_mod_cast hsol
  have herr_fib : |(Nat.fib r : ℝ) - φ ^ r / Real.sqrt 5| < 0.01 := by
    rw [Real.coe_fib_eq r, sub_div, sub_sub_cancel_left, abs_neg]
    exact abs_goldenConj_pow_div_sqrt5_lt hr
  have hdiff : |cAlphaReal * α ^ (m + 3) - φ ^ r / Real.sqrt 5| < 0.51 := by
    rcases abs_sub_lt_iff.mp herr_fib with ⟨_, _⟩
    rcases abs_sub_lt_iff.mp (abs_sub_cAlphaReal_mul_pow_lt_half m) with ⟨_, _⟩
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hden_pos : 0 < φ ^ r / Real.sqrt 5 := div_pos (pow_pos hφ_pos r) hs5_pos
  have hdiv_eq :
      lambdaFib r m = (cAlphaReal * α ^ (m + 3) - φ ^ r / Real.sqrt 5) / (φ ^ r / Real.sqrt 5) := by
    dsimp [lambdaFib]
    have hp1 : α ^ (m + 3 : ℤ) = α ^ (m + 3) := by exact_mod_cast zpow_natCast α (m + 3)
    have hp2 : φ ^ (-(r : ℤ)) = (φ ^ r)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hp1, hp2]; field_simp [(pow_pos hφ_pos r).ne', hs5_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
  have h2 : 0.51 / (φ ^ r / Real.sqrt 5) = (0.51 * Real.sqrt 5) * φ ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast]; field_simp [(pow_pos hφ_pos r).ne', hs5_pos.ne']
  exact (div_lt_div_of_pos_right hdiff hden_pos).trans
    (h2 ▸ mul_lt_mul_of_pos_right (by linarith) (zpow_pos hφ_pos _))

private lemma lambdaFib_ne_zero {r m : ℕ} (hr : 88 ≤ r) : lambdaFib r m ≠ 0 := by
  intro hzero
  set φ : ℝ := Real.goldenRatio; set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hs5 := sqrt_five_bounds; have hs5_pos : 0 < Real.sqrt 5 := by linarith
  have heqR : cAlphaReal * α ^ (m + 3) = φ ^ r / Real.sqrt 5 := by
    dsimp [lambdaFib] at hzero
    have hp1 : α ^ (m + 3 : ℤ) = α ^ (m + 3) := by exact_mod_cast zpow_natCast α (m + 3)
    have hp2 : φ ^ (-(r : ℤ)) = (φ ^ r)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [sub_eq_zero, hp1, hp2] at hzero
    rw [eq_div_iff hs5_pos.ne']; field_simp [(pow_pos hφ_pos r).ne'] at hzero; linarith
  obtain ⟨σ, hσφ, hσα⟩ := exists_algHom_phiAlphaField_fix_phi_map_alpha
  let φL : phiAlphaField := ⟨φ, goldenRatio_mem_phiAlphaField⟩
  let αL : phiAlphaField := ⟨α, supergoldenRatio_mem_phiAlphaField⟩
  let s5L : phiAlphaField := ⟨Real.sqrt 5, sqrt_five_mem_phiAlphaField⟩
  let cL : phiAlphaField := ⟨cAlphaReal, cAlphaReal_mem_phiAlphaField⟩
  have hσ_s5 : σ s5L = (Real.sqrt 5 : ℂ) := by
    have hs5_eq : s5L = 2 * φL - 1 := by
      ext; change Real.sqrt 5 = 2 * Real.goldenRatio - 1; rw [Real.goldenRatio]; ring
    rw [hs5_eq, map_sub, map_mul, map_ofNat, map_one, hσφ]
    exact_mod_cast (show 2 * Real.goldenRatio - 1 = Real.sqrt 5 by rw [Real.goldenRatio]; ring)
  have hσ_c : σ cL = cBeta := by
    rw [show cL = 1 / (αL ^ 3 + 2) by ext; exact cAlphaReal_def, cBeta_def, cNarayana_def]
    simp only [map_div₀, map_one, map_add, map_pow, map_ofNat]; rw [hσα]
  have heqC := congrArg σ (show cL * αL ^ (m + 3) = φL ^ r / s5L by ext; exact heqR)
  rw [map_mul, map_pow, map_div₀, map_pow, hσ_c, hσα, hσφ, hσ_s5] at heqC
  have hnorm := congrArg norm heqC
  rw [norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hφ_pos.le, Real.norm_of_nonneg hs5_pos.le] at hnorm
  have hlhs_lt : ‖cBeta‖ * ‖Complex.supergoldenConj‖ ^ (m + 3) < 1 / 2 := by
    have hpow_le := pow_le_one₀ (norm_nonneg _) Complex.norm_supergoldenConj_lt_one.le (n := m + 3)
    nlinarith [norm_cBeta_lt_half, norm_nonneg cBeta,
      pow_nonneg (norm_nonneg Complex.supergoldenConj) (m + 3)]
  have hrhs_gt : 1 < φ ^ r / Real.sqrt 5 := by
    rw [one_lt_div hs5_pos]
    have h32 : (3 : ℝ) / 2 < φ := by have h := phi_lo_lt; rw [phi_lo_def] at h; linarith
    have hp : ((3 : ℝ) / 2) ^ 88 < φ ^ 88 := pow_lt_pow_left₀ h32 (by norm_num) (by omega)
    linarith [show (3 : ℝ) < ((3 : ℝ) / 2) ^ 88 by norm_num,
      pow_le_pow_right₀ Real.one_lt_goldenRatio.le hr]
  linarith

private lemma absLogHeight₁_mul_le_phiAlphaField (x y : phiAlphaField) :
    NumberField.absLogHeight₁ ((x : ℝ) * (y : ℝ)) ≤
      NumberField.absLogHeight₁ (x : ℝ) + NumberField.absLogHeight₁ (y : ℝ) := by
  have : NumberField phiAlphaField := {}
  have h1 : NumberField.absLogHeight₁ ((x : ℝ) * (y : ℝ)) = NumberField.absLogHeight₁ (x * y) :=
    phiAlphaField.coe_mul x y ▸ NumberField.absLogHeight₁_map phiAlphaField.val.toRingHom (x * y)
  have hx : NumberField.absLogHeight₁ (x : ℝ) = NumberField.absLogHeight₁ x :=
    NumberField.absLogHeight₁_map phiAlphaField.val.toRingHom x
  have hy : NumberField.absLogHeight₁ (y : ℝ) = NumberField.absLogHeight₁ y :=
    NumberField.absLogHeight₁_map phiAlphaField.val.toRingHom y
  rw [h1, hx, hy, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma matveev_bound_fib_narayana {r m : ℕ} (hr : 88 ≤ r)
    (hsol : Nat.fib r = narayana m) : m < 3 * 10 ^ 16 := by
  obtain ⟨hm_lt, hm3_le⟩ := index_bounds_of_fib_eq_narayana hr hsol
  set φ : ℝ := Real.goldenRatio; set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have hs5 := sqrt_five_bounds; have hs5_pos : 0 < Real.sqrt 5 := by linarith
  have hrR : (88 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let η : Fin 3 → phiAlphaField :=
    ![⟨cAlphaReal * Real.sqrt 5,
        phiAlphaField.mul_mem cAlphaReal_mem_phiAlphaField sqrt_five_mem_phiAlphaField⟩,
      ⟨α, supergoldenRatio_mem_phiAlphaField⟩, ⟨φ, goldenRatio_mem_phiAlphaField⟩]
  let b : Fin 3 → ℤ := ![1, (m : ℤ) + 3, -(r : ℤ)]
  have hη_pos : ∀ i : Fin 3, 0 < (η i : ℝ) := fun i ↦ by
    fin_cases i; exacts [mul_pos hc_pos hs5_pos, Real.supergoldenRatio_pos, hφ_pos]
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ)) = lambdaFib r m := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]; simp [η, b, lambdaFib]; rfl
  let B : ℝ := 2 * (r : ℝ)
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := fun i ↦ by
    fin_cases i
    · dsimp [b, B]; norm_num; linarith
    · dsimp [b, B]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm3_le
    · dsimp [b, B]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  let A : Fin 3 → ℝ := ![11.77, 0.765, 1.444]
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ phiAlphaField : ℝ) * NumberField.absLogHeight₁ (η i : ℝ))
        (max |Real.log (η i : ℝ)| 0.16) ≤ A i := by
    rw [finrank_phiAlphaField_eq, Nat.cast_ofNat]; intro i; fin_cases i
    · change max (6 * NumberField.absLogHeight₁ (cAlphaReal * Real.sqrt 5))
          (max |Real.log (cAlphaReal * Real.sqrt 5)| 0.16) ≤ 11.77
      have hmul := absLogHeight₁_mul_le_phiAlphaField
        ⟨cAlphaReal, cAlphaReal_mem_phiAlphaField⟩ ⟨Real.sqrt 5, sqrt_five_mem_phiAlphaField⟩
      rw [absLogHeight₁_cAlphaReal, absLogHeight₁_sqrt_five] at hmul
      have hlog31 : Real.log 31 ≤ 5 * Real.log 2 := by
        have h := Real.log_le_log (by norm_num) (by norm_num : (31 : ℝ) ≤ 2 ^ 5)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hlog_le : |Real.log (cAlphaReal * Real.sqrt 5)| ≤ 11.77 := by
        rw [abs_of_neg (Real.log_neg (mul_pos hc_pos hs5_pos)
          (by nlinarith [cAlphaReal_lt_one_fifth]))]
        have h1 := Real.log_lt_log (by norm_num)
          (by nlinarith [one_sixth_lt_cAlphaReal] : (1 : ℝ) / 3 < cAlphaReal * Real.sqrt 5)
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
        linarith [Real.log_three_lt_d9]
      exact max_le (by linarith [hmul, hlog31, Real.log_two_lt_d9, Real.log_five_lt_d9])
        (max_le hlog_le (by norm_num))
    · change max (6 * NumberField.absLogHeight₁ α) (max |Real.log α| 0.16) ≤ 0.765
      rw [absLogHeight₁_supergoldenRatio, abs_of_pos (Real.log_pos Real.one_lt_supergoldenRatio)]
      have h := lt_logAlpha_hi; rw [logAlpha_hi_def] at h
      exact max_le (by linarith) (max_le (by linarith) (by norm_num))
    · change max (6 * NumberField.absLogHeight₁ φ) (max |Real.log φ| 0.16) ≤ 1.444
      rw [absLogHeight₁_goldenRatio, abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]
      have h := lt_logPhi_hi; rw [logPhi_hi_def] at h
      exact max_le (by linarith) (max_le (by linarith) (by norm_num))
  have hub : |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ))| ≤ 1.2 * φ ^ (-(r : ℝ)) := by
    rw [hΛ_eq]
    have hlt := abs_lambdaFib_lt hr hsol
    rw [← Real.rpow_intCast φ (-(r : ℤ)), Int.cast_neg, Int.cast_natCast] at hlt; exact hlt.le
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev phiAlphaField hη_pos
    (hΛ_eq ▸ lambdaFib_ne_zero hr) hB hA (by norm_num : (0 : ℝ) < 1.2) hφ_pos hub
  rw [finrank_phiAlphaField_eq, PaperLib.Real.matveevLowerBoundRHS_def, Fin.prod_univ_three] at hmat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.cast_ofNat, A] at hmat
  have hrpow45 : (3 : ℝ) ^ (4.5 : ℝ) < 81 * 1.7321 := by
    have hsqrt3 : Real.sqrt 3 < 1.7321 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7321)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (4.5 : ℝ) = (9 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, show (3 : ℝ) ^ 9 = 81 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; linarith
  have hlog6 : 1 + Real.log 6 < 2.792 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlogB_nn : 0 ≤ 1 + Real.log B := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ B by dsimp [B]; linarith)]
  have hC_bound :
      1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) * (1 + Real.log B) *
        (11.77 * 0.765 * 1.444) ≤ 1.88e14 * (1 + Real.log B) := by
    have hpos2 : 0 ≤ 1 + Real.log 6 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]
    have hmul : (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log 6) ≤ (81 * 1.7321) * 2.792 :=
      mul_le_mul hrpow45.le hlog6.le hpos2 (by norm_num)
    have h1 : 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) *
        (11.77 * 0.765 * 1.444) ≤ 1.88e14 := by nlinarith
    nlinarith
  have hlogB_tan : 1 + Real.log B ≤ 37.54 + (r : ℝ) / 1e16 := by
    have hsplit : Real.log (2 * (r : ℝ)) = Real.log (2e16 : ℝ) + Real.log ((r : ℝ) / 1e16) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have htan := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (r : ℝ) / 1e16 by positivity)
    have h2e16 : Real.log (2e16 : ℝ) < 37.54 := by
      rw [show (2e16 : ℝ) = 2 ^ 17 * 5 ^ 16 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    dsimp [B]; linarith
  have hlog12 : Real.log 1.2 ≤ 0.2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.2)]
  have hlogφ_gt : (0.4812 : ℝ) < Real.log φ := by
    have h := logPhi_lo_lt; rw [logPhi_lo_def] at h; linarith
  have hr_ltR : (r : ℝ) < 2e16 := by
    have h1 := mul_lt_mul_of_pos_left hlogφ_gt (by positivity : (0 : ℝ) < r); linarith
  exact_mod_cast (show (m : ℝ) < ((3 * 10 ^ 16 : ℕ) : ℝ) by push_cast; linarith)

private lemma fibTau_distInt_le :
    Real.distInt (Real.log Real.supergoldenRatio / Real.log Real.goldenRatio *
        (233476114812168621 : ℕ)) ≤ 13 / 10 ^ 19 := by
  set τ : ℝ := Real.log Real.supergoldenRatio / Real.log Real.goldenRatio
  set q : ℕ := 233476114812168621; set p : ℤ := 185459069998791928
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hτ_lo : (794338513590538485705576714443146629 / 10 ^ 36 : ℝ) ≤ τ := by
    rw [le_div_iff₀ hlogφ_pos]
    have hq : (794338513590538485705576714443146629 / 10 ^ 36 : ℝ) * (logPhi_hi : ℝ) ≤
        (logAlpha_lo : ℝ) := by rw [logPhi_hi_def, logAlpha_lo_def]; push_cast; norm_num
    exact (mul_le_mul_of_nonneg_left lt_logPhi_hi.le (by norm_num)).trans
      (hq.trans logAlpha_lo_lt.le)
  have hτ_hi : τ ≤ (794338513590538485705576714443146630 / 10 ^ 36 : ℝ) := by
    rw [div_le_iff₀ hlogφ_pos]
    have hq : (logAlpha_hi : ℝ) ≤
        (794338513590538485705576714443146630 / 10 ^ 36 : ℝ) * (logPhi_lo : ℝ) := by
      rw [logPhi_lo_def, logAlpha_hi_def]; push_cast; norm_num
    exact (lt_logAlpha_hi.le.trans hq).trans
      (mul_le_mul_of_nonneg_left logPhi_lo_lt.le (by norm_num))
  have h1 := mul_le_mul_of_nonneg_right hτ_lo (by positivity : (0 : ℝ) ≤ (q : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hτ_hi (by positivity : (0 : ℝ) ≤ (q : ℝ))
  have hlo : -(13 / 10 ^ 19 : ℝ) ≤
      (794338513590538485705576714443146629 / 10 ^ 36 : ℝ) * (q : ℝ) - (p : ℝ) := by
    dsimp [q, p]; norm_num
  have hhi : (794338513590538485705576714443146630 / 10 ^ 36 : ℝ) * (q : ℝ) - (p : ℝ) ≤
      (13 / 10 ^ 19 : ℝ) := by dsimp [q, p]; norm_num
  exact (Real.distInt_le_abs_sub_int (τ * (q : ℝ)) p).trans
    (abs_le.mpr ⟨by linarith [hlo, h1], by linarith [hhi, h2]⟩)

private lemma fibMu_distInt_ge :
    (484 / 1000 : ℝ) ≤
      Real.distInt (Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * Real.sqrt 5) /
        Real.log Real.goldenRatio * (233476114812168621 : ℕ)) := by
  set α : ℝ := Real.supergoldenRatio; set x : ℝ := (α ^ 2 - 2) / 5
  have hx_lo_rat : (2957980714095747080 / 10 ^ 20 : ℝ) ≤ x :=
    (show (2957980714095747080 / 10 ^ 20 : ℝ) ≤ ((alpha_lo : ℝ) ^ 2 - 2) / 5 by
      rw [alpha_lo_def]; push_cast; norm_num).trans
      (div_le_div_of_nonneg_right (sub_le_sub_right
        (pow_le_pow_left₀ (by rw [alpha_lo_def]; norm_num) alpha_lo_lt.le 2) 2) (by norm_num))
  have hx_hi_rat : x ≤ (2957980714095747081 / 10 ^ 20 : ℝ) :=
    (div_le_div_of_nonneg_right (sub_le_sub_right
      (pow_le_pow_left₀ Real.supergoldenRatio_pos.le lt_alpha_hi.le 2) 2) (by norm_num)).trans
      (by rw [alpha_hi_def]; push_cast; norm_num)
  have h1x_pos : 0 < 1 + x :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_trans (by norm_num) hx_lo_rat)
  have hl1p_lo : (2915076477349812839 / 10 ^ 20 : ℝ) ≤ Real.log (1 + x) := by
    let xLo : ℚ := mkRat 2957980714095747080 (10 ^ 20)
    have hxLo_eq : (xLo : ℝ) = 2957980714095747080 / 10 ^ 20 := by
      dsimp [xLo]; rw [Rat.mkRat_eq_div]; push_cast; norm_num
    have hser := logOneAddLower_le_log (N := 6) (x := xLo)
      (by dsimp [xLo]; rw [Rat.mkRat_eq_div]; norm_num)
    exact (show (2915076477349812839 / 10 ^ 20 : ℝ) ≤ (logOneAddLower 6 xLo : ℝ) by
        rw [logOneAddLower_def]; dsimp [xLo]; rw [Rat.mkRat_eq_div]
        push_cast; norm_num [Finset.sum_range_succ]).trans
      (hser.trans (Real.log_le_log (by rw [hxLo_eq]; norm_num)
        (add_le_add le_rfl (hxLo_eq.symm ▸ hx_lo_rat))))
  have hl1p_hi : Real.log (1 + x) ≤ (2915076477349812841 / 10 ^ 20 : ℝ) := by
    let xHi : ℚ := mkRat 2957980714095747081 (10 ^ 20)
    have hxHi_eq : (xHi : ℝ) = 2957980714095747081 / 10 ^ 20 := by
      dsimp [xHi]; rw [Rat.mkRat_eq_div]; push_cast; norm_num
    have hser := log_le_logOneAddUpper (N := 6) (x := xHi)
      (by dsimp [xHi]; rw [Rat.mkRat_eq_div]; norm_num)
    have hmono := Real.log_le_log h1x_pos (add_le_add le_rfl (hxHi_eq.symm ▸ hx_hi_rat))
    exact (hmono.trans hser).trans (by
      rw [logOneAddUpper_def]; dsimp [xHi]; rw [Rat.mkRat_eq_div]
      push_cast; norm_num [Finset.sum_range_succ])
  have hlogu_eq : Real.log (α ^ 3 * cAlphaReal * Real.sqrt 5) =
      3 * Real.log α - Real.log 5 / 2 - Real.log (1 + x) := by
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hu_eq : α ^ 3 * cAlphaReal * Real.sqrt 5 = α ^ 3 / (Real.sqrt 5 * (1 + x)) := by
      have h1x : 5 * (1 + x) = α ^ 3 + 2 := by
        dsimp [x]; linear_combination -Real.supergoldenRatio_cube
      have hden_ne : α ^ 3 + 2 ≠ 0 := by positivity [Real.supergoldenRatio_pos]
      rw [cAlphaReal_def, ← h1x]; field_simp [hs5_pos.ne', h1x_pos.ne', hden_ne]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hu_eq, Real.log_div (pow_ne_zero 3 Real.supergoldenRatio_ne_zero)
        (mul_pos hs5_pos h1x_pos).ne', Real.log_pow, Real.log_mul hs5_pos.ne' h1x_pos.ne',
      Real.log_sqrt (by norm_num)]
    push_cast; ring
  set μ : ℝ := Real.log (α ^ 3 * cAlphaReal * Real.sqrt 5) / Real.log Real.goldenRatio
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hμ_lo : (65016177956725549041 / 10 ^ 20 : ℝ) ≤ μ := by
    rw [le_div_iff₀ hlogφ_pos, hlogu_eq]
    have hq : (65016177956725549041 / 10 ^ 20 : ℝ) * (logPhi_hi : ℝ) ≤
        3 * (logAlpha_lo : ℝ) - (log5_hi : ℝ) / 2 - (2915076477349812841 / 10 ^ 20 : ℝ) := by
      rw [logPhi_hi_def, logAlpha_lo_def, log5_hi_def]; push_cast; norm_num
    exact (mul_le_mul_of_nonneg_left lt_logPhi_hi.le (by norm_num)).trans
      (hq.trans (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left logAlpha_lo_lt.le (by norm_num))
        (div_le_div_of_nonneg_right lt_log5_hi.le (by norm_num))) hl1p_hi))
  have hμ_hi : μ ≤ (65016177956725549046 / 10 ^ 20 : ℝ) := by
    rw [div_le_iff₀ hlogφ_pos, hlogu_eq]
    have hq : 3 * (logAlpha_hi : ℝ) - (log5_lo : ℝ) / 2 - (2915076477349812839 / 10 ^ 20 : ℝ) ≤
        (65016177956725549046 / 10 ^ 20 : ℝ) * (logPhi_lo : ℝ) := by
      rw [logPhi_lo_def, logAlpha_hi_def, log5_lo_def]; push_cast; norm_num
    exact ((sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left lt_logAlpha_hi.le (by norm_num))
        (div_le_div_of_nonneg_right log5_lo_lt.le (by norm_num))) hl1p_lo).trans hq).trans
      (mul_le_mul_of_nonneg_left logPhi_lo_lt.le (by norm_num))
  set q : ℕ := 233476114812168621; set m₀ : ℤ := 151797246292728409
  have hmq_lo : (m₀ : ℝ) + 484 / 1000 ≤ μ * (q : ℝ) :=
    (show (m₀ : ℝ) + 484 / 1000 ≤ (65016177956725549041 / 10 ^ 20 : ℝ) * (q : ℝ) by
      dsimp [q, m₀]; norm_num).trans (mul_le_mul_of_nonneg_right hμ_lo (by positivity))
  have hmq_hi : μ * (q : ℝ) ≤ (m₀ : ℝ) + 1 / 2 :=
    (mul_le_mul_of_nonneg_right hμ_hi (by positivity)).trans
      (show (65016177956725549046 / 10 ^ 20 : ℝ) * (q : ℝ) ≤ (m₀ : ℝ) + 1 / 2 by
        dsimp [q, m₀]; norm_num)
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (μ * (q : ℝ))
  rw [hk]
  rcases le_or_gt k m₀ with hle | hgt
  · exact (le_sub_iff_add_le'.mpr
      ((add_le_add (by exact_mod_cast hle : (k : ℝ) ≤ (m₀ : ℝ)) le_rfl).trans hmq_lo)).trans
      (le_abs_self _)
  · have hgeR : (m₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m₀ + 1 ≤ k)
    refine (?_ : (484 / 1000 : ℝ) ≤ -(μ * (q : ℝ) - (k : ℝ))).trans (neg_le_abs _)
    rw [neg_sub, le_sub_iff_add_le]
    exact ((add_le_add le_rfl hmq_hi).trans (by
      rw [show (484 / 1000 : ℝ) + ((m₀ : ℝ) + 1 / 2) = (m₀ : ℝ) + (484 / 1000 + 1 / 2) by ring]
      exact add_le_add le_rfl (by norm_num))).trans hgeR

/-- No odd-index Fibonacci number $F_{2n - 1}$ with $n \ge 5$ belongs to Narayana's cows sequence
(Section 3, lines 237–240 of `arXiv:2307.03919v1`). -/
theorem fib_odd_ne_narayana {n m : ℕ} (hn : 5 ≤ n) :
    Nat.fib (2 * n - 1) ≠ narayana m := by
  rcases le_or_gt n 44 with hn44 | hn45
  · exact fib_odd_ne_narayana_small hn hn44
  · intro hsol
    set r : ℕ := 2 * n - 1
    have hr88 : 88 ≤ r := by omega
    have hm_lt := matveev_bound_fib_narayana hr88 hsol
    set φ : ℝ := Real.goldenRatio; set α : ℝ := Real.supergoldenRatio
    have hφ_pos : 0 < φ := Real.goldenRatio_pos
    have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    set Γ : ℝ := (m : ℝ) * Real.log α - (r : ℝ) * Real.log φ +
      Real.log (α ^ 3 * cAlphaReal * Real.sqrt 5)
    have hexp_eq : Real.exp Γ - 1 = lambdaFib r m := by
      dsimp [Γ, lambdaFib]
      rw [Real.exp_add, Real.exp_sub,
        Real.exp_log (mul_pos (mul_pos (pow_pos Real.supergoldenRatio_pos 3) hc_pos) hs5_pos),
        mul_comm (m : ℝ), Real.exp_mul, Real.exp_log Real.supergoldenRatio_pos, Real.rpow_natCast,
        mul_comm (r : ℝ), Real.exp_mul, Real.exp_log hφ_pos, Real.rpow_natCast,
        show Real.supergoldenRatio ^ (m + 3 : ℤ) = α ^ 3 * α ^ m by
          change α ^ (m + 3 : ℤ) = α ^ 3 * α ^ m
          rw [show (m + 3 : ℤ) = ((3 + m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_add],
        show Real.goldenRatio ^ (-(r : ℤ)) = (φ ^ r)⁻¹ by
          change φ ^ (-(r : ℤ)) = (φ ^ r)⁻¹; rw [zpow_neg, zpow_natCast], div_eq_mul_inv]
      ring
    have habs_exp : |Real.exp Γ - 1| < 1.2 * φ ^ (-(r : ℤ)) :=
      hexp_eq ▸ abs_lambdaFib_lt hr88 hsol
    have hb_le : 1.2 * φ ^ (-(r : ℤ)) ≤ 0.1 := by
      have h32 : (3 : ℝ) / 2 < φ := by have h := phi_lo_lt; rw [phi_lo_def] at h; linarith
      have hp : ((3 : ℝ) / 2) ^ 88 < φ ^ 88 := pow_lt_pow_left₀ h32 (by norm_num) (by omega)
      have hp_r : (12 : ℝ) < φ ^ r :=
        (by linarith [show (12 : ℝ) < ((3 : ℝ) / 2) ^ 88 by norm_num] : (12 : ℝ) < φ ^ 88).trans_le
          (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hr88)
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hφ_pos r)]; linarith
    have hdeWeger := abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt
      (a := 0.1) (by norm_num) (by norm_num) habs_exp hb_le
    have hlog09 : -Real.log (1 - 0.1) < 0.112 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      have h9 : Real.log (1 - (0.1 : ℝ)) = Real.log 9 - Real.log 10 := by
        rw [show (1 - (0.1 : ℝ)) = 9 / 10 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      linarith
    have hΓ_lt : |Γ| < 1.35 * φ ^ (-(r : ℤ)) := by
      have hcoeff : (-Real.log (1 - 0.1) / 0.1) * 1.2 < 1.35 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; linarith
      calc |Γ| < (-Real.log (1 - 0.1) / 0.1) * (1.2 * φ ^ (-(r : ℤ))) := hdeWeger
        _ = ((-Real.log (1 - 0.1) / 0.1) * 1.2) * φ ^ (-(r : ℤ)) := by ring
        _ < 1.35 * φ ^ (-(r : ℤ)) := mul_lt_mul_of_pos_right hcoeff (zpow_pos hφ_pos _)
    have hlogφ_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
    have hlogφ_gt : (0.48 : ℝ) < Real.log φ := by
      have h := logPhi_lo_lt; rw [logPhi_lo_def] at h; linarith
    set τ : ℝ := Real.log α / Real.log φ
    set μ : ℝ := Real.log (α ^ 3 * cAlphaReal * Real.sqrt 5) / Real.log φ
    have hlin_lt : |((m : ℤ) : ℝ) * τ - ((r : ℤ) : ℝ) + μ| < 3 * φ ^ (-(r : ℝ)) := by
      rw [show ((m : ℤ) : ℝ) * τ - ((r : ℤ) : ℝ) + μ = Γ / Real.log φ by
          dsimp [τ, μ, Γ]; push_cast; field_simp [hlogφ_pos.ne'],
        abs_div, abs_of_pos hlogφ_pos, div_lt_iff₀ hlogφ_pos,
        show φ ^ (-(r : ℝ)) = φ ^ (-(r : ℤ)) by
          rw [← Real.rpow_intCast φ (-(r : ℤ)), Int.cast_neg, Int.cast_natCast]]
      nlinarith [abs_nonneg Γ, zpow_pos hφ_pos (-(r : ℤ))]
    set q : ℕ := 233476114812168621
    have hεle : (44 / 100 : ℝ) ≤
        Real.distInt (μ * (q : ℕ)) - (3 * 10 ^ 16 : ℝ) * Real.distInt (τ * (q : ℕ)) := by
      linarith [fibMu_distInt_ge, fibTau_distInt_le]
    have ht : Real.log (3 * (q : ℝ) / (44 / 100 : ℝ)) / Real.log φ ≤ (r : ℝ) := by
      rw [div_le_iff₀ hlogφ_pos]
      have hφ1618 : (1618 / 1000 : ℝ) < φ := by have h := phi_lo_lt; rw [phi_lo_def] at h; linarith
      have hlog := Real.log_le_log (by dsimp [q]; positivity)
        (((show 3 * (q : ℝ) / (44 / 100 : ℝ) ≤ (1618 / 1000 : ℝ) ^ 88 by dsimp [q]; norm_num).trans
          (pow_le_pow_left₀ (by norm_num) hφ1618.le 88)).trans
          (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hr88))
      rwa [Real.log_pow] at hlog
    exact dujella_petho_of_rat (A := 3) (C := φ) (τ := τ) (μ := μ)
      (M := 3 * 10 ^ 16) (ε := 44 / 100) (t := (r : ℝ)) (q := q)
      (by norm_num) Real.one_lt_goldenRatio (by dsimp [q]; omega) (by norm_num) hεle
      (r := (m : ℤ)) (s := (r : ℤ)) (Int.natCast_nonneg m)
      (by exact_mod_cast hm_lt.le) ht hlin_lt

/-- In the mid-range $5 \le n \le k + 1$ ($k \ge 2$), the $k$-generalized Pell sequence and
Narayana's cows sequence have no common terms: $P_n^{(k)} \ne N_m$ (Section 3, lines 235–240 of
`arXiv:2307.03919v1`). -/
theorem no_solution_mid_range {k n m : ℕ} (hk : 2 ≤ k) (hn5 : 5 ≤ n) (hnk : n ≤ k + 1) :
    Int.kPellStdSeq k n ≠ (narayana m : ℤ) := by
  rw [kPellStdSeq_eq_fib hk (by omega) hnk]
  exact_mod_cast fib_odd_ne_narayana hn5

end

end Papers.arxiv_2307_03919
