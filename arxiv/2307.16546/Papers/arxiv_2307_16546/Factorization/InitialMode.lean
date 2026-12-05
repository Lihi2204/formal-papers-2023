module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16546.Factorization.DarbouxDecomp

/-!
# Initial Vertical Darboux Operation Mode of the Closed 4RC Linkage

This module formalizes the double-angle identity for `P4Poly` (`P4Poly_evalPoly_sq_eq_smul`) and
the initial vertical Darboux operation mode (`verticalDarboux_initial_operation_mode`) of every
five-factor vertical Darboux factorization from Section 3.1 of Johannes Siegele and Martin Pfurner,
*An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.P4Poly_evalPoly_sq_eq_smul`
* `Papers.arxiv_2307_16546.verticalDarboux_initial_operation_mode`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FacHelpers

/-! ### 6. Initial vertical Darboux operation mode of the closed 4RC linkage -/

private lemma real_smul_eq_algebraMap_mul (r : ℝ) (x : ℍ[ℝ[ε]]) :
    r • x = algebraMap ℝ ℍ[ℝ[ε]] r * x := by
  rw [algebraMap_real_eq_dqMk]
  nth_rw 2 [eq_dqMk x]
  rw [dqMk_mul]
  apply dq_ext
  · rw [fst_dualNumberEquiv_dqMk, eq_dqMk x]
    apply QuaternionAlgebra.ext <;> simp [dqMk_def, TrivSqZeroExt.fst_smul]
  · rw [snd_dualNumberEquiv_dqMk, eq_dqMk x]
    apply QuaternionAlgebra.ext <;> simp [dqMk_def, TrivSqZeroExt.snd_smul]

private lemma mul_real_smul_comm (r : ℝ) (x y : ℍ[ℝ[ε]]) :
    x * (r • y) = r • (x * y) := by
  rw [real_smul_eq_algebraMap_mul, real_smul_eq_algebraMap_mul, ← mul_assoc,
    ← Algebra.commutes r x, mul_assoc]

/-- Double-angle identity for the repeated revolute joint `P₄`: for every `t ≠ 0`,
`(P₄(t))^2 = (2 * t) • P₄((t^2 - 1) / (2 * t))`. -/
theorem P4Poly_evalPoly_sq_eq_smul (q₁ q₂ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    evalPoly (P4Poly q₁ q₂) t ^ 2 =
      (2 * t) • evalPoly (P4Poly q₁ q₂) ((t ^ 2 - 1) / (2 * t)) := by
  have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
  rw [evalPoly_P4Poly, evalPoly_P4Poly, real_smul_eq_algebraMap_mul, algebraMap_real_eq_dqMk, sq,
    dqMk_mul, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [h2t]; ring

private lemma studyActAffine_smul_real {κ : ℝ} (hκ : κ ≠ 0) (M : ℍ[ℝ[ε]])
    (x : EuclideanSpace ℝ (Fin 3)) :
    studyActAffine (κ • M) x = studyActAffine M x := by
  rw [real_smul_eq_algebraMap_mul, algebraMap_real_eq_dqMk, eq_dqMk M, dqMk_mul,
    studyActAffine_def, studyActAffine_def]
  simp only [fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk, zero_mul, add_zero, sub_zero]
  set p := (Quaternion.dualNumberEquiv M).fst
  set d := (Quaternion.dualNumberEquiv M).snd
  have hp_eq : (⟨κ * p.re, κ * p.imI, κ * p.imJ, κ * p.imK⟩ : ℍ[ℝ]) = κ • p := by
    apply QuaternionAlgebra.ext <;> rfl
  have hd_eq : (⟨κ * d.re, κ * d.imI, κ * d.imJ, κ * d.imK⟩ : ℍ[ℝ]) = κ • d := by
    apply QuaternionAlgebra.ext <;> rfl
  have hp_eta : (⟨p.re, p.imI, p.imJ, p.imK⟩ : ℍ[ℝ]) = p := by
    apply QuaternionAlgebra.ext <;> rfl
  have hd_eta : (⟨d.re, d.imI, d.imJ, d.imK⟩ : ℍ[ℝ]) = d := by
    apply QuaternionAlgebra.ext <;> rfl
  rw [hp_eq, hd_eq, hp_eta, hd_eta]
  have hnorm_smul : normSq (κ • p) = κ ^ 2 * normSq p := by
    rw [normSq_def', normSq_def']
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
    ring
  have hrot_smul : rotateVec (κ • p) x = κ ^ 2 • rotateVec p x := by
    rw [rotateVec_def, rotateVec_def, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, smul_smul, vecPart_smul, sq]
  have htr_smul : (κ • p * star (κ • d) - κ • d * star (κ • p)).vecPart =
      κ ^ 2 • (p * star d - d * star p).vecPart := by
    rw [Quaternion.star_smul, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, ← smul_sub, vecPart_smul, sq]
  have hcancel : (κ ^ 2 * normSq p)⁻¹ * κ ^ 2 = (normSq p)⁻¹ := by
    have hk2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
    rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk2, one_mul]
  rw [hnorm_smul, hrot_smul, htr_smul, ← smul_add, smul_smul, hcancel]

/-- Every 5-factor vertical Darboux factorization `(X^2 + 1) * M = P₁ P₂ P₃ P₄^2` with
`P₄ = P4Poly q₁ q₂` gives rise to a closed 4RC linkage admitting the prescribed vertical Darboux
motion `M` as an operation mode: for all `t ≠ 0`, setting `v₁ = v₂ = v₃ = t`,
`v₄ = (t^2 - 1) / (2 * t)`, `τ = -t`, and `s = -(b * t - c) / (t^2 + 1)` makes the 4R coupler
displacement proportional to `evalPoly (verticalDarbouxPoly b c) t` (hence identical under
`studyActAffine`) and satisfies `FirstClosureCondition` on the closed 4RC chain. -/
theorem verticalDarboux_initial_operation_mode {b c q₁ q₂ : ℝ}
    {P₁ P₂ P₃ : Polynomial ℍ[ℝ[ε]]}
    (hfac : ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly b c =
      P₁ * P₂ * P₃ * P4Poly q₁ q₂ ^ 2)
    {t : ℝ} (ht : t ≠ 0) :
    let v₄ := (t ^ 2 - 1) / (2 * t)
    let s := -(b * t - c) / (t ^ 2 + 1)
    (2 * t) • couplerEval P₁ P₂ P₃ (P4Poly q₁ q₂) t t t v₄ =
      (t ^ 2 + 1) • evalPoly (verticalDarbouxPoly b c) t ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      studyActAffine (couplerEval P₁ P₂ P₃ (P4Poly q₁ q₂) t t t v₄) x =
        studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x) ∧
    FirstClosureCondition (chainEval P₁ P₂ P₃ (P4Poly q₁ q₂) t t t v₄ (-t) s) := by
  have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
  have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
  dsimp only
  have hcoup : (2 * t) • couplerEval P₁ P₂ P₃ (P4Poly q₁ q₂) t t t ((t ^ 2 - 1) / (2 * t)) =
      (t ^ 2 + 1) • evalPoly (verticalDarbouxPoly b c) t := by
    have he := congrArg (fun P ↦ evalPoly P t) hfac
    simp only [evalPoly_mul, evalPoly_pow, evalPoly_map_algebraMap, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← real_smul_eq_algebraMap_mul] at he
    rw [couplerEval_def, ← mul_real_smul_comm, ← P4Poly_evalPoly_sq_eq_smul q₁ q₂ ht, ← he]
  have hscalar : couplerEval P₁ P₂ P₃ (P4Poly q₁ q₂) t t t ((t ^ 2 - 1) / (2 * t)) =
      ((t ^ 2 + 1) / (2 * t)) • evalPoly (verticalDarbouxPoly b c) t := by
    rw [eq_comm, div_eq_inv_mul, mul_smul, inv_smul_eq_iff₀ h2t, hcoup]
  refine ⟨hcoup, ?_, ?_⟩
  · intro x
    rw [hscalar]
    exact studyActAffine_smul_real (div_ne_zero ht2 h2t) _ x
  · rw [chainEval_def, hscalar, real_smul_eq_algebraMap_mul, mul_assoc,
      firstClosureCondition_iff_exists_algebraMap]
    refine ⟨-((t ^ 2 + 1) / (2 * t) * (t ^ 2 + 1) ^ 2), ?_⟩
    rw [evalPoly_verticalDarbouxPoly, cJointElem_eq_dqMk, algebraMap_real_eq_dqMk,
      algebraMap_real_eq_dqMk, dqMk_mul, dqMk_mul, dqMk_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp [ht2, h2t]; ring

end Papers.arxiv_2307_16546
