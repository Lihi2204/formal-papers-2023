module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calum Robson, "Self-Dual Maxwell Fields
   from Clifford Analysis", arXiv:2308.01736, https://arxiv.org/abs/2308.01736, DOI:
   https://doi.org/10.1007/s00006-024-01368-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01736.SpacetimeEven
public import Papers.arxiv_2308_01736.SpacetimeOdd

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 3.2 Errata Counterexamples and Section 4 Combined Multivector Synthesis in `Cℓ(3, 1)`

Formalization of the Section 3.2 algebraic/analytic errata counterexamples and Section 4
(`Conclusion and Further Work`) full five-grade synthesis of C. J. Robson, *Self-Dual Maxwell Fields
from Clifford Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras* (2025) 35:7):

1. **Section 3.2 source discrepancy counterexamples**:
   - `counterexample_sec3_spinor_half_log_factor`: concrete `Cℓ(3, 1)` Hestenes spinor witness
     with `∂ ϕ = 0` where `∂(ln ρ)(0) = 2 e₀ ≠ e₀ = -∂ · (θ / 2)(0)`, refuting the missing `1/2`
     factor on `ln(ρ)` in line 419 of `CliffordMaxwell.tex`.
   - `counterexample_sec3_noncommuting_bivector_exp`: concrete `Cℓ(3, 1)` witness with
     `θ(x) = x₀ (e₀ e₁) + x₂ (e₁ e₂)` where `(1 / 2) • θ` is monogenic yet
     `∂(exp(θ / 2))(π e₀) = -(1 / 2) e₀ - π⁻¹ e₁ ≠ 0`, refuting the unconditional commuting-exponent
     derivative rule in lines 411 and 415 of `CliffordMaxwell.tex`.
2. **Section 4 combined multivector synthesis in `Cℓ(3, 1)`**:
   - `isMonogenic_combined_multivector_iff` and `isMonogenic_combined_multivector_iff_ccr`: full
     five-grade decoupling `z = (1/2) ln(ρ) + f₁ + θ/2 + g₁ I⁻¹ + B I` into simultaneous massless
     Dirac (`∂ ϕ = 0`) and odd-sector Maxwell/CCR equations (`∂ · f₁ = 0`, `∂ · g₁ = 0`,
     `∂ ∧ f₁ = -(∂ ∧ g₁) I⁻¹`).
   - `exists_monogenic_combined_multivector_all_grades_nonzero`: smooth (`ContDiff ℝ ⊤`)
     non-degenerate witness in `Cℓ(3, 1)` satisfying both `∂ z = 0` and `∂ ϕ = 0` with every grade
     projection `⟨z(0)⟩ₖ` (`0 ≤ k ≤ 4`) simultaneously nonzero.

## Main declarations

- `counterexample_sec3_spinor_half_log_factor`
- `counterexample_sec3_noncommuting_bivector_exp`
- `isMonogenic_combined_multivector_iff`
- `isMonogenic_combined_multivector_iff_ccr`
- `exists_monogenic_combined_multivector_all_grades_nonzero`

## Source correspondence

- `CliffordMaxwell.tex`:
  - Section 3.2 (lines 411, 415, 419): `counterexample_sec3_spinor_half_log_factor`,
    `counterexample_sec3_noncommuting_bivector_exp`.
  - Section 4 (lines 427–436): `isMonogenic_combined_multivector_iff`,
    `isMonogenic_combined_multivector_iff_ccr`,
    `exists_monogenic_combined_multivector_all_grades_nonzero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. Section 3.2 Source Discrepancy Counterexamples -/

section SectionThreeErrata

private lemma bivector_stdVec_mem_gradeSubmodule_two {i j : Fin (3 + 1)} (hij : i < j) :
    stdVec 3 1 i * stdVec 3 1 j ∈ gradeSubmodule (realCliffordForm 3 1) 2 := by
  have hcard : ({i, j} : Finset (Fin (3 + 1))).card = 2 := Finset.card_pair hij.ne
  have hb : basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) {i, j} =
      stdVec 3 1 i * stdVec 3 1 j := by
    rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1)
        (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hij),
      basis_singleton, Pi.basisFun_apply, Pi.basisFun_apply, stdVec_def, stdVec_def]
  rw [← hb, ← hcard]
  exact basis_mem_gradeSubmodule {i, j}

private lemma sum_fderiv_coord_recipVec (j : Fin (3 + 1)) (x : Fin (3 + 1) → ℝ) :
    (∑ i : Fin (3 + 1),
      fderiv ℝ (fun y : Fin (3 + 1) → ℝ ↦ y j) x (Pi.single i 1) • stdRecipVec 3 1 i) =
    stdRecipVec 3 1 j := by
  rw [Finset.sum_eq_single j]
  · rw [fderiv_coord_single, Pi.single_eq_same, one_smul]
  · intro i _ hij
    rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private lemma sum_fderiv_coord_recipVec_vecDot (j : Fin (3 + 1)) (x : Fin (3 + 1) → ℝ)
    (B : CliffordAlgebra (realCliffordForm 3 1)) :
    (∑ i : Fin (3 + 1),
      fderiv ℝ (fun y : Fin (3 + 1) → ℝ ↦ y j) x (Pi.single i 1) •
        vecDot (realCliffordForm 3 1) (recipVec 3 1 i) B) =
    vecDot (realCliffordForm 3 1) (recipVec 3 1 j) B := by
  rw [Finset.sum_eq_single j]
  · rw [fderiv_coord_single, Pi.single_eq_same, one_smul]
  · intro i _ hij
    rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private lemma sum_fderiv_coord_recipVec_vecWedge (j : Fin (3 + 1)) (x : Fin (3 + 1) → ℝ)
    (B : CliffordAlgebra (realCliffordForm 3 1)) :
    (∑ i : Fin (3 + 1),
      fderiv ℝ (fun y : Fin (3 + 1) → ℝ ↦ y j) x (Pi.single i 1) •
        vecWedge (realCliffordForm 3 1) (recipVec 3 1 i) B) =
    vecWedge (realCliffordForm 3 1) (recipVec 3 1 j) B := by
  rw [Finset.sum_eq_single j]
  · rw [fderiv_coord_single, Pi.single_eq_same, one_smul]
  · intro i _ hij
    rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private lemma fderiv_apply_eq_deriv_comp_add_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ v : E} {d : F}
    (hf : DifferentiableAt ℝ f x₀)
    (hline : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • v)) d 0) :
    fderiv ℝ f x₀ v = d := by
  have harg : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hf0 : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • v)) (fderiv ℝ f x₀ v) 0 := by
    simpa only [Function.comp_def] using hf0.comp_hasDerivAt 0 harg
  exact hcomp.unique hline

private lemma even_linear_shift_ccr_aux (c₀ c₁ cB : ℝ) :
    let ρ : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.exp (2 * (x 0 + c₀))
    let B : (Fin 4 → ℝ) → ℝ := fun _ ↦ cB
    let θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
      fun x ↦ (2 * (x 1 + c₁)) • (stdVec 3 1 0 * stdVec 3 1 1)
    (∀ x, vecDeriv 3 1
        (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * Real.log (ρ y))) x =
      -vecDerivDot 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x) ∧
    (∀ x, vecDerivWedge 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x =
      -vecDerivDot 3 1 (fun y ↦ B y • realPseudoscalar 3 1) x) := by
  intro ρ B θ
  have hθ : Differentiable ℝ θ :=
    (((differentiable_apply 1).add_const c₁).const_mul 2).smul_const
      (stdVec 3 1 0 * stdVec 3 1 1)
  have hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2 := fun x ↦
    Submodule.smul_mem _ _ (bivector_stdVec_mem_gradeSubmodule_two (by decide))
  have hhalf_log : (fun y ↦ (1 / 2 : ℝ) * Real.log (ρ y)) = fun y : Fin 4 → ℝ ↦ y 0 + c₀ := by
    ext y; dsimp only [ρ]; rw [Real.log_exp]; ring
  have hhalf_θ : (fun y ↦ (1 / 2 : ℝ) • θ y) =
      fun y : Fin 4 → ℝ ↦ (y 1 + c₁) • (stdVec 3 1 0 * stdVec 3 1 1) := by
    ext y; dsimp only [θ]; rw [smul_smul]; congr 1; ring
  have hvd_half_log : ∀ x,
      vecDeriv 3 1 (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y))) x = stdVec 3 1 0 := fun x ↦ by
    have hsmul : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y))) =
        fun y : Fin 4 → ℝ ↦ (y 0 + c₀) • (1 : CliffordAlgebra (realCliffordForm 3 1)) := by
      ext y
      rw [show (1 / 2 : ℝ) * Real.log (ρ y) = (fun y ↦ (1 / 2 : ℝ) * Real.log (ρ y)) y from rfl,
        hhalf_log, Algebra.smul_def, mul_one]
    rw [hsmul, vecDeriv_smul_const ((differentiable_apply 0 x).add_const c₀), mul_one]
    have hfd : ∀ i : Fin (3 + 1),
        fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 0 + c₀) x (Pi.single i 1) =
          fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 0) x (Pi.single i 1) := fun i ↦ by
      rw [fderiv_add_const]
    simp_rw [hfd]
    rw [sum_fderiv_coord_recipVec 0 x, stdRecipVec_eq_smul,
      realCliffordWeight_of_lt (by decide), one_smul]
  have hvd_half_θ : ∀ x,
      vecDeriv 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x = -stdVec 3 1 0 := fun x ↦ by
    rw [hhalf_θ, vecDeriv_smul_const ((differentiable_apply 1 x).add_const c₁)]
    have hfd : ∀ i : Fin (3 + 1),
        fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 1 + c₁) x (Pi.single i 1) =
          fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 1) x (Pi.single i 1) := fun i ↦ by
      rw [fderiv_add_const]
    simp_rw [hfd]
    rw [sum_fderiv_coord_recipVec 1 x, stdRecipVec_eq_smul,
      realCliffordWeight_of_lt (by decide), one_smul, ← mul_assoc,
      stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide),
      neg_mul, mul_assoc, stdVec_sq, realCliffordWeight_of_lt (by decide), map_one, mul_one]
  have hvdot_half_θ : ∀ x,
      vecDerivDot 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x = -stdVec 3 1 0 := fun x ↦ by
    have hsplit := vecDeriv_eq_vecDerivDot_add_vecDerivWedge 3 1
      (fun y ↦ (1 / 2 : ℝ) • θ y) x
    have hproj := congrArg (gradeProj (realCliffordForm 3 1) 1) hsplit
    rw [hvd_half_θ x, map_neg, stdVec_def, gradeProj_one_ι, ← stdVec_def,
      map_add, gradeProj_vecDerivDot 1 ((hθ.const_smul (1 / 2 : ℝ)) x),
      gradeProj_succ_vecDerivWedge 0 ((hθ.const_smul (1 / 2 : ℝ)) x)] at hproj
    simp only [Nat.reduceAdd] at hproj
    have hg2 : (fun y ↦ gradeProj (realCliffordForm 3 1) 2 ((1 / 2 : ℝ) • θ y)) =
        fun y ↦ (1 / 2 : ℝ) • θ y :=
      funext fun y ↦ gradeProj_eq_self_of_mem (Submodule.smul_mem _ _ (hθ_grade y))
    have hg0 : (fun y ↦ gradeProj (realCliffordForm 3 1) 0 ((1 / 2 : ℝ) • θ y)) = fun _ ↦ 0 :=
      funext fun y ↦ gradeProj_eq_zero_of_mem (by decide) (Submodule.smul_mem _ _ (hθ_grade y))
    rw [hg2, hg0, vecDerivWedge_const, add_zero] at hproj
    exact hproj.symm
  refine ⟨fun x ↦ by rw [hvd_half_log x, hvdot_half_θ x, neg_neg], fun x ↦ ?_⟩
  have hsplit := vecDeriv_eq_vecDerivDot_add_vecDerivWedge 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x
  rw [hvd_half_θ x, hvdot_half_θ x] at hsplit
  have hw : vecDerivWedge 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x = 0 :=
    add_left_cancel (hsplit.symm.trans (add_zero _).symm)
  have hBc : (fun y ↦ B y • realPseudoscalar 3 1) = fun _ ↦ cB • realPseudoscalar 3 1 := rfl
  rw [hw, hBc, vecDerivDot_const, neg_zero]

/-- **Counterexample to the missing `1/2` factor in Section 3.2 (`∂ ln(ρ) = -∂ · θ/2`)**:
for `ρ(x) = Real.exp (2 * x 0)`, `B(x) = 0`, and `θ(x) = (2 * x 1) • (e₀ e₁)`, the Hestenes
spinor `hestenesSpinorField ρ B θ` is monogenic (`∂ ϕ = 0`), yet
`∂(ln ρ)(0) = 2 • e₀ ≠ e₀ = -∂ · (θ / 2)(0)`. -/
theorem counterexample_sec3_spinor_half_log_factor :
    let ρ : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.exp (2 * x 0)
    let B : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
      fun x ↦ (2 * x 1) • (stdVec 3 1 0 * stdVec 3 1 1)
    IsMonogenic 3 1 (hestenesSpinorField ρ B θ) ∧
      vecDeriv 3 1
          (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (Real.log (ρ y))) 0 ≠
        -vecDerivDot 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) 0 := by
  intro ρ B θ
  have hρ : Differentiable ℝ ρ :=
    Real.differentiable_exp.comp ((differentiable_apply 0).const_mul 2)
  have hB : Differentiable ℝ B := differentiable_const 0
  have hθ : Differentiable ℝ θ :=
    ((differentiable_apply 1).const_mul 2).smul_const (stdVec 3 1 0 * stdVec 3 1 1)
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ Real.exp_pos _
  have hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2 := fun x ↦
    Submodule.smul_mem _ _ (bivector_stdVec_mem_gradeSubmodule_two (by decide))
  have hθ_comm : ∀ x y, Commute (θ x) (θ y) := fun x y ↦
    ((Commute.refl (stdVec 3 1 0 * stdVec 3 1 1)).smul_left (2 * x 1)).smul_right (2 * y 1)
  have hccr := even_linear_shift_ccr_aux 0 0 0
  simp only [add_zero] at hccr
  refine ⟨(isMonogenic_hestenesSpinorField_iff_ccr hρ hB hθ hρ_pos hθ_grade hθ_comm).mpr hccr, ?_⟩
  have hvd_half_log :
      vecDeriv 3 1 (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y))) 0 = stdVec 3 1 0 := by
    have hsmul : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y))) =
        fun y : Fin 4 → ℝ ↦ y 0 • (1 : CliffordAlgebra (realCliffordForm 3 1)) := by
      ext y; dsimp only [ρ]; rw [Real.log_exp, Algebra.smul_def, mul_one]; ring_nf
    rw [hsmul, vecDeriv_smul_const (differentiable_apply 0 0), mul_one,
      sum_fderiv_coord_recipVec 0 0, stdRecipVec_eq_smul,
      realCliffordWeight_of_lt (by decide), one_smul]
  have hfull_log : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
      (Real.log (ρ y))) =
      fun y ↦ (2 : ℝ) • algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y)) := by
    ext y
    rw [Algebra.smul_def, ← map_mul, ← mul_assoc]
    norm_num
  have hdiff_half : DifferentiableAt ℝ
      (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y))) 0 :=
    (Algebra.linearMap ℝ
      (CliffordAlgebra (realCliffordForm 3 1))).toContinuousLinearMap.differentiableAt.comp 0
      (((hρ 0).hasFDerivAt.log (hρ_pos 0).ne').const_smul (1 / 2 : ℝ)).differentiableAt
  rw [hfull_log, vecDeriv_smul (2 : ℝ) hdiff_half, ← hccr.1 0, hvd_half_log]
  intro heq
  have hsub := congrArg (· - (1 : ℝ) • stdVec 3 1 0) heq
  rw [← sub_smul, one_smul, sub_self] at hsub
  norm_num at hsub
  exact stdVec_ne_zero 3 1 0 hsub

/-- **Counterexample to differentiating non-commuting bivector exponentials in Section 3.2**:
for `ρ(x) = 1`, `B(x) = 0`, and non-commuting bivector
`θ(x) = x 0 • (e₀ e₁) + x 2 • (e₁ e₂)`, the even field `z_even(x) = (1 / 2 : ℝ) • θ x` is
monogenic (hence satisfies `IsCliffordCauchyRiemann 3 1 z_even`), yet
`∂(hestenesSpinorField ρ B θ)(π e₀) = -(1 / 2) • e₀ - π⁻¹ • e₁ ≠ 0`. -/
theorem counterexample_sec3_noncommuting_bivector_exp :
    let ρ : (Fin 4 → ℝ) → ℝ := fun _ ↦ 1
    let B : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
      fun x ↦ x 0 • (stdVec 3 1 0 * stdVec 3 1 1) + x 2 • (stdVec 3 1 1 * stdVec 3 1 2)
    IsCliffordCauchyRiemann 3 1 (fun x ↦ (1 / 2 : ℝ) • θ x) ∧
      vecDeriv 3 1 (hestenesSpinorField ρ B θ) (Pi.single 0 Real.pi) ≠ 0 := by
  intro ρ B θ
  set J₁ : CliffordAlgebra (realCliffordForm 3 1) := stdVec 3 1 0 * stdVec 3 1 1
  set J₂ : CliffordAlgebra (realCliffordForm 3 1) := stdVec 3 1 1 * stdVec 3 1 2
  have h01 := stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)
  have h12 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)
  have h02 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
  have he0_sq : stdVec 3 1 0 * stdVec 3 1 0 = 1 := by
    rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]
  have he1_sq : stdVec 3 1 1 * stdVec 3 1 1 = 1 := by
    rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]
  have he2_sq : stdVec 3 1 2 * stdVec 3 1 2 = 1 := by
    rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]
  have hJ1_sq : J₁ * J₁ = -1 := by
    dsimp only [J₁]
    calc (stdVec 3 1 0 * stdVec 3 1 1) * (stdVec 3 1 0 * stdVec 3 1 1)
        = stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 0) * stdVec 3 1 1 := by simp only [mul_assoc]
      _ = -(stdVec 3 1 0 * stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 1)) := by
          rw [h01]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [he0_sq, he1_sq, mul_one]
  have hJ2_sq : J₂ * J₂ = -1 := by
    dsimp only [J₂]
    calc (stdVec 3 1 1 * stdVec 3 1 2) * (stdVec 3 1 1 * stdVec 3 1 2)
        = stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 1) * stdVec 3 1 2 := by simp only [mul_assoc]
      _ = -(stdVec 3 1 1 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 2)) := by
          rw [h12]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [he1_sq, he2_sq, mul_one]
  have hJ12_anti : J₁ * J₂ + J₂ * J₁ = 0 := by
    dsimp only [J₁, J₂]
    have h1 : (stdVec 3 1 0 * stdVec 3 1 1) * (stdVec 3 1 1 * stdVec 3 1 2) =
        stdVec 3 1 0 * stdVec 3 1 2 := by
      calc (stdVec 3 1 0 * stdVec 3 1 1) * (stdVec 3 1 1 * stdVec 3 1 2)
          = stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 1) * stdVec 3 1 2 := by simp only [mul_assoc]
        _ = stdVec 3 1 0 * stdVec 3 1 2 := by rw [he1_sq, mul_one]
    have h2 : (stdVec 3 1 1 * stdVec 3 1 2) * (stdVec 3 1 0 * stdVec 3 1 1) =
        -(stdVec 3 1 0 * stdVec 3 1 2) := by
      calc (stdVec 3 1 1 * stdVec 3 1 2) * (stdVec 3 1 0 * stdVec 3 1 1)
          = stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 0) * stdVec 3 1 1 := by simp only [mul_assoc]
        _ = -((stdVec 3 1 1 * stdVec 3 1 0) * stdVec 3 1 2 * stdVec 3 1 1) := by
            rw [h02]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 1) := by
            rw [h01]; simp only [neg_mul, neg_neg, mul_assoc]
        _ = -(stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 1) * stdVec 3 1 2) := by
            rw [h12]; simp only [mul_neg, mul_assoc]
        _ = -(stdVec 3 1 0 * stdVec 3 1 2) := by rw [he1_sq, mul_one]
    rw [h1, h2, add_neg_cancel]
  have hθ : Differentiable ℝ θ :=
    ((differentiable_apply 0).smul_const J₁).add ((differentiable_apply 2).smul_const J₂)
  refine ⟨?_, ?_⟩
  · rw [← isMonogenic_iff_isCliffordCauchyRiemann, isMonogenic_iff]
    refine ⟨hθ.const_smul (1 / 2 : ℝ), fun x ↦ ?_⟩
    rw [vecDeriv_smul (1 / 2 : ℝ) (hθ x),
      vecDeriv_add ((differentiable_apply 0 x).smul_const J₁)
        ((differentiable_apply 2 x).smul_const J₂),
      vecDeriv_smul_const (differentiable_apply 0 x),
      vecDeriv_smul_const (differentiable_apply 2 x),
      sum_fderiv_coord_recipVec 0 x, sum_fderiv_coord_recipVec 2 x,
      stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul,
      stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
    have he0J1 : stdVec 3 1 0 * J₁ = stdVec 3 1 1 := by
      dsimp only [J₁]; rw [← mul_assoc, he0_sq, one_mul]
    have he2J2 : stdVec 3 1 2 * J₂ = -stdVec 3 1 1 := by
      dsimp only [J₂]; rw [← mul_assoc, h12, neg_mul, mul_assoc, he2_sq, mul_one]
    rw [he0J1, he2J2, add_neg_cancel, smul_zero]
  · set x₀ : Fin 4 → ℝ := Pi.single 0 Real.pi
    have hx₀_0 : x₀ 0 = Real.pi := by dsimp only [x₀]; simp
    have hx₀_2 : x₀ 2 = 0 := by dsimp only [x₀]; exact Pi.single_eq_of_ne (by decide) _
    have hϕ_eq : hestenesSpinorField ρ B θ = fun x ↦ NormedSpace.exp ((1 / 2 : ℝ) • θ x) := by
      ext x; simp [hestenesSpinorField_def, ρ, B]
    have hdiff_ϕ : DifferentiableAt ℝ (hestenesSpinorField ρ B θ) x₀ := by
      rw [hϕ_eq]
      exact (NormedSpace.exp_analytic ((1 / 2 : ℝ) • θ x₀)).differentiableAt.comp x₀
        ((hθ.const_smul (1 / 2 : ℝ)) x₀)
    have hdir0 : fderiv ℝ (hestenesSpinorField ρ B θ) x₀ (Pi.single 0 1) =
        -(1 / 2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 1)) := by
      refine fderiv_apply_eq_deriv_comp_add_smul hdiff_ϕ ?_
      have hline : (fun t : ℝ ↦ hestenesSpinorField ρ B θ (x₀ + t • Pi.single 0 1)) =
          fun t : ℝ ↦ Real.cos ((Real.pi + t) / 2) •
            (1 : CliffordAlgebra (realCliffordForm 3 1)) +
            Real.sin ((Real.pi + t) / 2) • J₁ := by
        ext t
        have h0 : (x₀ + t • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)) 0 = Real.pi + t := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hx₀_0]
        have h2 : (x₀ + t • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)) 2 = 0 := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero, add_zero,
            hx₀_2]
        have harg : (1 / 2 : ℝ) • θ (x₀ + t • Pi.single 0 1) = ((Real.pi + t) / 2) • J₁ := by
          dsimp only [θ]; rw [h0, h2, zero_smul, add_zero, smul_smul]; congr 1; ring
        rw [hϕ_eq]
        dsimp only
        rw [harg, exp_smul_of_sq_eq_neg_one hJ1_sq]
      have hderiv_arg : HasDerivAt (fun t : ℝ ↦ (Real.pi + t) / 2) (1 / 2 : ℝ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add Real.pi).div_const (2 : ℝ)
      have hderiv_cos : HasDerivAt (fun t : ℝ ↦ Real.cos ((Real.pi + t) / 2))
          (-(1 / 2 : ℝ)) 0 := by
        have hc := hderiv_arg.cos
        have hpi : (Real.pi + (0 : ℝ)) / 2 = Real.pi / 2 := by ring
        rw [hpi, Real.sin_pi_div_two] at hc
        convert hc using 1; ring
      have hderiv_sin : HasDerivAt (fun t : ℝ ↦ Real.sin ((Real.pi + t) / 2)) 0 0 := by
        have hs := hderiv_arg.sin
        have hpi : (Real.pi + (0 : ℝ)) / 2 = Real.pi / 2 := by ring
        rw [hpi, Real.cos_pi_div_two] at hs
        convert hs using 1; ring
      rw [hline]
      convert (hderiv_cos.smul_const (1 : CliffordAlgebra (realCliffordForm 3 1))).add
        (hderiv_sin.smul_const J₁) using 1
      simp
    have hdir1 : fderiv ℝ (hestenesSpinorField ρ B θ) x₀ (Pi.single 1 1) = 0 := by
      refine fderiv_apply_eq_deriv_comp_add_smul hdiff_ϕ ?_
      have hline : (fun t : ℝ ↦ hestenesSpinorField ρ B θ (x₀ + t • Pi.single 1 1)) =
          fun _ ↦ hestenesSpinorField ρ B θ x₀ := by
        ext t
        have h0 : (x₀ + t • (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ)) 0 = x₀ 0 := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
        have h2 : (x₀ + t • (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ)) 2 = x₀ 2 := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
        simp only [hestenesSpinorField_def, ρ, B, θ, h0, h2]
      rw [hline]
      exact hasDerivAt_const 0 _
    have hdir3 : fderiv ℝ (hestenesSpinorField ρ B θ) x₀ (Pi.single 3 1) = 0 := by
      refine fderiv_apply_eq_deriv_comp_add_smul hdiff_ϕ ?_
      have hline : (fun t : ℝ ↦ hestenesSpinorField ρ B θ (x₀ + t • Pi.single 3 1)) =
          fun _ ↦ hestenesSpinorField ρ B θ x₀ := by
        ext t
        have h0 : (x₀ + t • (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ)) 0 = x₀ 0 := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
        have h2 : (x₀ + t • (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ)) 2 = x₀ 2 := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
        simp only [hestenesSpinorField_def, ρ, B, θ, h0, h2]
      rw [hline]
      exact hasDerivAt_const 0 _
    have hdir2 : fderiv ℝ (hestenesSpinorField ρ B θ) x₀ (Pi.single 2 1) = Real.pi⁻¹ • J₂ := by
      refine fderiv_apply_eq_deriv_comp_add_smul hdiff_ϕ ?_
      let r : ℝ → ℝ := fun t ↦ Real.sqrt ((Real.pi / 2) ^ 2 + (t / 2) ^ 2)
      have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
      have hr0 : r 0 = Real.pi / 2 := by
        dsimp only [r]
        have h0 : (Real.pi / 2) ^ 2 + ((0 : ℝ) / 2) ^ 2 = (Real.pi / 2) ^ 2 := by ring
        rw [h0, Real.sqrt_sq (by positivity)]
      have hr_deriv : HasDerivAt r 0 0 := by
        have hinner : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) ^ 2 + (t / 2) ^ 2) 0 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) 0 :=
            (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
          convert (h1.pow 2).const_add ((Real.pi / 2) ^ 2) using 1; ring
        have hs := hinner.sqrt (by positivity : (Real.pi / 2) ^ 2 + ((0 : ℝ) / 2) ^ 2 ≠ 0)
        simpa [r] using hs
      have hline : (fun t : ℝ ↦ hestenesSpinorField ρ B θ (x₀ + t • Pi.single 2 1)) =
          fun t : ℝ ↦ Real.cos (r t) • (1 : CliffordAlgebra (realCliffordForm 3 1)) +
            (Real.sin (r t) / r t) • ((Real.pi / 2) • J₁ + (t / 2) • J₂) := by
        ext t
        have h0 : (x₀ + t • (Pi.single 2 (1 : ℝ) : Fin 4 → ℝ)) 0 = Real.pi := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero, add_zero,
            hx₀_0]
        have h2 : (x₀ + t • (Pi.single 2 (1 : ℝ) : Fin 4 → ℝ)) 2 = t := by
          rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hx₀_2, zero_add]
        have harg : (1 / 2 : ℝ) • θ (x₀ + t • Pi.single 2 1) =
            (Real.pi / 2) • J₁ + (t / 2) • J₂ := by
          dsimp only [θ]; rw [h0, h2, smul_add, smul_smul, smul_smul]; congr 1 <;> (congr 1; ring)
        let K : CliffordAlgebra (realCliffordForm 3 1) :=
          (r t)⁻¹ • ((Real.pi / 2) • J₁ + (t / 2) • J₂)
        have hK_sq : K * K = -1 := by
          dsimp only [K]
          rw [smul_mul_smul_comm, add_mul, mul_add, mul_add,
            smul_mul_smul_comm, hJ1_sq, smul_mul_smul_comm,
            smul_mul_smul_comm, smul_mul_smul_comm, hJ2_sq]
          have hcross : ((Real.pi / 2) * (t / 2)) • (J₁ * J₂) +
              ((t / 2) * (Real.pi / 2)) • (J₂ * J₁) = 0 := by
            rw [mul_comm (t / 2) (Real.pi / 2), ← smul_add, hJ12_anti, smul_zero]
          have hsum :
              (((Real.pi / 2) * (Real.pi / 2)) • (-1 : CliffordAlgebra (realCliffordForm 3 1)) +
              ((Real.pi / 2) * (t / 2)) • (J₁ * J₂)) +
              (((t / 2) * (Real.pi / 2)) • (J₂ * J₁) +
              ((t / 2) * (t / 2)) • (-1 : CliffordAlgebra (realCliffordForm 3 1))) =
              (-((Real.pi / 2) ^ 2 + (t / 2) ^ 2)) • 1 := by
            calc (((Real.pi / 2) * (Real.pi / 2)) • (-1 : CliffordAlgebra (realCliffordForm 3 1)) +
                  ((Real.pi / 2) * (t / 2)) • (J₁ * J₂)) +
                  (((t / 2) * (Real.pi / 2)) • (J₂ * J₁) +
                  ((t / 2) * (t / 2)) • (-1 : CliffordAlgebra (realCliffordForm 3 1)))
                = (((Real.pi / 2) * (Real.pi / 2)) • (-1 : CliffordAlgebra (realCliffordForm 3 1)) +
                    ((t / 2) * (t / 2)) • (-1 : CliffordAlgebra (realCliffordForm 3 1))) +
                    (((Real.pi / 2) * (t / 2)) • (J₁ * J₂) +
                    ((t / 2) * (Real.pi / 2)) • (J₂ * J₁)) := by abel
              _ = (-((Real.pi / 2) ^ 2 + (t / 2) ^ 2)) • 1 := by
                  rw [hcross, add_zero, smul_neg, smul_neg, ← neg_add, ← add_smul, neg_smul]
                  congr 1; ring
          rw [hsum, smul_smul]
          have hr_sq : r t * r t = (Real.pi / 2) ^ 2 + (t / 2) ^ 2 :=
            Real.mul_self_sqrt (by positivity)
          have hr_ne : r t ≠ 0 := (hr_pos t).ne'
          have hcoeff : (r t)⁻¹ * (r t)⁻¹ * -((Real.pi / 2) ^ 2 + (t / 2) ^ 2) = -1 := by
            rw [← hr_sq]; field_simp [hr_ne]
          rw [hcoeff, neg_one_smul]
        have hrK : r t • K = (Real.pi / 2) • J₁ + (t / 2) • J₂ := by
          dsimp only [K]; rw [smul_smul, mul_inv_cancel₀ (hr_pos t).ne', one_smul]
        rw [hϕ_eq]
        dsimp only
        rw [harg, ← hrK, exp_smul_of_sq_eq_neg_one hK_sq]
        dsimp only [K]
        rw [smul_smul, smul_smul, smul_smul]
        congr 2
        field_simp [(hr_pos t).ne']
      have hcos_deriv : HasDerivAt (fun t : ℝ ↦ Real.cos (r t)) 0 0 := by
        have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (r t)) (-Real.sin (r 0) * 0) 0 :=
          (Real.hasDerivAt_cos (r 0)).comp 0 hr_deriv
        simpa using hc
      have hsin_div_deriv : HasDerivAt (fun t : ℝ ↦ Real.sin (r t) / r t) 0 0 := by
        have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (r t)) 0 0 := by
          have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (r t)) (Real.cos (r 0) * 0) 0 :=
            (Real.hasDerivAt_sin (r 0)).comp 0 hr_deriv
          simpa using hs
        have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin (r t) / r t)
            ((0 * r 0 - Real.sin (r 0) * 0) / r 0 ^ 2) 0 :=
          hsin.div hr_deriv (hr_pos 0).ne'
        simpa using hdiv
      have hvec_deriv : HasDerivAt
          (fun t : ℝ ↦ (Real.pi / 2) • J₁ + (t / 2) • J₂) ((1 / 2 : ℝ) • J₂) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) 0 :=
          (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
        have hsm : HasDerivAt (fun t : ℝ ↦ (t / 2) • J₂) ((1 / 2 : ℝ) • J₂) 0 :=
          ht.smul_const J₂
        exact hsm.const_add ((Real.pi / 2) • J₁)
      rw [hline]
      have htot := (hcos_deriv.smul_const (1 : CliffordAlgebra (realCliffordForm 3 1))).add
        (hsin_div_deriv.smul hvec_deriv)
      convert htot using 1
      rw [hr0, Real.sin_pi_div_two, zero_smul, zero_smul, zero_add, add_zero, smul_smul]
      congr 1
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
    have hvd_val : vecDeriv 3 1 (hestenesSpinorField ρ B θ) x₀ =
        -(1 / 2 : ℝ) • stdVec 3 1 0 - Real.pi⁻¹ • stdVec 3 1 1 := by
      rw [vecDeriv_def, Fin.sum_univ_four]
      rw [hdir0, hdir1, hdir2, hdir3, mul_zero, mul_zero, add_zero, add_zero,
        stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul,
        stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul,
        mul_smul_comm, mul_one, mul_smul_comm]
      have he2J2 : stdVec 3 1 2 * J₂ = -stdVec 3 1 1 := by
        dsimp only [J₂]; rw [← mul_assoc, h12, neg_mul, mul_assoc, he2_sq, mul_one]
      rw [he2J2, smul_neg, neg_smul, ← sub_eq_add_neg]
    rw [hvd_val]
    intro heq
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    have hb0 : stdVec 3 1 0 = b {0} := by rw [basis_singleton, Pi.basisFun_apply, stdVec_def]
    have hb1 : stdVec 3 1 1 = b {1} := by rw [basis_singleton, Pi.basisFun_apply, stdVec_def]
    rw [hb0, hb1] at heq
    have hc0 := congrArg (fun z ↦ b.repr z {0}) heq
    have hne : ({0} : Finset (Fin (3 + 1))) ≠ {1} := by decide
    simp only [map_sub, map_smul, map_zero, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_one, mul_zero,
      sub_zero] at hc0
    norm_num at hc0

end SectionThreeErrata

/-! ### 2. Section 4 Combined Multivector Synthesis and Non-Degenerate Witness -/

section CombinedSynthesis

private lemma gradeProj_oddField_zero
    {f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 0 (f₁ x + realDual 3 1 (g₁ x)) = 0 := by
  rw [map_add, gradeProj_eq_zero_of_mem (by decide) (hf₁_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)),
    add_zero]

private lemma gradeProj_oddField_one
    {f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 1 (f₁ x + realDual 3 1 (g₁ x)) = f₁ x := by
  rw [map_add, gradeProj_eq_self_of_mem (hf₁_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)),
    add_zero]

private lemma gradeProj_oddField_two
    {f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 2 (f₁ x + realDual 3 1 (g₁ x)) = 0 := by
  rw [map_add, gradeProj_eq_zero_of_mem (by decide) (hf₁_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)),
    add_zero]

private lemma gradeProj_oddField_three
    {f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 3 (f₁ x + realDual 3 1 (g₁ x)) = realDual 3 1 (g₁ x) := by
  rw [map_add, gradeProj_eq_zero_of_mem (by decide) (hf₁_grade x),
    gradeProj_eq_self_of_mem
      (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)),
    zero_add]

private lemma gradeProj_oddField_four
    {f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 4 (f₁ x + realDual 3 1 (g₁ x)) = 0 := by
  rw [map_add, gradeProj_eq_zero_of_mem (by decide) (hf₁_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)),
    add_zero]

private lemma isMonogenic_odd_three_one_iff
    {f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁ : Differentiable ℝ f₁) (hg₁ : Differentiable ℝ g₁)
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1) :
    IsMonogenic 3 1 (fun x ↦ f₁ x + realDual 3 1 (g₁ x)) ↔
      (∀ x, vecDerivDot 3 1 f₁ x = 0) ∧
      (∀ x, vecDerivDot 3 1 g₁ x = 0) ∧
      (∀ x, vecDerivWedge 3 1 f₁ x = -realDual 3 1 (vecDerivWedge 3 1 g₁ x)) := by
  rw [isMonogenic_iff_isCliffordCauchyRiemann, isCliffordCauchyRiemann_iff]
  have hdiff : Differentiable ℝ (fun x ↦ f₁ x + realDual 3 1 (g₁ x)) :=
    hf₁.add (differentiable_linearMap_comp (realDual 3 1).toLinearMap hg₁)
  have hg0 : (fun y ↦ gradeProj (realCliffordForm 3 1) 0 (f₁ y + realDual 3 1 (g₁ y))) =
      fun _ ↦ 0 := funext (gradeProj_oddField_zero hf₁_grade hg₁_grade)
  have hg1 : (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (f₁ y + realDual 3 1 (g₁ y))) = f₁ :=
    funext (gradeProj_oddField_one hf₁_grade hg₁_grade)
  have hg2 : (fun y ↦ gradeProj (realCliffordForm 3 1) 2 (f₁ y + realDual 3 1 (g₁ y))) =
      fun _ ↦ 0 := funext (gradeProj_oddField_two hf₁_grade hg₁_grade)
  have hg3 : (fun y ↦ gradeProj (realCliffordForm 3 1) 3 (f₁ y + realDual 3 1 (g₁ y))) =
      fun y ↦ realDual 3 1 (g₁ y) := funext (gradeProj_oddField_three hf₁_grade hg₁_grade)
  have hg4 : (fun y ↦ gradeProj (realCliffordForm 3 1) 4 (f₁ y + realDual 3 1 (g₁ y))) =
      fun _ ↦ 0 := funext (gradeProj_oddField_four hf₁_grade hg₁_grade)
  refine ⟨fun ⟨_, h0, hint, htop⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hf1_dot, hg1_dot, h_asd⟩ ↦ ⟨hdiff, fun x ↦ by rw [hg1]; exact hf1_dot x,
      fun i hi0 hilt x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hx := h0 x
    rwa [hg1] at hx
  · have hx := htop x
    simp only [Nat.reduceAdd, Nat.reduceSub] at hx
    rw [hg3, vecDerivWedge_realDual (hg₁ x)] at hx
    exact (realDual 3 1).map_eq_zero_iff.mp hx
  · have h2 := hint 2 (by decide) (by decide) x
    simp only [Nat.reduceAdd, Nat.reduceSub] at h2
    rw [hg3, hg1, vecDerivDot_realDual (hg₁ x)] at h2
    exact neg_inj.mp (by simpa using h2.symm)
  · have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · simp only [Nat.reduceAdd, Nat.sub_self]
      rw [hg2, hg0, vecDerivDot_const, vecDerivWedge_const, neg_zero]
    · simp only [Nat.reduceAdd, Nat.reduceSub]
      rw [hg3, hg1, vecDerivDot_realDual (hg₁ x), h_asd x, neg_neg]
    · simp only [Nat.reduceAdd, Nat.reduceSub]
      rw [hg4, hg2, vecDerivDot_const, vecDerivWedge_const, neg_zero]
  · simp only [Nat.reduceAdd, Nat.reduceSub]
    rw [hg3, vecDerivWedge_realDual (hg₁ x), hg1_dot x, map_zero]

/-- **Section 4 Combined Multivector Synthesis**:
in `Cℓ(3, 1)`, a full multivector field
`z(x) = (1 / 2) ln(ρ(x)) + f₁(x) + (1 / 2) • θ(x) + g₁(x) I⁻¹ + B(x) • I`
is monogenic (`∂ z = 0`) if and only if the Hestenes spinor `ϕ = √ρ exp(I B) exp(θ / 2)`
satisfies the massless Dirac equation (`∂ ϕ = 0`) and the odd vector potentials `f₁, g₁`
satisfy the Lorentz/Gauss divergence conditions `∂ · f₁ = 0`, `∂ · g₁ = 0` and the
anti-self-duality coupling `∂ ∧ f₁ = -(∂ ∧ g₁) I⁻¹`. -/
theorem isMonogenic_combined_multivector_iff
    {ρ B : (Fin 4 → ℝ) → ℝ}
    {θ f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hρ : Differentiable ℝ ρ) (hB : Differentiable ℝ B)
    (hθ : Differentiable ℝ θ) (hf₁ : Differentiable ℝ f₁) (hg₁ : Differentiable ℝ g₁)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (hθ_comm : ∀ x y, Commute (θ x) (θ y))
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1) :
    IsMonogenic 3 1
        (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * Real.log (ρ x)) +
          f₁ x + (1 / 2 : ℝ) • θ x + realDual 3 1 (g₁ x) +
          B x • realPseudoscalar 3 1) ↔
      IsMonogenic 3 1 (hestenesSpinorField ρ B θ) ∧
        (∀ x, vecDerivDot 3 1 f₁ x = 0) ∧
        (∀ x, vecDerivDot 3 1 g₁ x = 0) ∧
        (∀ x, vecDerivWedge 3 1 f₁ x = -realDual 3 1 (vecDerivWedge 3 1 g₁ x)) := by
  rw [isMonogenic_iff_evenPart_and_oddPart]
  have heven : (fun x ↦ evenPart (realCliffordForm 3 1)
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ x)) +
        f₁ x + (1 / 2 : ℝ) • θ x + realDual 3 1 (g₁ x) +
        B x • realPseudoscalar 3 1)) =
      fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ x)) +
        (1 / 2 : ℝ) • θ x + B x • realPseudoscalar 3 1 := by
    ext x
    simp only [map_add]
    rw [evenPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_zero (by decide)
          (algebraMap_mem_gradeSubmodule_zero _)),
      evenPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_zero (by decide)
          (Submodule.smul_mem _ _ (hθ_grade x))),
      evenPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_zero (by decide)
          (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four))]
    have hf1_0 : evenPart (realCliffordForm 3 1) (f₁ x) = 0 := by
      have h := evenPart_add_oddPart (f₁ x)
      rw [oddPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_one (by decide) (hf₁_grade x))] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    have hg1_0 : evenPart (realCliffordForm 3 1) (realDual 3 1 (g₁ x)) = 0 := by
      have h := evenPart_add_oddPart (realDual 3 1 (g₁ x))
      rw [oddPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_one (by decide)
        (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)))] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    rw [hf1_0, hg1_0]
    abel
  have hodd : (fun x ↦ oddPart (realCliffordForm 3 1)
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ x)) +
        f₁ x + (1 / 2 : ℝ) • θ x + realDual 3 1 (g₁ x) +
        B x • realPseudoscalar 3 1)) =
      fun x ↦ f₁ x + realDual 3 1 (g₁ x) := by
    ext x
    simp only [map_add]
    rw [oddPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_one (by decide) (hf₁_grade x)),
      oddPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_one (by decide)
        (realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade x)))]
    have h0_0 : oddPart (realCliffordForm 3 1)
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * Real.log (ρ x))) = 0 := by
      have h := evenPart_add_oddPart
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) ((1 / 2 : ℝ) * Real.log (ρ x)))
      rw [evenPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_zero (by decide)
        (algebraMap_mem_gradeSubmodule_zero _))] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have h2_0 : oddPart (realCliffordForm 3 1) ((1 / 2 : ℝ) • θ x) = 0 := by
      have h := evenPart_add_oddPart ((1 / 2 : ℝ) • θ x)
      rw [evenPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_zero (by decide)
        (Submodule.smul_mem _ _ (hθ_grade x)))] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have h4_0 : oddPart (realCliffordForm 3 1) (B x • realPseudoscalar 3 1) = 0 := by
      have h := evenPart_add_oddPart (B x • realPseudoscalar 3 1)
      rw [evenPart_eq_self_of_mem (gradeSubmodule_le_evenOdd_zero (by decide)
        (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four))] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    rw [h0_0, h2_0, h4_0]
    abel
  rw [heven, hodd, isMonogenic_iff_isCliffordCauchyRiemann,
    ← isMonogenic_hestenesSpinorField_iff hρ hB hθ hρ_pos hθ_grade hθ_comm,
    isMonogenic_odd_three_one_iff hf₁ hg₁ hf₁_grade hg₁_grade]

/-- **Section 4 Combined Multivector CCR Characterization**:
`z(x) = (1 / 2) ln(ρ(x)) + f₁(x) + (1 / 2) • θ(x) + g₁(x) I⁻¹ + B(x) • I` is monogenic
(`∂ z = 0`) if and only if all five grade-coupled CCR equations hold simultaneously:
1. `∂((1 / 2) ln ρ) = -∂ · ((1 / 2) • θ)`,
2. `∂ ∧ ((1 / 2) • θ) = -∂ · (B • I)`,
3. `∂ · f₁ = 0`,
4. `∂ · g₁ = 0`,
5. `∂ ∧ f₁ = -(∂ ∧ g₁) I⁻¹`. -/
theorem isMonogenic_combined_multivector_iff_ccr
    {ρ B : (Fin 4 → ℝ) → ℝ}
    {θ f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hρ : Differentiable ℝ ρ) (hB : Differentiable ℝ B)
    (hθ : Differentiable ℝ θ) (hf₁ : Differentiable ℝ f₁) (hg₁ : Differentiable ℝ g₁)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (hθ_comm : ∀ x y, Commute (θ x) (θ y))
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1) :
    IsMonogenic 3 1
        (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * Real.log (ρ x)) +
          f₁ x + (1 / 2 : ℝ) • θ x + realDual 3 1 (g₁ x) +
          B x • realPseudoscalar 3 1) ↔
      (∀ x, vecDeriv 3 1
          (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
            ((1 / 2 : ℝ) * Real.log (ρ y))) x =
        -vecDerivDot 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x) ∧
      (∀ x, vecDerivWedge 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x =
        -vecDerivDot 3 1 (fun y ↦ B y • realPseudoscalar 3 1) x) ∧
      (∀ x, vecDerivDot 3 1 f₁ x = 0) ∧
      (∀ x, vecDerivDot 3 1 g₁ x = 0) ∧
      (∀ x, vecDerivWedge 3 1 f₁ x = -realDual 3 1 (vecDerivWedge 3 1 g₁ x)) := by
  rw [isMonogenic_combined_multivector_iff hρ hB hθ hf₁ hg₁ hρ_pos hθ_grade hθ_comm
      hf₁_grade hg₁_grade,
    isMonogenic_hestenesSpinorField_iff_ccr hρ hB hθ hρ_pos hθ_grade hθ_comm, and_assoc]

/-- **Non-Degenerate Full-Grade Monogenic Witness in `Cℓ(3, 1)`**:
explicit smooth fields `(ρ, B, θ, f₁, g₁)` satisfying all hypotheses of the Section 4 synthesis
theorem such that both the combined five-grade multivector `z` and the Hestenes spinor
`hestenesSpinorField ρ B θ` are monogenic (`∂ z = 0`, `∂ ϕ = 0`), and every grade projection
`⟨z(0)⟩ₖ` for `k ∈ {0, 1, 2, 3, 4}` is simultaneously nonzero. -/
theorem exists_monogenic_combined_multivector_all_grades_nonzero :
    ∃ (ρ B : (Fin 4 → ℝ) → ℝ)
      (θ f₁ g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)),
      ContDiff ℝ ⊤ ρ ∧ ContDiff ℝ ⊤ B ∧
      ContDiff ℝ ⊤ θ ∧ ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ g₁ ∧
      (∀ x, 0 < ρ x) ∧
      (∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2) ∧
      (∀ x y, Commute (θ x) (θ y)) ∧
      (∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1) ∧
      (∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1) ∧
      let z : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
        fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * Real.log (ρ x)) +
          f₁ x + (1 / 2 : ℝ) • θ x + realDual 3 1 (g₁ x) +
          B x • realPseudoscalar 3 1
      IsMonogenic 3 1 z ∧
      IsMonogenic 3 1 (hestenesSpinorField ρ B θ) ∧
      ∀ k ≤ 4, gradeProj (realCliffordForm 3 1) k (z 0) ≠ 0 := by
  let ρ : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.exp (2 * (x 0 + 1))
  let B : (Fin 4 → ℝ) → ℝ := fun _ ↦ 1
  let θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun x ↦ (2 * (x 1 + 1)) • (stdVec 3 1 0 * stdVec 3 1 1)
  let f₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun x ↦ (x 3 + 1) • stdVec 3 1 0
  let g₁ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun x ↦ (x 2 + 1) • stdVec 3 1 1
  refine ⟨ρ, B, θ, f₁, g₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc0 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
    exact Real.contDiff_exp.comp ((hc0.add contDiff_const).const_smul (2 : ℝ))
  · exact contDiff_const
  · have hc1 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
    exact ((hc1.add contDiff_const).const_smul (2 : ℝ)).smul contDiff_const
  · have hc3 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 3) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
    exact (hc3.add contDiff_const).smul contDiff_const
  · have hc2 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 2) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff
    exact (hc2.add contDiff_const).smul contDiff_const
  · exact fun x ↦ Real.exp_pos _
  · exact fun x ↦ Submodule.smul_mem _ _ (bivector_stdVec_mem_gradeSubmodule_two (by decide))
  · exact fun x y ↦
      ((Commute.refl (stdVec 3 1 0 * stdVec 3 1 1)).smul_left (2 * (x 1 + 1))).smul_right
        (2 * (y 1 + 1))
  · exact fun x ↦ Submodule.smul_mem _ _ (by rw [stdVec_def]; exact ι_mem_gradeSubmodule_one _)
  · exact fun x ↦ Submodule.smul_mem _ _ (by rw [stdVec_def]; exact ι_mem_gradeSubmodule_one _)
  · dsimp only
    have hρ_diff : Differentiable ℝ ρ :=
      Real.differentiable_exp.comp (((differentiable_apply 0).add_const 1).const_mul 2)
    have hB_diff : Differentiable ℝ B := differentiable_const 1
    have hθ_diff : Differentiable ℝ θ :=
      (((differentiable_apply 1).add_const 1).const_mul 2).smul_const
        (stdVec 3 1 0 * stdVec 3 1 1)
    have hf₁_diff : Differentiable ℝ f₁ :=
      ((differentiable_apply 3).add_const 1).smul_const (stdVec 3 1 0)
    have hg₁_diff : Differentiable ℝ g₁ :=
      ((differentiable_apply 2).add_const 1).smul_const (stdVec 3 1 1)
    have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ Real.exp_pos _
    have hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2 := fun x ↦
      Submodule.smul_mem _ _ (bivector_stdVec_mem_gradeSubmodule_two (by decide))
    have hθ_comm : ∀ x y, Commute (θ x) (θ y) := fun x y ↦
      ((Commute.refl (stdVec 3 1 0 * stdVec 3 1 1)).smul_left (2 * (x 1 + 1))).smul_right
        (2 * (y 1 + 1))
    have hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1 := fun x ↦
      Submodule.smul_mem _ _ (by rw [stdVec_def]; exact ι_mem_gradeSubmodule_one _)
    have hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1 := fun x ↦
      Submodule.smul_mem _ _ (by rw [stdVec_def]; exact ι_mem_gradeSubmodule_one _)
    obtain ⟨heven_ccr_1, heven_ccr_3⟩ := even_linear_shift_ccr_aux 1 1 1
    have hf1_dot : ∀ x, vecDerivDot 3 1 f₁ x = 0 := fun x ↦ by
      dsimp only [f₁]
      rw [vecDerivDot_smul_const ((differentiable_apply 3 x).add_const 1)]
      have hfd : ∀ i : Fin (3 + 1),
          fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 3 + 1) x (Pi.single i 1) =
            fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 3) x (Pi.single i 1) := fun i ↦ by
        rw [fderiv_add_const]
      simp_rw [hfd]
      rw [sum_fderiv_coord_recipVec_vecDot 3 x, recipVec_def,
        realCliffordWeight_of_le (by decide), stdVec_def, vecDot_ι, map_smul,
        LinearMap.smul_apply, smul_eq_mul,
        QuadraticMap.associated_isOrtho.mpr (isOrtho_realCliffordForm_single (by decide) 1 1),
        mul_zero, map_zero]
    have hg1_dot : ∀ x, vecDerivDot 3 1 g₁ x = 0 := fun x ↦ by
      dsimp only [g₁]
      rw [vecDerivDot_smul_const ((differentiable_apply 2 x).add_const 1)]
      have hfd : ∀ i : Fin (3 + 1),
          fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 2 + 1) x (Pi.single i 1) =
            fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 2) x (Pi.single i 1) := fun i ↦ by
        rw [fderiv_add_const]
      simp_rw [hfd]
      rw [sum_fderiv_coord_recipVec_vecDot 2 x, recipVec_def,
        realCliffordWeight_of_lt (by decide), one_smul, stdVec_def, vecDot_ι,
        QuadraticMap.associated_isOrtho.mpr (isOrtho_realCliffordForm_single (by decide) 1 1),
        map_zero]
    have h_asd : ∀ x, vecDerivWedge 3 1 f₁ x = -realDual 3 1 (vecDerivWedge 3 1 g₁ x) := fun x ↦ by
      have hwf1 : vecDerivWedge 3 1 f₁ x = stdVec 3 1 0 * stdVec 3 1 3 := by
        dsimp only [f₁]
        rw [vecDerivWedge_smul_const ((differentiable_apply 3 x).add_const 1)]
        have hfd : ∀ i : Fin (3 + 1),
            fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 3 + 1) x (Pi.single i 1) =
              fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 3) x (Pi.single i 1) := fun i ↦ by
          rw [fderiv_add_const]
        simp_rw [hfd]
        rw [sum_fderiv_coord_recipVec_vecWedge 3 x, recipVec_def,
          realCliffordWeight_of_le (by decide), map_smul, LinearMap.smul_apply, stdVec_def,
          vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
          ← stdVec_def, ← stdVec_def,
          stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 0) (by decide),
          neg_one_smul, neg_neg]
      have hwg1 : vecDerivWedge 3 1 g₁ x = -(stdVec 3 1 1 * stdVec 3 1 2) := by
        dsimp only [g₁]
        rw [vecDerivWedge_smul_const ((differentiable_apply 2 x).add_const 1)]
        have hfd : ∀ i : Fin (3 + 1),
            fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 2 + 1) x (Pi.single i 1) =
              fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 2) x (Pi.single i 1) := fun i ↦ by
          rw [fderiv_add_const]
        simp_rw [hfd]
        rw [sum_fderiv_coord_recipVec_vecWedge 2 x, recipVec_def,
          realCliffordWeight_of_lt (by decide), one_smul, stdVec_def,
          vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
          ← stdVec_def, ← stdVec_def,
          stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)]
      have hI : realPseudoscalar 3 1 =
          stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
        have huniv : (Finset.univ : Finset (Fin (3 + 1))) = {0, 1, 2, 3} := by decide
        rw [realPseudoscalar_def, huniv,
          basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
          basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
          basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
          basis_singleton]
        simp only [Pi.basisFun_apply, ← stdVec_def, mul_assoc]
      have he1_sq : stdVec 3 1 1 * stdVec 3 1 1 = 1 := by
        rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]
      have he2_sq : stdVec 3 1 2 * stdVec 3 1 2 = 1 := by
        rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]
      have h01 := stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)
      have h02 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
      have h12 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)
      have hdual_e12 : realDual 3 1 (stdVec 3 1 1 * stdVec 3 1 2) =
          stdVec 3 1 0 * stdVec 3 1 3 := by
        rw [realDual_apply, realPseudoscalarInv_three_one, hI, mul_neg]
        calc -((stdVec 3 1 1 * stdVec 3 1 2) *
              (stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3))
            = -(stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 0) *
                stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3) := by simp only [mul_assoc]
          _ = (stdVec 3 1 1 * stdVec 3 1 0) *
                stdVec 3 1 2 * stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
              rw [h02]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = -(stdVec 3 1 0 * stdVec 3 1 1 *
                (stdVec 3 1 2 * stdVec 3 1 1) * stdVec 3 1 2 * stdVec 3 1 3) := by
              rw [h01]; simp only [neg_mul, mul_assoc]
          _ = stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 1) *
                (stdVec 3 1 2 * stdVec 3 1 2) * stdVec 3 1 3 := by
              rw [h12]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = stdVec 3 1 0 * stdVec 3 1 3 := by rw [he1_sq, he2_sq, mul_one, mul_one]
      rw [hwf1, hwg1, map_neg, neg_neg, hdual_e12]
    refine ⟨(isMonogenic_combined_multivector_iff_ccr hρ_diff hB_diff hθ_diff hf₁_diff hg₁_diff
        hρ_pos hθ_grade hθ_comm hf₁_grade hg₁_grade).mpr
        ⟨heven_ccr_1, heven_ccr_3, hf1_dot, hg1_dot, h_asd⟩,
      (isMonogenic_hestenesSpinorField_iff_ccr hρ_diff hB_diff hθ_diff hρ_pos hθ_grade hθ_comm).mpr
        ⟨heven_ccr_1, heven_ccr_3⟩,
      fun k hk ↦ ?_⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have hlog0 : (1 / 2 : ℝ) * Real.log (ρ 0) = 1 := by
      dsimp only [ρ]; simp [Real.log_exp]
    have hθ0 : (1 / 2 : ℝ) • θ 0 = stdVec 3 1 0 * stdVec 3 1 1 := by
      dsimp only [θ]; simp [smul_smul]
    have hf1_0 : f₁ 0 = stdVec 3 1 0 := by simp [f₁]
    have hg1_0 : g₁ 0 = stdVec 3 1 1 := by simp [g₁]
    have hB0 : B 0 • realPseudoscalar 3 1 = realPseudoscalar 3 1 := by simp [B]
    let f₀ : (Fin 4 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (ρ x)
    let f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) := fun x ↦ (1 / 2 : ℝ) • θ x
    have hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2 := fun x ↦
      Submodule.smul_mem _ _ (hθ_grade x)
    have hsplit_proj : ∀ m : ℕ,
        gradeProj (realCliffordForm 3 1) m
          (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ 0) +
            f₁ 0 + f₂ 0 + realDual 3 1 (g₁ 0) + B 0 • realPseudoscalar 3 1) =
        gradeProj (realCliffordForm 3 1) m
          (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ 0) +
            f₂ 0 + B 0 • realPseudoscalar 3 1) +
        gradeProj (realCliffordForm 3 1) m (f₁ 0 + realDual 3 1 (g₁ 0)) := fun m ↦ by
      have hr : algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ 0) +
            f₁ 0 + f₂ 0 + realDual 3 1 (g₁ 0) + B 0 • realPseudoscalar 3 1 =
          (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ 0) +
            f₂ 0 + B 0 • realPseudoscalar 3 1) +
          (f₁ 0 + realDual 3 1 (g₁ 0)) := by abel
      rw [hr, map_add]
    change gradeProj (realCliffordForm 3 1) k
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ 0) +
        f₁ 0 + f₂ 0 + realDual 3 1 (g₁ 0) + B 0 • realPseudoscalar 3 1) ≠ 0
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · rw [hsplit_proj 0, gradeProj_evenField_zero hf₂_grade 0,
        gradeProj_oddField_zero hf₁_grade hg₁_grade 0, add_zero]
      dsimp only [f₀]
      rw [hlog0, map_one, ← basis_empty (Q := realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))]
      exact basis_realCliffordForm_ne_zero 3 1 ∅
    · rw [hsplit_proj 1, gradeProj_evenField_one hf₂_grade 0,
        gradeProj_oddField_one hf₁_grade hg₁_grade 0, zero_add, hf1_0]
      exact stdVec_ne_zero 3 1 0
    · rw [hsplit_proj 2, gradeProj_evenField_two hf₂_grade 0,
        gradeProj_oddField_two hf₁_grade hg₁_grade 0, add_zero]
      dsimp only [f₂]
      rw [hθ0]
      exact stdVec_mul_stdVec_ne_zero (by decide)
    · rw [hsplit_proj 3, gradeProj_evenField_three hf₂_grade 0,
        gradeProj_oddField_three hf₁_grade hg₁_grade 0, zero_add, hg1_0]
      intro h0
      exact stdVec_ne_zero 3 1 1 ((realDual 3 1).map_eq_zero_iff.mp h0)
    · rw [hsplit_proj 4, gradeProj_evenField_four hf₂_grade 0,
        gradeProj_oddField_four hf₁_grade hg₁_grade 0, add_zero, hB0, realPseudoscalar_def]
      exact basis_realCliffordForm_ne_zero 3 1 Finset.univ

end CombinedSynthesis

end Papers.arxiv_2308_01736

end
