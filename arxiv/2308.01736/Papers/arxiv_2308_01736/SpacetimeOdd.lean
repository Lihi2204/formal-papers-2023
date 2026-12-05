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

public import Papers.arxiv_2308_01736.CliffordAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Odd-Sector CCR Equations in Spacetime Algebra `Cℓ(3, 1)` and Anti-Self-Dual Maxwell Fields

Odd-graded sector of the Clifford–Cauchy–Riemann (CCR) system in Lorentzian spacetime algebra
`Cℓ(3, 1)` and Euclidean `Cℓ(4, 0)` for C. J. Robson, *Self-Dual Maxwell Fields from Clifford
Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras* (2025) 35:7):

1. **Odd-sector decomposition and CCR characterization in `Cℓ(3, 1)`**: pseudoscalar square
   `I² = -1` (`realDual 3 1 (realDual 3 1 X) = -X`), unique decomposition `z = f₁ + g₁ I⁻¹`
   of odd multivectors into 1-vector components (`odd_three_one_decomposition`), and equivalence
   of `IsCliffordCauchyRiemann 3 1 (fun x ↦ f₁ x + realDual 3 1 (g₁ x))` with the odd CCR
   system `∂ · f₁ = 0`, `∂ ∧ f₁ = -(∂ ∧ g₁) I⁻¹`, `∂ · g₁ = 0`
   (`isCliffordCauchyRiemann_odd_three_one_iff`).
2. **Paired source-free Maxwell fields and dual gauge freedom**: bivector field strengths
   `F₁ = ∂ ∧ f₁` and `F₃ = ∂ ∧ g₁` satisfy `F₁ = -F₃ I⁻¹`, `F₃ = F₁ I⁻¹`, and both `∂ F₁ = 0`
   and `∂ F₃ = 0` (`odd_ccr_paired_maxwell`); shifting `f₁ = A + ∂λ₁` and `g₁ = A + ∂λ₂`
   preserves `F₁, F₃` and forces `∂²(λ₁ - λ₂) = 0` (`odd_ccr_gauge_harmonic_diff`).
3. **Real Lorentzian self-duality obstruction and Euclidean `Cℓ(4, 0)` specialization**: in
   `Cℓ(3, 1)`, `X = ±X I⁻¹` forces `X = 0` (`realDual_fixed_eq_zero_three_one`), whereas
   `f₁(x) = x₁ e₀`, `g₁(x) = -x₃ e₂` gives a non-trivial odd CCR solution
   (`counterexample_sec3_lorentzian_self_dual_trivial`); in Euclidean `Cℓ(4, 0)` (`I² = 1`),
   anti-self-dual potentials `∂ · A = 0`, `∂ ∧ A = -(∂ ∧ A) I⁻¹` yield monogenic fields
   `z = A + A I⁻¹` and `F = ∂ ∧ A` (`antiSelfDual_maxwell_four_zero`), refuted for the positive
   sign `∂ ∧ A = +(∂ ∧ A) I⁻¹` by `counterexample_sec3_asd_sign_four_zero`.

## Main declarations

- `realDual_realDual_three_one`, `odd_three_one_decomposition`,
  `isCliffordCauchyRiemann_odd_three_one_iff`
- `odd_ccr_paired_maxwell`, `odd_ccr_gauge_harmonic_diff`
- `realDual_fixed_eq_zero_three_one`,
  `counterexample_sec3_lorentzian_self_dual_trivial`,
  `antiSelfDual_maxwell_four_zero`,
  `counterexample_sec3_asd_sign_four_zero`

## Source correspondence

- `CliffordMaxwell.tex`:
  - Section 3.1 (lines 347–397): `realDual_realDual_three_one`, `odd_three_one_decomposition`,
    `isCliffordCauchyRiemann_odd_three_one_iff`, `odd_ccr_paired_maxwell`,
    `odd_ccr_gauge_harmonic_diff`, `realDual_fixed_eq_zero_three_one`,
    `counterexample_sec3_lorentzian_self_dual_trivial`, `antiSelfDual_maxwell_four_zero`,
    `counterexample_sec3_asd_sign_four_zero`.

## Formalization Notes

- Section 3.1, lines 357 and 365: in real spacetime
  algebra `Cℓ(3, 1)` (`I² = -1`), any multivector satisfying `F = ±F I⁻¹` vanishes identically
  (`realDual_fixed_eq_zero_three_one`, `counterexample_sec3_lorentzian_self_dual_trivial`), while
  non-trivial odd CCR solutions have paired dual potentials `∂ ∧ f₁ = -(∂ ∧ g₁) I⁻¹`.
- Section 3.1, lines 365 and 385: in Euclidean
  signature `Cℓ(4, 0)` (`I² = 1`), lines 365 and 385 omit the minus sign in
  `∂ ∧ Ã = -(∂ ∧ Ã) I⁻¹` (`antiSelfDual_maxwell_four_zero`,
  `counterexample_sec3_asd_sign_four_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. Odd-Sector Decomposition and CCR System in `Cℓ(3, 1)` -/

section OddSectorThreeOne

/-- In `Cℓ(3, 1)`, the canonical pseudoscalar `I = e₀ e₁ e₂ e₃` satisfies `I² = -1`. -/
theorem realPseudoscalar_three_one_sq :
    realPseudoscalar 3 1 * realPseudoscalar 3 1 = -1 := by
  have hexp : ((3 + 1).choose 2 + 1) = 7 := by decide
  rw [realPseudoscalar_sq, hexp]
  norm_num

/-- In `Cℓ(3, 1)`, the inverse pseudoscalar satisfies `I⁻¹ = -I`. -/
theorem realPseudoscalarInv_three_one :
    realPseudoscalarInv 3 1 = -realPseudoscalar 3 1 := by
  have hexp : ((3 + 1).choose 2 + 1) = 7 := by decide
  rw [realPseudoscalarInv_eq_smul, hexp]
  norm_num

/-- **Anti-involution property of `realDual 3 1`**: in `Cℓ(3, 1)`, `(X * I⁻¹) * I⁻¹ = -X` for every
multivector `X`. -/
theorem realDual_realDual_three_one (X : CliffordAlgebra (realCliffordForm 3 1)) :
    realDual 3 1 (realDual 3 1 X) = -X := by
  rw [realDual_apply, realDual_apply, mul_assoc, realPseudoscalarInv_three_one, neg_mul_neg,
    realPseudoscalar_three_one_sq, mul_neg, mul_one]

/-- In `Cℓ(3, 1)`, right multiplication by `I` equals `-realDual 3 1`. -/
theorem realDual_symm_three_one_eq_neg (X : CliffordAlgebra (realCliffordForm 3 1)) :
    (realDual 3 1).symm X = -realDual 3 1 X := by
  rw [realDual_symm_apply, realDual_apply, realPseudoscalarInv_three_one, mul_neg, neg_neg]

/-- The dual partner `(realDual 3 1).symm (gradeProj _ 3 z)` of the grade-`3` part of any
multivector in `Cℓ(3, 1)` is a 1-vector. -/
theorem dual_symm_gradeProj_three_mem_one (z : CliffordAlgebra (realCliffordForm 3 1)) :
    (realDual 3 1).symm (gradeProj (realCliffordForm 3 1) 3 z) ∈
      gradeSubmodule (realCliffordForm 3 1) 1 := by
  have hmem := realDual_symm_mem_gradeSubmodule 3 1 (by decide)
    (gradeProj_mem_gradeSubmodule (Q := realCliffordForm 3 1) 3 z)
  simpa only [Nat.reduceAdd, Nat.reduceSub] using hmem

/-- **Canonical Odd-Multivector Splitting in `Cℓ(3, 1)`**: every odd multivector
`z ∈ evenOdd (realCliffordForm 3 1) 1` equals `⟨z⟩₁ + (⟨z⟩₃ * I) * I⁻¹`. -/
theorem odd_three_one_eq_gradeProj_one_add_realDual
    {z : CliffordAlgebra (realCliffordForm 3 1)}
    (hz : z ∈ evenOdd (realCliffordForm 3 1) 1) :
    z = gradeProj (realCliffordForm 3 1) 1 z +
      realDual 3 1 ((realDual 3 1).symm (gradeProj (realCliffordForm 3 1) 3 z)) := by
  have hsum := sum_gradeProj_range (Pi.basisFun ℝ (Fin (3 + 1))) z
  rw [Fintype.card_fin] at hsum
  have h0 : gradeProj (realCliffordForm 3 1) 0 z = 0 :=
    gradeProj_eq_zero_of_mem_evenOdd_one (by decide) hz
  have h2 : gradeProj (realCliffordForm 3 1) 2 z = 0 :=
    gradeProj_eq_zero_of_mem_evenOdd_one (by decide) hz
  have h4 : gradeProj (realCliffordForm 3 1) 4 z = 0 :=
    gradeProj_eq_zero_of_mem_evenOdd_one (by decide) hz
  have hrange : (∑ k ∈ Finset.range (4 + 1), gradeProj (realCliffordForm 3 1) k z) =
      gradeProj (realCliffordForm 3 1) 1 z + gradeProj (realCliffordForm 3 1) 3 z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0, h2, h4, add_zero]
  conv_lhs => rw [← hsum, hrange]
  rw [(realDual 3 1).apply_symm_apply]

/-- **Unique Odd-Sector Decomposition in `Cℓ(3, 1)`**: every odd multivector
`z ∈ evenOdd (realCliffordForm 3 1) 1` decomposes uniquely as `z = f₁ + realDual 3 1 g₁` with
1-vector components `f₁, g₁ ∈ gradeSubmodule (realCliffordForm 3 1) 1` (namely
`f₁ = gradeProj _ 1 z` and `g₁ = (realDual 3 1).symm (gradeProj _ 3 z)`). -/
theorem odd_three_one_decomposition {z : CliffordAlgebra (realCliffordForm 3 1)}
    (hz : z ∈ evenOdd (realCliffordForm 3 1) 1) :
    ∃! fg : CliffordAlgebra (realCliffordForm 3 1) × CliffordAlgebra (realCliffordForm 3 1),
      fg.1 ∈ gradeSubmodule (realCliffordForm 3 1) 1 ∧
      fg.2 ∈ gradeSubmodule (realCliffordForm 3 1) 1 ∧
      z = fg.1 + realDual 3 1 fg.2 := by
  refine ⟨⟨gradeProj (realCliffordForm 3 1) 1 z,
      (realDual 3 1).symm (gradeProj (realCliffordForm 3 1) 3 z)⟩,
    ⟨gradeProj_mem_gradeSubmodule 1 z, dual_symm_gradeProj_three_mem_one z,
      odd_three_one_eq_gradeProj_one_add_realDual hz⟩, ?_⟩
  rintro ⟨f₁, g₁⟩ ⟨hf₁, hg₁, hfg⟩
  have hdual3 : realDual 3 1 g₁ ∈ gradeSubmodule (realCliffordForm 3 1) 3 := by
    have hmem := realDual_mem_gradeSubmodule 3 1 (by decide) hg₁
    simpa only [Nat.reduceAdd, Nat.reduceSub] using hmem
  have hp1 : gradeProj (realCliffordForm 3 1) 1 z = f₁ := by
    rw [hfg, map_add, gradeProj_eq_self_of_mem hf₁,
      gradeProj_eq_zero_of_mem (k := 1) (j := 3) (by decide) hdual3, add_zero]
  have hp3 : gradeProj (realCliffordForm 3 1) 3 z = realDual 3 1 g₁ := by
    rw [hfg, map_add, gradeProj_eq_zero_of_mem (k := 3) (j := 1) (by decide) hf₁,
      gradeProj_eq_self_of_mem hdual3, zero_add]
  ext
  · exact hp1.symm
  · exact ((realDual 3 1).symm_apply_eq.mpr hp3).symm

/-- **Main Odd-Sector CCR Characterization in `Cℓ(3, 1)`**: for differentiable 1-vector fields
`f₁, g₁ : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1)`, the odd field
`z(x) = f₁(x) + g₁(x) I⁻¹` satisfies `IsCliffordCauchyRiemann 3 1 z` if and only if:
1. `∀ x, vecDerivDot 3 1 f₁ x = 0` (`∂ · f₁ = 0`),
2. `∀ x, vecDerivWedge 3 1 f₁ x = -realDual 3 1 (vecDerivWedge 3 1 g₁ x)`
   (`∂ ∧ f₁ = -(∂ ∧ g₁) I⁻¹`),
3. `∀ x, vecDerivDot 3 1 g₁ x = 0` (`∂ · g₁ = 0`). -/
theorem isCliffordCauchyRiemann_odd_three_one_iff
    {f₁ g₁ : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hf₁_diff : Differentiable ℝ f₁) (hg₁_diff : Differentiable ℝ g₁) :
    IsCliffordCauchyRiemann 3 1 (fun x ↦ f₁ x + realDual 3 1 (g₁ x)) ↔
      (∀ x, vecDerivDot 3 1 f₁ x = 0) ∧
      (∀ x, vecDerivWedge 3 1 f₁ x = -realDual 3 1 (vecDerivWedge 3 1 g₁ x)) ∧
      (∀ x, vecDerivDot 3 1 g₁ x = 0) := by
  let z : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun x ↦ f₁ x + realDual 3 1 (g₁ x)
  have hdual3 : ∀ y, realDual 3 1 (g₁ y) ∈ gradeSubmodule (realCliffordForm 3 1) 3 := fun y ↦ by
    have hmem := realDual_mem_gradeSubmodule 3 1 (by decide) (hg₁_grade y)
    simpa only [Nat.reduceAdd, Nat.reduceSub] using hmem
  have hg0 : (fun y ↦ gradeProj (realCliffordForm 3 1) 0 (z y)) = fun _ ↦ 0 := funext fun y ↦ by
    simp only [z, map_add, gradeProj_eq_zero_of_mem (k := 0) (j := 1) (by decide) (hf₁_grade y),
      gradeProj_eq_zero_of_mem (k := 0) (j := 3) (by decide) (hdual3 y), add_zero]
  have hg1 : (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) = f₁ := funext fun y ↦ by
    simp only [z, map_add, gradeProj_eq_self_of_mem (hf₁_grade y),
      gradeProj_eq_zero_of_mem (k := 1) (j := 3) (by decide) (hdual3 y), add_zero]
  have hg2 : (fun y ↦ gradeProj (realCliffordForm 3 1) 2 (z y)) = fun _ ↦ 0 := funext fun y ↦ by
    simp only [z, map_add, gradeProj_eq_zero_of_mem (k := 2) (j := 1) (by decide) (hf₁_grade y),
      gradeProj_eq_zero_of_mem (k := 2) (j := 3) (by decide) (hdual3 y), add_zero]
  have hg3 : (fun y ↦ gradeProj (realCliffordForm 3 1) 3 (z y)) =
      fun y ↦ realDual 3 1 (g₁ y) := funext fun y ↦ by
    simp only [z, map_add, gradeProj_eq_zero_of_mem (k := 3) (j := 1) (by decide) (hf₁_grade y),
      gradeProj_eq_self_of_mem (hdual3 y), zero_add]
  have hg4 : (fun y ↦ gradeProj (realCliffordForm 3 1) 4 (z y)) = fun _ ↦ 0 := funext fun y ↦ by
    simp only [z, map_add, gradeProj_eq_zero_of_mem (k := 4) (j := 1) (by decide) (hf₁_grade y),
      gradeProj_eq_zero_of_mem (k := 4) (j := 3) (by decide) (hdual3 y), add_zero]
  have hz_diff : Differentiable ℝ z :=
    hf₁_diff.add (differentiable_linearMap_comp (realDual 3 1).toLinearMap hg₁_diff)
  rw [isCliffordCauchyRiemann_iff]
  change Differentiable ℝ z ∧
    (∀ x, vecDerivDot 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) x = 0) ∧
    (∀ i : ℕ, 0 < i → i < 3 + 1 → ∀ x,
      vecDerivDot 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) (i + 1) (z y)) x =
        -vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) (i - 1) (z y)) x) ∧
    (∀ x, vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) (3 + 1 - 1) (z y)) x = 0) ↔ _
  simp only [Nat.reduceAdd, Nat.reduceSub, hg1, hg3]
  refine ⟨fun ⟨_, hdotf, hint, htopg⟩ ↦ ⟨hdotf, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hdotf, hwedgefg, hdotg⟩ ↦ ⟨hz_diff, hdotf, fun i hi0 hilt x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hi2 := hint 2 (by decide) (by decide) x
    simp only [Nat.reduceAdd, Nat.reduceSub, hg1, hg3] at hi2
    rw [vecDerivDot_realDual (hg₁_diff x)] at hi2
    exact neg_inj.mp (by simpa using hi2.symm)
  · have ht := htopg x
    rw [vecDerivWedge_realDual (hg₁_diff x)] at ht
    exact (realDual 3 1).injective (by simpa using ht)
  · have hi123 : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi123 with rfl | rfl | rfl
    · simp only [Nat.reduceAdd, Nat.reduceSub, hg2, hg0, vecDerivDot_const, vecDerivWedge_const,
        neg_zero]
    · simp only [Nat.reduceAdd, Nat.reduceSub, hg1, hg3]
      rw [vecDerivDot_realDual (hg₁_diff x), hwedgefg x, neg_neg]
    · simp only [Nat.reduceAdd, Nat.reduceSub, hg4, hg2, vecDerivDot_const, vecDerivWedge_const,
        neg_zero]
  · rw [vecDerivWedge_realDual (hg₁_diff x), hdotg x, map_zero]

end OddSectorThreeOne

/-! ### 2. Paired Source-Free Maxwell Fields and Dual Gauge Freedom in `Cℓ(3, 1)` -/

section PairedMaxwellAndGauge

private lemma contDiff_algebraMap_comp {p q : ℕ} {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : ContDiff ℝ 2 ϕ) :
    ContDiff ℝ 2 (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) := by
  have hfun : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) =
      fun y ↦ ϕ y • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    ext y; simp [Algebra.smul_def]
  rw [hfun]
  exact hϕ.smul (contDiff_const (c := (1 : CliffordAlgebra (realCliffordForm p q))))

private lemma differentiableAt_vecDeriv_algebraMap {p q : ℕ} {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : ContDiff ℝ 2 ϕ) (x : Fin (p + q) → ℝ) :
    DifferentiableAt ℝ
      (vecDeriv p q (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y))) x :=
  differentiableAt_vecDeriv_of_contDiffAt_two (contDiff_algebraMap_comp hϕ).contDiffAt

private lemma vecDerivWedge_mem_gradeSubmodule_two {p q : ℕ}
    {f : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hf_grade : ∀ y, f y ∈ gradeSubmodule (realCliffordForm p q) 1)
    (hf_diff : Differentiable ℝ f) (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q f x ∈ gradeSubmodule (realCliffordForm p q) 2 := by
  rw [vecDerivWedge_def]
  refine Submodule.sum_mem _ fun i _ ↦ vecWedge_mem_gradeSubmodule ?_ _
  have hproj : (fun y ↦ gradeProj (realCliffordForm p q) 1 (f y)) = f :=
    funext fun y ↦ gradeProj_eq_self_of_mem (hf_grade y)
  rw [← hproj, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) 1) (hf_diff x)]
  exact gradeProj_mem_gradeSubmodule 1 _

/-- **Paired Source-Free Maxwell Fields from the Odd CCR Sector**: if `(f₁, g₁)` are `C²`
1-vector fields in `Cℓ(3, 1)` solving the odd CCR system, then the two bivector field strengths
`F₁ := vecDerivWedge 3 1 f₁` and `F₃ := vecDerivWedge 3 1 g₁` take values in grade `2`, satisfy
`F₁ = -realDual 3 1 F₃` and `F₃ = realDual 3 1 F₁`, and are both monogenic (`∂ F₁ = 0` and
`∂ F₃ = 0`), i.e., paired source-free Maxwell fields. -/
theorem odd_ccr_paired_maxwell
    {f₁ g₁ : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1)
    (hf₁_c2 : ContDiff ℝ 2 f₁) (hg₁_c2 : ContDiff ℝ 2 g₁)
    (hccr : IsCliffordCauchyRiemann 3 1 (fun x ↦ f₁ x + realDual 3 1 (g₁ x))) :
    let F₁ := vecDerivWedge 3 1 f₁
    let F₃ := vecDerivWedge 3 1 g₁
    (∀ x, F₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 2) ∧
    (∀ x, F₃ x ∈ gradeSubmodule (realCliffordForm 3 1) 2) ∧
    (∀ x, F₁ x = -realDual 3 1 (F₃ x)) ∧
    (∀ x, F₃ x = realDual 3 1 (F₁ x)) ∧
    IsMonogenic 3 1 F₁ ∧
    IsMonogenic 3 1 F₃ := by
  intro F₁ F₃
  have hf₁_diff : Differentiable ℝ f₁ := hf₁_c2.differentiable two_ne_zero
  have hg₁_diff : Differentiable ℝ g₁ := hg₁_c2.differentiable two_ne_zero
  obtain ⟨_, hwedge_fg, _⟩ :=
    (isCliffordCauchyRiemann_odd_three_one_iff hf₁_grade hg₁_grade hf₁_diff hg₁_diff).mp hccr
  have hF₁_diff : Differentiable ℝ F₁ :=
    fun x ↦ differentiableAt_vecDerivWedge_of_contDiffAt_two hf₁_c2.contDiffAt
  have hF₃_diff : Differentiable ℝ F₃ :=
    fun x ↦ differentiableAt_vecDerivWedge_of_contDiffAt_two hg₁_c2.contDiffAt
  have hF₁_dual : ∀ x, F₁ x = -realDual 3 1 (F₃ x) := hwedge_fg
  have hF₃_dual : ∀ x, F₃ x = realDual 3 1 (F₁ x) := fun x ↦ by
    rw [hF₁_dual x, map_neg, realDual_realDual_three_one, neg_neg]
  have hF₁_wedge : ∀ x, vecDerivWedge 3 1 F₁ x = 0 := fun x ↦
    vecDerivWedge_vecDerivWedge_eq_zero hf₁_c2.contDiffAt
  have hF₃_wedge : ∀ x, vecDerivWedge 3 1 F₃ x = 0 := fun x ↦
    vecDerivWedge_vecDerivWedge_eq_zero hg₁_c2.contDiffAt
  refine ⟨fun x ↦ vecDerivWedge_mem_gradeSubmodule_two hf₁_grade hf₁_diff x,
    fun x ↦ vecDerivWedge_mem_gradeSubmodule_two hg₁_grade hg₁_diff x,
    hF₁_dual, hF₃_dual, (isMonogenic_iff 3 1 F₁).mpr ⟨hF₁_diff, fun x ↦ ?_⟩,
    (isMonogenic_iff 3 1 F₃).mpr ⟨hF₃_diff, fun x ↦ ?_⟩⟩
  · have hF₁_eq : F₁ = fun y ↦ -realDual 3 1 (F₃ y) := funext hF₁_dual
    rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hF₁_wedge x, add_zero, hF₁_eq, vecDerivDot_neg,
      vecDerivDot_realDual (hF₃_diff x), hF₃_wedge x, map_zero, neg_zero]
  · have hF₃_eq : F₃ = fun y ↦ realDual 3 1 (F₁ y) := funext hF₃_dual
    rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hF₃_wedge x, add_zero, hF₃_eq,
      vecDerivDot_realDual (hF₁_diff x), hF₁_wedge x, map_zero]

/-- **Gauge Invariance of Field Strength**: adding a scalar gradient `∂ϕ` to a `C²` potential `A`
leaves `∂ ∧ A` unchanged. -/
private theorem vecDerivWedge_add_vecDeriv_algebraMap {p q : ℕ}
    {A : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hA : ContDiff ℝ 2 A) (hϕ : ContDiff ℝ 2 ϕ) :
    vecDerivWedge p q (fun x ↦
      A x + vecDeriv p q (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) x) =
      vecDerivWedge p q A := by
  ext x
  have hΛ_c2 := contDiff_algebraMap_comp (p := p) (q := q) hϕ
  have hgrad : vecDeriv p q (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) =
      vecDerivWedge p q (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) :=
    funext fun y ↦ vecDeriv_algebraMap_eq_vecDerivWedge (hϕ.differentiable two_ne_zero y)
  rw [vecDerivWedge_add (hA.differentiable two_ne_zero x)
      (differentiableAt_vecDeriv_algebraMap hϕ x),
    hgrad, vecDerivWedge_vecDerivWedge_eq_zero hΛ_c2.contDiffAt, add_zero]

/-- **Lorenz-Gauge Divergence Shift**: for a `C²` potential `A` and `C²` scalar function `ϕ`,
`∂ · (A + ∂ϕ) = ∂ · A + ∂²ϕ`. -/
theorem vecDerivDot_add_vecDeriv_algebraMap {p q : ℕ}
    {A : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hA : ContDiff ℝ 2 A) (hϕ : ContDiff ℝ 2 ϕ) (x : Fin (p + q) → ℝ) :
    vecDerivDot p q (fun y ↦
      A y +
        vecDeriv p q (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)) y) x =
      vecDerivDot p q A x +
        vecDerivSq p q (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)) x := by
  have hΛ_c2 := contDiff_algebraMap_comp (p := p) (q := q) hϕ
  have hgrad : vecDeriv p q (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)) =
      vecDerivWedge p q (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)) :=
    funext fun z ↦ vecDeriv_algebraMap_eq_vecDerivWedge (hϕ.differentiable two_ne_zero z)
  have hdot0 : vecDerivDot p q
      (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)) = fun _ ↦ 0 :=
    funext fun z ↦ vecDerivDot_algebraMap_eq_zero (hϕ.differentiable two_ne_zero z)
  rw [vecDerivDot_add (hA.differentiable two_ne_zero x)
      (differentiableAt_vecDeriv_algebraMap hϕ x),
    vecDerivSq_eq_dot_wedge_add_wedge_dot hΛ_c2.contDiffAt, hgrad, hdot0, vecDerivWedge_const,
    add_zero]

/-- **Independent Dual Gauge Freedom and Harmonic Difference**: if
`f₁ = A + ∂λ₁` and `g₁ = A + ∂λ₂` for a `C²` 1-vector potential `A` and `C²` scalar functions
`λ₁, λ₂`, then `∂ ∧ f₁ = ∂ ∧ A = ∂ ∧ g₁`, and if both `∂ · f₁ = 0` and `∂ · g₁ = 0`, then
`∂²(λ₁ - λ₂) = 0`. -/
theorem odd_ccr_gauge_harmonic_diff
    {A : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    {lam₁ lam₂ : (Fin (3 + 1) → ℝ) → ℝ}
    (hA : ContDiff ℝ 2 A) (hlam₁ : ContDiff ℝ 2 lam₁) (hlam₂ : ContDiff ℝ 2 lam₂) :
    let f₁ := fun x ↦
      A x +
        vecDeriv 3 1 (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ y)) x
    let g₁ := fun x ↦
      A x +
        vecDeriv 3 1 (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₂ y)) x
    vecDerivWedge 3 1 f₁ = vecDerivWedge 3 1 A ∧
    vecDerivWedge 3 1 g₁ = vecDerivWedge 3 1 A ∧
    ((∀ x, vecDerivDot 3 1 f₁ x = 0) → (∀ x, vecDerivDot 3 1 g₁ x = 0) →
      ∀ x, vecDerivSq 3 1
        (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ y - lam₂ y))
        x = 0) := by
  intro f₁ g₁
  refine ⟨vecDerivWedge_add_vecDeriv_algebraMap hA hlam₁,
    vecDerivWedge_add_vecDeriv_algebraMap hA hlam₂, fun hf₁ hg₁ x ↦ ?_⟩
  have h1 := vecDerivDot_add_vecDeriv_algebraMap hA hlam₁ x
  have h2 := vecDerivDot_add_vecDeriv_algebraMap hA hlam₂ x
  rw [hf₁ x] at h1
  rw [hg₁ x] at h2
  have hsq1 : vecDerivSq 3 1
      (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ y)) x =
      -vecDerivDot 3 1 A x :=
    eq_neg_of_add_eq_zero_right h1.symm
  have hsq2 : vecDerivSq 3 1
      (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₂ y)) x =
      -vecDerivDot 3 1 A x :=
    eq_neg_of_add_eq_zero_right h2.symm
  have hdiff_fun :
      (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ y - lam₂ y)) =
      fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ y) -
        algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₂ y) :=
    funext fun y ↦ map_sub _ _ _
  have hΛ₁_c2 := contDiff_algebraMap_comp (p := 3) (q := 1) hlam₁
  have hΛ₂_c2 := contDiff_algebraMap_comp (p := 3) (q := 1) hlam₂
  have hvd_sub :
      vecDeriv 3 1 (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ y) -
        algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₂ y)) =
      fun y ↦
        vecDeriv 3 1 (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₁ z)) y -
        vecDeriv 3 1 (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (lam₂ z)) y :=
    funext fun y ↦ vecDeriv_sub (hΛ₁_c2.differentiable two_ne_zero y)
      (hΛ₂_c2.differentiable two_ne_zero y)
  rw [hdiff_fun, vecDerivSq_def, hvd_sub,
    vecDeriv_sub (differentiableAt_vecDeriv_algebraMap hlam₁ x)
      (differentiableAt_vecDeriv_algebraMap hlam₂ x),
    ← vecDerivSq_def, ← vecDerivSq_def, hsq1, hsq2, sub_self]

end PairedMaxwellAndGauge

/-! ### 3. Real Lorentzian Self-Duality Obstruction and Euclidean `Cℓ(4, 0)` Specialization -/

section SelfDualityAndEuclidean

/-- **Real Lorentzian Self-Duality Obstruction in `Cℓ(3, 1)`**: because `I² = -1` over `ℝ`, any
multivector `X : CliffordAlgebra (realCliffordForm 3 1)` satisfying `X = X * I⁻¹` or
`X = -(X * I⁻¹)` vanishes identically. -/
theorem realDual_fixed_eq_zero_three_one {X : CliffordAlgebra (realCliffordForm 3 1)}
    (h : X = realDual 3 1 X ∨ X = -realDual 3 1 X) : X = 0 := by
  have hneg : X = -X := by
    rcases h with hpos | hneg
    · have h1 := congrArg (realDual 3 1) hpos
      rw [realDual_realDual_three_one, ← hpos] at h1
      exact h1
    · have h1 := congrArg (realDual 3 1) hneg
      rw [map_neg, realDual_realDual_three_one, neg_neg] at h1
      rw [h1] at hneg
      exact hneg
  have h2 : (2 : ℝ) • X = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (isUnit_of_invertible (2 : ℝ)).smul_eq_zero.mp h2

private lemma realPseudoscalar_three_one_eq_mul :
    realPseudoscalar 3 1 = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
  have huniv : (Finset.univ : Finset (Fin (3 + 1))) = {0, 1, 2, 3} := by decide
  rw [realPseudoscalar_def, huniv,
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
    basis_singleton]
  simp only [Pi.basisFun_apply, ← stdVec_def, mul_assoc]

private lemma realDual_three_one_e2_mul_e3 :
    realDual 3 1 (stdVec 3 1 2 * stdVec 3 1 3) = -(stdVec 3 1 0 * stdVec 3 1 1) := by
  have h20 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
  have h21 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)
  have h30 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 0) (by decide)
  have h31 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 1) (by decide)
  have h32 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 2) (by decide)
  have hmul : (stdVec 3 1 2 * stdVec 3 1 3) * realPseudoscalar 3 1 =
      stdVec 3 1 0 * stdVec 3 1 1 := by
    rw [realPseudoscalar_three_one_eq_mul]
    calc (stdVec 3 1 2 * stdVec 3 1 3) *
          (stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3)
        = (stdVec 3 1 2 * (stdVec 3 1 3 * stdVec 3 1 0)) *
            stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
          simp only [mul_assoc]
      _ = -((stdVec 3 1 2 * stdVec 3 1 0) * stdVec 3 1 3 *
            stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3) := by
          rw [h30]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = stdVec 3 1 0 * (stdVec 3 1 2 * (stdVec 3 1 3 * stdVec 3 1 1)) *
            stdVec 3 1 2 * stdVec 3 1 3 := by
          rw [h20]; simp only [neg_mul, neg_neg, mul_assoc]
      _ = -(stdVec 3 1 0 * ((stdVec 3 1 2 * stdVec 3 1 1) * stdVec 3 1 3) *
            stdVec 3 1 2 * stdVec 3 1 3) := by
          rw [h31]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * (stdVec 3 1 3 * stdVec 3 1 2)) *
            stdVec 3 1 3 := by
          rw [h21]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(stdVec 3 1 0 * stdVec 3 1 1 * ((stdVec 3 1 2 * stdVec 3 1 2) *
            (stdVec 3 1 3 * stdVec 3 1 3))) := by
          rw [h32]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = stdVec 3 1 0 * stdVec 3 1 1 := by
          rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one, one_mul,
            stdVec_sq, realCliffordWeight_of_le (by decide), map_neg, map_one, mul_neg, neg_neg,
            mul_one]
  rw [realDual_apply, realPseudoscalarInv_three_one, mul_neg, hmul]

private lemma vecDerivDot_coord_smul_stdVec (p q : ℕ) (j k : Fin (p + q))
    (x : Fin (p + q) → ℝ) :
    vecDerivDot p q (fun y ↦ y j • stdVec p q k) x = if j = k then 1 else 0 := by
  rw [vecDerivDot_smul_const (differentiable_apply j x) (stdVec p q k), Finset.sum_eq_single j]
  · rw [fderiv_coord_single, Pi.single_eq_same, one_smul, recipVec_def, map_smul,
      LinearMap.smul_apply, stdVec_def, vecDot_ι]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, QuadraticMap.associated_eq_self_apply, realCliffordForm_apply_single,
        one_pow, mul_one, Algebra.smul_def, ← map_mul, realCliffordWeight_mul_self, map_one]
    · rw [ite_eq_right hjk,
        QuadraticMap.associated_isOrtho.mpr (isOrtho_realCliffordForm_single hjk 1 1),
        map_zero, smul_zero]
  · intro i _ hij
    rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private lemma vecDerivWedge_coord_smul_stdVec {p q : ℕ} {j k : Fin (p + q)} (hjk : j ≠ k)
    (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (fun y ↦ y j • stdVec p q k) x =
      realCliffordWeight p q j • (stdVec p q j * stdVec p q k) := by
  rw [vecDerivWedge_smul_const (differentiable_apply j x) (stdVec p q k), Finset.sum_eq_single j]
  · rw [fderiv_coord_single, Pi.single_eq_same, one_smul, recipVec_def, map_smul,
      LinearMap.smul_apply, stdVec_def,
      vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single hjk 1 1), ← stdVec_def, ← stdVec_def]
  · intro i _ hij
    rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private lemma differentiable_coord_smul {p q : ℕ} (j : Fin (p + q))
    (B : CliffordAlgebra (realCliffordForm p q)) :
    Differentiable ℝ (fun x : Fin (p + q) → ℝ ↦ x j • B) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) ↦ ℝ) j).smulRight B).differentiable

/-- **Lorentzian Self-Duality Obstruction vs Non-Trivial Paired Odd CCR Solution**:
in `Cℓ(3, 1)`, any field `A` satisfying `∂ ∧ A(x) = ±(∂ ∧ A(x)) I⁻¹` has `∂ ∧ A(x) = 0`, whereas
`f₁(x) = x₁ e₀` and `g₁(x) = -x₃ e₂` form a smooth, non-trivial odd CCR solution with
`∂ ∧ f₁(0) = -e₀ e₁ ≠ 0` and `∂ ∧ g₁(0) = -e₂ e₃ ≠ 0`. -/
theorem counterexample_sec3_lorentzian_self_dual_trivial :
    (∀ (A : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1)) (x : Fin (3 + 1) → ℝ),
      (vecDerivWedge 3 1 A x = realDual 3 1 (vecDerivWedge 3 1 A x) ∨
        vecDerivWedge 3 1 A x = -realDual 3 1 (vecDerivWedge 3 1 A x)) →
      vecDerivWedge 3 1 A x = 0) ∧
    (let f₁ : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
        fun x ↦ x 1 • stdVec 3 1 0
      let g₁ : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
        fun x ↦ -(x 3 • stdVec 3 1 2)
      IsCliffordCauchyRiemann 3 1 (fun x ↦ f₁ x + realDual 3 1 (g₁ x)) ∧
        vecDerivWedge 3 1 f₁ 0 ≠ 0 ∧
        vecDerivWedge 3 1 g₁ 0 ≠ 0) := by
  refine ⟨fun _ _ h ↦ realDual_fixed_eq_zero_three_one h, ?_⟩
  intro f₁ g₁
  have hf₁_grade : ∀ x, f₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1 := fun x ↦
    Submodule.smul_mem _ _ (stdVec_def 3 1 0 ▸ ι_mem_gradeSubmodule_one _)
  have hg₁_grade : ∀ x, g₁ x ∈ gradeSubmodule (realCliffordForm 3 1) 1 := fun x ↦
    neg_mem (Submodule.smul_mem _ _ (stdVec_def 3 1 2 ▸ ι_mem_gradeSubmodule_one _))
  have hf₁_diff : Differentiable ℝ f₁ := differentiable_coord_smul 1 (stdVec 3 1 0)
  have hg₁_diff : Differentiable ℝ g₁ := (differentiable_coord_smul 3 (stdVec 3 1 2)).neg
  have hwf : ∀ x, vecDerivWedge 3 1 f₁ x = -(stdVec 3 1 0 * stdVec 3 1 1) := fun x ↦ by
    dsimp only [f₁]
    rw [vecDerivWedge_coord_smul_stdVec (by decide) x, realCliffordWeight_of_lt (by decide),
      one_smul, stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)]
  have hwg : ∀ x, vecDerivWedge 3 1 g₁ x = -(stdVec 3 1 2 * stdVec 3 1 3) := fun x ↦ by
    dsimp only [g₁]
    rw [vecDerivWedge_neg, vecDerivWedge_coord_smul_stdVec (by decide) x,
      realCliffordWeight_of_le (by decide), neg_one_smul, neg_neg,
      stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 2) (by decide)]
  refine ⟨(isCliffordCauchyRiemann_odd_three_one_iff hf₁_grade hg₁_grade hf₁_diff hg₁_diff).mpr
      ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [f₁]
    rw [vecDerivDot_coord_smul_stdVec, ite_eq_right (by decide)]
  · rw [hwf x, hwg x, map_neg, neg_neg, realDual_three_one_e2_mul_e3]
  · dsimp only [g₁]
    rw [vecDerivDot_neg, vecDerivDot_coord_smul_stdVec, ite_eq_right (by decide), neg_zero]
  · rw [hwf 0, neg_ne_zero]
    exact stdVec_mul_stdVec_ne_zero (by decide)
  · rw [hwg 0, neg_ne_zero]
    exact stdVec_mul_stdVec_ne_zero (by decide)

/-- In Euclidean signature `Cℓ(4, 0)`, the pseudoscalar `I = e₀ e₁ e₂ e₃` satisfies `I² = 1`. -/
theorem realPseudoscalar_four_zero_sq :
    realPseudoscalar 4 0 * realPseudoscalar 4 0 = 1 := by
  have hexp : ((4 + 0).choose 2 + 0) = 6 := by decide
  rw [realPseudoscalar_sq, hexp]
  norm_num

/-- In Euclidean signature `Cℓ(4, 0)`, pseudoscalar duality `realDual 4 0` is an involution:
`realDual 4 0 (realDual 4 0 X) = X`. -/
theorem realDual_realDual_four_zero (X : CliffordAlgebra (realCliffordForm 4 0)) :
    realDual 4 0 (realDual 4 0 X) = X := by
  have hinv : realPseudoscalarInv 4 0 = realPseudoscalar 4 0 := by
    have hexp : ((4 + 0).choose 2 + 0) = 6 := by decide
    rw [realPseudoscalarInv_eq_smul, hexp]
    norm_num
  rw [realDual_apply, realDual_apply, mul_assoc, hinv, realPseudoscalar_four_zero_sq, mul_one]

/-- **Euclidean `Cℓ(4, 0)` Anti-Self-Dual Maxwell Specialization**: for any `C²` 1-vector potential
`A : (Fin (4 + 0) → ℝ) → CliffordAlgebra (realCliffordForm 4 0)` satisfying `∂ · A = 0` and
`∂ ∧ A = -(∂ ∧ A) I⁻¹`, the odd multivector `z(x) = A(x) + A(x) I⁻¹` satisfies
`IsCliffordCauchyRiemann 4 0 z` and `F = ∂ ∧ A` satisfies `IsMonogenic 4 0 F` (`∂ F = 0`). -/
theorem antiSelfDual_maxwell_four_zero
    {A : (Fin (4 + 0) → ℝ) → CliffordAlgebra (realCliffordForm 4 0)}
    (hA_grade : ∀ x, A x ∈ gradeSubmodule (realCliffordForm 4 0) 1)
    (hA_c2 : ContDiff ℝ 2 A)
    (hA_dot : ∀ x, vecDerivDot 4 0 A x = 0)
    (hA_asd : ∀ x, vecDerivWedge 4 0 A x = -realDual 4 0 (vecDerivWedge 4 0 A x)) :
    IsCliffordCauchyRiemann 4 0 (fun x ↦ A x + realDual 4 0 (A x)) ∧
    IsMonogenic 4 0 (vecDerivWedge 4 0 A) := by
  have _ := hA_grade
  have hA_diff : Differentiable ℝ A := hA_c2.differentiable two_ne_zero
  have hz_diff : Differentiable ℝ (fun x ↦ A x + realDual 4 0 (A x)) :=
    hA_diff.add (differentiable_linearMap_comp (realDual 4 0).toLinearMap hA_diff)
  have hF_diff : Differentiable ℝ (vecDerivWedge 4 0 A) :=
    fun x ↦ differentiableAt_vecDerivWedge_of_contDiffAt_two hA_c2.contDiffAt
  have hF_wedge : ∀ x, vecDerivWedge 4 0 (vecDerivWedge 4 0 A) x = 0 := fun x ↦
    vecDerivWedge_vecDerivWedge_eq_zero hA_c2.contDiffAt
  refine ⟨(isMonogenic_iff_isCliffordCauchyRiemann 4 0 _).mp
      ((isMonogenic_iff 4 0 _).mpr ⟨hz_diff, fun x ↦ ?_⟩),
    (isMonogenic_iff 4 0 _).mpr ⟨hF_diff, fun x ↦ ?_⟩⟩
  · have hvdA : vecDeriv 4 0 A x = vecDerivWedge 4 0 A x := by
      rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hA_dot x, zero_add]
    have hdualA_diff : DifferentiableAt ℝ (fun y ↦ realDual 4 0 (A y)) x :=
      differentiableAt_linearMap_comp (realDual 4 0).toLinearMap (hA_diff x)
    rw [vecDeriv_add (hA_diff x) hdualA_diff, vecDeriv_realDual (hA_diff x), hvdA]
    conv_lhs => lhs; rw [hA_asd x]
    exact neg_add_cancel _
  · have hdotF : vecDerivDot 4 0 (vecDerivWedge 4 0 A) x =
        vecDerivDot 4 0 (fun y ↦ -realDual 4 0 (vecDerivWedge 4 0 A y)) x := by
      congr 1
      exact funext hA_asd
    simp only [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hF_wedge x, add_zero]
    exact hdotF.trans
      (by rw [vecDerivDot_neg, vecDerivDot_realDual (hF_diff x), hF_wedge x, map_zero, neg_zero])

private lemma realPseudoscalar_four_zero_eq_mul :
    realPseudoscalar 4 0 = stdVec 4 0 0 * stdVec 4 0 1 * stdVec 4 0 2 * stdVec 4 0 3 := by
  have huniv : (Finset.univ : Finset (Fin (4 + 0))) = {0, 1, 2, 3} := by decide
  rw [realPseudoscalar_def, huniv,
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 4 0) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 4 0) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 4 0) (by decide),
    basis_singleton]
  simp only [Pi.basisFun_apply, ← stdVec_def, mul_assoc]

private lemma realDual_four_zero_e0_mul_e1 :
    realDual 4 0 (stdVec 4 0 0 * stdVec 4 0 1) = -(stdVec 4 0 2 * stdVec 4 0 3) := by
  have hinv : realPseudoscalarInv 4 0 = realPseudoscalar 4 0 := by
    have hexp : ((4 + 0).choose 2 + 0) = 6 := by decide
    rw [realPseudoscalarInv_eq_smul, hexp]
    norm_num
  have h10 := stdVec_mul_swap (p := 4) (q := 0) (i := 1) (j := 0) (by decide)
  rw [realDual_apply, hinv, realPseudoscalar_four_zero_eq_mul]
  calc (stdVec 4 0 0 * stdVec 4 0 1) *
        (stdVec 4 0 0 * stdVec 4 0 1 * stdVec 4 0 2 * stdVec 4 0 3)
      = (stdVec 4 0 0 * (stdVec 4 0 1 * stdVec 4 0 0)) *
          stdVec 4 0 1 * stdVec 4 0 2 * stdVec 4 0 3 := by
        simp only [mul_assoc]
    _ = -((stdVec 4 0 0 * stdVec 4 0 0) * (stdVec 4 0 1 * stdVec 4 0 1) *
          (stdVec 4 0 2 * stdVec 4 0 3)) := by
        rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(stdVec 4 0 2 * stdVec 4 0 3) := by
        rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one, one_mul,
          stdVec_sq, realCliffordWeight_of_lt (by decide), map_one, one_mul]

private lemma realDual_four_zero_e2_mul_e3 :
    realDual 4 0 (stdVec 4 0 2 * stdVec 4 0 3) = -(stdVec 4 0 0 * stdVec 4 0 1) := by
  have h := congrArg (realDual 4 0) realDual_four_zero_e0_mul_e1
  rw [realDual_realDual_four_zero, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- **Counterexample to the Sign-Omitted Anti-Self-Dual Equation (`\label{eqn:odd2sol}` /
`\label{eqn. asd}`) in `Cℓ(4, 0)`**: the explicit 1-vector potential
`A(x) = x₁ e₀ - x₀ e₁ + x₃ e₂ - x₂ e₃` satisfies `∂ · A = 0`, `∂ ∧ A = -(∂ ∧ A) I⁻¹`, and
`∂ ∧ A(0) = -2 (e₀ e₁ + e₂ e₃) ≠ 0`, so `∂ ∧ A(0) ≠ +(∂ ∧ A(0)) I⁻¹`. -/
theorem counterexample_sec3_asd_sign_four_zero :
    let A : (Fin (4 + 0) → ℝ) → CliffordAlgebra (realCliffordForm 4 0) :=
      fun x ↦ x 1 • stdVec 4 0 0 - x 0 • stdVec 4 0 1 +
        x 3 • stdVec 4 0 2 - x 2 • stdVec 4 0 3
    (∀ x, vecDerivDot 4 0 A x = 0) ∧
    (∀ x, vecDerivWedge 4 0 A x = -realDual 4 0 (vecDerivWedge 4 0 A x)) ∧
    vecDerivWedge 4 0 A 0 ≠ 0 ∧
    vecDerivWedge 4 0 A 0 ≠ realDual 4 0 (vecDerivWedge 4 0 A 0) := by
  intro A
  have hd0 : Differentiable ℝ (fun x : Fin (4 + 0) → ℝ ↦ x 1 • stdVec 4 0 0) :=
    differentiable_coord_smul 1 _
  have hd1 : Differentiable ℝ (fun x : Fin (4 + 0) → ℝ ↦ x 0 • stdVec 4 0 1) :=
    differentiable_coord_smul 0 _
  have hd2 : Differentiable ℝ (fun x : Fin (4 + 0) → ℝ ↦ x 3 • stdVec 4 0 2) :=
    differentiable_coord_smul 3 _
  have hd3 : Differentiable ℝ (fun x : Fin (4 + 0) → ℝ ↦ x 2 • stdVec 4 0 3) :=
    differentiable_coord_smul 2 _
  have hwedge : ∀ x, vecDerivWedge 4 0 A x =
      (-2 : ℝ) • (stdVec 4 0 0 * stdVec 4 0 1 + stdVec 4 0 2 * stdVec 4 0 3) := fun x ↦ by
    dsimp only [A]
    rw [vecDerivWedge_sub (((hd0.fun_sub hd1).fun_add hd2) x) (hd3 x),
      vecDerivWedge_add ((hd0.fun_sub hd1) x) (hd2 x), vecDerivWedge_sub (hd0 x) (hd1 x),
      vecDerivWedge_coord_smul_stdVec (by decide) x,
      vecDerivWedge_coord_smul_stdVec (by decide) x,
      vecDerivWedge_coord_smul_stdVec (by decide) x,
      vecDerivWedge_coord_smul_stdVec (by decide) x,
      realCliffordWeight_of_lt (by decide), realCliffordWeight_of_lt (by decide),
      realCliffordWeight_of_lt (by decide), realCliffordWeight_of_lt (by decide),
      one_smul, one_smul, one_smul, one_smul,
      stdVec_mul_swap (p := 4) (q := 0) (i := 1) (j := 0) (by decide),
      stdVec_mul_swap (p := 4) (q := 0) (i := 3) (j := 2) (by decide)]
    module
  have hne : vecDerivWedge 4 0 A 0 ≠ 0 := by
    rw [hwedge 0]
    intro h0
    let b := basis (realCliffordForm 4 0) (Pi.basisFun ℝ (Fin (4 + 0)))
    have hb01 : stdVec 4 0 0 * stdVec 4 0 1 = b {0, 1} := by
      rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 4 0) (by decide),
        basis_singleton, Pi.basisFun_apply, Pi.basisFun_apply, ← stdVec_def, ← stdVec_def]
    have hb23 : stdVec 4 0 2 * stdVec 4 0 3 = b {2, 3} := by
      rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 4 0) (by decide),
        basis_singleton, Pi.basisFun_apply, Pi.basisFun_apply, ← stdVec_def, ← stdVec_def]
    rw [hb01, hb23] at h0
    have hcoeff := congrArg (fun z ↦ b.repr z {0, 1}) h0
    have hne_set : ({0, 1} : Finset (Fin (4 + 0))) ≠ {2, 3} := by decide
    simp only [map_smul, map_add, map_zero, Finsupp.smul_apply, Finsupp.add_apply,
      Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne_set, smul_eq_mul, mul_one, add_zero] at hcoeff
    norm_num at hcoeff
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, hne, fun heq ↦ ?_⟩
  · dsimp only [A]
    rw [vecDerivDot_sub (((hd0.fun_sub hd1).fun_add hd2) x) (hd3 x),
      vecDerivDot_add ((hd0.fun_sub hd1) x) (hd2 x), vecDerivDot_sub (hd0 x) (hd1 x),
      vecDerivDot_coord_smul_stdVec, vecDerivDot_coord_smul_stdVec,
      vecDerivDot_coord_smul_stdVec, vecDerivDot_coord_smul_stdVec,
      ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide)]
    simp
  · rw [hwedge x, map_smul, map_add, realDual_four_zero_e0_mul_e1, realDual_four_zero_e2_mul_e3,
      ← neg_add, add_comm (stdVec 4 0 2 * stdVec 4 0 3), smul_neg, neg_neg]
  · have hasd : vecDerivWedge 4 0 A 0 = -realDual 4 0 (vecDerivWedge 4 0 A 0) := by
      rw [hwedge 0, map_smul, map_add, realDual_four_zero_e0_mul_e1, realDual_four_zero_e2_mul_e3,
        ← neg_add, add_comm (stdVec 4 0 2 * stdVec 4 0 3), smul_neg, neg_neg]
    rw [← heq] at hasd
    have h2 : (2 : ℝ) • vecDerivWedge 4 0 A 0 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hasd
    exact hne ((isUnit_of_invertible (2 : ℝ)).smul_eq_zero.mp h2)

end SelfDualityAndEuclidean

end Papers.arxiv_2308_01736

end
