module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.PotentialAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scarf II Complex Potential Algebra, Erratum 7, Casimir, and Cross-Commutators

Formalization of the index-free complex potential-algebra generators $(C^\pm, C^0)$ on
`HierarchySpace`, the disproofs and sharp repairs for the printed $C^+$ and $[C^-, C^+]$ errata
(`\label{ces}` and `\label{su11b}`), the complex Casimir identity and bridge to `IsSl2Triple` and
`TauCeti.sl2Casimir`, and the vanishing of all nine cross-commutators $[C^i, A^j] = 0$
(Sections 3.2–3.3 of Acar, Acevedo, and Kuru, `arXiv:2309.06044v2`).

## Main declarations

* **Index-free complex generators**: `complexGenMinus`, `complexGenMinus_def`,
  `complexGenMinus_hierarchySector`, `complexGenPlus`, `complexGenPlus_def`,
  `complexGenPlus_hierarchySector`, `complexGenPlusPrinted`, `complexGenPlusPrinted_def`,
  `complexGenPlusPrinted_hierarchySector`, `complexGenZero`, `complexGenZero_def`,
  `complexGenZero_hierarchySector`.
* **Commutators, Erratum 7, Casimir & `IsSl2Triple`**: `lie_complexGenMinus_complexGenPlus`,
  `lie_complexGenMinus_complexGenPlus_ne_printed`, `lie_realGenZero_complexGenPlusPrinted_ne_zero`,
  `lie_complexGenMinus_complexGenPlusPrinted_ne`, `lie_complexGenZero_complexGenPlus`,
  `lie_complexGenZero_complexGenMinus`, `complexCasimir`, `complexCasimir_def`,
  `complexCasimir_eq_alt`, `complexCasimir_eq_quarter_hamiltonian_add_one`,
  `complexCasimir_eq_realCasimir`, `isSl2Triple_complexGen`, `sl2Casimir_complexGen_eq`,
  `lie_complexGenPlus_complexCasimir`, `lie_complexGenMinus_complexCasimir`,
  `lie_complexGenZero_complexCasimir`.
* **Mutual cross-commutators $[C^i, A^j] = 0$**: `lie_complexGenPlus_realGenPlus`,
  `lie_complexGenPlus_realGenMinus`, `lie_complexGenPlus_realGenZero`,
  `lie_complexGenMinus_realGenPlus`, `lie_complexGenMinus_realGenMinus`,
  `lie_complexGenMinus_realGenZero`, `lie_complexGenZero_realGenPlus`,
  `lie_complexGenZero_realGenMinus`, `lie_complexGenZero_realGenZero`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, Section 3.2
  (`\label{ces}`–`\label{h12hcc}`, lines 411–434): complex hierarchy generators, commutation
  relations, and Casimir identities.
- Section 3.3 (lines 439–445): mutual commutation $[C^i, A^j] = 0$ of real and complex generator
  triples.

## Formalization Notes

1. **Erratum 7a (Eq. `\label{ces}`, line 414)**: the printed raising generator uses
   $C_{\alpha,\beta+2}^+$ mapping into sector $(\alpha + 2i, \beta + 2)$, which fails to commute
   with $A^0$ and fails to close $[C^-, C^+]$ onto $\pm 2i C^0$
   (`lie_realGenZero_complexGenPlusPrinted_ne_zero`,
   `lie_complexGenMinus_complexGenPlusPrinted_ne`); repaired as
   $\frac{1}{2} C_{\alpha+2i,\beta}^+$ into sector $(\alpha + 2i, \beta)$ (`complexGenPlus`).
2. **Erratum 7b (Eq. `\label{su11b}`, line 419)**: with repaired $C^+$, the commutator is
   $[C^-, C^+] = -2i C^0$, not $+2i C^0$, because $\mu_\alpha - \mu_{\alpha+2i} = -4i\alpha$
   (`lie_complexGenMinus_complexGenPlus`, `lie_complexGenMinus_complexGenPlus_ne_printed`).
-/

public section

open scoped DirectSum ContDiff

namespace Papers.arxiv_2309_06044

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Index-Free Complex Generators on `HierarchySpace` -/

/-- Index-free complex lowering generator $C^-$ mapping sector $(\alpha, \beta)$ to
$(\alpha - 2i, \beta)$ via $\frac{1}{2} C_{\alpha, \beta}^-$. -/
noncomputable def complexGenMinus : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (hierarchySector (p.1 - 2 * Complex.I) p.2).comp
      ((2 : ℂ)⁻¹ • complexShiftMinus p.1 p.2))

/-- Definitional formula for `complexGenMinus`. -/
theorem complexGenMinus_def :
    complexGenMinus = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (hierarchySector (p.1 - 2 * Complex.I) p.2).comp
        ((2 : ℂ)⁻¹ • complexShiftMinus p.1 p.2)) := by rfl

/-- Sector action of `complexGenMinus`. -/
@[simp, grind =] theorem complexGenMinus_hierarchySector (α β : ℂ) (f : SmoothFun) :
    complexGenMinus (hierarchySector α β f) =
      hierarchySector (α - 2 * Complex.I) β ((2 : ℂ)⁻¹ • complexShiftMinus α β f) := by
  rw [complexGenMinus_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- **Erratum 7a repair**: index-free complex raising generator $C^+$ mapping sector
$(\alpha, \beta)$ to $(\alpha + 2i, \beta)$ via $\frac{1}{2} C_{\alpha + 2i, \beta}^+$. -/
noncomputable def complexGenPlus : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (hierarchySector (p.1 + 2 * Complex.I) p.2).comp
      ((2 : ℂ)⁻¹ • complexShiftPlus (p.1 + 2 * Complex.I) p.2))

/-- Definitional formula for `complexGenPlus`. -/
theorem complexGenPlus_def :
    complexGenPlus = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (hierarchySector (p.1 + 2 * Complex.I) p.2).comp
        ((2 : ℂ)⁻¹ • complexShiftPlus (p.1 + 2 * Complex.I) p.2)) := by rfl

/-- Sector action of `complexGenPlus`. -/
@[simp, grind =] theorem complexGenPlus_hierarchySector (α β : ℂ) (f : SmoothFun) :
    complexGenPlus (hierarchySector α β f) =
      hierarchySector (α + 2 * Complex.I) β
        ((2 : ℂ)⁻¹ • complexShiftPlus (α + 2 * Complex.I) β f) := by
  rw [complexGenPlus_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- Literal printed complex raising operator from Section 3.2 (`\label{ces}`, line 414) using
$C_{\alpha, \beta+2}^+$ into sector $(\alpha + 2i, \beta + 2)$, retained to state and prove
Erratum 7a. -/
noncomputable def complexGenPlusPrinted : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (hierarchySector (p.1 + 2 * Complex.I) (p.2 + 2)).comp
      ((2 : ℂ)⁻¹ • complexShiftPlus p.1 (p.2 + 2)))

/-- Definitional formula for `complexGenPlusPrinted`. -/
theorem complexGenPlusPrinted_def :
    complexGenPlusPrinted = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (hierarchySector (p.1 + 2 * Complex.I) (p.2 + 2)).comp
        ((2 : ℂ)⁻¹ • complexShiftPlus p.1 (p.2 + 2))) := by rfl

/-- Sector action of `complexGenPlusPrinted`. -/
@[simp, grind =] theorem complexGenPlusPrinted_hierarchySector (α β : ℂ) (f : SmoothFun) :
    complexGenPlusPrinted (hierarchySector α β f) =
      hierarchySector (α + 2 * Complex.I) (β + 2)
        ((2 : ℂ)⁻¹ • complexShiftPlus α (β + 2) f) := by
  rw [complexGenPlusPrinted_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- Index-free complex diagonal generator $C^0$ acting on sector $(\alpha, \beta)$ by multiplication
by $\alpha / 2$. -/
noncomputable def complexGenZero : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (p.1 / 2) • hierarchySector p.1 p.2)

/-- Definitional formula for `complexGenZero`. -/
theorem complexGenZero_def :
    complexGenZero = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (p.1 / 2) • hierarchySector p.1 p.2) := by rfl

/-- Sector action of `complexGenZero`. -/
@[simp, grind =] theorem complexGenZero_hierarchySector (α β : ℂ) (f : SmoothFun) :
    complexGenZero (hierarchySector α β f) = hierarchySector α β ((α / 2) • f) := by
  rw [complexGenZero_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.smul_apply,
    map_smul]
  dsimp only
  rw [hierarchySector_def]

/-! ### 2. Complex Lie Brackets, Erratum 7, Casimir & `IsSl2Triple` Bridge -/

private def constOneSmooth : SmoothFun := mkSmoothFun (fun _ ↦ 1) contDiff_const

private lemma val_constOneSmooth (x : ℝ) : constOneSmooth.val x = 1 := by
  dsimp only [constOneSmooth]; rw [val_mkSmoothFun]

private lemma deriv_constOneSmooth (x : ℝ) : deriv constOneSmooth.val x = 0 := by
  dsimp only [constOneSmooth]; rw [val_mkSmoothFun, deriv_const]

/-- **Erratum 7b repair**: complex ladder commutator $[C^-, C^+] = -2i C^0$ on
`HierarchySpace`. -/
theorem lie_complexGenMinus_complexGenPlus :
    ⁅complexGenMinus, complexGenPlus⁆ = (-2 * Complex.I) • complexGenZero :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenMinus (complexGenPlus (hierarchySector α β f)) -
        complexGenPlus (complexGenMinus (hierarchySector α β f)) =
      (-2 * Complex.I) • complexGenZero (hierarchySector α β f)
    simp only [complexGenPlus_hierarchySector, complexGenMinus_hierarchySector,
      complexGenZero_hierarchySector, add_sub_cancel_right, sub_add_cancel, smul_smul, ← map_smul,
      ← map_sub]
    congr 1
    have hdiff := LinearMap.congr_fun (complexShift_comm_diff α β) f
    change (complexShiftMinus (α + 2 * Complex.I) β (complexShiftPlus (α + 2 * Complex.I) β f) -
      complexShiftPlus α β (complexShiftMinus α β f)) = (-4 * Complex.I * α) • f at hdiff
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hdiff, smul_smul]
    congr 1
    ring

/-- **Erratum 7b disproof**: $[C^-, C^+] \neq 2i C^0$ on `HierarchySpace`. -/
theorem lie_complexGenMinus_complexGenPlus_ne_printed :
    ⁅complexGenMinus, complexGenPlus⁆ ≠ (2 * Complex.I) • complexGenZero := by
  rw [lie_complexGenMinus_complexGenPlus]
  intro h
  have hv := LinearMap.congr_fun h (hierarchySector 1 0 constOneSmooth)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, complexGenZero_hierarchySector, ← map_smul,
    ← map_smul, smul_smul, smul_smul] at hv
  have hc := congr_fun (congr_arg Subtype.val (hierarchySector_injective 1 0 hv)) 0
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, val_constOneSmooth, mul_one, mul_one] at hc
  have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination -hc
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero hI

/-- **Erratum 7a disproof (cross-commutation failure)**: the printed complex raising operator
`complexGenPlusPrinted` (line 414) fails to commute with `realGenZero`. -/
theorem lie_realGenZero_complexGenPlusPrinted_ne_zero :
    ⁅realGenZero, complexGenPlusPrinted⁆ ≠ 0 := by
  intro h
  have hv := LinearMap.congr_fun h (hierarchySector 0 0 constOneSmooth)
  change realGenZero (complexGenPlusPrinted (hierarchySector 0 0 constOneSmooth)) -
    complexGenPlusPrinted (realGenZero (hierarchySector 0 0 constOneSmooth)) = 0 at hv
  simp only [complexGenPlusPrinted_hierarchySector, realGenZero_hierarchySector, zero_add,
    zero_div, zero_smul, map_zero, sub_zero, smul_smul, ← map_smul] at hv
  rw [map_smul, show ((2 : ℂ) / 2) * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
    ← (hierarchySector (2 * Complex.I) 2).map_zero] at hv
  have hc := congr_fun (congr_arg Subtype.val
    (hierarchySector_injective (2 * Complex.I) 2 hv)) 0
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, val_complexShiftPlus_apply,
    deriv_constOneSmooth, val_constOneSmooth, mul_zero, Real.cosh_zero, Real.tanh_zero,
    Complex.ofReal_one, Complex.ofReal_zero, ZeroMemClass.coe_zero, Pi.zero_apply] at hc
  have hI : Complex.I = 0 := by
    change (2 : ℂ)⁻¹ * (-0 + (Complex.I * 2 / 1 - Complex.I * (0 - Complex.I) * 0) * 1) = 0
      at hc
    linear_combination hc
  exact Complex.I_ne_zero hI

/-- **Erratum 7a disproof (bracket-closure failure)**: `[complexGenMinus, complexGenPlusPrinted]`
equals neither $+2i C^0$ nor $-2i C^0$. -/
theorem lie_complexGenMinus_complexGenPlusPrinted_ne :
    ⁅complexGenMinus, complexGenPlusPrinted⁆ ≠ (2 * Complex.I) • complexGenZero ∧
      ⁅complexGenMinus, complexGenPlusPrinted⁆ ≠ (-2 * Complex.I) • complexGenZero := by
  have hne : ∀ {c : ℂ}, c ≠ 0 → ⁅complexGenMinus, complexGenPlusPrinted⁆ ≠ c • complexGenZero := by
    intro c hc h
    have hv := congr_arg (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (1, 0))
      (LinearMap.congr_fun h (hierarchySector 1 0 constOneSmooth))
    change DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (1, 0)
        (complexGenMinus (complexGenPlusPrinted (hierarchySector 1 0 constOneSmooth)) -
          complexGenPlusPrinted (complexGenMinus (hierarchySector 1 0 constOneSmooth))) =
      DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (1, 0)
        (c • complexGenZero (hierarchySector 1 0 constOneSmooth)) at hv
    have hp_ne : ((1 : ℂ), (2 : ℂ)) ≠ ((1 : ℂ), (0 : ℂ)) := fun hp ↦
      two_ne_zero (Prod.mk.inj hp).2
    have hcomp_zero : ∀ g : SmoothFun,
        DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (1, 0) (hierarchySector 1 2 g) = 0 := by
      intro g
      rw [hierarchySector_def, DirectSum.component.of]
      exact dite_eq_right_of_eq_false (eq_false hp_ne)
    simp only [complexGenPlusPrinted_hierarchySector, complexGenMinus_hierarchySector,
      complexGenZero_hierarchySector, zero_add, add_sub_cancel_right, sub_add_cancel, map_sub,
      map_smul, hcomp_zero, smul_zero, sub_self] at hv
    rw [hierarchySector_def, DirectSum.component.lof_self] at hv
    have hx := congr_fun (congr_arg Subtype.val hv) 0
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, val_constOneSmooth, mul_one, ZeroMemClass.coe_zero,
      Pi.zero_apply] at hx
    exact hc (by linear_combination -2 * hx)
  exact ⟨hne (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    hne (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)⟩

/-- Complex Cartan raising commutator $[C^0, C^+] = i C^+$ on `HierarchySpace`. -/
theorem lie_complexGenZero_complexGenPlus :
    ⁅complexGenZero, complexGenPlus⁆ = Complex.I • complexGenPlus :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenZero (complexGenPlus (hierarchySector α β f)) -
      complexGenPlus (complexGenZero (hierarchySector α β f)) =
      Complex.I • complexGenPlus (hierarchySector α β f)
    simp only [complexGenPlus_hierarchySector, complexGenZero_hierarchySector, map_smul,
      smul_smul, ← sub_smul]
    congr 2
    ring

/-- Complex Cartan lowering commutator $[C^0, C^-] = -i C^-$ on `HierarchySpace`. -/
theorem lie_complexGenZero_complexGenMinus :
    ⁅complexGenZero, complexGenMinus⁆ = (-Complex.I) • complexGenMinus :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenZero (complexGenMinus (hierarchySector α β f)) -
      complexGenMinus (complexGenZero (hierarchySector α β f)) =
      (-Complex.I) • complexGenMinus (hierarchySector α β f)
    simp only [complexGenMinus_hierarchySector, complexGenZero_hierarchySector, map_smul,
      smul_smul, ← sub_smul]
    congr 2
    ring

/-- Complex Casimir operator $\mathcal{C}_{\mathrm{complex}} = C^+ C^- + C^0(C^0 - i)$ on
`HierarchySpace`. -/
noncomputable def complexCasimir : Module.End ℂ HierarchySpace :=
  complexGenPlus * complexGenMinus +
    complexGenZero * (complexGenZero - algebraMap ℂ (Module.End ℂ HierarchySpace) Complex.I)

/-- Definitional formula for `complexCasimir`. -/
theorem complexCasimir_def :
    complexCasimir = complexGenPlus * complexGenMinus +
      complexGenZero * (complexGenZero - algebraMap ℂ (Module.End ℂ HierarchySpace) Complex.I) := by
  rfl

/-- Alternative normal-ordered form $\mathcal{C}_{\mathrm{complex}} = C^- C^+ + C^0(C^0 + i)$. -/
theorem complexCasimir_eq_alt :
    complexCasimir = complexGenMinus * complexGenPlus +
      complexGenZero * (complexGenZero + algebraMap ℂ (Module.End ℂ HierarchySpace) Complex.I) := by
  have hcomm : complexGenMinus * complexGenPlus - complexGenPlus * complexGenMinus =
      (-2 * Complex.I) • complexGenZero := lie_complexGenMinus_complexGenPlus
  have hI : complexGenZero * algebraMap ℂ (Module.End ℂ HierarchySpace) Complex.I =
      Complex.I • complexGenZero := by
    rw [← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [complexCasimir_def]
  calc complexGenPlus * complexGenMinus +
        complexGenZero * (complexGenZero - algebraMap ℂ _ Complex.I)
      = complexGenMinus * complexGenPlus -
          (complexGenMinus * complexGenPlus - complexGenPlus * complexGenMinus) +
          (complexGenZero * complexGenZero - complexGenZero * algebraMap ℂ _ Complex.I) := by
        rw [mul_sub]; abel
    _ = complexGenMinus * complexGenPlus - (-2 * Complex.I) • complexGenZero +
          (complexGenZero * complexGenZero - Complex.I • complexGenZero) := by rw [hcomm, hI]
    _ = complexGenMinus * complexGenPlus +
          (complexGenZero * complexGenZero + Complex.I • complexGenZero) := by
        rw [sub_eq_add_neg,
          show -((-2 * Complex.I) • complexGenZero) = (2 * Complex.I) • complexGenZero by
            rw [neg_eq_iff_add_eq_zero, ← add_smul,
              show (-2 * Complex.I + 2 * Complex.I : ℂ) = 0 by ring, zero_smul],
          show (2 * Complex.I) • complexGenZero =
            Complex.I • complexGenZero + Complex.I • complexGenZero by
            rw [← add_smul]; congr 1; ring]
        abel
    _ = complexGenMinus * complexGenPlus +
          complexGenZero * (complexGenZero + algebraMap ℂ _ Complex.I) := by rw [mul_add, hI]

/-- Identity $\mathcal{C}_{\mathrm{complex}} = \frac{1}{4}(H + 1)$ across `HierarchySpace`. -/
theorem complexCasimir_eq_quarter_hamiltonian_add_one :
    complexCasimir = (4 : ℂ)⁻¹ • (hierarchyHamiltonian + 1) :=
  hierarchyEnd_ext fun α β f ↦ by
    simp only [complexCasimir_def, LinearMap.add_apply, mul_apply_eq_comp,
      complexGenMinus_hierarchySector, complexGenPlus_hierarchySector, sub_add_cancel,
      LinearMap.sub_apply, Module.algebraMap_end_apply, complexGenZero_hierarchySector,
      LinearMap.smul_apply, one_apply_eq_self, hierarchyHamiltonian_hierarchySector,
      scarfHamiltonian_eq_complexShift, complexFactorEnergy_def, smul_smul, ← map_smul, ← map_sub,
      ← map_add]
    congr 1
    rw [map_smul, map_smul, smul_add, smul_add, smul_smul,
      show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ by norm_num, add_assoc]
    congr 1
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul, ← add_smul]
    congr 1
    linear_combination -(4 : ℂ)⁻¹ * Complex.I_sq

/-- Equality of the complex and real Casimir operators $\mathcal{C}_{\mathrm{complex}} =
\mathcal{C}_{\mathrm{real}}$ across `HierarchySpace`. -/
theorem complexCasimir_eq_realCasimir : complexCasimir = realCasimir :=
  complexCasimir_eq_quarter_hamiltonian_add_one.trans
    realCasimir_eq_quarter_hamiltonian_add_one.symm

/-- The complex hierarchy generators $(-2i C^0, C^+, -C^-)$ form a genuine `IsSl2Triple` in
`Module.End ℂ HierarchySpace`. -/
theorem isSl2Triple_complexGen :
    IsSl2Triple ((-2 * Complex.I) • complexGenZero) complexGenPlus (-complexGenMinus) where
  h_ne_zero h0 := by
    have hv := LinearMap.congr_fun h0 (hierarchySector 1 0 constOneSmooth)
    rw [LinearMap.smul_apply, complexGenZero_hierarchySector, LinearMap.zero_apply, ← map_smul,
      smul_smul, ← (hierarchySector 1 0).map_zero] at hv
    have hc := congr_fun (congr_arg Subtype.val (hierarchySector_injective 1 0 hv)) 0
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, val_constOneSmooth, mul_one,
      ZeroMemClass.coe_zero, Pi.zero_apply] at hc
    exact Complex.I_ne_zero (by linear_combination -hc)
  lie_e_f := by
    rw [lie_neg, lie_skew complexGenMinus complexGenPlus, lie_complexGenMinus_complexGenPlus]
  lie_h_e_nsmul := by
    rw [smul_lie (-2 * Complex.I) complexGenZero complexGenPlus,
      lie_complexGenZero_complexGenPlus, smul_smul,
      show (-2 * Complex.I) * Complex.I = (2 : ℂ) by linear_combination -2 * Complex.I_sq,
      two_smul, two_smul]
  lie_h_f_nsmul := by
    rw [smul_lie (-2 * Complex.I) complexGenZero (-complexGenMinus), lie_neg,
      lie_complexGenZero_complexGenMinus, smul_neg, smul_smul,
      show (-2 * Complex.I) * (-Complex.I) = -(2 : ℂ) by linear_combination 2 * Complex.I_sq,
      neg_smul, neg_neg, smul_neg, neg_neg, two_smul, two_smul]

/-- Bridge between `TauCeti.sl2Casimir` of `isSl2Triple_complexGen` and `complexCasimir`:
$\Omega_{\mathrm{complex}} = -2 \mathcal{C}_{\mathrm{complex}}$. -/
theorem sl2Casimir_complexGen_eq :
    TauCeti.sl2Casimir ℂ ((-2 * Complex.I) • complexGenZero) complexGenPlus (-complexGenMinus)
        HierarchySpace =
      (-2 : ℂ) • complexCasimir := by
  refine LinearMap.ext fun v ↦ ?_
  rw [TauCeti.sl2Casimir_apply]
  simp only [Module.End.lie_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg, map_smul]
  have h1 := LinearMap.congr_fun complexCasimir_def v
  have h2 := LinearMap.congr_fun complexCasimir_eq_alt v
  have hsum : (2 : ℂ) • complexCasimir v =
      complexGenPlus (complexGenMinus v) + complexGenMinus (complexGenPlus v) +
        (2 : ℂ) • complexGenZero (complexGenZero v) := by
    rw [two_smul, two_smul]
    calc complexCasimir v + complexCasimir v
        = (complexGenPlus * complexGenMinus +
            complexGenZero * (complexGenZero - algebraMap ℂ _ Complex.I)) v +
          (complexGenMinus * complexGenPlus +
            complexGenZero * (complexGenZero + algebraMap ℂ _ Complex.I)) v := by rw [← h1, ← h2]
      _ = complexGenPlus (complexGenMinus v) + complexGenMinus (complexGenPlus v) +
            (complexGenZero (complexGenZero v) + complexGenZero (complexGenZero v)) := by
          simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
            Module.algebraMap_end_apply, map_sub, map_add, map_smul]
          abel
  have hsq : (2 : ℂ)⁻¹ * (-2 * Complex.I) * (-2 * Complex.I) = (-2 : ℂ) := by
    linear_combination (2 : ℂ) * Complex.I_sq
  rw [show (-2 : ℂ) • complexCasimir v = -((2 : ℂ) • complexCasimir v) by rw [neg_smul], hsum,
    smul_smul, smul_smul, hsq, neg_smul, two_smul]
  abel

/-- `complexCasimir` commutes with `complexGenPlus`. -/
theorem lie_complexGenPlus_complexCasimir : ⁅complexGenPlus, complexCasimir⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := TauCeti.lie_e_sl2Casimir isSl2Triple_complexGen (K := ℂ) (M := HierarchySpace) v
  rw [sl2Casimir_complexGen_eq] at h
  simp only [Module.End.lie_apply, LinearMap.smul_apply, map_smul] at h
  have h2 : (-2 : ℂ) • (complexGenPlus (complexCasimir v) - complexCasimir (complexGenPlus v)) =
      0 := by rw [smul_sub, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `complexCasimir` commutes with `complexGenMinus`. -/
theorem lie_complexGenMinus_complexCasimir : ⁅complexGenMinus, complexCasimir⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := TauCeti.lie_f_sl2Casimir isSl2Triple_complexGen (K := ℂ) (M := HierarchySpace) v
  rw [sl2Casimir_complexGen_eq] at h
  simp only [Module.End.lie_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg,
    map_smul] at h
  have h2 : (2 : ℂ) • (complexGenMinus (complexCasimir v) - complexCasimir (complexGenMinus v)) =
      0 := by
    rw [smul_sub]
    have hneg : (2 : ℂ) • complexGenMinus (complexCasimir v) =
        (2 : ℂ) • complexCasimir (complexGenMinus v) := by
      simpa [neg_smul, smul_neg] using h
    rw [hneg, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `complexCasimir` commutes with `complexGenZero`. -/
theorem lie_complexGenZero_complexCasimir : ⁅complexGenZero, complexCasimir⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := TauCeti.lie_h_sl2Casimir isSl2Triple_complexGen (K := ℂ) (M := HierarchySpace) v
  rw [sl2Casimir_complexGen_eq] at h
  simp only [Module.End.lie_apply, LinearMap.smul_apply, map_smul, smul_smul] at h
  have h4 : ((-2 * Complex.I) * (-2 : ℂ)) •
      (complexGenZero (complexCasimir v) - complexCasimir (complexGenZero v)) = 0 := by
    rw [smul_sub]
    have h' : ((-2 * Complex.I) * (-2 : ℂ)) • complexGenZero (complexCasimir v) =
        ((-2 * Complex.I) * (-2 : ℂ)) • complexCasimir (complexGenZero v) := by
      simpa only [mul_comm (-2 * Complex.I) (-2 : ℂ)] using h
    rw [h', sub_self]
  exact (smul_eq_zero.mp h4).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num))

/-! ### 3. Mutual Cross-Commutation $[C^i, A^j] = 0$ -/

/-- Mutual commutation $[C^+, A^+] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenPlus_realGenPlus : ⁅complexGenPlus, realGenPlus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenPlus (realGenPlus (hierarchySector α β f)) -
      realGenPlus (complexGenPlus (hierarchySector α β f)) = 0
    simp only [realGenPlus_hierarchySector, complexGenPlus_hierarchySector, map_smul, smul_smul,
      sub_eq_zero]
    congr 2
    exact LinearMap.congr_fun (realShiftPlus_mul_complexShiftPlus α β).symm f

/-- Mutual commutation $[C^+, A^-] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenPlus_realGenMinus : ⁅complexGenPlus, realGenMinus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenPlus (realGenMinus (hierarchySector α β f)) -
      realGenMinus (complexGenPlus (hierarchySector α β f)) = 0
    simp only [realGenMinus_hierarchySector, complexGenPlus_hierarchySector, map_smul, smul_smul,
      sub_eq_zero]
    congr 2
    exact LinearMap.congr_fun (realShiftMinus_mul_complexShiftPlus α β).symm f

/-- Mutual commutation $[C^+, A^0] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenPlus_realGenZero : ⁅complexGenPlus, realGenZero⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenPlus (realGenZero (hierarchySector α β f)) -
      realGenZero (complexGenPlus (hierarchySector α β f)) = 0
    simp only [realGenZero_hierarchySector, complexGenPlus_hierarchySector, map_smul, smul_smul,
      mul_comm (β / 2), sub_self]

/-- Mutual commutation $[C^-, A^+] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenMinus_realGenPlus : ⁅complexGenMinus, realGenPlus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenMinus (realGenPlus (hierarchySector α β f)) -
      realGenPlus (complexGenMinus (hierarchySector α β f)) = 0
    simp only [realGenPlus_hierarchySector, complexGenMinus_hierarchySector, map_smul, smul_smul,
      sub_eq_zero]
    congr 2
    exact LinearMap.congr_fun (realShiftPlus_mul_complexShiftMinus α β).symm f

/-- Mutual commutation $[C^-, A^-] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenMinus_realGenMinus : ⁅complexGenMinus, realGenMinus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenMinus (realGenMinus (hierarchySector α β f)) -
      realGenMinus (complexGenMinus (hierarchySector α β f)) = 0
    simp only [realGenMinus_hierarchySector, complexGenMinus_hierarchySector, map_smul, smul_smul,
      sub_eq_zero]
    congr 2
    exact LinearMap.congr_fun (realShiftMinus_mul_complexShiftMinus α β).symm f

/-- Mutual commutation $[C^-, A^0] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenMinus_realGenZero : ⁅complexGenMinus, realGenZero⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenMinus (realGenZero (hierarchySector α β f)) -
      realGenZero (complexGenMinus (hierarchySector α β f)) = 0
    simp only [realGenZero_hierarchySector, complexGenMinus_hierarchySector, map_smul, smul_smul,
      mul_comm (β / 2), sub_self]

/-- Mutual commutation $[C^0, A^+] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenZero_realGenPlus : ⁅complexGenZero, realGenPlus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenZero (realGenPlus (hierarchySector α β f)) -
      realGenPlus (complexGenZero (hierarchySector α β f)) = 0
    simp only [realGenPlus_hierarchySector, complexGenZero_hierarchySector, map_smul, smul_smul,
      mul_comm (α / 2), sub_self]

/-- Mutual commutation $[C^0, A^-] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenZero_realGenMinus : ⁅complexGenZero, realGenMinus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenZero (realGenMinus (hierarchySector α β f)) -
      realGenMinus (complexGenZero (hierarchySector α β f)) = 0
    simp only [realGenMinus_hierarchySector, complexGenZero_hierarchySector, map_smul, smul_smul,
      mul_comm (α / 2), sub_self]

/-- Mutual commutation $[C^0, A^0] = 0$ on `HierarchySpace`. -/
theorem lie_complexGenZero_realGenZero : ⁅complexGenZero, realGenZero⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change complexGenZero (realGenZero (hierarchySector α β f)) -
      realGenZero (complexGenZero (hierarchySector α β f)) = 0
    simp only [realGenZero_hierarchySector, complexGenZero_hierarchySector, smul_smul,
      mul_comm (α / 2), sub_self]

end Papers.arxiv_2309_06044
