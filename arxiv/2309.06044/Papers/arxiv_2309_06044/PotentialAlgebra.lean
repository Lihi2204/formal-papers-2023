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

public import Mathlib.Algebra.DirectSum.Module
public import Papers.arxiv_2309_06044.ShiftOperators
public import TauCeti.Algebra.Lie.Sl2.Casimir

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scarf II Bigraded Potential Hierarchy and Real $\mathfrak{sl}_2$ Casimir

Formalization of the sector-level cross-commutation of real and complex Darboux shift operators,
the bigraded smooth hierarchy space `HierarchySpace = ⨁ (_ : ℂ × ℂ), SmoothFun`, the index-free
real potential-algebra generators $(A^\pm, A^0)$, their $\mathfrak{sl}_2$ Lie brackets, the real
Casimir operator `realCasimir = (4 : ℂ)⁻¹ • (hierarchyHamiltonian + 1)`, and the bridge to
`IsSl2Triple` and `TauCeti.sl2Casimir` (Section 3.1 of Acar, Acevedo, and Kuru,
`arXiv:2309.06044v2`).

## Main declarations

* **Sector-level cross-commutation**: `realShiftMinus_mul_complexShiftMinus`,
  `realShiftPlus_mul_complexShiftMinus`, `realShiftMinus_mul_complexShiftPlus`,
  `realShiftPlus_mul_complexShiftPlus`.
* **Bigraded smooth hierarchy & real generators**: `HierarchySpace`, `hierarchySector`,
  `hierarchySector_def`, `hierarchySector_injective`, `hierarchyEnd_ext`, `hierarchyHamiltonian`,
  `hierarchyHamiltonian_def`, `hierarchyHamiltonian_hierarchySector`, `realGenMinus`,
  `realGenMinus_def`, `realGenMinus_hierarchySector`, `realGenPlus`, `realGenPlus_def`,
  `realGenPlus_hierarchySector`, `realGenZero`, `realGenZero_def`, `realGenZero_hierarchySector`.
* **Real commutators, Casimir & `IsSl2Triple`**: `lie_realGenMinus_realGenPlus`,
  `lie_realGenZero_realGenPlus`, `lie_realGenZero_realGenMinus`, `realCasimir`, `realCasimir_def`,
  `realCasimir_eq_alt`, `hierarchyHamiltonian_hierarchySector_eq_realGen`,
  `realCasimir_eq_quarter_hamiltonian_add_one`, `isSl2Triple_realGen`, `sl2Casimir_realGen_eq`,
  `lie_realGenPlus_realCasimir`, `lie_realGenMinus_realCasimir`, `lie_realGenZero_realCasimir`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, Section 3.1
  (`\label{aes}`–`\label{cas2b}`, lines 364–395): index-free real generators $(A^\pm, A^0)$,
  commutation relations `\label{su11a}`, and real Casimir identity `\label{cas}` /
  `\label{cas2b}`.

## Formalization Notes

None (see `ComplexPotentialAlgebra.lean` for Section 3.2 `\label{ces}` and `\label{su11b}`
errata).
-/

public section

open scoped DirectSum ContDiff

namespace Papers.arxiv_2309_06044

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Sector-Level Cross-Commutation of $A^\pm$ and $C^\pm$ on `SmoothFun` -/

private lemma hasDerivAt_shiftTerm (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a / (Real.cosh (2 * y) : ℂ) + b * (Real.tanh (2 * y) : ℂ))
      ((-2 * a * (Real.sinh (2 * x) : ℂ) + 2 * b) / (Real.cosh (2 * x) : ℂ) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hsinh : HasDerivAt (fun y : ℝ ↦ (Real.sinh (2 * y) : ℂ))
      (2 * (Real.cosh (2 * x) : ℂ)) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_comm] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hlin.sinh
  have hcosh : HasDerivAt (fun y : ℝ ↦ (Real.cosh (2 * y) : ℂ))
      (2 * (Real.sinh (2 * x) : ℂ)) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_comm] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hlin.cosh
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ a / (Real.cosh (2 * y) : ℂ))
      (-2 * a * (Real.sinh (2 * x) : ℂ) / (Real.cosh (2 * x) : ℂ) ^ 2) x := by
    refine ((hasDerivAt_const x a).div hcosh hc).congr_deriv ?_
    ring
  have htanh : HasDerivAt (fun y : ℝ ↦ (Real.tanh (2 * y) : ℂ))
      (2 / (Real.cosh (2 * x) : ℂ) ^ 2) x := by
    rw [show (fun y : ℝ ↦ (Real.tanh (2 * y) : ℂ)) =
      fun y : ℝ ↦ (Real.sinh (2 * y) : ℂ) / (Real.cosh (2 * y) : ℂ) by
        ext y; rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]]
    refine (hsinh.div hcosh hc).congr_deriv ?_
    have hid : (Real.cosh (2 * x) : ℂ) ^ 2 - (Real.sinh (2 * x) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * x)
    linear_combination (2 : ℂ) * hid / (Real.cosh (2 * x) : ℂ) ^ 2
  have h2 : HasDerivAt (fun y : ℝ ↦ b * (Real.tanh (2 * y) : ℂ))
      (2 * b / (Real.cosh (2 * x) : ℂ) ^ 2) x := by
    refine ((hasDerivAt_const x b).mul htanh).congr_deriv ?_
    ring
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma shift_mul_val {L₁ L₂ : Module.End ℂ SmoothFun} (s₁ a₁ b₁ s₂ a₂ b₂ : ℂ)
    (hL₁ : ∀ (g : SmoothFun) (y : ℝ), (L₁ g).val y = s₁ * deriv g.val y +
      (a₁ / (Real.cosh (2 * y) : ℂ) + b₁ * (Real.tanh (2 * y) : ℂ)) * g.val y)
    (hL₂ : ∀ (g : SmoothFun) (y : ℝ), (L₂ g).val y = s₂ * deriv g.val y +
      (a₂ / (Real.cosh (2 * y) : ℂ) + b₂ * (Real.tanh (2 * y) : ℂ)) * g.val y)
    (f : SmoothFun) (x : ℝ) :
    ((L₁ * L₂) f).val x =
      s₁ * s₂ * deriv (deriv f.val) x +
        ((s₁ * a₂ + s₂ * a₁) / (Real.cosh (2 * x) : ℂ) +
          (s₁ * b₂ + s₂ * b₁) * (Real.tanh (2 * x) : ℂ)) * deriv f.val x +
        ((a₁ * a₂ + 2 * s₁ * b₂ + (a₁ * b₂ + b₁ * a₂ - 2 * s₁ * a₂) * (Real.sinh (2 * x) : ℂ) +
          b₁ * b₂ * (Real.sinh (2 * x) : ℂ) ^ 2) / (Real.cosh (2 * x) : ℂ) ^ 2) * f.val x := by
  let w₂ : ℝ → ℂ := fun y ↦ a₂ / (Real.cosh (2 * y) : ℂ) + b₂ * (Real.tanh (2 * y) : ℂ)
  have hw₂ : HasDerivAt w₂
      ((-2 * a₂ * (Real.sinh (2 * x) : ℂ) + 2 * b₂) / (Real.cosh (2 * x) : ℂ) ^ 2) x :=
    hasDerivAt_shiftTerm a₂ b₂ x
  have hd_term1 : DifferentiableAt ℝ (fun y ↦ s₂ * deriv f.val y) x :=
    (differentiable_deriv_val f x).const_mul s₂
  have hd_term2 : DifferentiableAt ℝ (fun y ↦ w₂ y * f.val y) x :=
    hw₂.differentiableAt.mul (differentiable_val f x)
  have hd_s2 : deriv (fun y ↦ s₂ * deriv f.val y) x = s₂ * deriv (deriv f.val) x :=
    deriv_const_mul s₂ (differentiable_deriv_val f x)
  rw [mul_apply_eq_comp, hL₁ (L₂ f) x, funext (hL₂ f)]
  change s₁ * deriv (fun y ↦ s₂ * deriv f.val y + w₂ y * f.val y) x +
    (a₁ / (Real.cosh (2 * x) : ℂ) + b₁ * (Real.tanh (2 * x) : ℂ)) *
      (s₂ * deriv f.val x + w₂ x * f.val x) = _
  rw [deriv_fun_add hd_term1 hd_term2, hd_s2,
    deriv_fun_mul hw₂.differentiableAt (differentiable_val f x), hw₂.deriv]
  dsimp only [w₂]
  rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  field_simp [hc]
  ring

private lemma val_realShiftPlus_form (α β : ℂ) (g : SmoothFun) (y : ℝ) :
    (realShiftPlus α β g).val y = (-1 : ℂ) * deriv g.val y +
      (α / (Real.cosh (2 * y) : ℂ) + (β - 1) * (Real.tanh (2 * y) : ℂ)) * g.val y := by
  rw [val_realShiftPlus_apply]; ring

private lemma val_realShiftMinus_form (α β : ℂ) (g : SmoothFun) (y : ℝ) :
    (realShiftMinus α β g).val y = (1 : ℂ) * deriv g.val y +
      (α / (Real.cosh (2 * y) : ℂ) + (β - 1) * (Real.tanh (2 * y) : ℂ)) * g.val y := by
  rw [val_realShiftMinus_apply]; ring

private lemma val_complexShiftPlus_form (α β : ℂ) (g : SmoothFun) (y : ℝ) :
    (complexShiftPlus α β g).val y = (-1 : ℂ) * deriv g.val y +
      ((Complex.I * β) / (Real.cosh (2 * y) : ℂ) +
        (-Complex.I * (α - Complex.I)) * (Real.tanh (2 * y) : ℂ)) * g.val y := by
  rw [val_complexShiftPlus_apply]; ring

private lemma val_complexShiftMinus_form (α β : ℂ) (g : SmoothFun) (y : ℝ) :
    (complexShiftMinus α β g).val y = (1 : ℂ) * deriv g.val y +
      ((Complex.I * β) / (Real.cosh (2 * y) : ℂ) +
        (-Complex.I * (α - Complex.I)) * (Real.tanh (2 * y) : ℂ)) * g.val y := by
  rw [val_complexShiftMinus_apply]; ring

private lemma shift_mul_eq_of_poly {L₁ L₂ M₁ M₂ : Module.End ℂ SmoothFun}
    (s₁ a₁ b₁ s₂ a₂ b₂ t₁ c₁ d₁ t₂ c₂ d₂ : ℂ)
    (hL₁ : ∀ (g : SmoothFun) (y : ℝ), (L₁ g).val y = s₁ * deriv g.val y +
      (a₁ / (Real.cosh (2 * y) : ℂ) + b₁ * (Real.tanh (2 * y) : ℂ)) * g.val y)
    (hL₂ : ∀ (g : SmoothFun) (y : ℝ), (L₂ g).val y = s₂ * deriv g.val y +
      (a₂ / (Real.cosh (2 * y) : ℂ) + b₂ * (Real.tanh (2 * y) : ℂ)) * g.val y)
    (hM₁ : ∀ (g : SmoothFun) (y : ℝ), (M₁ g).val y = t₁ * deriv g.val y +
      (c₁ / (Real.cosh (2 * y) : ℂ) + d₁ * (Real.tanh (2 * y) : ℂ)) * g.val y)
    (hM₂ : ∀ (g : SmoothFun) (y : ℝ), (M₂ g).val y = t₂ * deriv g.val y +
      (c₂ / (Real.cosh (2 * y) : ℂ) + d₂ * (Real.tanh (2 * y) : ℂ)) * g.val y)
    (hs : s₁ * s₂ = t₁ * t₂) (ha : s₁ * a₂ + s₂ * a₁ = t₁ * c₂ + t₂ * c₁)
    (hb : s₁ * b₂ + s₂ * b₁ = t₁ * d₂ + t₂ * d₁)
    (h0 : a₁ * a₂ + 2 * s₁ * b₂ = c₁ * c₂ + 2 * t₁ * d₂)
    (h1 : a₁ * b₂ + b₁ * a₂ - 2 * s₁ * a₂ = c₁ * d₂ + d₁ * c₂ - 2 * t₁ * c₂)
    (h2 : b₁ * b₂ = d₁ * d₂) : L₁ * L₂ = M₁ * M₂ :=
  LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ by
    rw [shift_mul_val s₁ a₁ b₁ s₂ a₂ b₂ hL₁ hL₂ f x,
      shift_mul_val t₁ c₁ d₁ t₂ c₂ d₂ hM₁ hM₂ f x, hs, ha, hb, h0, h1, h2]

private lemma complex_ring_eq {a b : ℂ} (h : a - b = 0) : a = b := sub_eq_zero.mp h

/-- Sector-level cross-commutation $A_{\alpha - 2i, \beta}^- C_{\alpha, \beta}^- =
C_{\alpha, \beta - 2}^- A_{\alpha, \beta}^-$ on `SmoothFun`. -/
theorem realShiftMinus_mul_complexShiftMinus (α β : ℂ) :
    realShiftMinus (α - 2 * Complex.I) β * complexShiftMinus α β =
      complexShiftMinus α (β - 2) * realShiftMinus α β :=
  shift_mul_eq_of_poly 1 (α - 2 * Complex.I) (β - 1) 1 (Complex.I * β)
      (-Complex.I * (α - Complex.I)) 1 (Complex.I * (β - 2)) (-Complex.I * (α - Complex.I))
      1 α (β - 1) (val_realShiftMinus_form _ _) (val_complexShiftMinus_form _ _)
      (val_complexShiftMinus_form _ _) (val_realShiftMinus_form _ _)
      rfl (by ring) (by ring)
      (complex_ring_eq <| by linear_combination (2 - 2 * β) * Complex.I_sq)
      (complex_ring_eq <| by linear_combination (2 * α - 2 * Complex.I) * Complex.I_sq)
      (by ring)

/-- Sector-level cross-commutation $A_{\alpha - 2i, \beta + 2}^+ C_{\alpha, \beta}^- =
C_{\alpha, \beta + 2}^- A_{\alpha, \beta + 2}^+$ on `SmoothFun`. -/
theorem realShiftPlus_mul_complexShiftMinus (α β : ℂ) :
    realShiftPlus (α - 2 * Complex.I) (β + 2) * complexShiftMinus α β =
      complexShiftMinus α (β + 2) * realShiftPlus α (β + 2) :=
  shift_mul_eq_of_poly (-1) (α - 2 * Complex.I) (β + 2 - 1) 1 (Complex.I * β)
      (-Complex.I * (α - Complex.I)) 1 (Complex.I * (β + 2)) (-Complex.I * (α - Complex.I))
      (-1) α (β + 2 - 1) (val_realShiftPlus_form _ _) (val_complexShiftMinus_form _ _)
      (val_complexShiftMinus_form _ _) (val_realShiftPlus_form _ _)
      (by ring) (by ring) (by ring)
      (complex_ring_eq <| by linear_combination (-2 * β - 2) * Complex.I_sq)
      (complex_ring_eq <| by linear_combination (2 * α - 2 * Complex.I) * Complex.I_sq)
      (by ring)

/-- Sector-level cross-commutation $A_{\alpha + 2i, \beta}^- C_{\alpha + 2i, \beta}^+ =
C_{\alpha + 2i, \beta - 2}^+ A_{\alpha, \beta}^-$ on `SmoothFun`. -/
theorem realShiftMinus_mul_complexShiftPlus (α β : ℂ) :
    realShiftMinus (α + 2 * Complex.I) β * complexShiftPlus (α + 2 * Complex.I) β =
      complexShiftPlus (α + 2 * Complex.I) (β - 2) * realShiftMinus α β :=
  shift_mul_eq_of_poly 1 (α + 2 * Complex.I) (β - 1) (-1) (Complex.I * β)
      (-Complex.I * (α + 2 * Complex.I - Complex.I)) (-1) (Complex.I * (β - 2))
      (-Complex.I * (α + 2 * Complex.I - Complex.I)) 1 α (β - 1)
      (val_realShiftMinus_form _ _) (val_complexShiftPlus_form _ _)
      (val_complexShiftPlus_form _ _) (val_realShiftMinus_form _ _)
      (by ring) (by ring) (by ring)
      (complex_ring_eq <| by linear_combination (2 * β - 2) * Complex.I_sq)
      (complex_ring_eq <| by linear_combination (-2 * α - 2 * Complex.I) * Complex.I_sq)
      (by ring)

/-- Sector-level cross-commutation $A_{\alpha + 2i, \beta + 2}^+ C_{\alpha + 2i, \beta}^+ =
C_{\alpha + 2i, \beta + 2}^+ A_{\alpha, \beta + 2}^+$ on `SmoothFun`. -/
theorem realShiftPlus_mul_complexShiftPlus (α β : ℂ) :
    realShiftPlus (α + 2 * Complex.I) (β + 2) * complexShiftPlus (α + 2 * Complex.I) β =
      complexShiftPlus (α + 2 * Complex.I) (β + 2) * realShiftPlus α (β + 2) :=
  shift_mul_eq_of_poly (-1) (α + 2 * Complex.I) (β + 2 - 1) (-1) (Complex.I * β)
      (-Complex.I * (α + 2 * Complex.I - Complex.I)) (-1) (Complex.I * (β + 2))
      (-Complex.I * (α + 2 * Complex.I - Complex.I)) (-1) α (β + 2 - 1)
      (val_realShiftPlus_form _ _) (val_complexShiftPlus_form _ _)
      (val_complexShiftPlus_form _ _) (val_realShiftPlus_form _ _)
      rfl (by ring) (by ring)
      (complex_ring_eq <| by linear_combination (2 * β + 2) * Complex.I_sq)
      (complex_ring_eq <| by linear_combination (-2 * α - 2 * Complex.I) * Complex.I_sq)
      (by ring)

/-! ### 2. Bigraded Smooth Hierarchy Module `HierarchySpace` & Real Generators -/

/-- The $\mathbb{C} \times \mathbb{C}$-bigraded direct sum of smooth function spaces
$\bigoplus_{(\alpha, \beta) \in \mathbb{C}^2} C^\infty(\mathbb{R}, \mathbb{C})$ carrying the full
real-complex Scarf II hierarchy. -/
abbrev HierarchySpace : Type := ⨁ (_ : ℂ × ℂ), SmoothFun

/-- Canonical $\mathbb{C}$-linear embedding of `SmoothFun` into the $(\alpha, \beta)$-sector of
`HierarchySpace`. -/
noncomputable def hierarchySector (α β : ℂ) : SmoothFun →ₗ[ℂ] HierarchySpace :=
  DirectSum.lof ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (α, β)

/-- Definitional formula for `hierarchySector`. -/
theorem hierarchySector_def (α β : ℂ) :
    hierarchySector α β = DirectSum.lof ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (α, β) := by rfl

/-- Embedding into any $(\alpha, \beta)$-sector of `HierarchySpace` is injective. -/
theorem hierarchySector_injective (α β : ℂ) : Function.Injective (hierarchySector α β) := by
  intro f g hfg
  have h := congr_arg (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (α, β)) hfg
  simpa only [hierarchySector_def, DirectSum.component.lof_self] using h

/-- Two $\mathbb{C}$-linear endomorphisms of `HierarchySpace` agree iff they agree on every
sector `hierarchySector α β f`. -/
theorem hierarchyEnd_ext {T₁ T₂ : Module.End ℂ HierarchySpace}
    (h : ∀ (α β : ℂ) (f : SmoothFun), T₁ (hierarchySector α β f) = T₂ (hierarchySector α β f)) :
    T₁ = T₂ :=
  DirectSum.linearMap_ext ℂ fun ⟨α, β⟩ ↦ LinearMap.ext (h α β)

/-- Bigraded Scarf II Hamiltonian acting on sector $(\alpha, \beta)$ by
`scarfHamiltonian α β`. -/
noncomputable def hierarchyHamiltonian : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (hierarchySector p.1 p.2).comp (scarfHamiltonian p.1 p.2))

/-- Definitional formula for `hierarchyHamiltonian`. -/
theorem hierarchyHamiltonian_def :
    hierarchyHamiltonian = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (hierarchySector p.1 p.2).comp (scarfHamiltonian p.1 p.2)) := by rfl

/-- Sector action of `hierarchyHamiltonian`. -/
@[simp, grind =] theorem hierarchyHamiltonian_hierarchySector (α β : ℂ) (f : SmoothFun) :
    hierarchyHamiltonian (hierarchySector α β f) =
      hierarchySector α β (scarfHamiltonian α β f) := by
  rw [hierarchyHamiltonian_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

/-- Index-free real lowering generator $A^-$ mapping sector $(\alpha, \beta)$ to
$(\alpha, \beta - 2)$ via $\frac{1}{2} A_{\alpha, \beta}^-$. -/
noncomputable def realGenMinus : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (hierarchySector p.1 (p.2 - 2)).comp ((2 : ℂ)⁻¹ • realShiftMinus p.1 p.2))

/-- Definitional formula for `realGenMinus`. -/
theorem realGenMinus_def :
    realGenMinus = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (hierarchySector p.1 (p.2 - 2)).comp ((2 : ℂ)⁻¹ • realShiftMinus p.1 p.2)) := by
  rfl

/-- Sector action of `realGenMinus`. -/
@[simp, grind =] theorem realGenMinus_hierarchySector (α β : ℂ) (f : SmoothFun) :
    realGenMinus (hierarchySector α β f) =
      hierarchySector α (β - 2) ((2 : ℂ)⁻¹ • realShiftMinus α β f) := by
  rw [realGenMinus_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- Index-free real raising generator $A^+$ mapping sector $(\alpha, \beta)$ to
$(\alpha, \beta + 2)$ via $\frac{1}{2} A_{\alpha, \beta + 2}^+$. -/
noncomputable def realGenPlus : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (hierarchySector p.1 (p.2 + 2)).comp ((2 : ℂ)⁻¹ • realShiftPlus p.1 (p.2 + 2)))

/-- Definitional formula for `realGenPlus`. -/
theorem realGenPlus_def :
    realGenPlus = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (hierarchySector p.1 (p.2 + 2)).comp ((2 : ℂ)⁻¹ • realShiftPlus p.1 (p.2 + 2))) := by
  rfl

/-- Sector action of `realGenPlus`. -/
@[simp, grind =] theorem realGenPlus_hierarchySector (α β : ℂ) (f : SmoothFun) :
    realGenPlus (hierarchySector α β f) =
      hierarchySector α (β + 2) ((2 : ℂ)⁻¹ • realShiftPlus α (β + 2) f) := by
  rw [realGenPlus_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- Index-free real diagonal generator $A^0$ acting on sector $(\alpha, \beta)$ by multiplication by
$\beta / 2$. -/
noncomputable def realGenZero : Module.End ℂ HierarchySpace :=
  DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
    (fun p ↦ (p.2 / 2) • hierarchySector p.1 p.2)

/-- Definitional formula for `realGenZero`. -/
theorem realGenZero_def :
    realGenZero = DirectSum.toModule ℂ (ℂ × ℂ) HierarchySpace
      (fun p ↦ (p.2 / 2) • hierarchySector p.1 p.2) := by rfl

/-- Sector action of `realGenZero`. -/
@[simp, grind =] theorem realGenZero_hierarchySector (α β : ℂ) (f : SmoothFun) :
    realGenZero (hierarchySector α β f) = hierarchySector α β ((β / 2) • f) := by
  rw [realGenZero_def, hierarchySector_def, DirectSum.toModule_lof, LinearMap.smul_apply, map_smul]
  rfl

/-! ### 3. Real Lie Brackets, Casimir Operator, and `IsSl2Triple` Bridge -/

private def constOneSmooth : SmoothFun := mkSmoothFun (fun _ ↦ 1) contDiff_const

private lemma val_constOneSmooth (x : ℝ) : constOneSmooth.val x = 1 := by
  dsimp only [constOneSmooth]; rw [val_mkSmoothFun]

/-- Real ladder commutator $[A^-, A^+] = 2 A^0$ on `HierarchySpace`. -/
theorem lie_realGenMinus_realGenPlus : ⁅realGenMinus, realGenPlus⁆ = (2 : ℂ) • realGenZero :=
  hierarchyEnd_ext fun α β f ↦ by
    change realGenMinus (realGenPlus (hierarchySector α β f)) -
        realGenPlus (realGenMinus (hierarchySector α β f)) =
      (2 : ℂ) • realGenZero (hierarchySector α β f)
    simp only [realGenPlus_hierarchySector, realGenMinus_hierarchySector,
      realGenZero_hierarchySector, add_sub_cancel_right, sub_add_cancel, smul_smul, ← map_smul,
      ← map_sub]
    congr 1
    have hdiff := LinearMap.congr_fun (realShift_comm_diff α β) f
    change (realShiftMinus α (β + 2) (realShiftPlus α (β + 2) f) -
      realShiftPlus α β (realShiftMinus α β f)) = (4 * β) • f at hdiff
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hdiff, smul_smul]
    congr 1
    ring

/-- Real Cartan raising commutator $[A^0, A^+] = A^+$ on `HierarchySpace`. -/
theorem lie_realGenZero_realGenPlus : ⁅realGenZero, realGenPlus⁆ = realGenPlus :=
  hierarchyEnd_ext fun α β f ↦ by
    change realGenZero (realGenPlus (hierarchySector α β f)) -
      realGenPlus (realGenZero (hierarchySector α β f)) = realGenPlus (hierarchySector α β f)
    simp only [realGenPlus_hierarchySector, realGenZero_hierarchySector, map_smul, smul_smul,
      ← sub_smul]
    congr 2
    ring

/-- Real Cartan lowering commutator $[A^0, A^-] = -A^-$ on `HierarchySpace`. -/
theorem lie_realGenZero_realGenMinus : ⁅realGenZero, realGenMinus⁆ = -realGenMinus :=
  hierarchyEnd_ext fun α β f ↦ by
    change realGenZero (realGenMinus (hierarchySector α β f)) -
      realGenMinus (realGenZero (hierarchySector α β f)) = -realGenMinus (hierarchySector α β f)
    simp only [realGenMinus_hierarchySector, realGenZero_hierarchySector, map_smul, smul_smul,
      ← sub_smul, ← neg_smul]
    congr 2
    ring

/-- Real Casimir operator $\mathcal{C}_{\mathrm{real}} = A^+ A^- - A^0(A^0 - 1)$ on
`HierarchySpace`. -/
noncomputable def realCasimir : Module.End ℂ HierarchySpace :=
  realGenPlus * realGenMinus - realGenZero * (realGenZero - 1)

/-- Definitional formula for `realCasimir`. -/
theorem realCasimir_def :
    realCasimir = realGenPlus * realGenMinus - realGenZero * (realGenZero - 1) := by rfl

/-- Alternative normal-ordered form $\mathcal{C}_{\mathrm{real}} = A^- A^+ - A^0(A^0 + 1)$. -/
theorem realCasimir_eq_alt :
    realCasimir = realGenMinus * realGenPlus - realGenZero * (realGenZero + 1) := by
  have hcomm : realGenMinus * realGenPlus - realGenPlus * realGenMinus = (2 : ℂ) • realGenZero :=
    lie_realGenMinus_realGenPlus
  rw [realCasimir_def, sub_eq_iff_eq_add]
  calc realGenPlus * realGenMinus
      = realGenMinus * realGenPlus - (realGenMinus * realGenPlus - realGenPlus * realGenMinus) := by
        abel
    _ = realGenMinus * realGenPlus - (2 : ℂ) • realGenZero := by rw [hcomm]
    _ = realGenMinus * realGenPlus - realGenZero * (realGenZero + 1) +
          realGenZero * (realGenZero - 1) := by
        rw [mul_add, mul_sub, mul_one, two_smul]; abel

/-- Sector-wise factorization of `hierarchyHamiltonian` in terms of $A^+ A^-$:
$H \psi_{\alpha,\beta} = (4 A^+ A^- - (\beta - 1)^2) \psi_{\alpha,\beta}$. -/
theorem hierarchyHamiltonian_hierarchySector_eq_realGen (α β : ℂ) (f : SmoothFun) :
    hierarchyHamiltonian (hierarchySector α β f) =
      ((4 : ℂ) • (realGenPlus * realGenMinus) -
        algebraMap ℂ (Module.End ℂ HierarchySpace) ((β - 1) ^ 2)) (hierarchySector α β f) := by
  simp only [hierarchyHamiltonian_hierarchySector, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, realGenMinus_hierarchySector, realGenPlus_hierarchySector, sub_add_cancel,
    Module.algebraMap_end_apply, scarfHamiltonian_eq_realShift, LinearMap.add_apply,
    realFactorEnergy_def, map_smul, map_add, smul_smul]
  rw [show (4 : ℂ) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = 1 by norm_num, one_smul, neg_smul,
    ← sub_eq_add_neg]

/-- Identity $\mathcal{C}_{\mathrm{real}} = \frac{1}{4}(H + 1)$ across the entire bigraded hierarchy
`HierarchySpace`. -/
theorem realCasimir_eq_quarter_hamiltonian_add_one :
    realCasimir = (4 : ℂ)⁻¹ • (hierarchyHamiltonian + 1) :=
  hierarchyEnd_ext fun α β f ↦ by
    simp only [realCasimir_def, LinearMap.sub_apply, mul_apply_eq_comp,
      realGenMinus_hierarchySector, realGenPlus_hierarchySector, sub_add_cancel, one_apply_eq_self,
      realGenZero_hierarchySector, LinearMap.smul_apply, LinearMap.add_apply,
      hierarchyHamiltonian_hierarchySector, scarfHamiltonian_eq_realShift,
      Module.algebraMap_end_apply, realFactorEnergy_def, smul_smul, ← map_smul, ← map_sub,
      ← map_add]
    congr 1
    rw [map_smul, map_smul, smul_add, smul_add, smul_smul,
      show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ by norm_num, sub_eq_add_neg, add_assoc]
    congr 1
    rw [smul_sub, smul_smul, neg_sub, sub_eq_add_neg, ← neg_smul, ← add_smul, ← add_smul]
    congr 1
    ring

/-- The real hierarchy generators $(2 A^0, A^+, -A^-)$ form a genuine `IsSl2Triple` in
`Module.End ℂ HierarchySpace`. -/
theorem isSl2Triple_realGen :
    IsSl2Triple ((2 : ℂ) • realGenZero) realGenPlus (-realGenMinus) where
  h_ne_zero h0 := by
    have hv := LinearMap.congr_fun h0 (hierarchySector 0 1 constOneSmooth)
    rw [LinearMap.smul_apply, realGenZero_hierarchySector, LinearMap.zero_apply, ← map_smul,
      smul_smul, show (2 : ℂ) * ((1 : ℂ) / 2) = 1 by norm_num, one_smul,
      ← (hierarchySector 0 1).map_zero] at hv
    have hc := congr_fun (congr_arg Subtype.val (hierarchySector_injective 0 1 hv)) 0
    rw [val_constOneSmooth, ZeroMemClass.coe_zero, Pi.zero_apply] at hc
    exact one_ne_zero hc
  lie_e_f := by
    rw [lie_neg, lie_skew realGenMinus realGenPlus, lie_realGenMinus_realGenPlus]
  lie_h_e_nsmul := by
    rw [smul_lie (2 : ℂ) realGenZero realGenPlus, lie_realGenZero_realGenPlus, two_smul, two_smul]
  lie_h_f_nsmul := by
    rw [smul_lie (2 : ℂ) realGenZero (-realGenMinus), lie_neg, lie_realGenZero_realGenMinus,
      neg_neg, smul_neg, two_smul, two_smul]
    abel

/-- Bridge between `TauCeti.sl2Casimir` of `isSl2Triple_realGen` and `realCasimir`:
$\Omega_{\mathrm{real}} = -2 \mathcal{C}_{\mathrm{real}}$. -/
theorem sl2Casimir_realGen_eq :
    TauCeti.sl2Casimir ℂ ((2 : ℂ) • realGenZero) realGenPlus (-realGenMinus) HierarchySpace =
      (-2 : ℂ) • realCasimir := by
  refine LinearMap.ext fun v ↦ ?_
  rw [TauCeti.sl2Casimir_apply]
  simp only [Module.End.lie_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg, map_smul]
  have h1 := LinearMap.congr_fun realCasimir_def v
  have h2 := LinearMap.congr_fun realCasimir_eq_alt v
  have hsum : (2 : ℂ) • realCasimir v =
      realGenPlus (realGenMinus v) + realGenMinus (realGenPlus v) -
        (2 : ℂ) • realGenZero (realGenZero v) := by
    rw [two_smul, two_smul]
    calc realCasimir v + realCasimir v
        = (realGenPlus * realGenMinus - realGenZero * (realGenZero - 1)) v +
            (realGenMinus * realGenPlus - realGenZero * (realGenZero + 1)) v := by rw [← h1, ← h2]
      _ = realGenPlus (realGenMinus v) + realGenMinus (realGenPlus v) -
            (realGenZero (realGenZero v) + realGenZero (realGenZero v)) := by
          simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
            mul_apply_eq_comp, map_sub, map_add]
          abel
  rw [show (-2 : ℂ) • realCasimir v = -((2 : ℂ) • realCasimir v) by rw [neg_smul], hsum,
    smul_smul, smul_smul, show (2 : ℂ)⁻¹ * (2 : ℂ) * (2 : ℂ) = 2 by norm_num]
  abel

/-- `realCasimir` commutes with `realGenPlus`. -/
theorem lie_realGenPlus_realCasimir : ⁅realGenPlus, realCasimir⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := TauCeti.lie_e_sl2Casimir isSl2Triple_realGen (K := ℂ) (M := HierarchySpace) v
  rw [sl2Casimir_realGen_eq] at h
  simp only [Module.End.lie_apply, LinearMap.smul_apply, map_smul] at h
  have h2 : (-2 : ℂ) • (realGenPlus (realCasimir v) - realCasimir (realGenPlus v)) = 0 := by
    rw [smul_sub, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `realCasimir` commutes with `realGenMinus`. -/
theorem lie_realGenMinus_realCasimir : ⁅realGenMinus, realCasimir⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := TauCeti.lie_f_sl2Casimir isSl2Triple_realGen (K := ℂ) (M := HierarchySpace) v
  rw [sl2Casimir_realGen_eq] at h
  simp only [Module.End.lie_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg,
    map_smul] at h
  have h2 : (2 : ℂ) • (realGenMinus (realCasimir v) - realCasimir (realGenMinus v)) = 0 := by
    rw [smul_sub]
    have hneg : (2 : ℂ) • realGenMinus (realCasimir v) =
        (2 : ℂ) • realCasimir (realGenMinus v) := by
      simpa [neg_smul, smul_neg] using h
    rw [hneg, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `realCasimir` commutes with `realGenZero`. -/
theorem lie_realGenZero_realCasimir : ⁅realGenZero, realCasimir⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := TauCeti.lie_h_sl2Casimir isSl2Triple_realGen (K := ℂ) (M := HierarchySpace) v
  rw [sl2Casimir_realGen_eq] at h
  simp only [Module.End.lie_apply, LinearMap.smul_apply, map_smul, smul_smul] at h
  have h4 : ((2 : ℂ) * (-2 : ℂ)) •
      (realGenZero (realCasimir v) - realCasimir (realGenZero v)) = 0 := by
    rw [smul_sub]
    have h' : ((2 : ℂ) * (-2 : ℂ)) • realGenZero (realCasimir v) =
        ((2 : ℂ) * (-2 : ℂ)) • realCasimir (realGenZero v) := by
      simpa only [mul_comm (2 : ℂ) (-2 : ℂ)] using h
    rw [h', sub_self]
  exact (smul_eq_zero.mp h4).resolve_left (by norm_num)

end Papers.arxiv_2309_06044
