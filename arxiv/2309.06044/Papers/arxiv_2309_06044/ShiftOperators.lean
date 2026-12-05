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

public import Papers.arxiv_2309_06044.Operators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Canonical ($\gamma = 2$) Scarf II Operators, Factorizations, and Intertwining

Formalization of the standard ($\gamma = 2$) Scarf II potential, Hamiltonian, real and complex
Darboux shift operators, parameter reflection symmetries, intertwining relations, shifted commutator
differences, and the sign erratum in $\tilde{A}_{\alpha,\beta}^\pm$ vs. $A_{\alpha,\beta+2}^\mp$
in Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Potentials, Hamiltonians & symmetries**: `scarfPotential`, `scarfPotential_def`,
  `scarfPotentialScale_two`, `scarfPotentialGen_two`, `scarfPotential_neg_neg`,
  `scarfPotential_mul_I_neg_mul_I`, `scarfPotential_neg_mul_I_mul_I`, `scarfHamiltonian`.
* **Real & complex shift operators**: `realShiftPlus`, `realShiftMinus`, `realFactorEnergy`,
  `realShiftTildePlus`, `realShiftTildeMinus`, `realFactorEnergyTilde`, `complexShiftPlus`,
  `complexShiftMinus`, `complexFactorEnergy`, `complexShiftMinusConj`, `complexShiftTildePlus`,
  `complexShiftTildeMinus`, `complexFactorEnergyTilde`.
* **Factorizations, intertwining & Erratum 1**: `realShiftTilde_ne_realShift_add_two`,
  `realShiftTildePlus_eq_neg`, `realShiftTildeMinus_eq_neg`, `realFactorEnergyTilde_eq`,
  `complexShiftTildePlus_eq_neg`, `complexShiftTildeMinus_eq_neg`, `complexFactorEnergyTilde_eq`,
  `scarfHamiltonian_eq_realShift`, `scarfHamiltonian_eq_realShift_add_two`,
  `scarfHamiltonian_eq_realShiftTilde`, `realShiftMinus_mul_scarfHamiltonian`,
  `realShiftPlus_mul_scarfHamiltonian`, `scarfHamiltonian_eq_complexShift`,
  `scarfHamiltonian_eq_complexShift_add_two_I`, `scarfHamiltonian_eq_complexShiftTilde`,
  `complexShiftMinus_mul_scarfHamiltonian`, `complexShiftPlus_mul_scarfHamiltonian`,
  `realShift_comm_diff_eq_realFactorEnergy`, `realShift_comm_diff`, `complexShift_comm_diff`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{hv}`–`\label{int1}` (lines
  75–115): standard Scarf II potential, parameter symmetries, real shift operators, factorizations,
  and intertwining relations.
- `\label{cc}`–`\label{int2}` (lines 218–267): complex parameter symmetries, complex shift
  operators, factorizations, and intertwining relations.
- `\label{h12hx}` (lines 357–363): shifted real factorization difference $4\beta$ and complex
  analogue $-4i\alpha$.

## Formalization Notes

1. **Erratum 1 (Section 2.1, line 101)**: $\tilde{A}_{\alpha,\beta}^\pm$ does not coincide with
   $A_{\alpha,\beta+2}^\mp$; rather $\tilde{A}_{\alpha,\beta}^\pm = -A_{\alpha,\beta+2}^\mp$
   (`realShiftTilde_ne_realShift_add_two`, `realShiftTildePlus_eq_neg`,
   `realShiftTildeMinus_eq_neg`).
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2309_06044

private lemma end_ext_val {L₁ L₂ : Module.End ℂ SmoothFun}
    (h : ∀ (f : SmoothFun) (x : ℝ), (L₁ f).val x = (L₂ f).val x) : L₁ = L₂ :=
  LinearMap.ext fun f ↦ smoothFun_ext (h f)

/-! ### 1. Standard ($\gamma = 2$) Scarf II Potential, Operators & Symmetries -/

/-- Standard ($\gamma = 2$) Scarf II potential
$V_{\alpha,\beta}(x) = (\alpha^2 - \beta^2 + 1 + 2 \alpha \beta \sinh(2x)) / \cosh^2(2x)$. -/
noncomputable def scarfPotential (α β : ℂ) (x : ℝ) : ℂ :=
  (α ^ 2 - β ^ 2 + 1 + 2 * α * β * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2

/-- Definitional formula for `scarfPotential`. -/
theorem scarfPotential_def (α β : ℂ) (x : ℝ) :
    scarfPotential α β x =
      (α ^ 2 - β ^ 2 + 1 + 2 * α * β * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2 := by rfl

/-- Specialization of `scarfPotentialScale` at $\gamma = 2$ to `scarfPotential`. -/
theorem scarfPotentialScale_two (α β : ℂ) (x : ℝ) :
    scarfPotentialScale α β 2 x = scarfPotential α β x := by
  rw [scarfPotentialScale_def, scarfPotential_def]; norm_num

/-- Specialization of `scarfPotentialGen` at $(A, B, \gamma) = (\beta - 1, \alpha, 2)$. -/
theorem scarfPotentialGen_two (α β : ℂ) (x : ℝ) :
    scarfPotentialGen (β - 1) α 2 x = scarfPotential α β x := by
  rw [scarfPotentialGen_def, scarfPotential_def]; norm_num

/-- Real parameter reflection symmetry $V_{-\alpha,-\beta}(x) = V_{\alpha,\beta}(x)$. -/
theorem scarfPotential_neg_neg (α β : ℂ) (x : ℝ) :
    scarfPotential (-α) (-β) x = scarfPotential α β x := by
  rw [scarfPotential_def, scarfPotential_def]; ring

/-- First complex parameter reflection symmetry $V_{i\beta,-i\alpha}(x) = V_{\alpha,\beta}(x)$. -/
theorem scarfPotential_mul_I_neg_mul_I (α β : ℂ) (x : ℝ) :
    scarfPotential (Complex.I * β) (-Complex.I * α) x = scarfPotential α β x := by
  rw [scarfPotential_def, scarfPotential_def]
  have hnum : (Complex.I * β) ^ 2 - (-Complex.I * α) ^ 2 + 1 +
      2 * (Complex.I * β) * (-Complex.I * α) * Real.sinh (2 * x) =
      α ^ 2 - β ^ 2 + 1 + 2 * α * β * Real.sinh (2 * x) := by
    linear_combination (β ^ 2 - α ^ 2 - 2 * α * β * Real.sinh (2 * x)) * Complex.I_sq
  rw [hnum]

/-- Second complex parameter reflection symmetry $V_{-i\beta,i\alpha}(x) = V_{\alpha,\beta}(x)$. -/
theorem scarfPotential_neg_mul_I_mul_I (α β : ℂ) (x : ℝ) :
    scarfPotential (-Complex.I * β) (Complex.I * α) x = scarfPotential α β x := by
  rw [← scarfPotential_neg_neg (-Complex.I * β) (Complex.I * α),
    show -(-Complex.I * β) = Complex.I * β by ring, show -(Complex.I * α) = -Complex.I * α by ring]
  exact scarfPotential_mul_I_neg_mul_I α β x

private lemma contDiff_scarfPotential (α β : ℂ) : ContDiff ℝ ∞ (scarfPotential α β) := by
  have heq : scarfPotential α β = fun x : ℝ ↦
      ((α ^ 2 - β ^ 2 + 1) + (2 * α * β) * (Real.sinh ((2 : ℝ) * x) : ℂ)) /
        (Real.cosh ((2 : ℝ) * x) : ℂ) ^ 2 :=
    funext fun x ↦ by rw [scarfPotential_def]
  rw [heq]
  exact contDiff_scarfWeight (α ^ 2 - β ^ 2 + 1) (2 * α * β) 2

/-- Standard ($\gamma = 2$) Scarf II Hamiltonian
$H_{\alpha,\beta} = -d^2/dx^2 + V_{\alpha,\beta}$. -/
noncomputable def scarfHamiltonian (α β : ℂ) : Module.End ℂ SmoothFun :=
  -(derivEnd * derivEnd) + mulSmoothEnd (scarfPotential α β) (contDiff_scarfPotential α β)

/-- Pointwise evaluation of `scarfHamiltonian`. -/
@[simp, grind =] theorem val_scarfHamiltonian_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (scarfHamiltonian α β f).val x =
      -deriv (deriv f.val) x + scarfPotential α β x * f.val x := by
  dsimp only [scarfHamiltonian]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
    Submodule.coe_add, Submodule.coe_neg, Pi.add_apply, Pi.neg_apply,
    derivEnd_def, val_mulSmoothEnd_apply]

/-- Definitional formula for `scarfHamiltonian`. -/
theorem scarfHamiltonian_def (α β : ℂ) (f : SmoothFun) :
    (scarfHamiltonian α β f).val =
      fun x ↦ -deriv (deriv f.val) x + scarfPotential α β x * f.val x :=
  funext (val_scarfHamiltonian_apply α β f)

/-- Standard real raising shift operator
$A_{\alpha,\beta}^+ = -d/dx + \alpha / \cosh(2x) + (\beta - 1)\tanh(2x)$. -/
noncomputable def realShiftPlus (α β : ℂ) : Module.End ℂ SmoothFun :=
  -derivEnd + mulSmoothEnd
    (fun x ↦ α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) (contDiff_shiftWeight α (β - 1) 2)

/-- Pointwise evaluation of `realShiftPlus`. -/
@[simp, grind =] theorem val_realShiftPlus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (realShiftPlus α β f).val x =
      -deriv f.val x + (α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [realShiftPlus]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Submodule.coe_add, Submodule.coe_neg,
    Pi.add_apply, Pi.neg_apply, val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `realShiftPlus`. -/
theorem realShiftPlus_def (α β : ℂ) (f : SmoothFun) : (realShiftPlus α β f).val =
    fun x ↦ -deriv f.val x + (α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) * f.val x :=
  funext (val_realShiftPlus_apply α β f)

/-- Standard real lowering shift operator
$A_{\alpha,\beta}^- = d/dx + \alpha / \cosh(2x) + (\beta - 1)\tanh(2x)$. -/
noncomputable def realShiftMinus (α β : ℂ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) (contDiff_shiftWeight α (β - 1) 2)

/-- Pointwise evaluation of `realShiftMinus`. -/
@[simp, grind =] theorem val_realShiftMinus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (realShiftMinus α β f).val x =
      deriv f.val x + (α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [realShiftMinus]
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `realShiftMinus`. -/
theorem realShiftMinus_def (α β : ℂ) (f : SmoothFun) : (realShiftMinus α β f).val =
    fun x ↦ deriv f.val x + (α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) * f.val x :=
  funext (val_realShiftMinus_apply α β f)

/-- Standard real factorization energy $\mu_\beta = -(\beta - 1)^2$. -/
def realFactorEnergy (β : ℂ) : ℂ := -(β - 1) ^ 2

/-- Definitional formula for `realFactorEnergy`. -/
theorem realFactorEnergy_def (β : ℂ) : realFactorEnergy β = -(β - 1) ^ 2 := by rfl

/-- Reflected real raising shift operator
$\tilde{A}_{\alpha,\beta}^+ = -d/dx - \alpha / \cosh(2x) + (-\beta - 1)\tanh(2x)$. -/
noncomputable def realShiftTildePlus (α β : ℂ) : Module.End ℂ SmoothFun :=
  -derivEnd + mulSmoothEnd
    (fun x ↦ -α / Real.cosh (2 * x) + (-β - 1) * Real.tanh (2 * x))
    (contDiff_shiftWeight (-α) (-β - 1) 2)

/-- Pointwise evaluation of `realShiftTildePlus`. -/
@[simp, grind =] theorem val_realShiftTildePlus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (realShiftTildePlus α β f).val x = -deriv f.val x +
      (-α / Real.cosh (2 * x) + (-β - 1) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [realShiftTildePlus]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Submodule.coe_add, Submodule.coe_neg,
    Pi.add_apply, Pi.neg_apply, val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `realShiftTildePlus`. -/
theorem realShiftTildePlus_def (α β : ℂ) (f : SmoothFun) :
    (realShiftTildePlus α β f).val = fun x ↦ -deriv f.val x +
      (-α / Real.cosh (2 * x) + (-β - 1) * Real.tanh (2 * x)) * f.val x :=
  funext (val_realShiftTildePlus_apply α β f)

/-- Reflected real lowering shift operator
$\tilde{A}_{\alpha,\beta}^- = d/dx - \alpha / \cosh(2x) + (-\beta - 1)\tanh(2x)$. -/
noncomputable def realShiftTildeMinus (α β : ℂ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ -α / Real.cosh (2 * x) + (-β - 1) * Real.tanh (2 * x))
    (contDiff_shiftWeight (-α) (-β - 1) 2)

/-- Pointwise evaluation of `realShiftTildeMinus`. -/
@[simp, grind =] theorem val_realShiftTildeMinus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (realShiftTildeMinus α β f).val x = deriv f.val x +
      (-α / Real.cosh (2 * x) + (-β - 1) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [realShiftTildeMinus]
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `realShiftTildeMinus`. -/
theorem realShiftTildeMinus_def (α β : ℂ) (f : SmoothFun) :
    (realShiftTildeMinus α β f).val = fun x ↦ deriv f.val x +
      (-α / Real.cosh (2 * x) + (-β - 1) * Real.tanh (2 * x)) * f.val x :=
  funext (val_realShiftTildeMinus_apply α β f)

/-- Reflected real factorization energy $\tilde{\mu}_\beta = -(-\beta - 1)^2$. -/
def realFactorEnergyTilde (β : ℂ) : ℂ := -(-β - 1) ^ 2

/-- Definitional formula for `realFactorEnergyTilde`. -/
theorem realFactorEnergyTilde_def (β : ℂ) : realFactorEnergyTilde β = -(-β - 1) ^ 2 := by rfl

/-- Standard complex raising shift operator
$C_{\alpha,\beta}^+ = -d/dx + i\beta / \cosh(2x) - i(\alpha - i)\tanh(2x)$. -/
noncomputable def complexShiftPlus (α β : ℂ) : Module.End ℂ SmoothFun :=
  -derivEnd + mulSmoothEnd
    (fun x ↦ Complex.I * β / Real.cosh (2 * x) - Complex.I * (α - Complex.I) * Real.tanh (2 * x))
    (by simpa only [sub_eq_add_neg, neg_mul] using
      contDiff_shiftWeight (Complex.I * β) (-(Complex.I * (α - Complex.I))) 2)

/-- Pointwise evaluation of `complexShiftPlus`. -/
@[simp, grind =] theorem val_complexShiftPlus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (complexShiftPlus α β f).val x = -deriv f.val x +
      (Complex.I * β / Real.cosh (2 * x) -
        Complex.I * (α - Complex.I) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [complexShiftPlus]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Submodule.coe_add, Submodule.coe_neg,
    Pi.add_apply, Pi.neg_apply, val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `complexShiftPlus`. -/
theorem complexShiftPlus_def (α β : ℂ) (f : SmoothFun) :
    (complexShiftPlus α β f).val = fun x ↦ -deriv f.val x +
      (Complex.I * β / Real.cosh (2 * x) -
        Complex.I * (α - Complex.I) * Real.tanh (2 * x)) * f.val x :=
  funext (val_complexShiftPlus_apply α β f)

/-- Standard complex lowering shift operator
$C_{\alpha,\beta}^- = d/dx + i\beta / \cosh(2x) - i(\alpha - i)\tanh(2x)$. -/
noncomputable def complexShiftMinus (α β : ℂ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ Complex.I * β / Real.cosh (2 * x) - Complex.I * (α - Complex.I) * Real.tanh (2 * x))
    (by simpa only [sub_eq_add_neg, neg_mul] using
      contDiff_shiftWeight (Complex.I * β) (-(Complex.I * (α - Complex.I))) 2)

/-- Pointwise evaluation of `complexShiftMinus`. -/
@[simp, grind =] theorem val_complexShiftMinus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (complexShiftMinus α β f).val x = deriv f.val x +
      (Complex.I * β / Real.cosh (2 * x) -
        Complex.I * (α - Complex.I) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [complexShiftMinus]
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `complexShiftMinus`. -/
theorem complexShiftMinus_def (α β : ℂ) (f : SmoothFun) :
    (complexShiftMinus α β f).val = fun x ↦ deriv f.val x +
      (Complex.I * β / Real.cosh (2 * x) -
        Complex.I * (α - Complex.I) * Real.tanh (2 * x)) * f.val x :=
  funext (val_complexShiftMinus_apply α β f)

/-- Standard complex factorization energy $\mu_\alpha = (\alpha - i)^2$. -/
def complexFactorEnergy (α : ℂ) : ℂ := (α - Complex.I) ^ 2

/-- Definitional formula for `complexFactorEnergy`. -/
theorem complexFactorEnergy_def (α : ℂ) : complexFactorEnergy α = (α - Complex.I) ^ 2 := by rfl

/-- Coefficient-conjugated complex lowering operator $(C_{\alpha,\beta}^-)^*$:
$d/dx + \overline{i\beta} / \cosh(2x) + \overline{-i(\alpha - i)}\tanh(2x)$. -/
noncomputable def complexShiftMinusConj (α β : ℂ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ star (Complex.I * β) / Real.cosh (2 * x) +
      star (-Complex.I * (α - Complex.I)) * Real.tanh (2 * x))
    (contDiff_shiftWeight (star (Complex.I * β)) (star (-Complex.I * (α - Complex.I))) 2)

/-- Pointwise evaluation of `complexShiftMinusConj`. -/
@[simp, grind =] theorem val_complexShiftMinusConj_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (complexShiftMinusConj α β f).val x = deriv f.val x +
      (star (Complex.I * β) / Real.cosh (2 * x) +
        star (-Complex.I * (α - Complex.I)) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [complexShiftMinusConj]
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `complexShiftMinusConj`. -/
theorem complexShiftMinusConj_def (α β : ℂ) (f : SmoothFun) :
    (complexShiftMinusConj α β f).val = fun x ↦ deriv f.val x +
      (star (Complex.I * β) / Real.cosh (2 * x) +
        star (-Complex.I * (α - Complex.I)) * Real.tanh (2 * x)) * f.val x :=
  funext (val_complexShiftMinusConj_apply α β f)

/-- Conjugation representation
$((C_{\alpha,\beta}^-)^* f)(x) = \overline{(C_{\alpha,\beta}^- \bar{f})(x)}$. -/
theorem val_complexShiftMinusConj_eq_star (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (complexShiftMinusConj α β f).val x =
      star ((complexShiftMinus α β (conjSmooth f)).val x) := by
  rw [val_complexShiftMinusConj_apply, val_complexShiftMinus_apply, deriv_conjSmooth_val,
    val_conjSmooth]
  simp only [Complex.star_def, map_add, map_sub, map_neg, map_mul, map_div₀,
    Complex.conj_ofReal, Complex.conj_conj]; ring

/-- Reflected complex raising shift operator
$\tilde{C}_{\alpha,\beta}^+ = -d/dx - i\beta / \cosh(2x) + i(\alpha + i)\tanh(2x)$. -/
noncomputable def complexShiftTildePlus (α β : ℂ) : Module.End ℂ SmoothFun :=
  -derivEnd + mulSmoothEnd
    (fun x ↦ -Complex.I * β / Real.cosh (2 * x) + Complex.I * (α + Complex.I) * Real.tanh (2 * x))
    (contDiff_shiftWeight (-Complex.I * β) (Complex.I * (α + Complex.I)) 2)

/-- Pointwise evaluation of `complexShiftTildePlus`. -/
@[simp, grind =] theorem val_complexShiftTildePlus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (complexShiftTildePlus α β f).val x = -deriv f.val x +
      (-Complex.I * β / Real.cosh (2 * x) +
        Complex.I * (α + Complex.I) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [complexShiftTildePlus]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Submodule.coe_add, Submodule.coe_neg,
    Pi.add_apply, Pi.neg_apply, val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `complexShiftTildePlus`. -/
theorem complexShiftTildePlus_def (α β : ℂ) (f : SmoothFun) :
    (complexShiftTildePlus α β f).val = fun x ↦ -deriv f.val x +
      (-Complex.I * β / Real.cosh (2 * x) +
        Complex.I * (α + Complex.I) * Real.tanh (2 * x)) * f.val x :=
  funext (val_complexShiftTildePlus_apply α β f)

/-- Reflected complex lowering shift operator
$\tilde{C}_{\alpha,\beta}^- = d/dx - i\beta / \cosh(2x) + i(\alpha + i)\tanh(2x)$. -/
noncomputable def complexShiftTildeMinus (α β : ℂ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ -Complex.I * β / Real.cosh (2 * x) + Complex.I * (α + Complex.I) * Real.tanh (2 * x))
    (contDiff_shiftWeight (-Complex.I * β) (Complex.I * (α + Complex.I)) 2)

/-- Pointwise evaluation of `complexShiftTildeMinus`. -/
@[simp, grind =] theorem val_complexShiftTildeMinus_apply (α β : ℂ) (f : SmoothFun) (x : ℝ) :
    (complexShiftTildeMinus α β f).val x = deriv f.val x +
      (-Complex.I * β / Real.cosh (2 * x) +
        Complex.I * (α + Complex.I) * Real.tanh (2 * x)) * f.val x := by
  dsimp only [complexShiftTildeMinus]
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    val_derivEnd_apply, val_mulSmoothEnd_apply]

/-- Definitional formula for `complexShiftTildeMinus`. -/
theorem complexShiftTildeMinus_def (α β : ℂ) (f : SmoothFun) :
    (complexShiftTildeMinus α β f).val = fun x ↦ deriv f.val x +
      (-Complex.I * β / Real.cosh (2 * x) +
        Complex.I * (α + Complex.I) * Real.tanh (2 * x)) * f.val x :=
  funext (val_complexShiftTildeMinus_apply α β f)

/-- Reflected complex factorization energy $\tilde{\mu}_\alpha = (\alpha + i)^2$. -/
def complexFactorEnergyTilde (α : ℂ) : ℂ := (α + Complex.I) ^ 2

/-- Definitional formula for `complexFactorEnergyTilde`. -/
theorem complexFactorEnergyTilde_def (α : ℂ) :
    complexFactorEnergyTilde α = (α + Complex.I) ^ 2 := by rfl

/-! ### 2. Factorizations, Intertwining & Erratum 1 -/

private lemma hScale2 (α β : ℂ) : scarfHamiltonianScale α β 2 = scarfHamiltonian α β :=
  end_ext_val fun f x ↦ by
    rw [val_scarfHamiltonianScale_apply, val_scarfHamiltonian_apply, scarfPotentialScale_two]

private lemma rpScale2 (α β : ℂ) : realShiftScalePlus α β 2 = realShiftPlus α β :=
  end_ext_val fun f x ↦ by rw [val_realShiftScalePlus_apply, val_realShiftPlus_apply]; norm_num

private lemma rmScale2 (α β : ℂ) : realShiftScaleMinus α β 2 = realShiftMinus α β :=
  end_ext_val fun f x ↦ by rw [val_realShiftScaleMinus_apply, val_realShiftMinus_apply]; norm_num

private lemma reScale2 (β : ℂ) : realFactorEnergyScale β 2 = realFactorEnergy β := by
  rw [realFactorEnergyScale_def, realFactorEnergy_def]; norm_num

private lemma cpScale2 (α β : ℂ) : complexShiftScalePlus α β 2 = complexShiftPlus α β :=
  end_ext_val fun f x ↦ by
    rw [val_complexShiftScalePlus_apply, val_complexShiftPlus_apply]; norm_num

private lemma cmScale2 (α β : ℂ) : complexShiftScaleMinus α β 2 = complexShiftMinus α β :=
  end_ext_val fun f x ↦ by
    rw [val_complexShiftScaleMinus_apply, val_complexShiftMinus_apply]; norm_num

private lemma ceScale2 (α : ℂ) : complexFactorEnergyScale α 2 = complexFactorEnergy α := by
  rw [complexFactorEnergyScale_def, complexFactorEnergy_def]; norm_num

/-- **Erratum 1 repair**: $\tilde{A}_{\alpha,\beta}^+ = -A_{\alpha,\beta+2}^-$. -/
theorem realShiftTildePlus_eq_neg (α β : ℂ) :
    realShiftTildePlus α β = -realShiftMinus α (β + 2) :=
  end_ext_val fun f x ↦ by
    change (realShiftTildePlus α β f).val x = -((realShiftMinus α (β + 2) f).val x)
    rw [val_realShiftTildePlus_apply, val_realShiftMinus_apply]; ring

/-- **Erratum 1 repair**: $\tilde{A}_{\alpha,\beta}^- = -A_{\alpha,\beta+2}^+$. -/
theorem realShiftTildeMinus_eq_neg (α β : ℂ) :
    realShiftTildeMinus α β = -realShiftPlus α (β + 2) :=
  end_ext_val fun f x ↦ by
    change (realShiftTildeMinus α β f).val x = -((realShiftPlus α (β + 2) f).val x)
    rw [val_realShiftTildeMinus_apply, val_realShiftPlus_apply]; ring

/-- **Erratum 1 disproof**: $\tilde{A}_{\alpha,\beta}^\pm \neq A_{\alpha,\beta+2}^\mp$ for all
$\alpha, \beta \in \mathbb{C}$. -/
theorem realShiftTilde_ne_realShift_add_two (α β : ℂ) :
    realShiftTildePlus α β ≠ realShiftMinus α (β + 2) ∧
      realShiftTildeMinus α β ≠ realShiftPlus α (β + 2) := by
  let idSmooth : SmoothFun := mkSmoothFun (fun x : ℝ ↦ (x : ℂ)) Complex.ofRealCLM.contDiff
  have hid_val : idSmooth.val = fun x : ℝ ↦ (x : ℂ) := val_mkSmoothFun _ _
  have hid_deriv : deriv idSmooth.val 0 = 1 := by
    rw [hid_val]
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id' (0 : ℝ))).deriv
  have hid_zero : idSmooth.val 0 = 0 := by rw [hid_val]; exact Complex.ofReal_zero
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congr_fun (congr_arg Subtype.val (LinearMap.congr_fun h idSmooth)) 0
    rw [val_realShiftTildePlus_apply, val_realShiftMinus_apply, hid_deriv, hid_zero] at hv
    norm_num at hv
  · have hv := congr_fun (congr_arg Subtype.val (LinearMap.congr_fun h idSmooth)) 0
    rw [val_realShiftTildeMinus_apply, val_realShiftPlus_apply, hid_deriv, hid_zero] at hv
    norm_num at hv

/-- Equality of reflected and shifted real energies $\tilde{\mu}_\beta = \mu_{\beta+2}$. -/
theorem realFactorEnergyTilde_eq (β : ℂ) : realFactorEnergyTilde β = realFactorEnergy (β + 2) := by
  rw [realFactorEnergyTilde_def, realFactorEnergy_def]; ring

/-- Sign relation $\tilde{C}_{\alpha,\beta}^+ = -C_{\alpha+2i,\beta}^-$. -/
theorem complexShiftTildePlus_eq_neg (α β : ℂ) :
    complexShiftTildePlus α β = -complexShiftMinus (α + 2 * Complex.I) β :=
  end_ext_val fun f x ↦ by
    change (complexShiftTildePlus α β f).val x =
      -((complexShiftMinus (α + 2 * Complex.I) β f).val x)
    rw [val_complexShiftTildePlus_apply, val_complexShiftMinus_apply]; ring

/-- Sign relation $\tilde{C}_{\alpha,\beta}^- = -C_{\alpha+2i,\beta}^+$. -/
theorem complexShiftTildeMinus_eq_neg (α β : ℂ) :
    complexShiftTildeMinus α β = -complexShiftPlus (α + 2 * Complex.I) β :=
  end_ext_val fun f x ↦ by
    change (complexShiftTildeMinus α β f).val x =
      -((complexShiftPlus (α + 2 * Complex.I) β f).val x)
    rw [val_complexShiftTildeMinus_apply, val_complexShiftPlus_apply]; ring

/-- Equality of reflected and shifted complex energies $\tilde{\mu}_\alpha = \mu_{\alpha+2i}$. -/
theorem complexFactorEnergyTilde_eq (α : ℂ) :
    complexFactorEnergyTilde α = complexFactorEnergy (α + 2 * Complex.I) := by
  rw [complexFactorEnergyTilde_def, complexFactorEnergy_def]; ring

/-- Standard real factorization $H_{\alpha,\beta} = A_{\alpha,\beta}^+ A_{\alpha,\beta}^- +
\mu_\beta$. -/
theorem scarfHamiltonian_eq_realShift (α β : ℂ) : scarfHamiltonian α β =
    realShiftPlus α β * realShiftMinus α β + algebraMap ℂ _ (realFactorEnergy β) := by
  simpa only [hScale2, rpScale2, rmScale2, reScale2] using
    scarfHamiltonianScale_eq_realShiftScale α β 2

/-- Partner real factorization
$H_{\alpha,\beta} = A_{\alpha,\beta+2}^- A_{\alpha,\beta+2}^+ + \mu_{\beta+2}$. -/
theorem scarfHamiltonian_eq_realShift_add_two (α β : ℂ) : scarfHamiltonian α β =
    realShiftMinus α (β + 2) * realShiftPlus α (β + 2) +
      algebraMap ℂ _ (realFactorEnergy (β + 2)) := by
  simpa only [hScale2, rpScale2, rmScale2, reScale2, Complex.ofReal_ofNat] using
    scarfHamiltonianScale_eq_realShiftScale_add α β 2

/-- Reflected real factorization
$H_{\alpha,\beta} = \tilde{A}_{\alpha,\beta}^+ \tilde{A}_{\alpha,\beta}^- + \tilde{\mu}_\beta$. -/
theorem scarfHamiltonian_eq_realShiftTilde (α β : ℂ) : scarfHamiltonian α β =
    realShiftTildePlus α β * realShiftTildeMinus α β +
      algebraMap ℂ _ (realFactorEnergyTilde β) := by
  rw [realShiftTildePlus_eq_neg, realShiftTildeMinus_eq_neg, neg_mul_neg,
    realFactorEnergyTilde_eq, scarfHamiltonian_eq_realShift_add_two]

/-- Real lowering intertwining
$A_{\alpha,\beta}^- H_{\alpha,\beta} = H_{\alpha,\beta-2} A_{\alpha,\beta}^-$. -/
theorem realShiftMinus_mul_scarfHamiltonian (α β : ℂ) :
    realShiftMinus α β * scarfHamiltonian α β =
      scarfHamiltonian α (β - 2) * realShiftMinus α β := by
  simpa only [hScale2, rmScale2, Complex.ofReal_ofNat] using
    realShiftScaleMinus_mul_scarfHamiltonianScale α β 2

/-- Real raising intertwining
$A_{\alpha,\beta}^+ H_{\alpha,\beta-2} = H_{\alpha,\beta} A_{\alpha,\beta}^+$. -/
theorem realShiftPlus_mul_scarfHamiltonian (α β : ℂ) :
    realShiftPlus α β * scarfHamiltonian α (β - 2) =
      scarfHamiltonian α β * realShiftPlus α β := by
  simpa only [hScale2, rpScale2, Complex.ofReal_ofNat] using
    realShiftScalePlus_mul_scarfHamiltonianScale α β 2

/-- Standard complex factorization
$H_{\alpha,\beta} = C_{\alpha,\beta}^+ C_{\alpha,\beta}^- + \mu_\alpha$. -/
theorem scarfHamiltonian_eq_complexShift (α β : ℂ) : scarfHamiltonian α β =
    complexShiftPlus α β * complexShiftMinus α β + algebraMap ℂ _ (complexFactorEnergy α) := by
  simpa only [hScale2, cpScale2, cmScale2, ceScale2] using
    scarfHamiltonianScale_eq_complexShiftScale α β 2

/-- Partner complex factorization
$H_{\alpha,\beta} = C_{\alpha+2i,\beta}^- C_{\alpha+2i,\beta}^+ + \mu_{\alpha+2i}$. -/
theorem scarfHamiltonian_eq_complexShift_add_two_I (α β : ℂ) : scarfHamiltonian α β =
    complexShiftMinus (α + 2 * Complex.I) β * complexShiftPlus (α + 2 * Complex.I) β +
      algebraMap ℂ _ (complexFactorEnergy (α + 2 * Complex.I)) := by
  simpa only [hScale2, cpScale2, cmScale2, ceScale2, Complex.ofReal_ofNat] using
    scarfHamiltonianScale_eq_complexShiftScale_add α β 2

/-- Reflected complex factorization
$H_{\alpha,\beta} = \tilde{C}_{\alpha,\beta}^+ \tilde{C}_{\alpha,\beta}^- + \tilde{\mu}_\alpha$. -/
theorem scarfHamiltonian_eq_complexShiftTilde (α β : ℂ) : scarfHamiltonian α β =
    complexShiftTildePlus α β * complexShiftTildeMinus α β +
      algebraMap ℂ _ (complexFactorEnergyTilde α) := by
  rw [complexShiftTildePlus_eq_neg, complexShiftTildeMinus_eq_neg, neg_mul_neg,
    complexFactorEnergyTilde_eq, scarfHamiltonian_eq_complexShift_add_two_I]

/-- Complex lowering intertwining
$C_{\alpha,\beta}^- H_{\alpha,\beta} = H_{\alpha-2i,\beta} C_{\alpha,\beta}^-$. -/
theorem complexShiftMinus_mul_scarfHamiltonian (α β : ℂ) :
    complexShiftMinus α β * scarfHamiltonian α β =
      scarfHamiltonian (α - 2 * Complex.I) β * complexShiftMinus α β := by
  simpa only [hScale2, cmScale2, Complex.ofReal_ofNat] using
    complexShiftScaleMinus_mul_scarfHamiltonianScale α β 2

/-- Complex raising intertwining
$C_{\alpha,\beta}^+ H_{\alpha-2i,\beta} = H_{\alpha,\beta} C_{\alpha,\beta}^+$. -/
theorem complexShiftPlus_mul_scarfHamiltonian (α β : ℂ) :
    complexShiftPlus α β * scarfHamiltonian (α - 2 * Complex.I) β =
      scarfHamiltonian α β * complexShiftPlus α β := by
  simpa only [hScale2, cpScale2, Complex.ofReal_ofNat] using
    complexShiftScalePlus_mul_scarfHamiltonianScale α β 2

private lemma sub_eq_of_factorization_eq {P₁ P₂ : Module.End ℂ SmoothFun} {c₁ c₂ : ℂ}
    (h : P₁ + algebraMap ℂ _ c₁ = P₂ + algebraMap ℂ _ c₂) :
    P₁ - P₂ = algebraMap ℂ (Module.End ℂ SmoothFun) (-c₁ + c₂) := by
  rw [map_add, map_neg]
  calc P₁ - P₂ = (P₁ + algebraMap ℂ _ c₁) - (P₂ + algebraMap ℂ _ c₁) := by abel
    _ = (P₂ + algebraMap ℂ _ c₂) - (P₂ + algebraMap ℂ _ c₁) := by rw [h]
    _ = -algebraMap ℂ _ c₁ + algebraMap ℂ _ c₂ := by abel

/-- Difference of shifted real factorizations in terms of factorization energies. -/
theorem realShift_comm_diff_eq_realFactorEnergy (α β : ℂ) :
    realShiftMinus α (β + 2) * realShiftPlus α (β + 2) - realShiftPlus α β * realShiftMinus α β =
      algebraMap ℂ (Module.End ℂ SmoothFun) (-realFactorEnergy (β + 2) + realFactorEnergy β) :=
  sub_eq_of_factorization_eq
    ((scarfHamiltonian_eq_realShift_add_two α β).symm.trans (scarfHamiltonian_eq_realShift α β))

/-- Shifted real factorization commutator identity:
$A_{\alpha,\beta+2}^- A_{\alpha,\beta+2}^+ - A_{\alpha,\beta}^+ A_{\alpha,\beta}^- = 4\beta$. -/
theorem realShift_comm_diff (α β : ℂ) :
    realShiftMinus α (β + 2) * realShiftPlus α (β + 2) - realShiftPlus α β * realShiftMinus α β =
      algebraMap ℂ (Module.End ℂ SmoothFun) (4 * β) := by
  rw [realShift_comm_diff_eq_realFactorEnergy]
  congr 1; rw [realFactorEnergy_def, realFactorEnergy_def]; ring

/-- Shifted complex factorization commutator identity:
$C_{\alpha+2i,\beta}^- C_{\alpha+2i,\beta}^+ - C_{\alpha,\beta}^+ C_{\alpha,\beta}^- =
-4 i \alpha$. -/
theorem complexShift_comm_diff (α β : ℂ) :
    complexShiftMinus (α + 2 * Complex.I) β * complexShiftPlus (α + 2 * Complex.I) β -
        complexShiftPlus α β * complexShiftMinus α β =
      algebraMap ℂ (Module.End ℂ SmoothFun) (-4 * Complex.I * α) := by
  rw [sub_eq_of_factorization_eq ((scarfHamiltonian_eq_complexShift_add_two_I α β).symm.trans
    (scarfHamiltonian_eq_complexShift α β))]
  congr 1; rw [complexFactorEnergy_def, complexFactorEnergy_def]; ring

end Papers.arxiv_2309_06044
