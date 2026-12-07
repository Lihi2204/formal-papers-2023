module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trinh Tuan, "Boundedness in $L_p$ spaces
   for the Hartley-Fourier convolutions operator and their applications", arXiv:2306.12378,
   https://arxiv.org/abs/2306.12378, DOI: https://doi.org/10.1007/s10958-023-06422-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2306_12378.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2306_12378.YoungInequalities

/-!
# Normed Ring Structures and Titchmarsh-Type Zero-Divisor Theorems

Formalizes Section 4.1 of Trinh Tuan, *"Boundedness in $L_p$ spaces for the Hartley-Fourier
convolutions operator and their applications"*, `arXiv:2306.12378v3`, under standard Lean axioms:
* Non-associative normed ring `L1HartleyFourier` (Definition 3 & Theorem 4.1), repaired mixed
  and even-factor associativity laws, and commutative non-unital Banach algebra `L1Hartley`.
* Holomorphic strip extensions on `stripOne` and Titchmarsh-type zero-divisor theorems
  (`titchmarsh_hartleyFourierConv_ae`, `titchmarsh_hartleyFourierConv`,
  `titchmarsh_hartleyConv_ae`, `titchmarsh_hartleyConv`; Definition 4 & Theorem 4.2).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_12378

open MeasureTheory Filter Set
open scoped Topology

/-! ### 1. Spectral Identities, Mixed Associativity, and $L^1$ Convolution Bounds -/

/-- Decomposition $(Fg)(y) = \frac{1 - i}{2}(H_1 g)(y) + \frac{1 + i}{2}(H_1 g)(-y)$ on $L^1$. -/
theorem fourierTransform_eq_hartley1 {g : ℝ → ℂ} (hg : Integrable g volume) (y : ℝ) :
    fourierTransform g y = ((1 - Complex.I) / 2) * hartleyTransform .H1 g y +
      ((1 + Complex.I) / 2) * hartleyTransform .H1 g (-y) := by
  have h1 := (integrable_mul_cas .H1 hg y).const_mul ((1 - Complex.I) / 2)
  have h2 := (integrable_mul_cas .H1 hg (-y)).const_mul ((1 + Complex.I) / 2)
  rw [HartleyKind.sign_H1] at h1 h2
  rw [fourierTransform_apply, hartleyTransform_apply, hartleyTransform_apply, HartleyKind.sign_H1,
    show (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * g x) =
      ((1 - Complex.I) / 2) * (∫ x : ℝ, g x * (cas (1 * x * y) : ℂ)) +
        ((1 + Complex.I) / 2) * (∫ x : ℝ, g x * (cas (1 * x * (-y)) : ℂ)) by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show -Complex.I * (x : ℂ) * (y : ℂ) = -Complex.I * ((x * y : ℝ) : ℂ) by
          push_cast; ring, exp_neg_I_mul_eq_cas (x * y), show 1 * x * y = x * y by ring,
          show 1 * x * (-y) = -(x * y) by ring]; ring)]
  ring
theorem fourierTransform_comp_neg (h : ℝ → ℂ) (y : ℝ) :
    fourierTransform (fun x ↦ h (-x)) y = fourierTransform h (-y) := by
  rw [fourierTransform_apply, fourierTransform_apply,
    ← integral_neg_eq_self (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * h (-x))]
  exact congrArg _ (integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [neg_neg]; congr 2; push_cast; ring))
/-- Spectral formula for the Fourier transform of `hartleyFourierConv g h` on $L^1$. -/
theorem fourierTransform_hartleyFourierConv {g h : ℝ → ℂ} (hg : Integrable g volume)
    (hh : Integrable h volume) (y : ℝ) : fourierTransform (hartleyFourierConv g h) y =
      ((1 - Complex.I) / 2) * hartleyTransform .H1 g y * fourierTransform h y +
        ((1 + Complex.I) / 2) * hartleyTransform .H1 g (-y) * fourierTransform h (-y) := by
  rw [fourierTransform_eq_hartley1 (integrable_hartleyFourierConv hg hh) y,
    hartley1_hartleyFourierConv hg hh y, hartley1_hartleyFourierConv hg hh (-y)]; ring
/-- When $h \in L^1(\mathbb{R})$ is a.e. even, $F(g \ast_{H_1, F} h)(y) = (Fg)(y)\,(Fh)(y)$. -/
theorem fourierTransform_hartleyFourierConv_of_even_ae {g h : ℝ → ℂ} (hg : Integrable g volume)
    (hh : Integrable h volume) (heven : (fun x ↦ h (-x)) =ᵐ[volume] h) (y : ℝ) :
    fourierTransform (hartleyFourierConv g h) y =
      fourierTransform g y * fourierTransform h y := by
  rw [fourierTransform_hartleyFourierConv hg hh y, ← fourierTransform_comp_neg,
    fourierTransform_congr_ae heven, fourierTransform_eq_hartley1 hg y]; ring
theorem fourierTransform_hartleyFourierConv_of_even {g h : ℝ → ℂ} (hg : Integrable g volume)
    (hh : Integrable h volume) (heven : ∀ x, h (-x) = h x) (y : ℝ) :
    fourierTransform (hartleyFourierConv g h) y = fourierTransform g y * fourierTransform h y :=
  fourierTransform_hartleyFourierConv_of_even_ae hg hh (.of_forall heven) y
private theorem ae_eq_of_hartley_eq (k : HartleyKind) {φ ψ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hψ : Integrable ψ volume) (h : ∀ y, hartleyTransform k φ y = hartleyTransform k ψ y) :
    φ =ᵐ[volume] ψ :=
  (ae_eq_zero_of_hartleyTransform_eq_zero k (hφ.sub hψ) fun y ↦ by
    rw [hartleyTransform_sub k hφ hψ, h y, sub_self]).mono fun _ ↦ sub_eq_zero.mp
/-- Mixed associativity $(f \ast_{H_1, F} g) \ast_{H_1, F} h =^{\mathrm{a.e.}}
f \ast_{H_1, F} (g \ast_F h)$ on $L^1(\mathbb{R})$. -/
theorem hartleyFourierConv_assoc_fourierConv {f g h : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hh : Integrable h volume) :
    hartleyFourierConv (hartleyFourierConv f g) h =ᵐ[volume]
      hartleyFourierConv f (fourierConv g h) := by
  have ihfg := integrable_hartleyFourierConv hf hg; have ifgh := integrable_fourierConv hg hh
  refine ae_eq_of_hartley_eq .H1 (integrable_hartleyFourierConv ihfg hh)
    (integrable_hartleyFourierConv hf ifgh) fun _ ↦ ?_
  rw [hartley1_hartleyFourierConv ihfg hh, hartley1_hartleyFourierConv hf hg,
    hartley1_hartleyFourierConv hf ifgh, fourierTransform_fourierConv hg hh, mul_assoc]
/-- Right-even associativity $(f \ast_{H_1, F} g) \ast_{H_1, F} h =^{\mathrm{a.e.}}
f \ast_{H_1, F} (g \ast_{H_1, F} h)$ when $h \in L^1(\mathbb{R})$ is a.e. even. -/
theorem hartleyFourierConv_assoc_of_even_right {f g h : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hh : Integrable h volume)
    (heven : (fun x ↦ h (-x)) =ᵐ[volume] h) :
    hartleyFourierConv (hartleyFourierConv f g) h =ᵐ[volume]
      hartleyFourierConv f (hartleyFourierConv g h) := by
  have ihfg := integrable_hartleyFourierConv hf hg
  have ihgh := integrable_hartleyFourierConv hg hh
  refine ae_eq_of_hartley_eq .H1 (integrable_hartleyFourierConv ihfg hh)
    (integrable_hartleyFourierConv hf ihgh) fun _ ↦ ?_
  rw [hartley1_hartleyFourierConv ihfg hh, hartley1_hartleyFourierConv hf hg,
    hartley1_hartleyFourierConv hf ihgh,
    fourierTransform_hartleyFourierConv_of_even_ae hg hh heven, mul_assoc]

private theorem sqrt_two_div_pi_le_one : √(2 / Real.pi) ≤ 1 :=
  Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le)

/-! ### 2. The Non-Associative Normed Ring $(L_1(\mathbb{R}), \ast_{H_1, F})$ -/

private theorem ht_zero (k : HartleyKind) (y : ℝ) :
    hartleyTransform k (⇑(0 : ℝ →₁[volume] ℂ)) y = 0 :=
  (hartleyTransform_congr_ae k (Lp.coeFn_zero ℂ 1 _) y).trans (hartleyTransform_zero k y)
private theorem ht_add (k : HartleyKind) (f g : ℝ →₁[volume] ℂ) (y : ℝ) :
    hartleyTransform k (⇑(f + g)) y = hartleyTransform k (⇑f) y + hartleyTransform k (⇑g) y :=
  (hartleyTransform_congr_ae k (Lp.coeFn_add f g) y).trans
    (hartleyTransform_add k (L1.integrable_coeFn f) (L1.integrable_coeFn g) y)
private theorem ht_smul (k : HartleyKind) (c : ℂ) (f : ℝ →₁[volume] ℂ) (y : ℝ) :
    hartleyTransform k (⇑(c • f)) y = c * hartleyTransform k (⇑f) y :=
  (hartleyTransform_congr_ae k (Lp.coeFn_smul c f) y).trans (hartleyTransform_smul k c _ y)
private theorem ft_zero (y : ℝ) : fourierTransform (⇑(0 : ℝ →₁[volume] ℂ)) y = 0 :=
  (fourierTransform_congr_ae (Lp.coeFn_zero ℂ 1 _) y).trans (fourierTransform_zero y)
private theorem ft_add (f g : ℝ →₁[volume] ℂ) (y : ℝ) :
    fourierTransform (⇑(f + g)) y = fourierTransform (⇑f) y + fourierTransform (⇑g) y :=
  (fourierTransform_congr_ae (Lp.coeFn_add f g) y).trans
    (fourierTransform_add (L1.integrable_coeFn f) (L1.integrable_coeFn g) y)
private theorem ft_smul (c : ℂ) (f : ℝ →₁[volume] ℂ) (y : ℝ) :
    fourierTransform (⇑(c • f)) y = c * fourierTransform (⇑f) y :=
  (fourierTransform_congr_ae (Lp.coeFn_smul c f) y).trans (fourierTransform_smul c _ y)
private theorem lp_eq_of_ht_eq (k : HartleyKind) {f g : ℝ →₁[volume] ℂ}
    (h : ∀ y, hartleyTransform k (⇑f) y = hartleyTransform k (⇑g) y) : f = g :=
  Lp.ext (ae_eq_of_hartley_eq k (L1.integrable_coeFn f) (L1.integrable_coeFn g) h)

/-- Banach space $L^1(\mathbb{R}, \mathbb{C})$ with Hartley–Fourier multiplication. -/
@[ext] structure L1HartleyFourier where
  /-- Wrap an $L^1(\mathbb{R}, \mathbb{C})$ class in `L1HartleyFourier`. -/
  toL1 ::
  /-- Underlying $L^1(\mathbb{R}, \mathbb{C})$ equivalence class. -/
  ofL1 : ℝ →₁[volume] ℂ

namespace L1HartleyFourier
@[simp] theorem ofL1_toL1 (f : ℝ →₁[volume] ℂ) : (toL1 f).ofL1 = f := by rfl
/-- Equivalence between `L1HartleyFourier` and `ℝ →₁[volume] ℂ`. -/
def equiv : L1HartleyFourier ≃ (ℝ →₁[volume] ℂ) := ⟨ofL1, toL1, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup L1HartleyFourier := equiv.addCommGroup
/-- Additive equivalence between `L1HartleyFourier` and `ℝ →₁[volume] ℂ`. -/
def addEquiv : L1HartleyFourier ≃+ (ℝ →₁[volume] ℂ) := { equiv with map_add' _ _ := rfl }
instance instModule : Module ℂ L1HartleyFourier := addEquiv.module ℂ
/-- Complex linear equivalence between `L1HartleyFourier` and `ℝ →₁[volume] ℂ`. -/
def linearEquiv : L1HartleyFourier ≃ₗ[ℂ] (ℝ →₁[volume] ℂ) :=
  { addEquiv with map_smul' _ _ := rfl }
@[simp, grind =] theorem ofL1_zero : (0 : L1HartleyFourier).ofL1 = 0 := by rfl
@[simp, grind =] theorem ofL1_add (u v : L1HartleyFourier) :
    (u + v).ofL1 = u.ofL1 + v.ofL1 := by rfl
@[simp, grind =] theorem ofL1_smul (c : ℂ) (u : L1HartleyFourier) :
    (c • u).ofL1 = c • u.ofL1 := by rfl
instance instNormedAddCommGroup : NormedAddCommGroup L1HartleyFourier :=
  NormedAddCommGroup.induced _ _ (linearEquiv : L1HartleyFourier ≃ₗ[ℂ] _) linearEquiv.injective
instance instNormedSpace : NormedSpace ℂ L1HartleyFourier :=
  NormedSpace.induced ℂ _ _ (linearEquiv : L1HartleyFourier ≃ₗ[ℂ] _)
@[simp, grind =] theorem norm_ofL1 (u : L1HartleyFourier) : ‖u.ofL1‖ = ‖u‖ := by rfl
/-- Linear isometric equivalence between `L1HartleyFourier` and `ℝ →₁[volume] ℂ`. -/
def linearIsometryEquiv : L1HartleyFourier ≃ₗᵢ[ℂ] (ℝ →₁[volume] ℂ) :=
  { linearEquiv with norm_map' := norm_ofL1 }
@[simp, grind =] theorem linearIsometryEquiv_apply (u : L1HartleyFourier) :
    linearIsometryEquiv u = u.ofL1 := by rfl
instance instCompleteSpace : CompleteSpace L1HartleyFourier :=
  linearIsometryEquiv.toIsometryEquiv.completeSpace_iff.2 inferInstance
theorem integrable_ofL1 (u : L1HartleyFourier) : Integrable (⇑u.ofL1) volume :=
  L1.integrable_coeFn u.ofL1
instance instMul : Mul L1HartleyFourier :=
  ⟨fun u v ↦ toL1 ((integrable_hartleyFourierConv u.integrable_ofL1 v.integrable_ofL1).toL1 _)⟩
theorem mul_def (u v : L1HartleyFourier) : u * v =
    toL1 ((integrable_hartleyFourierConv u.integrable_ofL1 v.integrable_ofL1).toL1 _) := by rfl
theorem coeFn_ofL1_mul (u v : L1HartleyFourier) :
    ⇑(u * v).ofL1 =ᵐ[volume] hartleyFourierConv (⇑u.ofL1) (⇑v.ofL1) :=
  (integrable_hartleyFourierConv u.integrable_ofL1 v.integrable_ofL1).coeFn_toL1
theorem hartley1_ofL1_mul (u v : L1HartleyFourier) (y : ℝ) :
    hartleyTransform .H1 (⇑(u * v).ofL1) y =
      hartleyTransform .H1 (⇑u.ofL1) y * fourierTransform (⇑v.ofL1) y :=
  (hartleyTransform_congr_ae .H1 (coeFn_ofL1_mul u v) y).trans
    (hartley1_hartleyFourierConv u.integrable_ofL1 v.integrable_ofL1 y)
theorem ext_of_hartleyTransform_eq (k : HartleyKind) {u v : L1HartleyFourier}
    (h : ∀ y : ℝ, hartleyTransform k (⇑u.ofL1) y = hartleyTransform k (⇑v.ofL1) y) : u = v :=
  L1HartleyFourier.ext (lp_eq_of_ht_eq k h)
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing L1HartleyFourier :=
  let e {u v} := ext_of_hartleyTransform_eq .H1 (u := u) (v := v)
  { instAddCommGroup with
    mul := (· * ·)
    left_distrib _ _ _ := e fun _ ↦ by
      simp only [hartley1_ofL1_mul, ofL1_add, ht_add, ft_add, mul_add]
    right_distrib _ _ _ := e fun _ ↦ by simp only [hartley1_ofL1_mul, ofL1_add, ht_add, add_mul]
    zero_mul _ := e fun _ ↦ by simp only [hartley1_ofL1_mul, ofL1_zero, ht_zero, zero_mul]
    mul_zero _ := e fun _ ↦ by
      simp only [hartley1_ofL1_mul, ofL1_zero, ft_zero, ht_zero, mul_zero] }
instance instIsScalarTower : IsScalarTower ℂ L1HartleyFourier L1HartleyFourier :=
  ⟨fun _ _ _ ↦ ext_of_hartleyTransform_eq .H1 fun _ ↦ by
    simp only [smul_eq_mul, hartley1_ofL1_mul, ofL1_smul, ht_smul, mul_assoc]⟩
instance instSMulCommClass : SMulCommClass ℂ L1HartleyFourier L1HartleyFourier :=
  ⟨fun _ _ _ ↦ ext_of_hartleyTransform_eq .H1 fun _ ↦ by
    simp only [smul_eq_mul, hartley1_ofL1_mul, ofL1_smul, ht_smul, ft_smul, mul_left_comm]⟩
theorem norm_mul_le_sqrt_two_div_pi (u v : L1HartleyFourier) :
    ‖u * v‖ ≤ √(2 / Real.pi) * ‖u‖ * ‖v‖ := by
  rw [← norm_ofL1, ← norm_ofL1 u, ← norm_ofL1 v, L1.norm_eq_integral_norm,
    L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    integral_congr_ae ((coeFn_ofL1_mul u v).mono fun _ hx ↦ congrArg norm hx)]
  exact integral_norm_hartleyFourierConv_le u.integrable_ofL1 v.integrable_ofL1
theorem norm_mul_le (u v : L1HartleyFourier) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_mul_le_sqrt_two_div_pi u v).trans ((mul_assoc _ _ _).trans_le
    (mul_le_of_le_one_left (mul_nonneg (norm_nonneg u) (norm_nonneg v)) sqrt_two_div_pi_le_one))
end L1HartleyFourier

/-- The $\sqrt[4]{2 / \pi}$-rescaled $L^1$ norm on `L1HartleyFourier`. -/
def rescaledL1Norm (u : L1HartleyFourier) : ℝ := (2 / Real.pi) ^ ((1 : ℝ) / 4) * ‖u‖
theorem rescaledL1Norm_def :
    rescaledL1Norm = fun u : L1HartleyFourier ↦ (2 / Real.pi) ^ ((1 : ℝ) / 4) * ‖u‖ := by rfl
@[simp, grind =] theorem rescaledL1Norm_apply (u : L1HartleyFourier) :
    rescaledL1Norm u = (2 / Real.pi) ^ ((1 : ℝ) / 4) * ‖u‖ := by rfl
theorem rescaledL1Norm_nonneg (u : L1HartleyFourier) : 0 ≤ rescaledL1Norm u :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg u)
/-- Submultiplicativity of `rescaledL1Norm` under Hartley–Fourier multiplication. -/
theorem rescaledL1Norm_mul_le (u v : L1HartleyFourier) :
    rescaledL1Norm (u * v) ≤ rescaledL1Norm u * rescaledL1Norm v := by
  rw [rescaledL1Norm_apply, rescaledL1Norm_apply, rescaledL1Norm_apply]
  let a : ℝ := 2 / Real.pi; let c : ℝ := a ^ ((1 : ℝ) / 4)
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hc1 : c ≤ 1 := (Real.rpow_le_rpow (by positivity)
    (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le) (by norm_num)).trans
    (by norm_num)
  have hsq : c * c = √a := by
    dsimp only [c]; rw [← Real.rpow_add (by positivity : 0 < a),
      show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left (L1HartleyFourier.norm_mul_le_sqrt_two_div_pi u v) hc0).trans
    ((show c * (√a * ‖u‖ * ‖v‖) = c * ((c * ‖u‖) * (c * ‖v‖)) by rw [← hsq]; ring).trans_le
      (mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg hc0 (norm_nonneg u)) (mul_nonneg hc0 (norm_nonneg v))) hc1))

/-! ### 3. Non-Commutativity, Non-Associativity, and Absence of Identity on `L1HartleyFourier` -/

private abbrev stdExpL1 : ℝ →₁[volume] ℂ := integrable_stdExpKernel.toL1 stdExpKernel
private theorem hartley1_stdExpL1 (y : ℝ) :
    hartleyTransform .H1 (⇑stdExpL1) y = 1 / (1 + (y : ℂ) ^ 2) :=
  (hartleyTransform_congr_ae .H1 integrable_stdExpKernel.coeFn_toL1 y).trans
    (hartleyTransform_stdExpKernel .H1 y)
private theorem fourier_stdExpL1 (y : ℝ) :
    fourierTransform (⇑stdExpL1) y = 1 / (1 + (y : ℂ) ^ 2) :=
  (fourierTransform_congr_ae integrable_stdExpKernel.coeFn_toL1 y).trans
    (fourierTransform_stdExpKernel y)
private theorem one_div_one_add_sq_ne_zero (y : ℝ) : (1 / (1 + (y : ℂ) ^ 2) : ℂ) ≠ 0 :=
  one_div_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')
private def unitIntervalInd : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator 1
private theorem integrable_unitIntervalInd : Integrable unitIntervalInd volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
private abbrev unitIndL1 : ℝ →₁[volume] ℂ := integrable_unitIntervalInd.toL1 unitIntervalInd
private def unitIndConst : ℂ := (1 / √(2 * Real.pi)) * (2 / Real.pi)
private theorem unitIndConst_ne_zero : unitIndConst ≠ 0 :=
  mul_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
private theorem hartley1_unitIndL1_sign {s : ℝ} (hs : s ^ 2 = 1) :
    hartleyTransform .H1 (⇑unitIndL1) (s * Real.pi) = (s : ℂ) * unitIndConst := by
  rw [hartleyTransform_congr_ae .H1 integrable_unitIntervalInd.coeFn_toL1, hartleyTransform_apply,
    HartleyKind.sign_H1,
    show (fun x : ℝ ↦ unitIntervalInd x * (cas (1 * x * (s * Real.pi)) : ℂ)) =
      (Ioc (0 : ℝ) 1).indicator fun x : ℝ ↦ (cas (s * (x * Real.pi)) : ℂ) from by
        ext x; dsimp only [unitIntervalInd]; by_cases hx : x ∈ Ioc (0 : ℝ) 1
        · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
          exact congrArg (fun t : ℝ ↦ (cas t : ℂ)) (by ring)
        · simp [hx],
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_ofReal]
  let F : ℝ → ℝ := fun x ↦ -s * cas (-s * (x * Real.pi)) / Real.pi
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cas (s * (x * Real.pi))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -s * (t * Real.pi)) (-s * Real.pi) x := by
      simpa [mul_assoc] using ((hasDerivAt_id x).mul_const Real.pi).const_mul (-s)
    refine ((((hasDerivAt_cas _).comp x hlin).const_mul (-s)).div_const Real.pi).congr_deriv ?_
    have := Real.pi_ne_zero; rw [show -(-s * (x * Real.pi)) = s * (x * Real.pi) by ring]
    field_simp; rw [hs, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_cas.comp
      (continuous_const.mul (continuous_id.mul continuous_const))).intervalIntegrable 0 1),
    show F 1 - F 0 = s * (2 / Real.pi) by
      dsimp only [F]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
        simp [cas_apply, Real.sin_pi, Real.cos_pi] <;> ring]
  dsimp only [unitIndConst]; push_cast; ring
private theorem hartley1_unitIndL1_pi :
    hartleyTransform .H1 (⇑unitIndL1) Real.pi = unitIndConst := by
  simpa using hartley1_unitIndL1_sign (one_pow 2)
private theorem hartley1_unitIndL1_neg_pi :
    hartleyTransform .H1 (⇑unitIndL1) (-Real.pi) = -unitIndConst := by
  simpa using hartley1_unitIndL1_sign (by norm_num : (-1 : ℝ) ^ 2 = 1)
private theorem fourier_unitIndL1_pi :
    fourierTransform (⇑unitIndL1) Real.pi = -Complex.I * unitIndConst := by
  rw [fourierTransform_eq_hartley1 (L1.integrable_coeFn unitIndL1), hartley1_unitIndL1_pi,
    hartley1_unitIndL1_neg_pi]; ring
/-- Multiplication in `L1HartleyFourier` is non-commutative. -/
theorem exists_mul_ne_comm_l1HartleyFourier : ∃ u v : L1HartleyFourier, u * v ≠ v * u := by
  refine ⟨.toL1 stdExpL1, .toL1 unitIndL1, fun heq ↦ ?_⟩
  have hval := congrArg (fun w : L1HartleyFourier ↦ hartleyTransform .H1 (⇑w.ofL1) Real.pi) heq
  simp only [L1HartleyFourier.hartley1_ofL1_mul, hartley1_stdExpL1, fourier_stdExpL1,
    hartley1_unitIndL1_pi, fourier_unitIndL1_pi] at hval
  exact mul_ne_zero (fun h : (1 + Complex.I : ℂ) = 0 ↦ by
      have := congrArg Complex.re h; norm_num at this)
    (mul_ne_zero unitIndConst_ne_zero (one_div_one_add_sq_ne_zero Real.pi))
    (by linear_combination -hval)
/-- Multiplication in `L1HartleyFourier` is non-associative. -/
theorem exists_not_mul_assoc_l1HartleyFourier :
    ∃ f g h : L1HartleyFourier, (f * g) * h ≠ f * (g * h) := by
  let v : L1HartleyFourier := .toL1 unitIndL1
  refine ⟨v, v, v, fun heq ↦ ?_⟩
  have hFvv : fourierTransform (⇑(v * v).ofL1) Real.pi = -Complex.I * unitIndConst ^ 2 := by
    rw [fourierTransform_congr_ae (L1HartleyFourier.coeFn_ofL1_mul v v),
      fourierTransform_hartleyFourierConv v.integrable_ofL1 v.integrable_ofL1,
      fourierTransform_eq_hartley1 v.integrable_ofL1 (-Real.pi), neg_neg,
      hartley1_unitIndL1_pi, hartley1_unitIndL1_neg_pi, fourier_unitIndL1_pi]; ring
  have hval := congrArg (fun w : L1HartleyFourier ↦ hartleyTransform .H1 (⇑w.ofL1) Real.pi) heq
  rw [L1HartleyFourier.hartley1_ofL1_mul, L1HartleyFourier.hartley1_ofL1_mul,
    L1HartleyFourier.hartley1_ofL1_mul, hartley1_unitIndL1_pi, fourier_unitIndL1_pi, hFvv] at hval
  have hsq : (-Complex.I : ℂ) * (-Complex.I) = -1 := by simp
  exact mul_ne_zero (fun h : (1 - Complex.I : ℂ) = 0 ↦ by
      have := congrArg Complex.re h; norm_num at this)
    (pow_ne_zero 3 unitIndConst_ne_zero) (by linear_combination unitIndConst ^ 3 * hsq - hval)
/-- Associativity `(f * g) * h = f * (g * h)` in `L1HartleyFourier` when `h` is a.e. even. -/
theorem mul_assoc_of_even_l1HartleyFourier (f g h : L1HartleyFourier)
    (heven : (fun x ↦ h.ofL1 (-x)) =ᵐ[volume] h.ofL1) : (f * g) * h = f * (g * h) :=
  L1HartleyFourier.ext_of_hartleyTransform_eq .H1 fun y ↦ by
    rw [L1HartleyFourier.hartley1_ofL1_mul, L1HartleyFourier.hartley1_ofL1_mul,
      L1HartleyFourier.hartley1_ofL1_mul,
      fourierTransform_congr_ae (L1HartleyFourier.coeFn_ofL1_mul g h) y,
      fourierTransform_hartleyFourierConv_of_even_ae g.integrable_ofL1 h.integrable_ofL1 heven y,
      mul_assoc]
private theorem false_of_tendsto_cocompact_of_mul_stdExp {T : ℝ → ℂ}
    (hT : Tendsto T (cocompact ℝ) (𝓝 0))
    (h : ∀ y : ℝ, T y * (1 / (1 + (y : ℂ) ^ 2)) = 1 / (1 + (y : ℂ) ^ 2)) : False :=
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (((hT.congr fun y ↦ mul_right_cancel₀ (one_div_one_add_sq_ne_zero y)
      ((h y).trans (one_mul _).symm))).mono_left
      (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right)))
/-- `L1HartleyFourier` admits no right multiplicative identity element. -/
theorem not_exists_right_id_l1HartleyFourier :
    ¬ ∃ e : L1HartleyFourier, ∀ f : L1HartleyFourier, f * e = f := fun ⟨e, he⟩ ↦
  false_of_tendsto_cocompact_of_mul_stdExp (tendsto_fourierTransform_cocompact (⇑e.ofL1))
    fun y ↦ by
      have hy := congrArg (fun w : L1HartleyFourier ↦ hartleyTransform .H1 (⇑w.ofL1) y)
        (he (.toL1 stdExpL1))
      simpa only [L1HartleyFourier.hartley1_ofL1_mul, hartley1_stdExpL1, mul_comm] using hy
/-- `L1HartleyFourier` admits no left multiplicative identity element. -/
theorem not_exists_left_id_l1HartleyFourier :
    ¬ ∃ e : L1HartleyFourier, ∀ f : L1HartleyFourier, e * f = f := fun ⟨e, he⟩ ↦
  false_of_tendsto_cocompact_of_mul_stdExp
    (tendsto_hartleyTransform_cocompact .H1 e.integrable_ofL1) fun y ↦ by
      have hy := congrArg (fun w : L1HartleyFourier ↦ hartleyTransform .H1 (⇑w.ofL1) y)
        (he (.toL1 stdExpL1))
      simpa only [L1HartleyFourier.hartley1_ofL1_mul, hartley1_stdExpL1,
        fourier_stdExpL1] using hy
/-- `L1HartleyFourier` has no two-sided multiplicative unit element. -/
theorem not_exists_unit_l1HartleyFourier :
    ¬ ∃ e : L1HartleyFourier, ∀ f : L1HartleyFourier, e * f = f ∧ f * e = f :=
  fun ⟨e, he⟩ ↦ not_exists_right_id_l1HartleyFourier ⟨e, fun f ↦ (he f).2⟩

/-! ### 4. The Commutative Non-Unital Banach Algebra $(L_1(\mathbb{R}), \ast_H)$ -/

/-- Banach space $L^1(\mathbb{R}, \mathbb{C})$ with Hartley convolution multiplication. -/
@[ext] structure L1Hartley where
  /-- Wrap an $L^1(\mathbb{R}, \mathbb{C})$ class in `L1Hartley`. -/
  toL1 ::
  /-- Underlying $L^1(\mathbb{R}, \mathbb{C})$ equivalence class. -/
  ofL1 : ℝ →₁[volume] ℂ

namespace L1Hartley
@[simp] theorem ofL1_toL1 (f : ℝ →₁[volume] ℂ) : (toL1 f).ofL1 = f := by rfl
/-- Equivalence between `L1Hartley` and `ℝ →₁[volume] ℂ`. -/
def equiv : L1Hartley ≃ (ℝ →₁[volume] ℂ) := ⟨ofL1, toL1, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup L1Hartley := equiv.addCommGroup
/-- Additive equivalence between `L1Hartley` and `ℝ →₁[volume] ℂ`. -/
def addEquiv : L1Hartley ≃+ (ℝ →₁[volume] ℂ) := { equiv with map_add' _ _ := rfl }
instance instModule : Module ℂ L1Hartley := addEquiv.module ℂ
/-- Complex linear equivalence between `L1Hartley` and `ℝ →₁[volume] ℂ`. -/
def linearEquiv : L1Hartley ≃ₗ[ℂ] (ℝ →₁[volume] ℂ) := { addEquiv with map_smul' _ _ := rfl }
@[simp, grind =] theorem ofL1_zero : (0 : L1Hartley).ofL1 = 0 := by rfl
@[simp, grind =] theorem ofL1_add (u v : L1Hartley) : (u + v).ofL1 = u.ofL1 + v.ofL1 := by rfl
@[simp, grind =] theorem ofL1_smul (c : ℂ) (u : L1Hartley) : (c • u).ofL1 = c • u.ofL1 := by rfl
instance instNormedAddCommGroup : NormedAddCommGroup L1Hartley :=
  NormedAddCommGroup.induced _ _ (linearEquiv : L1Hartley ≃ₗ[ℂ] _) linearEquiv.injective
instance instNormedSpace : NormedSpace ℂ L1Hartley :=
  NormedSpace.induced ℂ _ _ (linearEquiv : L1Hartley ≃ₗ[ℂ] _)
@[simp, grind =] theorem norm_ofL1 (u : L1Hartley) : ‖u.ofL1‖ = ‖u‖ := by rfl
/-- Linear isometric equivalence between `L1Hartley` and `ℝ →₁[volume] ℂ`. -/
def linearIsometryEquiv : L1Hartley ≃ₗᵢ[ℂ] (ℝ →₁[volume] ℂ) :=
  { linearEquiv with norm_map' := norm_ofL1 }
@[simp, grind =] theorem linearIsometryEquiv_apply (u : L1Hartley) :
    linearIsometryEquiv u = u.ofL1 := by rfl
instance instCompleteSpace : CompleteSpace L1Hartley :=
  linearIsometryEquiv.toIsometryEquiv.completeSpace_iff.2 inferInstance
theorem integrable_ofL1 (u : L1Hartley) : Integrable (⇑u.ofL1) volume :=
  L1.integrable_coeFn u.ofL1
instance instMul : Mul L1Hartley :=
  ⟨fun u v ↦ toL1 ((integrable_hartleyConv u.integrable_ofL1 v.integrable_ofL1).toL1 _)⟩
theorem mul_def (u v : L1Hartley) :
    u * v = toL1 ((integrable_hartleyConv u.integrable_ofL1 v.integrable_ofL1).toL1 _) := by rfl
theorem coeFn_ofL1_mul (u v : L1Hartley) :
    ⇑(u * v).ofL1 =ᵐ[volume] hartleyConv (⇑u.ofL1) (⇑v.ofL1) :=
  (integrable_hartleyConv u.integrable_ofL1 v.integrable_ofL1).coeFn_toL1
theorem hartleyTransform_ofL1_mul (k : HartleyKind) (u v : L1Hartley) (y : ℝ) :
    hartleyTransform k (⇑(u * v).ofL1) y =
      hartleyTransform k (⇑u.ofL1) y * hartleyTransform k (⇑v.ofL1) y :=
  (hartleyTransform_congr_ae k (coeFn_ofL1_mul u v) y).trans
    (hartleyTransform_hartleyConv k u.integrable_ofL1 v.integrable_ofL1 y)
theorem ext_of_hartleyTransform_eq (k : HartleyKind) {u v : L1Hartley}
    (h : ∀ y : ℝ, hartleyTransform k (⇑u.ofL1) y = hartleyTransform k (⇑v.ofL1) y) : u = v :=
  L1Hartley.ext (lp_eq_of_ht_eq k h)
theorem norm_mul_le_sqrt_two_div_pi (u v : L1Hartley) :
    ‖u * v‖ ≤ √(2 / Real.pi) * ‖u‖ * ‖v‖ := by
  rw [← norm_ofL1, ← norm_ofL1 u, ← norm_ofL1 v, L1.norm_eq_integral_norm,
    L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    integral_congr_ae ((coeFn_ofL1_mul u v).mono fun _ hx ↦ congrArg norm hx)]
  exact integral_norm_hartleyConv_le u.integrable_ofL1 v.integrable_ofL1
theorem norm_mul_le (u v : L1Hartley) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_mul_le_sqrt_two_div_pi u v).trans ((mul_assoc _ _ _).trans_le
    (mul_le_of_le_one_left (mul_nonneg (norm_nonneg u) (norm_nonneg v)) sqrt_two_div_pi_le_one))
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing L1Hartley :=
  let e {u v} := ext_of_hartleyTransform_eq .H1 (u := u) (v := v)
  { instNormedAddCommGroup with
    mul := (· * ·)
    norm_mul_le := norm_mul_le
    left_distrib _ _ _ := e fun _ ↦ by
      simp only [hartleyTransform_ofL1_mul, ofL1_add, ht_add, mul_add]
    right_distrib _ _ _ := e fun _ ↦ by
      simp only [hartleyTransform_ofL1_mul, ofL1_add, ht_add, add_mul]
    zero_mul _ := e fun _ ↦ by simp only [hartleyTransform_ofL1_mul, ofL1_zero, ht_zero, zero_mul]
    mul_zero _ := e fun _ ↦ by simp only [hartleyTransform_ofL1_mul, ofL1_zero, ht_zero, mul_zero]
    mul_assoc _ _ _ := e fun _ ↦ by simp only [hartleyTransform_ofL1_mul, mul_assoc]
    mul_comm _ _ := e fun _ ↦ by simp only [hartleyTransform_ofL1_mul, mul_comm] }
instance instIsScalarTower : IsScalarTower ℂ L1Hartley L1Hartley :=
  ⟨fun _ _ _ ↦ ext_of_hartleyTransform_eq .H1 fun _ ↦ by
    simp only [smul_eq_mul, hartleyTransform_ofL1_mul, ofL1_smul, ht_smul, mul_assoc]⟩
instance instSMulCommClass : SMulCommClass ℂ L1Hartley L1Hartley :=
  ⟨fun _ _ _ ↦ ext_of_hartleyTransform_eq .H1 fun _ ↦ by
    simp only [smul_eq_mul, hartleyTransform_ofL1_mul, ofL1_smul, ht_smul, mul_left_comm]⟩
end L1Hartley
/-- `L1Hartley` admits no multiplicative identity element. -/
theorem not_exists_unit_l1Hartley : ¬ ∃ e : L1Hartley, ∀ f : L1Hartley, e * f = f := fun ⟨e, he⟩ ↦
  false_of_tendsto_cocompact_of_mul_stdExp
    (tendsto_hartleyTransform_cocompact .H1 e.integrable_ofL1) fun y ↦ by
      have hy := congrArg (fun w : L1Hartley ↦ hartleyTransform .H1 (⇑w.ofL1) y)
        (he (.toL1 stdExpL1))
      simpa only [L1Hartley.hartleyTransform_ofL1_mul, hartley1_stdExpL1] using hy

/-! ### 5. Holomorphic Transforms on the Horizontal Strip and Titchmarsh-Type Theorems -/

/-- The horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im}\,z| < 1\}$. -/
def stripOne : Set ℂ := {z : ℂ | |z.im| < 1}
theorem stripOne_def : stripOne = {z : ℂ | |z.im| < 1} := by rfl
@[simp, grind =] theorem mem_stripOne (z : ℂ) : z ∈ stripOne ↔ |z.im| < 1 := by rfl
theorem isOpen_stripOne : IsOpen stripOne :=
  isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im)
theorem convex_stripOne : Convex ℝ stripOne :=
  (show stripOne = Complex.imLm ⁻¹' Ioo (-1 : ℝ) 1 by ext z; simp [mem_stripOne, abs_lt]) ▸
    (convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm
theorem isPreconnected_stripOne : IsPreconnected stripOne := convex_stripOne.isPreconnected
theorem ofReal_mem_stripOne (y : ℝ) : (y : ℂ) ∈ stripOne := by simp [mem_stripOne]
/-- Complexified $(2\pi)^{-1/2}$-normalized Fourier transform on $\mathbb{C}$. -/
def complexFourierTransform (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (1 / √(2 * Real.pi)) * ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x
theorem complexFourierTransform_def (f : ℝ → ℂ) : complexFourierTransform f = fun z : ℂ ↦
    (1 / √(2 * Real.pi)) * ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x := by rfl
@[simp, grind =] theorem complexFourierTransform_apply (f : ℝ → ℂ) (z : ℂ) :
    complexFourierTransform f z =
      (1 / √(2 * Real.pi)) * ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x := by rfl
theorem complexFourierTransform_ofReal (f : ℝ → ℂ) (y : ℝ) :
    complexFourierTransform f (y : ℂ) = fourierTransform f y := by
  rw [complexFourierTransform_apply, fourierTransform_apply]
/-- Complexified $(2\pi)^{-1/2}$-normalized first Hartley transform on $\mathbb{C}$. -/
def complexHartley1Transform (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (1 / √(2 * Real.pi)) * ∫ x : ℝ, (((1 + Complex.I) / 2) *
    Complex.exp (-Complex.I * (x : ℂ) * z) +
    ((1 - Complex.I) / 2) * Complex.exp (Complex.I * (x : ℂ) * z)) * f x
theorem complexHartley1Transform_def (f : ℝ → ℂ) : complexHartley1Transform f = fun z : ℂ ↦
    (1 / √(2 * Real.pi)) * ∫ x : ℝ, (((1 + Complex.I) / 2) *
      Complex.exp (-Complex.I * (x : ℂ) * z) +
      ((1 - Complex.I) / 2) * Complex.exp (Complex.I * (x : ℂ) * z)) * f x := by rfl
@[simp, grind =] theorem complexHartley1Transform_apply (f : ℝ → ℂ) (z : ℂ) :
    complexHartley1Transform f z = (1 / √(2 * Real.pi)) * ∫ x : ℝ,
      (((1 + Complex.I) / 2) * Complex.exp (-Complex.I * (x : ℂ) * z) +
        ((1 - Complex.I) / 2) * Complex.exp (Complex.I * (x : ℂ) * z)) * f x := by rfl
theorem complexHartley1Transform_ofReal (f : ℝ → ℂ) (y : ℝ) :
    complexHartley1Transform f (y : ℂ) = hartleyTransform .H1 f y := by
  rw [complexHartley1Transform_apply, hartleyTransform_apply, HartleyKind.sign_H1]
  refine congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_)); dsimp only
  have hcas := cas_mul_eq_exp_of_sq_eq_one (one_pow 2) (x * y)
  simp only [Complex.ofReal_one, one_mul] at hcas
  rw [show -Complex.I * (x : ℂ) * (y : ℂ) = -Complex.I * ((x * y : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * (x : ℂ) * (y : ℂ) = Complex.I * ((x * y : ℝ) : ℂ) by push_cast; ring,
    hcas, show 1 * x * y = x * y by ring, mul_comm]
private theorem norm_exp_neg_I_mul_ofReal_mul (x : ℝ) (z : ℂ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) * z)‖ = Real.exp (x * z.im) :=
  Complex.norm_exp _ ▸ congrArg Real.exp (by simp [Complex.mul_re, Complex.mul_im])
private theorem integrable_norm_mul_exp_of_memExpWeightedL1 {f : ℝ → ℂ}
    (hf : MemExpWeightedL1 f) : Integrable (fun x : ℝ ↦ ‖f x‖ * Real.exp |x|) volume :=
  ((memExpWeightedL1_iff f).mp hf).norm.congr (.of_forall fun x ↦ by
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
private theorem integrable_exp_neg_I_mul_of_mem_stripOne {f : ℝ → ℂ} (hf : MemExpWeightedL1 f)
    {z : ℂ} (hz : z ∈ stripOne) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) * f x) volume := by
  refine (integrable_norm_mul_exp_of_memExpWeightedL1 hf).mono'
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * z)).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_exp_neg_I_mul_ofReal_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((abs_mul x z.im).le.trans ((mul_le_mul_of_nonneg_left ((mem_stripOne z).mp hz).le
      (abs_nonneg x)).trans_eq (mul_one _))))) (norm_nonneg _)
/-- Complex differentiability of `complexFourierTransform f` on `stripOne`. -/
theorem differentiableOn_complexFourierTransform {f : ℝ → ℂ} (hf : MemExpWeightedL1 f) :
    DifferentiableOn ℂ (complexFourierTransform f) stripOne := by
  intro z₀ hz₀; let δ : ℝ := (1 - |z₀.im|) / 2
  have hδ : 0 < δ := by have := (mem_stripOne z₀).mp hz₀; dsimp only [δ]; linarith
  let F' : ℂ → ℝ → ℂ :=
    fun z x ↦ (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ) * z) * f x
  have hderiv : HasDerivAt (fun z ↦ ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x)
      (∫ x : ℝ, F' z₀ x) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ δ)
      (Metric.ball_mem_nhds z₀ hδ) (.of_forall fun z ↦ (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * z)).aestronglyMeasurable.mul
          hf.integrable.aestronglyMeasurable)
      (integrable_exp_neg_I_mul_of_mem_stripOne hf hz₀)
      ((by fun_prop : Continuous fun x : ℝ ↦ (-Complex.I * (x : ℂ)) *
        Complex.exp (-Complex.I * (x : ℂ) * z₀)).aestronglyMeasurable.mul
          hf.integrable.aestronglyMeasurable) ?_
      ((integrable_norm_mul_exp_of_memExpWeightedL1 hf).const_mul (1 / δ)) ?_).2
    · refine .of_forall fun x z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_im : |z.im| ≤ 1 - δ := by
        have hd := (Complex.abs_im_le_norm (z - z₀)).trans_lt hz
        have ht : |z.im| ≤ |(z - z₀).im| + |z₀.im| := by simpa using abs_add_le (z - z₀).im z₀.im
        dsimp only [δ] at hd ⊢; linarith
      have hx_le : |x| ≤ (1 / δ) * Real.exp (δ * |x|) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hδ]
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (δ * |x|))
      dsimp only [F']; rw [norm_mul, norm_mul, norm_mul (-Complex.I), norm_neg, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_ofReal_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hx_le (Real.exp_le_exp.mpr
        ((le_abs_self _).trans ((abs_mul x z.im).le.trans (mul_le_mul_of_nonneg_left hz_im
          (abs_nonneg x))))) (Real.exp_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_
      rw [show ((1 / δ) * Real.exp (δ * |x|)) * Real.exp (|x| * (1 - δ)) * ‖f x‖ =
        (1 / δ) * (‖f x‖ * (Real.exp (δ * |x|) * Real.exp (|x| * (1 - δ)))) by ring,
        ← Real.exp_add, show δ * |x| + |x| * (1 - δ) = |x| by ring]
    · exact .of_forall fun x z _ ↦ (((Complex.hasDerivAt_exp _).comp z
        (((hasDerivAt_id' z).const_mul (-Complex.I * (x : ℂ))).congr_deriv (mul_one _))).mul_const
          (f x)).congr_deriv (by dsimp only [F']; ring)
  rw [complexFourierTransform_def]
  exact (hderiv.const_mul (1 / √(2 * Real.pi) : ℂ)).differentiableAt.differentiableWithinAt
/-- Analyticity of `complexFourierTransform f` on `stripOne`. -/
theorem analyticOnNhd_complexFourierTransform {f : ℝ → ℂ} (hf : MemExpWeightedL1 f) :
    AnalyticOnNhd ℂ (complexFourierTransform f) stripOne :=
  (differentiableOn_complexFourierTransform hf).analyticOnNhd isOpen_stripOne
/-- Complex differentiability of `complexHartley1Transform f` on `stripOne`. -/
theorem differentiableOn_complexHartley1Transform {f : ℝ → ℂ} (hf : MemExpWeightedL1 f) :
    DifferentiableOn ℂ (complexHartley1Transform f) stripOne := by
  have hd := differentiableOn_complexFourierTransform hf
  have hneg : DifferentiableOn ℂ (fun z ↦ complexFourierTransform f (-z)) stripOne :=
    hd.comp differentiable_neg.differentiableOn fun z hz ↦
      (mem_stripOne (-z)).mpr (by simpa using (mem_stripOne z).mp hz)
  refine (DifferentiableOn.congr (f := fun z ↦
    ((1 + Complex.I) / 2) * complexFourierTransform f z +
      ((1 - Complex.I) / 2) * complexFourierTransform f (-z))
    (fun z hz ↦ ((hd z hz).const_mul _).add ((hneg z hz).const_mul _)) fun z hz ↦ ?_)
  have hnz : -z ∈ stripOne := (mem_stripOne (-z)).mpr (by simpa using (mem_stripOne z).mp hz)
  have hi1 := (integrable_exp_neg_I_mul_of_mem_stripOne hf hz).const_mul ((1 + Complex.I) / 2)
  have hi2 := (integrable_exp_neg_I_mul_of_mem_stripOne hf hnz).const_mul ((1 - Complex.I) / 2)
  rw [complexHartley1Transform_apply, complexFourierTransform_apply,
    complexFourierTransform_apply, show (∫ x : ℝ,
      (((1 + Complex.I) / 2) * Complex.exp (-Complex.I * (x : ℂ) * z) +
        ((1 - Complex.I) / 2) * Complex.exp (Complex.I * (x : ℂ) * z)) * f x) =
      ((1 + Complex.I) / 2) * (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x) +
        ((1 - Complex.I) / 2) * ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (-z)) * f x by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show -Complex.I * (x : ℂ) * (-z) = Complex.I * (x : ℂ) * z by ring]
        ring)]
  ring
/-- Analyticity of `complexHartley1Transform f` on `stripOne`. -/
theorem analyticOnNhd_complexHartley1Transform {f : ℝ → ℂ} (hf : MemExpWeightedL1 f) :
    AnalyticOnNhd ℂ (complexHartley1Transform f) stripOne :=
  (differentiableOn_complexHartley1Transform hf).analyticOnNhd isOpen_stripOne
private theorem eq_zero_or_eq_zero_of_analyticOnNhd_stripOne {Φ Ψ : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ stripOne) (hΨ : AnalyticOnNhd ℂ Ψ stripOne)
    (hprod : ∀ y : ℝ, Φ (y : ℂ) * Ψ (y : ℂ) = 0) :
    (∀ y : ℝ, Φ (y : ℂ) = 0) ∨ (∀ y : ℝ, Ψ (y : ℂ) = 0) := by
  rw [or_iff_not_imp_right]; intro hΨ_ne; push Not at hΨ_ne; obtain ⟨y₀, hy₀⟩ := hΨ_ne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((((hΨ _ (ofReal_mem_stripOne y₀)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt).eventually_ne hy₀)
  let γ : ℝ → ℂ := fun t ↦ ((y₀ + t : ℝ) : ℂ)
  have hγ0 : Tendsto γ (𝓝 0) (𝓝 (y₀ : ℂ)) := by
    simpa only [γ, add_zero] using ((by fun_prop : Continuous γ).continuousAt (x := 0)).tendsto
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝[≠] (y₀ : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨hγ0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by simp [γ, ht.ne']⟩
  have hΦ_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, Φ (γ t) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact (mul_eq_zero.mp (hprod (y₀ + t))).resolve_right
      (hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht.1]; exact ht.2))
  exact fun y ↦ hΦ.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_stripOne
    (ofReal_mem_stripOne y₀) (fun h ↦ hΦ_ev.frequently (hγ.eventually h)) (ofReal_mem_stripOne y)
/-- Titchmarsh-type a.e. zero-divisor theorem for `hartleyFourierConv`. -/
theorem titchmarsh_hartleyFourierConv_ae {f g : ℝ → ℂ} (hf : MemExpWeightedL1 f)
    (hg : MemExpWeightedL1 g) :
    hartleyFourierConv f g =ᵐ[volume] 0 ↔ f =ᵐ[volume] 0 ∨ g =ᵐ[volume] 0 :=
  ⟨fun hconv ↦ (eq_zero_or_eq_zero_of_analyticOnNhd_stripOne
    (analyticOnNhd_complexHartley1Transform hf) (analyticOnNhd_complexFourierTransform hg)
    fun y ↦ by rw [complexHartley1Transform_ofReal, complexFourierTransform_ofReal,
      ← hartley1_hartleyFourierConv hf.integrable hg.integrable y,
      hartleyTransform_congr_ae .H1 hconv y, hartleyTransform_zero]).imp
    (fun hH ↦ ae_eq_zero_of_hartleyTransform_eq_zero .H1 hf.integrable fun y ↦
      (complexHartley1Transform_ofReal f y).symm.trans (hH y))
    (fun hF ↦ ae_eq_zero_of_fourierTransform_eq_zero hg.integrable fun y ↦
      (complexFourierTransform_ofReal g y).symm.trans (hF y)),
    by rintro (hf0 | hg0) <;> refine .of_forall fun x ↦ ?_
       · exact (hartleyFourierConv_congr_ae hf0 .rfl x).trans (hartleyFourierConv_zero_left g x)
       · exact (hartleyFourierConv_congr_ae .rfl hg0 x).trans (hartleyFourierConv_zero_right f x)⟩
/-- Titchmarsh-type theorem for continuous functions under `hartleyFourierConv`. -/
theorem titchmarsh_hartleyFourierConv {f g : ℝ → ℂ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf : MemExpWeightedL1 f) (hg : MemExpWeightedL1 g) :
    hartleyFourierConv f g =ᵐ[volume] 0 ↔ f = 0 ∨ g = 0 := by
  rw [titchmarsh_hartleyFourierConv_ae hf hg,
    hf_cont.ae_eq_iff_eq volume continuous_zero, hg_cont.ae_eq_iff_eq volume continuous_zero]
theorem titchmarsh_hartleyFourierConv_eq_zero_iff {f g : ℝ → ℂ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf : MemExpWeightedL1 f) (hg : MemExpWeightedL1 g) :
    hartleyFourierConv f g = 0 ↔ f = 0 ∨ g = 0 :=
  ⟨fun h ↦ (titchmarsh_hartleyFourierConv hf_cont hg_cont hf hg).mp (.of_eq h), by
    rintro (rfl | rfl) <;> ext x
    · exact hartleyFourierConv_zero_left _ x
    · exact hartleyFourierConv_zero_right _ x⟩
/-- Titchmarsh-type a.e. zero-divisor theorem for `hartleyConv`. -/
theorem titchmarsh_hartleyConv_ae {f g : ℝ → ℂ} (hf : MemExpWeightedL1 f)
    (hg : MemExpWeightedL1 g) :
    hartleyConv f g =ᵐ[volume] 0 ↔ f =ᵐ[volume] 0 ∨ g =ᵐ[volume] 0 :=
  ⟨fun hconv ↦ (eq_zero_or_eq_zero_of_analyticOnNhd_stripOne
    (analyticOnNhd_complexHartley1Transform hf) (analyticOnNhd_complexHartley1Transform hg)
    fun y ↦ by rw [complexHartley1Transform_ofReal, complexHartley1Transform_ofReal,
      ← hartleyTransform_hartleyConv .H1 hf.integrable hg.integrable y,
      hartleyTransform_congr_ae .H1 hconv y, hartleyTransform_zero]).imp
    (fun h1 ↦ ae_eq_zero_of_hartleyTransform_eq_zero .H1 hf.integrable fun y ↦
      (complexHartley1Transform_ofReal f y).symm.trans (h1 y))
    (fun h2 ↦ ae_eq_zero_of_hartleyTransform_eq_zero .H1 hg.integrable fun y ↦
      (complexHartley1Transform_ofReal g y).symm.trans (h2 y)),
    by rintro (hf0 | hg0) <;> refine .of_forall fun x ↦ ?_
       · exact (hartleyConv_congr_ae hf0 .rfl x).trans (hartleyConv_zero_left g x)
       · exact (hartleyConv_congr_ae .rfl hg0 x).trans (hartleyConv_zero_right f x)⟩
/-- Titchmarsh-type theorem for continuous functions under `hartleyConv`. -/
theorem titchmarsh_hartleyConv {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : MemExpWeightedL1 f) (hg : MemExpWeightedL1 g) :
    hartleyConv f g =ᵐ[volume] 0 ↔ f = 0 ∨ g = 0 := by
  rw [titchmarsh_hartleyConv_ae hf hg,
    hf_cont.ae_eq_iff_eq volume continuous_zero, hg_cont.ae_eq_iff_eq volume continuous_zero]
theorem memExpWeightedL1_exp_neg_mul_abs {a : ℝ} (ha : 1 < a) :
    MemExpWeightedL1 (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) :=
  (memExpWeightedL1_iff _).mpr ((integrable_exp_neg_mul_abs (sub_pos.mpr ha)).congr
    (.of_forall fun x ↦ by
      dsimp only; rw [← Complex.ofReal_mul, ← Real.exp_add]
      exact congrArg (fun t : ℝ ↦ (Real.exp t : ℂ)) (by ring)))
/-- Non-vacuity witness: for $a, b > 1$, $e^{-a|x|}$ and $e^{-b|x|}$ have nonzero convolution. -/
theorem hartleyFourierConv_exp_neg_mul_abs_ne_zero {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    hartleyFourierConv (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ))
      (fun x : ℝ ↦ (Real.exp (-(b * |x|)) : ℂ)) ≠ 0 := by
  have hca : Continuous fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ) := by fun_prop
  have hcb : Continuous fun x : ℝ ↦ (Real.exp (-(b * |x|)) : ℂ) := by fun_prop
  rw [ne_eq, titchmarsh_hartleyFourierConv_eq_zero_iff hca hcb
    (memExpWeightedL1_exp_neg_mul_abs ha) (memExpWeightedL1_exp_neg_mul_abs hb)]
  rintro (h0 | h0) <;> exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using (congrFun h0 0).symm)

end Papers.arxiv_2306_12378
