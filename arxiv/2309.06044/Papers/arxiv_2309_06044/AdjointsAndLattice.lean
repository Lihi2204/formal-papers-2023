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

public import Papers.arxiv_2309_06044.ShiftOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scarf II $L^2(\mathbb{R})$ Adjoints, Bilinear Transpose, and Lattice $\mathcal{PT}$-Symmetry

Formalization of $L^2(\mathbb{R})$ mapping and formal adjoint properties of the real and complex
Scarf II shift operators on smooth $H^1(\mathbb{R})$ functions, the unconjugated complex bilinear
pairing transpose, and the real/imaginary decomposition and
$\mathcal{PT}$-symmetry characterization of the $(\alpha + 2ki, \beta + 2m)$ lattice potentials
(`\label{vgim2}`, lines 471–478) in Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Bilinear pairing, $L^2(\mathbb{R})$ mapping & formal adjoints**: `complexBilinearPairing`,
  `memLp_realShiftPlus`, `memLp_realShiftMinus`, `memLp_complexShiftPlus`,
  `memLp_complexShiftMinus`, `memLp_complexShiftMinusConj`,
  `integrable_star_realShiftPlus_mul`, `integrable_star_mul_realShiftMinus`,
  `integrable_star_complexShiftPlus_mul`, `integrable_star_mul_complexShiftMinusConj`,
  `integrable_star_mul_complexShiftMinus`, `integrable_complexShiftPlus_mul`,
  `integrable_mul_complexShiftMinus`, `integral_star_realShiftPlus_mul`,
  `integral_star_complexShiftPlus_mul`, `complexBilinearPairing_complexShiftPlus_left`,
  `complexShiftPlus_zero_zero`, `complexShiftMinus_zero_zero`,
  `complexShiftPlus_adjoint_eq_complexShiftMinus_iff`.
* **Lattice potential & $\mathcal{PT}$-symmetry (Erratum 8)**: `IsPTSymmetric`,
  `scarfPotentialLatticePrinted`, `scarfPotential_lattice_ne_printed`, `scarfPotential_lattice_eq`,
  `scarfPotential_lattice_re`, `scarfPotential_lattice_im`,
  `scarfPotential_lattice_im_zero_counterexample`, `scarfPotential_lattice_im_eq_zero_iff`,
  `not_isPTSymmetric_of_prod_zero_counterexample`, `isPTSymmetric_scarfPotential_lattice_iff`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, line 98, lines 244–248,
  and `\label{prod1}` (line 311): formal $L^2(\mathbb{R})$ adjoints of $A_{\alpha,\beta}^\pm$ and
  $C_{\alpha,\beta}^\pm$ and transpose under the complex bilinear pairing
  (`integral_star_realShiftPlus_mul`, `integral_star_complexShiftPlus_mul`,
  `complexBilinearPairing_complexShiftPlus_left`,
  `complexShiftPlus_adjoint_eq_complexShiftMinus_iff`).
- `\label{hg}`, lines 471–478: lattice potential real and imaginary
  parts, reality condition, and $\mathcal{PT}$-symmetry (`scarfPotential_lattice_eq`,
  `scarfPotential_lattice_im_eq_zero_iff`, `isPTSymmetric_scarfPotential_lattice_iff`).

## Formalization Notes

1. **Erratum 8a (Eq. `\label{vgim2}`, lines 471–475)**: the real-part numerator of
   $V_{\alpha+2ki,\beta+2m}$ has $-(\beta + 2m)^2$, not $+(\beta + 2m)^2$
   (`scarfPotential_lattice_ne_printed`, `scarfPotential_lattice_eq`).
2. **Erratum 8b (line 476)**: the claim that $V_{\alpha+2ki,\beta+2m}$ is real only if $k = 0$
   misses the branch $\alpha = 0 \wedge \beta + 2m = 0$
   (`scarfPotential_lattice_im_zero_counterexample`, `scarfPotential_lattice_im_eq_zero_iff`).
3. **Erratum 8c (lines 476–478)**: $2\alpha(\beta + 2m) = 0$ does not guarantee
   $\mathcal{PT}$-symmetry when $\alpha \neq 0$, $k \neq 0$, $\beta + 2m = 0$; sharp iff is
   $\alpha = 0 \vee (k = 0 \wedge \beta + 2m = 0)$
   (`not_isPTSymmetric_of_prod_zero_counterexample`, `isPTSymmetric_scarfPotential_lattice_iff`).
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2309_06044

/-! ### 1. Formal $L^2(\mathbb{R})$ Adjoints & Complex Bilinear Transpose -/

/-- Unconjugated complex bilinear pairing
$\langle f, g \rangle = \int_{\mathbb{R}} f(x) g(x)\,dx$. -/
noncomputable def complexBilinearPairing (f g : ℝ → ℂ) : ℂ := ∫ x : ℝ, f x * g x

/-- Definitional formula for `complexBilinearPairing`. -/
theorem complexBilinearPairing_def (f g : ℝ → ℂ) :
    complexBilinearPairing f g = ∫ x : ℝ, f x * g x := by rfl

private lemma norm_inv_cosh_le_one (y : ℝ) : ‖((Real.cosh y : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos y).le]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh y)

private lemma abs_tanh_le_one (y : ℝ) : |Real.tanh y| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y)]
  refine div_le_one_of_le₀ ?_ (Real.cosh_pos y).le
  simpa only [abs_of_pos (Real.cosh_pos y)] using
    sq_le_sq.mp (show Real.sinh y ^ 2 ≤ Real.cosh y ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq y])

private lemma memLp_shiftWeight_mul (a b : ℂ) (γ : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun x : ℝ ↦ (a / (Real.cosh (γ * x) : ℂ) + b * (Real.tanh (γ * x) : ℂ)) * g x)
      2 volume :=
  hg.of_le_mul (c := ‖a‖ + ‖b‖)
    ((contDiff_shiftWeight a b γ).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg (g x))
      · rw [div_eq_mul_inv, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg a) (norm_inv_cosh_le_one (γ * x))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg b) (abs_tanh_le_one (γ * x)))

/-- `realShiftPlus` maps smooth $H^1(\mathbb{R})$ functions into $L^2(\mathbb{R})$. -/
theorem memLp_realShiftPlus (α β : ℂ) {f : SmoothFun} (hf : MemLp f.val 2 volume)
    (hdf : MemLp (deriv f.val) 2 volume) : MemLp (realShiftPlus α β f).val 2 volume := by
  rw [realShiftPlus_def]
  exact hdf.neg.add (memLp_shiftWeight_mul α (β - 1) 2 hf)

/-- `realShiftMinus` maps smooth $H^1(\mathbb{R})$ functions into $L^2(\mathbb{R})$. -/
theorem memLp_realShiftMinus (α β : ℂ) {f : SmoothFun} (hf : MemLp f.val 2 volume)
    (hdf : MemLp (deriv f.val) 2 volume) : MemLp (realShiftMinus α β f).val 2 volume := by
  rw [realShiftMinus_def]
  exact hdf.add (memLp_shiftWeight_mul α (β - 1) 2 hf)

/-- `complexShiftPlus` maps smooth $H^1(\mathbb{R})$ functions into $L^2(\mathbb{R})$. -/
theorem memLp_complexShiftPlus (α β : ℂ) {f : SmoothFun} (hf : MemLp f.val 2 volume)
    (hdf : MemLp (deriv f.val) 2 volume) : MemLp (complexShiftPlus α β f).val 2 volume := by
  rw [show (complexShiftPlus α β f).val = (-deriv f.val) + fun x ↦
    (Complex.I * β / Real.cosh (2 * x) + (-(Complex.I * (α - Complex.I))) * Real.tanh (2 * x)) *
      f.val x by ext x; rw [val_complexShiftPlus_apply, Pi.add_apply, Pi.neg_apply]; ring]
  exact hdf.neg.add (memLp_shiftWeight_mul (Complex.I * β) (-(Complex.I * (α - Complex.I))) 2 hf)

/-- `complexShiftMinus` maps smooth $H^1(\mathbb{R})$ functions into $L^2(\mathbb{R})$. -/
theorem memLp_complexShiftMinus (α β : ℂ) {f : SmoothFun} (hf : MemLp f.val 2 volume)
    (hdf : MemLp (deriv f.val) 2 volume) : MemLp (complexShiftMinus α β f).val 2 volume := by
  rw [show (complexShiftMinus α β f).val = deriv f.val + fun x ↦
    (Complex.I * β / Real.cosh (2 * x) + (-(Complex.I * (α - Complex.I))) * Real.tanh (2 * x)) *
      f.val x by ext x; rw [val_complexShiftMinus_apply, Pi.add_apply]; ring]
  exact hdf.add (memLp_shiftWeight_mul (Complex.I * β) (-(Complex.I * (α - Complex.I))) 2 hf)

/-- `complexShiftMinusConj` maps smooth $H^1(\mathbb{R})$ functions into $L^2(\mathbb{R})$. -/
theorem memLp_complexShiftMinusConj (α β : ℂ) {f : SmoothFun} (hf : MemLp f.val 2 volume)
    (hdf : MemLp (deriv f.val) 2 volume) : MemLp (complexShiftMinusConj α β f).val 2 volume := by
  rw [complexShiftMinusConj_def]
  exact hdf.add
    (memLp_shiftWeight_mul (star (Complex.I * β)) (star (-Complex.I * (α - Complex.I))) 2 hf)

/-- Integrability of $\overline{(A_{\alpha,\beta}^+ f)(x)} g(x)$ on $\mathbb{R}$. -/
theorem integrable_star_realShiftPlus_mul (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume) (hg : MemLp g.val 2 volume) :
    Integrable (fun x : ℝ ↦ star ((realShiftPlus α β f).val x) * g.val x) volume :=
  (memLp_realShiftPlus α β hf hdf).star.integrable_mul hg

/-- Integrability of $\overline{f(x)} (A_{\alpha,\beta}^- g)(x)$ on $\mathbb{R}$. -/
theorem integrable_star_mul_realShiftMinus (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    Integrable (fun x : ℝ ↦ star (f.val x) * (realShiftMinus α β g).val x) volume :=
  hf.star.integrable_mul (memLp_realShiftMinus α β hg hdg)

/-- Integrability of $\overline{(C_{\alpha,\beta}^+ f)(x)} g(x)$ on $\mathbb{R}$. -/
theorem integrable_star_complexShiftPlus_mul (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume) (hg : MemLp g.val 2 volume) :
    Integrable (fun x : ℝ ↦ star ((complexShiftPlus α β f).val x) * g.val x) volume :=
  (memLp_complexShiftPlus α β hf hdf).star.integrable_mul hg

/-- Integrability of $\overline{f(x)} ((C_{\alpha,\beta}^-)^* g)(x)$ on $\mathbb{R}$. -/
theorem integrable_star_mul_complexShiftMinusConj (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    Integrable (fun x : ℝ ↦ star (f.val x) * (complexShiftMinusConj α β g).val x) volume :=
  hf.star.integrable_mul (memLp_complexShiftMinusConj α β hg hdg)

/-- Integrability of $\overline{f(x)} (C_{\alpha,\beta}^- g)(x)$ on $\mathbb{R}$. -/
theorem integrable_star_mul_complexShiftMinus (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    Integrable (fun x : ℝ ↦ star (f.val x) * (complexShiftMinus α β g).val x) volume :=
  hf.star.integrable_mul (memLp_complexShiftMinus α β hg hdg)

/-- Integrability of $(C_{\alpha,\beta}^+ f)(x) g(x)$ on $\mathbb{R}$. -/
theorem integrable_complexShiftPlus_mul (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume) (hg : MemLp g.val 2 volume) :
    Integrable (fun x : ℝ ↦ (complexShiftPlus α β f).val x * g.val x) volume :=
  (memLp_complexShiftPlus α β hf hdf).integrable_mul hg

/-- Integrability of $f(x) (C_{\alpha,\beta}^- g)(x)$ on $\mathbb{R}$. -/
theorem integrable_mul_complexShiftMinus (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    Integrable (fun x : ℝ ↦ f.val x * (complexShiftMinus α β g).val x) volume :=
  hf.integrable_mul (memLp_complexShiftMinus α β hg hdg)

private lemma integral_shiftWeight_transpose (a b : ℂ) {u v : SmoothFun}
    (hu : MemLp u.val 2 volume) (hdu : MemLp (deriv u.val) 2 volume)
    (hv : MemLp v.val 2 volume) (hdv : MemLp (deriv v.val) 2 volume) :
    ∫ x : ℝ, (-deriv u.val x +
        (a / Real.cosh (2 * x) + b * Real.tanh (2 * x)) * u.val x) * v.val x =
      ∫ x : ℝ, u.val x * (deriv v.val x +
        (a / Real.cosh (2 * x) + b * Real.tanh (2 * x)) * v.val x) := by
  let w : ℝ → ℂ := fun x ↦ a / Real.cosh (2 * x) + b * Real.tanh (2 * x)
  have hibp : ∫ x : ℝ, u.val x * deriv v.val x = -∫ x : ℝ, deriv u.val x * v.val x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (differentiable_val u x).hasDerivAt)
      (fun x _ ↦ (differentiable_val v x).hasDerivAt)
      (hu.integrable_mul hdv) (hdu.integrable_mul hv) (hu.integrable_mul hv)
  have hi1 : Integrable (fun x ↦ -(deriv u.val x * v.val x)) volume := (hdu.integrable_mul hv).neg
  have hi2 : Integrable (fun x ↦ w x * u.val x * v.val x) volume :=
    (memLp_shiftWeight_mul a b 2 hu).integrable_mul hv
  have hi3 : Integrable (fun x ↦ u.val x * deriv v.val x) volume := hu.integrable_mul hdv
  have hi4 : Integrable (fun x ↦ u.val x * (w x * v.val x)) volume :=
    hu.integrable_mul (memLp_shiftWeight_mul a b 2 hv)
  change ∫ x : ℝ, (-deriv u.val x + w x * u.val x) * v.val x =
    ∫ x : ℝ, u.val x * (deriv v.val x + w x * v.val x)
  rw [show (fun x ↦ (-deriv u.val x + w x * u.val x) * v.val x) =
      fun x ↦ -(deriv u.val x * v.val x) + w x * u.val x * v.val x by ext x; ring,
    integral_add hi1 hi2, integral_neg, ← hibp,
    show (fun x ↦ w x * u.val x * v.val x) = fun x ↦ u.val x * (w x * v.val x) by ext x; ring,
    ← integral_add hi3 hi4,
    show (fun x ↦ u.val x * deriv v.val x + u.val x * (w x * v.val x)) =
      fun x ↦ u.val x * (deriv v.val x + w x * v.val x) by ext x; ring]

private lemma integral_star_shiftWeight_adjoint (a b : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume)
    (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    ∫ x : ℝ, star (-deriv f.val x +
        (a / Real.cosh (2 * x) + b * Real.tanh (2 * x)) * f.val x) * g.val x =
      ∫ x : ℝ, star (f.val x) * (deriv g.val x +
        (star a / Real.cosh (2 * x) + star b * Real.tanh (2 * x)) * g.val x) := by
  have hcf : MemLp (conjSmooth f).val 2 volume := by rw [conjSmooth_def]; exact hf.star
  have hdcf : MemLp (deriv (conjSmooth f).val) 2 volume := by
    rw [funext (deriv_conjSmooth_val f)]; exact hdf.star
  rw [show (fun x : ℝ ↦ star (-deriv f.val x +
      (a / (Real.cosh (2 * x) : ℂ) + b * (Real.tanh (2 * x) : ℂ)) * f.val x) * g.val x) =
      fun x : ℝ ↦ (-deriv (conjSmooth f).val x +
        (star a / (Real.cosh (2 * x) : ℂ) + star b * (Real.tanh (2 * x) : ℂ)) *
          (conjSmooth f).val x) * g.val x by
    ext x; rw [deriv_conjSmooth_val, val_conjSmooth]
    simp only [Complex.star_def, map_add, map_neg, map_mul, map_div₀, Complex.conj_ofReal]]
  refine (integral_shiftWeight_transpose (star a) (star b) hcf hdcf hg hdg).trans ?_
  congr 1; ext x; rw [val_conjSmooth]

/-- Formal $L^2(\mathbb{R})$ adjointness $(A_{\alpha,\beta}^+)^\dagger = A_{\alpha,\beta}^-$ for
$\alpha, \beta \in \mathbb{R}$ on smooth $H^1(\mathbb{R})$ functions. -/
theorem integral_star_realShiftPlus_mul (α β : ℝ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume)
    (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    ∫ x : ℝ, star ((realShiftPlus α β f).val x) * g.val x =
      ∫ x : ℝ, star (f.val x) * (realShiftMinus α β g).val x := by
  have h := integral_star_shiftWeight_adjoint (α : ℂ) ((β : ℂ) - 1) hf hdf hg hdg
  have ha : star (α : ℂ) = (α : ℂ) := Complex.conj_ofReal α
  have hb : star ((β : ℂ) - 1) = (β : ℂ) - 1 := by
    simp only [Complex.star_def, map_sub, map_one, Complex.conj_ofReal]
  simpa only [val_realShiftPlus_apply, val_realShiftMinus_apply, ha, hb] using h

/-- Formal $L^2(\mathbb{R})$ adjoint $(C_{\alpha,\beta}^+)^\dagger = (C_{\alpha,\beta}^-)^*$
for arbitrary $\alpha, \beta \in \mathbb{C}$ on smooth $H^1(\mathbb{R})$ functions. -/
theorem integral_star_complexShiftPlus_mul (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume)
    (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    ∫ x : ℝ, star ((complexShiftPlus α β f).val x) * g.val x =
      ∫ x : ℝ, star (f.val x) * (complexShiftMinusConj α β g).val x := by
  have h := integral_star_shiftWeight_adjoint (Complex.I * β) (-Complex.I * (α - Complex.I))
    hf hdf hg hdg
  refine (Eq.trans ?_ h).trans ?_
  · congr 1; ext x; rw [val_complexShiftPlus_apply]; congr 2; ring
  · congr 1; ext x; rw [val_complexShiftMinusConj_apply]

/-- Complex bilinear transpose identity
$\langle C_{\alpha,\beta}^+ f, g \rangle = \langle f, C_{\alpha,\beta}^- g \rangle$ for arbitrary
$\alpha, \beta \in \mathbb{C}$ on smooth $H^1(\mathbb{R})$ functions. -/
theorem complexBilinearPairing_complexShiftPlus_left (α β : ℂ) {f g : SmoothFun}
    (hf : MemLp f.val 2 volume) (hdf : MemLp (deriv f.val) 2 volume)
    (hg : MemLp g.val 2 volume) (hdg : MemLp (deriv g.val) 2 volume) :
    complexBilinearPairing (complexShiftPlus α β f).val g.val =
      complexBilinearPairing f.val (complexShiftMinus α β g).val := by
  rw [complexBilinearPairing_def, complexBilinearPairing_def]
  have h := integral_shiftWeight_transpose (Complex.I * β) (-Complex.I * (α - Complex.I))
    hf hdf hg hdg
  refine (Eq.trans ?_ h).trans ?_
  · congr 1; ext x; rw [val_complexShiftPlus_apply]; ring
  · congr 1; ext x; rw [val_complexShiftMinus_apply]; ring

/-- At $(\alpha, \beta) = (0, 0)$, $C_{0,0}^+$ coincides with $A_{0,0}^+$. -/
theorem complexShiftPlus_zero_zero : complexShiftPlus 0 0 = realShiftPlus 0 0 :=
  LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ by
    rw [val_complexShiftPlus_apply, val_realShiftPlus_apply]; simp

/-- At $(\alpha, \beta) = (0, 0)$, $C_{0,0}^-$ coincides with $A_{0,0}^-$. -/
theorem complexShiftMinus_zero_zero : complexShiftMinus 0 0 = realShiftMinus 0 0 :=
  LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ by
    rw [val_complexShiftMinus_apply, val_realShiftMinus_apply]; simp

private lemma hasDerivAt_ofReal_sinh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.sinh (γ * y) : ℂ)) ((γ : ℂ) * (Real.cosh (γ * x) : ℂ)) x := by
  have h0 : HasDerivAt (fun y : ℝ ↦ γ * y) γ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul γ
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_comm] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0.sinh

private lemma hasDerivAt_ofReal_cosh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh (γ * y) : ℂ)) ((γ : ℂ) * (Real.sinh (γ * x) : ℂ)) x := by
  have h0 : HasDerivAt (fun y : ℝ ↦ γ * y) γ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul γ
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_comm] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0.cosh

private lemma hasDerivAt_inv_ofReal_cosh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((Real.cosh (γ * y) : ℂ))⁻¹)
      (-((γ : ℂ) * (Real.sinh (γ * x) : ℂ)) / (Real.cosh (γ * x) : ℂ) ^ 2) x :=
  (hasDerivAt_ofReal_cosh_mul γ x).inv (Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne')

private lemma hasDerivAt_ofReal_tanh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.tanh (γ * y) : ℂ))
      ((γ : ℂ) / (Real.cosh (γ * x) : ℂ) ^ 2) x := by
  have hc : (Real.cosh (γ * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne'
  rw [show (fun y : ℝ ↦ (Real.tanh (γ * y) : ℂ)) =
    fun y : ℝ ↦ (Real.sinh (γ * y) : ℂ) / (Real.cosh (γ * y) : ℂ) by
      ext y; rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]]
  refine ((hasDerivAt_ofReal_sinh_mul γ x).div (hasDerivAt_ofReal_cosh_mul γ x) hc).congr_deriv ?_
  have h_id : (Real.cosh (γ * x) : ℂ) ^ 2 - (Real.sinh (γ * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (γ * x)
  linear_combination (γ : ℂ) * h_id / (Real.cosh (γ * x) : ℂ) ^ 2

private lemma continuous_tanh_two_mul : Continuous (fun x : ℝ ↦ Real.tanh (2 * x)) := by
  rw [show (fun x : ℝ ↦ Real.tanh (2 * x)) = fun x : ℝ ↦ Real.sinh (2 * x) / Real.cosh (2 * x) from
    funext fun x ↦ Real.tanh_eq_sinh_div_cosh (2 * x)]
  exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    fun x ↦ (Real.cosh_pos (2 * x)).ne'

private lemma continuous_inv_cosh_two_mul : Continuous (fun x : ℝ ↦ (Real.cosh (2 * x))⁻¹) :=
  (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
    fun x ↦ (Real.cosh_pos (2 * x)).ne'

private lemma integrable_inv_cosh_sq : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) volume := by
  refine integrable_of_intervalIntegral_norm_bounded (a := fun n : ℝ ↦ -n) (b := fun n : ℝ ↦ n)
    (l := atTop) 2 (fun n ↦ ?_) tendsto_neg_atTop_atBot tendsto_id ?_
  · exact ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2).integrableOn_Ioc
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with n _
    have hderiv : ∀ x ∈ Set.uIcc (-n) n, HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
      intro x _
      rw [show Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y from
        funext Real.tanh_eq_sinh_div_cosh]
      refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
        (Real.cosh_pos x).ne').congr_deriv ?_
      rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, inv_pow, one_div]
    rw [show (fun x : ℝ ↦ ‖(Real.cosh x)⁻¹ ^ 2‖) = fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 from
      funext fun x ↦ Real.norm_of_nonneg (sq_nonneg _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2).intervalIntegrable _ _)]
    linarith [(abs_le.mp (abs_tanh_le_one n)).2, (abs_le.mp (abs_tanh_le_one (-n))).1]

private lemma sechSmooth_memLp_and_deriv :
    let φ : SmoothFun := mkSmoothFun (fun x : ℝ ↦ ((Real.cosh (1 * x) : ℂ))⁻¹)
      (contDiff_inv_ofReal_cosh_mul 1)
    MemLp φ.val 2 volume ∧ MemLp (deriv φ.val) 2 volume := by
  intro φ
  have hφ : MemLp φ.val 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (continuous_val φ).aestronglyMeasurable]
    refine integrable_inv_cosh_sq.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [φ]
    rw [val_mkSmoothFun, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos x).le]
  refine ⟨hφ, hφ.of_le_mul (c := 1) (contDiff_deriv_val φ).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  have hd : deriv φ.val x = -((Real.tanh x : ℂ)) * φ.val x := by
    dsimp only [φ]
    rw [val_mkSmoothFun, (hasDerivAt_inv_ofReal_cosh_mul 1 x).deriv, Complex.ofReal_one, one_mul,
      one_mul, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
    have hc : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
    field_simp [hc]
  rw [hd, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_tanh_le_one x) (norm_nonneg _)

private lemma tanhSechSmooth_memLp_and_deriv :
    let ψ : SmoothFun := mkSmoothFun
      (fun x : ℝ ↦ (Real.tanh (2 * x) : ℂ) * ((Real.cosh (1 * x) : ℂ))⁻¹)
      ((contDiff_ofReal_tanh_mul 2).mul (contDiff_inv_ofReal_cosh_mul 1))
    MemLp ψ.val 2 volume ∧ MemLp (deriv ψ.val) 2 volume := by
  intro ψ
  let φ : SmoothFun := mkSmoothFun (fun x : ℝ ↦ ((Real.cosh (1 * x) : ℂ))⁻¹)
    (contDiff_inv_ofReal_cosh_mul 1)
  obtain ⟨hφ, _⟩ := sechSmooth_memLp_and_deriv
  have hψ : MemLp ψ.val 2 volume :=
    hφ.of_le_mul (c := 1) (continuous_val ψ).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      dsimp only [ψ, φ]
      rw [val_mkSmoothFun, val_mkSmoothFun, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_tanh_le_one (2 * x)) (norm_nonneg _))
  refine ⟨hψ, hφ.of_le_mul (c := 3) (contDiff_deriv_val ψ).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  have hd : deriv ψ.val x =
      ((2 : ℝ) : ℂ) * (((Real.cosh (2 * x) : ℂ))⁻¹ ^ 2) * φ.val x -
        (Real.tanh (2 * x) : ℂ) * (Real.tanh x : ℂ) * φ.val x := by
    dsimp only [ψ, φ]
    have hmul :
        HasDerivAt (fun y : ℝ ↦ (Real.tanh (2 * y) : ℂ) * ((Real.cosh (1 * y) : ℂ))⁻¹)
          (((2 : ℝ) : ℂ) * (((Real.cosh (2 * x) : ℂ))⁻¹ ^ 2) * ((Real.cosh (1 * x) : ℂ))⁻¹ -
            (Real.tanh (2 * x) : ℂ) * (Real.tanh x : ℂ) * ((Real.cosh (1 * x) : ℂ))⁻¹) x := by
      refine ((hasDerivAt_ofReal_tanh_mul 2 x).mul
        (hasDerivAt_inv_ofReal_cosh_mul 1 x)).congr_deriv ?_
      rw [Complex.ofReal_one, one_mul, one_mul, Real.tanh_eq_sinh_div_cosh x, Complex.ofReal_div]
      have hc1 : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
      have hc2 : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      field_simp [hc1, hc2]; ring
    rw [val_mkSmoothFun, val_mkSmoothFun, hmul.deriv]
  rw [hd]
  have ht1 : ‖((2 : ℝ) : ℂ) * (((Real.cosh (2 * x) : ℂ))⁻¹ ^ 2) * φ.val x‖ ≤ 2 * ‖φ.val x‖ := by
    rw [norm_mul, norm_mul, norm_pow, show ‖((2 : ℝ) : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (norm_nonneg _) (norm_inv_cosh_le_one (2 * x)))) (norm_nonneg _)
  have ht2 : ‖(Real.tanh (2 * x) : ℂ) * (Real.tanh x : ℂ) * φ.val x‖ ≤ 1 * ‖φ.val x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_le_one (2 * x))).trans (abs_tanh_le_one x))
      (norm_nonneg _)
  linarith [norm_sub_le (((2 : ℝ) : ℂ) * (((Real.cosh (2 * x) : ℂ))⁻¹ ^ 2) * φ.val x)
    ((Real.tanh (2 * x) : ℂ) * (Real.tanh x : ℂ) * φ.val x)]

/-- Sharp characterization of when $(C_{\alpha,\beta}^+)^\dagger = C_{\alpha,\beta}^-$ for real
parameters $\alpha, \beta \in \mathbb{R}$ on all smooth $H^1(\mathbb{R})$ functions: this happens
if and only if $\alpha = 0$ and $\beta = 0$ (hence $(C_{\alpha,\beta}^+)^\dagger \neq
C_{\alpha,\beta}^-$ for all $(\alpha, \beta) \neq (0, 0)$, in particular for all $\beta > 1$). -/
theorem complexShiftPlus_adjoint_eq_complexShiftMinus_iff (α β : ℝ) :
    (∀ (f g : SmoothFun),
      MemLp f.val 2 volume → MemLp (deriv f.val) 2 volume →
      MemLp g.val 2 volume → MemLp (deriv g.val) 2 volume →
      ∫ x : ℝ, star ((complexShiftPlus α β f).val x) * g.val x =
        ∫ x : ℝ, star (f.val x) * (complexShiftMinus α β g).val x) ↔
      α = 0 ∧ β = 0 := by
  constructor
  · intro hadj
    have hdiff_eq : ∀ (f g : SmoothFun),
        MemLp f.val 2 volume → MemLp (deriv f.val) 2 volume →
        MemLp g.val 2 volume → MemLp (deriv g.val) 2 volume →
        ∫ x : ℝ, star (f.val x) * g.val x *
          (2 * Complex.I * (-(β : ℂ) / Real.cosh (2 * x) + (α : ℂ) * Real.tanh (2 * x))) = 0 := by
      intro f g hf hdf hg hdg
      have hsub : ∫ x : ℝ, (star (f.val x) * (complexShiftMinusConj α β g).val x -
          star (f.val x) * (complexShiftMinus α β g).val x) = 0 := by
        rw [integral_sub (integrable_star_mul_complexShiftMinusConj (α : ℂ) (β : ℂ) hf hg hdg)
          (integrable_star_mul_complexShiftMinus (α : ℂ) (β : ℂ) hf hg hdg), sub_eq_zero]
        exact (integral_star_complexShiftPlus_mul α β hf hdf hg hdg).symm.trans
          (hadj f g hf hdf hg hdg)
      refine Eq.trans ?_ hsub
      congr 1; ext x; rw [val_complexShiftMinusConj_apply, val_complexShiftMinus_apply]
      simp only [Complex.star_def, map_sub, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    let φ : SmoothFun := mkSmoothFun (fun x : ℝ ↦ ((Real.cosh (1 * x) : ℂ))⁻¹)
      (contDiff_inv_ofReal_cosh_mul 1)
    let ψ : SmoothFun := mkSmoothFun
      (fun x : ℝ ↦ (Real.tanh (2 * x) : ℂ) * ((Real.cosh (1 * x) : ℂ))⁻¹)
      ((contDiff_ofReal_tanh_mul 2).mul (contDiff_inv_ofReal_cosh_mul 1))
    obtain ⟨hφ, hdφ⟩ := sechSmooth_memLp_and_deriv
    obtain ⟨hψ, hdψ⟩ := tanhSechSmooth_memLp_and_deriv
    have h_sech_cont : Continuous (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) :=
      (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2
    have h_even_int : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 * (Real.cosh (2 * x))⁻¹)
        volume :=
      integrable_inv_cosh_sq.mul_bdd continuous_inv_cosh_two_mul.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos (2 * x)).le)]
          exact inv_le_one_of_one_le₀ (Real.one_le_cosh (2 * x)))
    have h_odd_int : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x)) volume :=
      integrable_inv_cosh_sq.mul_bdd continuous_tanh_two_mul.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_tanh_le_one (2 * x))
    have h_odd_zero : ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x) = 0 := by
      have hneg := integral_neg_eq_self
        (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x)) volume
      rw [show (fun x : ℝ ↦ (Real.cosh (-x))⁻¹ ^ 2 * Real.tanh (2 * -x)) =
        fun x : ℝ ↦ -((Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x)) by
          ext x; rw [Real.cosh_neg, mul_neg, Real.tanh_neg, mul_neg], integral_neg] at hneg
      linarith
    have hβ : β = 0 := by
      have htest1 := hdiff_eq φ φ hφ hdφ hφ hdφ
      rw [show (fun x : ℝ ↦ star (φ.val x) * φ.val x *
          (2 * Complex.I * (-(β : ℂ) / Real.cosh (2 * x) + (α : ℂ) * Real.tanh (2 * x)))) =
          fun x : ℝ ↦ (-2 * Complex.I * (β : ℂ)) *
              Complex.ofRealCLM ((Real.cosh x)⁻¹ ^ 2 * (Real.cosh (2 * x))⁻¹) +
            (2 * Complex.I * (α : ℂ)) *
              Complex.ofRealCLM ((Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x)) by
        ext x; simp only [φ, val_mkSmoothFun, one_mul, Complex.ofRealCLM_apply, Complex.star_def,
          map_inv₀, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_inv, div_eq_mul_inv]; ring,
        integral_add (h_even_int.ofReal.const_mul _) (h_odd_int.ofReal.const_mul _),
        integral_const_mul, integral_const_mul, Complex.ofRealCLM.integral_comp_comm h_even_int,
        Complex.ofRealCLM.integral_comp_comm h_odd_int, Complex.ofRealCLM_apply,
        Complex.ofRealCLM_apply, h_odd_zero, Complex.ofReal_zero, mul_zero, add_zero,
        mul_eq_zero] at htest1
      have hpos : 0 < ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 * (Real.cosh (2 * x))⁻¹ :=
        integral_pos_of_integrable_nonneg_ne_zero (h_sech_cont.mul continuous_inv_cosh_two_mul)
          h_even_int
          (fun x ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Real.cosh_pos (2 * x)).le))
          (x := 0) (by simp)
      rcases htest1 with hmul | hint0
      · exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero (by norm_num) Complex.I_ne_zero))
      · exact absurd (Complex.ofReal_eq_zero.mp hint0) hpos.ne'
    refine ⟨?_, hβ⟩
    have htest2 := hdiff_eq φ ψ hφ hdφ hψ hdψ
    have h_tanh2_int : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x) ^ 2)
        volume :=
      (h_odd_int.mul_bdd continuous_tanh_two_mul.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_tanh_le_one (2 * x))).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    rw [show (fun x : ℝ ↦ star (φ.val x) * ψ.val x *
        (2 * Complex.I * (-(β : ℂ) / Real.cosh (2 * x) + (α : ℂ) * Real.tanh (2 * x)))) =
        fun x : ℝ ↦ (2 * Complex.I * (α : ℂ)) *
          Complex.ofRealCLM ((Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x) ^ 2) by
      ext x; simp only [hβ, φ, ψ, val_mkSmoothFun, one_mul, Complex.ofRealCLM_apply,
        Complex.ofReal_zero, neg_zero, zero_div, zero_add, Complex.star_def, map_inv₀,
        Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]; ring,
      integral_const_mul, Complex.ofRealCLM.integral_comp_comm h_tanh2_int,
      Complex.ofRealCLM_apply, mul_eq_zero] at htest2
    have hpos2 : 0 < ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 * Real.tanh (2 * x) ^ 2 := by
      refine integral_pos_of_integrable_nonneg_ne_zero
        (h_sech_cont.mul (continuous_tanh_two_mul.pow 2)) h_tanh2_int
        (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (x := 1) ?_
      refine mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos 1).ne')) (pow_ne_zero 2 ?_)
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.mpr (by norm_num)) (Real.cosh_pos _).ne'
    rcases htest2 with hmul | hint0
    · exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    · exact absurd (Complex.ofReal_eq_zero.mp hint0) hpos2.ne'
  · rintro ⟨rfl, rfl⟩ f g hf hdf hg hdg
    simpa only [Complex.ofReal_zero, complexShiftPlus_zero_zero, complexShiftMinus_zero_zero] using
      integral_star_realShiftPlus_mul 0 0 hf hdf hg hdg

/-! ### 2. Lattice Potential Decomposition & $\mathcal{PT}$-Symmetry -/

/-- Parity-time ($\mathcal{PT}$) symmetry of $V : \mathbb{R} \to \mathbb{C}$, defined by
$\overline{V(-x)} = V(x)$ for all $x \in \mathbb{R}$. -/
def IsPTSymmetric (V : ℝ → ℂ) : Prop := ∀ x : ℝ, star (V (-x)) = V x

/-- Definitional unfolding of `IsPTSymmetric`. -/
theorem isPTSymmetric_def (V : ℝ → ℂ) : IsPTSymmetric V = (∀ x : ℝ, star (V (-x)) = V x) := by rfl

/-- Characterization of `IsPTSymmetric`. -/
@[simp, grind =] theorem isPTSymmetric_iff {V : ℝ → ℂ} :
    IsPTSymmetric V ↔ ∀ x : ℝ, star (V (-x)) = V x := by rfl

/-- The literal printed formula in Section 3.3 with $+(\beta + 2m)^2$ in
the real-part numerator (used to state and prove Erratum 8a). -/
noncomputable def scarfPotentialLatticePrinted (α β : ℝ) (k m : ℤ) (x : ℝ) : ℂ :=
  ((α ^ 2 - (2 * (k : ℝ)) ^ 2 + (β + 2 * (m : ℝ)) ^ 2 + 1 +
      2 * α * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2 : ℝ) +
    Complex.I * (((4 * α * (k : ℝ) +
      4 * (k : ℝ) * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `scarfPotentialLatticePrinted`. -/
theorem scarfPotentialLatticePrinted_def (α β : ℝ) (k m : ℤ) (x : ℝ) :
    scarfPotentialLatticePrinted α β k m x =
      ((α ^ 2 - (2 * (k : ℝ)) ^ 2 + (β + 2 * (m : ℝ)) ^ 2 + 1 +
          2 * α * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2 : ℝ) +
        Complex.I * (((4 * α * (k : ℝ) +
          4 * (k : ℝ) * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) /
            (Real.cosh (2 * x)) ^ 2 : ℝ) : ℂ) := by rfl

/-- **Erratum 8a repair**: exact real and imaginary decomposition of the lattice Scarf II potential
$V_{\alpha + 2 k i, \beta + 2 m}(x)$ (with $-(\beta + 2m)^2$ in the real-part numerator). -/
theorem scarfPotential_lattice_eq (α β : ℝ) (k m : ℤ) (x : ℝ) :
    scarfPotential ((α : ℂ) + 2 * (k : ℂ) * Complex.I) ((β : ℂ) + 2 * (m : ℂ)) x =
      (((α ^ 2 - (2 * (k : ℝ)) ^ 2 - (β + 2 * (m : ℝ)) ^ 2 + 1 +
          2 * α * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2 : ℝ) : ℂ) +
        Complex.I * (((4 * α * (k : ℝ) +
          4 * (k : ℝ) * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) /
            (Real.cosh (2 * x)) ^ 2 : ℝ) : ℂ) := by
  rw [scarfPotential_def]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  field_simp [hc]
  linear_combination 4 * (k : ℂ) ^ 2 * Complex.I_sq

/-- **Erratum 8a disproof**: whenever $\beta + 2m \neq 0$, at every $x \in \mathbb{R}$ the printed
formula with $+(\beta + 2m)^2$ differs from $V_{\alpha + 2 k i, \beta + 2 m}(x)$. -/
theorem scarfPotential_lattice_ne_printed {α β : ℝ} {k m : ℤ} (hβ : β + 2 * (m : ℝ) ≠ 0)
    (x : ℝ) :
    scarfPotential ((α : ℂ) + 2 * (k : ℂ) * Complex.I) ((β : ℂ) + 2 * (m : ℂ)) x ≠
      scarfPotentialLatticePrinted α β k m x := by
  rw [scarfPotential_lattice_eq, scarfPotentialLatticePrinted_def]
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero] at hre
  have hnum := (div_left_inj₀ (sq_pos_of_pos (Real.cosh_pos (2 * x))).ne').mp hre
  exact hβ (sq_eq_zero_iff.mp (by linarith))

/-- Real part of the lattice Scarf II potential $V_{\alpha+2ki,\beta+2m}(x)$. -/
@[simp, grind =] theorem scarfPotential_lattice_re (α β : ℝ) (k m : ℤ) (x : ℝ) :
    (scarfPotential ((α : ℂ) + 2 * (k : ℂ) * Complex.I) ((β : ℂ) + 2 * (m : ℂ)) x).re =
      (α ^ 2 - (2 * (k : ℝ)) ^ 2 - (β + 2 * (m : ℝ)) ^ 2 + 1 +
        2 * α * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) / (Real.cosh (2 * x)) ^ 2 := by
  rw [scarfPotential_lattice_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero]

/-- Imaginary part of the lattice Scarf II potential $V_{\alpha+2ki,\beta+2m}(x)$. -/
@[simp, grind =] theorem scarfPotential_lattice_im (α β : ℝ) (k m : ℤ) (x : ℝ) :
    (scarfPotential ((α : ℂ) + 2 * (k : ℂ) * Complex.I) ((β : ℂ) + 2 * (m : ℂ)) x).im =
      (4 * α * (k : ℝ) + 4 * (k : ℝ) * (β + 2 * (m : ℝ)) * Real.sinh (2 * x)) /
        (Real.cosh (2 * x)) ^ 2 := by
  rw [scarfPotential_lattice_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_re, zero_add]

/-- **Erratum 8b disproof**: at $(\alpha, \beta, m, k) = (0, 0, 0, 1)$, $k \neq 0$ yet
$V_{2i, 0}(x)$ has zero imaginary part for every $x \in \mathbb{R}$. -/
theorem scarfPotential_lattice_im_zero_counterexample :
    (1 : ℤ) ≠ 0 ∧ ∀ x : ℝ,
      (scarfPotential (((0 : ℝ) : ℂ) + 2 * ((1 : ℤ) : ℂ) * Complex.I)
        (((0 : ℝ) : ℂ) + 2 * ((0 : ℤ) : ℂ)) x).im = 0 :=
  ⟨one_ne_zero, fun x ↦ by rw [scarfPotential_lattice_im]; simp⟩

/-- **Erratum 8b sharp characterization**: $V_{\alpha + 2 k i, \beta + 2 m}$ has identically zero
imaginary part on $\mathbb{R}$ iff $k = 0$ or $(\alpha = 0 \wedge \beta + 2m = 0)$. -/
theorem scarfPotential_lattice_im_eq_zero_iff (α β : ℝ) (k m : ℤ) :
    (∀ x : ℝ, (scarfPotential ((α : ℂ) + 2 * (k : ℂ) * Complex.I) ((β : ℂ) + 2 * (m : ℂ)) x).im =
      0) ↔ k = 0 ∨ (α = 0 ∧ β + 2 * (m : ℝ) = 0) := by
  refine ⟨fun him ↦ ?_, fun h x ↦ by
    rw [scarfPotential_lattice_im]; rcases h with rfl | ⟨rfl, hβm⟩ <;> simp [*]⟩
  by_cases hk : k = 0
  · exact Or.inl hk
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h0 := him 0
    rw [scarfPotential_lattice_im, mul_zero, Real.sinh_zero, mul_zero, add_zero, Real.cosh_zero,
      one_pow, div_one] at h0
    have hα : α = 0 := (mul_eq_zero.mp (show 4 * (k : ℝ) * α = 0 by linarith)).resolve_left
      (mul_ne_zero (by norm_num) hkR)
    have h1 := him 1
    rw [scarfPotential_lattice_im, hα, mul_zero, zero_mul, zero_add, div_eq_zero_iff] at h1
    have hprod := h1.resolve_right (pow_ne_zero 2 (Real.cosh_pos _).ne')
    have h4s : 4 * (k : ℝ) * Real.sinh (2 * (1 : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkR) (Real.sinh_ne_zero.mpr (by norm_num))
    exact Or.inr ⟨hα, (mul_eq_zero.mp
      (show 4 * (k : ℝ) * Real.sinh (2 * (1 : ℝ)) * (β + 2 * (m : ℝ)) = 0 by
        linarith)).resolve_left h4s⟩

/-- **Erratum 8c disproof**: at $(\alpha, \beta, m, k) = (3, 2, -1, 1)$, $1 < \beta$,
$\alpha \neq 0$, and $2 \alpha (\beta + 2m) = 0$, yet $V_{3 + 2i, 0}$ is not
$\mathcal{PT}$-symmetric. -/
theorem not_isPTSymmetric_of_prod_zero_counterexample :
    (1 : ℝ) < 2 ∧ (3 : ℝ) ≠ 0 ∧ 2 * (3 : ℝ) * ((2 : ℝ) + 2 * ((-1 : ℤ) : ℝ)) = 0 ∧
      ¬ IsPTSymmetric (scarfPotential (((3 : ℝ) : ℂ) + 2 * ((1 : ℤ) : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + 2 * ((-1 : ℤ) : ℂ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hpt ↦ ?_⟩
  have h0 := congr_arg Complex.im (hpt 0)
  rw [neg_zero, Complex.star_def, Complex.conj_im, scarfPotential_lattice_im] at h0; norm_num at h0

/-- **Erratum 8c sharp characterization**: $V_{\alpha + 2 k i, \beta + 2 m}$ is
$\mathcal{PT}$-symmetric iff $\alpha = 0$ or $(k = 0 \wedge \beta + 2m = 0)$. -/
theorem isPTSymmetric_scarfPotential_lattice_iff (α β : ℝ) (k m : ℤ) :
    IsPTSymmetric
      (scarfPotential ((α : ℂ) + 2 * (k : ℂ) * Complex.I) ((β : ℂ) + 2 * (m : ℂ))) ↔
      α = 0 ∨ (k = 0 ∧ β + 2 * (m : ℝ) = 0) := by
  rw [isPTSymmetric_iff]
  refine ⟨fun hpt ↦ ?_, fun h x ↦ Complex.ext ?_ ?_⟩
  · by_cases hα : α = 0
    · exact Or.inl hα
    · have him0 := congr_arg Complex.im (hpt 0)
      rw [neg_zero, Complex.star_def, Complex.conj_im, scarfPotential_lattice_im] at him0
      simp only [mul_zero, Real.sinh_zero, add_zero, Real.cosh_zero, one_pow, div_one] at him0
      have hk : k = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp
        (show 4 * α * (k : ℝ) = 0 by linarith)).resolve_left (mul_ne_zero (by norm_num) hα))
      have hre1 := congr_arg Complex.re (hpt 1)
      rw [Complex.star_def, Complex.conj_re, scarfPotential_lattice_re, scarfPotential_lattice_re,
        mul_neg, Real.sinh_neg, Real.cosh_neg] at hre1
      have hnum := (div_left_inj₀ (sq_pos_of_pos (Real.cosh_pos (2 * (1 : ℝ)))).ne').mp hre1
      have h4s : 4 * α * Real.sinh (2 * (1 : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hα) (Real.sinh_ne_zero.mpr (by norm_num))
      exact Or.inr ⟨hk, (mul_eq_zero.mp
        (show 4 * α * Real.sinh (2 * (1 : ℝ)) * (β + 2 * (m : ℝ)) = 0 by linarith)).resolve_left
          h4s⟩
  · rw [Complex.star_def, Complex.conj_re, scarfPotential_lattice_re, scarfPotential_lattice_re,
      mul_neg, Real.sinh_neg, Real.cosh_neg]
    rcases h with rfl | ⟨_, hβm⟩ <;> simp [*]
  · rw [Complex.star_def, Complex.conj_im, scarfPotential_lattice_im, scarfPotential_lattice_im,
      mul_neg, Real.sinh_neg, Real.cosh_neg]
    rcases h with rfl | ⟨rfl, _⟩
    · ring
    · simp

end Papers.arxiv_2309_06044
