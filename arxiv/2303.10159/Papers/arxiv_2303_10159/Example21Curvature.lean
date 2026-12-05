module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehraj Ahmad Lone, Towseef Ali Wani,
   "Conformal Ricci solitons on generalized ($\kappa, \mu$)-space forms", arXiv:2303.10159,
   https://arxiv.org/abs/2303.10159, DOI: https://doi.org/10.1142/S0219887822502267. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.ContactMetricTensor
public import Papers.arxiv_2303_10159.Example21Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic

/-!
# Example 2.1: Adapted Tensor Property and Curvature along `ξ`

Completion of Example 2.1 (`solitons.tex:206–213`, citing Koufogiorgos–Tsichlias 2000) on
`Example21M = {(x₁, x₂, x₃) ∈ ℝ³ | x₃ ≠ 0}`, building on `Example21Connection`:

1. **Adapted `φ`-tensor property**: `isAdaptedPhiTensor_example21H`, derived directly from
   `example21Structure_isContactMetric.isAdaptedPhiTensor_hOp`.
2. **Smoothness and non-constancy of `κ, μ`**: Explicit formulas, `C^∞` smoothness, and
   non-constancy of `κ = (x₃⁴ - 1) / x₃⁴` and `μ = 2 (1 - 1 / x₃²)`.
3. **Curvature along `ξ` and sectional curvature component**: Explicit formulas for
   `R(e₂, e₁) e₁`, `R(e₃, e₁) e₁`, `R(e₂, e₃) e₁ = 0`, `R(e₂, e₃) e₃`, and the full identity
   `R(u, v) ξ = κ (η(v) u - η(u) v) + μ (η(v) h u - η(u) h v)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2303_10159

/-! ### 1. Adapted `φ`-Tensor Property of `example21Structure.hOp` (`solitons.tex:206`) -/

/-- `h = example21Structure.hOp` is an adapted `φ`-tensor on `Example21M`. -/
theorem isAdaptedPhiTensor_example21H :
    ContactGeometry.IsAdaptedPhiTensor example21Structure example21Structure.hOp :=
  example21Structure_isContactMetric.isAdaptedPhiTensor_hOp

/-! ### 2. Smooth Functions `κ, μ` and Curvature Formula `R(u, v) ξ` (`solitons.tex:206–213`) -/

section CurvatureAndFunctions

/-- The curvature coefficient function `κ(x) = (x₃⁴ - 1) / x₃⁴` (`solitons.tex:206`). -/
@[expose] def example21Kappa (x : Example21M) : ℝ :=
  (example21X3 x ^ 4 - 1) / example21X3 x ^ 4

/-- The curvature coefficient function `μ(x) = 2 (1 - 1 / x₃²)` (`solitons.tex:207–212`). -/
@[expose] def example21Mu (x : Example21M) : ℝ :=
  2 * (1 - 1 / example21X3 x ^ 2)

/-- Unfolding lemma for `example21Kappa`. -/
@[simp]
theorem example21Kappa_apply (x : Example21M) :
    example21Kappa x = (example21X3 x ^ 4 - 1) / example21X3 x ^ 4 := rfl

/-- Unfolding lemma for `example21Mu`. -/
@[simp]
theorem example21Mu_apply (x : Example21M) :
    example21Mu x = 2 * (1 - 1 / example21X3 x ^ 2) := rfl

/-- Smoothness (`C^∞`) of `example21Kappa` on `Example21M`. -/
theorem contMDiff_example21Kappa : ContMDiff IExample21 𝓘(ℝ) ∞ example21Kappa := by
  have hx3 : ContMDiff IExample21 𝓘(ℝ) ∞ example21X3 := contMDiff_example21X3
  have h4 : ContMDiff IExample21 𝓘(ℝ) ∞ (fun y : Example21M ↦ example21X3 y ^ 4) := hx3.pow 4
  exact (h4.sub contMDiff_const).div₀ h4 (fun y ↦ pow_ne_zero 4 (example21X3_ne_zero y))

/-- Smoothness (`C^∞`) of `example21Mu` on `Example21M`. -/
theorem contMDiff_example21Mu : ContMDiff IExample21 𝓘(ℝ) ∞ example21Mu := by
  have hx3 : ContMDiff IExample21 𝓘(ℝ) ∞ example21X3 := contMDiff_example21X3
  have h2 : ContMDiff IExample21 𝓘(ℝ) ∞ (fun y : Example21M ↦ example21X3 y ^ 2) := hx3.pow 2
  have hinv : ContMDiff IExample21 𝓘(ℝ) ∞ (fun y : Example21M ↦ 1 / example21X3 y ^ 2) :=
    contMDiff_const.div₀ h2 (fun y ↦ pow_ne_zero 2 (example21X3_ne_zero y))
  exact contMDiff_const.mul (contMDiff_const.sub hinv)

/-- Non-constancy of `example21Kappa` (`κ(0,0,1) = 0 ≠ 15 / 16 = κ(0,0,2)`, `solitons.tex:212`). -/
theorem example21Kappa_ne_const :
    example21Kappa example21Basepoint ≠ example21Kappa example21AltPoint := by
  rw [example21Kappa_apply, example21Kappa_apply, example21X3_basepoint, example21X3_altPoint]
  norm_num

/-- Non-constancy of `example21Mu` (`μ(0,0,1) = 0 ≠ 3 / 2 = μ(0,0,2)`, `solitons.tex:212`). -/
theorem example21Mu_ne_const :
    example21Mu example21Basepoint ≠ example21Mu example21AltPoint := by
  rw [example21Mu_apply, example21Mu_apply, example21X3_basepoint, example21X3_altPoint]
  norm_num

private theorem mdifferentiableAt_inv_pow_example21X3 (k : ℕ) (x : Example21M) :
    MDifferentiableAt IExample21 𝓘(ℝ) (fun y : Example21M ↦ 1 / example21X3 y ^ k) x := by
  have hpow : ContMDiff IExample21 𝓘(ℝ) ∞ (fun y : Example21M ↦ example21X3 y ^ k) :=
    contMDiff_example21X3.pow k
  exact ((contMDiff_const (c := (1 : ℝ))).div₀ hpow
    (fun y ↦ pow_ne_zero k (example21X3_ne_zero y))).contMDiffAt.mdifferentiableAt (by simp)

private theorem mvfderiv_inv_pow_example21X3 (k : ℕ) (x : Example21M)
    (v : TangentSpace IExample21 x) :
    mvfderiv IExample21 (fun y : Example21M ↦ 1 / example21X3 y ^ k) x v =
      (-(k : ℝ) / example21X3 x ^ (k + 1)) * mvfderiv IExample21 example21X3 x v := by
  have hx3 : example21X3 x ≠ 0 := example21X3_ne_zero x
  have hpow_d : HasDerivAt (fun t : ℝ ↦ (t ^ k)⁻¹)
      (-(↑k * example21X3 x ^ (k - 1)) / (example21X3 x ^ k) ^ 2) (example21X3 x) :=
    (hasDerivAt_pow k (example21X3 x)).inv (pow_ne_zero k hx3)
  have hfn : (fun y : Example21M ↦ 1 / example21X3 y ^ k) =
      (fun t : ℝ ↦ (t ^ k)⁻¹) ∘ example21X3 := by
    funext y; simp [one_div]
  rw [hfn, mvfderiv_comp x hpow_d.differentiableAt.mdifferentiableAt
    (contMDiff_example21X3.contMDiffAt.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, hpow_d.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    NormedSpace.fromTangentSpace, smul_eq_mul]
  cases k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, neg_zero, zero_div, mul_zero]
  | succ m =>
    have hcoeff : -(↑(m + 1) * example21X3 x ^ m) / (example21X3 x ^ (m + 1)) ^ 2 =
        -(↑(m + 1) : ℝ) / example21X3 x ^ (m + 2) := by
      field_simp [hx3]
      ring
    rw [Nat.add_sub_cancel, hcoeff, mul_comm]
    rfl

private theorem mvfderiv_one_add_inv_sq (x : Example21M) (v : TangentSpace IExample21 x) :
    mvfderiv IExample21 (fun y : Example21M ↦ 1 + 1 / example21X3 y ^ 2) x v =
      (-2 / example21X3 x ^ 3) * mvfderiv IExample21 example21X3 x v := by
  have hc : MDifferentiableAt IExample21 𝓘(ℝ) (fun _ : Example21M ↦ (1 : ℝ)) x :=
    mdifferentiableAt_const
  have hadd : (fun y : Example21M ↦ 1 + 1 / example21X3 y ^ 2) =
      (fun _ : Example21M ↦ (1 : ℝ)) + fun y : Example21M ↦ 1 / example21X3 y ^ 2 := rfl
  rw [hadd, mvfderiv_add hc (mdifferentiableAt_inv_pow_example21X3 2 x),
    add_apply, mvfderiv_const, zero_apply, zero_add,
    mvfderiv_inv_pow_example21X3 2 x v]
  norm_num

private theorem mvfderiv_one_sub_inv_sq (x : Example21M) (v : TangentSpace IExample21 x) :
    mvfderiv IExample21 (fun y : Example21M ↦ 1 - 1 / example21X3 y ^ 2) x v =
      (2 / example21X3 x ^ 3) * mvfderiv IExample21 example21X3 x v := by
  have hc : MDifferentiableAt IExample21 𝓘(ℝ) (fun _ : Example21M ↦ (1 : ℝ)) x :=
    mdifferentiableAt_const
  have hsub : (fun y : Example21M ↦ 1 - 1 / example21X3 y ^ 2) =
      (fun _ : Example21M ↦ (1 : ℝ)) - fun y : Example21M ↦ 1 / example21X3 y ^ 2 := rfl
  rw [hsub, mvfderiv_sub hc (mdifferentiableAt_inv_pow_example21X3 2 x),
    sub_apply, mvfderiv_const, zero_apply, zero_sub,
    mvfderiv_inv_pow_example21X3 2 x v]
  ring

private theorem mvfderiv_neg_one_add_inv_sq (x : Example21M) (v : TangentSpace IExample21 x) :
    mvfderiv IExample21 (fun y : Example21M ↦ -(1 + 1 / example21X3 y ^ 2)) x v =
      (2 / example21X3 x ^ 3) * mvfderiv IExample21 example21X3 x v := by
  have hneg : (fun y : Example21M ↦ -(1 + 1 / example21X3 y ^ 2)) =
      -(fun y : Example21M ↦ 1 + 1 / example21X3 y ^ 2) := rfl
  rw [hneg, mvfderiv_neg, neg_apply, mvfderiv_one_add_inv_sq x v]
  ring

private theorem covDeriv_smul_frame {x : Example21M}
    {f : Example21M → ℝ} (hf : MDifferentiableAt IExample21 𝓘(ℝ) f x)
    {Y : Π y : Example21M, TangentSpace IExample21 y} (hY : CMDiff ∞ (T% Y))
    (u : TangentSpace IExample21 x) :
    leviCivitaConnection IExample21 Example21M (f • Y) x u =
      f x • leviCivitaConnection IExample21 Example21M Y x u +
        mvfderiv IExample21 f x u • Y x := by
  have hleib := (leviCivitaConnection IExample21 Example21M).isCovariantDerivativeOn.leibniz
    (hY.contMDiffAt.mdifferentiableAt (by simp)) hf (Set.mem_univ x)
  exact congrArg (fun L ↦ L u) hleib

/-- `R(e₂, e₁) e₁ = κ e₂ + μ h(e₂)` (`solitons.tex:207`). -/
theorem curvatureTensor_example21_e2_e1_e1 (x : Example21M) :
    (leviCivitaConnection IExample21 Example21M).curvatureTensor x
        (example21E2 x) (example21E1 x) (example21E1 x) =
      example21Kappa x • example21E2 x +
        example21Mu x • example21Structure.hOp x (example21E2 x) := by
  have hx3 : example21X3 x ≠ 0 := example21X3_ne_zero x
  rw [(leviCivitaConnection IExample21 Example21M).curvatureTensor_apply x
      contMDiff_example21E2 contMDiff_example21E1 contMDiff_example21E1,
    curvatureOperator_apply]
  have hf1 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E1 y (example21E1 y)) = 0 :=
    funext covDeriv_example21E1_e1
  have hf2 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E1 y (example21E2 y)) =
      (fun y : Example21M ↦ -(1 + 1 / example21X3 y ^ 2)) • example21E3 :=
    funext covDeriv_example21E2_e1
  have hc : MDifferentiableAt IExample21 𝓘(ℝ) (fun _ : Example21M ↦ (1 : ℝ)) x :=
    mdifferentiableAt_const
  have hd2 : MDifferentiableAt IExample21 𝓘(ℝ)
      (fun y : Example21M ↦ -(1 + 1 / example21X3 y ^ 2)) x :=
    (hc.add (mdifferentiableAt_inv_pow_example21X3 2 x)).neg
  rw [hf1, hf2,
    (leviCivitaConnection IExample21 Example21M).isCovariantDerivativeOn.zero (Set.mem_univ x),
    zero_apply, zero_sub,
    covDeriv_smul_frame hd2 contMDiff_example21E3 (example21E1 x),
    mvfderiv_neg_one_add_inv_sq, mvfderiv_example21X3_e1, mul_zero, zero_smul, add_zero,
    covDeriv_example21E1_e3, mlieBracket_example21E2_e1, map_smul,
    covDeriv_example21E3_e1, example21H_e2, example21Kappa_apply, example21Mu_apply,
    smul_smul, smul_smul, smul_smul]
  rw [← neg_smul, ← sub_smul, ← add_smul]
  congr 1
  field_simp [hx3]
  ring

/-- `R(e₃, e₁) e₁ = κ e₃ + μ h(e₃)` (`solitons.tex:208`). -/
theorem curvatureTensor_example21_e3_e1_e1 (x : Example21M) :
    (leviCivitaConnection IExample21 Example21M).curvatureTensor x
        (example21E3 x) (example21E1 x) (example21E1 x) =
      example21Kappa x • example21E3 x +
        example21Mu x • example21Structure.hOp x (example21E3 x) := by
  have hx3 : example21X3 x ≠ 0 := example21X3_ne_zero x
  rw [(leviCivitaConnection IExample21 Example21M).curvatureTensor_apply x
      contMDiff_example21E3 contMDiff_example21E1 contMDiff_example21E1,
    curvatureOperator_apply]
  have hf1 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E1 y (example21E1 y)) = 0 :=
    funext covDeriv_example21E1_e1
  have hf3 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E1 y (example21E3 y)) =
      (fun y : Example21M ↦ 1 - 1 / example21X3 y ^ 2) • example21E2 :=
    funext covDeriv_example21E3_e1
  have hc : MDifferentiableAt IExample21 𝓘(ℝ) (fun _ : Example21M ↦ (1 : ℝ)) x :=
    mdifferentiableAt_const
  have hd3 : MDifferentiableAt IExample21 𝓘(ℝ)
      (fun y : Example21M ↦ 1 - 1 / example21X3 y ^ 2) x :=
    hc.sub (mdifferentiableAt_inv_pow_example21X3 2 x)
  rw [hf1, hf3,
    (leviCivitaConnection IExample21 Example21M).isCovariantDerivativeOn.zero (Set.mem_univ x),
    zero_apply, zero_sub,
    covDeriv_smul_frame hd3 contMDiff_example21E2 (example21E1 x),
    mvfderiv_one_sub_inv_sq, mvfderiv_example21X3_e1, mul_zero, zero_smul, add_zero,
    covDeriv_example21E1_e2, mlieBracket_example21E3_e1, map_zero, sub_zero,
    example21H_e3, example21Kappa_apply, example21Mu_apply, smul_smul, smul_smul]
  rw [← neg_smul, ← add_smul]
  congr 1
  field_simp [hx3]
  ring

/-- `R(e₂, e₃) e₁ = 0` (`solitons.tex:209`). -/
theorem curvatureTensor_example21_e2_e3_e1 (x : Example21M) :
    (leviCivitaConnection IExample21 Example21M).curvatureTensor x
        (example21E2 x) (example21E3 x) (example21E1 x) = 0 := by
  have hx3 : example21X3 x ≠ 0 := example21X3_ne_zero x
  rw [(leviCivitaConnection IExample21 Example21M).curvatureTensor_apply x
      contMDiff_example21E2 contMDiff_example21E3 contMDiff_example21E1,
    curvatureOperator_apply]
  have hf3 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E1 y (example21E3 y)) =
      (fun y : Example21M ↦ 1 - 1 / example21X3 y ^ 2) • example21E2 :=
    funext covDeriv_example21E3_e1
  have hf2 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E1 y (example21E2 y)) =
      (fun y : Example21M ↦ -(1 + 1 / example21X3 y ^ 2)) • example21E3 :=
    funext covDeriv_example21E2_e1
  have hc : MDifferentiableAt IExample21 𝓘(ℝ) (fun _ : Example21M ↦ (1 : ℝ)) x :=
    mdifferentiableAt_const
  have hd3 : MDifferentiableAt IExample21 𝓘(ℝ)
      (fun y : Example21M ↦ 1 - 1 / example21X3 y ^ 2) x :=
    hc.sub (mdifferentiableAt_inv_pow_example21X3 2 x)
  have hd2 : MDifferentiableAt IExample21 𝓘(ℝ)
      (fun y : Example21M ↦ -(1 + 1 / example21X3 y ^ 2)) x :=
    (hc.add (mdifferentiableAt_inv_pow_example21X3 2 x)).neg
  rw [hf3, hf2,
    covDeriv_smul_frame hd3 contMDiff_example21E2 (example21E2 x),
    covDeriv_smul_frame hd2 contMDiff_example21E3 (example21E3 x),
    mvfderiv_one_sub_inv_sq, mvfderiv_example21X3_e2, covDeriv_example21E2_e2, smul_zero, zero_add,
    mvfderiv_neg_one_add_inv_sq, mvfderiv_example21X3_e3, mul_zero, zero_smul, add_zero,
    covDeriv_example21E3_e3, mlieBracket_example21E2_e3, map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, covDeriv_example21E1_e1, covDeriv_example21E3_e1,
    smul_zero, zero_add, smul_smul, smul_smul]
  rw [← sub_smul, ← sub_smul]
  have hcoef : (2 / example21X3 x ^ 3) * (-1 / example21X3 x ^ 2) -
      -(1 + 1 / example21X3 x ^ 2) * (1 / example21X3 x ^ 3) -
      1 / example21X3 x ^ 3 * (1 - 1 / example21X3 x ^ 2) = 0 := by
    field_simp [hx3]
    ring
  rw [hcoef, zero_smul]

/-- `R(e₂, e₃) e₃ = (-3 + 2 / x₃² + 1 / x₃⁴ + 2 / x₃⁶) e₂` (giving `K₂₃`, `solitons.tex:212`). -/
theorem curvatureTensor_example21_e2_e3_e3 (x : Example21M) :
    (leviCivitaConnection IExample21 Example21M).curvatureTensor x
        (example21E2 x) (example21E3 x) (example21E3 x) =
      (-3 + 2 / example21X3 x ^ 2 + 1 / example21X3 x ^ 4 + 2 / example21X3 x ^ 6) •
        example21E2 x := by
  have hx3 : example21X3 x ≠ 0 := example21X3_ne_zero x
  rw [(leviCivitaConnection IExample21 Example21M).curvatureTensor_apply x
      contMDiff_example21E2 contMDiff_example21E3 contMDiff_example21E3,
    curvatureOperator_apply]
  have hf3 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E3 y (example21E3 y)) =
      (fun y : Example21M ↦ 1 / example21X3 y ^ 3) • example21E2 :=
    funext covDeriv_example21E3_e3
  have hf2 : (fun y : Example21M ↦
      leviCivitaConnection IExample21 Example21M example21E3 y (example21E2 y)) =
      (fun y : Example21M ↦ 1 + 1 / example21X3 y ^ 2) • example21E1 :=
    funext covDeriv_example21E2_e3
  have hc : MDifferentiableAt IExample21 𝓘(ℝ) (fun _ : Example21M ↦ (1 : ℝ)) x :=
    mdifferentiableAt_const
  have hd3 : MDifferentiableAt IExample21 𝓘(ℝ)
      (fun y : Example21M ↦ 1 / example21X3 y ^ 3) x :=
    mdifferentiableAt_inv_pow_example21X3 3 x
  have hd2 : MDifferentiableAt IExample21 𝓘(ℝ)
      (fun y : Example21M ↦ 1 + 1 / example21X3 y ^ 2) x :=
    hc.add (mdifferentiableAt_inv_pow_example21X3 2 x)
  rw [hf3, hf2,
    covDeriv_smul_frame hd3 contMDiff_example21E2 (example21E2 x),
    covDeriv_smul_frame hd2 contMDiff_example21E1 (example21E3 x),
    mvfderiv_inv_pow_example21X3 3 x (example21E2 x), mvfderiv_example21X3_e2,
    covDeriv_example21E2_e2, smul_zero, zero_add,
    mvfderiv_one_add_inv_sq, mvfderiv_example21X3_e3, mul_zero, zero_smul, add_zero,
    covDeriv_example21E3_e1, mlieBracket_example21E2_e3, map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, covDeriv_example21E1_e3, covDeriv_example21E3_e3,
    smul_smul, smul_smul, smul_smul]
  rw [← add_smul, ← sub_smul, ← sub_smul]
  congr 1
  field_simp [hx3]
  ring

/-- Full curvature formula along `ξ` (`solitons.tex:211`):
`R(u, v) ξ = κ (η(v) u - η(u) v) + μ (η(v) h u - η(u) h v)`. -/
theorem curvatureTensor_example21_ξ (x : Example21M) (u v : TangentSpace IExample21 x) :
    (leviCivitaConnection IExample21 Example21M).curvatureTensor x u v
        (example21Structure.ξ x) =
      example21Kappa x •
          (example21Structure.η x v • u - example21Structure.η x u • v) +
        example21Mu x •
          (example21Structure.η x v • example21Structure.hOp x u -
            example21Structure.η x u • example21Structure.hOp x v) := by
  have hξ : example21Structure.ξ x = example21E1 x := example21Structure_ξ x
  have h11 : (leviCivitaConnection IExample21 Example21M).curvatureTensor x
      (example21E1 x) (example21E1 x) (example21E1 x) = 0 := by
    simp [CovariantDerivative.curvatureTensor_self]
  have h22 : (leviCivitaConnection IExample21 Example21M).curvatureTensor x
      (example21E2 x) (example21E2 x) (example21E1 x) = 0 := by
    simp [CovariantDerivative.curvatureTensor_self]
  have h33 : (leviCivitaConnection IExample21 Example21M).curvatureTensor x
      (example21E3 x) (example21E3 x) (example21E1 x) = 0 := by
    simp [CovariantDerivative.curvatureTensor_self]
  have h12 : (leviCivitaConnection IExample21 Example21M).curvatureTensor x
      (example21E1 x) (example21E2 x) (example21E1 x) =
      -(example21Kappa x • example21E2 x +
        example21Mu x • example21Structure.hOp x (example21E2 x)) := by
    rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
      curvatureTensor_example21_e2_e1_e1]
  have h13 : (leviCivitaConnection IExample21 Example21M).curvatureTensor x
      (example21E1 x) (example21E3 x) (example21E1 x) =
      -(example21Kappa x • example21E3 x +
        example21Mu x • example21Structure.hOp x (example21E3 x)) := by
    rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
      curvatureTensor_example21_e3_e1_e1]
  have h32 : (leviCivitaConnection IExample21 Example21M).curvatureTensor x
      (example21E3 x) (example21E2 x) (example21E1 x) = 0 := by
    rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
      curvatureTensor_example21_e2_e3_e1, neg_zero]
  rw [hξ]
  conv_lhs =>
    rw [example21_frame_expansion x u]
    arg 1; arg 1; arg 2
  conv_lhs =>
    rw [example21_frame_expansion x v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h11, h22, h33, h12, h13, h32,
    curvatureTensor_example21_e2_e1_e1, curvatureTensor_example21_e3_e1_e1,
    curvatureTensor_example21_e2_e3_e1]
  conv_rhs =>
    rw [example21_frame_expansion x u, example21_frame_expansion x v]
  simp only [example21Structure_η, map_add, map_smul,
    example21Theta1_e1, example21Theta1_e2, example21Theta1_e3,
    example21H_e1, example21H_e2, example21H_e3]
  module

end CurvatureAndFunctions

end Papers.arxiv_2303_10159

end
