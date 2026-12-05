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

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.AlmostKenmotsu
public import PaperLib.Geometry.Contact.Sasakian
public import Papers.arxiv_2303_10159.Example21
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Example 2.1: Lie Brackets, Levi-Civita Connection, and Contact Metric Structure

Formalization of the Lie brackets (`solitons.tex:190`), Levi-Civita covariant derivatives
(`solitons.tex:202–205`), contact metric property (`dη = Φ`, `solitons.tex:191–195`), and
canonical adapted tensor `h = (1 / 2) 𝓛_ξ φ` (`example21Structure.hOp`, `solitons.tex:206`) on
`Example21M = {(x₁, x₂, x₃) ∈ ℝ³ | x₃ ≠ 0}`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2303_10159

/-! ### 1. Lie Brackets of the Orthonormal Frame and Coordinate Derivatives (`solitons.tex:190`) -/

section LieBrackets

private theorem fderiv_ambE1Vec (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) p =
      0 := by
  simp

private theorem hasFDerivAt_smul_const {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hf : HasFDerivAt f f' p) (c : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q ↦ f q • c) (f'.smulRight c) p := by
  convert hf.smul (hasFDerivAt_const c p) using 1
  ext v; simp

private theorem fderiv_ambE2Vec_apply (p v : EuclideanSpace ℝ (Fin 3)) (hp : p 2 ≠ 0) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦
        (!₂[-2 * q 1 * q 2, 2 * q 0 / q 2 ^ 3, -1 / q 2 ^ 2] : EuclideanSpace ℝ (Fin 3))) p v =
      (-2 * p 2 * v 1 - 2 * p 1 * v 2) • !₂[1, 0, 0] +
      ((2 * v 0 * p 2 ^ 3 - 2 * p 0 * (3 * p 2 ^ 2 * v 2)) / (p 2 ^ 3) ^ 2) • !₂[0, 1, 0] +
      ((2 * p 2 * v 2) / (p 2 ^ 2) ^ 2) • !₂[0, 0, 1] := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := p)
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := p)
  have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)
  have h0 := (hc1.const_mul (-2 : ℝ)).mul hc2
  change HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ -2 * q 1 * q 2) _ p at h0
  have hinv3 := (((hasDerivAt_id (p 2)).pow 3).inv (pow_ne_zero 3 hp)).comp_hasFDerivAt p hc2
  have hinv2 := (((hasDerivAt_id (p 2)).pow 2).inv (pow_ne_zero 2 hp)).comp_hasFDerivAt p hc2
  have h1 := (hc0.const_mul (2 : ℝ)).mul hinv3
  change HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (2 * q 0) * (q 2 ^ 3)⁻¹) _ p at h1
  have h2 := hinv2.const_mul (-1 : ℝ)
  change HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (-1 : ℝ) * (q 2 ^ 2)⁻¹) _ p at h2
  have hvec : (((fun q : EuclideanSpace ℝ (Fin 3) ↦ (-2 * q 1 * q 2) • !₂[1, 0, 0]) +
      (fun q ↦ ((2 * q 0) * (q 2 ^ 3)⁻¹) • !₂[0, 1, 0])) +
      (fun q ↦ ((-1 : ℝ) * (q 2 ^ 2)⁻¹) • !₂[0, 0, 1])) =
      fun q : EuclideanSpace ℝ (Fin 3) ↦
        (!₂[-2 * q 1 * q 2, 2 * q 0 / q 2 ^ 3, -1 / q 2 ^ 2] : EuclideanSpace ℝ (Fin 3)) := by
    funext q; ext i; fin_cases i <;> simp [div_eq_mul_inv]
  have hd := ((hasFDerivAt_smul_const h0 !₂[1, 0, 0]).add
    (hasFDerivAt_smul_const h1 !₂[0, 1, 0])).add
    (hasFDerivAt_smul_const h2 !₂[0, 0, 1])
  rw [hvec] at hd
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Nat.cast_ofNat]
  ext i
  fin_cases i
  · simp; ring
  · simp; field_simp [hp]; ring
  · simp; field_simp [hp]

private theorem fderiv_ambE3Vec_apply (p v : EuclideanSpace ℝ (Fin 3)) (hp : p 2 ≠ 0) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦
        (!₂[0, 1 / q 2, 0] : EuclideanSpace ℝ (Fin 3))) p v =
      (-v 2 / p 2 ^ 2) • !₂[0, 1, 0] := by
  have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)
  have h1 := (hasDerivAt_inv hp).comp_hasFDerivAt p hc2
  change HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 2)⁻¹) _ p at h1
  have hvec : (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 2)⁻¹ • !₂[0, 1, 0]) =
      fun q : EuclideanSpace ℝ (Fin 3) ↦ (!₂[0, 1 / q 2, 0] : EuclideanSpace ℝ (Fin 3)) := by
    funext q; ext i; fin_cases i <;> simp [div_eq_mul_inv]
  have hd := hasFDerivAt_smul_const h1 !₂[0, 1, 0]
  rw [hvec] at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ext i
  fin_cases i
  · simp
  · simp [div_eq_mul_inv]; ring
  · simp

private theorem example21_mlieBracket_pullback
    {V W : ∀ y : EuclideanSpace ℝ (Fin 3), TangentSpace IExample21 y}
    {V' W' : ∀ x : Example21M, TangentSpace IExample21 x}
    (hVp : mpullback IExample21 IExample21 Subtype.val V = V')
    (hWp : mpullback IExample21 IExample21 Subtype.val W = W')
    {x : Example21M} (hV : MDiffAt (T% V) x.1) (hW : MDiffAt (T% W) x.1) :
    example21TangentEquiv x (mlieBracket IExample21 V' W' x) =
      fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (W y)) x.1
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (V x.1)) -
        fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (V y)) x.1
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (W x.1)) := by
  have hmp := VectorField.mpullback_mlieBracket (I := IExample21) (I' := IExample21)
    (f := (Subtype.val : Example21M → EuclideanSpace ℝ (Fin 3)))
    hV hW (contMDiff_subtype_val (I := IExample21) (U := Example21M) (n := ∞) x)
    (by simp)
  rw [hVp, hWp] at hmp
  rw [← hmp, mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv,
    example21TangentEquiv_def, ContinuousLinearEquiv.trans_apply]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      ((tangentSpaceOpenEquiv (I := IExample21) x)
        ((tangentSpaceOpenEquiv (I := IExample21) x).symm (mlieBracket IExample21 V W x.1))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, VectorField.mlieBracket_eq_lieBracket]
  simp only [NormedSpace.fromTangentSpace_apply]
  rfl

/-- `[e₁, e₂] = (2 / x₃²) e₃` (`solitons.tex:190`). -/
@[simp] theorem mlieBracket_example21E1_e2 (x : Example21M) :
    mlieBracket IExample21 example21E1 example21E2 x =
      (2 / example21X3 x ^ 2) • example21E3 x := by
  have hx3 : x.1 2 ≠ 0 := example21X3_apply x ▸ example21X3_ne_zero x
  apply (example21TangentEquiv x).injective
  rw [example21_mlieBracket_pullback mpullback_ambE1 mpullback_ambE2
    (contMDiff_ambE1.mdifferentiable (by simp) x.1)
    ((contMDiffAt_ambE2 x.1 hx3).mdifferentiableAt (by simp))]
  simp only [fromTangentSpace_ambE1, fromTangentSpace_ambE2]
  rw [fderiv_ambE1Vec, zero_apply, sub_zero, fderiv_ambE2Vec_apply x.1 !₂[1, 0, 0] hx3]
  simp only [map_smul, example21TangentEquiv_e3]
  ext i
  fin_cases i
  · simp
  · simp; field_simp [hx3]
  · simp

/-- `[e₂, e₃] = 2 e₁ + (1 / x₃³) e₃` (`solitons.tex:190`). -/
@[simp] theorem mlieBracket_example21E2_e3 (x : Example21M) :
    mlieBracket IExample21 example21E2 example21E3 x =
      (2 : ℝ) • example21E1 x + (1 / example21X3 x ^ 3) • example21E3 x := by
  have hx3 : x.1 2 ≠ 0 := example21X3_apply x ▸ example21X3_ne_zero x
  apply (example21TangentEquiv x).injective
  rw [example21_mlieBracket_pullback mpullback_ambE2 mpullback_ambE3
    ((contMDiffAt_ambE2 x.1 hx3).mdifferentiableAt (by simp))
    ((contMDiffAt_ambE3 x.1 hx3).mdifferentiableAt (by simp))]
  simp only [fromTangentSpace_ambE2, fromTangentSpace_ambE3]
  rw [fderiv_ambE3Vec_apply x.1 !₂[-2 * x.1 1 * x.1 2, 2 * x.1 0 / x.1 2 ^ 3, -1 / x.1 2 ^ 2] hx3,
    fderiv_ambE2Vec_apply x.1 !₂[0, 1 / x.1 2, 0] hx3]
  simp only [map_add, map_smul, example21TangentEquiv_e1, example21TangentEquiv_e3]
  ext i
  fin_cases i
  · simp; field_simp [hx3]
  · simp; field_simp [hx3]
  · simp

/-- `[e₃, e₁] = 0` (`solitons.tex:190`). -/
@[simp] theorem mlieBracket_example21E3_e1 (x : Example21M) :
    mlieBracket IExample21 example21E3 example21E1 x = 0 := by
  have hx3 : x.1 2 ≠ 0 := example21X3_apply x ▸ example21X3_ne_zero x
  apply (example21TangentEquiv x).injective
  rw [example21_mlieBracket_pullback mpullback_ambE3 mpullback_ambE1
    ((contMDiffAt_ambE3 x.1 hx3).mdifferentiableAt (by simp))
    (contMDiff_ambE1.mdifferentiable (by simp) x.1)]
  simp only [fromTangentSpace_ambE3, fromTangentSpace_ambE1]
  rw [fderiv_ambE1Vec, zero_apply, zero_sub, fderiv_ambE3Vec_apply x.1 !₂[1, 0, 0] hx3]
  ext i
  fin_cases i <;> simp

@[simp] theorem mlieBracket_example21E2_e1 (x : Example21M) :
    mlieBracket IExample21 example21E2 example21E1 x =
      -(2 / example21X3 x ^ 2) • example21E3 x := by
  rw [mlieBracket_swap_apply, mlieBracket_example21E1_e2, neg_smul]

@[simp] theorem mlieBracket_example21E3_e2 (x : Example21M) :
    mlieBracket IExample21 example21E3 example21E2 x =
      -((2 : ℝ) • example21E1 x + (1 / example21X3 x ^ 3) • example21E3 x) := by
  rw [mlieBracket_swap_apply, mlieBracket_example21E2_e3]

@[simp] theorem mlieBracket_example21E1_e3 (x : Example21M) :
    mlieBracket IExample21 example21E1 example21E3 x = 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_example21E3_e1, neg_zero]

private theorem mlieBracket_self_example21
    (X : Π x : Example21M, TangentSpace IExample21 x) (x : Example21M) :
    mlieBracket IExample21 X X x = 0 := by
  have hs := mlieBracket_swap_apply (I := IExample21) (V := X) (W := X) (x := x)
  linear_combination (norm := module) (2⁻¹ : ℝ) • hs

/-- Directional derivative `e₁(x₃) = 0`. -/
theorem mvfderiv_example21X3_e1 (x : Example21M) :
    mvfderiv IExample21 example21X3 x (example21E1 x) = 0 := by
  rw [mvfderiv_example21X3_apply]; simp

/-- Directional derivative `e₂(x₃) = -1 / x₃²`. -/
theorem mvfderiv_example21X3_e2 (x : Example21M) :
    mvfderiv IExample21 example21X3 x (example21E2 x) = -1 / example21X3 x ^ 2 := by
  rw [mvfderiv_example21X3_apply]; simp

/-- Directional derivative `e₃(x₃) = 0`. -/
theorem mvfderiv_example21X3_e3 (x : Example21M) :
    mvfderiv IExample21 example21X3 x (example21E3 x) = 0 := by
  rw [mvfderiv_example21X3_apply]; simp

end LieBrackets

/-! ### 2. Levi-Civita Covariant Derivatives of `{e₁, e₂, e₃}` (`solitons.tex:202–205`) -/

section FrameCovariantDerivatives

@[simp] private theorem norm_example21E1 (x : Example21M) : ‖example21E1 x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_example21E1_self]

@[simp] private theorem norm_example21E2 (x : Example21M) : ‖example21E2 x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_example21E2_self]

@[simp] private theorem norm_example21E3 (x : Example21M) : ‖example21E3 x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_example21E3_self]

private theorem two_inner_leviCivita_frame
    {X Y Z : Π x : Example21M, TangentSpace IExample21 x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {cYZ cZX cXY : ℝ}
    (hYZ : ∀ y, inner ℝ (Y y) (Z y) = cYZ)
    (hZX : ∀ y, inner ℝ (Z y) (X y) = cZX)
    (hXY : ∀ y, inner ℝ (X y) (Y y) = cXY)
    (x : Example21M) :
    2 * inner ℝ (leviCivitaConnection IExample21 Example21M Y x (X x)) (Z x) =
      inner ℝ (mlieBracket IExample21 X Y x) (Z x) -
        inner ℝ (mlieBracket IExample21 X Z x) (Y x) -
        inner ℝ (mlieBracket IExample21 Y Z x) (X x) := by
  rw [two_inner_leviCivitaConnection_eq_koszul
      (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp))
      (hZ.contMDiffAt.mdifferentiableAt (by simp)),
    TauCeti.Manifold.koszul_apply]
  have f1 : (fun y ↦ inner ℝ (Y y) (Z y)) = fun _ ↦ cYZ := funext hYZ
  have f2 : (fun y ↦ inner ℝ (Z y) (X y)) = fun _ ↦ cZX := funext hZX
  have f3 : (fun y ↦ inner ℝ (X y) (Y y)) = fun _ ↦ cXY := funext hXY
  rw [f1, f2, f3, mvfderiv_const, mvfderiv_const, mvfderiv_const]
  simp

private theorem leviCivita_frame_koszul
    {X Y : Π x : Example21M, TangentSpace IExample21 x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {cXY cY1 c1X cY2 c2X cY3 c3X : ℝ}
    (hXY : ∀ y, inner ℝ (X y) (Y y) = cXY)
    (hY1 : ∀ y, inner ℝ (Y y) (example21E1 y) = cY1)
    (h1X : ∀ y, inner ℝ (example21E1 y) (X y) = c1X)
    (hY2 : ∀ y, inner ℝ (Y y) (example21E2 y) = cY2)
    (h2X : ∀ y, inner ℝ (example21E2 y) (X y) = c2X)
    (hY3 : ∀ y, inner ℝ (Y y) (example21E3 y) = cY3)
    (h3X : ∀ y, inner ℝ (example21E3 y) (X y) = c3X)
    (x : Example21M) {a1 a2 a3 : ℝ}
    (ha1 : inner ℝ (mlieBracket IExample21 X Y x) (example21E1 x) -
      inner ℝ (mlieBracket IExample21 X example21E1 x) (Y x) -
      inner ℝ (mlieBracket IExample21 Y example21E1 x) (X x) = 2 * a1)
    (ha2 : inner ℝ (mlieBracket IExample21 X Y x) (example21E2 x) -
      inner ℝ (mlieBracket IExample21 X example21E2 x) (Y x) -
      inner ℝ (mlieBracket IExample21 Y example21E2 x) (X x) = 2 * a2)
    (ha3 : inner ℝ (mlieBracket IExample21 X Y x) (example21E3 x) -
      inner ℝ (mlieBracket IExample21 X example21E3 x) (Y x) -
      inner ℝ (mlieBracket IExample21 Y example21E3 x) (X x) = 2 * a3) :
    leviCivitaConnection IExample21 Example21M Y x (X x) =
      a1 • example21E1 x + a2 • example21E2 x + a3 • example21E3 x := by
  have hk1 := two_inner_leviCivita_frame hX hY contMDiff_example21E1 hY1 h1X hXY x
  have hk2 := two_inner_leviCivita_frame hX hY contMDiff_example21E2 hY2 h2X hXY x
  have hk3 := two_inner_leviCivita_frame hX hY contMDiff_example21E3 hY3 h3X hXY x
  have ht1 : example21Theta1 x (leviCivitaConnection IExample21 Example21M Y x (X x)) = a1 := by
    rw [← inner_example21E1_right]; linarith
  have ht2 : example21Theta2 x (leviCivitaConnection IExample21 Example21M Y x (X x)) = a2 := by
    rw [← inner_example21E2_right]; linarith
  have ht3 : example21Theta3 x (leviCivitaConnection IExample21 Example21M Y x (X x)) = a3 := by
    rw [← inner_example21E3_right]; linarith
  rw [example21_frame_expansion x (leviCivitaConnection IExample21 Example21M Y x (X x)),
    ht1, ht2, ht3]

/-- `∇_{e₁} e₁ = 0`. -/
theorem covDeriv_example21E1_e1 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E1 x (example21E1 x) = 0 := by
  have hk := leviCivita_frame_koszul contMDiff_example21E1 contMDiff_example21E1
    inner_example21E1_self inner_example21E1_self inner_example21E1_self
    inner_example21E1_e2 inner_example21E2_e1 inner_example21E1_e3 inner_example21E3_e1 x
    (a1 := 0) (a2 := 0) (a3 := 0)
    (by rw [mlieBracket_self_example21]; simp)
    (by rw [mlieBracket_self_example21]; simp)
    (by rw [mlieBracket_self_example21]; simp)
  rw [hk]; module

/-- `∇_{e₂} e₁ = -(1 + 1 / x₃²) e₃` (`solitons.tex:202`). -/
theorem covDeriv_example21E2_e1 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E1 x (example21E2 x) =
      -(1 + 1 / example21X3 x ^ 2) • example21E3 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E2 contMDiff_example21E1
    inner_example21E2_e1 inner_example21E1_self inner_example21E1_e2
    inner_example21E1_e2 inner_example21E2_self inner_example21E1_e3 inner_example21E3_e2 x
    (a1 := 0) (a2 := 0) (a3 := -(1 + 1 / example21X3 x ^ 2))
    (by rw [mlieBracket_self_example21]; simp)
    (by rw [mlieBracket_self_example21]; simp)
    (by simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
  rw [hk]; module

/-- `∇_{e₃} e₁ = (1 - 1 / x₃²) e₂` (`solitons.tex:202`). -/
theorem covDeriv_example21E3_e1 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E1 x (example21E3 x) =
      (1 - 1 / example21X3 x ^ 2) • example21E2 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E3 contMDiff_example21E1
    inner_example21E3_e1 inner_example21E1_self inner_example21E1_e3
    inner_example21E1_e2 inner_example21E2_e3 inner_example21E1_e3 inner_example21E3_self x
    (a1 := 0) (a2 := 1 - 1 / example21X3 x ^ 2) (a3 := 0)
    (by rw [mlieBracket_self_example21]; simp)
    (by simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
    (by rw [mlieBracket_self_example21]; simp)
  rw [hk]; module

/-- `∇_{e₁} e₂ = (-1 + 1 / x₃²) e₃` (`solitons.tex:203`). -/
theorem covDeriv_example21E1_e2 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E2 x (example21E1 x) =
      (-1 + 1 / example21X3 x ^ 2) • example21E3 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E1 contMDiff_example21E2
    inner_example21E1_e2 inner_example21E2_e1 inner_example21E1_self
    inner_example21E2_self inner_example21E2_e1 inner_example21E2_e3 inner_example21E3_e1 x
    (a1 := 0) (a2 := 0) (a3 := -1 + 1 / example21X3 x ^ 2)
    (by rw [mlieBracket_self_example21]; simp)
    (by rw [mlieBracket_self_example21]; simp)
    (by simp [inner_smul_left, inner_add_left]; ring)
  rw [hk]; module

/-- `∇_{e₁} e₃ = (1 - 1 / x₃²) e₂` (`solitons.tex:203`). -/
theorem covDeriv_example21E1_e3 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E3 x (example21E1 x) =
      (1 - 1 / example21X3 x ^ 2) • example21E2 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E1 contMDiff_example21E3
    inner_example21E1_e3 inner_example21E3_e1 inner_example21E1_self
    inner_example21E3_e2 inner_example21E2_e1 inner_example21E3_self inner_example21E3_e1 x
    (a1 := 0) (a2 := 1 - 1 / example21X3 x ^ 2) (a3 := 0)
    (by rw [mlieBracket_self_example21]; simp)
    (by simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
    (by rw [mlieBracket_self_example21]; simp)
  rw [hk]; module

/-- `∇_{e₂} e₂ = 0` (`solitons.tex:204`). -/
theorem covDeriv_example21E2_e2 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E2 x (example21E2 x) = 0 := by
  have hk := leviCivita_frame_koszul contMDiff_example21E2 contMDiff_example21E2
    inner_example21E2_self inner_example21E2_e1 inner_example21E1_e2
    inner_example21E2_self inner_example21E2_self inner_example21E2_e3 inner_example21E3_e2 x
    (a1 := 0) (a2 := 0) (a3 := 0)
    (by rw [mlieBracket_self_example21]; simp [inner_neg_left, inner_smul_left])
    (by rw [mlieBracket_self_example21]; simp)
    (by rw [mlieBracket_self_example21]; simp [inner_add_left, inner_smul_left])
  rw [hk]; module

/-- `∇_{e₂} e₃ = (1 + 1 / x₃²) e₁` (`solitons.tex:204`). -/
theorem covDeriv_example21E2_e3 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E3 x (example21E2 x) =
      (1 + 1 / example21X3 x ^ 2) • example21E1 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E2 contMDiff_example21E3
    inner_example21E2_e3 inner_example21E3_e1 inner_example21E1_e2
    inner_example21E3_e2 inner_example21E2_self inner_example21E3_self inner_example21E3_e2 x
    (a1 := 1 + 1 / example21X3 x ^ 2) (a2 := 0) (a3 := 0)
    (by simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
    (by rw [mlieBracket_self_example21]; simp [inner_add_left, inner_smul_left])
    (by rw [mlieBracket_self_example21]; simp [inner_add_left, inner_smul_left])
  rw [hk]; module

/-- `∇_{e₃} e₂ = (-1 + 1 / x₃²) e₁ - (1 / x₃³) e₃` (`solitons.tex:205`). -/
theorem covDeriv_example21E3_e2 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E2 x (example21E3 x) =
      (-1 + 1 / example21X3 x ^ 2) • example21E1 x -
        (1 / example21X3 x ^ 3) • example21E3 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E3 contMDiff_example21E2
    inner_example21E3_e2 inner_example21E2_e1 inner_example21E1_e3
    inner_example21E2_self inner_example21E2_e3 inner_example21E2_e3 inner_example21E3_self x
    (a1 := -1 + 1 / example21X3 x ^ 2) (a2 := 0) (a3 := -(1 / example21X3 x ^ 3))
    (by simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
    (by rw [mlieBracket_self_example21]; simp [inner_neg_left, inner_smul_left, inner_add_left])
    (by
      rw [mlieBracket_self_example21]
      simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
  rw [hk]; module

/-- `∇_{e₃} e₃ = (1 / x₃³) e₂` (`solitons.tex:205`). -/
theorem covDeriv_example21E3_e3 (x : Example21M) :
    leviCivitaConnection IExample21 Example21M example21E3 x (example21E3 x) =
      (1 / example21X3 x ^ 3) • example21E2 x := by
  have hk := leviCivita_frame_koszul contMDiff_example21E3 contMDiff_example21E3
    inner_example21E3_self inner_example21E3_e1 inner_example21E1_e3
    inner_example21E3_e2 inner_example21E2_e3 inner_example21E3_self inner_example21E3_self x
    (a1 := 0) (a2 := 1 / example21X3 x ^ 3) (a3 := 0)
    (by rw [mlieBracket_self_example21]; simp)
    (by
      rw [mlieBracket_self_example21]
      simp [inner_neg_left, inner_smul_left, inner_add_left]; ring)
    (by rw [mlieBracket_self_example21]; simp)
  rw [hk]; module

end FrameCovariantDerivatives

/-! ### 3. Contact Metric Property (`dη = Φ`, `η ∧ dη ≠ 0`, `solitons.tex:191–195`) -/

section ContactMetricProperty

/-- General formula for `∇_u ξ` at any `x : Example21M` and `u : T_x M`. -/
theorem covDeriv_example21_ξ (x : Example21M) (u : TangentSpace IExample21 x) :
    leviCivitaConnection IExample21 Example21M example21Structure.ξ x u =
      (-(1 + 1 / example21X3 x ^ 2) * example21Theta2 x u) • example21E3 x +
        ((1 - 1 / example21X3 x ^ 2) * example21Theta3 x u) • example21E2 x := by
  have hξ : example21Structure.ξ = example21E1 := funext example21Structure_ξ
  rw [hξ]
  conv_lhs => rw [example21_frame_expansion x u]
  simp only [map_add, map_smul, covDeriv_example21E1_e1, covDeriv_example21E2_e1,
    covDeriv_example21E3_e1, smul_zero, zero_add, smul_smul]
  module

/-- `example21Structure` is a contact metric structure (`dη = Φ`, `solitons.tex:191–195`). -/
theorem example21Structure_isContactMetric : example21Structure.IsContactMetric := by
  rw [example21Structure.isContactMetric_iff_twoDEta]
  intro X Y hX hY x
  rw [example21Structure.twoDEta_eq_covDerivEta hX hY x,
    example21Structure.covDerivEta_eq_inner_covDeriv_ξ X hY x,
    example21Structure.covDerivEta_eq_inner_covDeriv_ξ Y hX x,
    TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm_def,
    example21Structure_φ, example21Phi_apply,
    covDeriv_example21_ξ x (X x), covDeriv_example21_ξ x (Y x),
    inner_example21_eq, inner_example21_eq, inner_example21_eq]
  simp only [map_add, map_sub, map_smul, example21Theta1_e2, example21Theta1_e3,
    example21Theta2_e2, example21Theta2_e3, example21Theta3_e2, example21Theta3_e3, smul_eq_mul]
  ring

/-- `dη(e₂, e₃) = -1` everywhere on `Example21M`, witnessing `η ∧ dη ≠ 0` (`solitons.tex:191`). -/
@[simp] theorem example21Structure_extDerivEta_e2_e3 (x : Example21M) :
    example21Structure.extDerivEta example21E2 example21E3 x = -1 := by
  rw [example21Structure_isContactMetric contMDiff_example21E2 contMDiff_example21E3 x,
    TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm_def]
  simp [inner_neg_right]

/-- `dη(e₂, e₃) ≠ 0` everywhere on `Example21M`, witnessing that `η` is a contact form. -/
theorem example21Structure_extDerivEta_e2_e3_ne_zero (x : Example21M) :
    example21Structure.extDerivEta example21E2 example21E3 x ≠ 0 := by
  rw [example21Structure_extDerivEta_e2_e3]
  norm_num

end ContactMetricProperty

/-! ### 4. The Adapted Tensor `h = (1 / 2) 𝓛_ξ φ` (`solitons.tex:206`) -/

section AdaptedTensorH

/-- `h e₁ = 0` (`solitons.tex:206`). -/
@[simp] theorem example21H_e1 (x : Example21M) :
    example21Structure.hOp x (example21E1 x) = 0 := by
  rw [example21Structure.hOp_apply_eq_one_half_nijenhuisThree contMDiff_example21E1 x,
    TauCeti.Manifold.AlmostContactMetricStructure.nijenhuisThree_def]
  have hξ : example21Structure.ξ = example21E1 := funext example21Structure_ξ
  have hφ1 : (fun y ↦ example21Structure.φ y (example21E1 y)) = 0 :=
    funext fun y ↦ by simp
  rw [hξ, hφ1, mlieBracket_zero_right, mlieBracket_self_example21, map_zero]
  simp

/-- `h e₂ = (1 / x₃²) e₂` (`solitons.tex:206`). -/
@[simp] theorem example21H_e2 (x : Example21M) :
    example21Structure.hOp x (example21E2 x) =
      (1 / example21X3 x ^ 2) • example21E2 x := by
  rw [example21Structure.hOp_apply_eq_one_half_nijenhuisThree contMDiff_example21E2 x,
    TauCeti.Manifold.AlmostContactMetricStructure.nijenhuisThree_def]
  have hξ : example21Structure.ξ = example21E1 := funext example21Structure_ξ
  have hφ2 : (fun y ↦ example21Structure.φ y (example21E2 y)) = example21E3 :=
    funext fun y ↦ by simp
  rw [hξ, hφ2, mlieBracket_example21E1_e3, mlieBracket_example21E1_e2,
    example21Structure_φ, map_smul, example21Phi_e3, smul_neg, zero_sub, neg_neg, smul_smul]
  congr 1
  ring

/-- `h e₃ = -(1 / x₃²) e₃` (`solitons.tex:206`). -/
@[simp] theorem example21H_e3 (x : Example21M) :
    example21Structure.hOp x (example21E3 x) =
      -(1 / example21X3 x ^ 2) • example21E3 x := by
  rw [example21Structure.hOp_apply_eq_one_half_nijenhuisThree contMDiff_example21E3 x,
    TauCeti.Manifold.AlmostContactMetricStructure.nijenhuisThree_def]
  have hξ : example21Structure.ξ = example21E1 := funext example21Structure_ξ
  have hφ3 : (fun y ↦ example21Structure.φ y (example21E3 y)) = -example21E2 :=
    funext fun y ↦ by simp
  rw [hξ, hφ3, mlieBracket_neg_right, mlieBracket_example21E1_e2,
    mlieBracket_example21E1_e3, map_zero, sub_zero, smul_neg, smul_smul, ← neg_smul]
  congr 1
  ring

end AdaptedTensorH

end Papers.arxiv_2303_10159

end
