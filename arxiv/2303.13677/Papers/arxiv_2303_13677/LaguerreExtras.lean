module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2303_13677.EuclideanLaguerre
public import Papers.arxiv_2303_13677.HermitianModel
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.SurfaceTheory
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Contact Recovery, Full Origin-Fixing Isometries, and Gauss Map Formulas in `I^3`

This module completes Section 2.2 and Section 3.1 remarks of
`spinorI3.tex` (`arXiv:2303.13677`):

- `isLegendreContactI_recovered` and
  `minkowskiInner_fderiv_recovered_eq_zero_of_isLegendreContactI`:
  abstract recovery of `x = L ∩ I^3` and `g = G ∩ Π` from any non-degenerate differentiable
  contact map `L : U → Z` (`Assumption 2.5` and `\label{lemm:lightlikeGauss}`).
- `fullOriginIsometriesI`, `isoRot`, `isoReflect`: full `O(3, 1)` origin-fixing isometries of
  `I^3` together with explicit planar rotations `isoRot θ ∈ originIsometriesI` (realized via
  `mkSU101 (θ / 2) 0 0`) and horizontal mirror reflection `isoReflect`.
- `isoUnitNormalOfImmersion`: the unit normal `ν = π_I(g) = g_I` from Section 2.2/3.1, with
  `dg = dν` and `L = -⟨x_u, ν_u⟩`, `M = -⟨x_u, ν_v⟩ = -⟨x_v, ν_u⟩`, `N = -⟨x_v, ν_v⟩`.
-/

namespace Papers.arxiv_2303_13677

public section

noncomputable section

open Complex Matrix PseudoEuclidean

/-! ### 1. Abstract Legendre Contact Recovery (`Assumption 2.5` & `lemm:lightlikeGauss`) -/

section ContactRecovery

/-- For any differentiable non-degenerate contact map `L : U → Z` (satisfying Assumption 2.5),
there exist uniquely recovered base-point map `x = L ∩ I^3` and normalized lightlike Gauss map
`g = G ∩ Π` on `U` that are differentiable on `U`, reconstruct `L = ContactLiftI x g` on `U`, and
satisfy the Legendre orthogonality `⟨dx, g⟩ = 0` iff `L` is a Legendre contact map. -/
theorem isLegendreContactI_recovered (L : ℂ → AffineNullLine) {U : Set ℂ}
    (hL : IsDifferentiableContactMapI (fun p ↦ (L p).1) U) :
    ∃ x g : ℂ → Fin 4 → ℝ,
      DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ g U ∧
      (∀ p ∈ U, x p ∈ isotropicSpaceSubmodule) ∧
      (∀ p ∈ U, IsNormalizedIsoPlaneDir (g p)) ∧
      (∀ p ∈ U, ∀ hnd : IsNonDegenerateContactI (L p).1,
        x p = basePointI (L p) hnd ∧ g p = lightlikeGaussVecI (L p) hnd) ∧
      (∀ p ∈ U, (L p).1 = ContactLiftI x g p) ∧
      (IsLegendreContactI (fun p ↦ (L p).1) U ↔
        ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (g p) = 0) := by
  obtain ⟨hU, _, hnd, x, g, hx_diff, hg_diff, hx_mem, hg_mem⟩ :=
    (isDifferentiableContactMapI_def (fun p ↦ (L p).1) U).mp hL
  have hx_eq : ∀ p ∈ U, ∀ hnd' : IsNonDegenerateContactI (L p).1,
      x p = basePointI (L p) hnd' ∧ g p = lightlikeGaussVecI (L p) hnd' := fun p hp hnd' ↦
    ⟨basePointI_eq_of_mem hnd' (hx_mem p hp).1 (hx_mem p hp).2,
      lightlikeGaussVecI_eq_of_mem hnd' (hg_mem p hp).1 (hg_mem p hp).2⟩
  have hL_eq : ∀ p ∈ U, (L p).1 = ContactLiftI x g p := fun p hp ↦ by
    obtain ⟨hx_b, hg_b⟩ := hx_eq p hp (hnd p hp)
    rw [ContactLiftI_def, hx_b, hg_b]
    exact affineNullLine_eq_mk'_basePointI_lightlikeGaussVecI (L p) (hnd p hp)
  have hL_congr : IsLegendreContactI (fun p ↦ (L p).1) U ↔
      IsLegendreContactI (ContactLiftI x g) U := by
    have hdiff_lift : IsDifferentiableContactMapI (ContactLiftI x g) U :=
      (isDifferentiableContactMapI_def _ _).mpr
        ⟨hU, fun p hp ↦ isAffineNullLine_contactLiftI (hg_mem p hp).2,
          fun p hp ↦ isNonDegenerateContactI_contactLiftI (hx_mem p hp).2 (hg_mem p hp).2,
          x, g, hx_diff, hg_diff,
          fun p hp ↦ ⟨by rw [ContactLiftI_def]; exact AffineSubspace.self_mem_mk' _ _,
            (hx_mem p hp).2⟩,
          fun p hp ↦ ⟨by rw [ContactLiftI_def, AffineSubspace.direction_mk']; exact
            Submodule.subset_span rfl, (hg_mem p hp).2⟩⟩
    constructor
    · intro hleg
      obtain ⟨_, hcontact⟩ := (isLegendreContactI_def _ _).mp hleg
      refine (isLegendreContactI_def _ _).mpr
        ⟨hdiff_lift, fun ℓ g'' hℓ_diff hℓ_mem hg''_diff hg''_mem p hp X ↦ ?_⟩
      exact hcontact ℓ g'' hℓ_diff (fun q hq ↦ by rw [hL_eq q hq]; exact hℓ_mem q hq) hg''_diff
        (fun q hq ↦ by rw [hL_eq q hq]; exact hg''_mem q hq) p hp X
    · intro hleg
      obtain ⟨_, hcontact⟩ := (isLegendreContactI_def _ _).mp hleg
      refine (isLegendreContactI_def _ _).mpr
        ⟨hL, fun ℓ g'' hℓ_diff hℓ_mem hg''_diff hg''_mem p hp X ↦ ?_⟩
      exact hcontact ℓ g'' hℓ_diff (fun q hq ↦ by rw [← hL_eq q hq]; exact hℓ_mem q hq) hg''_diff
        (fun q hq ↦ by rw [← hL_eq q hq]; exact hg''_mem q hq) p hp X
  refine ⟨x, g, hx_diff, hg_diff, fun p hp ↦ (hx_mem p hp).2, fun p hp ↦ (hg_mem p hp).2,
    hx_eq, hL_eq, ?_⟩
  rw [hL_congr]
  exact isLegendreContactI_contactLiftI_iff hU hx_diff hg_diff
    (fun p hp ↦ (hx_mem p hp).2) (fun p hp ↦ (hg_mem p hp).2)

/-- Abstract `lemm:lightlikeGauss` for any Legendre contact map `L : U → Z`: any maps `x, g`
realizing `x = L ∩ I^3` and `g = G ∩ Π` on `U` are differentiable on `U` and satisfy
`⟨dx, g⟩ = 0`. -/
theorem minkowskiInner_fderiv_recovered_eq_zero_of_isLegendreContactI
    {L : ℂ → AffineNullLine} {U : Set ℂ}
    (hleg : IsLegendreContactI (fun p ↦ (L p).1) U)
    {x g : ℂ → Fin 4 → ℝ}
    (hx_eq : ∀ p ∈ U, x p ∈ (L p).1 ∧ x p ∈ isotropicSpaceSubmodule)
    (hg_eq : ∀ p ∈ U, g p ∈ (L p).1.direction ∧ IsNormalizedIsoPlaneDir (g p)) :
    DifferentiableOn ℝ x U ∧ DifferentiableOn ℝ g U ∧
      ∀ p ∈ U, ∀ X : ℂ, minkowskiInner (fderiv ℝ x p X) (g p) = 0 := by
  have hL : IsDifferentiableContactMapI (fun p ↦ (L p).1) U :=
    ((isLegendreContactI_def _ _).mp hleg).1
  obtain ⟨hU, _, hnd, _, _, _, _, _, _⟩ := (isDifferentiableContactMapI_def _ _).mp hL
  obtain ⟨x', g', hx'_diff, hg'_diff, _, _, hcanon, _, hiff⟩ :=
    isLegendreContactI_recovered L hL
  have hEq_x : Set.EqOn x x' U := fun p hp ↦ by
    obtain ⟨hx_b, _⟩ := hcanon p hp (hnd p hp)
    rw [hx_b]
    exact basePointI_eq_of_mem (hnd p hp) (hx_eq p hp).1 (hx_eq p hp).2
  have hEq_g : Set.EqOn g g' U := fun p hp ↦ by
    obtain ⟨_, hg_b⟩ := hcanon p hp (hnd p hp)
    rw [hg_b]
    exact lightlikeGaussVecI_eq_of_mem (hnd p hp) (hg_eq p hp).1 (hg_eq p hp).2
  have hx_diff : DifferentiableOn ℝ x U := hx'_diff.congr hEq_x
  have hg_diff : DifferentiableOn ℝ g U := hg'_diff.congr hEq_g
  refine ⟨hx_diff, hg_diff, fun p hp X ↦ ?_⟩
  have h_ev : x =ᶠ[nhds p] x' := Filter.eventually_of_mem (hU.mem_nhds hp) hEq_x
  rw [h_ev.fderiv_eq, hEq_g hp]
  exact hiff.mp hleg p hp X

end ContactRecovery

/-! ### 2. Full `O(3, 1)` Origin-Fixing Isometries, Planar Rotations, and Mirror Reflection -/

section IsometriesAndSymmetries

/-- Full subgroup of `O(3, 1)` fixing the isotropic point sphere complex `p = (1, 0, 0, 1)^t`. -/
def fullOriginIsometriesI : Subgroup O31 where
  carrier := {A : O31 | (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexI =
    pointSphereComplexI}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
      ((B : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexI) = pointSphereComplexI
    rw [hB, hA]
  inv_mem' {A} hA := by
    change (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm pointSphereComplexI = pointSphereComplexI
    exact (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm_apply_eq.mpr hA.symm

@[simp] lemma mem_fullOriginIsometriesI_iff (A : O31) :
    A ∈ fullOriginIsometriesI ↔
      (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) pointSphereComplexI = pointSphereComplexI := by rfl

theorem fullOriginIsometriesI_mem_isotropicSpace_iff {A : O31} (hA : A ∈ fullOriginIsometriesI)
    (x : Fin 4 → ℝ) :
    (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x ∈ isotropicSpaceSubmodule ↔
      x ∈ isotropicSpaceSubmodule := by
  have hfix := (mem_fullOriginIsometriesI_iff A).mp hA
  rw [mem_isotropicSpaceSubmodule_iff, mem_isotropicSpaceSubmodule_iff]
  conv_lhs => rw [← hfix]
  rw [isometryGroup_preserve_minkowskiInner]

theorem specialIsometryToIsometry_mem_fullOriginIsometriesI_iff (A : SO31) :
    LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin A ∈ fullOriginIsometriesI ↔
      A ∈ originIsometriesI := by
  rw [mem_fullOriginIsometriesI_iff, mem_originIsometriesI_iff,
    LinearMap.BilinForm.coe_specialIsometryToIsometry]

private lemma minkowskiBilin_apply_vec (x y : Fin 4 → ℝ) :
    minkowskiBilin x y = minkowskiInner x y := by
  rw [minkowskiBilin_def, signedBilinForm_apply, ← signedInner_apply, ← minkowskiInner_def]

/-- Linear equivalence rotating `(x₁, x₂)` counterclockwise by angle `θ` while fixing `(x₀, x₃)`. -/
def isoRotEquiv (θ : ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2,
    Real.sin θ * x 1 + Real.cos θ * x 2, x 3]
  invFun y := ![y 0, Real.cos θ * y 1 + Real.sin θ * y 2,
    -Real.sin θ * y 1 + Real.cos θ * y 2, y 3]
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x 1 * Real.cos_sq_add_sin_sq θ
    · linear_combination x 2 * Real.cos_sq_add_sin_sq θ
  right_inv y := by
    ext i; fin_cases i <;> simp
    · linear_combination y 1 * Real.cos_sq_add_sin_sq θ
    · linear_combination y 2 * Real.cos_sq_add_sin_sq θ
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

@[simp] lemma isoRotEquiv_apply (θ : ℝ) (x : Fin 4 → ℝ) :
    isoRotEquiv θ x = ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2,
      Real.sin θ * x 1 + Real.cos θ * x 2, x 3] := by rfl

/-- Rotation by `θ` in the `(x₁, x₂)`-plane as an element of `SO(3, 1)` realized explicitly by
`sl2Lorentz (mkSU101 (θ / 2) 0 0)`. -/
def isoRot (θ : ℝ) : SO31 :=
  sl2Lorentz (mkSU101 (θ / 2) 0 0 : SpecialLinearGroup (Fin 2) ℂ)

theorem isoRot_eq_sl2Lorentz_mkSU101 (θ : ℝ) :
    isoRot θ = sl2Lorentz (mkSU101 (θ / 2) 0 0 : SpecialLinearGroup (Fin 2) ℂ) := by rfl

@[simp] theorem isoRot_apply (θ : ℝ) (x : Fin 4 → ℝ) :
    (isoRot θ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x =
      ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2,
        Real.sin θ * x 1 + Real.cos θ * x 2, x 3] := by
  let e : ℂ := Complex.exp (I * ((θ / 2 : ℝ) : ℂ))
  let e' : ℂ := Complex.exp (-I * ((θ / 2 : ℝ) : ℂ))
  have hexp : e ^ 2 = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
    dsimp [e]
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (I * ((θ : ℂ) / 2)) = (θ : ℂ) * I by ring,
      Complex.exp_ofReal_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hstar : star e = e' := by
    dsimp only [e, e']
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  have hstar' : star e' = e := by rw [← hstar, star_star]
  have hmul : e * e' = 1 := by
    dsimp [e, e']
    rw [← Complex.exp_add, show I * ((θ / 2 : ℝ) : ℂ) + -I * ((θ / 2 : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hmul' : e' * e = 1 := by rw [mul_comm, hmul]
  have hexp_neg : e' ^ 2 = (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) := by
    dsimp [e']
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (-I * ((θ : ℂ) / 2)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hF00 : ((mkSU101 (θ / 2) 0 0 : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 = e := by simp [e]
  have hF01 : ((mkSU101 (θ / 2) 0 0 : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp
  have hF10 : ((mkSU101 (θ / 2) 0 0 : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp
  have hF11 : ((mkSU101 (θ / 2) 0 0 : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 1 = e' := by simp [e']
  rw [isoRot_eq_sl2Lorentz_mkSU101, coe_sl2Lorentz_apply]
  apply toHermMat_injective
  rw [toHermMat_sl2LorentzEquiv]
  refine Matrix.ext ?_
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor
  · simp only [sl2Act_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hF00, hF01, star_zero, mul_zero, zero_mul, add_zero, hstar,
      toHermMat_apply_zero_zero, Matrix.cons_val_zero, Matrix.cons_val]
    rw [mul_assoc, mul_comm ((x 0 : ℂ) + x 3) e', ← mul_assoc, hmul, one_mul]
  · simp only [sl2Act_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hF00, hF01, hF10, hF11, star_zero, mul_zero, zero_mul, add_zero, zero_add, hstar',
      toHermMat_apply_zero_one, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_assoc, mul_comm ((x 1 : ℂ) + I * x 2) e, ← mul_assoc, ← sq, hexp]
    apply Complex.ext <;> simp
    ring
  · simp only [sl2Act_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hF00, hF01, hF10, hF11, star_zero, mul_zero, zero_mul, add_zero, zero_add, hstar,
      toHermMat_apply_one_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_assoc, mul_comm ((x 1 : ℂ) - I * x 2) e', ← mul_assoc, ← sq, hexp_neg]
    apply Complex.ext <;> simp
  · simp only [sl2Act_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hF10, hF11, star_zero, mul_zero, zero_mul, zero_add, hstar',
      toHermMat_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val]
    rw [mul_assoc, mul_comm ((x 0 : ℂ) - x 3) e, ← mul_assoc, hmul', one_mul]

theorem isoRot_mem_originIsometriesI (θ : ℝ) : isoRot θ ∈ originIsometriesI := by
  rw [mem_originIsometriesI_iff, isoRot_eq_sl2Lorentz_mkSU101, pointSphereComplexI_def]
  exact sl2Lorentz_mem_SU101_fixes_point (mkSU101 (θ / 2) 0 0).2

@[simp] theorem isoRot_zero : isoRot 0 = 1 := by
  ext x i
  rw [isoRot_apply]
  fin_cases i <;> simp

theorem isoRot_add (θ₁ θ₂ : ℝ) : isoRot (θ₁ + θ₂) = isoRot θ₁ * isoRot θ₂ := by
  ext x i
  change (isoRot (θ₁ + θ₂) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x i =
    (isoRot θ₁ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
      ((isoRot θ₂ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x) i
  rw [isoRot_apply, isoRot_apply, isoRot_apply, Real.cos_add, Real.sin_add]
  fin_cases i <;> simp <;> ring

theorem isoRot_neg (θ : ℝ) : isoRot (-θ) = (isoRot θ)⁻¹ := by
  symm
  rw [inv_eq_iff_mul_eq_one, ← isoRot_add, add_neg_cancel, isoRot_zero]

theorem isoRot_zpow (θ : ℝ) (k : ℤ) : isoRot θ ^ k = isoRot (k * θ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n hn =>
    rw [_root_.zpow_add, zpow_one, hn, ← isoRot_add]
    congr 1; push_cast; ring
  | pred n hn =>
    rw [_root_.zpow_sub, zpow_one, hn, ← isoRot_neg, ← isoRot_add]
    congr 1; push_cast; ring

theorem isoRot_pow (θ : ℝ) (k : ℕ) : isoRot θ ^ k = isoRot (k * θ) := by
  simpa using isoRot_zpow θ k

theorem isoRot_eq_one_iff (θ : ℝ) : isoRot θ = 1 ↔ ∃ k : ℤ, θ = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 := congrArg (fun A : SO31 ↦
      (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ![0, 1, 0, 0] 1) h
    have h2 := congrArg (fun A : SO31 ↦
      (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ![0, 1, 0, 0] 2) h
    simp only [isoRot_apply, OneMemClass.coe_one, FunLike.coe_one_eq_id, id_eq] at h1 h2
    norm_num at h1 h2
    have hexp : Complex.exp ((θ : ℂ) * I) = 1 := by
      rw [Complex.exp_ofReal_mul_I, h1, h2]
      simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, Complex.ofReal_injective ?_⟩
    have hk' : (θ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) :=
      mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)
    simpa [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat] using hk'
  · rintro ⟨k, rfl⟩
    ext x i
    rw [isoRot_apply]
    simp only [OneMemClass.coe_one, FunLike.coe_one_eq_id, id_eq]
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      have := Real.cos_add_int_mul_two_pi 0 k
      simp only [zero_add, Real.cos_zero] at this
      exact this
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have := Real.sin_add_int_mul_two_pi 0 k
      simp only [zero_add, Real.sin_zero] at this
      exact this
    fin_cases i <;> simp [hcos, hsin]

/-- Linear equivalence for horizontal mirror reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)`. -/
def isoReflectEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0, x 1, -x 2, x 3]
  invFun x := ![x 0, x 1, -x 2, x 3]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp

@[simp] lemma isoReflectEquiv_apply (x : Fin 4 → ℝ) :
    isoReflectEquiv x = ![x 0, x 1, -x 2, x 3] := by rfl

/-- Horizontal mirror reflection `(l, x₁, x₂, l) ↦ (l, x₁, -x₂, l)` in `O(3, 1)`. -/
def isoReflect : O31 :=
  ⟨isoReflectEquiv, LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun u v ↦ by
    rw [minkowskiBilin_apply_vec, minkowskiBilin_apply_vec, minkowskiInner_apply,
      minkowskiInner_apply]
    dsimp [isoReflectEquiv]
    ring⟩

@[simp] theorem isoReflect_apply (x : Fin 4 → ℝ) :
    (isoReflect : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x = ![x 0, x 1, -x 2, x 3] := by
  change isoReflectEquiv x = _
  rfl

theorem isoReflect_mul_self : isoReflect * isoReflect = 1 := by
  ext x i
  change (isoReflect : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    ((isoReflect : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x) i = x i
  fin_cases i <;> simp

theorem isoReflect_mem_fullOriginIsometriesI : isoReflect ∈ fullOriginIsometriesI := by
  rw [mem_fullOriginIsometriesI_iff]
  ext i; fin_cases i <;> simp

theorem det_isoReflect :
    (LinearEquiv.det (isoReflect : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : ℝ) = -1 := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      ((isoReflect : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      Matrix.diagonal ![1, 1, -1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

theorem isoReflect_ne_one : isoReflect ≠ 1 := by
  intro h
  have hd := congrArg (fun A : O31 ↦
    (LinearEquiv.det (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : ℝ)) h
  rw [det_isoReflect, OneMemClass.coe_one, map_one, Units.val_one] at hd
  norm_num at hd

theorem isoReflect_conj_isoRot (θ : ℝ) :
    isoReflect * LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin (isoRot θ) *
        isoReflect =
      LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin (isoRot (-θ)) := by
  ext x i
  simp only [Subgroup.coe_mul, mul_apply_eq_comp,
    LinearMap.BilinForm.coe_specialIsometryToIsometry, isoReflect_apply, isoRot_apply,
    Real.cos_neg, Real.sin_neg]
  fin_cases i <;> simp
  ring

end IsometriesAndSymmetries

/-! ### 3. Isotropic Unit Normal `ν = π_I(g)` and Shape Equations (`rem` L987–996) -/

section IsotropicUnitNormal

/-- Isotropic unit normal `ν := π_I(g) = g_I` of a spacelike immersion (`spinorI3.tex` L856,
L988), satisfying `g = ν + p̃` and `dg = dν`. -/
def isoUnitNormalOfImmersion (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℝ :=
  projI (lightlikeGaussOfImmersion x z)

lemma isoUnitNormalOfImmersion_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    isoUnitNormalOfImmersion x z = projI (lightlikeGaussOfImmersion x z) := by rfl

theorem lightlikeGaussOfImmersion_eq_isoUnitNormal_add (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    lightlikeGaussOfImmersion x z = isoUnitNormalOfImmersion x z + complementaryNullI := by
  rw [isoUnitNormalOfImmersion_def,
    (projI_eq_sub_complementaryNullI_of_isNormalizedIsoPlaneDir
      (isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x z)).1,
    sub_add_cancel]

theorem fderiv_lightlikeGaussOfImmersion_eq_fderiv_isoUnitNormal (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    fderiv ℝ (lightlikeGaussOfImmersion x) z = fderiv ℝ (isoUnitNormalOfImmersion x) z := by
  have heq : lightlikeGaussOfImmersion x =
      fun w ↦ isoUnitNormalOfImmersion x w + complementaryNullI :=
    funext (lightlikeGaussOfImmersion_eq_isoUnitNormal_add x)
  rw [heq, fderiv_add_const]

theorem contDiffOn_isoUnitNormalOfImmersion {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    {m n : WithTop ℕ∞} (hx : IsConformalSpacelikeImmersionOn x σ U)
    (hcd : ContDiffOn ℝ n x U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (isoUnitNormalOfImmersion x) U := by
  have hg := contDiffOn_lightlikeGaussOfImmersion hx hcd hmn
  rw [show isoUnitNormalOfImmersion x = fun w ↦ lightlikeGaussOfImmersion x w - complementaryNullI
    from funext fun w ↦ by
      rw [lightlikeGaussOfImmersion_eq_isoUnitNormal_add x w, add_sub_cancel_right]]
  exact hg.sub contDiffOn_const

private lemma minkowskiInner_fderiv_lightlikeGauss_eq_neg {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {U : Set ℂ} (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U)
    (v₁ v₂ : ℂ) :
    minkowskiInner (fderiv ℝ (fun w ↦ fderiv ℝ x w v₁) z v₂)
        (lightlikeGaussOfImmersion x z) =
      -minkowskiInner (fderiv ℝ x z v₁) (fderiv ℝ (isoUnitNormalOfImmersion x) z v₂) := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hx2 := hx_cd.contDiffAt (hU.mem_nhds hz)
  have hu1 := (hx2.hasFDerivAt_fderiv_apply (by norm_num) v₁).differentiableAt
  have hg1 : ContDiffOn ℝ 1 (lightlikeGaussOfImmersion x) U :=
    contDiffOn_lightlikeGaussOfImmersion hx hx_cd (by norm_num)
  have hg_diff : DifferentiableAt ℝ (lightlikeGaussOfImmersion x) z :=
    (hg1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  let proj : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ)
  let u' := fderiv ℝ (fun w ↦ fderiv ℝ x w v₁) z
  let v' := fderiv ℝ (lightlikeGaussOfImmersion x) z
  have hcomp : ∀ i : Fin 4,
      HasFDerivAt (fun w ↦ fderiv ℝ x w v₁ i * lightlikeGaussOfImmersion x w i)
        (fderiv ℝ x z v₁ i • ((proj i).comp v') +
          lightlikeGaussOfImmersion x z i • ((proj i).comp u')) z := fun i ↦
    (hasFDerivAt_pi'.mp hu1.hasFDerivAt i).mul (hasFDerivAt_pi'.mp hg_diff.hasFDerivAt i)
  let D : ℂ →L[ℝ] ℝ :=
    -(fderiv ℝ x z v₁ 0 • ((proj 0).comp v') +
        lightlikeGaussOfImmersion x z 0 • ((proj 0).comp u')) +
      (fderiv ℝ x z v₁ 1 • ((proj 1).comp v') +
        lightlikeGaussOfImmersion x z 1 • ((proj 1).comp u')) +
      (fderiv ℝ x z v₁ 2 • ((proj 2).comp v') +
        lightlikeGaussOfImmersion x z 2 • ((proj 2).comp u')) +
      (fderiv ℝ x z v₁ 3 • ((proj 3).comp v') +
        lightlikeGaussOfImmersion x z 3 • ((proj 3).comp u'))
  have hD : HasFDerivAt
      (fun w ↦ minkowskiInner (fderiv ℝ x w v₁) (lightlikeGaussOfImmersion x w)) D z := by
    have hsum : (fun w ↦ minkowskiInner (fderiv ℝ x w v₁) (lightlikeGaussOfImmersion x w)) =
        fun w ↦ -(fderiv ℝ x w v₁ 0 * lightlikeGaussOfImmersion x w 0) +
          fderiv ℝ x w v₁ 1 * lightlikeGaussOfImmersion x w 1 +
          fderiv ℝ x w v₁ 2 * lightlikeGaussOfImmersion x w 2 +
          fderiv ℝ x w v₁ 3 * lightlikeGaussOfImmersion x w 3 := by
      ext w; rw [minkowskiInner_apply]; ring
    rw [hsum]
    exact ((((hcomp 0).neg).add (hcomp 1)).add (hcomp 2)).add (hcomp 3)
  have hconst :
      (fun w ↦ minkowskiInner (fderiv ℝ x w v₁) (lightlikeGaussOfImmersion x w)) =ᶠ[nhds z]
        (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
      minkowskiInner_fderiv_lightlikeGaussOfImmersion (isSpacelikeImmersionI_of_isConformal hx)
        hw v₁
  have hD0 := hD.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hconst)
  have hv2 := congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ v₂) hD0
  simp only [D, proj, FunLike.coe_add, FunLike.coe_neg, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, zero_apply] at hv2
  rw [← fderiv_lightlikeGaussOfImmersion_eq_fderiv_isoUnitNormal]
  change minkowskiInner (u' v₂) (lightlikeGaussOfImmersion x z) =
    -minkowskiInner (fderiv ℝ x z v₁) (v' v₂)
  rw [minkowskiInner_apply, minkowskiInner_apply]
  linear_combination hv2

/-- Second fundamental form coefficients expressed via `ν = π_I(g)`:
`L = -⟨x_u, ν_u⟩`, `M = -⟨x_u, ν_v⟩ = -⟨x_v, ν_u⟩`, `N = -⟨x_v, ν_v⟩`. -/
theorem coeffLMN_eq_neg_minkowskiInner_fderiv_isoUnitNormal
    {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    coeffL x z = -minkowskiInner (fderiv ℝ x z 1) (fderiv ℝ (isoUnitNormalOfImmersion x) z 1) ∧
      coeffM x z = -minkowskiInner (fderiv ℝ x z 1)
        (fderiv ℝ (isoUnitNormalOfImmersion x) z Complex.I) ∧
      coeffM x z = -minkowskiInner (fderiv ℝ x z Complex.I)
        (fderiv ℝ (isoUnitNormalOfImmersion x) z 1) ∧
      coeffN x z = -minkowskiInner (fderiv ℝ x z Complex.I)
        (fderiv ℝ (isoUnitNormalOfImmersion x) z Complex.I) := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hx2 := hx_cd.contDiffAt (hU.mem_nhds hz)
  have hcomm : xUV x z = fderiv ℝ (fun w ↦ fderiv ℝ x w Complex.I) z 1 := by
    rw [xUV_def]
    exact TauCeti.fderiv_fderiv_apply_comm hx2 (by norm_num) 1 Complex.I
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeffL_def, xUU_def]
    exact minkowskiInner_fderiv_lightlikeGauss_eq_neg hx hz 1 1
  · rw [coeffM_def, xUV_def]
    exact minkowskiInner_fderiv_lightlikeGauss_eq_neg hx hz 1 Complex.I
  · rw [coeffM_def, hcomm]
    exact minkowskiInner_fderiv_lightlikeGauss_eq_neg hx hz Complex.I 1
  · rw [coeffN_def, xVV_def]
    exact minkowskiInner_fderiv_lightlikeGauss_eq_neg hx hz Complex.I Complex.I

end IsotropicUnitNormal

end

end

end Papers.arxiv_2303_13677
