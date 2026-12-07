module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "A note on the functional
   determinant of higher-derivative scalar fields on sphere products", arXiv:2310.12027 (v2),
   https://arxiv.org/abs/2310.12027. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import PaperLib.Analysis.Sobolev.SharpFractionalTrace
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Sphere Product Spectra, Hemisphere Splitting, and Branson's Factorization

Spectral decomposition on `S^q` and `S^q × S^p`: hemisphere splitting into Neumann/Dirichlet
modes, Cauchy extension equivalences and `q.multichoose ℓ` counts (`q ≥ 0`), conformal operator
`B` and mixed-signature `P₂`, and Branson's `P_{2k}` factorizations reducing to `gjmsEigenvalue`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_12027

open scoped ContDiff Manifold Matrix RealInnerProductSpace

/-! ### 1. Hemisphere Boundary Conditions and Equator Reflection -/

/-- Hemisphere boundary condition: Neumann (`.N`, equator-even) or Dirichlet (`.D`, odd). -/
inductive HemisphereBC | N | D deriving DecidableEq, Repr

/-- Finite type instance on `HemisphereBC` with elements `{.N, .D}`. -/
instance instFintypeHemisphereBC : Fintype HemisphereBC where
  elems := {.N, .D}; complete bc := by cases bc <;> simp

/-- Explicit enumeration of `Finset.univ : Finset HemisphereBC`. -/
@[simp] theorem univ_hemisphereBC : (Finset.univ : Finset HemisphereBC) = {.N, .D} := rfl
/-- `HemisphereBC` has cardinality `2`. -/
@[simp] theorem card_hemisphereBC : Fintype.card HemisphereBC = 2 := rfl
/-- Membership of every boundary condition in `Finset.univ`. -/
theorem HemisphereBC.mem_univ (bc : HemisphereBC) :
    bc ∈ (Finset.univ : Finset HemisphereBC) := Finset.mem_univ bc

/-- Dual boundary condition swapping Neumann (`.N`) and Dirichlet (`.D`). -/
def HemisphereBC.dual : HemisphereBC → HemisphereBC | .N => .D | .D => .N
/-- Definitional characterization of `HemisphereBC.dual`. -/
theorem HemisphereBC.dual_def (bc : HemisphereBC) :
    bc.dual = match bc with | .N => .D | .D => .N := by cases bc <;> rw [HemisphereBC.dual]
/-- The dual of `.N` is `.D`. -/
@[simp] theorem HemisphereBC.dual_N : HemisphereBC.N.dual = .D := by rw [HemisphereBC.dual]
/-- The dual of `.D` is `.N`. -/
@[simp] theorem HemisphereBC.dual_D : HemisphereBC.D.dual = .N := by rw [HemisphereBC.dual]
/-- `HemisphereBC.dual` is an involution. -/
@[simp] theorem HemisphereBC.dual_dual (bc : HemisphereBC) : bc.dual.dual = bc := by
  cases bc <;> simp

noncomputable section

/-- Ambient Euclidean reflection across `x₀ = 0`, negating index `0` and fixing `j.succ`. -/
def equatorReflectLinear (q : ℕ) :
    EuclideanSpace ℝ (Fin (q + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 1)) where
  toFun x := WithLp.toLp 2 fun i : Fin (q + 1) ↦ if i = 0 then -(x 0) else x i
  invFun x := WithLp.toLp 2 fun i : Fin (q + 1) ↦ if i = 0 then -(x 0) else x i
  map_add' _ _ := by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by ext i; dsimp only; by_cases hi : i = 0 <;> simp [hi]
  right_inv x := by ext i; dsimp only; by_cases hi : i = 0 <;> simp [hi]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i = 0 <;> simp [hi]
/-- Coordinate evaluation of `equatorReflectLinear q`. -/
@[simp] theorem equatorReflectLinear_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1)))
    (i : Fin (q + 1)) : equatorReflectLinear q x i = if i = 0 then -(x 0) else x i := by
  rw [equatorReflectLinear]; rfl
/-- `equatorReflectLinear q` negates coordinate `0`. -/
theorem equatorReflectLinear_apply_zero (q : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1))) :
    equatorReflectLinear q x 0 = -(x 0) := by simp
/-- `equatorReflectLinear q` fixes coordinates `j.succ`. -/
theorem equatorReflectLinear_apply_succ (q : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1)))
    (j : Fin q) : equatorReflectLinear q x j.succ = x j.succ := by simp [Fin.succ_ne_zero]
/-- Applying `equatorReflectLinear q` twice is the identity. -/
@[simp] theorem equatorReflectLinear_apply_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1))) :
    equatorReflectLinear q (equatorReflectLinear q x) = x := by
  ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Equator reflection restricted to the unit sphere `S^q`. -/
def equatorReflectSphere (q : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ≃
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 :=
  (equatorReflectLinear q).unitSphereEquiv
/-- Definitional characterization of `equatorReflectSphere`. -/
theorem equatorReflectSphere_def (q : ℕ) : equatorReflectSphere q =
    (equatorReflectLinear q).unitSphereEquiv := by rw [equatorReflectSphere]
/-- Underlying ambient vector of `equatorReflectSphere q p`. -/
@[simp] theorem coe_equatorReflectSphere_apply (q : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    ((equatorReflectSphere q p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
        EuclideanSpace ℝ (Fin (q + 1))) = equatorReflectLinear q p := by
  rw [equatorReflectSphere_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
/-- Applying `equatorReflectSphere q` twice returns the original point on `S^q`. -/
@[simp] theorem equatorReflectSphere_apply_apply (q : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    equatorReflectSphere q (equatorReflectSphere q p) = p := by ext i; simp
/-- Continuity of `equatorReflectSphere q`. -/
theorem continuous_equatorReflectSphere (q : ℕ) : Continuous (equatorReflectSphere q) :=
  equatorReflectSphere_def q ▸ (equatorReflectLinear q).isometry_unitSphereEquiv.continuous

private def equatorReflectVec (q : ℕ) : Fin (q + 1) → ℝ := Fin.cons (-1 : ℝ) 1
private theorem equatorReflectMatrix_mul_transpose (q : ℕ) :
    Matrix.diagonal (equatorReflectVec q) * (Matrix.diagonal (equatorReflectVec q))ᵀ = 1 := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; induction i using Fin.cases <;> simp [equatorReflectVec]

/-- Algebra endomorphism on `q + 1` variables sending `X 0 ↦ -X 0` and fixing `X j.succ`. -/
def equatorReflectPoly (q : ℕ) : MvPolynomial (Fin (q + 1)) ℝ →ₐ[ℝ]
    MvPolynomial (Fin (q + 1)) ℝ :=
  MvPolynomial.linearSubst (Matrix.diagonal (equatorReflectVec q))
/-- Definitional characterization of `equatorReflectPoly` via `MvPolynomial.aeval`. -/
theorem equatorReflectPoly_def (q : ℕ) : equatorReflectPoly q = MvPolynomial.aeval
    (Fin.cases (-MvPolynomial.X 0) fun j : Fin q ↦ MvPolynomial.X j.succ) := by
  rw [equatorReflectPoly]; refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [MvPolynomial.linearSubst_X, MvPolynomial.aeval_X, Finset.sum_eq_single i
    (fun _ _ hk ↦ by simp [Matrix.diagonal_apply_ne' _ hk]) (by simp)]
  induction i using Fin.cases <;> simp [equatorReflectVec]
/-- `equatorReflectPoly q` negates `X 0`. -/
@[simp] theorem equatorReflectPoly_X_zero (q : ℕ) : equatorReflectPoly q (MvPolynomial.X 0) =
    -(MvPolynomial.X 0) := by rw [equatorReflectPoly_def, MvPolynomial.aeval_X, Fin.cases_zero]
/-- `equatorReflectPoly q` fixes `X j.succ`. -/
@[simp] theorem equatorReflectPoly_X_succ (q : ℕ) (j : Fin q) :
    equatorReflectPoly q (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
  rw [equatorReflectPoly_def, MvPolynomial.aeval_X, Fin.cases_succ]
/-- `equatorReflectPoly q` is an involution. -/
@[simp] theorem equatorReflectPoly_apply_apply (q : ℕ) (p : MvPolynomial (Fin (q + 1)) ℝ) :
    equatorReflectPoly q (equatorReflectPoly q p) = p := by
  rw [equatorReflectPoly, ← MvPolynomial.linearSubst_mul_apply,
    show Matrix.diagonal (equatorReflectVec q) * Matrix.diagonal (equatorReflectVec q) = 1 by
      simpa [Matrix.diagonal_transpose] using equatorReflectMatrix_mul_transpose q,
    MvPolynomial.linearSubst_one, AlgHom.id_apply]

/-- `equatorReflectPoly q` commutes with `MvPolynomial.laplacian`. -/
theorem laplacian_equatorReflectPoly (q : ℕ) (p : MvPolynomial (Fin (q + 1)) ℝ) :
    MvPolynomial.laplacian (equatorReflectPoly q p) = equatorReflectPoly q
      (MvPolynomial.laplacian p) := by
  rw [equatorReflectPoly]; exact MvPolynomial.laplacian_linearSubst_of_mul_transpose_eq_one
    (equatorReflectMatrix_mul_transpose q) p

/-- `equatorReflectPoly q` preserves `MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ ℓ`. -/
theorem mem_harmonicSubmodule_equatorReflectPoly {q ℓ : ℕ} {p : MvPolynomial (Fin (q + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ ℓ) :
    equatorReflectPoly q p ∈ MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ ℓ := by
  rw [equatorReflectPoly]
  exact MvPolynomial.linearSubst_mem_harmonicSubmodule (equatorReflectMatrix_mul_transpose q) hp

/-- Restriction to `S^q` intertwines `equatorReflectPoly q` with `equatorReflectSphere q`. -/
theorem sphereEval_equatorReflectPoly (q : ℕ) (p : MvPolynomial (Fin (q + 1)) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    MvPolynomial.sphereEval (equatorReflectPoly q p) u =
      MvPolynomial.sphereEval p (equatorReflectSphere q u) := by
  rw [equatorReflectPoly, MvPolynomial.sphereEval_apply, MvPolynomial.eval_linearSubst,
    MvPolynomial.sphereEval_apply]
  refine congrArg (fun v ↦ MvPolynomial.eval v p) (funext fun i ↦ ?_)
  rw [Matrix.mulVec_diagonal, coe_equatorReflectSphere_apply, equatorReflectLinear_apply]
  induction i using Fin.cases <;> simp [equatorReflectVec, Fin.succ_ne_zero]

private theorem coeff_equatorReflectPoly (q : ℕ) (p : MvPolynomial (Fin (q + 1)) ℝ)
    (s : Fin (q + 1) →₀ ℕ) : (equatorReflectPoly q p).coeff s = (-1 : ℝ) ^ (s 0) * p.coeff s := by
  rw [equatorReflectPoly, MvPolynomial.linearSubst_diagonal, MvPolynomial.coeff_rescale]
  congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
  simp [equatorReflectVec]

/-- Submodule of degree-`ℓ` spherical harmonics on `S^q` with hemisphere boundary condition. -/
def hemisphereHarmonicSubmodule (q ℓ : ℕ) (bc : HemisphereBC) :
    Submodule ℝ C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ) where
  carrier := {Y | Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ ∧
    ∀ p, Y (equatorReflectSphere q p) = match bc with | .N => Y p | .D => -(Y p)}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by cases bc <;> simp⟩
  add_mem' := fun ⟨h₁, hbc₁⟩ ⟨h₂, hbc₂⟩ ↦ ⟨Submodule.add_mem _ h₁ h₂, fun p ↦ by
    cases bc <;> simp [hbc₁ p, hbc₂ p, add_comm]⟩
  smul_mem' := fun c _ ⟨hY, hbc⟩ ↦ ⟨Submodule.smul_mem _ c hY, fun p ↦ by
    cases bc <;> simp [hbc p]⟩
/-- Membership characterization for `hemisphereHarmonicSubmodule`. -/
theorem mem_hemisphereHarmonicSubmodule_iff {q ℓ : ℕ} {bc : HemisphereBC}
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)} :
    Y ∈ hemisphereHarmonicSubmodule q ℓ bc ↔
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ ∧ ∀ p,
        Y (equatorReflectSphere q p) = match bc with | .N => Y p | .D => -(Y p) := by
  rw [hemisphereHarmonicSubmodule]; rfl
/-- Membership characterization for Neumann hemisphere harmonics `.N`. -/
@[simp] theorem mem_hemisphereHarmonicSubmodule_N_iff {q ℓ : ℕ}
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)} :
    Y ∈ hemisphereHarmonicSubmodule q ℓ .N ↔
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ ∧
        ∀ p, Y (equatorReflectSphere q p) = Y p := mem_hemisphereHarmonicSubmodule_iff
/-- Membership characterization for Dirichlet hemisphere harmonics `.D`. -/
@[simp] theorem mem_hemisphereHarmonicSubmodule_D_iff {q ℓ : ℕ}
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)} :
    Y ∈ hemisphereHarmonicSubmodule q ℓ .D ↔
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ ∧
        ∀ p, Y (equatorReflectSphere q p) = -(Y p) := mem_hemisphereHarmonicSubmodule_iff
/-- Every hemisphere harmonic belongs to `MvPolynomial.sphericalHarmonicSubmodule`. -/
theorem hemisphereHarmonicSubmodule_le (q ℓ : ℕ) (bc : HemisphereBC) :
    hemisphereHarmonicSubmodule q ℓ bc ≤ MvPolynomial.sphericalHarmonicSubmodule
      (Fin (q + 1)) ℓ := fun _ h ↦ (mem_hemisphereHarmonicSubmodule_iff.mp h).1

/-- Neumann and Dirichlet hemisphere harmonics span the degree-`ℓ` spherical harmonics. -/
theorem hemisphereHarmonicSubmodule_sup (q ℓ : ℕ) :
    hemisphereHarmonicSubmodule q ℓ .N ⊔ hemisphereHarmonicSubmodule q ℓ .D =
      MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ := by
  refine le_antisymm (sup_le (hemisphereHarmonicSubmodule_le q ℓ .N)
    (hemisphereHarmonicSubmodule_le q ℓ .D)) fun Y hY ↦ ?_
  let Yr := Y.comp ⟨equatorReflectSphere q, continuous_equatorReflectSphere q⟩
  have hYr : Yr ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ := by
    obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
    exact MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨equatorReflectPoly q p,
      mem_harmonicSubmodule_equatorReflectPoly hp,
      ContinuousMap.ext (sphereEval_equatorReflectPoly q p)⟩
  have hYN : (1 / 2 : ℝ) • (Y + Yr) ∈ hemisphereHarmonicSubmodule q ℓ .N :=
    mem_hemisphereHarmonicSubmodule_N_iff.mpr
      ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hY hYr), fun p ↦ by simp [Yr]; ring⟩
  have hYD : (1 / 2 : ℝ) • (Y - Yr) ∈ hemisphereHarmonicSubmodule q ℓ .D :=
    mem_hemisphereHarmonicSubmodule_D_iff.mpr
      ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hY hYr), fun p ↦ by simp [Yr]; ring⟩
  rw [show Y = (1 / 2 : ℝ) • (Y + Yr) + (1 / 2 : ℝ) • (Y - Yr) by ext p; simp; ring]
  exact Submodule.add_mem_sup hYN hYD

/-- Disjointness of the Neumann and Dirichlet hemisphere harmonic submodules. -/
theorem disjoint_hemisphereHarmonicSubmodule (q ℓ : ℕ) :
    Disjoint (hemisphereHarmonicSubmodule q ℓ .N) (hemisphereHarmonicSubmodule q ℓ .D) := by
  rw [Submodule.disjoint_def]; intro Y hN hD; ext p
  have h1 := (mem_hemisphereHarmonicSubmodule_N_iff.mp hN).2 p
  have h2 := (mem_hemisphereHarmonicSubmodule_D_iff.mp hD).2 p
  simp only [ContinuousMap.zero_apply]; linarith

/-! ### 2. Harmonic Cauchy Extensions and Exact Mode Counts -/

/-- Embedding of `q`-variable polynomials into `(q + 1)`-variable polynomials via `Fin.succ`. -/
def tailEmbed (q : ℕ) : MvPolynomial (Fin q) ℝ →ₐ[ℝ] MvPolynomial (Fin (q + 1)) ℝ :=
  MvPolynomial.rename Fin.succ
/-- Definitional characterization of `tailEmbed`. -/
theorem tailEmbed_def (q : ℕ) : tailEmbed q = MvPolynomial.rename Fin.succ := by rw [tailEmbed]
/-- `tailEmbed q` sends `X j` to `X j.succ`. -/
@[simp] theorem tailEmbed_X (q : ℕ) (j : Fin q) : tailEmbed q (MvPolynomial.X j) =
    MvPolynomial.X j.succ := by rw [tailEmbed_def, MvPolynomial.rename_X]

private theorem pderiv_zero_tailEmbed (q : ℕ) (f : MvPolynomial (Fin q) ℝ) :
    MvPolynomial.pderiv (0 : Fin (q + 1)) (tailEmbed q f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp [tailEmbed_def] | add _ _ hp hr => simp [hp, hr]
  | mul_X _ j hp => rw [map_mul, tailEmbed_X, Derivation.leibniz, hp, smul_zero, add_zero,
    MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), smul_zero]
private theorem pderiv_zero_X_zero_pow_mul_tailEmbed (q m : ℕ) (g : MvPolynomial (Fin q) ℝ) :
    MvPolynomial.pderiv (0 : Fin (q + 1)) (MvPolynomial.X 0 ^ m * tailEmbed q g) =
      (m : ℝ) • (MvPolynomial.X 0 ^ (m - 1) * tailEmbed q g) := by
  rw [Derivation.leibniz, pderiv_zero_tailEmbed, smul_zero, zero_add, smul_eq_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    MvPolynomial.smul_eq_C_mul, map_natCast]; ring
private theorem laplacian_X_zero_pow_mul_tailEmbed (q m : ℕ) (g : MvPolynomial (Fin q) ℝ) :
    MvPolynomial.laplacian (MvPolynomial.X 0 ^ m * tailEmbed q g) = ((m : ℝ) * ((m : ℝ) - 1)) •
      (MvPolynomial.X 0 ^ (m - 2) * tailEmbed q g) + MvPolynomial.X 0 ^ m * tailEmbed q
        (MvPolynomial.laplacian g) := by
  rw [MvPolynomial.laplacian_apply, Fin.sum_univ_succ, pderiv_zero_X_zero_pow_mul_tailEmbed,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, pderiv_zero_X_zero_pow_mul_tailEmbed]
  have h1 (j : Fin q) (h : MvPolynomial (Fin q) ℝ) : MvPolynomial.pderiv j.succ
      (MvPolynomial.X 0 ^ m * tailEmbed q h) = MvPolynomial.X 0 ^ m *
        tailEmbed q (MvPolynomial.pderiv j h) := by
    rw [Derivation.leibniz, tailEmbed_def, MvPolynomial.pderiv_rename (Fin.succ_injective q),
      smul_eq_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm]
    simp [mul_comm]
  simp_rw [h1, MvPolynomial.laplacian_apply, map_sum, Finset.mul_sum]
  rw [← MvPolynomial.smul_eq_C_mul, smul_smul]; congr 1; rcases m with _ | _ | r <;> simp
private theorem iterate_laplacian_add {σ : Type*} [Fintype σ] (j : ℕ)
    (f g : MvPolynomial σ ℝ) : (MvPolynomial.laplacian^[j]) (f + g) =
      (MvPolynomial.laplacian^[j]) f + (MvPolynomial.laplacian^[j]) g := by
  induction j with | zero => rfl | succ j ih => simp [Function.iterate_succ_apply', ih, map_add]
private theorem iterate_laplacian_smul {σ : Type*} [Fintype σ] (j : ℕ) (c : ℝ)
    (f : MvPolynomial σ ℝ) : (MvPolynomial.laplacian^[j]) (c • f) =
      c • (MvPolynomial.laplacian^[j]) f := by
  induction j with | zero => rfl | succ j ih => simp [Function.iterate_succ_apply', ih, map_smul]
private theorem laplacian_iterate_isHomogeneous {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} {ℓ : ℕ} (hf : f.IsHomogeneous ℓ) (j : ℕ) :
    ((MvPolynomial.laplacian^[j]) f).IsHomogeneous (ℓ - 2 * j) := by
  induction j with | zero => simpa using hf | succ j ih =>
    rw [Function.iterate_succ_apply']; simpa [Nat.mul_succ, Nat.sub_sub] using ih.laplacian
private def cauchyPoly (q ℓ p : ℕ) (f : MvPolynomial (Fin q) ℝ) : MvPolynomial (Fin (q + 1)) ℝ :=
  ∑ j ∈ Finset.range (ℓ / 2 + 1), ((-1 : ℝ) ^ j / ((2 * j + p).factorial : ℝ)) •
    (MvPolynomial.X 0 ^ (2 * j + p) * tailEmbed q ((MvPolynomial.laplacian^[j]) f))
private theorem cauchyPoly_isHomogeneous (q ℓ p : ℕ) {f : MvPolynomial (Fin q) ℝ}
    (hf : f.IsHomogeneous ℓ) : (cauchyPoly q ℓ p f).IsHomogeneous (ℓ + p) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hjle : 2 * j ≤ ℓ := by have := Finset.mem_range.mp hj; omega
  rw [show ℓ + p = (2 * j + p) + (ℓ - 2 * j) by omega, MvPolynomial.smul_eq_C_mul, tailEmbed_def]
  exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin (q + 1)) (2 * j + p)).mul
    ((laplacian_iterate_isHomogeneous hf j).rename_isHomogeneous (f := Fin.succ))).C_mul _
private theorem cauchyPoly_laplacian_eq_zero (q ℓ p : ℕ) (hp : p ≤ 1)
    {f : MvPolynomial (Fin q) ℝ} (hf : f.IsHomogeneous ℓ) :
    MvPolynomial.laplacian (cauchyPoly q ℓ p f) = 0 := by
  let g : ℕ → MvPolynomial (Fin (q + 1)) ℝ
    | 0 => 0 | k + 1 => ((-1 : ℝ) ^ k / ((2 * k + p).factorial : ℝ)) •
      (MvPolynomial.X 0 ^ (2 * k + p) * tailEmbed q ((MvPolynomial.laplacian^[k + 1]) f))
  have hterm (j : ℕ) : MvPolynomial.laplacian (((-1 : ℝ) ^ j / ((2 * j + p).factorial : ℝ)) •
      (MvPolynomial.X 0 ^ (2 * j + p) * tailEmbed q ((MvPolynomial.laplacian^[j]) f))) =
      g (j + 1) - g j := by
    rw [map_smul, laplacian_X_zero_pow_mul_tailEmbed, smul_add, smul_smul,
      show MvPolynomial.laplacian ((MvPolynomial.laplacian^[j]) f) =
        (MvPolynomial.laplacian^[j + 1]) f from (Function.iterate_succ_apply' _ _ _).symm]
    cases j with
    | zero =>
      have h0 : (p : ℝ) * ((p : ℝ) - 1) = 0 := by interval_cases p <;> norm_num
      dsimp only [g]; rw [Nat.mul_zero, Nat.zero_add, h0, mul_zero, zero_smul, zero_add, sub_zero]
    | succ k =>
      have hcoef : ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + p).factorial : ℝ)) *
          (((2 * (k + 1) + p : ℕ) : ℝ) * (((2 * (k + 1) + p : ℕ) : ℝ) - 1)) =
          -((-1 : ℝ) ^ k / ((2 * k + p).factorial : ℝ)) := by
        rw [show 2 * (k + 1) + p = (2 * k + p + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]; push_cast; field_simp; ring
      rw [show 2 * (k + 1) + p - 2 = 2 * k + p by omega, hcoef, neg_smul]
      dsimp only [g]; rw [sub_eq_add_neg]; exact add_comm _ _
  rw [cauchyPoly, map_sum, Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_range_sub g (ℓ / 2 + 1)]
  dsimp only [g]; rw [show (MvPolynomial.laplacian^[ℓ / 2 + 1]) f = 0 from
    Function.iterate_succ_apply' _ _ _ ▸
      (laplacian_iterate_isHomogeneous hf (ℓ / 2)).laplacian_eq_zero_of_le_one (by omega),
    map_zero, mul_zero, smul_zero, sub_zero]
private def cauchyHarmonic (q ℓ p : ℕ) (hp : p ≤ 1) :
    MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ →ₗ[ℝ]
      MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ (ℓ + p) where
  toFun f := ⟨cauchyPoly q ℓ p f.1, MvPolynomial.mem_harmonicSubmodule_iff.mpr
    ⟨cauchyPoly_isHomogeneous q ℓ p f.2, cauchyPoly_laplacian_eq_zero q ℓ p hp f.2⟩⟩
  map_add' _ _ := Subtype.ext <| by simp only [cauchyPoly, Submodule.coe_add,
    iterate_laplacian_add, map_add, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := Subtype.ext <| by simp only [cauchyPoly, SetLike.val_smul,
    iterate_laplacian_smul, map_smul, mul_smul_comm, smul_comm c, Finset.smul_sum,
    RingHom.id_apply]
private theorem coe_cauchyHarmonic (q ℓ p : ℕ) (hp : p ≤ 1)
    (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
    (cauchyHarmonic q ℓ p hp f : MvPolynomial (Fin (q + 1)) ℝ) = cauchyPoly q ℓ p f.1 := rfl

/-- Even harmonic Cauchy extension from `q`-variable degree-`ℓ` homogeneous polynomials. -/
def cauchyHarmonicEven (q ℓ : ℕ) : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ →ₗ[ℝ]
    MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ ℓ := cauchyHarmonic q ℓ 0 (by omega)
/-- Underlying polynomial formula for `cauchyHarmonicEven`. -/
theorem coe_cauchyHarmonicEven_apply (q ℓ : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
    (cauchyHarmonicEven q ℓ f : MvPolynomial (Fin (q + 1)) ℝ) =
      ∑ j ∈ Finset.range (ℓ / 2 + 1), ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) •
        (MvPolynomial.X 0 ^ (2 * j) * tailEmbed q ((MvPolynomial.laplacian^[j]) f.1)) := by
  rw [cauchyHarmonicEven, coe_cauchyHarmonic, cauchyPoly]; simp only [add_zero]

/-- Odd harmonic Cauchy extension from `q`-variable degree-`ℓ` homogeneous polynomials. -/
def cauchyHarmonicOdd (q ℓ : ℕ) : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ →ₗ[ℝ]
    MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ (ℓ + 1) := cauchyHarmonic q ℓ 1 le_rfl
/-- Underlying polynomial formula for `cauchyHarmonicOdd`. -/
theorem coe_cauchyHarmonicOdd_apply (q ℓ : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
    (cauchyHarmonicOdd q ℓ f : MvPolynomial (Fin (q + 1)) ℝ) =
      ∑ j ∈ Finset.range (ℓ / 2 + 1), ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) •
        (MvPolynomial.X 0 ^ (2 * j + 1) * tailEmbed q ((MvPolynomial.laplacian^[j]) f.1)) := by
  rw [cauchyHarmonicOdd, coe_cauchyHarmonic, cauchyPoly]

private def evalZeroAlg (q : ℕ) : MvPolynomial (Fin (q + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin q) ℝ :=
  MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin q) ℝ) MvPolynomial.X)
private theorem evalZeroAlg_tailEmbed (q : ℕ) (f : MvPolynomial (Fin q) ℝ) :
    evalZeroAlg q (tailEmbed q f) = f := AlgHom.congr_fun (show (evalZeroAlg q).comp (tailEmbed q)
  = AlgHom.id ℝ _ from MvPolynomial.algHom_ext fun j ↦ by simp [evalZeroAlg, tailEmbed_def]) f
private theorem evalZeroAlg_isHomogeneous {q d : ℕ} {p : MvPolynomial (Fin (q + 1)) ℝ}
    (hp : p.IsHomogeneous d) : (evalZeroAlg q p).IsHomogeneous d := by
  rw [evalZeroAlg, ← one_mul d]; refine hp.aeval _ fun i ↦ ?_
  induction i using Fin.cases with
  | zero => simp [MvPolynomial.isHomogeneous_zero] | succ _ => simp [MvPolynomial.isHomogeneous_X]
private def consZero {q : ℕ} (s' : Fin q →₀ ℕ) : Fin (q + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 0 s')
private theorem coeff_evalZeroAlg (q : ℕ) (p : MvPolynomial (Fin (q + 1)) ℝ) (s' : Fin q →₀ ℕ) :
    (evalZeroAlg q p).coeff s' = p.coeff (consZero s') := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial t c =>
    rw [evalZeroAlg, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ, Fin.cases_zero]
    by_cases ht0 : t 0 = 0
    · obtain ⟨u, rfl⟩ : ∃ u, t = consZero u := ⟨Finsupp.equivFunOnFinite.symm fun j ↦ t j.succ,
        by ext i; induction i using Fin.cases <;> simp [consZero, ht0]⟩
      simp only [show (consZero u) 0 = 0 from rfl, pow_zero, one_mul, Fin.cases_succ]
      rw [show MvPolynomial.C c * ∏ j : Fin q, MvPolynomial.X j ^ (consZero u) j.succ =
          MvPolynomial.monomial u c by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp [consZero], MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [show consZero u = consZero s' ↔ u = s' from ⟨fun h ↦ Finsupp.ext fun j ↦ by
        simpa [consZero] using DFunLike.congr_fun h j.succ, congrArg consZero⟩]
    · rw [zero_pow ht0, zero_mul, mul_zero, MvPolynomial.coeff_monomial]
      simp [show t ≠ consZero s' from fun h ↦ ht0 (by simp [h, consZero])]
private theorem eq_zero_of_harmonic_evalZero_core {q : ℕ}
    {p : MvPolynomial (Fin (q + 1)) ℝ} (hΔ : MvPolynomial.laplacian p = 0)
    (h0 : ∀ t : Fin (q + 1) →₀ ℕ, t 0 = 0 → p.coeff t = 0)
    (h1 : ∀ t : Fin (q + 1) →₀ ℕ, t 0 = 1 → p.coeff t = 0) : p = 0 := by
  ext t; change p.coeff t = 0; generalize hn : t 0 = n
  induction n using Nat.strong_induction_on generalizing t with | _ n ih =>
    rcases n with _ | _ | m
    · exact h0 t hn
    · exact h1 t hn
    · let s := t - Finsupp.single 0 2
      have hst : s + Finsupp.single 0 2 = t := by
        ext i; induction i using Fin.cases <;> simp [s, hn, Fin.succ_ne_zero]
      have hc : (MvPolynomial.laplacian p).coeff s = 0 := by simp [hΔ]
      rw [MvPolynomial.laplacian_apply, MvPolynomial.coeff_sum, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun j _ ↦ by
          rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
            ih m (by omega) _ (by simp [s, hn, Fin.succ_ne_zero]), zero_mul, zero_mul],
        add_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
        show s + Finsupp.single 0 1 + Finsupp.single 0 1 = t by
          rw [← hst, add_assoc, ← Finsupp.single_add], mul_assoc] at hc
      exact (mul_eq_zero.mp hc).resolve_right (by positivity)
private theorem eq_zero_of_harmonic_even_evalZero {q : ℕ}
    {p : MvPolynomial (Fin (q + 1)) ℝ} (hΔ : MvPolynomial.laplacian p = 0)
    (heven : equatorReflectPoly q p = p) (h0 : evalZeroAlg q p = 0) : p = 0 := by
  refine eq_zero_of_harmonic_evalZero_core hΔ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨u, rfl⟩ : ∃ u, t = consZero u := ⟨Finsupp.equivFunOnFinite.symm fun j ↦ t j.succ,
      by ext i; induction i using Fin.cases <;> simp [consZero, ht]⟩
    simp [← coeff_evalZeroAlg, h0]
  · have hr := congrArg (fun r : MvPolynomial (Fin (q + 1)) ℝ ↦ r.coeff t) heven
    rw [coeff_equatorReflectPoly, ht, pow_one, neg_one_mul] at hr; linarith
private theorem eq_zero_of_harmonic_odd_evalZero {q : ℕ}
    {p : MvPolynomial (Fin (q + 1)) ℝ} (hΔ : MvPolynomial.laplacian p = 0)
    (hodd : equatorReflectPoly q p = -p)
    (h0 : evalZeroAlg q (MvPolynomial.pderiv 0 p) = 0) : p = 0 := by
  refine eq_zero_of_harmonic_evalZero_core hΔ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hr := congrArg (fun r : MvPolynomial (Fin (q + 1)) ℝ ↦ r.coeff t) hodd
    rw [coeff_equatorReflectPoly, ht, pow_zero, one_mul] at hr
    simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply] at hr; linarith
  · let u : Fin q →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ t j.succ
    have hc := congrArg (fun r : MvPolynomial (Fin q) ℝ ↦ r.coeff u) h0
    rw [coeff_evalZeroAlg, MvPolynomial.coeff_pderiv, show consZero u 0 = 0 from rfl,
      Nat.cast_zero, zero_add, mul_one, show consZero u + Finsupp.single 0 1 = t by
        ext i; induction i using Fin.cases <;> simp [consZero, ht, u, Fin.succ_ne_zero]] at hc
    simpa using hc
private theorem sphereEval_equatorReflect_cauchy {q ℓ p : ℕ} (hp : p ≤ 1)
    (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    MvPolynomial.sphereEval (cauchyHarmonic q ℓ p hp f : MvPolynomial (Fin (q + 1)) ℝ)
        (equatorReflectSphere q u) = (-1 : ℝ) ^ p * MvPolynomial.sphereEval
        (cauchyHarmonic q ℓ p hp f : MvPolynomial (Fin (q + 1)) ℝ) u := by
  have ht (g : MvPolynomial (Fin q) ℝ) : equatorReflectPoly q (tailEmbed q g) = tailEmbed q g :=
    AlgHom.congr_fun (show (equatorReflectPoly q).comp (tailEmbed q) = tailEmbed q from
      MvPolynomial.algHom_ext fun _ ↦ by simp) g
  have hpoly : equatorReflectPoly q (cauchyPoly q ℓ p f.1) =
      (-1 : ℝ) ^ p • cauchyPoly q ℓ p f.1 := by
    rw [cauchyPoly, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_mul, map_pow, equatorReflectPoly_X_zero, ht, pow_add, pow_mul, neg_sq,
      ← pow_mul, neg_pow]; simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one]; ring
  rw [← sphereEval_equatorReflectPoly, coe_cauchyHarmonic, hpoly, map_smul]; rfl
private noncomputable def harmonicSphereEquiv (q d : ℕ) :
    MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ d ≃ₗ[ℝ]
      MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) d :=
  (LinearEquiv.ofInjective (MvPolynomial.harmonicSphereRestriction (Fin (q + 1)) d)
    (MvPolynomial.harmonicSphereRestriction_injective d)).trans
    (LinearEquiv.ofEq _ _ (MvPolynomial.sphericalHarmonicSubmodule_def (Fin (q + 1)) d).symm)
private theorem harmonicSphereEquiv_apply_eq {q d : ℕ}
    (p : MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ d) : (harmonicSphereEquiv q d p :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)) =
      MvPolynomial.sphereEval (p : MvPolynomial (Fin (q + 1)) ℝ) := by simp [harmonicSphereEquiv]
private noncomputable def liftHarmonicPoly (q d : ℕ) (bc : HemisphereBC) :
    hemisphereHarmonicSubmodule q d bc →ₗ[ℝ] MvPolynomial (Fin (q + 1)) ℝ :=
  (MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ d).subtype.comp
    ((harmonicSphereEquiv q d).symm.toLinearMap.comp
      (Submodule.inclusion (hemisphereHarmonicSubmodule_le q d bc)))
private theorem liftHarmonicPoly_mem {q d : ℕ} {bc : HemisphereBC}
    (Y : hemisphereHarmonicSubmodule q d bc) : liftHarmonicPoly q d bc Y ∈
      MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ d := ((harmonicSphereEquiv q d).symm _).2
private theorem sphereEval_liftHarmonicPoly {q d : ℕ} {bc : HemisphereBC}
    (Y : hemisphereHarmonicSubmodule q d bc) :
    MvPolynomial.sphereEval (liftHarmonicPoly q d bc Y) = Y.1 := by
  change MvPolynomial.sphereEval ((harmonicSphereEquiv q d).symm
    ⟨Y.1, (mem_hemisphereHarmonicSubmodule_iff.mp Y.2).1⟩ : MvPolynomial (Fin (q + 1)) ℝ) = Y.1
  rw [← harmonicSphereEquiv_apply_eq, LinearEquiv.apply_symm_apply]
private theorem liftHarmonicPoly_sphereEval {q d : ℕ} {bc : HemisphereBC}
    (p : MvPolynomial.harmonicSubmodule (Fin (q + 1)) ℝ d)
    (hp : MvPolynomial.sphereEval p.1 ∈ hemisphereHarmonicSubmodule q d bc) :
    liftHarmonicPoly q d bc ⟨MvPolynomial.sphereEval p.1, hp⟩ = p.1 := by
  have heq : Submodule.inclusion (hemisphereHarmonicSubmodule_le q d bc)
      ⟨MvPolynomial.sphereEval p.1, hp⟩ = harmonicSphereEquiv q d p :=
    Subtype.ext (harmonicSphereEquiv_apply_eq p).symm
  change ((harmonicSphereEquiv q d).symm _ : MvPolynomial (Fin (q + 1)) ℝ) = p.1
  rw [heq, LinearEquiv.symm_apply_apply]
private theorem equatorReflectPoly_liftHarmonicPoly {q d : ℕ} {bc : HemisphereBC}
    (Y : hemisphereHarmonicSubmodule q d bc) : equatorReflectPoly q (liftHarmonicPoly q d bc Y) =
      if bc = .N then liftHarmonicPoly q d bc Y else -(liftHarmonicPoly q d bc Y) := by
  revert Y; cases bc <;> intro Y <;>
    have hp := (MvPolynomial.mem_harmonicSubmodule_iff.mp (liftHarmonicPoly_mem Y)).1 <;>
    have hr := (MvPolynomial.mem_harmonicSubmodule_iff.mp
      (mem_harmonicSubmodule_equatorReflectPoly (liftHarmonicPoly_mem Y))).1
  · simpa using (hr.sphereEval_inj hp).mp (ContinuousMap.ext fun u ↦ by
      rw [sphereEval_equatorReflectPoly, sphereEval_liftHarmonicPoly]
      exact (mem_hemisphereHarmonicSubmodule_N_iff.mp Y.2).2 u)
  · simpa using (hr.sphereEval_inj hp.neg).mp (ContinuousMap.ext fun u ↦ by
      rw [sphereEval_equatorReflectPoly, map_neg, ContinuousMap.neg_apply,
        sphereEval_liftHarmonicPoly]; exact (mem_hemisphereHarmonicSubmodule_D_iff.mp Y.2).2 u)
private noncomputable def toHomogN (q ℓ : ℕ) :
    hemisphereHarmonicSubmodule q ℓ .N →ₗ[ℝ] MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ :=
  ((evalZeroAlg q).toLinearMap.comp (liftHarmonicPoly q ℓ .N)).codRestrict _ fun Y ↦
    evalZeroAlg_isHomogeneous
      (MvPolynomial.mem_harmonicSubmodule_iff.mp (liftHarmonicPoly_mem Y)).1
private noncomputable def toHomogD (q ℓ : ℕ) : hemisphereHarmonicSubmodule q (ℓ + 1) .D →ₗ[ℝ]
    MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ :=
  ((evalZeroAlg q).toLinearMap.comp ((MvPolynomial.pderiv (0 : Fin (q + 1))).toLinearMap.comp
    (liftHarmonicPoly q (ℓ + 1) .D))).codRestrict _ fun Y ↦ evalZeroAlg_isHomogeneous <| by
      simpa using (MvPolynomial.mem_harmonicSubmodule_iff.mp (liftHarmonicPoly_mem Y)).1.pderiv

/-- Equivalence between degree-`ℓ` Neumann harmonics on `S^q` and `q`-var homogeneous polys. -/
def hemisphereHarmonicEquivHomogN (q ℓ : ℕ) :
    hemisphereHarmonicSubmodule q ℓ .N ≃ₗ[ℝ] MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ :=
  let inv (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
      hemisphereHarmonicSubmodule q ℓ .N :=
    ⟨MvPolynomial.sphereEval (cauchyHarmonicEven q ℓ f : MvPolynomial (Fin (q + 1)) ℝ),
      mem_hemisphereHarmonicSubmodule_N_iff.mpr
        ⟨MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (cauchyHarmonicEven q ℓ f).2,
          fun u ↦ by
            rw [cauchyHarmonicEven]
            simpa using sphereEval_equatorReflect_cauchy (p := 0) (Nat.zero_le 1) f u⟩⟩
  have hinv (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) : toHomogN q ℓ (inv f) = f := by
    refine Subtype.ext ?_
    change evalZeroAlg q (liftHarmonicPoly q ℓ .N ⟨MvPolynomial.sphereEval
      (cauchyHarmonicEven q ℓ f : MvPolynomial (Fin (q + 1)) ℝ), _⟩) = f.1
    rw [liftHarmonicPoly_sphereEval (cauchyHarmonicEven q ℓ f), coe_cauchyHarmonicEven_apply,
      map_sum, Finset.sum_eq_single 0 (fun j _ hj ↦ by
        simp [evalZeroAlg, zero_pow (by omega : 2 * j ≠ 0)]) (by simp)]
    simp [evalZeroAlg_tailEmbed]
  { toLinearMap := toHomogN q ℓ, invFun := inv, right_inv := hinv
    left_inv := fun Y ↦ (injective_iff_map_eq_zero _ |>.mpr fun Z hZ ↦ by
      have hp0 := eq_zero_of_harmonic_even_evalZero
        (MvPolynomial.mem_harmonicSubmodule_iff.mp (liftHarmonicPoly_mem Z)).2
        (by simpa using equatorReflectPoly_liftHarmonicPoly Z) (congrArg Subtype.val hZ)
      exact Subtype.ext <| by rw [← sphereEval_liftHarmonicPoly Z, hp0, map_zero]; rfl)
      (hinv (toHomogN q ℓ Y)) }
/-- Inverse of `hemisphereHarmonicEquivHomogN q ℓ` restricts `cauchyHarmonicEven q ℓ` to `S^q`. -/
@[simp] theorem coe_hemisphereHarmonicEquivHomogN_symm_apply (q ℓ : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
    ((hemisphereHarmonicEquivHomogN q ℓ).symm f : C(Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)) = MvPolynomial.sphereEval
        (cauchyHarmonicEven q ℓ f : MvPolynomial (Fin (q + 1)) ℝ) := by
  rw [hemisphereHarmonicEquivHomogN]; rfl

/-- Equivalence between degree-`(ℓ + 1)` Dirichlet harmonics on `S^q` and `q`-var polys. -/
def hemisphereHarmonicEquivHomogD (q ℓ : ℕ) : hemisphereHarmonicSubmodule q (ℓ + 1) .D ≃ₗ[ℝ]
    MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ :=
  let inv (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
      hemisphereHarmonicSubmodule q (ℓ + 1) .D :=
    ⟨MvPolynomial.sphereEval (cauchyHarmonicOdd q ℓ f : MvPolynomial (Fin (q + 1)) ℝ),
      mem_hemisphereHarmonicSubmodule_D_iff.mpr
        ⟨MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (cauchyHarmonicOdd q ℓ f).2,
          fun u ↦ by
            rw [cauchyHarmonicOdd]; simpa using sphereEval_equatorReflect_cauchy le_rfl f u⟩⟩
  have hinv (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) : toHomogD q ℓ (inv f) = f := by
    refine Subtype.ext ?_
    change evalZeroAlg q (MvPolynomial.pderiv 0 (liftHarmonicPoly q (ℓ + 1) .D
      ⟨MvPolynomial.sphereEval (cauchyHarmonicOdd q ℓ f : MvPolynomial (Fin (q + 1)) ℝ), _⟩)) =
      f.1
    rw [liftHarmonicPoly_sphereEval (cauchyHarmonicOdd q ℓ f), coe_cauchyHarmonicOdd_apply,
      map_sum, map_sum]
    simp_rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul,
      pderiv_zero_X_zero_pow_mul_tailEmbed, ← MvPolynomial.smul_eq_C_mul]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [evalZeroAlg, hj]) (by simp)]
    simp [evalZeroAlg_tailEmbed]
  { toLinearMap := toHomogD q ℓ, invFun := inv, right_inv := hinv
    left_inv := fun Y ↦ (injective_iff_map_eq_zero _ |>.mpr fun Z hZ ↦ by
      have hp0 := eq_zero_of_harmonic_odd_evalZero
        (MvPolynomial.mem_harmonicSubmodule_iff.mp (liftHarmonicPoly_mem Z)).2
        (by simpa using equatorReflectPoly_liftHarmonicPoly Z) (congrArg Subtype.val hZ)
      exact Subtype.ext <| by rw [← sphereEval_liftHarmonicPoly Z, hp0, map_zero]; rfl)
      (hinv (toHomogD q ℓ Y)) }
/-- Inverse of `hemisphereHarmonicEquivHomogD q ℓ` restricts `cauchyHarmonicOdd q ℓ` to `S^q`. -/
@[simp] theorem coe_hemisphereHarmonicEquivHomogD_symm_apply (q ℓ : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin q) ℝ ℓ) :
    ((hemisphereHarmonicEquivHomogD q ℓ).symm f : C(Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)) = MvPolynomial.sphereEval
        (cauchyHarmonicOdd q ℓ f : MvPolynomial (Fin (q + 1)) ℝ) := by
  rw [hemisphereHarmonicEquivHomogD]; rfl

/-- There are no nonzero degree-`0` Dirichlet hemisphere harmonics on `S^q`. -/
theorem hemisphereHarmonicSubmodule_zero_D (q : ℕ) : hemisphereHarmonicSubmodule q 0 .D = ⊥ := by
  rw [eq_bot_iff]; intro Y hY; let Z : hemisphereHarmonicSubmodule q 0 .D := ⟨Y, hY⟩
  have hpC : liftHarmonicPoly q 0 .D Z = MvPolynomial.C ((liftHarmonicPoly q 0 .D Z).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr
        (MvPolynomial.mem_harmonicSubmodule_iff.mp (liftHarmonicPoly_mem Z)).1)
  have hc0 : (liftHarmonicPoly q 0 .D Z).coeff 0 = 0 := by
    have hr := congrArg (fun r : MvPolynomial (Fin (q + 1)) ℝ ↦ r.coeff 0)
      (by simpa using equatorReflectPoly_liftHarmonicPoly Z)
    simp only [coeff_equatorReflectPoly, Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul,
      AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply] at hr; linarith
  change Z.1 = 0; rw [← sphereEval_liftHarmonicPoly Z, hpC, hc0, map_zero, map_zero]

/-- Dimension of degree-`ℓ` Neumann hemisphere harmonics on `S^q`: `q.multichoose ℓ`. -/
theorem finrank_hemisphereHarmonicSubmodule_N (q ℓ : ℕ) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule q ℓ .N) = q.multichoose ℓ := by
  rw [(hemisphereHarmonicEquivHomogN q ℓ).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
/-- Dimension of degree-`(ℓ + 1)` Dirichlet hemisphere harmonics on `S^q`: `q.multichoose ℓ`. -/
theorem finrank_hemisphereHarmonicSubmodule_D_succ (q ℓ : ℕ) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule q (ℓ + 1) .D) = q.multichoose ℓ := by
  rw [(hemisphereHarmonicEquivHomogD q ℓ).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]

private theorem card_multiIndex (q ℓ : ℕ) :
    Nat.card {m : Fin q → ℕ // ∑ i : Fin q, m i = ℓ} = q.multichoose ℓ := by
  let e : {m : Fin q → ℕ // ∑ i : Fin q, m i = ℓ} ≃
      ((Finset.univ : Finset (Fin q)).finsuppAntidiag ℓ) :=
    { toFun := fun m ↦ ⟨Finsupp.equivFunOnFinite.symm m.1, Finset.mem_finsuppAntidiag.mpr
        ⟨by simpa [Finsupp.sum_fintype] using m.2, Finset.subset_univ _⟩⟩
      invFun := fun s ↦ ⟨Finsupp.equivFunOnFinite s.1,
        by simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp s.2).1⟩
      left_inv := fun m ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply m.1)
      right_inv := fun s ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply s.1) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]

/-- Multi-index mode count for degree-`ℓ` Neumann hemisphere harmonics on `S^q`. -/
theorem finrank_hemisphereHarmonicSubmodule_N_eq_card_multiIndex (q ℓ : ℕ) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule q ℓ .N) =
      Nat.card {m : Fin q → ℕ // ∑ i : Fin q, m i = ℓ} := by
  rw [finrank_hemisphereHarmonicSubmodule_N, card_multiIndex]
/-- Multi-index mode count for degree-`(ℓ + 1)` Dirichlet hemisphere harmonics on `S^q`. -/
theorem finrank_hemisphereHarmonicSubmodule_D_succ_eq_card_multiIndex (q ℓ : ℕ) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule q (ℓ + 1) .D) =
      Nat.card {m : Fin q → ℕ // ∑ i : Fin q, m i = ℓ} := by
  rw [finrank_hemisphereHarmonicSubmodule_D_succ, card_multiIndex]

/-- On `S⁰` (`q = 0`), there is exactly `1` Neumann mode at `ℓ = 0`. -/
theorem finrank_S0_N_zero : Module.finrank ℝ (hemisphereHarmonicSubmodule 0 0 .N) = 1 := by
  rw [finrank_hemisphereHarmonicSubmodule_N, Nat.multichoose_zero_right]
/-- On `S⁰` (`q = 0`), there is exactly `1` Dirichlet mode at `ℓ = 1`. -/
theorem finrank_S0_D_one : Module.finrank ℝ (hemisphereHarmonicSubmodule 0 1 .D) = 1 := by
  rw [finrank_hemisphereHarmonicSubmodule_D_succ, Nat.multichoose_zero_right]
/-- On `S⁰` (`q = 0`), all higher harmonic modes (`ℓ ≥ 2`) vanish for both boundary conditions. -/
theorem finrank_S0_higher_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (bc : HemisphereBC) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule 0 ℓ bc) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  cases bc with
  | N => rw [finrank_hemisphereHarmonicSubmodule_N, show k + 2 = (k + 1) + 1 by omega,
    Nat.multichoose_zero_succ]
  | D => rw [finrank_hemisphereHarmonicSubmodule_D_succ, Nat.multichoose_zero_succ]

/-! ### 3. Conformal Operator `B` and Mixed-Signature Conformal Laplacian `P₂` -/

/-- Spectral shift `a_B^bc` for Neumann (`(q - 1) / 2`) and Dirichlet (`(q + 1) / 2`) modes. -/
def conformalShift (q : ℕ) (bc : HemisphereBC) : ℝ :=
  if bc = .N then ((q : ℝ) - 1) / 2 else ((q : ℝ) + 1) / 2
/-- Definitional formula for `conformalShift`. -/
theorem conformalShift_def (q : ℕ) (bc : HemisphereBC) : conformalShift q bc =
    if bc = .N then ((q : ℝ) - 1) / 2 else ((q : ℝ) + 1) / 2 := by rw [conformalShift]
/-- Neumann conformal shift on `S^q`: `(q - 1) / 2`. -/
@[simp] theorem conformalShift_N (q : ℕ) : conformalShift q .N = ((q : ℝ) - 1) / 2 := by
  simp [conformalShift_def]
/-- Dirichlet conformal shift on `S^q`: `(q + 1) / 2`. -/
@[simp] theorem conformalShift_D (q : ℕ) : conformalShift q .D = ((q : ℝ) + 1) / 2 := by
  simp [conformalShift_def]
/-- The Dirichlet conformal shift exceeds the Neumann conformal shift by `1`. -/
theorem conformalShift_D_eq_N_add_one (q : ℕ) :
    conformalShift q .D = conformalShift q .N + 1 := by
  simp only [conformalShift_D, conformalShift_N]; ring
/-- Dual shift reflection identity `(q : ℝ) - conformalShift q bc = conformalShift q bc.dual`. -/
theorem sub_conformalShift_dual (q : ℕ) (bc : HemisphereBC) :
    (q : ℝ) - conformalShift q bc = conformalShift q bc.dual := by cases bc <;> simp <;> ring

/-- Linear eigenvalue `ℓ + (q - 1) / 2` of the conformal half-operator `B` on `S^q`. -/
def conformalHalfOpEigenvalue (q ℓ : ℕ) : ℝ := (ℓ : ℝ) + ((q : ℝ) - 1) / 2
/-- Definitional formula for `conformalHalfOpEigenvalue`. -/
theorem conformalHalfOpEigenvalue_def (q ℓ : ℕ) : conformalHalfOpEigenvalue q ℓ =
    (ℓ : ℝ) + ((q : ℝ) - 1) / 2 := by rw [conformalHalfOpEigenvalue]
/-- On `S⁰`, the Neumann mode (`ℓ = 0`) has `B`-eigenvalue `-1 / 2`. -/
@[simp] theorem conformalHalfOpEigenvalue_S0_N :
    conformalHalfOpEigenvalue 0 0 = -(1 / 2 : ℝ) := by norm_num [conformalHalfOpEigenvalue_def]
/-- On `S⁰`, the Dirichlet mode (`ℓ = 1`) has `B`-eigenvalue `+1 / 2`. -/
@[simp] theorem conformalHalfOpEigenvalue_S0_D : conformalHalfOpEigenvalue 0 1 = 1 / 2 := by
  norm_num [conformalHalfOpEigenvalue_def]
/-- Multi-index form of `conformalHalfOpEigenvalue` on Neumann hemisphere modes. -/
theorem conformalHalfOpEigenvalue_eq_conformalShift_N_add_sum {q ℓ : ℕ} {m : Fin q → ℕ}
    (hm : ∑ i : Fin q, m i = ℓ) : conformalHalfOpEigenvalue q ℓ =
      conformalShift q .N + ∑ i : Fin q, (m i : ℝ) := by
  rw [conformalHalfOpEigenvalue_def, conformalShift_N, ← Nat.cast_sum, hm]; ring
/-- Multi-index form of `conformalHalfOpEigenvalue` on Dirichlet hemisphere modes. -/
theorem conformalHalfOpEigenvalue_succ_eq_conformalShift_D_add_sum {q k : ℕ} {m : Fin q → ℕ}
    (hm : ∑ i : Fin q, m i = k) : conformalHalfOpEigenvalue q (k + 1) =
      conformalShift q .D + ∑ i : Fin q, (m i : ℝ) := by
  rw [conformalHalfOpEigenvalue_def, conformalShift_D, ← Nat.cast_sum, hm]; push_cast; ring

section ConformalLaplacian

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Eigenvalue identity `-Δ_{S^q} Y + ((q - 1) / 2)² Y = B² Y` on spherical harmonics. -/
theorem conformalHalfOpEigenvalue_sq_mul_of_mem_sphericalHarmonicSubmodule {q ℓ : ℕ}
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    -TauCeti.Manifold.laplaceBeltrami (𝓡 q) (Y : _ → ℝ) x + (((q : ℝ) - 1) / 2) ^ 2 * Y x =
      conformalHalfOpEigenvalue q ℓ ^ 2 * Y x := by
  rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY x,
    conformalHalfOpEigenvalue_def]; ring

/-- Mixed-signature conformal Laplacian `P₂` on `S^q × S^p` with metric `g_{S^q} ⊕ (-g_{S^p})`. -/
def mixedConformalLaplacian (q p : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 → ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) : ℝ :=
  -TauCeti.Manifold.laplaceBeltrami (𝓡 q) (fun x ↦ u (x, z.2)) z.1 +
    TauCeti.Manifold.laplaceBeltrami (𝓡 p) (fun y ↦ u (z.1, y)) z.2 +
    (((q + p : ℝ) - 2) / (4 * ((q + p : ℝ) - 1))) *
      (((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (q + 1))) (n := q)).ofLE
          le_top).scalarCurvature z.1 -
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (p + 1))) (n := p)).ofLE
          le_top).scalarCurvature z.2) * u z
/-- Definitional formula for `mixedConformalLaplacian`. -/
theorem mixedConformalLaplacian_def (q p : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 → ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :
    mixedConformalLaplacian q p u z =
      -TauCeti.Manifold.laplaceBeltrami (𝓡 q) (fun x ↦ u (x, z.2)) z.1 +
        TauCeti.Manifold.laplaceBeltrami (𝓡 p) (fun y ↦ u (z.1, y)) z.2 +
        (((q + p : ℝ) - 2) / (4 * ((q + p : ℝ) - 1))) *
          (((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (q + 1))) (n := q)).ofLE
              le_top).scalarCurvature z.1 -
            ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (p + 1))) (n := p)).ofLE
              le_top).scalarCurvature z.2) * u z := by rw [mixedConformalLaplacian]

private theorem laplaceBeltrami_spherical_const_mul {d ℓ : ℕ} (c : ℝ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) (fun w ↦ c * Y w) x =
      c * (-((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * Y x) := by
  rw [show (fun w ↦ c * Y w) = c • (Y : _ → ℝ) from rfl, TauCeti.Manifold.laplaceBeltrami_smul
      (𝓡 d) c ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY).of_le (by simp)) x,
    MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY x]

/-- On `S^q × S^p` (`q + p ≠ 1`), product harmonics `Y₁(x) Y₂(y)` have eigenvalue `B² - C²`. -/
theorem mixedConformalLaplacian_prod_eigenfunction {q p ℓ₁ ℓ₂ : ℕ} (hqp : q + p ≠ 1)
    {Y₁ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)}
    (hY₁ : Y₁ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ₁)
    {Y₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, ℝ)}
    (hY₂ : Y₂ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (p + 1)) ℓ₂)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :
    mixedConformalLaplacian q p (fun w ↦ Y₁ w.1 * Y₂ w.2) z =
      (conformalHalfOpEigenvalue q ℓ₁ + conformalHalfOpEigenvalue p ℓ₂) *
        (conformalHalfOpEigenvalue q ℓ₁ - conformalHalfOpEigenvalue p ℓ₂) *
        (Y₁ z.1 * Y₂ z.2) := by
  have h1 : TauCeti.Manifold.laplaceBeltrami (𝓡 q) (fun x ↦ Y₁ x * Y₂ z.2) z.1 =
      Y₂ z.2 * (-((ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (q : ℝ) - 1)) * Y₁ z.1) := by
    simpa only [mul_comm] using laplaceBeltrami_spherical_const_mul (Y₂ z.2) hY₁ z.1
  have h2 := laplaceBeltrami_spherical_const_mul (Y₁ z.1) hY₂ z.2
  have hden : (q : ℝ) + (p : ℝ) - 1 ≠ 0 := fun h0 ↦
    hqp (by exact_mod_cast (show ((q + p : ℕ) : ℝ) = 1 by push_cast; linarith))
  rw [mixedConformalLaplacian_def, h1, h2, TauCeti.scalarCurvature_sphereRoundMetric_ofLE,
    TauCeti.scalarCurvature_sphereRoundMetric_ofLE, conformalHalfOpEigenvalue_def,
    conformalHalfOpEigenvalue_def]; field_simp [hden]; ring

/-- Swapping `S^q × S^p` to `S^p × S^q` negates the mixed-signature conformal Laplacian. -/
theorem mixedConformalLaplacian_swap (q p : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 → ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :
    mixedConformalLaplacian p q (fun w ↦ u (w.2, w.1)) (z.2, z.1) =
      -mixedConformalLaplacian q p u z := by
  simp only [mixedConformalLaplacian_def]; ring

end ConformalLaplacian

/-! ### 4. Branson's Factorization `P_{2k}` and Single-Sphere Reduction -/

/-- Spectral shift `-((k : ℝ) - 1) + 2 * (m : ℝ)` indexed by `m : Fin k` for `P_{2k}`. -/
def gjmsShift (k : ℕ) (m : Fin k) : ℝ := -((k : ℝ) - 1) + 2 * (m : ℝ)
/-- Definitional formula for `gjmsShift`. -/
theorem gjmsShift_def (k : ℕ) (m : Fin k) :
    gjmsShift k m = -((k : ℝ) - 1) + 2 * (m : ℝ) := by rw [gjmsShift]

/-- Branson's linear factorization of `P_{2k}` on `S^q × S^p` via `B + C` and `B - C`. -/
def bransonLinearEigenvalue (k : ℕ) (B C : ℝ) : ℝ :=
  if Odd k then (B + C) * (B - C) * ∏ j ∈ Finset.Icc 1 ((k - 1) / 2),
      ((B + C) + 2 * (j : ℝ)) * ((B - C) - 2 * (j : ℝ)) *
        ((B + C) - 2 * (j : ℝ)) * ((B - C) + 2 * (j : ℝ))
  else ∏ j ∈ Finset.Icc 1 (k / 2), ((B + C) + 2 * (j : ℝ) - 1) * ((B - C) - 2 * (j : ℝ) + 1) *
      ((B + C) - 2 * (j : ℝ) + 1) * ((B - C) + 2 * (j : ℝ) - 1)
/-- Definitional formula for `bransonLinearEigenvalue`. -/
theorem bransonLinearEigenvalue_def (k : ℕ) (B C : ℝ) : bransonLinearEigenvalue k B C =
    if Odd k then (B + C) * (B - C) * ∏ j ∈ Finset.Icc 1 ((k - 1) / 2),
        ((B + C) + 2 * (j : ℝ)) * ((B - C) - 2 * (j : ℝ)) *
          ((B + C) - 2 * (j : ℝ)) * ((B - C) + 2 * (j : ℝ))
    else ∏ j ∈ Finset.Icc 1 (k / 2), ((B + C) + 2 * (j : ℝ) - 1) *
        ((B - C) - 2 * (j : ℝ) + 1) * ((B + C) - 2 * (j : ℝ) + 1) *
        ((B - C) + 2 * (j : ℝ) - 1) := by rw [bransonLinearEigenvalue]

/-- Branson's quadratic factorization of `P_{2k}` on `S^q × S^p` in terms of `B₁²` and `B₂²`. -/
def bransonQuadraticEigenvalue (k : ℕ) (B C : ℝ) : ℝ :=
  if Odd k then (B + C) * (B - C) * ∏ j ∈ Finset.Icc 1 ((k - 1) / 2),
      ((B + C) ^ 2 - 4 * (j : ℝ) ^ 2) * ((B - C) ^ 2 - 4 * (j : ℝ) ^ 2)
  else ∏ j ∈ Finset.Icc 1 (k / 2),
      ((B + C) ^ 2 - (2 * (j : ℝ) - 1) ^ 2) * ((B - C) ^ 2 - (2 * (j : ℝ) - 1) ^ 2)
/-- Definitional formula for `bransonQuadraticEigenvalue`. -/
theorem bransonQuadraticEigenvalue_def (k : ℕ) (B C : ℝ) : bransonQuadraticEigenvalue k B C =
    if Odd k then (B + C) * (B - C) * ∏ j ∈ Finset.Icc 1 ((k - 1) / 2),
        ((B + C) ^ 2 - 4 * (j : ℝ) ^ 2) * ((B - C) ^ 2 - 4 * (j : ℝ) ^ 2)
    else ∏ j ∈ Finset.Icc 1 (k / 2), ((B + C) ^ 2 - (2 * (j : ℝ) - 1) ^ 2) *
        ((B - C) ^ 2 - (2 * (j : ℝ) - 1) ^ 2) := by rw [bransonQuadraticEigenvalue]

/-- Branson's linear factorization equals his quadratic factorization for all `k`, `B`, `C`. -/
theorem bransonLinearEigenvalue_eq_quadratic (k : ℕ) (B C : ℝ) :
    bransonLinearEigenvalue k B C = bransonQuadraticEigenvalue k B C := by
  rw [bransonLinearEigenvalue_def, bransonQuadraticEigenvalue_def]; split_ifs
  · congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
  · exact Finset.prod_congr rfl fun j _ ↦ by ring

private theorem prod_Icc_insert_top (n : ℕ) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc 1 (n + 1), f j = (∏ j ∈ Finset.Icc 1 n, f j) * f (n + 1) := by
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp; omega,
    Finset.prod_insert (by simp), mul_comm]

/-- Branson's factorization equals `∏ m, (B + C + gjmsShift k m) * (B - C + gjmsShift k m)`. -/
theorem bransonLinearEigenvalue_eq_prod_gjmsShift (k : ℕ) (B C : ℝ) :
    bransonLinearEigenvalue k B C =
      ∏ m : Fin k, (B + C + gjmsShift k m) * (B - C + gjmsShift k m) := by
  induction k using Nat.strong_induction_on with | _ k ih =>
    rcases k with _ | _ | k
    · simp [bransonLinearEigenvalue_def]
    · simp [bransonLinearEigenvalue_def, gjmsShift_def]
    · have hk : Odd (k + 2) ↔ Odd k := by simp [Nat.odd_add]
      have hprod : ∏ m : Fin (k + 2),
          (B + C + gjmsShift (k + 2) m) * (B - C + gjmsShift (k + 2) m) =
          (∏ m : Fin k, (B + C + gjmsShift k m) * (B - C + gjmsShift k m)) *
            ((B + C + ((k : ℝ) + 1)) * (B - C - ((k : ℝ) + 1)) *
              (B + C - ((k : ℝ) + 1)) * (B - C + ((k : ℝ) + 1))) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
        have hmid (m : Fin k) : gjmsShift (k + 2) m.castSucc.succ = gjmsShift k m := by
          simp only [gjmsShift_def, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
        simp only [hmid, gjmsShift_def, Fin.val_zero, CharP.cast_eq_zero, mul_zero, add_zero,
          Fin.val_succ, Fin.val_last]; push_cast; ring
      rw [hprod, ← ih k (by omega), bransonLinearEigenvalue_def, bransonLinearEigenvalue_def]
      simp only [show Odd (k + 1 + 1) ↔ Odd k from hk]; split_ifs with hodd
      · obtain ⟨t, rfl⟩ := hodd
        rw [show (2 * t + 1 + 1 + 1 - 1) / 2 = t + 1 by omega,
          show (2 * t + 1 - 1) / 2 = t by omega, prod_Icc_insert_top]; push_cast; ring
      · obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hodd
        rw [show (t + t + 1 + 1) / 2 = t + 1 by omega,
          show (t + t) / 2 = t by omega, prod_Icc_insert_top]; push_cast; ring

/-- Symmetry under `C ↦ -C`, matching the two `S⁰` modes `C = -1/2` and `C = +1/2`. -/
theorem bransonLinearEigenvalue_neg_right (k : ℕ) (B C : ℝ) :
    bransonLinearEigenvalue k B (-C) = bransonLinearEigenvalue k B C := by
  rw [bransonLinearEigenvalue_eq_prod_gjmsShift, bransonLinearEigenvalue_eq_prod_gjmsShift]
  exact Finset.prod_congr rfl fun m _ ↦ by ring

private theorem prod_fin_two_step (x : ℝ) (k : ℕ) :
    ∏ m : Fin k, (x + 2 * (m : ℝ)) * (x + 2 * (m : ℝ) + 1) =
      ∏ j ∈ Finset.range (2 * k), (x + (j : ℝ)) := by
  induction k with | zero => simp | succ k ih =>
    rw [Fin.prod_univ_castSucc]; simp_rw [Fin.val_castSucc]
    rw [ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Fin.val_last]; push_cast; ring

/-- At `p = 0`, `C = 1/2`, Branson's `P_{2k}` eigenvalue on `S^q × S⁰` recovers
`TauCeti.Sobolev.gjmsEigenvalue q (k : ℝ) ℓ`. -/
theorem bransonLinearEigenvalue_singleSphere_eq_gjmsEigenvalue {q k ℓ : ℕ}
    (hpos : 0 < (ℓ : ℝ) + (q : ℝ) / 2 - (k : ℝ)) :
    bransonLinearEigenvalue k (conformalHalfOpEigenvalue q ℓ) (1 / 2) =
      TauCeti.Sobolev.gjmsEigenvalue q (k : ℝ) ℓ := by
  rw [bransonLinearEigenvalue_eq_prod_gjmsShift, TauCeti.Sobolev.gjmsEigenvalue_def]
  set x : ℝ := (ℓ : ℝ) + (q : ℝ) / 2 - (k : ℝ)
  have hprod : ∏ m : Fin k, (conformalHalfOpEigenvalue q ℓ + 1 / 2 + gjmsShift k m) *
        (conformalHalfOpEigenvalue q ℓ - 1 / 2 + gjmsShift k m) =
      ∏ m : Fin k, (x + 2 * (m : ℝ)) * (x + 2 * (m : ℝ) + 1) := Finset.prod_congr rfl
    fun m _ ↦ by rw [conformalHalfOpEigenvalue_def, gjmsShift_def]; dsimp only [x]; ring
  rw [hprod, prod_fin_two_step x k,
    show (ℓ : ℝ) + (q : ℝ) / 2 + (k : ℝ) = x + ((2 * k : ℕ) : ℝ) by
      dsimp only [x]; push_cast; ring,
    ← Real.prod_range_add_mul_Gamma hpos (2 * k),
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hpos).ne']

/-- The `S⁰` Neumann mode (`C = -1/2`) likewise recovers `TauCeti.Sobolev.gjmsEigenvalue`. -/
theorem bransonLinearEigenvalue_singleSphere_S0_N_eq_gjmsEigenvalue {q k ℓ : ℕ}
    (hpos : 0 < (ℓ : ℝ) + (q : ℝ) / 2 - (k : ℝ)) :
    bransonLinearEigenvalue k (conformalHalfOpEigenvalue q ℓ) (conformalHalfOpEigenvalue 0 0) =
      TauCeti.Sobolev.gjmsEigenvalue q (k : ℝ) ℓ := by
  rw [conformalHalfOpEigenvalue_S0_N, bransonLinearEigenvalue_neg_right,
    bransonLinearEigenvalue_singleSphere_eq_gjmsEigenvalue hpos]

end

end Papers.arxiv_2310_12027
