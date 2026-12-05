module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v1), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.BiInvariant
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Tangent.LieEquiv
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Adjoint Representation and Left-Invariant Derivatives

This module formalizes the Lie-group and Lie-algebra calculus needed in the horizontal-lift-basis
curvature computation of `arXiv:2302.06095v1` (Section 3 and Appendix B):

- Structure constants `structConst e γ α β` ($c^{\gamma}_{\alpha\beta}$) of a finite-dimensional
  real Lie group `G` in a basis `e` of `GroupLieAlgebra I_G G`, together with antisymmetry,
  the Jacobi identity, and unimodularity (`∑ α, structConst e α β α = 0`), automatically derived
  when `G` is compact.
- Adjoint matrices `adMatrix e a` ($\rho^{\mu}_{\alpha}(a)$) and `adMatrixInv e a`
  ($\bar\rho^{\alpha}_{\mu}(a)$), their inverse and Lie-algebra-automorphism identities, and
  their derivatives along left-invariant vector fields `leftDeriv e α`:
  $L_{\alpha} \rho^{\mu}_{\beta} = c^{\gamma}_{\alpha\beta} \rho^{\mu}_{\gamma}$ and
  $L_{\alpha} \bar\rho^{\gamma}_{\mu} = c^{\gamma}_{\sigma\alpha} \bar\rho^{\sigma}_{\mu}$.

## Main declarations

- `structConst`: Lie algebra structure constants $c^{\gamma}_{\alpha\beta}$.
- `adMatrix`, `adMatrixInv`: adjoint representation matrices $\rho^{\mu}_{\alpha}(a)$ and
  $\bar\rho^{\alpha}_{\mu}(a)$.
- `leftDeriv`: directional derivative along the left-invariant vector field $L_{\alpha}$.
- `leftDeriv_comm`, `leftDeriv_adMatrix`, `leftDeriv_adMatrixInv`,
  `sum_leftDeriv_adMatrixInv_eq_zero`: left-invariant commutation and differentiation laws.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v1`):
  Section 3 (lines 488, 530), Appendix B (line 1652).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold
open Bundle Manifold Matrix TauCeti TauCeti.Lie

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Lie algebra structure constants and unimodularity -/

/-- Structure constants $c^{\gamma}_{\alpha\beta}$ of the Lie algebra `GroupLieAlgebra I_G G`
with respect to a basis `e`, defined by $[e_{\alpha}, e_{\beta}] = \sum_{\gamma}
c^{\gamma}_{\alpha\beta} e_{\gamma}$. -/
def structConst (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (γ α β : Fin nG) : ℝ :=
  e.repr ⁅e α, e β⁆ γ

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Expansion of the Lie bracket of two basis elements in terms of `structConst`. -/
theorem lie_basis_eq_sum_structConst
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (α β : Fin nG) :
    ⁅e α, e β⁆ = ∑ γ, structConst e γ α β • e γ := by
  simpa only [structConst] using (e.sum_repr ⁅e α, e β⁆).symm

/-- Antisymmetry of the structure constants:
$c^{\gamma}_{\alpha\beta} = -c^{\gamma}_{\beta\alpha}$. -/
theorem structConst_antisymm (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (γ α β : Fin nG) :
    structConst e γ α β = -structConst e γ β α := by
  rw [structConst, structConst, ← lie_skew (e α) (e β), map_neg, Finsupp.neg_apply]

/-- Diagonal vanishing of the structure constants: $c^{\gamma}_{\alpha\alpha} = 0$. -/
@[simp]
theorem structConst_self (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (γ α : Fin nG) :
    structConst e γ α α = 0 := by
  simp [structConst]

/-- Jacobi identity in structure-constant form:
$\sum_{\sigma} (c^{\tau}_{\alpha\sigma} c^{\sigma}_{\beta\gamma} +
c^{\tau}_{\beta\sigma} c^{\sigma}_{\gamma\alpha} +
c^{\tau}_{\gamma\sigma} c^{\sigma}_{\alpha\beta}) = 0$. -/
theorem structConst_jacobi (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (τ α β γ : Fin nG) :
    ∑ σ, (structConst e τ α σ * structConst e σ β γ +
      structConst e τ β σ * structConst e σ γ α +
      structConst e τ γ σ * structConst e σ α β) = 0 := by
  have hjac : ⁅e α, ⁅e β, e γ⁆⁆ + ⁅e β, ⁅e γ, e α⁆⁆ + ⁅e γ, ⁅e α, e β⁆⁆ = 0 :=
    lie_jacobi (e α) (e β) (e γ)
  have hterm : ∀ u v w : Fin nG,
      e.repr ⁅e u, ⁅e v, e w⁆⁆ τ = ∑ σ, structConst e τ u σ * structConst e σ v w := by
    intro u v w
    change (Finsupp.lapply (R := ℝ) τ) (e.repr ⁅e u, ⁅e v, e w⁆⁆) = _
    rw [lie_basis_eq_sum_structConst e v w, lie_sum]
    simp only [lie_smul, map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_comm, structConst, structConst]
  have h0 : e.repr (⁅e α, ⁅e β, e γ⁆⁆ + ⁅e β, ⁅e γ, e α⁆⁆ + ⁅e γ, ⁅e α, e β⁆⁆) τ = 0 := by
    rw [hjac, map_zero, Finsupp.zero_apply]
  simp only [map_add, Finsupp.add_apply, hterm, ← Finset.sum_add_distrib] at h0
  exact h0

/-- The trace of $\mathrm{ad}(e_{\beta})$ in a basis `e` equals
$\sum_{\alpha} c^{\alpha}_{\beta\alpha}$. -/
theorem trace_ad_basis_eq_sum_structConst
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (β : Fin nG) :
    LinearMap.trace ℝ (GroupLieAlgebra I_G G) (LieAlgebra.ad ℝ (GroupLieAlgebra I_G G) (e β)) =
      ∑ α, structConst e α β α := by
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LieAlgebra.ad_apply, structConst]

/-- For a unimodular Lie algebra, the trace of the structure constants vanishes:
$\sum_{\alpha} c^{\alpha}_{\beta\alpha} = 0$. -/
theorem sum_structConst_diag_eq_zero
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)] (β : Fin nG) :
    ∑ α, structConst e α β α = 0 := by
  rw [← trace_ad_basis_eq_sum_structConst]
  exact LieAlgebra.trace_ad_eq_zero (R := ℝ) (L := GroupLieAlgebra I_G G) (e β)

/-- Skew-trace variant of unimodularity: $\sum_{\alpha} c^{\alpha}_{\alpha\beta} = 0$. -/
theorem sum_structConst_diag_left_eq_zero
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)] (β : Fin nG) :
    ∑ α, structConst e α α β = 0 := by
  have h : (∑ α, structConst e α α β) = -∑ α, structConst e α β α := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ structConst_antisymm e α α β
  rw [h, sum_structConst_diag_eq_zero, neg_zero]

/-- The Lie algebra of every compact finite-dimensional smooth real Lie group is unimodular. -/
theorem isUnimodular_of_compactSpace [CompactSpace G] :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G) :=
  TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace (I := I_G) (G := G)

/-! ### Adjoint representation matrices $\rho$ and $\bar\rho$ -/

/-- The adjoint representation matrix $\rho^{\mu}_{\alpha}(a)$ of $a \in G$ in the basis `e`,
defined by $\mathrm{Ad}_{a}(e_{\alpha}) = \sum_{\mu} \rho^{\mu}_{\alpha}(a) e_{\mu}$. -/
def adMatrix (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a : G) :
    Matrix (Fin nG) (Fin nG) ℝ :=
  Matrix.of fun μ α ↦ e.repr (tangentAd (I := I_G) a (e α)) μ

/-- The inverse adjoint matrix $\bar\rho^{\alpha}_{\mu}(a) = \rho^{\alpha}_{\mu}(a^{-1})$. -/
def adMatrixInv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a : G) :
    Matrix (Fin nG) (Fin nG) ℝ :=
  adMatrix e a⁻¹

/-- Expansion of $\mathrm{Ad}_a(e_{\alpha})$ in the basis `e`. -/
theorem tangentAd_basis_eq_sum (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (a : G) (α : Fin nG) :
    tangentAd (I := I_G) a (e α) = ∑ μ, adMatrix e a μ α • e μ := by
  simpa [adMatrix] using (e.sum_repr (tangentAd (I := I_G) a (e α))).symm

/-- `adMatrix` is the matrix of `tangentAd a` as a linear map. -/
theorem adMatrix_eq_toMatrix (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a : G) :
    adMatrix e a = LinearMap.toMatrix e e (tangentAd (I := I_G) a).toLinearMap := by
  ext μ α
  simp [adMatrix, LinearMap.toMatrix_apply]

/-- Multiplicativity of `adMatrix`: $\rho(a b) = \rho(a) \rho(b)$. -/
theorem adMatrix_mul (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a b : G) :
    adMatrix e (a * b) = adMatrix e a * adMatrix e b := by
  rw [adMatrix_eq_toMatrix, adMatrix_eq_toMatrix, adMatrix_eq_toMatrix, ← LinearMap.toMatrix_comp]
  congr 1
  ext v
  simp [tangentAd_mul]

/-- Value at the identity: $\rho(1) = I$. -/
@[simp]
theorem adMatrix_one (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) :
    adMatrix e (1 : G) = 1 := by
  rw [adMatrix_eq_toMatrix]
  have h : (tangentAd (I := I_G) (1 : G)).toLinearMap = LinearMap.id := by
    ext v; simp [tangentAd_one]
  rw [h, LinearMap.toMatrix_id]

/-- Value of the inverse adjoint matrix at the identity: $\bar\rho(1) = I$. -/
@[simp]
theorem adMatrixInv_one (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) :
    adMatrixInv e (1 : G) = 1 := by
  simp [adMatrixInv]

/-- Right inverse identity: $\rho(a) \bar\rho(a) = I$. -/
@[simp]
theorem adMatrix_mul_adMatrixInv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a : G) :
    adMatrix e a * adMatrixInv e a = 1 := by
  rw [adMatrixInv, ← adMatrix_mul, mul_inv_cancel, adMatrix_one]

/-- Left inverse identity: $\bar\rho(a) \rho(a) = I$. -/
@[simp]
theorem adMatrixInv_mul_adMatrix (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a : G) :
    adMatrixInv e a * adMatrix e a = 1 := by
  rw [adMatrixInv, ← adMatrix_mul, inv_mul_cancel, adMatrix_one]

/-- Coordinate form of $\rho(a) \bar\rho(a) = I$. -/
theorem sum_adMatrix_mul_adMatrixInv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (a : G) (μ ν : Fin nG) :
    ∑ α, adMatrix e a μ α * adMatrixInv e a α ν = if μ = ν then 1 else 0 := by
  have h := congr_fun (congr_fun (adMatrix_mul_adMatrixInv e a) μ) ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Coordinate form of $\bar\rho(a) \rho(a) = I$. -/
theorem sum_adMatrixInv_mul_adMatrix (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (a : G) (α β : Fin nG) :
    ∑ μ, adMatrixInv e a α μ * adMatrix e a μ β = if α = β then 1 else 0 := by
  have h := congr_fun (congr_fun (adMatrixInv_mul_adMatrix e a) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Lie-algebra automorphism identity for `adMatrix`:
$\sum_{\mu',\nu'} \rho^{\mu'}_{\alpha}(a) \rho^{\nu'}_{\beta}(a) c^{\sigma'}_{\mu'\nu'}
  = \sum_{\sigma} c^{\sigma}_{\alpha\beta} \rho^{\sigma'}_{\sigma}(a)$. -/
theorem sum_adMatrix_structConst (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (a : G) (σ' α β : Fin nG) :
    ∑ μ', ∑ ν', adMatrix e a μ' α * adMatrix e a ν' β * structConst e σ' μ' ν' =
      ∑ σ, structConst e σ α β * adMatrix e a σ' σ := by
  have hlie : ⁅tangentAd (I := I_G) a (e α), tangentAd (I := I_G) a (e β)⁆ =
      tangentAd (I := I_G) a ⁅e α, e β⁆ := ((tangentAd (I := I_G) a).map_lie (e α) (e β)).symm
  have hrepr : (Finsupp.lapply (R := ℝ) σ') (e.repr ⁅tangentAd (I := I_G) a (e α),
      tangentAd (I := I_G) a (e β)⁆) =
      (Finsupp.lapply (R := ℝ) σ') (e.repr (tangentAd (I := I_G) a ⁅e α, e β⁆)) := by
    rw [hlie]
  rw [tangentAd_basis_eq_sum e a α, tangentAd_basis_eq_sum e a β,
    lie_basis_eq_sum_structConst e α β] at hrepr
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.lapply_apply, smul_eq_mul, Finset.mul_sum] at hrepr
  rw [Finset.sum_comm] at hrepr
  convert hrepr using 1
  · refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun ν' _ ↦ ?_
    simp [structConst]; ring
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [adMatrix]

/-- Lie-algebra automorphism identity for `adMatrixInv`:
$\sum_{\sigma,\tau} \bar\rho^{\sigma}_{\mu}(a) \bar\rho^{\tau}_{\nu}(a) c^{\alpha}_{\sigma\tau}
  = \sum_{\gamma} c^{\gamma}_{\mu\nu} \bar\rho^{\alpha}_{\gamma}(a)$. -/
theorem sum_adMatrixInv_structConst (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (a : G) (α μ ν : Fin nG) :
    ∑ σ, ∑ τ, adMatrixInv e a σ μ * adMatrixInv e a τ ν * structConst e α σ τ =
      ∑ γ, structConst e γ μ ν * adMatrixInv e a α γ :=
  sum_adMatrix_structConst e a⁻¹ α μ ν

/-! ### Left-invariant vector field derivatives -/

/-- Directional derivative along the left-invariant vector field $L_{\alpha}$ associated with
the basis element `e α`. -/
def leftDeriv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (α : Fin nG)
    (f : G → ℝ) (a : G) : ℝ :=
  mvfderiv I_G f a (mulInvariantVectorField (I := I_G) (e α) a)

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Defining formula for `leftDeriv`. -/
theorem leftDeriv_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (α : Fin nG)
    (f : G → ℝ) (a : G) :
    leftDeriv e α f a = mvfderiv I_G f a (mulInvariantVectorField (I := I_G) (e α) a) := by
  rw [leftDeriv]

/-- Smoothness of each matrix entry `a ↦ adMatrix e a μ β`. -/
theorem contMDiff_adMatrix_entry (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (μ β : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a : G ↦ adMatrix e a μ β) := by
  let coord : E_G →L[ℝ] ℝ :=
    ((Finsupp.lapply μ).comp e.repr.toLinearMap).toContinuousLinearMap
  have h1 : ContMDiff I_G 𝓘(ℝ, E_G) ∞
      (fun a : G ↦ show E_G from tangentAd (I := I_G) a (e β)) :=
    contMDiff_tangentAd_apply_const (I := I_G) (G := G) (show E_G from e β)
  exact coord.contMDiff.comp h1

/-- Smoothness of each matrix entry `a ↦ adMatrixInv e a α μ`. -/
theorem contMDiff_adMatrixInv_entry (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α μ : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a : G ↦ adMatrixInv e a α μ) :=
  (contMDiff_adMatrix_entry e α μ).comp (contMDiff_inv (I := I_G) (n := ∞))

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Left-invariant derivative of a constant function vanishes. -/
@[simp]
theorem leftDeriv_const (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) (c : ℝ) (a : G) :
    leftDeriv e α (fun _ ↦ c) a = 0 := by
  simp [leftDeriv, mvfderiv_const]

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Additivity of `leftDeriv`. -/
theorem leftDeriv_add (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) {f g : G → ℝ} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) f a) (hg : MDifferentiableAt I_G 𝓘(ℝ) g a) :
    leftDeriv e α (fun b ↦ f b + g b) a = leftDeriv e α f a + leftDeriv e α g a := by
  change mvfderiv I_G (f + g) a (mulInvariantVectorField (I := I_G) (e α) a) = _
  rw [mvfderiv_add hf hg]
  rfl

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Subtraction law for `leftDeriv`. -/
theorem leftDeriv_sub (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) {f g : G → ℝ} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) f a) (hg : MDifferentiableAt I_G 𝓘(ℝ) g a) :
    leftDeriv e α (fun b ↦ f b - g b) a = leftDeriv e α f a - leftDeriv e α g a := by
  change mvfderiv I_G (f - g) a (mulInvariantVectorField (I := I_G) (e α) a) = _
  rw [mvfderiv_sub hf hg]
  rfl

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Negation law for `leftDeriv`. -/
theorem leftDeriv_neg (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) {f : G → ℝ} {a : G} (hf : MDifferentiableAt I_G 𝓘(ℝ) f a) :
    leftDeriv e α (fun b ↦ -f b) a = -leftDeriv e α f a := by
  have h := leftDeriv_sub e α (f := fun _ ↦ (0 : ℝ)) (g := f) mdifferentiableAt_const hf
  simpa [leftDeriv_const] using h

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Scalar multiplication law for `leftDeriv`. -/
theorem leftDeriv_const_mul (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) (c : ℝ) {f : G → ℝ} {a : G} (hf : MDifferentiableAt I_G 𝓘(ℝ) f a) :
    leftDeriv e α (fun b ↦ c * f b) a = c * leftDeriv e α f a := by
  have h := congr_arg (fun L : TangentSpace I_G a →L[ℝ] ℝ ↦
    L (mulInvariantVectorField (I := I_G) (e α) a))
    (mvfderiv_const_smul (I := I_G) hf c)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  exact h

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Leibniz product rule for `leftDeriv`. -/
theorem leftDeriv_mul (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) {f g : G → ℝ} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) f a) (hg : MDifferentiableAt I_G 𝓘(ℝ) g a) :
    leftDeriv e α (fun b ↦ f b * g b) a =
      leftDeriv e α f a * g a + f a * leftDeriv e α g a := by
  have h := congr_arg (fun L : TangentSpace I_G a →L[ℝ] ℝ ↦
    L (mulInvariantVectorField (I := I_G) (e α) a))
    (mvfderiv_mul (I := I_G) hf hg)
  change mvfderiv I_G (f * g) a (mulInvariantVectorField (I := I_G) (e α) a) = _
  rw [h]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, leftDeriv]
  ring

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Finite-sum rule for `leftDeriv`. -/
theorem leftDeriv_sum {ι : Type*} (s : Finset ι)
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α : Fin nG) {f : ι → G → ℝ} {a : G}
    (hf : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i) a) :
    leftDeriv e α (fun b ↦ ∑ i ∈ s, f i b) a = ∑ i ∈ s, leftDeriv e α (f i) a := by
  classical
  have hmdiff : ∀ t : Finset ι, (∀ j ∈ t, MDifferentiableAt I_G 𝓘(ℝ) (f j) a) →
      MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ j ∈ t, f j b) a := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact mdifferentiableAt_const
    | insert j t hj iht =>
      intro ht
      have hfj := ht j (Finset.mem_insert_self j t)
      have hft := iht (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
      have heq : (fun b ↦ ∑ k ∈ insert j t, f k b) = fun b ↦ f j b + ∑ k ∈ t, f k b := by
        ext b; exact Finset.sum_insert hj
      rw [heq]
      exact hfj.add hft
  induction s using Finset.induction_on with
  | empty => simp [leftDeriv_const]
  | insert i s hi ih =>
    have hfi : MDifferentiableAt I_G 𝓘(ℝ) (f i) a := hf i (Finset.mem_insert_self i s)
    have hfs : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ j ∈ s, f j b) a :=
      hmdiff s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hsum : (fun b ↦ ∑ j ∈ insert i s, f j b) = fun b ↦ f i b + ∑ j ∈ s, f j b := by
      ext b; exact Finset.sum_insert hi
    rw [hsum, leftDeriv_add e α hfi hfs, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

/-- Commutation relation of left-invariant vector fields on smooth functions:
$[L_{\alpha}, L_{\beta}] f = \sum_{\gamma} c^{\gamma}_{\alpha\beta} L_{\gamma} f$. -/
theorem leftDeriv_comm (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α β : Fin nG) (f : C^∞⟮I_G, G; ℝ⟯) (a : G) :
    leftDeriv e α (leftDeriv e β f) a - leftDeriv e β (leftDeriv e α f) a =
      ∑ γ, structConst e γ α β * leftDeriv e γ f a := by
  have hcoe : ∀ γ : Fin nG,
      (tangentToLeftInvariantDerivation (I := I_G) (G := G) (e γ) f : G → ℝ) =
        leftDeriv e γ f := by
    intro γ; ext b; exact tangentToLeftInvariantDerivation_apply (I := I_G) (e γ) f b
  have hlie := tangentToLeftInvariantDerivation_lie (I := I_G) (G := G) (e α) (e β)
  have happ : tangentToLeftInvariantDerivation (I := I_G) (G := G) ⁅e α, e β⁆ f a =
      ⁅tangentToLeftInvariantDerivation (I := I_G) (G := G) (e α),
        tangentToLeftInvariantDerivation (I := I_G) (G := G) (e β)⁆ f a := by
    rw [hlie]
  have hrhs : ⁅tangentToLeftInvariantDerivation (I := I_G) (G := G) (e α),
      tangentToLeftInvariantDerivation (I := I_G) (G := G) (e β)⁆ f a =
      leftDeriv e α (leftDeriv e β f) a - leftDeriv e β (leftDeriv e α f) a := by
    change tangentToLeftInvariantDerivation (I := I_G) (G := G) (e α)
        (tangentToLeftInvariantDerivation (I := I_G) (G := G) (e β) f) a -
      tangentToLeftInvariantDerivation (I := I_G) (G := G) (e β)
        (tangentToLeftInvariantDerivation (I := I_G) (G := G) (e α) f) a = _
    simp only [tangentToLeftInvariantDerivation_apply, hcoe]
    rfl
  rw [← hrhs, ← happ, lie_basis_eq_sum_structConst e α β]
  have hlin : tangentToLeftInvariantDerivation (I := I_G) (G := G)
      (∑ γ, structConst e γ α β • e γ) f a =
      ∑ γ, structConst e γ α β *
        tangentToLeftInvariantDerivation (I := I_G) (G := G) (e γ) f a := by
    let _ : T2Space G := I_G.t2Space_of_lieGroup ∞
    have h₁ : I_G.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
    have heq : ∀ v : GroupLieAlgebra I_G G,
        tangentToLeftInvariantDerivation (I := I_G) (G := G) v =
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I_G) (G := G) h₁).symm v :=
      fun v ↦ (leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply h₁ v).symm
    simp_rw [heq, map_sum, map_smul]
    let D : Fin nG → LeftInvariantDerivation I_G G :=
      fun γ ↦ (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I_G) (G := G) h₁).symm (e γ)
    change (∑ γ, structConst e γ α β • D γ) f a = ∑ γ, structConst e γ α β * (D γ f a)
    have haux : ∀ s : Finset (Fin nG),
        (∑ γ ∈ s, structConst e γ α β • D γ) f a = ∑ γ ∈ s, structConst e γ α β * (D γ f a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert γ s hγ ih =>
        rw [Finset.sum_insert hγ, Finset.sum_insert hγ]
        change (structConst e γ α β • D γ) f a +
            (∑ δ ∈ s, structConst e δ α β • D δ) f a = _
        rw [ih]
        rfl
    exact haux Finset.univ
  rw [hlin]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [tangentToLeftInvariantDerivation_apply]
  rfl

/-- Left-invariant derivative of the adjoint matrix:
$L_{\alpha} \rho^{\mu}_{\beta}(a) =
\sum_{\gamma} c^{\gamma}_{\alpha\beta} \rho^{\mu}_{\gamma}(a)$. -/
theorem leftDeriv_adMatrix (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α μ β : Fin nG) (a : G) :
    leftDeriv e α (fun b ↦ adMatrix e b μ β) a =
      ∑ γ, structConst e γ α β * adMatrix e a μ γ := by
  let _ : T2Space G := I_G.t2Space_of_lieGroup ∞
  let coord : E_G →L[ℝ] ℝ :=
    ((Finsupp.lapply μ).comp e.repr.toLinearMap).toContinuousLinearMap
  let AdMap : G → E_G := fun b ↦ show E_G from tangentAd (I := I_G) b (e β)
  have hAdDiff : ContMDiff I_G 𝓘(ℝ, E_G) ∞ AdMap :=
    contMDiff_tangentAd_apply_const (I := I_G) (G := G) (show E_G from e β)
  have hfun : (fun b ↦ adMatrix e b μ β) = coord ∘ AdMap := rfl
  have hcomp : mvfderiv I_G (coord ∘ AdMap) a (mulInvariantVectorField (I := I_G) (e α) a) =
      coord (mvfderiv I_G AdMap a (mulInvariantVectorField (I := I_G) (e α) a)) := by
    have hmf := coord.hasFDerivAt.hasMFDerivAt.comp a
      (hAdDiff.mdifferentiable (by simp) a).hasMFDerivAt
    rw [mvfderiv_apply_eq_mfderiv_apply, hmf.mfderiv]
    exact congr_arg coord (mvfderiv_apply_eq_mfderiv_apply AdMap a _).symm
  -- Use left translation `b ↦ a * b` so `AdMap (a * b) = tangentAd a (AdMap b)`.
  have hLa : ContMDiff I_G I_G ∞ (fun b : G ↦ a * b) := contMDiff_const.mul contMDiff_id
  let T_a : E_G →L[ℝ] E_G := adjointContinuousLinearMap (I := I_G) a
  have hAd_comp : AdMap ∘ (fun b : G ↦ a * b) = T_a ∘ AdMap := by
    ext b
    change (show E_G from tangentAd (I := I_G) (a * b) (e β)) =
      adjointContinuousLinearMap (I := I_G) a (tangentAd (I := I_G) b (e β))
    rw [tangentAd_mul]
    exact tangentAd_apply (I := I_G) a (tangentAd (I := I_G) b (e β))
  have hchainL : mvfderiv I_G (AdMap ∘ (fun b : G ↦ a * b)) 1 (e α) =
      mvfderiv I_G AdMap a (mulInvariantVectorField (I := I_G) (e α) a) := by
    have h1 : HasMFDerivAt I_G 𝓘(ℝ, E_G) (AdMap ∘ (fun b : G ↦ a * b)) 1
        ((mfderiv I_G 𝓘(ℝ, E_G) AdMap (a * 1)).comp (mfderiv I_G I_G (fun b : G ↦ a * b) 1)) :=
      (hAdDiff.mdifferentiable (by simp) (a * 1)).hasMFDerivAt.comp 1
        (hLa.mdifferentiable (by simp) 1).hasMFDerivAt
    rw [mvfderiv_apply_eq_mfderiv_apply, h1.mfderiv]
    have hvec : mfderiv I_G 𝓘(ℝ, E_G) AdMap (a * 1)
        (mfderiv I_G I_G (fun b : G ↦ a * b) 1 (e α)) =
        mfderiv I_G 𝓘(ℝ, E_G) AdMap a (mulInvariantVectorField (I := I_G) (e α) a) := by
      have hmf : mfderiv I_G 𝓘(ℝ, E_G) AdMap (a * 1) = mfderiv I_G 𝓘(ℝ, E_G) AdMap a := by
        rw [mul_one]
      rw [GroupLieAlgebra.mulInvariantVectorField_apply (I := I_G) (e α) a]
      exact congrFun (congrArg DFunLike.coe hmf) _
    exact hvec.trans (mvfderiv_apply_eq_mfderiv_apply AdMap a _).symm
  have hchainR : mvfderiv I_G (T_a ∘ AdMap) 1 (e α) = T_a (mvfderiv I_G AdMap 1 (e α)) := by
    have h1 : HasMFDerivAt I_G 𝓘(ℝ, E_G) (T_a ∘ AdMap) 1
        (T_a.comp (mfderiv I_G 𝓘(ℝ, E_G) AdMap 1)) :=
      T_a.hasFDerivAt.hasMFDerivAt.comp 1
        (hAdDiff.mdifferentiable (by simp) 1).hasMFDerivAt
    rw [mvfderiv_apply_eq_mfderiv_apply, h1.mfderiv]
    exact congr_arg T_a (mvfderiv_apply_eq_mfderiv_apply AdMap 1 (e α)).symm
  have hAd1 : mvfderiv I_G AdMap 1 (e α) =
      (show E_G from (⁅e α, e β⁆ : GroupLieAlgebra I_G G)) := by
    simpa [AdMap, LieAlgebra.ad_apply] using
      mvfderiv_tangentAd_apply_one (I := I_G) (G := G) (e α) (e β)
  rw [leftDeriv, hfun, hcomp, ← hchainL, hAd_comp, hchainR, hAd1]
  have hTa : T_a (show E_G from (⁅e α, e β⁆ : GroupLieAlgebra I_G G)) =
      (show E_G from tangentAd (I := I_G) a ⁅e α, e β⁆) :=
    (tangentAd_apply (I := I_G) a ⁅e α, e β⁆).symm
  rw [hTa]
  change (Finsupp.lapply (R := ℝ) μ) (e.repr (tangentAd (I := I_G) a ⁅e α, e β⁆)) = _
  rw [lie_basis_eq_sum_structConst e α β, map_sum, map_sum, map_sum]
  simp only [map_smul, Finsupp.lapply_apply, smul_eq_mul, adMatrix, Matrix.of_apply]

/-- Left-invariant derivative of the inverse adjoint matrix:
$L_{\alpha} \bar\rho^{\gamma}_{\mu}(a) = \sum_{\sigma} c^{\gamma}_{\sigma\alpha}
\bar\rho^{\sigma}_{\mu}(a)$. -/
theorem leftDeriv_adMatrixInv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (α γ μ : Fin nG) (a : G) :
    leftDeriv e α (fun b ↦ adMatrixInv e b γ μ) a =
      ∑ σ, structConst e γ σ α * adMatrixInv e a σ μ := by
  have hprod : ∀ ν : Fin nG,
      ∑ σ, (leftDeriv e α (fun b ↦ adMatrix e b ν σ) a * adMatrixInv e a σ μ +
        adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a) = 0 := by
    intro ν
    have hfun : (fun b ↦ ∑ σ, adMatrix e b ν σ * adMatrixInv e b σ μ) =
        fun _ ↦ if ν = μ then (1 : ℝ) else 0 := by
      ext b; exact sum_adMatrix_mul_adMatrixInv e b ν μ
    have h0 : leftDeriv e α (fun b ↦ ∑ σ, adMatrix e b ν σ * adMatrixInv e b σ μ) a = 0 := by
      rw [hfun, leftDeriv_const]
    have hsum0 : leftDeriv e α (fun b ↦ ∑ σ, adMatrix e b ν σ * adMatrixInv e b σ μ) a =
        ∑ σ, leftDeriv e α (fun b ↦ adMatrix e b ν σ * adMatrixInv e b σ μ) a :=
      leftDeriv_sum Finset.univ e α (f := fun σ b ↦ adMatrix e b ν σ * adMatrixInv e b σ μ)
        (fun σ _ ↦ ((contMDiff_adMatrix_entry e ν σ).mdifferentiable (by simp) a).mul
          ((contMDiff_adMatrixInv_entry e σ μ).mdifferentiable (by simp) a))
    rw [← h0, hsum0]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (leftDeriv_mul e α
      ((contMDiff_adMatrix_entry e ν σ).mdifferentiable (by simp) a)
      ((contMDiff_adMatrixInv_entry e σ μ).mdifferentiable (by simp) a)).symm
  have hsum : ∑ ν, adMatrixInv e a γ ν *
      ∑ σ, (leftDeriv e α (fun b ↦ adMatrix e b ν σ) a * adMatrixInv e a σ μ +
        adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a) = 0 := by
    simp [hprod]
  have h1 : ∑ ν, adMatrixInv e a γ ν *
      ∑ σ, adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a =
      leftDeriv e α (fun b ↦ adMatrixInv e b γ μ) a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ σ, ∑ ν, adMatrixInv e a γ ν *
        (adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a) =
        (if γ = σ then 1 else 0) * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a := by
      intro σ
      calc ∑ ν, adMatrixInv e a γ ν *
              (adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a)
          = (∑ ν, adMatrixInv e a γ ν * adMatrix e a ν σ) *
              leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
        _ = (if γ = σ then 1 else 0) * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a := by
            rw [sum_adMatrixInv_mul_adMatrix]
    simp_rw [hinner]
    simp
  have h2 : ∑ ν, adMatrixInv e a γ ν *
      ∑ σ, leftDeriv e α (fun b ↦ adMatrix e b ν σ) a * adMatrixInv e a σ μ =
      ∑ σ, structConst e γ α σ * adMatrixInv e a σ μ := by
    simp_rw [leftDeriv_adMatrix e α, Finset.sum_mul, Finset.mul_sum]
    calc ∑ ν, ∑ σ, ∑ τ, adMatrixInv e a γ ν *
            (structConst e τ α σ * adMatrix e a ν τ * adMatrixInv e a σ μ)
        = ∑ σ, ∑ τ, (∑ ν, adMatrixInv e a γ ν * adMatrix e a ν τ) *
            (structConst e τ α σ * adMatrixInv e a σ μ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ ↦ by ring
      _ = ∑ σ, ∑ τ, (if γ = τ then 1 else 0) *
            (structConst e τ α σ * adMatrixInv e a σ μ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [sum_adMatrixInv_mul_adMatrix]
      _ = ∑ σ, structConst e γ α σ * adMatrixInv e a σ μ := by
          simp
  have hsplit : ∑ ν, adMatrixInv e a γ ν *
      ∑ σ, (leftDeriv e α (fun b ↦ adMatrix e b ν σ) a * adMatrixInv e a σ μ +
        adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a) =
      (∑ ν, adMatrixInv e a γ ν *
        ∑ σ, leftDeriv e α (fun b ↦ adMatrix e b ν σ) a * adMatrixInv e a σ μ) +
      (∑ ν, adMatrixInv e a γ ν *
        ∑ σ, adMatrix e a ν σ * leftDeriv e α (fun b ↦ adMatrixInv e b σ μ) a) := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [hsplit, h1, h2] at hsum
  have hneg : leftDeriv e α (fun b ↦ adMatrixInv e b γ μ) a =
      -∑ σ, structConst e γ α σ * adMatrixInv e a σ μ := eq_neg_of_add_eq_zero_right hsum
  rw [hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [structConst_antisymm e γ σ α]
  ring

/-- Divergence of the inverse adjoint matrix vanishes for a unimodular Lie group:
$\sum_{\alpha} L_{\alpha} \bar\rho^{\alpha}_{\mu}(a) = 0$ (Appendix B, line 1652). -/
theorem sum_leftDeriv_adMatrixInv_eq_zero
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)] (μ : Fin nG) (a : G) :
    ∑ α, leftDeriv e α (fun b ↦ adMatrixInv e b α μ) a = 0 := by
  simp_rw [leftDeriv_adMatrixInv]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [← Finset.sum_mul, sum_structConst_diag_eq_zero, zero_mul]

end Papers.arxiv_2302_06095

end
