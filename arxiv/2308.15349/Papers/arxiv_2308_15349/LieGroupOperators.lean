module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Papers.arxiv_2308_15349.KirchhoffUnderwater
public import Papers.arxiv_2308_15349.LiePoissonBrackets

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear Lie–Poisson Operators, Orbit Nullity, and Exponential Poisson Flows

Formalization of the operator, Casimir-nullity, and exponential-flow foundations of Section 4
(`Main_Elsarticle.tex` lines 627–695, Eqs. 21–23, and Remark 4.1) of Eldred, Gay-Balmaz, Huraka,
and Putkaradze, *Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems
with Symmetries* (`arXiv:2308.15349v1`), under standard Lean axioms.

## Main declarations

- `lpLinearHamiltonian`, `grad_lpLinearHamiltonian`,
  `lpLinearHamiltonian_eq_linearDualHamiltonian`.
- `lpGeneratorMatrix`, `lpDualOperatorMatrix`, `noncanonicalHamiltonianVec_lpLinearHamiltonian`,
  `lieDualCoordCLE_lpGeneratorMatrix_mulVec`, `lieDualCoordCLE_lpDualOperatorMatrix_mulVec`.
- `isCasimirInvariant_plusLiePoissonMatrix_iff_ker`, `lpNullity`, `lpOrbitDim`,
  `lpNullity_add_lpOrbitDim`, `lpNullity_eq_of_mem_rightCoadjointOrbit`,
  `le_lpNullity_of_casimir_linearIndependent`, `se3PoissonField_nullity_four_vs_two`.
- `lpTransform`, `hasDerivAt_lpTransform`, `lpLinearHamiltonian_lpTransform`,
  `lpGeneratorMatrix_plusLiePoissonMatrix_derivation`,
  `exp_lpGeneratorMatrix_congr_plusLiePoissonMatrix`, `isPoissonMap_lpTransform`,
  `lpTransform_conserves_casimir`, `lieDualCoordCLE_lpTransform_eq_rightCoadjoint`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 627–695):
  Section 4, Remark 4.1 (`Main_Elsarticle.tex:648`), and Eq. (23) (`Main_Elsarticle.tex:674-677`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics Dynamics Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private local instance instFiniteDimensionalGroupLieAlgebra {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private lemma partialDeriv_coord_ite {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact partialDeriv_coord_self i x
  · exact partialDeriv_coord_of_ne hij x

/-! ### 1. Linear Momentum Hamiltonians and Operators `𝕄(α)`, `ℕ(μ)` -/

section Operators
variable {n : ℕ}

/-- Linear momentum test Hamiltonian `H_α(μ) = α ⬝ᵥ μ = ∑ a, α_a μ_a` on `Fin n → ℝ`. -/
def lpLinearHamiltonian (α μ : Fin n → ℝ) : ℝ := α ⬝ᵥ μ

theorem lpLinearHamiltonian_def (α : Fin n → ℝ) : lpLinearHamiltonian α = fun μ ↦ α ⬝ᵥ μ := by rfl

@[simp, grind =] theorem lpLinearHamiltonian_apply (α μ : Fin n → ℝ) :
    lpLinearHamiltonian α μ = α ⬝ᵥ μ := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `lpLinearHamiltonian α`. -/
theorem contDiff_lpLinearHamiltonian {k : WithTop ℕ∞} (α : Fin n → ℝ) :
    ContDiff ℝ k (lpLinearHamiltonian α) := by
  rw [lpLinearHamiltonian_def]
  exact ContDiff.sum fun a _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) a)

/-- Differentiability of `lpLinearHamiltonian α`. -/
theorem differentiable_lpLinearHamiltonian (α : Fin n → ℝ) :
    Differentiable ℝ (lpLinearHamiltonian α) :=
  (contDiff_lpLinearHamiltonian (k := 1) α).differentiable one_ne_zero

/-- Coordinate gradient of `lpLinearHamiltonian α` is constant equal to `α`. -/
@[simp] theorem grad_lpLinearHamiltonian (α μ : Fin n → ℝ) :
    grad (lpLinearHamiltonian α) μ = α := by
  ext i; rw [grad_apply, lpLinearHamiltonian_def]
  change partialDeriv i (fun y : Fin n → ℝ ↦ ∑ j : Fin n, α j * y j) μ = α i
  rw [partialDeriv_finset_sum Finset.univ (f := fun j (y : Fin n → ℝ) ↦ α j * y j) i
    fun j _ ↦ (differentiableAt_apply j μ).const_mul (α j)]
  simp only [partialDeriv_const_mul, partialDeriv_coord_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Linear generator matrix `𝕄(α)_{a d} = ∑ c, C^d_{a c} α_c` acting on momentum coordinates `μ`. -/
def lpGeneratorMatrix (b : Module.Basis (Fin n) ℝ L) (α : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a d ↦ ∑ c : Fin n, lieStructureConstants b a c d * α c

theorem lpGeneratorMatrix_def (b : Module.Basis (Fin n) ℝ L) (α : Fin n → ℝ) :
    lpGeneratorMatrix b α = Matrix.of fun a d ↦ ∑ c : Fin n, lieStructureConstants b a c d * α c :=
  by rfl

@[simp, grind =] theorem lpGeneratorMatrix_apply (b : Module.Basis (Fin n) ℝ L) (α : Fin n → ℝ)
    (a d : Fin n) : lpGeneratorMatrix b α a d = ∑ c : Fin n, lieStructureConstants b a c d * α c :=
  by rfl

@[simp] theorem lpGeneratorMatrix_zero (b : Module.Basis (Fin n) ℝ L) :
    lpGeneratorMatrix b 0 = 0 := by ext a d; simp

/-- Linearity `𝕄(α + β) = 𝕄(α) + 𝕄(β)` of `lpGeneratorMatrix b`. -/
theorem lpGeneratorMatrix_add (b : Module.Basis (Fin n) ℝ L) (α β : Fin n → ℝ) :
    lpGeneratorMatrix b (α + β) = lpGeneratorMatrix b α + lpGeneratorMatrix b β := by
  ext a d; simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity `𝕄(r • α) = r • 𝕄(α)` of `lpGeneratorMatrix b`. -/
theorem lpGeneratorMatrix_smul (b : Module.Basis (Fin n) ℝ L) (r : ℝ) (α : Fin n → ℝ) :
    lpGeneratorMatrix b (r • α) = r • lpGeneratorMatrix b α := by
  ext a d; simp only [lpGeneratorMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Momentum-parameterized operator `ℕ(μ)_{a c} = ∑ d, C^d_{a c} μ_d` acting on `α`. -/
def lpDualOperatorMatrix (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  plusLiePoissonMatrix b μ

theorem lpDualOperatorMatrix_def (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ) :
    lpDualOperatorMatrix b μ = plusLiePoissonMatrix b μ := by rfl

@[simp, grind =] theorem lpDualOperatorMatrix_apply (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ)
    (a c : Fin n) : lpDualOperatorMatrix b μ a c =
      ∑ d : Fin n, lieStructureConstants b a c d * μ d := by simp [lpDualOperatorMatrix_def]

/-- Skew-symmetry `(ℕ(μ))ᵀ = -ℕ(μ)` of `lpDualOperatorMatrix b μ`. -/
theorem lpDualOperatorMatrix_transpose (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ) :
    (lpDualOperatorMatrix b μ)ᵀ = -lpDualOperatorMatrix b μ :=
  isSkewSymmetricOperatorField_plusLiePoissonMatrix b μ

/-- Dual-action symmetry `𝕄(α) *ᵥ μ = ℕ(μ) *ᵥ α`. -/
theorem lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix (b : Module.Basis (Fin n) ℝ L)
    (α μ : Fin n → ℝ) : lpGeneratorMatrix b α *ᵥ μ = lpDualOperatorMatrix b μ *ᵥ α := by
  ext a; simp only [Matrix.mulVec, dotProduct, lpGeneratorMatrix_apply, lpDualOperatorMatrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Equivalence of the three coordinate forms of the linear Lie–Poisson vector field:
`B⁺(μ) ∇H_α(μ) = 𝕄(α) *ᵥ μ = ℕ(μ) *ᵥ α`. -/
theorem noncanonicalHamiltonianVec_lpLinearHamiltonian (b : Module.Basis (Fin n) ℝ L)
    (α μ : Fin n → ℝ) :
    noncanonicalHamiltonianVec (plusLiePoissonMatrix b) (lpLinearHamiltonian α) μ =
      lpGeneratorMatrix b α *ᵥ μ ∧
      lpGeneratorMatrix b α *ᵥ μ = lpDualOperatorMatrix b μ *ᵥ α := by
  refine ⟨?_, lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix b α μ⟩
  rw [noncanonicalHamiltonianVec_def, grad_lpLinearHamiltonian, ← lpDualOperatorMatrix_def,
    ← lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix]

/-- Infinitesimal conservation `α ⬝ᵥ (𝕄(α) *ᵥ μ) = 0` from skew-symmetry of `ℕ(μ)`. -/
theorem dotProduct_lpGeneratorMatrix_mulVec (b : Module.Basis (Fin n) ℝ L) (α μ : Fin n → ℝ) :
    α ⬝ᵥ (lpGeneratorMatrix b α *ᵥ μ) = 0 := by
  rw [lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix, lpDualOperatorMatrix_def]
  have h0 := (isSkewSymmetricOperatorField_plusLiePoissonMatrix b).noncanonicalBracket_self
    (lpLinearHamiltonian α) μ
  rwa [noncanonicalBracket_apply, grad_lpLinearHamiltonian] at h0

section IntrinsicBridge
variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [FiniteDimensional ℝ L]

/-- Coordinate pairing `lpLinearHamiltonian α μ` agrees with `linearDualHamiltonian` under
`lieDualCoordCLE b`. -/
theorem lpLinearHamiltonian_eq_linearDualHamiltonian (b : Module.Basis (Fin n) ℝ L)
    (α μ : Fin n → ℝ) : lpLinearHamiltonian α μ =
      linearDualHamiltonian (∑ a : Fin n, α a • b a) (lieDualCoordCLE b μ) := by
  rw [lpLinearHamiltonian_apply, linearDualHamiltonian_apply, map_sum, lieDualCoordCLE_apply]
  simp [dotProduct, b.coord_apply, b.repr_self, Finsupp.single_apply]

/-- Intrinsic coadjoint bridge for `𝕄(α) *ᵥ μ`: under `lieDualCoordCLE b`, `𝕄(α) *ᵥ μ` equals
`-infCoadjoint (∑ c, α_c • b_c) (lieDualCoordCLE b μ)` (and `+⁅∑ c, α_c • b_c, μ⁆` in `Dual ℝ L`).
-/
theorem lieDualCoordCLE_lpGeneratorMatrix_mulVec (b : Module.Basis (Fin n) ℝ L)
    (α μ : Fin n → ℝ) : lieDualCoordCLE b (lpGeneratorMatrix b α *ᵥ μ) =
      -infCoadjoint (∑ c : Fin n, α c • b c) (lieDualCoordCLE b μ) := by
  apply (lieDualCoordCLE b).symm.injective; ext a
  rw [ContinuousLinearEquiv.symm_apply_apply, map_neg, Pi.neg_apply, lieDualCoordCLE_symm_apply,
    infCoadjoint_apply, sum_lie, map_sum]
  simp only [Matrix.mulVec, dotProduct, lpGeneratorMatrix_apply, smul_lie, map_smul, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hba : (lieDualCoordCLE b μ) ⁅b c, b a⁆ =
      -∑ d : Fin n, lieStructureConstants b a c d * μ d := by
    rw [← lie_skew (b c) (b a), map_neg, lieDualCoordCLE_apply,
      LinearMap.coe_toContinuousLinearMap']
    simp [b.coord_apply, lieStructureConstants_apply, mul_comm]
  rw [hba, mul_neg, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Intrinsic coadjoint bridge for `ℕ(μ) *ᵥ α`: under `lieDualCoordCLE b`, `ℕ(μ) *ᵥ α` equals
`-infCoadjoint (∑ c, α_c • b_c) (lieDualCoordCLE b μ)`. -/
theorem lieDualCoordCLE_lpDualOperatorMatrix_mulVec (b : Module.Basis (Fin n) ℝ L)
    (μ α : Fin n → ℝ) : lpDualOperatorMatrix b μ *ᵥ α =
      (lieDualCoordCLE b).symm (-infCoadjoint (∑ c : Fin n, α c • b c) (lieDualCoordCLE b μ)) := by
  rw [← lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix,
    ← lieDualCoordCLE_lpGeneratorMatrix_mulVec, ContinuousLinearEquiv.symm_apply_apply]

end IntrinsicBridge
end Operators

/-! ### 2. Casimir Kernel Characterization and Orbit-Nullity Formula (Remark 4.1) -/

section OrbitNullity
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A function `C : (Fin n → ℝ) → ℝ` is a Casimir of `plusLiePoissonMatrix b` iff `grad C μ` lies
in the kernel of `lpDualOperatorMatrix b μ` at every momentum `μ`. -/
theorem isCasimirInvariant_plusLiePoissonMatrix_iff_ker (b : Module.Basis (Fin n) ℝ L)
    (C : (Fin n → ℝ) → ℝ) : IsCasimirInvariant (plusLiePoissonMatrix b) C ↔
      ∀ μ : Fin n → ℝ, lpDualOperatorMatrix b μ *ᵥ grad C μ = 0 := by
  refine ⟨fun hC μ ↦ ?_, fun hker H μ ↦ ?_⟩
  · ext a
    have ha := hC (fun ν ↦ ν a) μ
    rw [(isSkewSymmetricOperatorField_plusLiePoissonMatrix b).noncanonicalBracket_swap,
      noncanonicalBracket_apply, grad_coord, neg_eq_zero] at ha
    simpa only [lpDualOperatorMatrix_def, Pi.zero_apply, dotProduct, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using ha
  · rw [(isSkewSymmetricOperatorField_plusLiePoissonMatrix b).noncanonicalBracket_swap,
      noncanonicalBracket_apply, ← lpDualOperatorMatrix_def, hker μ, dotProduct_zero, neg_zero]

/-- Nullity `k(μ₀) = dim ker ℕ(μ₀)` of `lpDualOperatorMatrix b μ₀` at momentum `μ₀`. -/
def lpNullity (b : Module.Basis (Fin n) ℝ L) (μ₀ : Fin n → ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (lpDualOperatorMatrix b μ₀)))

theorem lpNullity_def (b : Module.Basis (Fin n) ℝ L) (μ₀ : Fin n → ℝ) :
    lpNullity b μ₀ = Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (lpDualOperatorMatrix b μ₀))) :=
  by rfl

/-- Infinitesimal coadjoint orbit dimension `dim im ℕ(μ₀)` at momentum `μ₀`. -/
def lpOrbitDim (b : Module.Basis (Fin n) ℝ L) (μ₀ : Fin n → ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Matrix.toLin' (lpDualOperatorMatrix b μ₀)))

theorem lpOrbitDim_def (b : Module.Basis (Fin n) ℝ L) (μ₀ : Fin n → ℝ) :
    lpOrbitDim b μ₀ =
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (lpDualOperatorMatrix b μ₀))) := by rfl

/-- **Coadjoint Rank–Nullity Identity**: `k(μ₀) + dim O_{μ₀} = n` for every `μ₀ : Fin n → ℝ`. -/
theorem lpNullity_add_lpOrbitDim (b : Module.Basis (Fin n) ℝ L) (μ₀ : Fin n → ℝ) :
    lpNullity b μ₀ + lpOrbitDim b μ₀ = n := by
  rw [lpNullity_def, lpOrbitDim_def, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (lpDualOperatorMatrix b μ₀))).trans
    (Module.finrank_fin_fun ℝ)

/-- **Independent-Casimir Nullity Bound `d ≤ k(μ₀)`**: if `d` Casimirs of `plusLiePoissonMatrix b`
have linearly independent gradients at `μ₀`, then `d ≤ lpNullity b μ₀`. -/
theorem le_lpNullity_of_casimir_linearIndependent {d : ℕ} (b : Module.Basis (Fin n) ℝ L)
    {C : Fin d → (Fin n → ℝ) → ℝ} (hC : ∀ j, IsCasimirInvariant (plusLiePoissonMatrix b) (C j))
    {μ₀ : Fin n → ℝ} (hli : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀)) :
    d ≤ lpNullity b μ₀ := by
  let K := LinearMap.ker (Matrix.toLin' (lpDualOperatorMatrix b μ₀))
  have hmem : ∀ j : Fin d, grad (C j) μ₀ ∈ K := fun j ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (isCasimirInvariant_plusLiePoissonMatrix_iff_ker b (C j)).mp (hC j) μ₀
  let v : Fin d → K := fun j ↦ ⟨grad (C j) μ₀, hmem j⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp K.subtype hli
  simpa only [Fintype.card_fin, lpNullity_def] using hv.fintype_card_le_finrank

/-- Coordinate kernel equivalence with `lieAnnihilator`: `α ∈ ker ℕ(μ₀)` iff `∑ c, α_c • b_c` lies
in `(lieAnnihilator ℝ L (lieDualCoordCLE b μ₀ : Module.Dual ℝ L))` (when `L` is topological). -/
theorem lpNullity_eq_finrank_lieAnnihilator [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (μ₀ : Fin n → ℝ) :
    lpNullity b μ₀ = Module.finrank ℝ
      (lieAnnihilator ℝ L (lieDualCoordCLE b μ₀ : Module.Dual ℝ L)).toSubmodule := by
  let K := LinearMap.ker (Matrix.toLin' (lpDualOperatorMatrix b μ₀))
  let A := (lieAnnihilator ℝ L (lieDualCoordCLE b μ₀ : Module.Dual ℝ L)).toSubmodule
  have hmem : ∀ α : Fin n → ℝ, α ∈ K ↔ b.equivFun.symm α ∈ A := fun α ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply,
      show b.equivFun.symm α = ∑ c : Fin n, α c • b c from b.equivFun_symm_apply α,
      lieDualCoordCLE_lpDualOperatorMatrix_mulVec b μ₀ α, ContinuousLinearEquiv.map_eq_zero_iff,
      neg_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun η ↦ ?_⟩
    · rw [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator]
      ext η; simp only [Module.Dual.lie_apply, LinearMap.zero_apply, ContinuousLinearMap.coe_coe]
      have h' := DFunLike.congr_fun h η
      rw [infCoadjoint_apply, zero_apply] at h'
      exact neg_eq_zero.mpr h'
    · rw [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator] at h
      have hη := LinearMap.congr_fun h η
      simp only [Module.Dual.lie_apply, LinearMap.zero_apply, ContinuousLinearMap.coe_coe,
        neg_eq_zero] at hη
      rw [infCoadjoint_apply]; exact hη
  let e : K ≃ₗ[ℝ] A := LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨b.equivFun.symm x.1, (hmem x.1).mp x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add b.equivFun.symm x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul b.equivFun.symm r x.1) }
    ⟨fun x y hxy ↦ Subtype.ext (b.equivFun.symm.injective (congrArg Subtype.val hxy)),
     fun z ↦ ⟨⟨b.equivFun z.1, (hmem (b.equivFun z.1)).mpr (by simp [z.2])⟩,
       Subtype.ext (b.equivFun.symm_apply_apply z.1)⟩⟩
  rw [lpNullity_def]; exact e.finrank_eq

/-- **Coadjoint-Orbit Invariance of `k(μ₀)` and `dim O_{μ₀}`**: if `μ₁` lies in the coadjoint
orbit of `μ₀` on a Lie group `G`, then `lpNullity b μ₁ = lpNullity b μ₀` and
`lpOrbitDim b μ₁ = lpOrbitDim b μ₀`. -/
theorem lpNullity_eq_of_mem_rightCoadjointOrbit
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G]
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) {μ₀ μ₁ : Fin n → ℝ}
    (horb : lieDualCoordCLE b μ₁ ∈ rightCoadjointOrbit (lieDualCoordCLE b μ₀)) :
    lpNullity b μ₁ = lpNullity b μ₀ ∧ lpOrbitDim b μ₁ = lpOrbitDim b μ₀ := by
  obtain ⟨g, hg⟩ := (mem_rightCoadjointOrbit_iff _ _).mp horb
  let L := GroupLieAlgebra I G
  let f : L ≃ₗ⁅ℝ⁆ L := Lie.tangentAd (I := I) g
  let fL : L →ₗ⁅ℝ⁆ L := f
  have hcomp : (lieDualCoordCLE b μ₀ : Module.Dual ℝ L).comp (fL : L →ₗ[ℝ] L) =
      (lieDualCoordCLE b μ₁ : Module.Dual ℝ L) := by
    ext ξ; rw [← hg, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, rightCoadjoint_apply]
    exact congrArg (lieDualCoordCLE b μ₀) (Lie.tangentAd_apply (I := I) g ξ)
  have hann := Module.Dual.lieAnnihilator_eq_comap f.surjective hcomp
  let eqv : (lieAnnihilator ℝ L (lieDualCoordCLE b μ₁ : Module.Dual ℝ L)).toSubmodule ≃ₗ[ℝ]
      (lieAnnihilator ℝ L (lieDualCoordCLE b μ₀ : Module.Dual ℝ L)).toSubmodule :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨f x.1, by
          let y : L := x.1
          have hy : y ∈ lieAnnihilator ℝ L (lieDualCoordCLE b μ₁ : Module.Dual ℝ L) := x.2
          rwa [hann, LieSubalgebra.mem_comap] at hy⟩
        map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul f r x.1) }
      ⟨fun x y hxy ↦ Subtype.ext (f.injective (congrArg Subtype.val hxy)),
       fun z ↦ ⟨⟨f.symm z.1, by
         rw [LieSubalgebra.mem_toSubmodule, hann, LieSubalgebra.mem_comap]
         change f (f.symm z.1) ∈ _; rw [f.apply_symm_apply]; exact z.2⟩,
         Subtype.ext (f.apply_symm_apply z.1)⟩⟩
  have hnull : lpNullity b μ₁ = lpNullity b μ₀ := by
    rw [lpNullity_eq_finrank_lieAnnihilator, lpNullity_eq_finrank_lieAnnihilator]
    exact eqv.finrank_eq
  refine ⟨hnull, ?_⟩
  have h0 := lpNullity_add_lpOrbitDim b μ₀
  have h1 := lpNullity_add_lpOrbitDim b μ₁
  omega

/-- Concrete `SE(3)` generic-versus-exceptional orbit-dimension comparison: `se3PoissonField` has
generic nullity `2` (4D orbit) at `y_reg = se3State 0 ![0, 0, 1]`, and jumps to exceptional
nullity `4 > 2` (2D sphere orbit) at `y_exc = se3State ![0, 0, 1] 0`. -/
theorem se3PoissonField_nullity_four_vs_two :
    let yReg := se3State 0 ![0, 0, 1]
    let yExc := se3State ![0, 0, 1] 0
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (se3PoissonField yReg))) = 2 ∧
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (se3PoissonField yReg))) = 4 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (se3PoissonField yExc))) = 4 ∧
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (se3PoissonField yExc))) = 2 := by
  intro yReg yExc
  have hzero : se3State 0 0 = 0 := by
    rw [← se3State_angMom_linMom 0]
    congr 1 <;> ext i <;> simp
  let φReg : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![v 0, v 1, v 3, v 4]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hkerReg : LinearMap.ker (Matrix.toLin' (se3PoissonField yReg)) = LinearMap.ker φReg := by
    ext v; rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply]
    conv_lhs => rw [← se3State_angMom_linMom v]
    rw [se3PoissonField_mulVec_se3State]
    constructor <;> intro h
    · have hm : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ se3LinMom v = 0 := by
        ext i; simpa [yReg] using congrFun (congrArg se3AngMom h) i
      have hp : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ se3AngMom v = 0 := by
        ext i; simpa [yReg] using congrFun (congrArg se3LinMom h) i
      have hv0 : v 0 = 0 := by have z := congrFun hp 1; simp at z; linarith
      have hv1 : v 1 = 0 := by have z := congrFun hp 0; simp at z; linarith
      have hv3 : v 3 = 0 := by have z := congrFun hm 1; simp at z; linarith
      have hv4 : v 4 = 0 := by have z := congrFun hm 0; simp at z; linarith
      ext i; fin_cases i <;> simp [φReg, hv0, hv1, hv3, hv4]
    · have hv0 : v 0 = 0 := congrFun h 0; have hv1 : v 1 = 0 := congrFun h 1
      have hv3 : v 3 = 0 := congrFun h 2; have hv4 : v 4 = 0 := congrFun h 3
      rw [← hzero]; congr 1
      · ext i; fin_cases i <;> simp [yReg, hv3, hv4]
      · ext i; fin_cases i <;> simp [yReg, hv0, hv1]
  have hsurjReg : Surjective φReg :=
    fun w ↦ ⟨![w 0, w 1, 0, w 2, w 3, 0], by ext i; fin_cases i <;> rfl⟩
  have hdimReg : Module.finrank ℝ (LinearMap.ker φReg) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker φReg
    rw [LinearMap.range_eq_top.mpr hsurjReg, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hr
    omega
  let φExc : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hkerExc : LinearMap.ker (Matrix.toLin' (se3PoissonField yExc)) = LinearMap.ker φExc := by
    ext v; rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply]
    conv_lhs => rw [← se3State_angMom_linMom v]
    rw [se3PoissonField_mulVec_se3State]
    constructor <;> intro h
    · have hm : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ se3AngMom v = 0 := by
        ext i; simpa [yExc] using congrFun (congrArg se3AngMom h) i
      have hv0 : v 0 = 0 := by have z := congrFun hm 1; simp at z; linarith
      have hv1 : v 1 = 0 := by have z := congrFun hm 0; simp at z; linarith
      ext i; fin_cases i <;> simp [φExc, hv0, hv1]
    · have hv0 : v 0 = 0 := congrFun h 0; have hv1 : v 1 = 0 := congrFun h 1
      rw [← hzero]; congr 1
      · ext i; fin_cases i <;> simp [yExc, hv0, hv1]
      · ext i; fin_cases i <;> simp [yExc]
  have hsurjExc : Surjective φExc :=
    fun w ↦ ⟨![w 0, w 1, 0, 0, 0, 0], by ext i; fin_cases i <;> rfl⟩
  have hdimExc : Module.finrank ℝ (LinearMap.ker φExc) = 4 := by
    have hr := LinearMap.finrank_range_add_finrank_ker φExc
    rw [LinearMap.range_eq_top.mpr hsurjExc, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hr
    omega
  have hkR : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (se3PoissonField yReg))) = 2 := by
    rwa [hkerReg]
  have hkE : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (se3PoissonField yExc))) = 4 := by
    rwa [hkerExc]
  have hrR := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (se3PoissonField yReg))
  have hrE := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (se3PoissonField yExc))
  rw [Module.finrank_fin_fun, hkR] at hrR
  rw [Module.finrank_fin_fun, hkE] at hrE
  exact ⟨hkR, by omega, hkE, by omega⟩

end OrbitNullity

/-! ### 3. Exponential Transformation `𝕋(t, α) μ₀ = exp(t 𝕄(α)) μ₀` and Poisson Congruence -/

section ExponentialTransform
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Single-generator LPNet exponential transformation `𝕋(t, α) μ₀ = exp(t • 𝕄(α)) *ᵥ μ₀`. -/
def lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ) (α μ₀ : Fin n → ℝ) : Fin n → ℝ :=
  NormedSpace.exp (t • lpGeneratorMatrix b α) *ᵥ μ₀

theorem lpTransform_def (b : Module.Basis (Fin n) ℝ L) (t : ℝ) (α : Fin n → ℝ) :
    lpTransform b t α = fun μ₀ ↦ NormedSpace.exp (t • lpGeneratorMatrix b α) *ᵥ μ₀ := by rfl

@[grind =] theorem lpTransform_apply (b : Module.Basis (Fin n) ℝ L) (t : ℝ)
    (α μ₀ : Fin n → ℝ) : lpTransform b t α μ₀ = NormedSpace.exp (t • lpGeneratorMatrix b α) *ᵥ μ₀ :=
  by rfl

@[simp] theorem lpTransform_zero_time (b : Module.Basis (Fin n) ℝ L) (α μ₀ : Fin n → ℝ) :
    lpTransform b 0 α μ₀ = μ₀ := by simp [lpTransform_apply]

@[simp] theorem lpTransform_zero_alpha (b : Module.Basis (Fin n) ℝ L) (t : ℝ) (μ₀ : Fin n → ℝ) :
    lpTransform b t 0 μ₀ = μ₀ := by simp [lpTransform_apply]

/-- Scaling trade-off `𝕋(t, r • α) = 𝕋(t * r, α)`. -/
theorem lpTransform_smul_alpha (b : Module.Basis (Fin n) ℝ L) (t r : ℝ) (α μ₀ : Fin n → ℝ) :
    lpTransform b t (r • α) μ₀ = lpTransform b (t * r) α μ₀ := by
  rw [lpTransform_apply, lpGeneratorMatrix_smul, smul_smul, lpTransform_apply]

/-- One-parameter group law `𝕋(s, α) (𝕋(t, α) μ₀) = 𝕋(s + t, α) μ₀`. -/
theorem lpTransform_add_time (b : Module.Basis (Fin n) ℝ L) (s t : ℝ) (α μ₀ : Fin n → ℝ) :
    lpTransform b s α (lpTransform b t α μ₀) = lpTransform b (s + t) α μ₀ := by
  let M := lpGeneratorMatrix b α
  rw [lpTransform_apply, lpTransform_apply, Matrix.mulVec_mulVec,
    ← Matrix.exp_add_of_commute (s • M) (t • M)
      (Commute.refl M |>.smul_left s |>.smul_right t), ← add_smul, lpTransform_apply]

/-- Exact time-reversal inverse `𝕋(-t, α) (𝕋(t, α) μ₀) = μ₀`. -/
@[simp] theorem lpTransform_neg_time_apply (b : Module.Basis (Fin n) ℝ L) (t : ℝ)
    (α μ₀ : Fin n → ℝ) : lpTransform b (-t) α (lpTransform b t α μ₀) = μ₀ := by
  rw [lpTransform_add_time, neg_add_cancel, lpTransform_zero_time]

/-- Bijectivity of `lpTransform b t α` on `Fin n → ℝ`. -/
theorem bijective_lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ) (α : Fin n → ℝ) :
    Bijective (lpTransform b t α) :=
  Function.bijective_iff_has_inverse.mpr ⟨lpTransform b (-t) α,
    lpTransform_neg_time_apply b t α,
    fun μ₀ ↦ by simpa using lpTransform_neg_time_apply b (-t) α μ₀⟩

/-- `s ↦ lpTransform b s α μ₀` solves the linear Lie–Poisson ODE `μ'(t) = 𝕄(α) *ᵥ μ(t)`. -/
theorem hasDerivAt_lpTransform (b : Module.Basis (Fin n) ℝ L) (α μ₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lpTransform b s α μ₀)
      (lpGeneratorMatrix b α *ᵥ lpTransform b t α μ₀) t := by
  open scoped Matrix.Norms.Operator in
  let M := lpGeneratorMatrix b α
  have hentry (i j : Fin n) :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) i j)
        ((M * NormedSpace.exp (t • M)) i j) t := by
    have hd := hasDerivAt_exp_smul_entry M t i j
    have hcomm : NormedSpace.exp (t • M) * M = M * NormedSpace.exp (t • M) :=
      (Commute.refl M |>.smul_left t).exp_left.eq
    rwa [hcomm] at hd
  rw [hasDerivAt_pi]; intro i
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin n, NormedSpace.exp (s • M) i j * μ₀ j)
      (∑ j : Fin n, (M * NormedSpace.exp (t • M)) i j * μ₀ j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hentry i j).mul_const (μ₀ j)
  refine hsum.congr_deriv ?_
  rw [lpTransform_apply, Matrix.mulVec_mulVec]; rfl

/-- Conservation of `lpLinearHamiltonian α` along its own exponential flow `lpTransform b t α`. -/
theorem lpLinearHamiltonian_lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ)
    (α μ₀ : Fin n → ℝ) :
    lpLinearHamiltonian α (lpTransform b t α μ₀) = lpLinearHamiltonian α μ₀ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ lpLinearHamiltonian α (lpTransform b r α μ₀)) 0 s :=
    fun s ↦ by
      have hc := hasDerivAt_dotProduct (hasDerivAt_const s α) (hasDerivAt_lpTransform b α μ₀ s)
      simpa only [lpLinearHamiltonian_apply, zero_dotProduct, zero_add,
        dotProduct_lpGeneratorMatrix_mulVec] using hc
  exact (is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0).trans (by rw [lpTransform_zero_time])

@[simp] theorem dotProduct_lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ)
    (α μ₀ : Fin n → ℝ) : α ⬝ᵥ lpTransform b t α μ₀ = α ⬝ᵥ μ₀ :=
  lpLinearHamiltonian_lpTransform b t α μ₀

private lemma sum_mul_sum_reindex {n : ℕ} (A B : Fin n → Fin n → ℝ) (α μ : Fin n → ℝ) :
    (∑ j : Fin n, (∑ c : Fin n, A j c * α c) * ∑ k : Fin n, B j k * μ k) =
      ∑ c : Fin n, ∑ k : Fin n, (∑ j : Fin n, A j c * B j k) * (α c * μ k) := by
  calc (∑ j : Fin n, (∑ c : Fin n, A j c * α c) * ∑ k : Fin n, B j k * μ k)
      = ∑ j : Fin n, ∑ c : Fin n, ∑ k : Fin n, A j c * B j k * (α c * μ k) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ c : Fin n, ∑ j : Fin n, ∑ k : Fin n, A j c * B j k * (α c * μ k) := Finset.sum_comm
    _ = ∑ c : Fin n, ∑ k : Fin n, (∑ j : Fin n, A j c * B j k) * (α c * μ k) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

/-- Infinitesimal Poisson derivation identity `𝕄(α) B⁺(μ) + B⁺(μ) 𝕄(α)ᵀ = B⁺(𝕄(α) *ᵥ μ)` proved
directly from the structure-constant Jacobi identity `lieStructureConstants_jacobi`. -/
theorem lpGeneratorMatrix_plusLiePoissonMatrix_derivation (b : Module.Basis (Fin n) ℝ L)
    (α μ : Fin n → ℝ) :
    lpGeneratorMatrix b α * plusLiePoissonMatrix b μ +
      plusLiePoissonMatrix b μ * (lpGeneratorMatrix b α)ᵀ =
      plusLiePoissonMatrix b (lpGeneratorMatrix b α *ᵥ μ) := by
  ext a e
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, lpGeneratorMatrix_apply,
    plusLiePoissonMatrix_apply, Matrix.mulVec, dotProduct]
  have hL1 := sum_mul_sum_reindex
    (fun j c ↦ lieStructureConstants b a c j) (fun j k ↦ lieStructureConstants b j e k) α μ
  have hL2 : (∑ j : Fin n, (∑ k : Fin n, lieStructureConstants b a j k * μ k) *
      ∑ c : Fin n, lieStructureConstants b e c j * α c) =
      ∑ c : Fin n, ∑ k : Fin n,
        (∑ j : Fin n, lieStructureConstants b e c j * lieStructureConstants b a j k) *
          (α c * μ k) := by
    have hcomm : (∑ j : Fin n, (∑ k : Fin n, lieStructureConstants b a j k * μ k) *
        ∑ c : Fin n, lieStructureConstants b e c j * α c) =
        ∑ j : Fin n, (∑ c : Fin n, lieStructureConstants b e c j * α c) *
          ∑ k : Fin n, lieStructureConstants b a j k * μ k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hcomm.trans (sum_mul_sum_reindex
      (fun j c ↦ lieStructureConstants b e c j) (fun j k ↦ lieStructureConstants b a j k) α μ)
  have hR : (∑ j : Fin n, lieStructureConstants b a e j *
      ∑ k : Fin n, (∑ c : Fin n, lieStructureConstants b j c k * α c) * μ k) =
      ∑ c : Fin n, ∑ k : Fin n,
        (∑ j : Fin n, lieStructureConstants b a e j * lieStructureConstants b j c k) *
          (α c * μ k) := by
    calc (∑ j : Fin n, lieStructureConstants b a e j *
          ∑ k : Fin n, (∑ c : Fin n, lieStructureConstants b j c k * α c) * μ k)
        = ∑ j : Fin n, ∑ c : Fin n, ∑ k : Fin n,
            lieStructureConstants b a e j * lieStructureConstants b j c k * (α c * μ k) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]
            have hjk : (∑ k : Fin n, lieStructureConstants b a e j *
                ((∑ c : Fin n, lieStructureConstants b j c k * α c) * μ k)) =
                ∑ k : Fin n, ∑ c : Fin n,
                  lieStructureConstants b a e j * lieStructureConstants b j c k * (α c * μ k) :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun c _ ↦ by ring
            rw [hjk, Finset.sum_comm]
      _ = ∑ c : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            lieStructureConstants b a e j * lieStructureConstants b j c k * (α c * μ k) :=
          Finset.sum_comm
      _ = ∑ c : Fin n, ∑ k : Fin n,
            (∑ j : Fin n, lieStructureConstants b a e j * lieStructureConstants b j c k) *
              (α c * μ k) :=
          Finset.sum_congr rfl fun c _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hL1, hL2, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul]; congr 1
  have hjac := lieStructureConstants_jacobi b a e c k
  have hterm : ∀ j : Fin n,
      lieStructureConstants b a c j * lieStructureConstants b j e k +
        lieStructureConstants b e c j * lieStructureConstants b a j k -
        lieStructureConstants b a e j * lieStructureConstants b j c k =
      lieStructureConstants b a j k * lieStructureConstants b e c j +
        lieStructureConstants b e j k * lieStructureConstants b c a j +
        lieStructureConstants b c j k * lieStructureConstants b a e j := fun j ↦ by
    rw [lieStructureConstants_skew b j e k, lieStructureConstants_skew b c a j,
      lieStructureConstants_skew b j c k]
    ring
  suffices hsub : (∑ j : Fin n, (lieStructureConstants b a c j * lieStructureConstants b j e k +
      lieStructureConstants b e c j * lieStructureConstants b a j k -
      lieStructureConstants b a e j * lieStructureConstants b j c k)) = 0 by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsub
    linarith
  simp_rw [hterm]
  exact hjac

/-- Exponential matrix congruence `E B⁺(μ) Eᵀ = B⁺(E *ᵥ μ)` for `E = exp(t • 𝕄(α))`. -/
theorem exp_lpGeneratorMatrix_congr_plusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) (t : ℝ)
    (α μ : Fin n → ℝ) :
    let E := NormedSpace.exp (t • lpGeneratorMatrix b α)
    E * plusLiePoissonMatrix b μ * Eᵀ = plusLiePoissonMatrix b (E *ᵥ μ) := by
  intro E
  let M := lpGeneratorMatrix b α
  let Em : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp ((-s) • M)
  let Ep : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp (s • M)
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ plusLiePoissonMatrix b (Ep s *ᵥ μ)
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ Em s * B s * (Em s)ᵀ
  have hEm (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun r ↦ Em r i j) (-(Em s * M) i j) s := by
    have hd := (hasDerivAt_exp_smul_entry M (-s) i j).comp s (hasDerivAt_id s).neg
    simpa only [Function.comp_def, Matrix.neg_apply, mul_neg, mul_one] using hd
  have hEmT (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun r ↦ (Em r)ᵀ i j) (-(Mᵀ * (Em s)ᵀ) i j) s := by
    have hd := hEm s j i
    have htr : -(Em s * M) j i = -(Mᵀ * (Em s)ᵀ) i j := by rw [← Matrix.transpose_mul]; rfl
    simpa only [Matrix.transpose_apply, htr] using hd
  have hB (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun r ↦ B r i j) (plusLiePoissonMatrix b (M *ᵥ (Ep s *ᵥ μ)) i j) s := by
    have hμ := hasDerivAt_lpTransform b α μ s
    have hsum : HasDerivAt
        (fun r ↦ ∑ d : Fin n, lieStructureConstants b i j d * lpTransform b r α μ d)
        (∑ d : Fin n, lieStructureConstants b i j d * (M *ᵥ lpTransform b s α μ) d) s :=
      HasDerivAt.fun_sum fun d _ ↦
        ((hasDerivAt_pi.mp hμ) d).const_mul (lieStructureConstants b i j d)
    simpa only [B, Ep, plusLiePoissonMatrix_apply, lpTransform_apply] using hsum
  have hmul_deriv {P Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {P' Q' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
      (hP : ∀ i j, HasDerivAt (fun r ↦ P r i j) (P' i j) s)
      (hQ : ∀ i j, HasDerivAt (fun r ↦ Q r i j) (Q' i j) s) (i j : Fin n) :
      HasDerivAt (fun r ↦ (P r * Q r) i j) ((P' * Q s + P s * Q') i j) s := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hP i k).fun_mul (hQ k j)
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hs
  have hF0 (s : ℝ) (i j : Fin n) : HasDerivAt (fun r ↦ F r i j) 0 s := by
    have h12 := hmul_deriv (hEm s) (hB s)
    have h123 := hmul_deriv h12 (hEmT s) i j
    refine h123.congr_deriv ?_
    have hder := lpGeneratorMatrix_plusLiePoissonMatrix_derivation b α (Ep s *ᵥ μ)
    have halg : (-(Em s * M) * B s + Em s * plusLiePoissonMatrix b (M *ᵥ (Ep s *ᵥ μ))) * (Em s)ᵀ +
        (Em s * B s) * -(Mᵀ * (Em s)ᵀ) = 0 := by
      calc (-(Em s * M) * B s + Em s * plusLiePoissonMatrix b (M *ᵥ (Ep s *ᵥ μ))) * (Em s)ᵀ +
            (Em s * B s) * -(Mᵀ * (Em s)ᵀ)
          = Em s * (plusLiePoissonMatrix b (M *ᵥ (Ep s *ᵥ μ)) - (M * B s + B s * Mᵀ)) *
              (Em s)ᵀ := by
              noncomm_ring
        _ = 0 := by rw [← hder, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    exact congrFun (congrFun halg i) j
  have hFeq : F t = F 0 := by
    ext i j
    exact is_const_of_deriv_eq_zero (fun s ↦ (hF0 s i j).differentiableAt)
      (fun s ↦ (hF0 s i j).deriv) t 0
  have hF_zero : F 0 = plusLiePoissonMatrix b μ := by
    simp [F, Em, B, Ep]
  have hEpEm : Ep t * Em t = 1 := by
    dsimp only [Ep, Em]
    rw [← Matrix.exp_add_of_commute (t • M) ((-t) • M)
      (Commute.refl M |>.smul_left t |>.smul_right (-t)), ← add_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero]
  have hEmTEpT : (Em t)ᵀ * (Ep t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hEpEm, Matrix.transpose_one]
  calc E * plusLiePoissonMatrix b μ * Eᵀ
      = Ep t * F t * (Ep t)ᵀ := by rw [hFeq, hF_zero]
    _ = (Ep t * Em t) * B t * ((Em t)ᵀ * (Ep t)ᵀ) := by simp only [F, Matrix.mul_assoc]
    _ = plusLiePoissonMatrix b (E *ᵥ μ) := by rw [hEpEm, hEmTEpT, Matrix.one_mul, Matrix.mul_one]

private lemma differentiable_lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ) (α : Fin n → ℝ) :
    Differentiable ℝ (lpTransform b t α) := by
  let E := NormedSpace.exp (t • lpGeneratorMatrix b α)
  exact differentiable_pi.mpr fun i ↦ by
    simpa only [lpTransform_apply, Matrix.mulVec, dotProduct] using
      Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (E i j)

private lemma coordJacobianMatrix_lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ)
    (α μ : Fin n → ℝ) :
    coordJacobianMatrix (lpTransform b t α) μ = NormedSpace.exp (t • lpGeneratorMatrix b α) := by
  let E := NormedSpace.exp (t • lpGeneratorMatrix b α)
  ext i j; rw [coordJacobianMatrix_apply]
  change partialDeriv j (fun ν : Fin n → ℝ ↦ ∑ k : Fin n, E i k * ν k) μ = E i j
  rw [partialDeriv_finset_sum Finset.univ (f := fun k (ν : Fin n → ℝ) ↦ E i k * ν k) j
    fun k _ ↦ (differentiableAt_apply k μ).const_mul (E i k)]
  simp only [partialDeriv_const_mul, partialDeriv_coord_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **LPNets Exponential Poisson Theorem**: `lpTransform b t α` is an exact coordinate Poisson map
for both `plusLiePoissonMatrix b` and `minusLiePoissonMatrix b`. -/
theorem isPoissonMap_lpTransform (b : Module.Basis (Fin n) ℝ L) (t : ℝ) (α : Fin n → ℝ) :
    IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b) (lpTransform b t α) ∧
      IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b) (lpTransform b t α) := by
  have hd := differentiable_lpTransform b t α
  have hminus : ∀ ν, minusLiePoissonMatrix b ν = -plusLiePoissonMatrix b ν := fun ν ↦ by
    ext i j; rw [minusLiePoissonMatrix_apply, Matrix.neg_apply, plusLiePoissonMatrix_apply]
  refine ⟨(isPoissonMap_iff_coordJacobianMatrix hd).mpr fun μ ↦ ?_,
    (isPoissonMap_iff_coordJacobianMatrix hd).mpr fun μ ↦ ?_⟩
  · rw [coordJacobianMatrix_lpTransform, lpTransform_apply]
    exact exp_lpGeneratorMatrix_congr_plusLiePoissonMatrix b t α μ
  · rw [coordJacobianMatrix_lpTransform, lpTransform_apply, hminus, hminus, Matrix.mul_neg,
      Matrix.neg_mul, exp_lpGeneratorMatrix_congr_plusLiePoissonMatrix]

/-- **LPNets Exponential Casimir Conservation**: every differentiable Casimir invariant `C` of
`plusLiePoissonMatrix b` is conserved identically by `lpTransform b t α`. -/
theorem lpTransform_conserves_casimir (b : Module.Basis (Fin n) ℝ L)
    {C : (Fin n → ℝ) → ℝ} (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C)
    (hCd : Differentiable ℝ C) (t : ℝ) (α μ₀ : Fin n → ℝ) :
    C (lpTransform b t α μ₀) = C μ₀ := by
  have htraj : ∀ s : ℝ, HasDerivAt (fun r ↦ lpTransform b r α μ₀)
      (noncanonicalHamiltonianVec (plusLiePoissonMatrix b) (lpLinearHamiltonian α)
        (lpTransform b s α μ₀)) s := fun s ↦ by
    rw [(noncanonicalHamiltonianVec_lpLinearHamiltonian b α (lpTransform b s α μ₀)).1]
    exact hasDerivAt_lpTransform b α μ₀ s
  simpa only [lpTransform_zero_time] using hC.eq_of_hasDerivAt hCd htraj t

/-- **Intrinsic Coadjoint Exponential Identification**: on any finite-dimensional real Lie group
`G`, `lpTransform b t α μ₀` represents `rightCoadjoint (mulInvariantExp ((-t) • ∑ c, α_c • b_c))`
under `lieDualCoordCLE b`, and hence preserves every coadjoint orbit `rightCoadjointOrbit`. -/
theorem lieDualCoordCLE_lpTransform_eq_rightCoadjoint
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [T2Space G]
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (t : ℝ) (α μ₀ : Fin n → ℝ) :
    lieDualCoordCLE b (lpTransform b t α μ₀) =
      rightCoadjoint (mulInvariantExp (I := I) (G := G) ((-t) • ∑ c : Fin n, α c • b c))
        (lieDualCoordCLE b μ₀) ∧
      lieDualCoordCLE b (lpTransform b t α μ₀) ∈ rightCoadjointOrbit (lieDualCoordCLE b μ₀) := by
  let ξ : GroupLieAlgebra I G := ∑ c : Fin n, α c • b c
  let A : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := infCoadjoint (-ξ)
  let eL : (Fin n → ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (lieDualCoordCLE b).toContinuousLinearMap
  let f : ℝ → (E →L[ℝ] ℝ) := fun s ↦ eL (lpTransform b s α μ₀)
  let g : ℝ → (E →L[ℝ] ℝ) := fun s ↦
    rightCoadjoint (mulInvariantExp (I := I) (G := G) (s • (-ξ))) (lieDualCoordCLE b μ₀)
  have hf (s : ℝ) : HasDerivAt f (A (f s)) s := by
    have hd := eL.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_lpTransform b α μ₀ s)
    refine hd.congr_deriv ?_
    change lieDualCoordCLE b (lpGeneratorMatrix b α *ᵥ lpTransform b s α μ₀) =
      infCoadjoint (-ξ) (lieDualCoordCLE b (lpTransform b s α μ₀))
    rw [lieDualCoordCLE_lpGeneratorMatrix_mulVec]
    ext η; dsimp only [ξ]
    rw [neg_apply, infCoadjoint_apply, infCoadjoint_apply, neg_lie, map_neg]
  have hg (s : ℝ) : HasDerivAt g (A (g s)) s :=
    (hasDerivAt_rightCoadjoint_mulInvariantExp_smul (I := I) (G := G) (-ξ)
      (lieDualCoordCLE b μ₀)).2.1 s
  have hv : ∀ _ : ℝ, LipschitzOnWith ‖A‖₊ A univ := fun _ ↦ A.lipschitzWith.lipschitzOnWith
  have hinit : f 0 = g 0 := by
    change lieDualCoordCLE b (lpTransform b 0 α μ₀) =
      rightCoadjoint (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • (-ξ))) (lieDualCoordCLE b μ₀)
    rw [lpTransform_zero_time, zero_smul, mulInvariantExp_zero, rightCoadjoint_one]
  have hfg : f = g := ODE_solution_unique_univ (K := ‖A‖₊) (v := fun _ ↦ A) (s := fun _ ↦ univ)
    (t₀ := 0) hv (fun s ↦ ⟨hf s, mem_univ _⟩) (fun s ↦ ⟨hg s, mem_univ _⟩) hinit
  have ht : lieDualCoordCLE b (lpTransform b t α μ₀) =
      rightCoadjoint (mulInvariantExp (I := I) (G := G) ((-t) • ξ)) (lieDualCoordCLE b μ₀) := by
    have h1 := congrFun hfg t
    dsimp only [f, g, eL] at h1
    rw [show t • (-ξ) = (-t) • ξ by rw [smul_neg, neg_smul]] at h1
    ext η; exact DFunLike.congr_fun h1 η
  exact ⟨ht, ht ▸ rightCoadjoint_mem_rightCoadjointOrbit _ _⟩

end ExponentialTransform

end Papers.arxiv_2308_15349
