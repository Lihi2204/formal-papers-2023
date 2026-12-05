module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.Basic
public import PaperLib.Geometry.Finsler.LorentzFinsler.EulerHomogeneity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Smoothness, Homogeneity, and Berwald Connection Regularity on Finsler Lie Algebras

Smoothness ($C^\infty$ on $\mathfrak{g} \setminus \{0\}$), positive homogeneity, Euler radial
contractions, and Berwald connection calculus for left-invariant Minkowski norms on
finite-dimensional normed Lie algebras, supporting the regularity and flatness analysis of Section 3
(`arXiv:2304.01034`).

## Main definitions

* `Papers.arxiv_2304_01034.sprayRHSCLM`, `Papers.arxiv_2304_01034.connectionRHSCLM`,
  `Papers.arxiv_2304_01034.connectionCLM`: continuous linear formulations of the spray right-hand
  side, connection functional, and connection operator $N(y, \cdot)$ on $\mathfrak{g}$.
* `Papers.arxiv_2304_01034.berwaldConnLie`: the Lie-algebra Berwald connection operator
  $(l, u) \mapsto (D_y N(y, \cdot))(l)(u) + [l, u]$.

## Main results

* `Papers.arxiv_2304_01034.fundamentalTensor_isInvertible`: invertibility of $g_y$ as a
  continuous linear map at every nonzero $y$.
* `Papers.arxiv_2304_01034.sprayVector_eq_inverse`,
  `Papers.arxiv_2304_01034.connectionCLM_eq_connectionOp`: identification of `sprayVector` and
  `connectionOp` on the trivial reductive decomposition with `ContinuousLinearMap.inverse`
  formulas.
* `Papers.arxiv_2304_01034.contDiffOn_sprayVector`,
  `Papers.arxiv_2304_01034.contDiffOn_connectionCLM`,
  `Papers.arxiv_2304_01034.contDiffOn_connectionOp`,
  `Papers.arxiv_2304_01034.contDiffOn_berwaldConnLie`: $C^\infty$ regularity on
  $\mathfrak{g} \setminus \{0\}$.
* `Papers.arxiv_2304_01034.isPosHomogeneousOn_sprayVector`,
  `Papers.arxiv_2304_01034.isPosHomogeneousOn_connectionCLM`,
  `Papers.arxiv_2304_01034.isPosHomogeneousOn_berwaldConnLie`: positive homogeneity of degrees
  $2$, $1$, and $0$ on $\mathfrak{g} \setminus \{0\}$.
* `Papers.arxiv_2304_01034.fderiv_sprayVector_apply`,
  `Papers.arxiv_2304_01034.berwaldConnLie_sub_swap`,
  `Papers.arxiv_2304_01034.berwaldConnLie_apply_self_left`,
  `Papers.arxiv_2304_01034.berwaldConnLie_apply_self_right`,
  `Papers.arxiv_2304_01034.riemannCurvature_eq_connectionCLM`,
  `Papers.arxiv_2304_01034.riemannCurvature_eq_of_berwaldConnLie_const`: spray derivative
  identity, torsion-freeness and radial identities for `berwaldConnLie`, and Riemann curvature
  formulas.
-/

namespace Papers.arxiv_2304_01034

public section

open PaperLib Filter Set Topology
open scoped ContDiff

/-! ### 1. Invertibility of the Fundamental Tensor -/

section Invertibility

/-- At any nonzero vector `y` of a finite-dimensional real normed space, the fundamental tensor
`FinslerGeometry.fundamentalTensor F y : V →L[ℝ] (V →L[ℝ] ℝ)` of a Minkowski norm is
invertible. -/
theorem fundamentalTensor_isInvertible {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : V → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : V}
    (hy : y ≠ 0) :
    (FinslerGeometry.fundamentalTensor F y).IsInvertible := by
  let g := FinslerGeometry.fundamentalTensor F y
  have hinj : Function.Injective g.toLinearMap := by
    intro u v huv
    rw [← sub_eq_zero]
    by_contra hw
    have hsub : g (u - v) = 0 := by
      change g.toLinearMap (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hpos : 0 < g (u - v) (u - v) := hF.fundamentalTensor_pos hy hw
    rw [hsub, zero_apply] at hpos
    exact lt_irrefl 0 hpos
  let dualEquiv : Module.Dual ℝ V ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have : FiniteDimensional ℝ (V →L[ℝ] ℝ) := Module.Finite.equiv dualEquiv
  have hfin : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← dualEquiv.finrank_eq, Subspace.dual_finrank_eq]
  have hsurj : Function.Surjective g.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  let e : V ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearEquiv.ofBijective g.toLinearMap ⟨hinj, hsurj⟩
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext u v
  rfl

end Invertibility

/-! ### 2. Continuous Linear Spray and Connection Operators -/

section ContinuousOperators

private noncomputable def lieBracketCLM (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤]
    [PaperLib.NormedLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun _ _ ↦ lie_add _ _ _
          map_smul' := fun _ _ ↦ by simp [lie_smul] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [add_lie]
      map_smul' := fun c x ↦ by ext y; simp [smul_lie] }

private noncomputable def flipBilinCLM (𝔤 : Type*) [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] : (𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ) →L[ℝ] (𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.flip
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
private lemma botTop_projRight (w : 𝔤) :
    ((LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)).projRight w : 𝔤) = w :=
  congrArg Subtype.val
    ((LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)).projRight_coe_right
      ⟨w, Submodule.mem_top⟩)

private lemma lieBracketCLM_apply (x y : 𝔤) : lieBracketCLM 𝔤 x y = ⁅x, y⁆ := rfl

private lemma flipBilinCLM_apply (B : 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ) (v u : 𝔤) :
    flipBilinCLM 𝔤 B v u = B u v := rfl

/-- Continuous linear functional `u ↦ g_y(y, [u, y])` defining the homogeneous spray vector
field on a finite-dimensional normed Lie algebra. -/
noncomputable def sprayRHSCLM (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ FinslerGeometry.fundamentalTensor F y y ⁅u, y⁆
      map_add' := fun u₁ u₂ ↦ by simp only [add_lie, map_add]
      map_smul' := fun c u ↦ by simp only [smul_lie, map_smul, RingHom.id_apply] }

/-- Evaluation of `sprayRHSCLM`. -/
@[simp, grind =]
theorem sprayRHSCLM_apply (F : 𝔤 → ℝ) (y u : 𝔤) :
    sprayRHSCLM F y u = FinslerGeometry.fundamentalTensor F y y ⁅u, y⁆ := by
  unfold sprayRHSCLM
  rfl

/-- On a finite-dimensional normed Lie algebra, the spray vector `sprayVector` at `y ≠ 0`
equals `(FinslerGeometry.fundamentalTensor F y).inverse (sprayRHSCLM F y)`. -/
theorem sprayVector_eq_inverse {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) :
    (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) =
      (FinslerGeometry.fundamentalTensor F y).inverse (sprayRHSCLM F y) := by
  have hinv := fundamentalTensor_isInvertible hF hy
  apply hinv.injective
  rw [hinv.self_apply_inverse]
  ext u
  rw [sprayRHSCLM_apply,
    fundamentalTensor_sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤))
      hF hy ⟨u, Submodule.mem_top⟩,
    botTop_projRight]

private noncomputable def connectionFunctionalCLM (F : 𝔤 → ℝ) (y v : 𝔤) : 𝔤 →L[ℝ] ℝ :=
  let h := LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        (1 / 2 : ℝ) *
          (FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y +
           FinslerGeometry.fundamentalTensor F y ⁅u, y⁆ v +
           FinslerGeometry.fundamentalTensor F y ⁅v, y⁆ u -
           2 * FinslerGeometry.cartanTensor F y u v (sprayVector h F y : 𝔤))
      map_add' := fun u₁ u₂ ↦ by simp only [add_lie, map_add, add_apply]; ring
      map_smul' := fun c u ↦ by
        simp only [smul_lie, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma connectionFunctionalCLM_apply (F : 𝔤 → ℝ) (y v u : 𝔤) :
    connectionFunctionalCLM F y v u =
      (1 / 2 : ℝ) *
        (FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y +
         FinslerGeometry.fundamentalTensor F y ⁅u, y⁆ v +
         FinslerGeometry.fundamentalTensor F y ⁅v, y⁆ u -
         2 * FinslerGeometry.cartanTensor F y u v
           (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤))
             F y : 𝔤)) := rfl

/-- Continuous bilinear right-hand side defining the connection operator `connectionCLM F y`. -/
noncomputable def connectionRHSCLM (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 →L[ℝ] (𝔤 →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := connectionFunctionalCLM F y
      map_add' := fun v₁ v₂ ↦ by
        ext u
        change connectionFunctionalCLM F y (v₁ + v₂) u =
          connectionFunctionalCLM F y v₁ u + connectionFunctionalCLM F y v₂ u
        simp only [connectionFunctionalCLM_apply, lie_add, add_lie, map_add, add_apply]
        ring
      map_smul' := fun c v ↦ by
        ext u
        change connectionFunctionalCLM F y (c • v) u = c * connectionFunctionalCLM F y v u
        simp only [connectionFunctionalCLM_apply, lie_smul, smul_lie, map_smul, smul_apply,
          smul_eq_mul]
        ring }

/-- Evaluation of `connectionRHSCLM`. -/
@[simp, grind =]
theorem connectionRHSCLM_apply (F : 𝔤 → ℝ) (y v u : 𝔤) :
    connectionRHSCLM F y v u =
      (1 / 2 : ℝ) *
        (FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y +
         FinslerGeometry.fundamentalTensor F y ⁅u, y⁆ v +
         FinslerGeometry.fundamentalTensor F y ⁅v, y⁆ u -
         2 * FinslerGeometry.cartanTensor F y u v
           (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤))
             F y : 𝔤)) := by
  unfold connectionRHSCLM connectionFunctionalCLM
  rfl

/-- Continuous linear connection operator `N(y, ·) : 𝔤 →L[ℝ] 𝔤` via `g_y⁻¹ ∘ connectionRHSCLM`. -/
noncomputable def connectionCLM (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  (FinslerGeometry.fundamentalTensor F y).inverse.comp (connectionRHSCLM F y)

/-- Definitional formula for `connectionCLM`. -/
theorem connectionCLM_def (F : 𝔤 → ℝ) (y : 𝔤) :
    connectionCLM F y =
      (FinslerGeometry.fundamentalTensor F y).inverse.comp (connectionRHSCLM F y) := by
  unfold connectionCLM
  rfl

/-- Evaluation of `connectionCLM`. -/
@[simp, grind =]
theorem connectionCLM_apply (F : 𝔤 → ℝ) (y v : 𝔤) :
    connectionCLM F y v =
      (FinslerGeometry.fundamentalTensor F y).inverse (connectionRHSCLM F y v) := by
  unfold connectionCLM
  rfl

/-- At `y ≠ 0`, `connectionCLM F y v` agrees with `connectionOp` on the trivial reductive
decomposition. -/
theorem connectionCLM_eq_connectionOp {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) (v : 𝔤) :
    connectionCLM F y v =
      (connectionOp (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y
        ⟨v, Submodule.mem_top⟩ : 𝔤) := by
  have hinv := fundamentalTensor_isInvertible hF hy
  apply hinv.injective
  rw [connectionCLM_apply, hinv.self_apply_inverse]
  ext u
  have htwo := two_mul_fundamentalTensor_connectionOp
    (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) hF hy
    ⟨v, Submodule.mem_top⟩ ⟨u, Submodule.mem_top⟩
  simp only [botTop_projRight] at htwo
  rw [connectionRHSCLM_apply]
  change _ = FinslerGeometry.fundamentalTensor F y
    (connectionOp (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y
      ⟨v, Submodule.mem_top⟩ : 𝔤) u
  linarith

end ContinuousOperators

/-! ### 3. Smoothness on `𝔤 \ {0}` -/

section Smoothness

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

private lemma contDiffOn_fundamentalTensor_inverse {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fun y : 𝔤 ↦ (FinslerGeometry.fundamentalTensor F y).inverse)
      ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  intro y hy
  have hinv := (fundamentalTensor_isInvertible hF hy).contDiffAt_map_inverse (n := ∞)
  have hg := hF.contDiffOn_fundamentalTensor.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  exact (hinv.comp y hg).contDiffWithinAt

private lemma contDiffOn_sprayRHSCLM {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (sprayRHSCLM F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : sprayRHSCLM F =
      fun y ↦ (FinslerGeometry.fundamentalTensor F y y).comp ((lieBracketCLM 𝔤).flip y) := by
    ext y u
    simp [sprayRHSCLM_apply, lieBracketCLM_apply]
  rw [heq]
  exact (hF.contDiffOn_fundamentalTensor.clm_apply contDiffOn_id).clm_comp
    (lieBracketCLM 𝔤).flip.contDiff.contDiffOn

/-- The spray vector field `y ↦ (sprayVector _ F y : 𝔤)` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_sprayVector {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞
      (fun y : 𝔤 ↦
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤))
      ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have hinv : ContDiffOn ℝ ∞
      (fun y : 𝔤 ↦ (FinslerGeometry.fundamentalTensor F y).inverse (sprayRHSCLM F y))
      ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    (contDiffOn_fundamentalTensor_inverse hF).clm_apply (contDiffOn_sprayRHSCLM hF)
  exact hinv.congr fun y hy ↦ sprayVector_eq_inverse hF hy

omit [FiniteDimensional ℝ 𝔤] in
private lemma contDiffOn_cartanTensor {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (FinslerGeometry.cartanTensor F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : FinslerGeometry.cartanTensor F =
      fun y ↦ (1 / 2 : ℝ) • fderiv ℝ (FinslerGeometry.fundamentalTensor F) y :=
    funext (FinslerGeometry.cartanTensor_def F)
  rw [heq]
  exact (hF.contDiffOn_fundamentalTensor.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
    (by simp)).const_smul (1 / 2 : ℝ)

private lemma contDiffOn_connectionRHSCLM {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (connectionRHSCLM F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  let compOp : (𝔤 →L[ℝ] ℝ) →L[ℝ] (𝔤 →L[ℝ] 𝔤) →L[ℝ] (𝔤 →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ 𝔤 𝔤 ℝ
  let term1 : 𝔤 → 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ :=
    fun y ↦ (compOp (FinslerGeometry.fundamentalTensor F y y)).comp (lieBracketCLM 𝔤).flip
  let term3 : 𝔤 → 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ :=
    fun y ↦ (FinslerGeometry.fundamentalTensor F y).comp ((lieBracketCLM 𝔤).flip y)
  let term2 : 𝔤 → 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ := fun y ↦ flipBilinCLM 𝔤 (term3 y)
  let term4 : 𝔤 → 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ := fun y ↦
    (2 : ℝ) • FinslerGeometry.cartanTensor F y
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
  have h1 : ContDiffOn ℝ ∞ term1 ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    (compOp.contDiff.comp_contDiffOn
      (hF.contDiffOn_fundamentalTensor.clm_apply contDiffOn_id)).clm_comp contDiffOn_const
  have h3 : ContDiffOn ℝ ∞ term3 ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    hF.contDiffOn_fundamentalTensor.clm_comp (lieBracketCLM 𝔤).flip.contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ term2 ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    (flipBilinCLM 𝔤).contDiff.comp_contDiffOn h3
  have h4 : ContDiffOn ℝ ∞ term4 ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    ((contDiffOn_cartanTensor hF).clm_apply (contDiffOn_sprayVector hF)).const_smul (2 : ℝ)
  have hsum : ContDiffOn ℝ ∞ (fun y ↦ (1 / 2 : ℝ) • (term1 y + term2 y + term3 y - term4 y))
      ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    (((h1.add h2).add h3).sub h4).const_smul (1 / 2 : ℝ)
  refine hsum.congr fun y hy ↦ ?_
  ext v u
  simp only [connectionRHSCLM_apply, smul_apply, sub_apply, add_apply, smul_eq_mul]
  have hsym : FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y =
      FinslerGeometry.fundamentalTensor F y y ⁅u, v⁆ :=
    hF.fundamentalTensor_symm hy ⁅u, v⁆ y
  have hcart : FinslerGeometry.cartanTensor F y u v
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) =
      FinslerGeometry.cartanTensor F y
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) v u :=
    hF.cartanTensor_symm_13 hy u v _
  have ht1 : term1 y v u = FinslerGeometry.fundamentalTensor F y y ⁅u, v⁆ := by
    simp [term1, compOp, lieBracketCLM_apply]
  have ht2 : term2 y v u = FinslerGeometry.fundamentalTensor F y ⁅u, y⁆ v := by
    simp [term2, term3, flipBilinCLM_apply, lieBracketCLM_apply]
  have ht3 : term3 y v u = FinslerGeometry.fundamentalTensor F y ⁅v, y⁆ u := by
    simp [term3, lieBracketCLM_apply]
  have ht4 : term4 y v u = 2 * FinslerGeometry.cartanTensor F y
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
      v u := by
    simp [term4, smul_eq_mul]
  rw [hsym, hcart, ht1, ht2, ht3, ht4]

/-- The connection operator `connectionCLM F : 𝔤 → 𝔤 →L[ℝ] 𝔤` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_connectionCLM {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (connectionCLM F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : connectionCLM F =
      fun y ↦ (FinslerGeometry.fundamentalTensor F y).inverse.comp (connectionRHSCLM F y) :=
    funext (connectionCLM_def F)
  rw [heq]
  exact (contDiffOn_fundamentalTensor_inverse hF).clm_comp (contDiffOn_connectionRHSCLM hF)

/-- The restricted connection operator `connectionOp` on the trivial reductive decomposition is
`C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_connectionOp {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞
      (fun y : 𝔤 ↦
        (connectionOp (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤))
          F y).toContinuousLinearMap)
      ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  let toTop : 𝔤 →L[ℝ] (⊤ : Submodule ℝ 𝔤) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ⟨v, Submodule.mem_top⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let fromTop : (⊤ : Submodule ℝ 𝔤) →L[ℝ] 𝔤 := Submodule.subtypeL ⊤
  let conj : (𝔤 →L[ℝ] 𝔤) →L[ℝ] ((⊤ : Submodule ℝ 𝔤) →L[ℝ] (⊤ : Submodule ℝ 𝔤)) :=
    ((ContinuousLinearMap.compL ℝ (⊤ : Submodule ℝ 𝔤) 𝔤 (⊤ : Submodule ℝ 𝔤)) toTop).comp
      ((ContinuousLinearMap.compL ℝ (⊤ : Submodule ℝ 𝔤) 𝔤 𝔤).flip fromTop)
  refine (conj.contDiff.comp_contDiffOn (contDiffOn_connectionCLM hF)).congr fun y hy ↦ ?_
  ext ⟨v, hv⟩
  change _ = (conj (connectionCLM F y) ⟨v, hv⟩ : 𝔤)
  simp only [conj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, fromTop, Submodule.subtypeL_apply]
  change (connectionOp (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y
    ⟨v, Submodule.mem_top⟩ : 𝔤) = connectionCLM F y v
  exact (connectionCLM_eq_connectionOp hF hy v).symm

end Smoothness

/-! ### 4. Positive Homogeneity and Radial Contractions -/

section HomogeneityAndRadial

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- The spray vector field `y ↦ (sprayVector _ F y : 𝔤)` is positively `2`-homogeneous on
`{0}ᶜ`. -/
theorem isPosHomogeneousOn_sprayVector {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 2 ({(0 : 𝔤)}ᶜ : Set 𝔤)
      (fun y : 𝔤 ↦
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤))
          F y : 𝔤)) := by
  intro y hy t ht
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hg : FinslerGeometry.fundamentalTensor F (t • y) =
      FinslerGeometry.fundamentalTensor F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalTensor hy ht
  have hinv := fundamentalTensor_isInvertible hF hy
  dsimp only
  apply hinv.injective
  rw [map_smul, Real.rpow_two]
  ext u
  have h1 := fundamentalTensor_sprayVector
    (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) hF hty ⟨u, Submodule.mem_top⟩
  have h2 := fundamentalTensor_sprayVector
    (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) hF hy ⟨u, Submodule.mem_top⟩
  simp only [botTop_projRight] at h1 h2
  rw [← hg, h1, hg, map_smul, lie_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, h2, smul_eq_mul]
  ring

/-- The connection operator `connectionCLM F` is positively `1`-homogeneous on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_connectionCLM {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : 𝔤)}ᶜ : Set 𝔤) (connectionCLM F) := by
  intro y hy t ht
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hg : FinslerGeometry.fundamentalTensor F (t • y) =
      FinslerGeometry.fundamentalTensor F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalTensor hy ht
  have hC : FinslerGeometry.cartanTensor F (t • y) =
      t ^ (-1 : ℝ) • FinslerGeometry.cartanTensor F y :=
    hF.isPosHomogeneousOn_cartanTensor hy ht
  have hη :
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F
        (t • y) : 𝔤) =
      t ^ (2 : ℝ) •
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) :=
    isPosHomogeneousOn_sprayVector hF hy ht
  have hrhs : connectionRHSCLM F (t • y) = t • connectionRHSCLM F y := by
    ext v u
    rw [connectionRHSCLM_apply, smul_apply, smul_apply, connectionRHSCLM_apply, hg, hC, hη]
    simp only [smul_apply, map_smul, smul_eq_mul, lie_smul, Real.rpow_two, Real.rpow_neg ht.le,
      Real.rpow_one]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
  rw [connectionCLM_def, connectionCLM_def, hg, hrhs, ContinuousLinearMap.comp_smul,
    Real.rpow_one]

/-- Radial evaluation of the connection operator recovers the spray vector:
`connectionCLM F y y = (sprayVector _ F y : 𝔤)` for `y ≠ 0`. -/
theorem connectionCLM_apply_self {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) :
    connectionCLM F y y =
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) := by
  have hinv := fundamentalTensor_isInvertible hF hy
  apply hinv.injective
  rw [connectionCLM_apply, hinv.self_apply_inverse]
  ext u
  rw [connectionRHSCLM_apply,
    fundamentalTensor_sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤))
      hF hy ⟨u, Submodule.mem_top⟩,
    botTop_projRight, lie_self, map_zero, zero_apply, hF.cartanTensor_apply_self_2 hy, mul_zero,
    sub_zero, hF.fundamentalTensor_symm hy ⁅u, y⁆ y]
  ring

/-- `y` is `g_y`-orthogonal to `connectionCLM F y l`: `g_y(y, N(y, l)) = 0` for `y ≠ 0`. -/
theorem fundamentalTensor_connectionCLM_self_left {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (l : 𝔤) :
    FinslerGeometry.fundamentalTensor F y y (connectionCLM F y l) = 0 := by
  have hinv := fundamentalTensor_isInvertible hF hy
  rw [hF.fundamentalTensor_symm hy]
  change FinslerGeometry.fundamentalTensor F y (connectionCLM F y l) y = 0
  rw [connectionCLM_apply, hinv.self_apply_inverse, connectionRHSCLM_apply, lie_self, map_zero,
    zero_apply, hF.cartanTensor_apply_self_1 hy, mul_zero, sub_zero, ← lie_skew l y, map_neg,
    neg_apply]
  ring

/-- Fréchet derivative of the spray vector field:
`fderiv ℝ η y w = 2 • connectionCLM F y w + ⁅y, w⁆` for `y ≠ 0`. -/
theorem fderiv_sprayVector_apply {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (w : 𝔤) :
    fderiv ℝ
      (fun z : 𝔤 ↦
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F z : 𝔤))
      y w =
      (2 : ℝ) • connectionCLM F y w + ⁅y, w⁆ := by
  let h := LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)
  let η : 𝔤 → 𝔤 := fun z ↦ (sprayVector h F z : 𝔤)
  have hinv := fundamentalTensor_isInvertible hF hy
  apply hinv.injective
  ext u
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hg_diff : DifferentiableAt ℝ (FinslerGeometry.fundamentalTensor F) y :=
    (hF.contDiffOn_fundamentalTensor.contDiffAt hy_nhds).differentiableAt (by simp)
  have hη_diff : DifferentiableAt ℝ η y :=
    ((contDiffOn_sprayVector hF).contDiffAt hy_nhds).differentiableAt (by simp)
  have heq : (fun z ↦ FinslerGeometry.fundamentalTensor F z (η z) u) =ᶠ[𝓝 y]
      fun z ↦ FinslerGeometry.fundamentalTensor F z z ⁅u, z⁆ := by
    filter_upwards [hy_nhds] with z hz
    rw [fundamentalTensor_sprayVector h hF hz ⟨u, Submodule.mem_top⟩, botTop_projRight]
  have hev_eq := DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) w
  let evu : (𝔤 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have hLHS : fderiv ℝ (fun z ↦ FinslerGeometry.fundamentalTensor F z (η z) u) y w =
      FinslerGeometry.fundamentalTensor F y (fderiv ℝ η y w) u +
      2 * FinslerGeometry.cartanTensor F y u w (η y) := by
    have hfd := evu.hasFDerivAt.comp y (hg_diff.hasFDerivAt.clm_apply hη_diff.hasFDerivAt)
    have hval := DFunLike.congr_fun hfd.fderiv w
    change fderiv ℝ (fun z ↦ FinslerGeometry.fundamentalTensor F z (η z) u) y w = _ at hval
    rw [hval]
    simp only [evu, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply]
    have hcart : fderiv ℝ (FinslerGeometry.fundamentalTensor F) y w (η y) u =
        2 * FinslerGeometry.cartanTensor F y u w (η y) := by
      have hc := FinslerGeometry.cartanTensor_apply F y w (η y) u
      rw [hF.cartanTensor_symm_13 hy, hF.cartanTensor_symm_23 hy] at hc
      linarith
    rw [hcart, add_comm]
  let Bu : 𝔤 →L[ℝ] 𝔤 := lieBracketCLM 𝔤 u
  have hRHS : fderiv ℝ (fun z ↦ FinslerGeometry.fundamentalTensor F z z ⁅u, z⁆) y w =
      FinslerGeometry.fundamentalTensor F y y ⁅u, w⁆ +
      FinslerGeometry.fundamentalTensor F y w ⁅u, y⁆ := by
    have hgg := hg_diff.hasFDerivAt.clm_apply (hasFDerivAt_id y)
    have hfd := hgg.clm_apply Bu.hasFDerivAt
    have hval := DFunLike.congr_fun hfd.fderiv w
    change fderiv ℝ (fun z ↦ FinslerGeometry.fundamentalTensor F z z ⁅u, z⁆) y w = _ at hval
    rw [hval]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, id_eq, Bu, lieBracketCLM_apply]
    have hc0 : fderiv ℝ (FinslerGeometry.fundamentalTensor F) y w y ⁅u, y⁆ = 0 := by
      have hc := FinslerGeometry.cartanTensor_apply F y w y ⁅u, y⁆
      rw [hF.cartanTensor_symm_12 hy, hF.cartanTensor_apply_self_1 hy] at hc
      linarith
    rw [hc0, add_zero]
  rw [hLHS, hRHS] at hev_eq
  have hN := two_mul_fundamentalTensor_connectionOp h hF hy
    ⟨w, Submodule.mem_top⟩ ⟨u, Submodule.mem_top⟩
  simp only [botTop_projRight] at hN
  rw [← connectionCLM_eq_connectionOp hF hy w] at hN
  rw [hF.fundamentalTensor_symm hy ⁅u, w⁆ y, hF.fundamentalTensor_symm hy ⁅u, y⁆ w] at hN
  rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← lie_skew y w, map_neg, neg_apply]
  linarith

end HomogeneityAndRadial

/-! ### 5. Lie-Algebra Berwald Connection and Curvature Formulas -/

section BerwaldAndCurvature

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- The Lie-algebra Berwald connection `(y, l, u) ↦ (D_y N(y, ·))(l)(u) + [l, u]`. -/
noncomputable def berwaldConnLie (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  fderiv ℝ (connectionCLM F) y + lieBracketCLM 𝔤

/-- Evaluation of `berwaldConnLie`:
`berwaldConnLie F y l u = fderiv ℝ (connectionCLM F) y l u + ⁅l, u⁆`. -/
@[simp, grind =]
theorem berwaldConnLie_apply (F : 𝔤 → ℝ) (y l u : 𝔤) :
    berwaldConnLie F y l u = fderiv ℝ (connectionCLM F) y l u + ⁅l, u⁆ := by
  unfold berwaldConnLie lieBracketCLM
  rfl

/-- `berwaldConnLie F` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_berwaldConnLie {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (berwaldConnLie F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : berwaldConnLie F = fun y ↦ fderiv ℝ (connectionCLM F) y + lieBracketCLM 𝔤 := by
    ext y l u
    simp [berwaldConnLie_apply, lieBracketCLM_apply]
  rw [heq]
  exact ((contDiffOn_connectionCLM hF).fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
    (by simp)).add contDiffOn_const

/-- `berwaldConnLie F` is positively `0`-homogeneous on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_berwaldConnLie {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : 𝔤)}ᶜ : Set 𝔤) (berwaldConnLie F) := by
  intro y hy t ht
  have hf := (isPosHomogeneousOn_connectionCLM hF).fderiv isOpen_compl_singleton
    LorentzFinsler.isPosCone_compl_singleton_zero
    ((contDiffOn_connectionCLM hF).differentiableOn (by simp)) hy ht
  rw [sub_self, Real.rpow_zero, one_smul] at hf
  rw [Real.rpow_zero, one_smul]
  ext l u
  simp only [berwaldConnLie_apply, hf]

/-- Torsion-freeness of `berwaldConnLie`:
`berwaldConnLie F y l u - berwaldConnLie F y u l = ⁅l, u⁆` for `y ≠ 0`. -/
theorem berwaldConnLie_sub_swap {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (l u : 𝔤) :
    berwaldConnLie F y l u - berwaldConnLie F y u l = ⁅l, u⁆ := by
  let η : 𝔤 → 𝔤 := fun z ↦
    (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F z : 𝔤)
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hη_cd : ContDiffAt ℝ 2 η y :=
    ((contDiffOn_sprayVector hF).contDiffAt hy_nhds).of_le (by simp)
  have hsym : fderiv ℝ (fderiv ℝ η) y l u = fderiv ℝ (fderiv ℝ η) y u l :=
    (hη_cd.isSymmSndFDerivAt (by simp)).eq l u
  have heq : fderiv ℝ η =ᶠ[𝓝 y] fun z ↦ (2 : ℝ) • connectionCLM F z + lieBracketCLM 𝔤 z := by
    filter_upwards [hy_nhds] with z hz
    ext w
    simp [η, fderiv_sprayVector_apply hF hz w, lieBracketCLM_apply]
  have hN_diff : DifferentiableAt ℝ (connectionCLM F) y :=
    ((contDiffOn_connectionCLM hF).contDiffAt hy_nhds).differentiableAt (by simp)
  have hfd : fderiv ℝ (fderiv ℝ η) y =
      (2 : ℝ) • fderiv ℝ (connectionCLM F) y + lieBracketCLM 𝔤 := by
    have hsum := ((hN_diff.hasFDerivAt.const_smul (2 : ℝ)).add
      (lieBracketCLM 𝔤).hasFDerivAt).fderiv
    exact heq.fderiv_eq.trans hsum
  have hdiff_sym : (2 : ℝ) • fderiv ℝ (connectionCLM F) y l u + ⁅l, u⁆ =
      (2 : ℝ) • fderiv ℝ (connectionCLM F) y u l + ⁅u, l⁆ := by
    have h1 := hsym
    rw [hfd] at h1
    simpa [lieBracketCLM_apply] using h1
  have hfd_sub : fderiv ℝ (connectionCLM F) y l u - fderiv ℝ (connectionCLM F) y u l =
      -⁅l, u⁆ := by
    have h2 : (2 : ℝ) • (fderiv ℝ (connectionCLM F) y l u - fderiv ℝ (connectionCLM F) y u l) =
        (2 : ℝ) • (-⁅l, u⁆) := by
      have hskew : ⁅u, l⁆ = -⁅l, u⁆ := (lie_skew u l).symm
      rw [smul_sub, smul_neg]
      rw [hskew] at hdiff_sym
      calc (2 : ℝ) • fderiv ℝ (connectionCLM F) y l u -
            (2 : ℝ) • fderiv ℝ (connectionCLM F) y u l
          = ((2 : ℝ) • fderiv ℝ (connectionCLM F) y l u + ⁅l, u⁆) -
              ((2 : ℝ) • fderiv ℝ (connectionCLM F) y u l + -⁅l, u⁆) -
              (2 : ℝ) • ⁅l, u⁆ := by
            rw [two_smul, two_smul, two_smul]
            abel
        _ = -((2 : ℝ) • ⁅l, u⁆) := by
            rw [hdiff_sym, sub_self, zero_sub]
    exact smul_right_injective 𝔤 (by norm_num : (2 : ℝ) ≠ 0) h2
  rw [berwaldConnLie_apply, berwaldConnLie_apply, ← lie_skew u l]
  calc fderiv ℝ (connectionCLM F) y l u + ⁅l, u⁆ -
        (fderiv ℝ (connectionCLM F) y u l + -⁅l, u⁆)
      = (fderiv ℝ (connectionCLM F) y l u - fderiv ℝ (connectionCLM F) y u l) +
          (⁅l, u⁆ + ⁅l, u⁆) := by abel
    _ = -⁅l, u⁆ + (⁅l, u⁆ + ⁅l, u⁆) := by rw [hfd_sub]
    _ = ⁅l, u⁆ := by abel

/-- Left radial evaluation of `berwaldConnLie`:
`berwaldConnLie F y y u = connectionCLM F y u + ⁅y, u⁆` for `y ≠ 0`. -/
theorem berwaldConnLie_apply_self_left {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) (u : 𝔤) :
    berwaldConnLie F y y u = connectionCLM F y u + ⁅y, u⁆ := by
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hN_diff : DifferentiableAt ℝ (connectionCLM F) y :=
    ((contDiffOn_connectionCLM hF).contDiffAt hy_nhds).differentiableAt (by simp)
  have heul := (isPosHomogeneousOn_connectionCLM hF).fderiv_apply_self hy hN_diff
  rw [one_smul] at heul
  rw [berwaldConnLie_apply, heul]

/-- Right radial evaluation of `berwaldConnLie`:
`berwaldConnLie F y l y = connectionCLM F y l` for `y ≠ 0`. -/
theorem berwaldConnLie_apply_self_right {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) (l : 𝔤) :
    berwaldConnLie F y l y = connectionCLM F y l := by
  have hswap := berwaldConnLie_sub_swap hF hy l y
  have hleft := berwaldConnLie_apply_self_left hF hy l
  rw [hleft] at hswap
  calc berwaldConnLie F y l y
      = (berwaldConnLie F y l y - (connectionCLM F y l + ⁅y, l⁆)) +
          (connectionCLM F y l + ⁅y, l⁆) := by abel
    _ = ⁅l, y⁆ + (connectionCLM F y l + ⁅y, l⁆) := by rw [hswap]
    _ = connectionCLM F y l := by
        rw [← lie_skew y l]
        abel

/-- Expression for `riemannCurvature F y u` in terms of `connectionCLM`. -/
theorem riemannCurvature_eq_connectionCLM {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) (u : 𝔤) :
    riemannCurvature F y u =
      fderiv ℝ (fun z ↦ connectionCLM F z u) y
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) -
      connectionCLM F y (connectionCLM F y u) + connectionCLM F y ⁅y, u⁆ -
      ⁅y, connectionCLM F y u⁆ := by
  let h := LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)
  let uTop : (⊤ : Submodule ℝ 𝔤) := ⟨u, Submodule.mem_top⟩
  let η : 𝔤 := (sprayVector h F y : 𝔤)
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hop_diff : DifferentiableAt ℝ
      (fun z : 𝔤 ↦ (connectionOp h F z).toContinuousLinearMap) y :=
    ((contDiffOn_connectionOp hF).contDiffAt hy_nhds).differentiableAt (by simp)
  let evTop : ((⊤ : Submodule ℝ 𝔤) →L[ℝ] (⊤ : Submodule ℝ 𝔤)) →L[ℝ] 𝔤 :=
    (Submodule.subtypeL ⊤).comp (ContinuousLinearMap.apply ℝ (⊤ : Submodule ℝ 𝔤) uTop)
  have heq : (evTop ∘ fun z : 𝔤 ↦ (connectionOp h F z).toContinuousLinearMap) =ᶠ[𝓝 y]
      fun z ↦ connectionCLM F z u := by
    filter_upwards [hy_nhds] with z hz
    change (connectionOp h F z uTop : 𝔤) = connectionCLM F z u
    exact (connectionCLM_eq_connectionOp hF hz u).symm
  have hfd_val :
      ((fderiv ℝ (fun z : 𝔤 ↦ (connectionOp h F z).toContinuousLinearMap) y η) uTop : 𝔤) =
      fderiv ℝ (fun z ↦ connectionCLM F z u) y η := by
    have hcomp := (evTop.hasFDerivAt.comp y hop_diff.hasFDerivAt).fderiv
    have h1 := DFunLike.congr_fun (heq.fderiv_eq.symm.trans hcomp) η
    exact h1.symm
  have hN1 : (connectionOp h F y uTop : 𝔤) = connectionCLM F y u :=
    (connectionCLM_eq_connectionOp hF hy u).symm
  have hN2 : (connectionOp h F y (connectionOp h F y uTop) : 𝔤) =
      connectionCLM F y (connectionCLM F y u) := by
    have hsub : connectionOp h F y uTop = ⟨connectionCLM F y u, Submodule.mem_top⟩ :=
      Subtype.ext hN1
    rw [hsub]
    exact (connectionCLM_eq_connectionOp hF hy (connectionCLM F y u)).symm
  have hN3 : (connectionOp h F y ⟨⁅y, u⁆, Submodule.mem_top⟩ : 𝔤) =
      connectionCLM F y ⁅y, u⁆ :=
    (connectionCLM_eq_connectionOp hF hy ⁅y, u⁆).symm
  rw [riemannCurvature_apply]
  dsimp only
  rw [hfd_val, hN1, hN2, hN3]

/-- When `berwaldConnLie F` is constant on `{0}ᶜ` with value `U`, the Riemann curvature
satisfies `riemannCurvature F y u = U u (U y y) - U y (U u y) - U ⁅u, y⁆ y` for `y ≠ 0`. -/
theorem riemannCurvature_eq_of_berwaldConnLie_const {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (U : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hU : ∀ y : 𝔤, y ≠ 0 → berwaldConnLie F y = U) {y : 𝔤} (hy : y ≠ 0) (u : 𝔤) :
    riemannCurvature F y u = U u (U y y) - U y (U u y) - U ⁅u, y⁆ y := by
  have hNU : ∀ z : 𝔤, z ≠ 0 → ∀ v : 𝔤, connectionCLM F z v = U v z := by
    intro z hz v
    rw [← berwaldConnLie_apply_self_right hF hz v, hU z hz]
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have heq : (fun z ↦ connectionCLM F z u) =ᶠ[𝓝 y] U u := by
    filter_upwards [hy_nhds] with z hz
    exact hNU z hz u
  have hfd : fderiv ℝ (fun z ↦ connectionCLM F z u) y = U u := by
    rw [heq.fderiv_eq, (U u).hasFDerivAt.fderiv]
  have hη :
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) =
      U y y := by
    rw [← connectionCLM_apply_self hF hy, hNU y hy y]
  have hswap : U y (U u y) - U (U u y) y = ⁅y, U u y⁆ := by
    have hs := berwaldConnLie_sub_swap hF hy y (U u y)
    rwa [hU y hy] at hs
  rw [riemannCurvature_eq_connectionCLM hF hy u, hfd, hη, hNU y hy u, hNU y hy (U u y),
    hNU y hy ⁅y, u⁆, ← lie_skew y u, map_neg, neg_apply]
  calc U u (U y y) - U (U u y) y + -U ⁅u, y⁆ y - ⁅y, U u y⁆
      = U u (U y y) - (U (U u y) y + ⁅y, U u y⁆) - U ⁅u, y⁆ y := by abel
    _ = U u (U y y) - U y (U u y) - U ⁅u, y⁆ y := by
        have he : U (U u y) y + ⁅y, U u y⁆ = U y (U u y) := by
          rw [← hswap]
          abel
        rw [he]

end BerwaldAndCurvature

end

end Papers.arxiv_2304_01034
