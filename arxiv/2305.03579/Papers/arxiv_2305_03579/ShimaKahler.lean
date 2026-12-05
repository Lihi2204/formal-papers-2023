module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Papers.arxiv_2305_03579.ShimaKahlerMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Shima Tangent-Bundle Kähler Ricci Tensor Formula and Witness

Formalizes Shima's holomorphic `(1, 1)` Ricci tensor identity in Section 3.2.1 (lines 367–371) of
`main.tex` (`arXiv:2305.03579`) under standard Lean axioms: the
actual Levi-Civita Ricci components of `shimaTangentMetric` in coordinates `(x, ξ)`, Shima's
formula `R^T_{i\bar{j}} = -(1/2)(b_{ij} ∘ π)` (equiv. `B.baseChange ℂ`), its Monge-Ampère form
`-(1/4) ∂_j ∂_i log |E ∘ df|`, and a joint Riemannian Kähler witness on the positive quadrant.

## Main declarations

- `Papers.arxiv_2305_03579.shimaModelBasis`, `Papers.arxiv_2305_03579.shimaOpenBasis`,
  `Papers.arxiv_2305_03579.ricciTensor_shimaTangentMetric_horiz`,
  `Papers.arxiv_2305_03579.ricciTensor_shimaTangentMetric_vert`,
  `Papers.arxiv_2305_03579.ricciTensor_shimaTangentMetric_mixed`,
  `Papers.arxiv_2305_03579.shimaHolomorphicRicci`,
  `Papers.arxiv_2305_03579.shimaHolomorphicRicci_eq_bilinExt`,
  `Papers.arxiv_2305_03579.shimaHolomorphicRicci_eq_neg_half_secondKoszulForm`,
  `Papers.arxiv_2305_03579.shimaHolomorphicRicci_eq_neg_quarter_fderiv_log_abs_E`:
  Levi-Civita Ricci components and Shima's formula `R^T_{i\bar{j}} = -(1/2)(b_{ij} ∘ π)`.
- `Papers.arxiv_2305_03579.posQuadrantE2`, `Papers.arxiv_2305_03579.quarticPotential`,
  `Papers.arxiv_2305_03579.quarticCoeffE`,
  `Papers.arxiv_2305_03579.quarticPotential_posDef`,
  `Papers.arxiv_2305_03579.quarticPotential_shimaKahler_witness`: joint non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`), Section 3.2.1 (lines 367–371):
  `shimaHolomorphicRicci`, `shimaHolomorphicRicci_eq_neg_half_secondKoszulForm`,
  `shimaHolomorphicRicci_eq_neg_quarter_fderiv_log_abs_E`.

## Formalization Notes

None for lines 367–371 (with `R^T_{ij}` read in the standard Kähler convention as the `(1,1)`
Hermitian Ricci component `R^T_{i\bar{j}}` in coordinates `z^j = x^j + i ξ^j`).
-/

public section

open Bundle FiberBundle Filter Manifold TopologicalSpace
open scoped ContDiff Manifold TensorProduct Topology

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 0. Internal Trivialization, Hessian Derivative Symmetry, and Levi-Civita Smoothness -/

private theorem opens_trivializationAt_symm_e2Prod {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (W : Opens F) (x₀ y : W) (v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symm y v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm v) := by
  have hyb : y ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hye : y ∈ (extChartAt 𝓘(ℝ, F) x₀).source := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symmL_apply (R := ℝ) hyb v]
  let w : TangentSpace 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀ y) := v
  have h1 : (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symmL ℝ y v =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y).inverse w :=
    (DFunLike.congr_fun (TauCeti.Manifold.inverse_mfderiv_extChartAt (I := 𝓘(ℝ, F)) x₀ hye)
      w).symm
  have hev : (extChartAt 𝓘(ℝ, F) x₀ : W → F) = Subtype.val := funext fun z ↦ by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hmf : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm v)) = w := by
    change _ = (v : TangentSpace 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀ y))
    have hcomp : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt 𝓘(ℝ, F) x₀ y)).symm.toContinuousLinearMap.comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).toContinuousLinearMap.comp
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).toContinuousLinearMap) := by
      ext u; have h' := congrArg (fun φ : W → F ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ y u) hev
      rwa [TauCeti.Manifold.mfderiv_subtype_val] at h'
    rw [hcomp]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]; rfl
  exact h1.trans ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, F)) hye).inverse_apply_eq.mpr
    hmf.symm)

private theorem contDiff_hessBilin_ricci (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (TauCeti.Manifold.hessianMetricBilin (E := E2) f) := by
  rw [show TauCeti.Manifold.hessianMetricBilin (E := E2) f = fderiv ℝ (fderiv ℝ (f : E2 → ℝ))
    from funext fun x ↦ TauCeti.Manifold.hessianMetricBilin_def f x]
  exact (((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp))

private theorem contDiff_hessEntry (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (a b : Fin 2) :
    ContDiff ℝ ∞ (fun z : E2 ↦ hessianMatrix2D f z a b) := by
  rw [show (fun z : E2 ↦ hessianMatrix2D f z a b) =
      fun z ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f z (e2Basis a) (e2Basis b)
    from funext fun z ↦ (hessianMetricBilin_e2Basis f z a b).symm]
  exact ((contDiff_hessBilin_ricci f).clm_apply contDiff_const).clm_apply contDiff_const

private theorem fderiv_hessBilin_symm_three_ricci (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x u v w : E2) :
    fderiv ℝ (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y v w) x u =
      fderiv ℝ (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y u w) x v := by
  let φ : E2 → ℝ := fun y ↦ fderiv ℝ (f : E2 → ℝ) y w
  have hφ : ContDiff ℝ ∞ φ :=
    ((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have happ (a b : E2) :
      fderiv ℝ (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y a w) x b =
        fderiv ℝ (fderiv ℝ φ) x b a := by
    rw [show (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y a w) =
        fun y ↦ fderiv ℝ φ y a from funext fun y ↦ by
      rw [TauCeti.Manifold.hessianMetricBilin_def]; exact (fderiv_apply_fderiv_eq f y a w).symm]
    exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L b)
      ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [happ v u, happ u v]; exact (hφ.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq u v

private theorem fderiv_hessEntry_symm_three (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) (m a b : Fin 2) :
    fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) x (e2Basis m) =
      fderiv ℝ (fun y ↦ hessianMatrix2D f y m b) x (e2Basis a) := by
  simp_rw [← hessianMetricBilin_e2Basis f _ _ b]
  exact fderiv_hessBilin_symm_three_ricci f x (e2Basis m) (e2Basis a) (e2Basis b)

private theorem fderiv2_hessEntry_symm_all (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) (m k a b : Fin 2) :
    (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) z (e2Basis k)) x (e2Basis m) =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) z (e2Basis m)) x (e2Basis k)) ∧
    (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) z (e2Basis k)) x (e2Basis m) =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y k b) z (e2Basis a)) x (e2Basis m)) ∧
    (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) z (e2Basis k)) x (e2Basis m) =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y b a) z (e2Basis k)) x
        (e2Basis m)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcd := contDiff_hessEntry f a b
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ hessianMatrix2D f y a b)) x :=
      (hcd.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
    have happ (p q : Fin 2) :
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) z (e2Basis p)) x (e2Basis q) =
          fderiv ℝ (fderiv ℝ (fun y ↦ hessianMatrix2D f y a b)) x (e2Basis q) (e2Basis p) :=
      congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (e2Basis q))
        ((ContinuousLinearMap.apply ℝ ℝ (e2Basis p)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [happ k m, happ m k]; exact (hcd.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  · exact congrArg (fun φ : E2 → ℝ ↦ fderiv ℝ φ x (e2Basis m))
      (funext fun z ↦ fderiv_hessEntry_symm_three f z k a b)
  · exact congrArg (fun φ : E2 → ℝ ↦ fderiv ℝ φ x (e2Basis m))
      (funext fun z ↦ congrArg (fun ψ : E2 → ℝ ↦ fderiv ℝ ψ z (e2Basis k))
        (funext fun y ↦ (hessianMatrix2D_isSymm f y).apply b a))

private def shimaModelBilinRicci (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (p : E2 × E2) :
    (E2 × E2) →L[ℝ] (E2 × E2) →L[ℝ] ℝ :=
  (TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1).bilinearComp
    (ContinuousLinearMap.fst ℝ E2 E2) (ContinuousLinearMap.fst ℝ E2 E2) +
  (TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1).bilinearComp
    (ContinuousLinearMap.snd ℝ E2 E2) (ContinuousLinearMap.snd ℝ E2 E2)

private theorem shimaModelBilinRicci_apply (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (p u v : E2 × E2) :
    shimaModelBilinRicci f p u v =
      TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1 u.1 v.1 +
        TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1 u.2 v.2 := by
  simp [shimaModelBilinRicci]

/-- Smoothness of the Levi-Civita connection of any smooth nondegenerate metric on a manifold
modelled on `E2 × E2`. -/
scoped instance instContMDiffLeviCivitaE2Prod {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (E2 × E2) M'] [IsManifold 𝓘(ℝ, E2 × E2) ∞ M']
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E2 × E2)) (M := M')) :
    CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-! ### 3. Actual Levi-Civita Ricci Tensor of `shimaTangentMetric` -/

/-- Orthonormal basis `(∂_{x^0}, ∂_{x^1}, ∂_{ξ^0}, ∂_{ξ^1})` of the tangent model `E2 × E2`. -/
def shimaModelBasis : Module.Basis (Fin 4) ℝ (E2 × E2) :=
  ((e2Basis.toBasis).prod (e2Basis.toBasis)).reindex
    (finSumFinEquiv.trans (finCongr (by decide : 2 + 2 = 4)))

@[simp] theorem shimaModelBasis_zero : shimaModelBasis 0 = (e2Basis 0, 0) := by
  simp [shimaModelBasis, Module.Basis.reindex_apply, finSumFinEquiv]; rfl

@[simp] theorem shimaModelBasis_one : shimaModelBasis 1 = (e2Basis 1, 0) := by
  simp [shimaModelBasis, Module.Basis.reindex_apply, finSumFinEquiv]; rfl

@[simp] theorem shimaModelBasis_two : shimaModelBasis 2 = (0, e2Basis 0) := by
  simp [shimaModelBasis, Module.Basis.reindex_apply, finSumFinEquiv]; rfl

@[simp] theorem shimaModelBasis_three : shimaModelBasis 3 = (0, e2Basis 1) := by
  simp [shimaModelBasis, Module.Basis.reindex_apply, finSumFinEquiv]; rfl

private theorem shimaModelBasis_castAdd (a : Fin 2) :
    shimaModelBasis (Fin.castAdd 2 a) = (e2Basis a, 0) := by fin_cases a <;> simp

private theorem shimaModelBasis_natAdd (a : Fin 2) :
    shimaModelBasis (Fin.natAdd 2 a) = (0, e2Basis a) := by fin_cases a <;> simp

/-- Coordinate tangent basis `(∂_{x^0}, ∂_{x^1}, ∂_{ξ^0}, ∂_{ξ^1})` at `p : shimaTangentOpen V`. -/
def shimaOpenBasis (V : Opens E2) (p : shimaTangentOpen V) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E2 × E2) p) :=
  shimaModelBasis.map
    (((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)).symm.toLinearEquiv)

theorem shimaOpenBasis_apply (V : Opens E2) (p : shimaTangentOpen V) (i : Fin 4) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p (shimaOpenBasis V p i)) =
      shimaModelBasis i := by
  rw [shimaOpenBasis]
  simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem shima_ricciTensor_eq_sum_riemannOfJet_abstract
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    [CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E')
    {x₀ y : M'} (hy : y ∈ (extChartAt I' x₀).source)
    (hint : extChartAt I' x₀ y ∈ interior (Set.range I'))
    (hbase : y ∈ (trivializationAt E' (TangentSpace I') x₀).baseSet) (j k : ι) :
    let B := (trivializationAt E' (TangentSpace I') x₀).basisAt b hbase
    g.leviCivitaConnection.ricciTensor y (B j) (B k) =
      ∑ i : ι, TauCeti.Manifold.riemannOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I' x₀ y)).toBilinForm)
        (fun a c d ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b c) (b d))
          (extChartAt I' x₀ y) (b a))
        (fun m a c d ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b c) (b d)) z (b a))
          (extChartAt I' x₀ y) (b m)) i j k i := by
  intro B; set e := trivializationAt E' (TangentSpace I') x₀
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have : IsManifold I' (1 + 1) M' := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  have : CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection (1 : ℕ∞) :=
    hlc.contMDiffCovariantDerivative (by simp)
  have : ContMDiffCovariantDerivativeOn E' 1 g.leviCivitaConnection.toFun e.baseSet :=
    g.leviCivitaConnection.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have hB_frame (a : ι) : B a = e.localFrame b a y :=
    (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [g.leviCivitaConnection.ricciTensor_eq_sum y B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hframe (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  rw [hB_frame i, hB_frame j, hB_frame k,
    g.leviCivitaConnection.curvatureTensor_apply_of_contMDiffOn y e.open_baseSet hbase
      (hframe i) (hframe j) (hframe k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I') b hbase]
  exact hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint i j k i

private def blockDiag2x2 (H : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![H 0 0, H 0 1, 0, 0], ![H 1 0, H 1 1, 0, 0],
    ![0, 0, H 0 0, H 0 1], ![0, 0, H 1 0, H 1 1]]

private def blockDG (dH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![blockDiag2x2 (dH 0), blockDiag2x2 (dH 1), 0, 0]

private def blockDDG (ddH : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![blockDiag2x2 (ddH 0 0), blockDiag2x2 (ddH 0 1), 0, 0],
    ![blockDiag2x2 (ddH 1 0), blockDiag2x2 (ddH 1 1), 0, 0], 0, 0]

private theorem inv_blockDiag2x2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hdet : H.det ≠ 0) :
    (blockDiag2x2 H)⁻¹ = blockDiag2x2 H⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hdet)
  have he (i j : Fin 2) : H i 0 * H⁻¹ 0 j + H i 1 * H⁻¹ 1 j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using congrFun (congrFun hmul i) j
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag2x2, Matrix.mul_apply, Fin.sum_univ_four, he 0 0, he 0 1, he 1 0, he 1 1]

private theorem blockDiag2x2_cast_cast (H : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    blockDiag2x2 H (Fin.castAdd 2 a) (Fin.castAdd 2 b) = H a b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem blockDiag2x2_nat_nat (H : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    blockDiag2x2 H (Fin.natAdd 2 a) (Fin.natAdd 2 b) = H a b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem blockDiag2x2_cast_nat (H : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    blockDiag2x2 H (Fin.castAdd 2 a) (Fin.natAdd 2 b) = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem blockDiag2x2_nat_cast (H : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    blockDiag2x2 H (Fin.natAdd 2 a) (Fin.castAdd 2 b) = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem blockDG_cast (dH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2) :
    blockDG dH (Fin.castAdd 2 a) = blockDiag2x2 (dH a) := by fin_cases a <;> rfl

private theorem blockDG_nat (dH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2) :
    blockDG dH (Fin.natAdd 2 a) = 0 := by fin_cases a <;> rfl

private theorem blockDDG_cast_cast (ddH : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (m a : Fin 2) :
    blockDDG ddH (Fin.castAdd 2 m) (Fin.castAdd 2 a) = blockDiag2x2 (ddH m a) := by
  fin_cases m <;> fin_cases a <;> rfl

private theorem blockDDG_nat_left (ddH : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin 2) (a : Fin 4) : blockDDG ddH (Fin.natAdd 2 m) a = 0 := by
  fin_cases m <;> rfl

private theorem blockDDG_cast_nat (ddH : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (m a : Fin 2) : blockDDG ddH (Fin.castAdd 2 m) (Fin.natAdd 2 a) = 0 := by
  fin_cases m <;> fin_cases a <;> rfl

private theorem fin_sum_univ_four_split (F : Fin 4 → ℝ) :
    (∑ l : Fin 4, F l) =
      (∑ l : Fin 2, F (Fin.castAdd 2 l)) + (∑ l : Fin 2, F (Fin.natAdd 2 l)) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  rw [show Fin.castAdd 2 0 = 0 from rfl, show Fin.castAdd 2 1 = 1 from rfl,
    show Fin.natAdd 2 0 = 2 from rfl, show Fin.natAdd 2 1 = 3 from rfl]
  ring

private theorem riemannOfJet_blockHessian
    (h00 h01 h11 : ℝ) (hdet : h00 * h11 - h01 * h01 ≠ 0)
    (h000 h001 h011 h111 : ℝ) (h0000 h0001 h0011 h0111 h1111 : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![h00, h01], ![h01, h11]]
    let dH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
      Matrix.of ![![h000, h001], ![h001, h011]], Matrix.of ![![h001, h011], ![h011, h111]]]
    let ddH : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
      ![Matrix.of ![![h0000, h0001], ![h0001, h0011]],
        Matrix.of ![![h0001, h0011], ![h0011, h0111]]],
      ![Matrix.of ![![h0001, h0011], ![h0011, h0111]],
        Matrix.of ![![h0011, h0111], ![h0111, h1111]]]]
    let D := h00 * h11 - h01 * h01
    let dD0 := h000 * h11 + h00 * h011 - 2 * h01 * h001
    let dD1 := h001 * h11 + h00 * h111 - 2 * h01 * h011
    let ddD00 := h0000 * h11 + 2 * h000 * h011 + h00 * h0011 - 2 * (h001 ^ 2 + h01 * h0001)
    let ddD01 := h0001 * h11 + h000 * h111 + h001 * h011 + h00 * h0111 -
      2 * (h001 * h011 + h01 * h0011)
    let ddD11 := h0011 * h11 + 2 * h001 * h111 + h00 * h1111 - 2 * (h011 ^ 2 + h01 * h0111)
    let B : Fin 2 → Fin 2 → ℝ :=
      ![![(ddD00 * D - dD0 * dD0) / (2 * D ^ 2), (ddD01 * D - dD0 * dD1) / (2 * D ^ 2)],
        ![(ddD01 * D - dD0 * dD1) / (2 * D ^ 2), (ddD11 * D - dD1 * dD1) / (2 * D ^ 2)]]
    (∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.castAdd 2 i) (Fin.castAdd 2 j) l) = -B i j) ∧
    (∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.natAdd 2 i) (Fin.natAdd 2 j) l) = -B i j) ∧
    (∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.castAdd 2 i) (Fin.natAdd 2 j) l) = 0) ∧
    (∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.natAdd 2 i) (Fin.castAdd 2 j) l) = 0) := by
  intro H dH ddH D dD0 dD1 ddD00 ddD01 ddD11 B
  have hD_ne : D ≠ 0 := hdet
  have hHdet : H.det = D := by simp [H, D, Matrix.det_fin_two]
  have hBinv : (blockDiag2x2 H)⁻¹ = blockDiag2x2 H⁻¹ := inv_blockDiag2x2 H (hHdet ▸ hdet)
  have hinv_eq : H⁻¹ = D⁻¹ • Matrix.of ![![h11, -h01], ![-h01, h00]] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, hHdet, Ring.inverse_eq_inv']
    ext a b; fin_cases a <;> fin_cases b <;> simp [H]
  have hI00 : H⁻¹ 0 0 = D⁻¹ * h11 := by simp [hinv_eq]
  have hI01 : H⁻¹ 0 1 = -(D⁻¹ * h01) := by simp [hinv_eq]
  have hI10 : H⁻¹ 1 0 = -(D⁻¹ * h01) := by simp [hinv_eq]
  have hI11 : H⁻¹ 1 1 = D⁻¹ * h00 := by simp [hinv_eq]
  have hI10_sym : H⁻¹ 1 0 = H⁻¹ 0 1 := by rw [hI10, hI01]
  have hdH_sym (a b c : Fin 2) : dH a b c = dH b a c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have hdH_cycl (a b c : Fin 2) : dH c a b = dH a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have hddH_sym (m a b c : Fin 2) : ddH m a b c = ddH m b a c := by
    fin_cases m <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have hddH_cycl (m a b c : Fin 2) : ddH m c a b = ddH m a b c := by
    fin_cases m <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  let G : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a b c ↦ ∑ l : Fin 2, 2⁻¹ * (H⁻¹ c l * dH a b l)
  have hG_def (a b c : Fin 2) :
      2⁻¹ * ∑ l : Fin 2, H⁻¹ c l * dH a b l = G a b c := by simp only [G, Finset.mul_sum]
  have hΓ_hh (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.castAdd 2 a) (Fin.castAdd 2 b) (Fin.castAdd 2 c) = G a b c := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDG_cast, blockDG_nat, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [← hG_def]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdH_sym b a l, hdH_cycl a b l, add_sub_cancel_right]
  have hΓ_hv (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.castAdd 2 a) (Fin.castAdd 2 b) (Fin.natAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDG_nat,
      blockDiag2x2_cast_nat, Pi.zero_apply, add_zero, sub_zero, zero_mul, mul_zero,
      Finset.sum_const_zero]
  have hΓ_vh (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.castAdd 2 a) (Fin.natAdd 2 b) (Fin.castAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDiag2x2_nat_cast, blockDG_cast,
      blockDG_nat, Pi.zero_apply, sub_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hΓ_v_h (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.natAdd 2 a) (Fin.castAdd 2 b) (Fin.castAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDiag2x2_nat_cast, blockDG_cast,
      blockDG_nat, Pi.zero_apply, zero_add, add_zero, sub_self, mul_zero, zero_mul,
      Finset.sum_const_zero]
  have hΓ_v_v_h (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.natAdd 2 a) (Fin.natAdd 2 b) (Fin.castAdd 2 c) = -G a b c := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDiag2x2_nat_nat, blockDG_cast,
      blockDG_nat, Pi.zero_apply, zero_sub, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← hG_def, ← mul_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdH_cycl a b l]; ring
  have hΓ_hv_v (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.castAdd 2 a) (Fin.natAdd 2 b) (Fin.natAdd 2 c) = G a b c := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDG_nat, Pi.zero_apply,
      zero_add, add_zero, sub_zero, zero_mul, Finset.sum_const_zero]
    exact hG_def a b c
  have hΓ_vh_v (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.natAdd 2 a) (Fin.castAdd 2 b) (Fin.natAdd 2 c) = G a b c := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDG_nat, Pi.zero_apply,
      zero_add, sub_zero, zero_mul, Finset.sum_const_zero]
    rw [← hG_def]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdH_sym b a l]
  have hΓ_vvv (a b c : Fin 2) :
      TauCeti.Manifold.christoffelOfJet (blockDiag2x2 H) (blockDG dH)
        (Fin.natAdd 2 a) (Fin.natAdd 2 b) (Fin.natAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDG_nat, Pi.zero_apply,
      add_zero, sub_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  let DG : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun m a b c ↦
    ∑ l : Fin 2, H⁻¹ c l * (2⁻¹ * ddH m a b l - ∑ q : Fin 2, dH m q l * G a b q)
  have hGD_v_m (m : Fin 2) (i j k : Fin 4) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.natAdd 2 m) i j k = 0 := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, blockDG_nat, blockDDG_nat_left,
      Pi.zero_apply, add_zero, sub_self, mul_zero, zero_mul, Finset.sum_const_zero]
  have hGD_h_hh_v (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.castAdd 2 a) (Fin.castAdd 2 b) (Fin.natAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDDG_cast_cast,
      blockDDG_cast_nat, blockDiag2x2_cast_nat, hΓ_hv, Pi.zero_apply, add_zero, sub_zero,
      mul_zero, zero_mul, Finset.sum_const_zero]
  have hGD_h_hv_h (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.castAdd 2 a) (Fin.natAdd 2 b) (Fin.castAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDiag2x2_nat_cast, blockDG_cast,
      blockDDG_cast_cast, blockDDG_cast_nat, blockDiag2x2_nat_nat, hΓ_vh, Pi.zero_apply,
      zero_add, add_zero, sub_self, mul_zero, zero_mul, Finset.sum_const_zero]
  have hGD_h_vh_h (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.natAdd 2 a) (Fin.castAdd 2 b) (Fin.castAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDiag2x2_nat_cast, blockDG_cast,
      blockDDG_cast_cast, blockDDG_cast_nat, blockDiag2x2_nat_nat, hΓ_v_h, Pi.zero_apply,
      zero_add, add_zero, sub_self, mul_zero, zero_mul, Finset.sum_const_zero]
  have hGD_hhh (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.castAdd 2 a) (Fin.castAdd 2 b) (Fin.castAdd 2 c) = DG m a b c := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDG_cast, blockDDG_cast_cast,
      blockDiag2x2_nat_cast, zero_mul, Finset.sum_const_zero, add_zero, hΓ_hh, DG]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hddH_sym m b a l, hddH_cycl m a b l]; ring
  have hGD_h_vv_h (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.natAdd 2 a) (Fin.natAdd 2 b) (Fin.castAdd 2 c) = -DG m a b c := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_cast_cast, blockDiag2x2_cast_nat, blockDG_cast, blockDDG_cast_cast,
      blockDDG_cast_nat, blockDiag2x2_nat_nat, Pi.zero_apply, zero_sub, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, hΓ_v_v_h, hΓ_vvv, mul_neg, DG, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hddH_cycl m a b l, Finset.sum_neg_distrib]; ring
  have hGD_h_hv_v (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.castAdd 2 a) (Fin.natAdd 2 b) (Fin.natAdd 2 c) = DG m a b c := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDDG_cast_cast,
      blockDDG_cast_nat, blockDiag2x2_cast_nat, Pi.zero_apply, zero_add, add_zero, sub_zero,
      zero_mul, Finset.sum_const_zero, hΓ_hv_v, DG]
  have hGD_h_vh_v (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.natAdd 2 a) (Fin.castAdd 2 b) (Fin.natAdd 2 c) = DG m a b c := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDDG_cast_cast,
      blockDDG_cast_nat, blockDiag2x2_cast_nat, Pi.zero_apply, zero_add, add_zero, sub_zero,
      zero_mul, Finset.sum_const_zero, hΓ_vh_v, DG]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hddH_sym m b a l]
  have hGD_h_vv_v (m a b c : Fin 2) :
      TauCeti.Manifold.christoffelDerivOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        (Fin.castAdd 2 m) (Fin.natAdd 2 a) (Fin.natAdd 2 b) (Fin.natAdd 2 c) = 0 := by
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def, hBinv, fin_sum_univ_four_split,
      blockDiag2x2_nat_cast, blockDiag2x2_nat_nat, blockDG_cast, blockDDG_cast_nat,
      blockDiag2x2_cast_nat, hΓ_vvv, Pi.zero_apply, add_zero, sub_self, mul_zero, zero_mul,
      Finset.sum_const_zero]
  have hG_simp (a b c : Fin 2) :
      G a b c = 2⁻¹ * (H⁻¹ c 0 * dH a b 0 + H⁻¹ c 1 * dH a b 1) := by
    simp only [G, Fin.sum_univ_two]; ring
  have hDG_simp (m a b c : Fin 2) :
      DG m a b c = H⁻¹ c 0 * (2⁻¹ * ddH m a b 0 - (dH m 0 0 * G a b 0 + dH m 1 0 * G a b 1)) +
        H⁻¹ c 1 * (2⁻¹ * ddH m a b 1 - (dH m 0 1 * G a b 0 + dH m 1 1 * G a b 1)) := by
    simp only [DG, Fin.sum_univ_two]
  have htrace_aux (D' : ℝ) (hD_eq : D' = D) (hD_ne' : D' ≠ 0)
      (hi00 : H⁻¹ 0 0 = D'⁻¹ * h11) (hi01 : H⁻¹ 0 1 = -(D'⁻¹ * h01))
      (hi10 : H⁻¹ 1 0 = -(D'⁻¹ * h01)) (hi11 : H⁻¹ 1 1 = D'⁻¹ * h00) :
      ∀ i j : Fin 2, -(∑ l : Fin 2, DG j i l l) =
        -((ddD00 * D' - dD0 * dD0) / (2 * D' ^ 2) |> fun b00 ↦
          let b01 := (ddD01 * D' - dD0 * dD1) / (2 * D' ^ 2)
          let b11 := (ddD11 * D' - dD1 * dD1) / (2 * D' ^ 2)
          ![![b00, b01], ![b01, b11]] i j) := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp only [Fin.sum_univ_two, hDG_simp, hG_simp, hi00, hi01, hi10, hi11, dH, ddH,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD_ne']
      dsimp only [ddD00, ddD01, ddD11, dD0, dD1]
      rw [hD_eq]; dsimp only [D]; ring
  have htrace (i j : Fin 2) : -(∑ l : Fin 2, DG j i l l) = -B i j :=
    htrace_aux D rfl hD_ne hI00 hI01 hI10 hI11 i j
  have hR_hh : ∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.castAdd 2 i) (Fin.castAdd 2 j) l) = -(∑ l : Fin 2, DG j i l l) := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp_rw [TauCeti.Manifold.riemannOfJet_def, fin_sum_univ_four_split]
      simp only [hGD_hhh, hGD_v_m, hGD_h_vh_v, hΓ_hh, hΓ_hv, hΓ_vh, hΓ_v_h, hΓ_hv_v, hΓ_vh_v,
        hΓ_vvv, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      simp only [Fin.sum_univ_two, hDG_simp, hG_simp, hI10_sym, dH, ddH, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hR_vv : ∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.natAdd 2 i) (Fin.natAdd 2 j) l) = -(∑ l : Fin 2, DG j i l l) := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp_rw [TauCeti.Manifold.riemannOfJet_def, fin_sum_univ_four_split]
      simp only [hGD_v_m, hGD_h_vv_h, hΓ_hh, hΓ_vh, hΓ_v_h, hΓ_hv_v, hΓ_vh_v, hΓ_vvv, hΓ_v_v_h,
        zero_add, add_zero, zero_sub, sub_zero, mul_zero, Finset.sum_const_zero]
      simp only [Fin.sum_univ_two, hDG_simp, hG_simp, hI10_sym, dH, ddH, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hR_hv : ∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.castAdd 2 i) (Fin.natAdd 2 j) l) = 0 := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp_rw [TauCeti.Manifold.riemannOfJet_def, fin_sum_univ_four_split]
      simp only [hGD_h_hv_h, hGD_v_m, hGD_h_vv_v, hΓ_hh, hΓ_hv, hΓ_vh, hΓ_hv_v, hΓ_vh_v,
        hΓ_vvv, hΓ_v_v_h, add_zero, sub_zero, zero_mul, mul_zero,
        Finset.sum_const_zero]
  have hR_vh : ∀ i j : Fin 2,
      (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
          l (Fin.natAdd 2 i) (Fin.castAdd 2 j) l) = 0 := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp_rw [TauCeti.Manifold.riemannOfJet_def, fin_sum_univ_four_split]
      simp only [hGD_v_m, hGD_h_vh_h, hΓ_hh, hΓ_hv, hΓ_vh, hΓ_v_h, hΓ_vh_v, hΓ_vvv, hΓ_v_v_h,
        add_zero, sub_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  exact ⟨fun i j ↦ (hR_hh i j).trans (htrace i j),
    fun i j ↦ (hR_vv i j).trans (htrace i j), hR_hv, hR_vh⟩

private theorem secondKoszulForm_explicit_quot (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (x : V) :
    let h00 := hessianMatrix2D f x.1 0 0
    let h01 := hessianMatrix2D f x.1 0 1
    let h11 := hessianMatrix2D f x.1 1 1
    let d_ (a b c : Fin 2) := fderiv ℝ (fun y ↦ hessianMatrix2D f y b c) x.1 (e2Basis a)
    let dd_ (m a b c : Fin 2) :=
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y b c) z (e2Basis a)) x.1 (e2Basis m)
    let D := h00 * h11 - h01 * h01
    let dD0 := d_ 0 0 0 * h11 + h00 * d_ 0 1 1 - 2 * h01 * d_ 0 0 1
    let dD1 := d_ 0 0 1 * h11 + h00 * d_ 1 1 1 - 2 * h01 * d_ 0 1 1
    let ddD00 := dd_ 0 0 0 0 * h11 + 2 * d_ 0 0 0 * d_ 0 1 1 + h00 * dd_ 0 0 1 1 -
      2 * (d_ 0 0 1 ^ 2 + h01 * dd_ 0 0 0 1)
    let ddD01 := dd_ 0 0 0 1 * h11 + d_ 0 0 0 * d_ 1 1 1 + d_ 0 0 1 * d_ 0 1 1 + h00 * dd_ 0 1 1 1 -
      2 * (d_ 0 0 1 * d_ 0 1 1 + h01 * dd_ 0 0 1 1)
    let ddD11 := dd_ 0 0 1 1 * h11 + 2 * d_ 0 0 1 * d_ 1 1 1 + h00 * dd_ 1 1 1 1 -
      2 * (d_ 0 1 1 ^ 2 + h01 * dd_ 0 1 1 1)
    let B : Fin 2 → Fin 2 → ℝ :=
      ![![(ddD00 * D - dD0 * dD0) / (2 * D ^ 2), (ddD01 * D - dD0 * dD1) / (2 * D ^ 2)],
        ![(ddD01 * D - dD0 * dD1) / (2 * D ^ 2), (ddD11 * D - dD1 * dD1) / (2 * D ^ 2)]]
    ∀ i j : Fin 2, secondKoszulForm V f hdet i j x = B i j := by
  intro h00 h01 h11 d_ dd_ D dD0 dD1 ddD00 ddD01 ddD11 B
  let Δ : E2 → ℝ := fun y ↦ (hessianMatrix2D f y).det
  have hΔ_eq (y : E2) : Δ y = hessianMatrix2D f y 0 0 * hessianMatrix2D f y 1 1 -
      hessianMatrix2D f y 0 1 * hessianMatrix2D f y 0 1 := by
    simp only [Δ, det_hessianMatrix2D, sq, partialXX_def, partialXY_def, partialYY_def,
      ← hessianMatrix2D_apply f y 0 0, ← hessianMatrix2D_apply f y 1 0,
      ← hessianMatrix2D_apply f y 1 1, (hessianMatrix2D_isSymm f y).apply 0 1]
  have hcdΔ : ContDiff ℝ ∞ Δ := by
    rw [show Δ = fun y ↦ hessianMatrix2D f y 0 0 * hessianMatrix2D f y 1 1 -
        hessianMatrix2D f y 0 1 * hessianMatrix2D f y 0 1 from funext hΔ_eq]
    exact ((contDiff_hessEntry f 0 0).mul (contDiff_hessEntry f 1 1)).sub
      ((contDiff_hessEntry f 0 1).mul (contDiff_hessEntry f 0 1))
  have hdΔ (z : E2) (k : Fin 2) :
      fderiv ℝ Δ z (e2Basis k) =
        fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 0) z (e2Basis k) * hessianMatrix2D f z 1 1 +
        hessianMatrix2D f z 0 0 * fderiv ℝ (fun y ↦ hessianMatrix2D f y 1 1) z (e2Basis k) -
        2 * hessianMatrix2D f z 0 1 * fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 1) z (e2Basis k) := by
    have h00d := (contDiff_hessEntry f 0 0).differentiable (by simp) z |>.hasFDerivAt
    have h01d := (contDiff_hessEntry f 0 1).differentiable (by simp) z |>.hasFDerivAt
    have h11d := (contDiff_hessEntry f 1 1).differentiable (by simp) z |>.hasFDerivAt
    rw [show Δ = (fun y ↦ hessianMatrix2D f y 0 0) * (fun y ↦ hessianMatrix2D f y 1 1) -
        (fun y ↦ hessianMatrix2D f y 0 1) * (fun y ↦ hessianMatrix2D f y 0 1)
      from funext hΔ_eq, ((h00d.mul h11d).sub (h01d.mul h01d)).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hdΔ_cd (k : Fin 2) : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ Δ z (e2Basis k)) :=
    (hcdΔ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd2Δ (k m : Fin 2) :
      fderiv ℝ (fun z ↦ fderiv ℝ Δ z (e2Basis k)) x.1 (e2Basis m) =
        dd_ m k 0 0 * h11 + d_ m 0 0 * d_ k 1 1 + d_ k 0 0 * d_ m 1 1 + h00 * dd_ m k 1 1 -
          2 * (d_ m 0 1 * d_ k 0 1 + h01 * dd_ m k 0 1) := by
    have hd_cd (a b : Fin 2) : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y a b) z
        (e2Basis k)) := ((contDiff_hessEntry f a b).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const
    have ha := ((hd_cd 0 0).differentiable (by simp) x.1).hasFDerivAt.mul
      ((contDiff_hessEntry f 1 1).differentiable (by simp) x.1).hasFDerivAt
    have hb := ((contDiff_hessEntry f 0 0).differentiable (by simp) x.1).hasFDerivAt.mul
      ((hd_cd 1 1).differentiable (by simp) x.1).hasFDerivAt
    have hc := (((contDiff_hessEntry f 0 1).differentiable (by simp) x.1).hasFDerivAt.mul
      ((hd_cd 0 1).differentiable (by simp) x.1).hasFDerivAt).const_mul (2 : ℝ)
    have hΔk : (fun z ↦ fderiv ℝ Δ z (e2Basis k)) =
        (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 0) z (e2Basis k)) *
          (fun z ↦ hessianMatrix2D f z 1 1) +
        (fun z ↦ hessianMatrix2D f z 0 0) *
          (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y 1 1) z (e2Basis k)) -
        fun y ↦ (2 : ℝ) * ((fun z ↦ hessianMatrix2D f z 0 1) *
          (fun z ↦ fderiv ℝ (fun w ↦ hessianMatrix2D f w 0 1) z (e2Basis k))) y :=
      funext fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; rw [hdΔ z k]; ring
    rw [hΔk, ((ha.add hb).sub hc).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, h00, h01, h11, d_, dd_]; ring
  have hd_23 (m a b : Fin 2) : d_ m a b = d_ m b a := by
    dsimp only [d_]
    rw [show (fun y ↦ hessianMatrix2D f y a b) = fun y ↦ hessianMatrix2D f y b a from
      funext fun y ↦ (hessianMatrix2D_isSymm f y).apply b a]
  have hd01_1 : d_ 1 0 0 = d_ 0 0 1 :=
    (fderiv_hessEntry_symm_three f x.1 1 0 0).trans (hd_23 0 1 0)
  have hd11_0 : d_ 1 0 1 = d_ 0 1 1 := fderiv_hessEntry_symm_three f x.1 1 0 1
  have s := fderiv2_hessEntry_symm_all f x.1
  have hdd_0100 : dd_ 1 0 0 0 = dd_ 0 0 0 1 :=
    (s 1 0 0 0).1.trans ((s 0 1 0 0).2.1.trans (s 0 0 1 0).2.2)
  have hdd_1000 : dd_ 0 1 0 0 = dd_ 0 0 0 1 := (s 0 1 0 0).2.1.trans (s 0 0 1 0).2.2
  have hdd_1100 : dd_ 1 1 0 0 = dd_ 0 0 1 1 :=
    (s 1 1 0 0).2.1.trans ((s 1 0 1 0).1.trans ((s 0 1 1 0).2.2.trans (s 0 1 0 1).2.1))
  have hdd_0101 : dd_ 1 0 0 1 = dd_ 0 0 1 1 := (s 1 0 0 1).1.trans (s 0 1 0 1).2.1
  have hdd_1001 : dd_ 0 1 0 1 = dd_ 0 0 1 1 := (s 0 1 0 1).2.1
  have hdd_0111 : dd_ 1 0 1 1 = dd_ 0 1 1 1 := (s 1 0 1 1).1
  have hdd_1101 : dd_ 1 1 0 1 = dd_ 0 1 1 1 := (s 1 1 0 1).2.1.trans (s 1 0 1 1).1
  have hdΔ0 : fderiv ℝ Δ x.1 (e2Basis 0) = dD0 := hdΔ x.1 0
  have hdΔ1 : fderiv ℝ Δ x.1 (e2Basis 1) = dD1 := by
    rw [hdΔ]
    change d_ 1 0 0 * h11 + h00 * d_ 1 1 1 - 2 * h01 * d_ 1 0 1 = dD1
    rw [hd01_1, hd11_0]
  have hd2Δ00 : fderiv ℝ (fun z ↦ fderiv ℝ Δ z (e2Basis 0)) x.1 (e2Basis 0) = ddD00 := by
    rw [hd2Δ]; dsimp only [ddD00]; ring
  have hd2Δ01 : fderiv ℝ (fun z ↦ fderiv ℝ Δ z (e2Basis 0)) x.1 (e2Basis 1) = ddD01 := by
    rw [hd2Δ, hdd_0100, hd01_1, hdd_0111, hd11_0, hdd_0101]; dsimp only [ddD01]; ring
  have hd2Δ10 : fderiv ℝ (fun z ↦ fderiv ℝ Δ z (e2Basis 1)) x.1 (e2Basis 0) = ddD01 := by
    rw [hd2Δ, hdd_1000, hd01_1, hd11_0, hdd_1001]
  have hd2Δ11 : fderiv ℝ (fun z ↦ fderiv ℝ Δ z (e2Basis 1)) x.1 (e2Basis 1) = ddD11 := by
    rw [hd2Δ, hdd_1100, hd01_1, hd11_0, hdd_1101]; dsimp only [ddD11]; ring
  have hlog_eq : (fun y : E2 ↦ Real.log |Δ y|) = fun y ↦ Real.log (Δ y) :=
    funext fun y ↦ Real.log_abs _
  have hlog_fderiv (i : Fin 2) :
      (fun z : E2 ↦ fderiv ℝ (fun y ↦ Real.log |Δ y|) z (e2Basis i)) =ᶠ[𝓝 x.1]
        fun z ↦ (fderiv ℝ Δ z (e2Basis i)) * (Δ z)⁻¹ := by
    filter_upwards [V.isOpen.mem_nhds x.2] with z hz
    have hfd := ((hcdΔ.differentiable (by simp) z).hasFDerivAt.log (hdet ⟨z, hz⟩)).fderiv
    rw [hlog_eq, hfd, smul_apply, smul_eq_mul, mul_comm]
  have hD_eq : Δ x.1 = D := hΔ_eq x.1
  have hD_det : (hessianMatrix2D f x.1).det = D := hD_eq
  have hdet' : D ≠ 0 := hD_eq ▸ hdet x
  have hinv := (hasFDerivAt_inv (hdet x)).comp x.1 (hcdΔ.differentiable (by simp) x.1).hasFDerivAt
  have hmul (i : Fin 2) :=
    ((hdΔ_cd i).differentiable (by simp) x.1).hasFDerivAt.mul hinv
  have hstep (i j : Fin 2) :
      secondKoszulForm V f hdet i j x =
        (1 / 2 : ℝ) * (fderiv ℝ Δ x.1 (e2Basis i) * (-((D ^ 2)⁻¹) * fderiv ℝ Δ x.1 (e2Basis j)) +
          D⁻¹ * fderiv ℝ (fun z ↦ fderiv ℝ Δ z (e2Basis i)) x.1 (e2Basis j)) := by
    rw [secondKoszulForm_eq_half_fderiv_log_abs_det, (hlog_fderiv i).fderiv_eq,
      show (fun z ↦ fderiv ℝ Δ z (e2Basis i) * (Δ z)⁻¹) =
        (fun z ↦ fderiv ℝ Δ z (e2Basis i)) * ((fun t ↦ t⁻¹) ∘ Δ) from rfl, (hmul i).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hD_eq, hD_det]
    ring
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [hstep, hdΔ0, hd2Δ00]; simp only [B, Matrix.cons_val_zero]
    field_simp [hdet']; ring
  · rw [hstep, hdΔ0, hdΔ1, hd2Δ01]; simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hdet']; ring
  · rw [hstep, hdΔ1, hdΔ0, hd2Δ10]; simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hdet']; ring
  · rw [hstep, hdΔ1, hd2Δ11]; simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hdet']; ring

private theorem fin4_eq_castAdd_or_natAdd (x : Fin 4) :
    (∃ a : Fin 2, x = Fin.castAdd 2 a) ∨ (∃ a : Fin 2, x = Fin.natAdd 2 a) := by
  fin_cases x
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

private theorem shima_ricciTensor_openBasis_eq (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (p : shimaTangentOpen V) :
    (∀ i j : Fin 2,
      (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.castAdd 2 i)) (shimaOpenBasis V p (Fin.castAdd 2 j)) =
      -secondKoszulForm V f hdet i j (shimaProj V p)) ∧
    (∀ i j : Fin 2,
      (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.natAdd 2 i)) (shimaOpenBasis V p (Fin.natAdd 2 j)) =
      -secondKoszulForm V f hdet i j (shimaProj V p)) ∧
    (∀ i j : Fin 2,
      (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.castAdd 2 i)) (shimaOpenBasis V p (Fin.natAdd 2 j)) = 0) ∧
    (∀ i j : Fin 2,
      (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.natAdd 2 i)) (shimaOpenBasis V p (Fin.castAdd 2 j)) = 0) := by
  have hy_src : p ∈ (extChartAt 𝓘(ℝ, E2 × E2) p).source := mem_extChartAt_source p
  have hbase : p ∈ (trivializationAt (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) p).baseSet :=
    mem_baseSet_trivializationAt _ _ p
  have hint : extChartAt 𝓘(ℝ, E2 × E2) p p ∈ interior (Set.range 𝓘(ℝ, E2 × E2)) := by simp
  have hB_eq (a : Fin 4) :
      (trivializationAt (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) p).basisAt
        shimaModelBasis hbase a = shimaOpenBasis V p a := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p).injective
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective
    rw [shimaOpenBasis_apply, TauCeti.Manifold.basisAt_apply shimaModelBasis hbase a,
      Trivialization.symmL_apply _ hbase, opens_trivializationAt_symm_e2Prod]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hchart_ev : (shimaTangentMetric V f hdet).chartMetric p =ᶠ[𝓝 p.1]
      shimaModelBilinRicci f := by
    filter_upwards [(shimaTangentOpen V).isOpen.mem_nhds p.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, E2 × E2) p).target := by
      rw [Opens.extChartAt_opens_target]; exact hz
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [(shimaTangentMetric V f hdet).chartMetric_apply hzt u v, shimaTangentMetric_apply,
      opens_trivializationAt_symm_e2Prod, opens_trivializationAt_symm_e2Prod]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    have hcoe : ((extChartAt 𝓘(ℝ, E2 × E2) p).symm z : E2 × E2) = z :=
      (Opens.coe_extChartAt_symm_apply (shimaTangentOpen V) p hzt).trans (by simp)
    rw [shimaProj_coe, congrArg Prod.fst hcoe, shimaModelBilinRicci_apply]
  have hp_ext : extChartAt 𝓘(ℝ, E2 × E2) p p = p.1 := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  let x := shimaProj V p
  let H := Matrix.of ![![hessianMatrix2D f x.1 0 0, hessianMatrix2D f x.1 0 1],
    ![hessianMatrix2D f x.1 0 1, hessianMatrix2D f x.1 1 1]]
  let d_ (a b c : Fin 2) := fderiv ℝ (fun y ↦ hessianMatrix2D f y b c) x.1 (e2Basis a)
  let dd_ (m a b c : Fin 2) :=
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ hessianMatrix2D f y b c) z (e2Basis a)) x.1 (e2Basis m)
  let dH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
    Matrix.of ![![d_ 0 0 0, d_ 0 0 1], ![d_ 0 0 1, d_ 0 1 1]],
    Matrix.of ![![d_ 0 0 1, d_ 0 1 1], ![d_ 0 1 1, d_ 1 1 1]]]
  let ddH : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
    ![Matrix.of ![![dd_ 0 0 0 0, dd_ 0 0 0 1], ![dd_ 0 0 0 1, dd_ 0 0 1 1]],
      Matrix.of ![![dd_ 0 0 0 1, dd_ 0 0 1 1], ![dd_ 0 0 1 1, dd_ 0 1 1 1]]],
    ![Matrix.of ![![dd_ 0 0 0 1, dd_ 0 0 1 1], ![dd_ 0 0 1 1, dd_ 0 1 1 1]],
      Matrix.of ![![dd_ 0 0 1 1, dd_ 0 1 1 1], ![dd_ 0 1 1 1, dd_ 1 1 1 1]]]]
  have hH_entry : ∀ a b : Fin 2, H a b = hessianMatrix2D f x.1 a b := by
    have hs10 : hessianMatrix2D f x.1 0 1 = hessianMatrix2D f x.1 1 0 :=
      (hessianMatrix2D_isSymm f x.1).apply 1 0
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
      Fin.forall_fin_two.mpr ⟨hs10, rfl⟩⟩
  have hdH_entry : ∀ a c d : Fin 2, dH a c d = d_ a c d := by
    have hd_23 (m a b : Fin 2) : d_ m a b = d_ m b a := by
      dsimp only [d_]
      rw [show (fun y ↦ hessianMatrix2D f y a b) = fun y ↦ hessianMatrix2D f y b a from
        funext fun y ↦ (hessianMatrix2D_isSymm f y).apply b a]
    have e100 : d_ 0 0 1 = d_ 1 0 0 :=
      ((fderiv_hessEntry_symm_three f x.1 1 0 0).trans (hd_23 0 1 0)).symm
    have e101 : d_ 0 1 1 = d_ 1 0 1 := (fderiv_hessEntry_symm_three f x.1 1 0 1).symm
    refine Fin.forall_fin_two.mpr ⟨
      Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
        Fin.forall_fin_two.mpr ⟨hd_23 0 0 1, rfl⟩⟩,
      Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨e100, e101⟩,
        Fin.forall_fin_two.mpr ⟨e101.trans (hd_23 1 0 1), rfl⟩⟩⟩
  have hddH_entry : ∀ m a c d : Fin 2, ddH m a c d = dd_ m a c d := by
    have s := fderiv2_hessEntry_symm_all f x.1
    have e0010 : dd_ 0 0 0 1 = dd_ 0 0 1 0 := (s 0 0 0 1).2.2
    have e0100 : dd_ 0 0 0 1 = dd_ 0 1 0 0 := e0010.trans (s 0 0 1 0).2.1
    have e1000 : dd_ 0 0 0 1 = dd_ 1 0 0 0 := e0100.trans (s 0 1 0 0).1
    have e0101 : dd_ 0 0 1 1 = dd_ 0 1 0 1 := (s 0 0 1 1).2.1
    have e0110 : dd_ 0 0 1 1 = dd_ 0 1 1 0 := e0101.trans (s 0 1 0 1).2.2
    have e1001 : dd_ 0 0 1 1 = dd_ 1 0 0 1 := e0101.trans (s 0 1 0 1).1
    have e1010 : dd_ 0 0 1 1 = dd_ 1 0 1 0 := e1001.trans (s 1 0 0 1).2.2
    have e1100 : dd_ 0 0 1 1 = dd_ 1 1 0 0 := e1010.trans (s 1 0 1 0).2.1
    have e1011 : dd_ 0 1 1 1 = dd_ 1 0 1 1 := (s 0 1 1 1).1
    have e1101 : dd_ 0 1 1 1 = dd_ 1 1 0 1 := e1011.trans (s 1 0 1 1).2.1
    have e1110 : dd_ 0 1 1 1 = dd_ 1 1 1 0 := e1101.trans (s 1 1 0 1).2.2
    refine Fin.forall_fin_two.mpr ⟨
      Fin.forall_fin_two.mpr ⟨
        Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
          Fin.forall_fin_two.mpr ⟨e0010, rfl⟩⟩,
        Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨e0100, e0101⟩,
          Fin.forall_fin_two.mpr ⟨e0110, rfl⟩⟩⟩,
      Fin.forall_fin_two.mpr ⟨
        Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨e1000, e1001⟩,
          Fin.forall_fin_two.mpr ⟨e1010, e1011⟩⟩,
        Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨e1100, e1101⟩,
          Fin.forall_fin_two.mpr ⟨e1110, rfl⟩⟩⟩⟩
  have h0jet : LinearMap.toMatrix₂ shimaModelBasis shimaModelBasis
      ((shimaTangentMetric V f hdet).chartMetric p (extChartAt 𝓘(ℝ, E2 × E2) p p)).toBilinForm =
      blockDiag2x2 H := by
    rw [hp_ext, hchart_ev.self_of_nhds]; ext a b
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      shimaModelBilinRicci_apply]
    rcases fin4_eq_castAdd_or_natAdd a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin4_eq_castAdd_or_natAdd b with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [shimaModelBasis_castAdd, shimaModelBasis_castAdd]; dsimp only
      simp only [map_zero, add_zero]
      rw [hessianMetricBilin_e2Basis, blockDiag2x2_cast_cast, hH_entry, shimaProj_coe]
    · rw [shimaModelBasis_castAdd, shimaModelBasis_natAdd]; dsimp only
      simp only [map_zero, zero_apply, zero_add, blockDiag2x2_cast_nat]
    · rw [shimaModelBasis_natAdd, shimaModelBasis_castAdd]; dsimp only
      simp only [map_zero, zero_apply, add_zero, blockDiag2x2_nat_cast]
    · rw [shimaModelBasis_natAdd, shimaModelBasis_natAdd]; dsimp only
      simp only [map_zero, zero_add]
      rw [hessianMetricBilin_e2Basis, blockDiag2x2_nat_nat, hH_entry, shimaProj_coe]
  have hcomp_deriv (G : E2 → ℝ) (hG : ContDiff ℝ ∞ G) (w₁ w₂ : E2 × E2) :
      fderiv ℝ (fun z : E2 × E2 ↦ fderiv ℝ (fun z' : E2 × E2 ↦ G z'.1) z w₁) p.1 w₂ =
        fderiv ℝ (fun y : E2 ↦ fderiv ℝ G y w₁.1) p.1.1 w₂.1 := by
    have heq_f : (fun z : E2 × E2 ↦ fderiv ℝ (fun z' : E2 × E2 ↦ G z'.1) z w₁) =
        fun z ↦ fderiv ℝ G z.1 w₁.1 := funext fun z ↦
      congrArg (fun L : (E2 × E2) →L[ℝ] ℝ ↦ L w₁)
        ((hG.differentiable (by simp) z.1).hasFDerivAt.comp z
          (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt).fderiv
    have hcd1 : ContDiff ℝ ∞ (fun y : E2 ↦ fderiv ℝ G y w₁.1) :=
      (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [heq_f]
    exact congrArg (fun L : (E2 × E2) →L[ℝ] ℝ ↦ L w₂)
      ((hcd1.differentiable (by simp) p.1.1).hasFDerivAt.comp p.1
        (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt).fderiv
  have hcomp1 (G : E2 → ℝ) (hG : ContDiff ℝ ∞ G) (w : E2 × E2) :
      fderiv ℝ (fun z : E2 × E2 ↦ G z.1) p.1 w = fderiv ℝ G p.1.1 w.1 :=
    congrArg (fun L : (E2 × E2) →L[ℝ] ℝ ↦ L w)
      ((hG.differentiable (by simp) p.1.1).hasFDerivAt.comp p.1
        (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt).fderiv
  have hev_entry (c d : Fin 4) : (fun z : E2 × E2 ↦ (shimaTangentMetric V f hdet).chartMetric p z
      (shimaModelBasis c) (shimaModelBasis d)) =ᶠ[𝓝 p.1]
      fun z ↦ shimaModelBilinRicci f z (shimaModelBasis c) (shimaModelBasis d) :=
    hchart_ev.mono fun z hz ↦ by dsimp only; rw [hz]
  have hm_cc (c d : Fin 2) :
      (fun z : E2 × E2 ↦ shimaModelBilinRicci f z (shimaModelBasis (Fin.castAdd 2 c))
        (shimaModelBasis (Fin.castAdd 2 d))) = fun z ↦ hessianMatrix2D f z.1 c d :=
    funext fun z ↦ by
      rw [shimaModelBilinRicci_apply, shimaModelBasis_castAdd, shimaModelBasis_castAdd]
      dsimp only
      simp only [map_zero, add_zero, hessianMetricBilin_e2Basis]
  have hm_cn (c d : Fin 2) :
      (fun z : E2 × E2 ↦ shimaModelBilinRicci f z (shimaModelBasis (Fin.castAdd 2 c))
        (shimaModelBasis (Fin.natAdd 2 d))) = 0 :=
    funext fun z ↦ by
      rw [shimaModelBilinRicci_apply, shimaModelBasis_castAdd, shimaModelBasis_natAdd]
      dsimp only
      simp only [map_zero, zero_apply, zero_add, Pi.zero_apply]
  have hm_nc (c d : Fin 2) :
      (fun z : E2 × E2 ↦ shimaModelBilinRicci f z (shimaModelBasis (Fin.natAdd 2 c))
        (shimaModelBasis (Fin.castAdd 2 d))) = 0 :=
    funext fun z ↦ by
      rw [shimaModelBilinRicci_apply, shimaModelBasis_natAdd, shimaModelBasis_castAdd]
      dsimp only
      simp only [map_zero, zero_apply, add_zero, Pi.zero_apply]
  have hm_nn (c d : Fin 2) :
      (fun z : E2 × E2 ↦ shimaModelBilinRicci f z (shimaModelBasis (Fin.natAdd 2 c))
        (shimaModelBasis (Fin.natAdd 2 d))) = fun z ↦ hessianMatrix2D f z.1 c d :=
    funext fun z ↦ by
      rw [shimaModelBilinRicci_apply, shimaModelBasis_natAdd, shimaModelBasis_natAdd]
      dsimp only
      simp only [map_zero, zero_add, hessianMetricBilin_e2Basis]
  have h1jet : (fun a c d ↦ fderiv ℝ (fun z ↦ (shimaTangentMetric V f hdet).chartMetric p z
        (shimaModelBasis c) (shimaModelBasis d)) (extChartAt 𝓘(ℝ, E2 × E2) p p)
        (shimaModelBasis a)) = blockDG dH := by
    ext a c d; rw [hp_ext, (hev_entry c d).fderiv_eq]
    rcases fin4_eq_castAdd_or_natAdd a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin4_eq_castAdd_or_natAdd c with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases fin4_eq_castAdd_or_natAdd d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [hm_cc, shimaModelBasis_castAdd, blockDG_cast, blockDiag2x2_cast_cast,
        hcomp1 _ (contDiff_hessEntry f c d), hdH_entry]; dsimp only [d_]; rw [shimaProj_coe]
    · rw [hm_cn, blockDG_cast, blockDiag2x2_cast_nat]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply]
    · rw [hm_nc, blockDG_cast, blockDiag2x2_nat_cast]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply]
    · rw [hm_nn, shimaModelBasis_castAdd, blockDG_cast, blockDiag2x2_nat_nat,
        hcomp1 _ (contDiff_hessEntry f c d), hdH_entry]; dsimp only [d_]; rw [shimaProj_coe]
    · rw [hm_cc, shimaModelBasis_natAdd, blockDG_nat, hcomp1 _ (contDiff_hessEntry f c d)]
      simp only [Pi.zero_apply, map_zero]
    · rw [hm_cn, blockDG_nat]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply]
    · rw [hm_nc, blockDG_nat]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply]
    · rw [hm_nn, shimaModelBasis_natAdd, blockDG_nat, hcomp1 _ (contDiff_hessEntry f c d)]
      simp only [Pi.zero_apply, map_zero]
  have h2jet : (fun m a c d ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
        (shimaTangentMetric V f hdet).chartMetric p z' (shimaModelBasis c) (shimaModelBasis d))
          z (shimaModelBasis a)) (extChartAt 𝓘(ℝ, E2 × E2) p p) (shimaModelBasis m)) =
      blockDDG ddH := by
    ext m a c d; rw [hp_ext]
    have hev1 : (fun z : E2 × E2 ↦ fderiv ℝ (fun z' ↦ (shimaTangentMetric V f hdet).chartMetric
          p z' (shimaModelBasis c) (shimaModelBasis d)) z (shimaModelBasis a)) =ᶠ[𝓝 p.1]
        fun z ↦ fderiv ℝ (fun z' ↦
          shimaModelBilinRicci f z' (shimaModelBasis c) (shimaModelBasis d))
          z (shimaModelBasis a) :=
      (hev_entry c d).eventuallyEq_nhds.mono fun z hz ↦
        congrArg (fun L : (E2 × E2) →L[ℝ] ℝ ↦ L (shimaModelBasis a)) hz.fderiv_eq
    rw [hev1.fderiv_eq]
    rcases fin4_eq_castAdd_or_natAdd m with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      rcases fin4_eq_castAdd_or_natAdd a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin4_eq_castAdd_or_natAdd c with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases fin4_eq_castAdd_or_natAdd d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [hm_cc, shimaModelBasis_castAdd, shimaModelBasis_castAdd, blockDDG_cast_cast,
        blockDiag2x2_cast_cast, hcomp_deriv _ (contDiff_hessEntry f c d), hddH_entry]
      dsimp only [dd_]; rw [shimaProj_coe]
    · rw [hm_cn, blockDDG_cast_cast, blockDiag2x2_cast_nat]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nc, blockDDG_cast_cast, blockDiag2x2_nat_cast]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nn, shimaModelBasis_castAdd, shimaModelBasis_castAdd, blockDDG_cast_cast,
        blockDiag2x2_nat_nat, hcomp_deriv _ (contDiff_hessEntry f c d), hddH_entry]
      dsimp only [dd_]; rw [shimaProj_coe]
    · rw [hm_cc, shimaModelBasis_natAdd, shimaModelBasis_castAdd, blockDDG_cast_nat,
        hcomp_deriv _ (contDiff_hessEntry f c d)]; dsimp only
      simp only [map_zero, Pi.zero_apply, fderiv_const_apply, zero_apply]
    · rw [hm_cn, blockDDG_cast_nat]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nc, blockDDG_cast_nat]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nn, shimaModelBasis_natAdd, shimaModelBasis_castAdd, blockDDG_cast_nat,
        hcomp_deriv _ (contDiff_hessEntry f c d)]; dsimp only
      simp only [map_zero, Pi.zero_apply, fderiv_const_apply, zero_apply]
    · rw [hm_cc, shimaModelBasis_castAdd, shimaModelBasis_natAdd, blockDDG_nat_left,
        hcomp_deriv _ (contDiff_hessEntry f c d)]; dsimp only
      simp only [map_zero, Pi.zero_apply]
    · rw [hm_cn, blockDDG_nat_left]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nc, blockDDG_nat_left]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nn, shimaModelBasis_castAdd, shimaModelBasis_natAdd, blockDDG_nat_left,
        hcomp_deriv _ (contDiff_hessEntry f c d)]; dsimp only
      simp only [map_zero, Pi.zero_apply]
    · rw [hm_cc, shimaModelBasis_natAdd, shimaModelBasis_natAdd, blockDDG_nat_left,
        hcomp_deriv _ (contDiff_hessEntry f c d)]; dsimp only
      simp only [map_zero, Pi.zero_apply]
    · rw [hm_cn, blockDDG_nat_left]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nc, blockDDG_nat_left]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, fderiv_const_apply]
    · rw [hm_nn, shimaModelBasis_natAdd, shimaModelBasis_natAdd, blockDDG_nat_left,
        hcomp_deriv _ (contDiff_hessEntry f c d)]; dsimp only
      simp only [map_zero, Pi.zero_apply]
  have hdet_raw : hessianMatrix2D f x.1 0 0 * hessianMatrix2D f x.1 1 1 -
      hessianMatrix2D f x.1 0 1 * hessianMatrix2D f x.1 0 1 ≠ 0 := by
    have hD := hdet x
    have hs10 : hessianMatrix2D f x.1 1 0 = hessianMatrix2D f x.1 0 1 :=
      (hessianMatrix2D_isSymm f x.1).apply 0 1
    rwa [det_hessianMatrix2D, sq, partialXX_def, partialXY_def, partialYY_def,
      ← hessianMatrix2D_apply f x.1 0 0, ← hessianMatrix2D_apply f x.1 1 0,
      ← hessianMatrix2D_apply f x.1 1 1, hs10] at hD
  have hjet_id := riemannOfJet_blockHessian (hessianMatrix2D f x.1 0 0)
    (hessianMatrix2D f x.1 0 1) (hessianMatrix2D f x.1 1 1) hdet_raw
    (d_ 0 0 0) (d_ 0 0 1) (d_ 0 1 1) (d_ 1 1 1)
    (dd_ 0 0 0 0) (dd_ 0 0 0 1) (dd_ 0 0 1 1) (dd_ 0 1 1 1) (dd_ 1 1 1 1)
  have hkos := secondKoszulForm_explicit_quot V f hdet x
  have hR_sum (a b : Fin 4) :
      (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p a) (shimaOpenBasis V p b) =
      ∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (blockDiag2x2 H) (blockDG dH) (blockDDG ddH)
        l a b l := by
    rw [← hB_eq a, ← hB_eq b, shima_ricciTensor_eq_sum_riemannOfJet_abstract
      (shimaTangentMetric V f hdet) shimaModelBasis hy_src hint hbase a b,
      h0jet, h1jet, h2jet]
  refine ⟨fun i j ↦ (hR_sum _ _).trans ((hjet_id.1 i j).trans (by rw [hkos i j])),
    fun i j ↦ (hR_sum _ _).trans ((hjet_id.2.1 i j).trans (by rw [hkos i j])),
    fun i j ↦ (hR_sum _ _).trans (hjet_id.2.2.1 i j),
    fun i j ↦ (hR_sum _ _).trans (hjet_id.2.2.2 i j)⟩

/-- Horizontal Levi-Civita Ricci components of `shimaTangentMetric`:
`Ric^T_p(∂_{x^i}, ∂_{x^j}) = -b_{ij}(π(p))`. -/
theorem ricciTensor_shimaTangentMetric_horiz (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (p : shimaTangentOpen V) (i j : Fin 2) :
    (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.castAdd 2 i)) (shimaOpenBasis V p (Fin.castAdd 2 j)) =
      -secondKoszulForm V f hdet i j (shimaProj V p) :=
  (shima_ricciTensor_openBasis_eq V f hdet p).1 i j

/-- Vertical Levi-Civita Ricci components of `shimaTangentMetric`:
`Ric^T_p(∂_{ξ^i}, ∂_{ξ^j}) = -b_{ij}(π(p))`. -/
theorem ricciTensor_shimaTangentMetric_vert (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (p : shimaTangentOpen V) (i j : Fin 2) :
    (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.natAdd 2 i)) (shimaOpenBasis V p (Fin.natAdd 2 j)) =
      -secondKoszulForm V f hdet i j (shimaProj V p) :=
  (shima_ricciTensor_openBasis_eq V f hdet p).2.1 i j

/-- Mixed horizontal-vertical Levi-Civita Ricci components of `shimaTangentMetric` vanish:
`Ric^T_p(∂_{x^i}, ∂_{ξ^j}) = 0` and `Ric^T_p(∂_{ξ^i}, ∂_{x^j}) = 0`. -/
theorem ricciTensor_shimaTangentMetric_mixed (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (p : shimaTangentOpen V) (i j : Fin 2) :
    (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.castAdd 2 i)) (shimaOpenBasis V p (Fin.natAdd 2 j)) = 0 ∧
      (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
        (shimaOpenBasis V p (Fin.natAdd 2 i)) (shimaOpenBasis V p (Fin.castAdd 2 j)) = 0 :=
  ⟨(shima_ricciTensor_openBasis_eq V f hdet p).2.2.1 i j,
   (shima_ricciTensor_openBasis_eq V f hdet p).2.2.2 i j⟩

/-! ### 4. Holomorphic `(1,1)` Ricci Tensor `R^T_{i\bar{j}} = -(1/2)(b_{ij} ∘ π)` -/

/-- Holomorphic `(1,1)` Wirtinger Ricci component `R^T_{i\bar{j}} = Ric^T(∂_{z^i}, ∂_{\bar{z}^j})`
where `∂_{z^i} = (1/2)(∂_{x^i} - i ∂_{ξ^i})` and `∂_{\bar{z}^j} = (1/2)(∂_{x^j} + i ∂_{ξ^j})`. -/
def shimaHolomorphicRicci (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i j : Fin 2)
    (p : shimaTangentOpen V) : ℂ :=
  let R := (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
  let dx_i := shimaOpenBasis V p (Fin.castAdd 2 i)
  let dx_j := shimaOpenBasis V p (Fin.castAdd 2 j)
  let dxi_i := shimaOpenBasis V p (Fin.natAdd 2 i)
  let dxi_j := shimaOpenBasis V p (Fin.natAdd 2 j)
  (((1 / 4 : ℝ) * (R dx_i dx_j + R dxi_i dxi_j)) : ℂ) +
    Complex.I * (((1 / 4 : ℝ) * (R dx_i dxi_j - R dxi_i dx_j)) : ℂ)

/-- Equivalence of `shimaHolomorphicRicci` with the canonical `ℂ`-bilinear extension
`B.baseChange ℂ` of the real Ricci tensor evaluated on Wirtinger tangent vectors
`∂_{z^i} = (1/2) ⊗ₜ ∂_{x^i} + (-i/2) ⊗ₜ ∂_{ξ^i}` and
`∂_{\bar{z}^j} = (1/2) ⊗ₜ ∂_{x^j} + (i/2) ⊗ₜ ∂_{ξ^j}`. -/
theorem shimaHolomorphicRicci_eq_bilinExt (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i j : Fin 2)
    (p : shimaTangentOpen V) :
    let R := (shimaTangentMetric V f hdet).leviCivitaConnection.ricciTensor p
    let dz_i : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) p :=
      (1 / 2 : ℂ) ⊗ₜ[ℝ] shimaOpenBasis V p (Fin.castAdd 2 i) +
        (-(1 / 2 : ℂ) * Complex.I) ⊗ₜ[ℝ] shimaOpenBasis V p (Fin.natAdd 2 i)
    let dzbar_j : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) p :=
      (1 / 2 : ℂ) ⊗ₜ[ℝ] shimaOpenBasis V p (Fin.castAdd 2 j) +
        ((1 / 2 : ℂ) * Complex.I) ⊗ₜ[ℝ] shimaOpenBasis V p (Fin.natAdd 2 j)
    shimaHolomorphicRicci V f hdet i j p =
      LinearMap.BilinForm.baseChange ℂ R dz_i dzbar_j := by
  intro R dz_i dzbar_j
  dsimp only [dz_i, dzbar_j]
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
    shimaHolomorphicRicci, Complex.real_smul]
  push_cast
  ring_nf; rw [Complex.I_sq]; ring

/-- **Shima's Kähler Ricci tensor formula**:
`R^T_{i\bar{j}}(p) = -(1/2) b_{ij}(π(p))`. -/
theorem shimaHolomorphicRicci_eq_neg_half_secondKoszulForm (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (i j : Fin 2) (p : shimaTangentOpen V) :
    shimaHolomorphicRicci V f hdet i j p =
      ((-(1 / 2 : ℝ) * secondKoszulForm V f hdet i j (shimaProj V p)) : ℂ) := by
  rw [shimaHolomorphicRicci, ricciTensor_shimaTangentMetric_horiz,
    ricciTensor_shimaTangentMetric_vert, (ricciTensor_shimaTangentMetric_mixed V f hdet p i j).1,
    (ricciTensor_shimaTangentMetric_mixed V f hdet p i j).2]
  simp only [sub_zero, mul_zero, Complex.ofReal_zero, add_zero]
  push_cast; ring

/-- **Monge-Ampère specialization of Shima's Kähler Ricci formula**: when `f` solves the
Monge-Ampère equation `(df)^* α = 0` (`A = B = C = 0`, `D = 1/2`),
`R^T_{i\bar{j}}(p) = -(1/4) ∂_j ∂_i (log |E ∘ df|)(π(p))`. -/
theorem shimaHolomorphicRicci_eq_neg_quarter_fderiv_log_abs_E (V : Opens E2)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff E) f)
    (i j : Fin 2) (p : shimaTangentOpen V) :
    shimaHolomorphicRicci V f hdet i j p =
      ((-(1 / 4 : ℝ) * fderiv ℝ
        (fun z ↦ fderiv ℝ (fun y ↦ Real.log |E (dfSection f y)|) z (e2Basis i))
        (shimaProj V p).1 (e2Basis j)) : ℂ) := by
  rw [shimaHolomorphicRicci_eq_neg_half_secondKoszulForm,
    secondKoszulForm_eq_half_fderiv_log_abs_E V f hdet hMA i j (shimaProj V p)]
  push_cast; ring

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness (`f(x, y) = (x⁴ + y⁴) / 4`) -/

/-- Open positive quadrant `{ (x, y) ∈ E2 | 0 < x ∧ 0 < y }`. -/
def posQuadrantE2 : Opens E2 :=
  ⟨{x : E2 | 0 < coordXBase x ∧ 0 < coordYBase x},
    (isOpen_lt continuous_const coordXBase.continuous).inter
      (isOpen_lt continuous_const coordYBase.continuous)⟩

@[simp]
theorem mem_posQuadrantE2_iff (x : E2) :
    x ∈ posQuadrantE2 ↔ 0 < coordXBase x ∧ 0 < coordYBase x := Iff.rfl

/-- Smooth quartic convex potential `f(x, y) = (x⁴ + y⁴) / 4` on `E2`. -/
def quarticPotential : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯ :=
  ⟨fun x ↦ (coordXBase x ^ 4 + coordYBase x ^ 4) / 4,
    contMDiff_iff_contDiff.mpr <|
      ((coordXBase.contDiff.pow 4).add (coordYBase.contDiff.pow 4)).div_const 4⟩

@[simp]
theorem quarticPotential_apply (x : E2) :
    quarticPotential x = (coordXBase x ^ 4 + coordYBase x ^ 4) / 4 := by rfl

/-- Smooth Monge-Ampère coefficient `E(x, y, p, q) = -(9 / 2) x² y²` on `CotangentE2`. -/
def quarticCoeffE : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ⟨fun z ↦ -(9 / 2 : ℝ) * (coordX z) ^ 2 * (coordY z) ^ 2,
    ((contMDiff_const.mul (contMDiff_coordX.pow 2)).mul (contMDiff_coordY.pow 2))⟩

@[simp]
theorem quarticCoeffE_apply (z : CotangentE2) :
    quarticCoeffE z = -(9 / 2 : ℝ) * (coordXBase z.proj) ^ 2 * (coordYBase z.proj) ^ 2 := by
  simp [quarticCoeffE, coordX_apply, coordY_apply, coordXBase_apply, coordYBase_apply]

private theorem quarticPotential_fderiv_e2 (z : E2) (i : Fin 2) :
    fderiv ℝ (quarticPotential : E2 → ℝ) z (e2Basis i) =
      if i = 0 then coordXBase z ^ 3 else coordYBase z ^ 3 := by
  have hhas : HasFDerivAt (quarticPotential : E2 → ℝ)
      ((1 / 4 : ℝ) • ((4 * coordXBase z ^ 3) • coordXBase + (4 * coordYBase z ^ 3) • coordYBase))
      z := by
    change HasFDerivAt (fun w ↦ (coordXBase w ^ 4 + coordYBase w ^ 4) / 4) _ z
    simp_rw [div_eq_mul_inv, mul_comm _ (4⁻¹ : ℝ)]
    simpa [show (4 : ℕ) - 1 = 3 by rfl] using
      ((coordXBase.hasFDerivAt.pow 4).add (coordYBase.hasFDerivAt.pow 4)).const_mul (4⁻¹ : ℝ)
  rw [hhas.fderiv]
  fin_cases i <;> simp [coordXBase_apply, coordYBase_apply]

private theorem quarticPotential_hessian_eq (z : E2) :
    hessianMatrix2D quarticPotential z =
      Matrix.diagonal ![3 * coordXBase z ^ 2, 3 * coordYBase z ^ 2] := by
  have hf0 : (fun y ↦ fderiv ℝ (quarticPotential : E2 → ℝ) y (e2Basis 0)) =
      fun y ↦ coordXBase y ^ 3 :=
    funext fun y ↦ by simp [quarticPotential_fderiv_e2]
  have hf1 : (fun y ↦ fderiv ℝ (quarticPotential : E2 → ℝ) y (e2Basis 1)) =
      fun y ↦ coordYBase y ^ 3 :=
    funext fun y ↦ by simp [quarticPotential_fderiv_e2]
  have hd0 (y : E2) :
      HasFDerivAt (fun w ↦ coordXBase w ^ 3) ((3 * coordXBase y ^ 2) • coordXBase) y := by
    simpa [show (3 : ℕ) - 1 = 2 by rfl] using coordXBase.hasFDerivAt.pow 3
  have hd1 (y : E2) :
      HasFDerivAt (fun w ↦ coordYBase w ^ 3) ((3 * coordYBase y ^ 2) • coordYBase) y := by
    simpa [show (3 : ℕ) - 1 = 2 by rfl] using coordYBase.hasFDerivAt.pow 3
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [hessianMatrix2D_apply, hf0, (hd0 z).fderiv]; simp [coordXBase_apply]
  · rw [hessianMatrix2D_apply, hf1, (hd1 z).fderiv]; simp [coordXBase_apply, coordYBase_apply]
  · rw [hessianMatrix2D_apply, hf0, (hd0 z).fderiv]; simp [coordXBase_apply, coordYBase_apply]
  · rw [hessianMatrix2D_apply, hf1, (hd1 z).fderiv]; simp [coordYBase_apply]

/-- On `posQuadrantE2`, `hessianMatrix2D quarticPotential` is strictly positive definite (hence
`det > 0`), making `shimaTangentMetric posQuadrantE2 quarticPotential _` Riemannian Kähler. -/
theorem quarticPotential_posDef (x : posQuadrantE2) :
    (hessianMatrix2D quarticPotential x.1).PosDef := by
  rw [quarticPotential_hessian_eq, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact mul_pos (by norm_num) (sq_pos_of_pos x.2.1)
  · exact mul_pos (by norm_num) (sq_pos_of_pos x.2.2)

/-- Joint non-vacuity witness for Shima's tangent-bundle Kähler theorem: on `posQuadrantE2`,
`quarticPotential` solves the Monge-Ampère equation with `quarticCoeffE`, has positive-definite
Hessian (and positive-definite closed symplectic Kähler pair `(ω^T, J)`), and at
`p₀ = ((1, 1), (0, 0))` has nonzero second Koszul form `b_{00}(1, 1) = -1 ≠ 0` and nonzero
holomorphic Ricci tensor `R^T_{0\bar{0}}(p₀) = 1 / 2 ≠ 0`. -/
theorem quarticPotential_shimaKahler_witness :
    let hdet : ∀ x : posQuadrantE2, (hessianMatrix2D quarticPotential x.1).det ≠ 0 :=
      fun x ↦ (quarticPotential_posDef x).det_pos.ne'
    let p₀ : shimaTangentOpen posQuadrantE2 :=
      ⟨(e2Basis 0 + e2Basis 1, 0), by
        simp [mem_shimaTangentOpen_iff, mem_posQuadrantE2_iff, coordXBase_apply, coordYBase_apply]⟩
    SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff quarticCoeffE) quarticPotential ∧
    (∀ x : posQuadrantE2, (hessianMatrix2D quarticPotential x.1).PosDef) ∧
    (∀ p : shimaTangentOpen posQuadrantE2, ∀ v : TangentSpace 𝓘(ℝ, E2 × E2) p, v ≠ 0 →
      0 < shimaTangentMetric posQuadrantE2 quarticPotential hdet p v v) ∧
    (shimaFundamentalForm posQuadrantE2 quarticPotential hdet).IsClosed ∧
    (shimaFundamentalForm posQuadrantE2 quarticPotential hdet).Compatible
      (shimaComplexStructure posQuadrantE2) ∧
    (shimaComplexStructure posQuadrantE2).nijenhuis = 0 ∧
    secondKoszulForm posQuadrantE2 quarticPotential hdet 0 0 (shimaProj posQuadrantE2 p₀) = -1 ∧
    shimaHolomorphicRicci posQuadrantE2 quarticPotential hdet 0 0 p₀ = (1 / 2 : ℂ) ∧
    shimaHolomorphicRicci posQuadrantE2 quarticPotential hdet 0 0 p₀ ≠ 0 := by
  intro hdet p₀
  have hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff quarticCoeffE) quarticPotential := by
    rw [satisfiesMongeAmpereEq_zeroABC_iff]
    intro x
    have hdetx : (hessianMatrix2D quarticPotential x).det =
        9 * coordXBase x ^ 2 * coordYBase x ^ 2 := by
      rw [quarticPotential_hessian_eq, Matrix.det_diagonal]; simp [Fin.prod_univ_two]; ring
    simp [halfCoeff_apply, quarticCoeffE_apply, hdetx]; ring
  have hb00 : secondKoszulForm posQuadrantE2 quarticPotential hdet 0 0
      (shimaProj posQuadrantE2 p₀) = -1 := by
    rw [secondKoszulForm_eq_half_fderiv_log_abs_det]
    let x₀ : E2 := (shimaProj posQuadrantE2 p₀).1
    have hx₀_0 : coordXBase x₀ = 1 := by simp [x₀, p₀, coordXBase_apply]
    have hdet_eq (y : E2) : (hessianMatrix2D quarticPotential y).det =
        9 * coordXBase y ^ 2 * coordYBase y ^ 2 := by
      rw [quarticPotential_hessian_eq, Matrix.det_diagonal]; simp [Fin.prod_univ_two]; ring
    have hev1 : (fun z : E2 ↦ fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D quarticPotential y).det|)
        z (e2Basis 0)) =ᶠ[𝓝 x₀] fun z ↦ 2 * (coordXBase z)⁻¹ := by
      filter_upwards [posQuadrantE2.isOpen.mem_nhds (shimaProj posQuadrantE2 p₀).2] with z hz
      have hz0 : 0 < coordXBase z := hz.1
      have hz1 : 0 < coordYBase z := hz.2
      have hloc : (fun y : E2 ↦ Real.log |(hessianMatrix2D quarticPotential y).det|) =ᶠ[𝓝 z]
          fun y ↦ Real.log 9 + 2 * Real.log (coordXBase y) + 2 * Real.log (coordYBase y) := by
        filter_upwards [posQuadrantE2.isOpen.mem_nhds hz] with y hy
        rw [hdet_eq, abs_of_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hy.1))
          (sq_pos_of_pos hy.2)),
          Real.log_mul (mul_pos (by norm_num) (sq_pos_of_pos hy.1)).ne'
            (sq_pos_of_pos hy.2).ne',
          Real.log_mul (by norm_num) (sq_pos_of_pos hy.1).ne', Real.log_pow, Real.log_pow]
        push_cast; ring
      have hfd_x := (coordXBase.hasFDerivAt.log hz0.ne').const_mul (2 : ℝ)
      have hfd_y := (coordYBase.hasFDerivAt.log hz1.ne').const_mul (2 : ℝ)
      have hsum_eq : (fun y : E2 ↦ Real.log 9 + 2 * Real.log (coordXBase y) +
          2 * Real.log (coordYBase y)) =
          (fun y ↦ Real.log 9 + 2 * Real.log (coordXBase y)) +
            fun y ↦ 2 * Real.log (coordYBase y) := rfl
      rw [hloc.fderiv_eq, hsum_eq, ((hfd_x.const_add (Real.log 9)).add hfd_y).fderiv]
      simp [coordXBase_apply, coordYBase_apply]
    have hinv := (hasFDerivAt_inv (hx₀_0 ▸ one_ne_zero : coordXBase x₀ ≠ 0)).comp x₀
      coordXBase.hasFDerivAt
    rw [hev1.fderiv_eq,
      show (fun z : E2 ↦ 2 * (coordXBase z)⁻¹) =
        fun z ↦ 2 * (((fun t ↦ t⁻¹) ∘ coordXBase) z) from rfl,
      (hinv.const_mul (2 : ℝ)).fderiv]
    simp [hx₀_0, coordXBase_apply]
  have hR00 : shimaHolomorphicRicci posQuadrantE2 quarticPotential hdet 0 0 p₀ = (1 / 2 : ℂ) := by
    rw [shimaHolomorphicRicci_eq_neg_half_secondKoszulForm, hb00]
    norm_num
  refine ⟨hMA, quarticPotential_posDef,
    shimaTangentMetric_pos_of_posDef posQuadrantE2 quarticPotential quarticPotential_posDef hdet,
    shimaFundamentalForm_isClosed posQuadrantE2 quarticPotential hdet,
    shimaFundamentalForm_compatible_of_posDef posQuadrantE2 quarticPotential quarticPotential_posDef
      hdet,
    shimaComplexStructure_nijenhuis_eq_zero posQuadrantE2,
    hb00, hR00, ?_⟩
  rw [hR00]; norm_num

end

end Papers.arxiv_2305_03579
