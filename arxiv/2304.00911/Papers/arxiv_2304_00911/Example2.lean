module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şenay Bulut, Pınar İnselöz,
   "Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection", arXiv:2304.00911,
   https://arxiv.org/abs/2304.00911. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00911/README.md.
-/

public import Papers.arxiv_2304_00911.Solitons
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.BiInvariant
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

/-!
# Section 5.2 (Example 2): 5D Para-Sasaki-Like Solvable Lie Group for `arXiv:2304.00911`

Complete formalization of Section 5.2 (Example 2, `main.tex:560–660`) for arbitrary `p, q : ℝ`:
the 5-dimensional solvable semidirect-product Lie group `Ex2Group p q = ℝ⁴ ⋊_{ex2Op p q} ℝ`, its
canonical left-invariant Riemannian metric, smooth orthonormal left-invariant frame
`{e₀, e₁, e₂, e₃, e₄}`, Lie brackets, almost paracontact metric structure `ex2Structure p q`,
`apapR` property (`halfDim = 2`), Levi-Civita connection via the Koszul formula, para-Sasaki-like
property, Riemannian curvature (`eq40`), Ricci tensor, para-Einstein-like and para-Ricci-like
soliton structures, generalized symmetric metric connection `∇̅`, generalized curvature `R̅`,
generalized Ricci and scalar curvature (`eq60`), generalized Lie derivative `ℒ̅_ξ g` (`eq61`),
and validation of Theorems `\label{thm1}` and `\label{thm2}` (`eq62` and `eq63`).

## Source correspondence

- Section 5.2 (`main.tex`, `L560–660`): Example 2, eqs.
  `\label{eq40}`, and `\label{eq63}`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Real TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2304_00911

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E5" => EuclideanSpace ℝ (Fin 4) × ℝ
local notation "J5" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℝ)

/-! ### 1. Operator `ex2Op`, 5D Lie group `Ex2Group p q`, and left-invariant metric -/

section CarrierAndMetric

/-- Continuous linear derivation `ex2Op p q : ℝ⁴ →L[ℝ] ℝ⁴` encoding `[e₀, eᵢ]` in Example 2. -/
def ex2Op (p q : ℝ) : E4 →L[ℝ] E4 :=
  (LinearMap.mk
    (AddHom.mk
      (fun u : E4 ↦
        WithLp.toLp 2
          ![-p * u 1 - u 2 - q * u 3, p * u 0 + q * u 2 - u 3,
            -u 0 - q * u 1 - p * u 3, q * u 0 - u 1 + p * u 2])
      (fun u v ↦ by ext i; fin_cases i <;> simp <;> ring))
    (fun c u ↦ by ext i; fin_cases i <;> simp <;> ring)).toContinuousLinearMap

/-- Unfolding lemma for `ex2Op`. -/
theorem ex2Op_def (p q : ℝ) :
    ex2Op p q =
      (LinearMap.mk
        (AddHom.mk
          (fun u : E4 ↦
            WithLp.toLp 2
              ![-p * u 1 - u 2 - q * u 3, p * u 0 + q * u 2 - u 3,
                -u 0 - q * u 1 - p * u 3, q * u 0 - u 1 + p * u 2])
          (fun u v ↦ by ext i; fin_cases i <;> simp <;> ring))
        (fun c u ↦ by ext i; fin_cases i <;> simp <;> ring)).toContinuousLinearMap :=
  (rfl)

/-- Pointwise evaluation of `ex2Op p q`. -/
@[simp, grind =] theorem ex2Op_apply (p q : ℝ) (u : E4) :
    ex2Op p q u =
      WithLp.toLp 2
        ![-p * u 1 - u 2 - q * u 3, p * u 0 + q * u 2 - u 3,
          -u 0 - q * u 1 - p * u 3, q * u 0 - u 1 + p * u 2] :=
  (rfl)

/-- Action of `ex2Op p q` on the first horizontal basis vector `e₁`. -/
theorem ex2Op_single_zero (p q : ℝ) :
    ex2Op p q (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      p • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) -
        EuclideanSpace.single (2 : Fin 4) (1 : ℝ) +
        q • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Action of `ex2Op p q` on the second horizontal basis vector `e₂`. -/
theorem ex2Op_single_one (p q : ℝ) :
    ex2Op p q (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) =
      -p • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) -
        q • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) -
        EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Action of `ex2Op p q` on the third horizontal basis vector `e₃`. -/
theorem ex2Op_single_two (p q : ℝ) :
    ex2Op p q (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
      -EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        q • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
        p • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Action of `ex2Op p q` on the fourth horizontal basis vector `e₄`. -/
theorem ex2Op_single_three (p q : ℝ) :
    ex2Op p q (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
      -q • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) -
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ) -
        p • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- The 5-dimensional solvable Lie group `ℝ⁴ ⋊_{ex2Op p q} ℝ` of Section 5.2 (Example 2). -/
def Ex2Group (p q : ℝ) : Type := TauCeti.SemidirectProdR (ex2Op p q)

/-- Inherited topology on `Ex2Group p q`. -/
instance instTopologicalSpaceEx2Group (p q : ℝ) : TopologicalSpace (Ex2Group p q) :=
  inferInstanceAs (TopologicalSpace (TauCeti.SemidirectProdR (ex2Op p q)))

/-- `Ex2Group p q` is Hausdorff. -/
instance instT2SpaceEx2Group (p q : ℝ) : T2Space (Ex2Group p q) :=
  inferInstanceAs (T2Space (TauCeti.SemidirectProdR (ex2Op p q)))

/-- `Ex2Group p q` is contractible. -/
instance instContractibleSpaceEx2Group (p q : ℝ) : ContractibleSpace (Ex2Group p q) :=
  inferInstanceAs (ContractibleSpace (TauCeti.SemidirectProdR (ex2Op p q)))

/-- `Ex2Group p q` is simply connected. -/
instance instSimplyConnectedSpaceEx2Group (p q : ℝ) : SimplyConnectedSpace (Ex2Group p q) :=
  inferInstanceAs (SimplyConnectedSpace (TauCeti.SemidirectProdR (ex2Op p q)))

/-- `Ex2Group p q` is nontrivial. -/
instance instNontrivialEx2Group (p q : ℝ) : Nontrivial (Ex2Group p q) :=
  inferInstanceAs (Nontrivial (TauCeti.SemidirectProdR (ex2Op p q)))

/-- Inherited global coordinate chart on `Ex2Group p q`. -/
instance instChartedSpaceEx2Group (p q : ℝ) : ChartedSpace E5 (Ex2Group p q) :=
  inferInstanceAs (ChartedSpace E5 (TauCeti.SemidirectProdR (ex2Op p q)))

/-- `Ex2Group p q` is a real-analytic (and hence `C^∞`) manifold modelled on `ℝ⁴ × ℝ`. -/
instance instIsManifoldEx2Group (p q : ℝ) : IsManifold J5 ω (Ex2Group p q) :=
  inferInstanceAs (IsManifold J5 ω (TauCeti.SemidirectProdR (ex2Op p q)))

/-- Inherited semidirect-product group structure on `Ex2Group p q`. -/
instance instGroupEx2Group (p q : ℝ) : Group (Ex2Group p q) :=
  inferInstanceAs (Group (TauCeti.SemidirectProdR (ex2Op p q)))

/-- `Ex2Group p q` is a real-analytic Lie group modelled on `ℝ⁴ × ℝ`. -/
instance instLieGroupEx2Group (p q : ℝ) : LieGroup J5 ω (Ex2Group p q) :=
  inferInstanceAs (LieGroup J5 ω (TauCeti.SemidirectProdR (ex2Op p q)))

private theorem omega_add_one_le : (ω : ℕ∞ω) + 1 ≤ ω := by simp

/-- Standard Euclidean inner product bilinear form on `T₁(Ex2Group p q) ≅ ℝ⁴ × ℝ`. -/
def ex2StdInnerForm (p q : ℝ) :
    TangentSpace J5 (1 : Ex2Group p q) →L[ℝ]
      TangentSpace J5 (1 : Ex2Group p q) →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel J5 (1 : Ex2Group p q)
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (TauCeti.SemidirectProdR.blockBilin (innerSL ℝ) 1)

/-- Pointwise evaluation of `ex2StdInnerForm p q`. -/
@[simp] theorem ex2StdInnerForm_apply (p q : ℝ)
    (v w : TangentSpace J5 (1 : Ex2Group p q)) :
    ex2StdInnerForm p q v w =
      inner ℝ (tangentSpaceCastModel J5 (1 : Ex2Group p q) v).1
          (tangentSpaceCastModel J5 (1 : Ex2Group p q) w).1 +
        (tangentSpaceCastModel J5 (1 : Ex2Group p q) v).2 *
          (tangentSpaceCastModel J5 (1 : Ex2Group p q) w).2 := by
  simp only [ex2StdInnerForm, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm,
    TauCeti.SemidirectProdR.blockBilin_apply, one_mul]
  rfl

private theorem ex2StdInnerForm_symm (p q : ℝ)
    (v w : TangentSpace J5 (1 : Ex2Group p q)) :
    ex2StdInnerForm p q v w = ex2StdInnerForm p q w v := by
  simp only [ex2StdInnerForm_apply, real_inner_comm, mul_comm]

private theorem ex2StdInnerForm_pos (p q : ℝ)
    (v : TangentSpace J5 (1 : Ex2Group p q)) (hv : v ≠ 0) :
    0 < ex2StdInnerForm p q v v := by
  rw [ex2StdInnerForm_apply]
  set w := tangentSpaceCastModel J5 (1 : Ex2Group p q) v
  have hw : w ≠ 0 := by simpa [w] using hv
  have hw' : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    contrapose! hw
    exact Prod.ext hw.1 hw.2
  rcases hw' with hw1 | hw2
  · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hw1) (mul_self_nonneg w.2)
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (mul_self_pos.mpr hw2)

/-- Canonical real-analytic left-invariant Riemannian metric on `Ex2Group p q`. -/
def ex2RiemannianMetric (p q : ℝ) :
    ContMDiffRiemannianMetric J5 ω E5 (fun x : Ex2Group p q ↦ TangentSpace J5 x) :=
  TauCeti.leftInvariantMetric omega_add_one_le
    (ex2StdInnerForm p q) (ex2StdInnerForm_symm p q) (ex2StdInnerForm_pos p q)

/-- `Ex2Group p q` carries its canonical left-invariant Riemannian bundle structure. -/
instance instRiemannianBundleEx2Group (p q : ℝ) :
    RiemannianBundle (fun x : Ex2Group p q ↦ TangentSpace J5 x) :=
  ⟨(ex2RiemannianMetric p q).toRiemannianMetric⟩

/-- The canonical left-invariant Riemannian metric on `Ex2Group p q` is real-analytic. -/
instance instIsContMDiffRiemannianBundleEx2Group (p q : ℝ) :
    IsContMDiffRiemannianBundle J5 ω E5 (fun x : Ex2Group p q ↦ TangentSpace J5 x) :=
  Bundle.instIsContMDiffRiemannianBundle (ex2RiemannianMetric p q)

/-- The canonical left-invariant Riemannian metric on `Ex2Group p q` is continuous. -/
instance instIsContinuousRiemannianBundleEx2Group (p q : ℝ) :
    IsContinuousRiemannianBundle E5 (fun x : Ex2Group p q ↦ TangentSpace J5 x) :=
  Bundle.instIsContinuousRiemannianBundle (ex2RiemannianMetric p q).toContinuousRiemannianMetric

/-- Left-invariant vector fields on `Ex2Group p q` have constant inner products. -/
theorem ex2_inner_mulInvariantVectorField (p q : ℝ) (x : Ex2Group p q)
    (a c : TangentSpace J5 (1 : Ex2Group p q)) :
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c :=
  TauCeti.inner_mulInvariantVectorField_leftInvariantMetric omega_add_one_le
    (ex2StdInnerForm p q) (ex2StdInnerForm_symm p q) (ex2StdInnerForm_pos p q) x a c

/-- At the identity, the Riemannian inner product on `Ex2Group p q` is the standard Euclidean
inner product on `ℝ⁴ × ℝ`. -/
@[simp] theorem ex2_inner_one_apply (p q : ℝ)
    (v w : TangentSpace J5 (1 : Ex2Group p q)) :
    inner ℝ v w =
      inner ℝ (tangentSpaceCastModel J5 (1 : Ex2Group p q) v).1
          (tangentSpaceCastModel J5 (1 : Ex2Group p q) w).1 +
        (tangentSpaceCastModel J5 (1 : Ex2Group p q) v).2 *
          (tangentSpaceCastModel J5 (1 : Ex2Group p q) w).2 := by
  change (ex2RiemannianMetric p q).inner 1 v w = _
  rw [ex2RiemannianMetric, TauCeti.leftInvariantMetric_inner_one, ex2StdInnerForm_apply]

end CarrierAndMetric

/-! ### 2. Orthonormal left-invariant frame `ex2E` and Lie brackets -/

section FrameAndBrackets

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private def ex2ReebLie (p q : ℝ) : TangentSpace J5 (1 : Ex2Group p q) :=
  TauCeti.SemidirectProdR.reebLie (ex2Op p q)

private def ex2HorizLie (p q : ℝ) (u : E4) : TangentSpace J5 (1 : Ex2Group p q) :=
  TauCeti.SemidirectProdR.horizLie (ex2Op p q) u

private theorem ex2_cast_reebLie (p q : ℝ) :
    tangentSpaceCastModel J5 (1 : Ex2Group p q) (ex2ReebLie p q) = (0, 1) :=
  TauCeti.SemidirectProdR.tangentSpaceCastModel_reebLie (ex2Op p q)

private theorem ex2_cast_horizLie (p q : ℝ) (u : E4) :
    tangentSpaceCastModel J5 (1 : Ex2Group p q) (ex2HorizLie p q u) = (u, 0) :=
  TauCeti.SemidirectProdR.tangentSpaceCastModel_horizLie (ex2Op p q) u

private theorem ex2HorizLie_add (p q : ℝ) (u v : E4) :
    ex2HorizLie p q (u + v) = ex2HorizLie p q u + ex2HorizLie p q v :=
  TauCeti.SemidirectProdR.horizLie_add (ex2Op p q) u v

private theorem ex2HorizLie_sub (p q : ℝ) (u v : E4) :
    ex2HorizLie p q (u - v) = ex2HorizLie p q u - ex2HorizLie p q v :=
  TauCeti.SemidirectProdR.horizLie_sub (ex2Op p q) u v

private theorem ex2HorizLie_neg (p q : ℝ) (u : E4) :
    ex2HorizLie p q (-u) = -ex2HorizLie p q u :=
  TauCeti.SemidirectProdR.horizLie_neg (ex2Op p q) u

private theorem ex2HorizLie_smul (p q : ℝ) (c : ℝ) (u : E4) :
    ex2HorizLie p q (c • u) = c • ex2HorizLie p q u :=
  TauCeti.SemidirectProdR.horizLie_smul (ex2Op p q) c u

private theorem ex2_bracket_reeb_horiz (p q : ℝ) (u : E4) :
    ⁅ex2ReebLie p q, ex2HorizLie p q u⁆ = ex2HorizLie p q (ex2Op p q u) :=
  TauCeti.SemidirectProdR.bracket_reebLie_horizLie (A := ex2Op p q) u

private theorem ex2_bracket_horiz_horiz (p q : ℝ) (u v : E4) :
    ⁅ex2HorizLie p q u, ex2HorizLie p q v⁆ = 0 :=
  TauCeti.SemidirectProdR.bracket_horizLie_horizLie (A := ex2Op p q) u v

/-- The 5 orthonormal Lie algebra generators of `Ex2Group p q`:
`0 ↦ reebLie`, `1..4 ↦ horizLie (single (i - 1) 1)`. -/
def ex2Lie (p q : ℝ) : Fin 5 → TangentSpace J5 (1 : Ex2Group p q) :=
  Fin.cases (ex2ReebLie p q)
    (fun k ↦ ex2HorizLie p q (EuclideanSpace.single k (1 : ℝ)))

@[simp] theorem ex2Lie_zero (p q : ℝ) :
    ex2Lie p q 0 = TauCeti.SemidirectProdR.reebLie (ex2Op p q) := (rfl)

@[simp] theorem ex2Lie_succ (p q : ℝ) (k : Fin 4) :
    ex2Lie p q k.succ =
      TauCeti.SemidirectProdR.horizLie (ex2Op p q) (EuclideanSpace.single k (1 : ℝ)) :=
  (rfl)

private theorem ex2_cast_lie (p q : ℝ) (i : Fin 5) :
    tangentSpaceCastModel J5 (1 : Ex2Group p q) (ex2Lie p q i) =
      match i.val with
      | 0 => (0, 1)
      | 1 => (EuclideanSpace.single (0 : Fin 4) (1 : ℝ), 0)
      | 2 => (EuclideanSpace.single (1 : Fin 4) (1 : ℝ), 0)
      | 3 => (EuclideanSpace.single (2 : Fin 4) (1 : ℝ), 0)
      | _ => (EuclideanSpace.single (3 : Fin 4) (1 : ℝ), 0) := by
  fin_cases i
  · exact ex2_cast_reebLie p q
  · exact ex2_cast_horizLie p q (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  · exact ex2_cast_horizLie p q (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  · exact ex2_cast_horizLie p q (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
  · exact ex2_cast_horizLie p q (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))

/-- The 5 smooth orthonormal left-invariant basis vector fields `e₀, e₁, e₂, e₃, e₄` on
`Ex2Group p q`. -/
def ex2E (p q : ℝ) (i : Fin 5) (x : Ex2Group p q) : TangentSpace J5 x :=
  mulInvariantVectorField (ex2Lie p q i) x

/-- Unfolding lemma for `ex2E`. -/
theorem ex2E_def (p q : ℝ) (i : Fin 5) (x : Ex2Group p q) :
    ex2E p q i x = mulInvariantVectorField (ex2Lie p q i) x := (rfl)

/-- Every basis vector field `ex2E p q i` is `C^∞` on `Ex2Group p q`. -/
theorem contMDiff_ex2E (p q : ℝ) (i : Fin 5) :
    ContMDiff J5 (J5).tangent ∞ (T% (ex2E p q i)) :=
  contMDiff_mulInvariantVectorField_infty (ex2Lie p q i)

private theorem ex2_inner_lie_eq (p q : ℝ) (i j : Fin 5) :
    inner ℝ (ex2Lie p q i) (ex2Lie p q j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [ex2_inner_one_apply, ex2_cast_lie, EuclideanSpace.inner_single_right,
      EuclideanSpace.single, inner_zero_left, inner_zero_right] <;>
    norm_num

/-- Orthonormality of the left-invariant frame `{e₀, e₁, e₂, e₃, e₄}` at every point. -/
theorem ex2_inner_E (p q : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    inner ℝ (ex2E p q i x) (ex2E p q j x) = if i = j then 1 else 0 := by
  rw [ex2E_def, ex2E_def, ex2_inner_mulInvariantVectorField, ex2_inner_lie_eq]

/-- Orthonormal basis `(e₀, e₁, e₂, e₃, e₄)` of `TangentSpace J5 x` at every `x : Ex2Group p q`. -/
def ex2Basis (p q : ℝ) (x : Ex2Group p q) :
    OrthonormalBasis (Fin 5) ℝ (TangentSpace J5 x) :=
  have hon : Orthonormal ℝ (fun i : Fin 5 ↦ ex2E p q i x) := by
    rw [orthonormal_iff_ite]
    exact ex2_inner_E p q x
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin 5 ↦ ex2E p q i x) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
    symm
    change Module.finrank ℝ E5 = 5
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  OrthonormalBasis.mk hon hsp

/-- Evaluation of `ex2Basis` on index `i`. -/
@[simp] theorem ex2Basis_apply (p q : ℝ) (x : Ex2Group p q) (i : Fin 5) :
    ex2Basis p q x i = ex2E p q i x := by
  simp only [ex2Basis, OrthonormalBasis.coe_mk]

private theorem ex2_tangent_repr (p q : ℝ) (x : Ex2Group p q) (u : TangentSpace J5 x) :
    u = ∑ i : Fin 5, inner ℝ u (ex2E p q i x) • ex2E p q i x := by
  conv_lhs => rw [← (ex2Basis p q x).sum_repr' u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ex2Basis_apply, real_inner_comm]

private theorem ex2_tangent_inner_eq (p q : ℝ) (x : Ex2Group p q)
    (u v : TangentSpace J5 x) :
    inner ℝ u v = ∑ i : Fin 5, inner ℝ u (ex2E p q i x) * inner ℝ v (ex2E p q i x) := by
  have h := (ex2Basis p q x).sum_inner_mul_inner u v
  simpa only [ex2Basis_apply, real_inner_comm] using h.symm

private theorem ex2_eq_of_inner_E (p q : ℝ) (x : Ex2Group p q) (u v : TangentSpace J5 x)
    (h : ∀ k : Fin 5, inner ℝ u (ex2E p q k x) = inner ℝ v (ex2E p q k x)) : u = v := by
  rw [ex2_tangent_repr p q x u, ex2_tangent_repr p q x v]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

private theorem ex2_mulInv_neg (p q : ℝ) (v : TangentSpace J5 (1 : Ex2Group p q))
    (x : Ex2Group p q) :
    mulInvariantVectorField (-v) x = -mulInvariantVectorField v x := by
  have h := congrFun (mulInvariantVectorField_smul (I := J5) (G := Ex2Group p q) (-1 : ℝ) v) x
  simpa using h

private theorem ex2_mulInv_sub (p q : ℝ) (v w : TangentSpace J5 (1 : Ex2Group p q))
    (x : Ex2Group p q) :
    mulInvariantVectorField (v - w) x =
      mulInvariantVectorField v x - mulInvariantVectorField w x := by
  rw [sub_eq_add_neg, mulInvariantVectorField_add, Pi.add_apply, ex2_mulInv_neg, sub_eq_add_neg]

/-- `[e₀, e₁] = p e₂ - e₃ + q e₄` (`main.tex:564`). -/
theorem ex2_bracket_0_1 (p q : ℝ) :
    ⁅ex2Lie p q 0, ex2Lie p q 1⁆ =
      p • ex2Lie p q 2 - ex2Lie p q 3 + q • ex2Lie p q 4 := by
  change ⁅ex2ReebLie p q, ex2HorizLie p q (EuclideanSpace.single 0 1)⁆ =
    p • ex2HorizLie p q (EuclideanSpace.single 1 1) -
      ex2HorizLie p q (EuclideanSpace.single 2 1) +
      q • ex2HorizLie p q (EuclideanSpace.single 3 1)
  rw [ex2_bracket_reeb_horiz, ex2Op_single_zero, ex2HorizLie_add, ex2HorizLie_sub,
    ex2HorizLie_smul, ex2HorizLie_smul]

/-- `[e₀, e₂] = -p e₁ - q e₃ - e₄` (`main.tex:564`). -/
theorem ex2_bracket_0_2 (p q : ℝ) :
    ⁅ex2Lie p q 0, ex2Lie p q 2⁆ =
      (-p) • ex2Lie p q 1 - q • ex2Lie p q 3 - ex2Lie p q 4 := by
  change ⁅ex2ReebLie p q, ex2HorizLie p q (EuclideanSpace.single 1 1)⁆ =
    (-p) • ex2HorizLie p q (EuclideanSpace.single 0 1) -
      q • ex2HorizLie p q (EuclideanSpace.single 2 1) -
      ex2HorizLie p q (EuclideanSpace.single 3 1)
  rw [ex2_bracket_reeb_horiz, ex2Op_single_one, ex2HorizLie_sub, ex2HorizLie_sub,
    ex2HorizLie_smul, ex2HorizLie_smul]

/-- `[e₀, e₃] = -e₁ + q e₂ + p e₄` (`main.tex:569`). -/
theorem ex2_bracket_0_3 (p q : ℝ) :
    ⁅ex2Lie p q 0, ex2Lie p q 3⁆ =
      -ex2Lie p q 1 + q • ex2Lie p q 2 + p • ex2Lie p q 4 := by
  change ⁅ex2ReebLie p q, ex2HorizLie p q (EuclideanSpace.single 2 1)⁆ =
    -ex2HorizLie p q (EuclideanSpace.single 0 1) +
      q • ex2HorizLie p q (EuclideanSpace.single 1 1) +
      p • ex2HorizLie p q (EuclideanSpace.single 3 1)
  rw [ex2_bracket_reeb_horiz, ex2Op_single_two, ex2HorizLie_add, ex2HorizLie_add,
    ex2HorizLie_neg, ex2HorizLie_smul, ex2HorizLie_smul]

/-- `[e₀, e₄] = -q e₁ - e₂ - p e₃` (`main.tex:569`). -/
theorem ex2_bracket_0_4 (p q : ℝ) :
    ⁅ex2Lie p q 0, ex2Lie p q 4⁆ =
      (-q) • ex2Lie p q 1 - ex2Lie p q 2 - p • ex2Lie p q 3 := by
  change ⁅ex2ReebLie p q, ex2HorizLie p q (EuclideanSpace.single 3 1)⁆ =
    (-q) • ex2HorizLie p q (EuclideanSpace.single 0 1) -
      ex2HorizLie p q (EuclideanSpace.single 1 1) -
      p • ex2HorizLie p q (EuclideanSpace.single 2 1)
  rw [ex2_bracket_reeb_horiz, ex2Op_single_three, ex2HorizLie_sub, ex2HorizLie_sub,
    ex2HorizLie_smul, ex2HorizLie_smul]

/-- `[eᵢ, eⱼ] = 0` for all `i, j ∈ {1, 2, 3, 4}`. -/
theorem ex2_bracket_horiz (p q : ℝ) (i j : Fin 4) :
    ⁅ex2Lie p q i.succ, ex2Lie p q j.succ⁆ = 0 :=
  ex2_bracket_horiz_horiz p q _ _

private theorem ex2_mlieBracket_eq (p q : ℝ) (i j : Fin 5) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q i) (ex2E p q j) x =
      mulInvariantVectorField ⁅ex2Lie p q i, ex2Lie p q j⁆ x := by
  have h := congrFun (mulInvariantVector_mlieBracket (I := J5) (G := Ex2Group p q)
    (ex2Lie p q i) (ex2Lie p q j)) x
  exact h.symm

/-- Vector field Lie bracket `[e₀, e₁] = p e₂ - e₃ + q e₄` (`main.tex:564`). -/
theorem ex2_mlieBracket_0_1 (p q : ℝ) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q 0) (ex2E p q 1) x =
      p • ex2E p q 2 x - ex2E p q 3 x + q • ex2E p q 4 x := by
  rw [ex2_mlieBracket_eq, ex2_bracket_0_1, mulInvariantVectorField_add, Pi.add_apply,
    ex2_mulInv_sub, mulInvariantVectorField_smul, mulInvariantVectorField_smul,
    Pi.smul_apply, Pi.smul_apply, ex2E_def, ex2E_def, ex2E_def]

/-- Vector field Lie bracket `[e₀, e₂] = -p e₁ - q e₃ - e₄` (`main.tex:564`). -/
theorem ex2_mlieBracket_0_2 (p q : ℝ) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q 0) (ex2E p q 2) x =
      (-p) • ex2E p q 1 x - q • ex2E p q 3 x - ex2E p q 4 x := by
  rw [ex2_mlieBracket_eq, ex2_bracket_0_2, ex2_mulInv_sub, ex2_mulInv_sub,
    mulInvariantVectorField_smul, mulInvariantVectorField_smul,
    Pi.smul_apply, Pi.smul_apply, ex2E_def, ex2E_def, ex2E_def]

/-- Vector field Lie bracket `[e₀, e₃] = -e₁ + q e₂ + p e₄` (`main.tex:569`). -/
theorem ex2_mlieBracket_0_3 (p q : ℝ) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q 0) (ex2E p q 3) x =
      -ex2E p q 1 x + q • ex2E p q 2 x + p • ex2E p q 4 x := by
  rw [ex2_mlieBracket_eq, ex2_bracket_0_3, mulInvariantVectorField_add, Pi.add_apply,
    mulInvariantVectorField_add, Pi.add_apply, ex2_mulInv_neg,
    mulInvariantVectorField_smul, mulInvariantVectorField_smul,
    Pi.smul_apply, Pi.smul_apply, ex2E_def, ex2E_def, ex2E_def]

/-- Vector field Lie bracket `[e₀, e₄] = -q e₁ - e₂ - p e₃` (`main.tex:569`). -/
theorem ex2_mlieBracket_0_4 (p q : ℝ) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q 0) (ex2E p q 4) x =
      (-q) • ex2E p q 1 x - ex2E p q 2 x - p • ex2E p q 3 x := by
  rw [ex2_mlieBracket_eq, ex2_bracket_0_4, ex2_mulInv_sub, ex2_mulInv_sub,
    mulInvariantVectorField_smul, mulInvariantVectorField_smul,
    Pi.smul_apply, Pi.smul_apply, ex2E_def, ex2E_def, ex2E_def]

/-- Vector field Lie brackets `[eᵢ, eⱼ] = 0` for horizontal basis fields `i, j ∈ {1, 2, 3, 4}`. -/
@[simp] theorem ex2_mlieBracket_horiz (p q : ℝ) (i j : Fin 4) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q i.succ) (ex2E p q j.succ) x = 0 := by
  rw [ex2_mlieBracket_eq, ex2_bracket_horiz, mulInvariantVectorField_zero, Pi.zero_apply]

end FrameAndBrackets

/-! ### 3. Almost paracontact metric structure `ex2Structure` and `IsApapR` -/

section StructureAndApapR

private def ex2Phi (p q : ℝ) (x : Ex2Group p q) :
    TangentSpace J5 x →ₗ[ℝ] TangentSpace J5 x where
  toFun u :=
    inner ℝ u (ex2E p q 1 x) • ex2E p q 3 x +
      inner ℝ u (ex2E p q 2 x) • ex2E p q 4 x +
      inner ℝ u (ex2E p q 3 x) • ex2E p q 1 x +
      inner ℝ u (ex2E p q 4 x) • ex2E p q 2 x
  map_add' u v := by
    simp only [inner_add_left, add_smul]
    abel
  map_smul' c u := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul]

private def ex2Eta (p q : ℝ) (x : Ex2Group p q) : Module.Dual ℝ (TangentSpace J5 x) where
  toFun u := inner ℝ u (ex2E p q 0 x)
  map_add' u v := inner_add_left u v (ex2E p q 0 x)
  map_smul' c u := real_inner_smul_left u (ex2E p q 0 x) c

private theorem ex2Phi_E (p q : ℝ) (x : Ex2Group p q) (i : Fin 5) :
    ex2Phi p q x (ex2E p q i x) =
      match i with
      | 0 => 0
      | 1 => ex2E p q 3 x
      | 2 => ex2E p q 4 x
      | 3 => ex2E p q 1 x
      | 4 => ex2E p q 2 x := by
  fin_cases i <;>
    simp only [ex2Phi, LinearMap.coe_mk, AddHom.coe_mk, ex2_inner_E] <;>
    norm_num

private theorem ex2Eta_E (p q : ℝ) (x : Ex2Group p q) (i : Fin 5) :
    ex2Eta p q x (ex2E p q i x) = if i = 0 then 1 else 0 := by
  simp only [ex2Eta, LinearMap.coe_mk, AddHom.coe_mk, ex2_inner_E]

private theorem ex2_inner_ex2Phi_E (p q : ℝ) (x : Ex2Group p q)
    (u : TangentSpace J5 x) (i : Fin 5) :
    inner ℝ (ex2Phi p q x u) (ex2E p q i x) =
      match i with
      | 0 => 0
      | 1 => inner ℝ u (ex2E p q 3 x)
      | 2 => inner ℝ u (ex2E p q 4 x)
      | 3 => inner ℝ u (ex2E p q 1 x)
      | 4 => inner ℝ u (ex2E p q 2 x) := by
  fin_cases i <;>
    simp only [ex2Phi, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
      real_inner_smul_left, ex2_inner_E] <;>
    norm_num

/-- Almost paracontact metric structure `(φ, ξ, η, g)` on `Ex2Group p q` (`main.tex:573–578`):
`ξ = e₀`, `φ e₁ = e₃`, `φ e₂ = e₄`, `φ e₃ = e₁`, `φ e₄ = e₂`, `φ e₀ = 0`, `η(e₀) = 1`. -/
def ex2Structure (p q : ℝ) : AlmostParacontactMetricStructure J5 (Ex2Group p q) where
  toParacontact x :=
    { φ := ex2Phi p q x
      ξ := ex2E p q 0 x
      η := ex2Eta p q x
      η_ξ := by
        simp only [ex2Eta, LinearMap.coe_mk, AddHom.coe_mk, ex2_inner_E, ↓reduceIte]
      φ_apply_φ u := by
        refine ex2_eq_of_inner_E p q x _ _ fun k ↦ ?_
        fin_cases k <;>
          simp only [ex2_inner_ex2Phi_E, inner_sub_left, real_inner_smul_left,
            ex2_inner_E, ex2Eta, LinearMap.coe_mk, AddHom.coe_mk] <;>
          norm_num }
  contMDiff_ξ := contMDiff_ex2E p q 0
  contMDiff_φ_apply X hX := by
    have hi (k : Fin 5) : ContMDiff J5 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (X x) (ex2E p q k x)) :=
      ContMDiff.inner_bundle (IB := J5) (F := E5)
        (E := fun y : Ex2Group p q ↦ TangentSpace J5 y) hX (contMDiff_ex2E p q k)
    have hs := ((((hi 1).smul_section (contMDiff_ex2E p q 3)).add_section
        ((hi 2).smul_section (contMDiff_ex2E p q 4))).add_section
        ((hi 3).smul_section (contMDiff_ex2E p q 1))).add_section
        ((hi 4).smul_section (contMDiff_ex2E p q 2))
    refine hs.congr fun x ↦ ?_
    rfl
  inner_φ_φ x u v := by
    rw [ex2_tangent_inner_eq p q x (ex2Phi p q x u) (ex2Phi p q x v),
      ex2_tangent_inner_eq p q x u v]
    simp only [Fin.sum_univ_five, ex2_inner_ex2Phi_E, ex2Eta, LinearMap.coe_mk, AddHom.coe_mk]
    ring

@[simp] theorem ex2Structure_ξ (p q : ℝ) (x : Ex2Group p q) :
    (ex2Structure p q).ξ x = ex2E p q 0 x := (rfl)

@[simp] theorem ex2Structure_η_E (p q : ℝ) (x : Ex2Group p q) (i : Fin 5) :
    (ex2Structure p q).η x (ex2E p q i x) = if i = 0 then 1 else 0 :=
  ex2Eta_E p q x i

@[simp] theorem ex2Structure_φ_0 (p q : ℝ) (x : Ex2Group p q) :
    (ex2Structure p q).φ x (ex2E p q 0 x) = 0 :=
  ex2Phi_E p q x 0

@[simp] theorem ex2Structure_φ_1 (p q : ℝ) (x : Ex2Group p q) :
    (ex2Structure p q).φ x (ex2E p q 1 x) = ex2E p q 3 x :=
  ex2Phi_E p q x 1

@[simp] theorem ex2Structure_φ_2 (p q : ℝ) (x : Ex2Group p q) :
    (ex2Structure p q).φ x (ex2E p q 2 x) = ex2E p q 4 x :=
  ex2Phi_E p q x 2

@[simp] theorem ex2Structure_φ_3 (p q : ℝ) (x : Ex2Group p q) :
    (ex2Structure p q).φ x (ex2E p q 3 x) = ex2E p q 1 x :=
  ex2Phi_E p q x 3

@[simp] theorem ex2Structure_φ_4 (p q : ℝ) (x : Ex2Group p q) :
    (ex2Structure p q).φ x (ex2E p q 4 x) = ex2E p q 2 x :=
  ex2Phi_E p q x 4

/-- Half-dimension `halfDim J5 (Ex2Group p q) = 2` (so `dim = 2n + 1 = 5`). -/
@[simp] theorem ex2_halfDim (p q : ℝ) : halfDim J5 (Ex2Group p q) = 2 := by
  rw [halfDim_def, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- `(Ex2Group p q, ex2Structure p q)` is an `apapR` manifold (`tr φ = 0`). -/
theorem ex2_isApapR (p q : ℝ) : IsApapR (ex2Structure p q) := by
  rw [isApapR_iff]
  intro x
  rw [LinearMap.trace_eq_sum_inner _ (ex2Basis p q x), Fin.sum_univ_five]
  simp only [ex2Basis_apply, ex2Structure_φ_0, ex2Structure_φ_1, ex2Structure_φ_2,
    ex2Structure_φ_3, ex2Structure_φ_4, ex2_inner_E]
  norm_num

end StructureAndApapR

/-! ### 4. Levi-Civita connection (`main.tex:581–585`) and para-Sasaki-like property -/

section LeviCivitaAndParaSasakian

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem ex2_inner_leviCivita_E (p q : ℝ) (x : Ex2Group p q) (i j k : Fin 5) :
    inner ℝ (leviCivitaConnection J5 (Ex2Group p q) (ex2E p q j) x (ex2E p q i x))
        (ex2E p q k x) =
      (inner ℝ ⁅ex2Lie p q i, ex2Lie p q j⁆ (ex2Lie p q k) -
        inner ℝ ⁅ex2Lie p q j, ex2Lie p q k⁆ (ex2Lie p q i) +
        inner ℝ ⁅ex2Lie p q k, ex2Lie p q i⁆ (ex2Lie p q j)) / 2 := by
  simp only [ex2E_def]
  exact (isLeviCivitaConnection_leviCivitaConnection
    (I := J5) (M := Ex2Group p q)).inner_apply_mulInvariantVectorField
    (ex2_inner_mulInvariantVectorField p q) (ex2Lie p q i) (ex2Lie p q j) (ex2Lie p q k) x

private def ex2StructConst (p q : ℝ) (i j k : Fin 5) : ℝ :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => p
  | 0, 1, 3 => -1
  | 0, 1, 4 => q
  | 0, 2, 1 => -p
  | 0, 2, 3 => -q
  | 0, 2, 4 => -1
  | 0, 3, 1 => -1
  | 0, 3, 2 => q
  | 0, 3, 4 => p
  | 0, 4, 1 => -q
  | 0, 4, 2 => -1
  | 0, 4, 3 => -p
  | 1, 0, 2 => -p
  | 1, 0, 3 => 1
  | 1, 0, 4 => -q
  | 2, 0, 1 => p
  | 2, 0, 3 => q
  | 2, 0, 4 => 1
  | 3, 0, 1 => 1
  | 3, 0, 2 => -q
  | 3, 0, 4 => -p
  | 4, 0, 1 => q
  | 4, 0, 2 => 1
  | 4, 0, 3 => p
  | _, _, _ => 0

private def ex2LCConst (p q : ℝ) (i j k : Fin 5) : ℝ :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => p
  | 0, 1, 4 => q
  | 1, 0, 3 => 1
  | 0, 2, 1 => -p
  | 0, 2, 3 => -q
  | 2, 0, 4 => 1
  | 0, 3, 2 => q
  | 0, 3, 4 => p
  | 3, 0, 1 => 1
  | 0, 4, 1 => -q
  | 0, 4, 3 => -p
  | 4, 0, 2 => 1
  | 1, 3, 0 => -1
  | 3, 1, 0 => -1
  | 2, 4, 0 => -1
  | 4, 2, 0 => -1
  | _, _, _ => 0

private theorem ex2_inner_bracket_lie (p q : ℝ) (i j k : Fin 5) :
    inner ℝ ⁅ex2Lie p q i, ex2Lie p q j⁆ (ex2Lie p q k) = ex2StructConst p q i j k := by
  have hs : ∀ (a b c : Fin 5),
      inner ℝ ⁅ex2Lie p q a, ex2Lie p q b⁆ (ex2Lie p q c) =
        -inner ℝ ⁅ex2Lie p q b, ex2Lie p q a⁆ (ex2Lie p q c) := fun a b c ↦ by
    rw [← lie_skew (ex2Lie p q a) (ex2Lie p q b), inner_neg_left]
  have h4 : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have h5 : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · rw [lie_self, inner_zero_left]; fin_cases k <;> rfl
    · rcases h4 b with rfl | rfl | rfl | rfl
      · change inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 1⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_1]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_add_left, inner_sub_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
      · change inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 2⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_2]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_sub_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
      · change inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 3⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_3]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_add_left, inner_neg_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
      · change inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 4⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_4]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_sub_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · rw [hs]
      rcases h4 a with rfl | rfl | rfl | rfl
      · change -inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 1⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_1]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_add_left, inner_sub_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
      · change -inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 2⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_2]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_sub_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
      · change -inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 3⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_3]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_add_left, inner_neg_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
      · change -inner ℝ ⁅ex2Lie p q 0, ex2Lie p q 4⁆ (ex2Lie p q k) = _
        rw [ex2_bracket_0_4]
        rcases h5 k with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [ex2StructConst, inner_sub_left, real_inner_smul_left,
            ex2_inner_lie_eq]; norm_num)
    · rw [ex2_bracket_horiz, inner_zero_left]
      fin_cases a <;> fin_cases b <;> rfl

private theorem ex2_koszul_zero_i (p q : ℝ) (j k : Fin 5) :
    (ex2StructConst p q 0 j k - ex2StructConst p q j k 0 +
      ex2StructConst p q k 0 j) / 2 = ex2LCConst p q 0 j k := by
  fin_cases j <;> fin_cases k <;>
    (simp only [ex2StructConst, ex2LCConst, Fin.val_zero]; ring)

private theorem ex2_koszul_zero_j (p q : ℝ) (a : Fin 4) (k : Fin 5) :
    (ex2StructConst p q a.succ 0 k - ex2StructConst p q 0 k a.succ +
      ex2StructConst p q k a.succ 0) / 2 = ex2LCConst p q a.succ 0 k := by
  fin_cases a <;> fin_cases k <;>
    (simp only [Fin.succ_mk, Nat.reduceAdd];
     simp only [ex2StructConst, ex2LCConst, Fin.val_zero]; ring)

private theorem ex2_koszul_zero_k (p q : ℝ) (a b : Fin 4) :
    (ex2StructConst p q a.succ b.succ 0 - ex2StructConst p q b.succ 0 a.succ +
      ex2StructConst p q 0 a.succ b.succ) / 2 = ex2LCConst p q a.succ b.succ 0 := by
  fin_cases a <;> fin_cases b <;>
    (simp only [Fin.succ_mk, Nat.reduceAdd];
     simp only [ex2StructConst, ex2LCConst, Fin.val_zero]; ring)

private theorem ex2_inner_leviCivita_eq_const (p q : ℝ) (x : Ex2Group p q) (i j k : Fin 5) :
    inner ℝ (leviCivitaConnection J5 (Ex2Group p q) (ex2E p q j) x (ex2E p q i x))
        (ex2E p q k x) =
      ex2LCConst p q i j k := by
  rw [ex2_inner_leviCivita_E, ex2_inner_bracket_lie, ex2_inner_bracket_lie,
    ex2_inner_bracket_lie]
  refine Fin.cases (ex2_koszul_zero_i p q j k) (fun a ↦ ?_) i
  refine Fin.cases (ex2_koszul_zero_j p q a k) (fun b ↦ ?_) j
  refine Fin.cases (ex2_koszul_zero_k p q a b) (fun c ↦ ?_) k
  have h1 : ex2StructConst p q a.succ b.succ c.succ = 0 := by fin_cases a <;> fin_cases b <;> rfl
  have h2 : ex2StructConst p q b.succ c.succ a.succ = 0 := by fin_cases b <;> fin_cases c <;> rfl
  have h3 : ex2StructConst p q c.succ a.succ b.succ = 0 := by fin_cases c <;> fin_cases a <;> rfl
  have h4 : ex2LCConst p q a.succ b.succ c.succ = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  rw [h1, h2, h3, h4]
  norm_num

private theorem ex2_leviCivita_eq_sum (p q : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q j) x (ex2E p q i x) =
      ∑ k : Fin 5, ex2LCConst p q i j k • ex2E p q k x := by
  conv_lhs =>
    rw [ex2_tangent_repr p q x
      (leviCivitaConnection J5 (Ex2Group p q) (ex2E p q j) x (ex2E p q i x))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ex2_inner_leviCivita_eq_const]

/-- Complete Levi-Civita connection table on `{e₀, e₁, e₂, e₃, e₄}` (`main.tex:581–585`). -/
theorem ex2_leviCivita_table (p q : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q j) x (ex2E p q i x) =
      match i.val, j.val with
      | 0, 1 => p • ex2E p q 2 x + q • ex2E p q 4 x
      | 1, 0 => ex2E p q 3 x
      | 0, 2 => (-p) • ex2E p q 1 x - q • ex2E p q 3 x
      | 2, 0 => ex2E p q 4 x
      | 0, 3 => q • ex2E p q 2 x + p • ex2E p q 4 x
      | 3, 0 => ex2E p q 1 x
      | 0, 4 => (-q) • ex2E p q 1 x - p • ex2E p q 3 x
      | 4, 0 => ex2E p q 2 x
      | 1, 3 => -ex2E p q 0 x
      | 3, 1 => -ex2E p q 0 x
      | 2, 4 => -ex2E p q 0 x
      | 4, 2 => -ex2E p q 0 x
      | _, _ => 0 := by
  rw [ex2_leviCivita_eq_sum, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp only [ex2LCConst, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl] <;>
    module

/-- `∇_{e₀} e₁ = p e₂ + q e₄` (`main.tex:582`). -/
theorem ex2_leviCivita_0_1 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 1) x (ex2E p q 0 x) =
      p • ex2E p q 2 x + q • ex2E p q 4 x :=
  ex2_leviCivita_table p q x 0 1

/-- `∇_{e₁} e₀ = e₃` (`main.tex:582`). -/
theorem ex2_leviCivita_1_0 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 0) x (ex2E p q 1 x) = ex2E p q 3 x :=
  ex2_leviCivita_table p q x 1 0

/-- `∇_{e₀} e₂ = -p e₁ - q e₃` (`main.tex:582`). -/
theorem ex2_leviCivita_0_2 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 2) x (ex2E p q 0 x) =
      (-p) • ex2E p q 1 x - q • ex2E p q 3 x :=
  ex2_leviCivita_table p q x 0 2

/-- `∇_{e₂} e₀ = e₄` (`main.tex:582`). -/
theorem ex2_leviCivita_2_0 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 0) x (ex2E p q 2 x) = ex2E p q 4 x :=
  ex2_leviCivita_table p q x 2 0

/-- `∇_{e₀} e₃ = q e₂ + p e₄` (`main.tex:583`). -/
theorem ex2_leviCivita_0_3 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 3) x (ex2E p q 0 x) =
      q • ex2E p q 2 x + p • ex2E p q 4 x :=
  ex2_leviCivita_table p q x 0 3

/-- `∇_{e₃} e₀ = e₁` (`main.tex:583`). -/
theorem ex2_leviCivita_3_0 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 0) x (ex2E p q 3 x) = ex2E p q 1 x :=
  ex2_leviCivita_table p q x 3 0

/-- `∇_{e₀} e₄ = -q e₁ - p e₃` (`main.tex:583`). -/
theorem ex2_leviCivita_0_4 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 4) x (ex2E p q 0 x) =
      (-q) • ex2E p q 1 x - p • ex2E p q 3 x :=
  ex2_leviCivita_table p q x 0 4

/-- `∇_{e₄} e₀ = e₂` (`main.tex:583`). -/
theorem ex2_leviCivita_4_0 (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 0) x (ex2E p q 4 x) = ex2E p q 2 x :=
  ex2_leviCivita_table p q x 4 0

/-- `∇_{e₁} e₃ = ∇_{e₂} e₄ = ∇_{e₃} e₁ = ∇_{e₄} e₂ = -e₀` (`main.tex:584`). -/
theorem ex2_leviCivita_mixed (p q : ℝ) (x : Ex2Group p q) :
    leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 3) x (ex2E p q 1 x) = -ex2E p q 0 x ∧
      leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 4) x (ex2E p q 2 x) = -ex2E p q 0 x ∧
      leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 1) x (ex2E p q 3 x) = -ex2E p q 0 x ∧
      leviCivitaConnection J5 (Ex2Group p q) (ex2E p q 2) x (ex2E p q 4 x) = -ex2E p q 0 x :=
  ⟨ex2_leviCivita_table p q x 1 3, ex2_leviCivita_table p q x 2 4,
    ex2_leviCivita_table p q x 3 1, ex2_leviCivita_table p q x 4 2⟩

private theorem ex2_covDerivPhi_basis (p q : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    (ex2Structure p q).covDerivPhi (ex2E p q i) (ex2E p q j) x =
      -(inner ℝ (ex2E p q i x) (ex2E p q j x) • (ex2Structure p q).ξ x) -
        (ex2Structure p q).η x (ex2E p q j x) • ex2E p q i x +
        (2 * (ex2Structure p q).η x (ex2E p q i x) *
          (ex2Structure p q).η x (ex2E p q j x)) • (ex2Structure p q).ξ x := by
  rw [AlmostParacontactMetricStructure.covDerivPhi_def]
  have h5 : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide
  rcases h5 j with rfl | rfl | rfl | rfl | rfl
  · have hφ0 : (fun y ↦ (ex2Structure p q).φ y (ex2E p q 0 y)) = 0 :=
      funext fun y ↦ ex2Structure_φ_0 p q y
    rw [hφ0, (leviCivitaConnection J5 (Ex2Group p q)).isCovariantDerivativeOnUniv.zero, zero_apply]
    fin_cases i <;>
      simp only [ex2_leviCivita_table, map_zero, ex2Structure_ξ, ex2Structure_η_E, ex2_inner_E] <;>
      norm_num
    module
  · have hφ1 : (fun y ↦ (ex2Structure p q).φ y (ex2E p q 1 y)) = ex2E p q 3 :=
      funext fun y ↦ ex2Structure_φ_1 p q y
    rw [hφ1]
    fin_cases i <;>
      simp only [ex2_leviCivita_table, map_zero, ex2Structure_ξ, ex2Structure_η_E, ex2_inner_E] <;>
      norm_num
    module
  · have hφ2 : (fun y ↦ (ex2Structure p q).φ y (ex2E p q 2 y)) = ex2E p q 4 :=
      funext fun y ↦ ex2Structure_φ_2 p q y
    rw [hφ2]
    fin_cases i <;>
      simp only [ex2_leviCivita_table, map_zero, ex2Structure_ξ, ex2Structure_η_E, ex2_inner_E] <;>
      norm_num
    module
  · have hφ3 : (fun y ↦ (ex2Structure p q).φ y (ex2E p q 3 y)) = ex2E p q 1 :=
      funext fun y ↦ ex2Structure_φ_3 p q y
    rw [hφ3]
    fin_cases i <;>
      simp only [ex2_leviCivita_table, map_zero, ex2Structure_ξ, ex2Structure_η_E, ex2_inner_E] <;>
      norm_num
    module
  · have hφ4 : (fun y ↦ (ex2Structure p q).φ y (ex2E p q 4 y)) = ex2E p q 2 :=
      funext fun y ↦ ex2Structure_φ_4 p q y
    rw [hφ4]
    fin_cases i <;>
      simp only [ex2_leviCivita_table, map_zero, ex2Structure_ξ, ex2Structure_η_E, ex2_inner_E] <;>
      norm_num
    module

private theorem ex2_covDerivPhi_left_basis (p q : ℝ)
    (X : Π x : Ex2Group p q, TangentSpace J5 x) (x : Ex2Group p q) (j : Fin 5) :
    (ex2Structure p q).covDerivPhi X (ex2E p q j) x =
      -(inner ℝ (X x) (ex2E p q j x) • (ex2Structure p q).ξ x) -
        (ex2Structure p q).η x (ex2E p q j x) • X x +
        (2 * (ex2Structure p q).η x (X x) *
          (ex2Structure p q).η x (ex2E p q j x)) • (ex2Structure p q).ξ x := by
  have hlin : (ex2Structure p q).covDerivPhi X (ex2E p q j) x =
      ∑ i : Fin 5, inner ℝ (X x) (ex2E p q i x) •
        (ex2Structure p q).covDerivPhi (ex2E p q i) (ex2E p q j) x := by
    rw [AlmostParacontactMetricStructure.covDerivPhi_def]
    conv_lhs =>
      arg 1; arg 2
      rw [ex2_tangent_repr p q x (X x)]
    conv_lhs =>
      arg 2; arg 2; arg 2
      rw [ex2_tangent_repr p q x (X x)]
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub,
      AlmostParacontactMetricStructure.covDerivPhi_def]
  rw [hlin]
  simp_rw [ex2_covDerivPhi_basis]
  conv_rhs => rw [ex2_tangent_repr p q x (X x)]
  simp only [Fin.sum_univ_five, inner_add_left, real_inner_smul_left, map_add, map_smul,
    smul_eq_mul]
  module

/-- **Section 5.2 (`main.tex:587`)**: `(Ex2Group p q, ex2Structure p q)` is a para-Sasaki-like
manifold for all `p, q : ℝ`. -/
theorem ex2_isParaSasakian (p q : ℝ) : (ex2Structure p q).IsParaSasakian := by
  rw [AlmostParacontactMetricStructure.isParaSasakian_iff]
  intro X Y _ hY x
  let f : Fin 5 → Ex2Group p q → ℝ := fun j y ↦ inner ℝ (Y y) (ex2E p q j y)
  have hf (j : Fin 5) : ContMDiff J5 𝓘(ℝ) ∞ (f j) :=
    ContMDiff.inner_bundle (IB := J5) (F := E5)
      (E := fun y : Ex2Group p q ↦ TangentSpace J5 y) hY (contMDiff_ex2E p q j)
  have hY_eq : Y = (f 0 • ex2E p q 0) + (f 1 • ex2E p q 1) + (f 2 • ex2E p q 2) +
      (f 3 • ex2E p q 3) + (f 4 • ex2E p q 4) := by
    funext y
    conv_lhs => rw [ex2_tangent_repr p q y (Y y)]
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply', f]
  have hs (j : Fin 5) : ContMDiff J5 (J5).tangent ∞ (T% (f j • ex2E p q j)) :=
    (hf j).smul_section (contMDiff_ex2E p q j)
  have hcd : (ex2Structure p q).covDerivPhi X Y x =
      ∑ j : Fin 5, f j x • (ex2Structure p q).covDerivPhi X (ex2E p q j) x := by
    rw [hY_eq,
      (ex2Structure p q).covDerivPhi_add_right X
        ((((hs 0).add_section (hs 1)).add_section (hs 2)).add_section (hs 3)) (hs 4) x,
      (ex2Structure p q).covDerivPhi_add_right X
        (((hs 0).add_section (hs 1)).add_section (hs 2)) (hs 3) x,
      (ex2Structure p q).covDerivPhi_add_right X ((hs 0).add_section (hs 1)) (hs 2) x,
      (ex2Structure p q).covDerivPhi_add_right X (hs 0) (hs 1) x,
      (ex2Structure p q).covDerivPhi_smul_right X (hf 0) (contMDiff_ex2E p q 0) x,
      (ex2Structure p q).covDerivPhi_smul_right X (hf 1) (contMDiff_ex2E p q 1) x,
      (ex2Structure p q).covDerivPhi_smul_right X (hf 2) (contMDiff_ex2E p q 2) x,
      (ex2Structure p q).covDerivPhi_smul_right X (hf 3) (contMDiff_ex2E p q 3) x,
      (ex2Structure p q).covDerivPhi_smul_right X (hf 4) (contMDiff_ex2E p q 4) x,
      Fin.sum_univ_five]
  rw [hcd]
  simp_rw [ex2_covDerivPhi_left_basis]
  conv_rhs => rw [ex2_tangent_repr p q x (Y x)]
  simp only [Fin.sum_univ_five, inner_add_right, real_inner_smul_right, map_add, map_smul,
    smul_eq_mul, f]
  module

end LeviCivitaAndParaSasakian

/-! ### 5. Levi-Civita curvature (`eq40`), Ricci tensor, `ℒ_ξ g`, and solitons -/

section LeviCivitaCurvatureAndSolitons

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem ex2_leviCivita_const_smul (p q c : ℝ) (m : Fin 5) (x : Ex2Group p q)
    (u : TangentSpace J5 x) :
    leviCivitaConnection J5 (Ex2Group p q) (c • ex2E p q m) x u =
      c • leviCivitaConnection J5 (Ex2Group p q) (ex2E p q m) x u := by
  have h := (leviCivitaConnection J5 (Ex2Group p q)).isCovariantDerivativeOnUniv.smul_const
    (x := x) c ((contMDiff_ex2E p q m).mdifferentiableAt (x := x) (by simp))
  exact congrArg (fun L : TangentSpace J5 x →L[ℝ] TangentSpace J5 x ↦ L u) h

private theorem ex2_leviCivita_const_comb (p q : ℝ) (c : Fin 5 → ℝ) (x : Ex2Group p q)
    (u : TangentSpace J5 x) :
    leviCivitaConnection J5 (Ex2Group p q)
        (fun y ↦ ∑ m : Fin 5, c m • ex2E p q m y) x u =
      ∑ m : Fin 5, c m • leviCivitaConnection J5 (Ex2Group p q) (ex2E p q m) x u := by
  have hcm (m : Fin 5) : ContMDiff J5 (J5).tangent ∞ (T% (c m • ex2E p q m)) :=
    (contMDiff_const (I := J5) (I' := 𝓘(ℝ)) (c := c m)).smul_section (contMDiff_ex2E p q m)
  have hcs1 : ContMDiff J5 (J5).tangent ∞
      (T% ((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1))) := (hcm 0).add_section (hcm 1)
  have hcs2 : ContMDiff J5 (J5).tangent ∞
      (T% (((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1)) + (c 2 • ex2E p q 2))) :=
    hcs1.add_section (hcm 2)
  have hcs3 : ContMDiff J5 (J5).tangent ∞
      (T% ((((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1)) + (c 2 • ex2E p q 2)) +
        (c 3 • ex2E p q 3))) := hcs2.add_section (hcm 3)
  have hm (m : Fin 5) : MDifferentiableAt J5 (J5).tangent (T% (c m • ex2E p q m)) x :=
    (hcm m).mdifferentiableAt (by simp)
  have hs1 : MDifferentiableAt J5 (J5).tangent
      (T% ((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1))) x := hcs1.mdifferentiableAt (by simp)
  have hs2 : MDifferentiableAt J5 (J5).tangent
      (T% (((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1)) + (c 2 • ex2E p q 2))) x :=
    hcs2.mdifferentiableAt (by simp)
  have hs3 : MDifferentiableAt J5 (J5).tangent
      (T% ((((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1)) + (c 2 • ex2E p q 2)) +
        (c 3 • ex2E p q 3))) x := hcs3.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ ∑ m : Fin 5, c m • ex2E p q m y) =
      ((((c 0 • ex2E p q 0) + (c 1 • ex2E p q 1)) +
        (c 2 • ex2E p q 2)) + (c 3 • ex2E p q 3)) + (c 4 • ex2E p q 4) := by
    funext y
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply]
  have hcov := (leviCivitaConnection J5 (Ex2Group p q)).isCovariantDerivativeOnUniv
  rw [hfun, hcov.add hs3 (hm 4), add_apply,
    hcov.add hs2 (hm 3), add_apply,
    hcov.add hs1 (hm 2), add_apply,
    hcov.add (hm 0) (hm 1), add_apply,
    ex2_leviCivita_const_smul, ex2_leviCivita_const_smul, ex2_leviCivita_const_smul,
    ex2_leviCivita_const_smul, ex2_leviCivita_const_smul, Fin.sum_univ_five]

private theorem ex2_mlieBracket_eq_sum (p q : ℝ) (i j : Fin 5) (x : Ex2Group p q) :
    VectorField.mlieBracket J5 (ex2E p q i) (ex2E p q j) x =
      ∑ m : Fin 5, ex2StructConst p q i j m • ex2E p q m x := by
  conv_lhs =>
    rw [ex2_tangent_repr p q x (VectorField.mlieBracket J5 (ex2E p q i) (ex2E p q j) x)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ex2_mlieBracket_eq, ex2E_def, ex2_inner_mulInvariantVectorField, ex2_inner_bracket_lie]

private theorem ex2_inner_curvature_E (p q : ℝ) (x : Ex2Group p q) (i j k l : Fin 5) :
    inner ℝ ((leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x
        (ex2E p q i x) (ex2E p q j x) (ex2E p q k x)) (ex2E p q l x) =
      ∑ m : Fin 5, ex2LCConst p q j k m * ex2LCConst p q i m l -
      ∑ m : Fin 5, ex2LCConst p q i k m * ex2LCConst p q j m l -
      ∑ m : Fin 5, ex2StructConst p q i j m * ex2LCConst p q m k l := by
  rw [(leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor_apply x (contMDiff_ex2E p q i)
    (contMDiff_ex2E p q j) (contMDiff_ex2E p q k), CovariantDerivative.curvatureOperator_apply]
  have hj : (fun y ↦ leviCivitaConnection J5 (Ex2Group p q) (ex2E p q k) y (ex2E p q j y)) =
      fun y ↦ ∑ m : Fin 5, ex2LCConst p q j k m • ex2E p q m y :=
    funext fun y ↦ ex2_leviCivita_eq_sum p q y j k
  have hi : (fun y ↦ leviCivitaConnection J5 (Ex2Group p q) (ex2E p q k) y (ex2E p q i y)) =
      fun y ↦ ∑ m : Fin 5, ex2LCConst p q i k m • ex2E p q m y :=
    funext fun y ↦ ex2_leviCivita_eq_sum p q y i k
  rw [hj, hi, ex2_leviCivita_const_comb, ex2_leviCivita_const_comb, ex2_mlieBracket_eq_sum,
    map_sum]
  simp only [map_smul, inner_sub_left, sum_inner, real_inner_smul_left,
    ex2_inner_leviCivita_eq_const]

private theorem ex2Structure_φ_E (p q : ℝ) (x : Ex2Group p q) (i : Fin 5) :
    (ex2Structure p q).φ x (ex2E p q i x) =
      match i.val with
      | 1 => ex2E p q 3 x
      | 2 => ex2E p q 4 x
      | 3 => ex2E p q 1 x
      | 4 => ex2E p q 2 x
      | _ => 0 := by
  fin_cases i
  · exact ex2Structure_φ_0 p q x
  · exact ex2Structure_φ_1 p q x
  · exact ex2Structure_φ_2 p q x
  · exact ex2Structure_φ_3 p q x
  · exact ex2Structure_φ_4 p q x

private theorem ex2LCConst_horiz_zero (p q : ℝ) (x : Ex2Group p q) (a b : Fin 4) :
    ex2LCConst p q a.succ b.succ 0 =
      -inner ℝ (ex2E p q a.succ x) ((ex2Structure p q).φ x (ex2E p q b.succ x)) := by
  fin_cases a <;> fin_cases b <;>
    (simp only [ex2LCConst, ex2Structure_φ_E, Fin.val_succ, Fin.val_zero];
     simp only [ex2_inner_E]; norm_num)

private theorem ex2LCConst_horiz_succ (p q : ℝ) (a b m : Fin 4) :
    ex2LCConst p q a.succ b.succ m.succ = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases m <;> rfl

private theorem ex2LCConst_horiz_left_zero (p q : ℝ) (x : Ex2Group p q) (a : Fin 4) (l : Fin 5) :
    ex2LCConst p q a.succ 0 l =
      inner ℝ ((ex2Structure p q).φ x (ex2E p q a.succ x)) (ex2E p q l x) := by
  fin_cases a <;> fin_cases l <;>
    (simp only [ex2LCConst, ex2Structure_φ_E, Fin.val_succ, Fin.val_zero];
     simp only [ex2_inner_E]; norm_num)

private theorem ex2StructConst_horiz (p q : ℝ) (a b : Fin 4) (m : Fin 5) :
    ex2StructConst p q a.succ b.succ m = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases m <;> rfl

private theorem ex2_curvatureTensor_basis (p q : ℝ) (x : Ex2Group p q) (i j k : Fin 5) :
    (leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x
        (ex2E p q i x) (ex2E p q j x) (ex2E p q k x) =
      ((ex2Structure p q).η x (ex2E p q i x) * (ex2Structure p q).η x (ex2E p q k x)) •
          ex2E p q j x -
        ((ex2Structure p q).η x (ex2E p q j x) * (ex2Structure p q).η x (ex2E p q k x)) •
          ex2E p q i x +
        (inner ℝ (ex2E p q i x) (ex2E p q k x) * (ex2Structure p q).η x (ex2E p q j x) -
          inner ℝ (ex2E p q j x) (ex2E p q k x) * (ex2Structure p q).η x (ex2E p q i x)) •
          (ex2Structure p q).ξ x +
        inner ℝ (ex2E p q i x) ((ex2Structure p q).φ x (ex2E p q k x)) •
          (ex2Structure p q).φ x (ex2E p q j x) -
        inner ℝ (ex2E p q j x) ((ex2Structure p q).φ x (ex2E p q k x)) •
          (ex2Structure p q).φ x (ex2E p q i x) := by
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · rw [← ex2Structure_ξ p q x, (ex2_isParaSasakian p q).curvatureTensor_ξ_left]
    simp only [ex2Structure_ξ, ex2Structure_η_E, ex2Structure_φ_0, ↓reduceIte,
      smul_zero, sub_zero]
    rw [(ex2Structure p q).inner_φ_right, ex2Structure_φ_0, inner_zero_left]
    simp only [zero_smul, add_zero, ex2_inner_E, eq_comm (a := (0 : Fin 5))]
    module
  · refine Fin.cases ?_ (fun b ↦ ?_) j
    · rw [← ex2Structure_ξ p q x, (ex2_isParaSasakian p q).curvatureTensor_ξ_mid]
      simp only [ex2Structure_ξ, ex2Structure_η_E, ex2Structure_φ_0, ↓reduceIte,
        Fin.succ_ne_zero, smul_zero, add_zero]
      rw [(ex2Structure p q).inner_φ_right, ex2Structure_φ_0, inner_zero_left]
      simp only [zero_smul, sub_zero]
      module
    · refine Fin.cases ?_ (fun c ↦ ?_) k
      · rw [← ex2Structure_ξ p q x, (ex2_isParaSasakian p q).curvatureTensor_ξ_right]
        simp only [ex2Structure_η_E, (ex2Structure p q).φ_ξ, Fin.succ_ne_zero, ↓reduceIte,
          inner_zero_right, zero_smul, sub_zero, add_zero, mul_zero, zero_mul]
      · refine ex2_eq_of_inner_E p q x _ _ fun l ↦ ?_
        rw [ex2_inner_curvature_E,
          Fin.sum_univ_succ
            (f := fun m ↦ ex2LCConst p q b.succ c.succ m * ex2LCConst p q a.succ m l),
          Fin.sum_univ_succ
            (f := fun m ↦ ex2LCConst p q a.succ c.succ m * ex2LCConst p q b.succ m l)]
        simp only [ex2LCConst_horiz_succ, zero_mul, Finset.sum_const_zero, add_zero,
          ex2StructConst_horiz, sub_zero, ex2LCConst_horiz_zero p q x,
          ex2LCConst_horiz_left_zero p q x]
        simp only [ex2Structure_η_E, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_smul,
          sub_zero, zero_add, inner_sub_left, real_inner_smul_left]
        ring

/-- Closed formula for the Levi-Civita curvature tensor `R(u, v) w` on `Ex2Group p q` for all
`p, q : ℝ`. -/
theorem ex2_curvatureTensor_eq (p q : ℝ) (x : Ex2Group p q)
    (u v w : TangentSpace J5 x) :
    (leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x u v w =
      ((ex2Structure p q).η x u * (ex2Structure p q).η x w) • v -
        ((ex2Structure p q).η x v * (ex2Structure p q).η x w) • u +
        (inner ℝ u w * (ex2Structure p q).η x v -
          inner ℝ v w * (ex2Structure p q).η x u) • (ex2Structure p q).ξ x +
        inner ℝ u ((ex2Structure p q).φ x w) • (ex2Structure p q).φ x v -
        inner ℝ v ((ex2Structure p q).φ x w) • (ex2Structure p q).φ x u := by
  have h1 : ∀ (j k : Fin 5),
      (leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x u (ex2E p q j x) (ex2E p q k x) =
        ((ex2Structure p q).η x u * (ex2Structure p q).η x (ex2E p q k x)) • ex2E p q j x -
          ((ex2Structure p q).η x (ex2E p q j x) * (ex2Structure p q).η x (ex2E p q k x)) • u +
          (inner ℝ u (ex2E p q k x) * (ex2Structure p q).η x (ex2E p q j x) -
            inner ℝ (ex2E p q j x) (ex2E p q k x) * (ex2Structure p q).η x u) •
            (ex2Structure p q).ξ x +
          inner ℝ u ((ex2Structure p q).φ x (ex2E p q k x)) •
            (ex2Structure p q).φ x (ex2E p q j x) -
          inner ℝ (ex2E p q j x) ((ex2Structure p q).φ x (ex2E p q k x)) •
            (ex2Structure p q).φ x u := by
    intro j k
    conv_lhs => rw [ex2_tangent_repr p q x u, Fin.sum_univ_five]
    conv_rhs => rw [ex2_tangent_repr p q x u, Fin.sum_univ_five]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      ex2_curvatureTensor_basis, inner_add_left, real_inner_smul_left, smul_eq_mul]
    module
  have h2 : ∀ (k : Fin 5),
      (leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x u v (ex2E p q k x) =
        ((ex2Structure p q).η x u * (ex2Structure p q).η x (ex2E p q k x)) • v -
          ((ex2Structure p q).η x v * (ex2Structure p q).η x (ex2E p q k x)) • u +
          (inner ℝ u (ex2E p q k x) * (ex2Structure p q).η x v -
            inner ℝ v (ex2E p q k x) * (ex2Structure p q).η x u) • (ex2Structure p q).ξ x +
          inner ℝ u ((ex2Structure p q).φ x (ex2E p q k x)) • (ex2Structure p q).φ x v -
          inner ℝ v ((ex2Structure p q).φ x (ex2E p q k x)) • (ex2Structure p q).φ x u := by
    intro k
    conv_lhs => rw [ex2_tangent_repr p q x v, Fin.sum_univ_five]
    conv_rhs => rw [ex2_tangent_repr p q x v, Fin.sum_univ_five]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      h1, inner_add_left, real_inner_smul_left, smul_eq_mul]
    module
  conv_lhs => rw [ex2_tangent_repr p q x w, Fin.sum_univ_five]
  conv_rhs => rw [ex2_tangent_repr p q x w, Fin.sum_univ_five]
  simp only [map_add, map_smul, h2, inner_add_right, real_inner_smul_right, smul_eq_mul]
  module

/-- **Section 5.2, eq. `\label{eq40}` (`main.tex:590–591`)**: non-zero Levi-Civita curvature
components `R_{0110} = R_{0220} = R_{0330} = R_{0440} = -1` and
`R_{1234} = R_{1432} = R_{1331} = R_{2442} = 1`. -/
theorem ex2_curvature_eq40 (p q : ℝ) (x : Ex2Group p q) :
    let R := fun i j k l : Fin 5 ↦
      inner ℝ ((leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x
        (ex2E p q i x) (ex2E p q j x) (ex2E p q k x)) (ex2E p q l x)
    R 0 1 1 0 = -1 ∧ R 0 2 2 0 = -1 ∧ R 0 3 3 0 = -1 ∧ R 0 4 4 0 = -1 ∧
      R 1 2 3 4 = 1 ∧ R 1 4 3 2 = 1 ∧ R 1 3 3 1 = 1 ∧ R 2 4 4 2 = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [ex2_curvatureTensor_eq, ex2Structure_ξ, ex2Structure_η_E,
      ex2Structure_φ_0, ex2Structure_φ_1, ex2Structure_φ_2, ex2Structure_φ_3, ex2Structure_φ_4,
      inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left, ex2_inner_E];
     norm_num)

/-- **Section 5.2 (`main.tex:587`)**: the Levi-Civita Ricci tensor of `Ex2Group p q` is
`Ric(u, v) = -4 η(u) η(v)`. -/
theorem ex2_ricciTensor_eq (p q : ℝ) (x : Ex2Group p q) (u v : TangentSpace J5 x) :
    (leviCivitaConnection J5 (Ex2Group p q)).ricciTensor x u v =
      -4 * ((ex2Structure p q).η x u * (ex2Structure p q).η x v) := by
  have h0u : inner ℝ (ex2E p q 0 x) u = (ex2Structure p q).η x u := by
    rw [real_inner_comm]; exact (ex2Structure p q).inner_ξ_right x u
  have h0v : inner ℝ (ex2E p q 0 x) v = (ex2Structure p q).η x v := by
    rw [real_inner_comm]; exact (ex2Structure p q).inner_ξ_right x v
  have h5 : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide
  have hterm (i : Fin 5) :
      inner ℝ (ex2E p q i x)
          ((leviCivitaConnection J5 (Ex2Group p q)).curvatureTensor x (ex2E p q i x) u v) =
        if i = 0 then (ex2Structure p q).η x u * (ex2Structure p q).η x v - inner ℝ u v
        else -((ex2Structure p q).η x u * (ex2Structure p q).η x v) +
          inner ℝ (ex2E p q i x) ((ex2Structure p q).φ x v) *
            inner ℝ (ex2E p q i x) ((ex2Structure p q).φ x u) := by
    rw [ex2_curvatureTensor_eq]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      ex2Structure_ξ, ex2Structure_η_E, ex2_inner_E]
    rcases h5 i with rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, h0u, h0v, ex2Structure_φ_0, inner_zero_right]
      rw [(ex2Structure p q).inner_φ_right, ex2Structure_φ_0, inner_zero_left]
      ring
    · simp only [Fin.reduceEq, ↓reduceIte, (ex2Structure p q).inner_φ_right,
        ex2Structure_φ_1, ex2_inner_E]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, (ex2Structure p q).inner_φ_right,
        ex2Structure_φ_2, ex2_inner_E]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, (ex2Structure p q).inner_φ_right,
        ex2Structure_φ_3, ex2_inner_E]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, (ex2Structure p q).inner_φ_right,
        ex2Structure_φ_4, ex2_inner_E]; ring
  have hφ0 (w : TangentSpace J5 x) :
      inner ℝ (ex2E p q 0 x) ((ex2Structure p q).φ x w) = 0 := by
    rw [(ex2Structure p q).inner_φ_right, ex2Structure_φ_0, inner_zero_left]
  have hφinner := ex2_tangent_inner_eq p q x ((ex2Structure p q).φ x v) ((ex2Structure p q).φ x u)
  rw [(ex2Structure p q).inner_φ_φ', real_inner_comm u v, Fin.sum_univ_five] at hφinner
  simp only [real_inner_comm _ ((ex2Structure p q).φ x v),
    real_inner_comm _ ((ex2Structure p q).φ x u), hφ0] at hφinner
  rw [(leviCivitaConnection J5 (Ex2Group p q)).ricciTensor_eq_sum_inner x (ex2Basis p q x) u v]
  simp_rw [ex2Basis_apply, hterm]
  rw [Fin.sum_univ_five]
  simp only [Fin.reduceEq, ↓reduceIte]
  linear_combination -hφinner

/-- **Section 5.2 (`main.tex:587`)**: the only non-zero component of `Ric` in the orthonormal frame
`{e₀, …, e₄}` is `Ric_{00} = -4`. -/
theorem ex2_ricciTensor_E (p q : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    (leviCivitaConnection J5 (Ex2Group p q)).ricciTensor x (ex2E p q i x) (ex2E p q j x) =
      if i = 0 ∧ j = 0 then -4 else 0 := by
  rw [ex2_ricciTensor_eq, ex2Structure_η_E, ex2Structure_η_E]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Scalar curvature of the Levi-Civita connection on `Ex2Group p q`: `scal = -4`. -/
theorem ex2_scalarCurvature (p q : ℝ) (x : Ex2Group p q) :
    (leviCivitaConnection J5 (Ex2Group p q)).scalarCurvature x = -4 := by
  rw [(leviCivitaConnection J5 (Ex2Group p q)).scalarCurvature_eq_sum x (ex2Basis p q x),
    Fin.sum_univ_five]
  simp only [ex2Basis_apply, ex2_ricciTensor_E]
  norm_num

/-- **Section 5.2 (`main.tex:587`)**: `(Ex2Group p q, ex2Structure p q)` is para-Einstein-like
with constants `(a, b, c) = (0, 0, -4)` (hence `η`-Einstein). -/
theorem ex2_isParaEinsteinLike (p q : ℝ) :
    IsParaEinsteinLike (leviCivitaConnection J5 (Ex2Group p q)) (ex2Structure p q) 0 0 (-4) := by
  rw [isParaEinsteinLike_iff]
  intro x u v
  rw [ex2_ricciTensor_eq]
  ring

/-- **Section 5.2 (`main.tex:587`)**: `(Ex2Group p q, ex2Structure p q)` is `η`-Einstein with
constants `(a, c) = (0, -4)`. -/
theorem ex2_isEtaEinstein (p q : ℝ) :
    IsEtaEinstein (leviCivitaConnection J5 (Ex2Group p q)) (ex2Structure p q) 0 (-4) := by
  rw [isEtaEinstein_iff]
  intro x u v
  rw [ex2_ricciTensor_eq]
  ring

/-- **Section 5.2 (`main.tex:598`)**: components of `ℒ_ξ g` in the orthonormal frame `{e₀, …, e₄}`:
`(ℒ_ξ g)_{13} = (ℒ_ξ g)_{24} = (ℒ_ξ g)_{31} = (ℒ_ξ g)_{42} = 2`, and all other components vanish. -/
theorem ex2_lieDerivMetric_ξ_E (p q : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    riemannianLieDerivMetric J5 (ex2Structure p q).ξ x (ex2E p q i x) (ex2E p q j x) =
      match i.val, j.val with
      | 1, 3 => 2
      | 2, 4 => 2
      | 3, 1 => 2
      | 4, 2 => 2
      | _, _ => 0 := by
  rw [lieDerivMetric_ξ_eq (ex2_isParaSasakian p q)]
  fin_cases i <;> fin_cases j <;>
    simp only [ex2Structure_φ_E, inner_zero_right, ex2_inner_E] <;>
    norm_num

/-- **Section 5.2 (`main.tex:587`)**: `(Ex2Group p q, ex2Structure p q)` admits a para-Ricci-like
soliton with potential `ξ` and constants `(a, b, c) = (0, -1, 5)`. -/
theorem ex2_isParaRicciLikeSoliton_ξ (p q : ℝ) :
    IsParaRicciLikeSoliton (leviCivitaConnection J5 (Ex2Group p q)) (ex2Structure p q)
      (ex2Structure p q).ξ 0 (-1) 5 := by
  rw [isParaRicciLikeSoliton_leviCivita_iff]
  intro x u w
  rw [lieDerivMetric_ξ_eq (ex2_isParaSasakian p q), ex2_ricciTensor_eq, associatedMetric_apply]
  ring

end LeviCivitaCurvatureAndSolitons

/-! ### 6. Generalized symmetric metric connection `∇̅`, curvature `R̅`, `eq60`–`eq63` -/

section GeneralizedConnection

/-- Complete table of the generalized symmetric metric connection `∇̅_{e_i} e_j` on
`Ex2Group p q` (`main.tex:603–610`). -/
theorem ex2_genSymConnConst_table (p q α β : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    genSymConnConst (ex2Structure p q) α β (ex2E p q j) x (ex2E p q i x) =
      match i.val, j.val with
      | 0, 1 => p • ex2E p q 2 x + q • ex2E p q 4 x
      | 0, 2 => (-p) • ex2E p q 1 x - q • ex2E p q 3 x
      | 0, 3 => q • ex2E p q 2 x + p • ex2E p q 4 x
      | 0, 4 => (-q) • ex2E p q 1 x - p • ex2E p q 3 x
      | 1, 0 => (1 - β) • ex2E p q 3 x - α • ex2E p q 1 x
      | 2, 0 => (1 - β) • ex2E p q 4 x - α • ex2E p q 2 x
      | 3, 0 => (1 - β) • ex2E p q 1 x - α • ex2E p q 3 x
      | 4, 0 => (1 - β) • ex2E p q 2 x - α • ex2E p q 4 x
      | 1, 3 => (β - 1) • ex2E p q 0 x
      | 3, 1 => (β - 1) • ex2E p q 0 x
      | 2, 4 => (β - 1) • ex2E p q 0 x
      | 4, 2 => (β - 1) • ex2E p q 0 x
      | 1, 1 => α • ex2E p q 0 x
      | 2, 2 => α • ex2E p q 0 x
      | 3, 3 => α • ex2E p q 0 x
      | 4, 4 => α • ex2E p q 0 x
      | _, _ => 0 := by
  rw [genSymConnConst_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [ex2_leviCivita_table, ex2Structure_ξ, ex2Structure_η_E, ex2Structure_φ_E,
      inner_zero_left, ex2_inner_E] <;>
    norm_num <;>
    module

/-- Diagonal generalized covariant derivatives `∇̅_{e_i} e_i = α e₀` for `i ≠ 0`
(`main.tex:609`). -/
theorem ex2_genSymConnConst_diag (p q α β : ℝ) (x : Ex2Group p q) (k : Fin 4) :
    genSymConnConst (ex2Structure p q) α β (ex2E p q k.succ) x (ex2E p q k.succ x) =
      α • ex2E p q 0 x := by
  fin_cases k <;> exact ex2_genSymConnConst_table p q α β x _ _

/-- **Section 5.2 (`main.tex:614–621`)**: all 18 explicit non-zero generalized curvature
components `R̅_{ijkl} = g(R̅(e_i, e_j) e_k, e_l)` of `Ex2Group p q`. -/
theorem ex2_genCurvature_eq_main (p q α β : ℝ) (x : Ex2Group p q) :
    let Rb := fun i j k l : Fin 5 ↦
      inner ℝ ((genSymConnConst (ex2Structure p q) α β).curvatureTensor x
        (ex2E p q i x) (ex2E p q j x) (ex2E p q k x)) (ex2E p q l x)
    (Rb 0 1 0 1 = 1 - β ∧ -Rb 0 4 4 0 = 1 - β ∧ Rb 0 2 0 2 = 1 - β ∧ -Rb 0 3 3 0 = 1 - β) ∧
      (Rb 0 1 0 3 = -α ∧ Rb 0 4 0 2 = -α) ∧
      (Rb 1 4 1 2 = α * (β - 1) ∧ -Rb 3 4 2 3 = α * (β - 1) ∧
        -Rb 3 4 4 1 = α * (β - 1) ∧ -Rb 2 3 1 2 = α * (β - 1)) ∧
      (Rb 3 4 3 4 = α ^ 2 ∧ Rb 2 3 2 3 = α ^ 2 ∧ Rb 1 4 1 4 = α ^ 2 ∧ Rb 1 2 1 2 = α ^ 2) ∧
      (Rb 1 3 1 3 = α ^ 2 - (β - 1) ^ 2 ∧ Rb 2 4 2 4 = α ^ 2 - (β - 1) ^ 2) ∧
      (Rb 1 2 3 4 = (β - 1) ^ 2 ∧ -Rb 2 3 1 4 = (β - 1) ^ 2) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [curvatureTensor_genSymConnConst (ex2_isParaSasakian p q), ex2_curvatureTensor_eq,
      ex2Structure_ξ, ex2Structure_η_E, ex2Structure_φ_0, ex2Structure_φ_1, ex2Structure_φ_2,
      ex2Structure_φ_3, ex2Structure_φ_4, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_zero_left, ex2_inner_E] <;>
    norm_num <;>
    ring

/-- Closed formula for the generalized Ricci tensor `Ric̅(u, v)` on `Ex2Group p q`. -/
theorem ex2_genRicciTensor_eq (p q α β : ℝ) (x : Ex2Group p q) (u v : TangentSpace J5 x) :
    (genSymConnConst (ex2Structure p q) α β).ricciTensor x u v =
      (β ^ 2 - β - 3 * α ^ 2) * inner ℝ u v +
        (5 * β - β ^ 2 + 3 * α ^ 2 - 4) * ((ex2Structure p q).η x u * (ex2Structure p q).η x v) +
        (3 * α - 2 * α * β) * inner ℝ u ((ex2Structure p q).φ x v) := by
  rw [ricciTensor_genSymConnConst (ex2_isApapR p q) (ex2_isParaSasakian p q),
    ex2_ricciTensor_eq, ex2_halfDim]
  push_cast
  ring

/-- **Section 5.2, eq. `\label{eq60}` (`main.tex:627–629`)**: complete table of generalized Ricci
tensor components `Ric̅_{ij}` in the orthonormal frame `{e₀, …, e₄}`. -/
theorem ex2_genRicciTensor_eq60 (p q α β : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    (genSymConnConst (ex2Structure p q) α β).ricciTensor x (ex2E p q i x) (ex2E p q j x) =
      match i.val, j.val with
      | 0, 0 => 4 * (β - 1)
      | 1, 1 => β ^ 2 - β - 3 * α ^ 2
      | 2, 2 => β ^ 2 - β - 3 * α ^ 2
      | 3, 3 => β ^ 2 - β - 3 * α ^ 2
      | 4, 4 => β ^ 2 - β - 3 * α ^ 2
      | 1, 3 => 3 * α - 2 * α * β
      | 3, 1 => 3 * α - 2 * α * β
      | 2, 4 => 3 * α - 2 * α * β
      | 4, 2 => 3 * α - 2 * α * β
      | _, _ => 0 := by
  rw [ex2_genRicciTensor_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [ex2Structure_η_E, ex2Structure_φ_E, inner_zero_right, ex2_inner_E] <;>
    norm_num
  ring

/-- **Section 5.2 (`main.tex:632`)**: generalized scalar curvature
`scal̅ = 4 (β² - 3 α² - 1)`. -/
theorem ex2_genScalarCurvature (p q α β : ℝ) (x : Ex2Group p q) :
    (genSymConnConst (ex2Structure p q) α β).scalarCurvature x =
      4 * (β ^ 2 - 3 * α ^ 2 - 1) := by
  rw [scalarCurvature_genSymConnConst (ex2_isApapR p q) (ex2_isParaSasakian p q),
    ex2_scalarCurvature, ex2_halfDim]
  push_cast
  ring

/-- **Section 5.2, eq. `\label{eq61}` (`main.tex:637–638`)**: complete table of generalized metric
Lie derivative components `(ℒ̅_ξ g)_{ij}` in `{e₀, …, e₄}`. -/
theorem ex2_genLieDerivMetric_ξ_eq61 (p q α β : ℝ) (x : Ex2Group p q) (i j : Fin 5) :
    covLieDerivMetric (genSymConnConst (ex2Structure p q) α β) (ex2Structure p q).ξ x
        (ex2E p q i x) (ex2E p q j x) =
      match i.val, j.val with
      | 1, 1 => -2 * α
      | 2, 2 => -2 * α
      | 3, 3 => -2 * α
      | 4, 4 => -2 * α
      | 1, 3 => 2 * (1 - β)
      | 3, 1 => 2 * (1 - β)
      | 2, 4 => 2 * (1 - β)
      | 4, 2 => 2 * (1 - β)
      | _, _ => 0 := by
  rw [covLieDerivMetric_genSymConnConst, genLieDerivMetric_ξ_eq,
    lieDerivMetric_ξ_eq (ex2_isParaSasakian p q)]
  fin_cases i <;> fin_cases j <;>
    simp only [ex2Structure_φ_E, inner_zero_left, inner_zero_right, ex2_inner_E] <;>
    norm_num <;>
    ring

/-- **Section 5.2, eq. `\label{eq62}` (`main.tex:645–647`)**: `(Ex2Group p q, ex2Structure p q)`
is para-Einstein-like for `∇̅ = genSymConnConst (ex2Structure p q) α β` with constants
`(λ, μ, ν) = (β² - β - 3α², -2αβ + 3α, 3α² + 2αβ - 3α + 5β - β² - 4)`. -/
theorem ex2_genSymConnConst_isParaEinsteinLike (p q α β : ℝ) :
    IsParaEinsteinLike (genSymConnConst (ex2Structure p q) α β) (ex2Structure p q)
      (β ^ 2 - β - 3 * α ^ 2) (-2 * α * β + 3 * α)
      (3 * α ^ 2 + 2 * α * β - 3 * α + 5 * β - β ^ 2 - 4) := by
  rw [isParaEinsteinLike_iff]
  intro x u v
  rw [ex2_genRicciTensor_eq, associatedMetric_apply]
  ring

/-- **Section 5.2, Theorem `\label{thm1}` consistency (`main.tex:659`)**: specializing
`thm1_paraEinsteinLike_genSymConnConst` to `Ex2Group p q` (`halfDim = 2`, `(a, b, c) = (0, 0, -4)`)
recovers the exact para-Einstein-like constants of eq. `\label{eq62}`. -/
theorem ex2_thm1_consistency (p q α β : ℝ) :
    IsParaEinsteinLike (genSymConnConst (ex2Structure p q) α β) (ex2Structure p q)
      (β ^ 2 - β - 3 * α ^ 2) (-2 * α * β + 3 * α)
      (3 * α ^ 2 + 2 * α * β - 3 * α + 5 * β - β ^ 2 - 4) := by
  have h := thm1_paraEinsteinLike_genSymConnConst (ex2_isApapR p q) (ex2_isParaSasakian p q)
    (ex2_isParaEinsteinLike p q) α β
  rw [ex2_halfDim] at h
  convert h using 1 <;> push_cast <;> ring

/-- **Section 5.2, eq. `\label{eq63}` (`main.tex:654–656`)**: `(Ex2Group p q, ex2Structure p q)`
admits a `ξ`-para-Ricci-like soliton for `∇̅ = genSymConnConst (ex2Structure p q) α β` with
constants `(λ, μ, ν) = (3α² + α - β² + β, 2αβ + β - 3α - 1, β² - 3α² - 2αβ - 6β + 2α + 5)`. -/
theorem ex2_genSymConnConst_isParaRicciLikeSoliton_ξ (p q α β : ℝ) :
    IsParaRicciLikeSoliton (genSymConnConst (ex2Structure p q) α β) (ex2Structure p q)
      (ex2Structure p q).ξ
      (3 * α ^ 2 + α - β ^ 2 + β) (2 * α * β + β - 3 * α - 1)
      (β ^ 2 - 3 * α ^ 2 - 2 * α * β - 6 * β + 2 * α + 5) := by
  rw [isParaRicciLikeSoliton_genSymConnConst_iff]
  intro x u w
  rw [genLieDerivMetric_ξ_eq, lieDerivMetric_ξ_eq (ex2_isParaSasakian p q),
    ex2_genRicciTensor_eq, (ex2Structure p q).inner_φ_φ', (ex2Structure p q).inner_φ_left x u w,
    associatedMetric_apply]
  ring

/-- **Section 5.2, Theorem `\label{thm2}` consistency (`main.tex:659`)**: specializing
`thm2_paraRicciLikeSoliton_ξ_genSymConnConst` to `Ex2Group p q` (`halfDim = 2`,
`(a, b, c) = (0, -1, 5)`) recovers the exact soliton constants of eq. `\label{eq63}`. -/
theorem ex2_thm2_consistency (p q α β : ℝ) :
    IsParaRicciLikeSoliton (genSymConnConst (ex2Structure p q) α β) (ex2Structure p q)
      (ex2Structure p q).ξ
      (3 * α ^ 2 + α - β ^ 2 + β) (2 * α * β + β - 3 * α - 1)
      (β ^ 2 - 3 * α ^ 2 - 2 * α * β - 6 * β + 2 * α + 5) := by
  have h := thm2_paraRicciLikeSoliton_ξ_genSymConnConst (ex2_isApapR p q) (ex2_isParaSasakian p q)
    (ex2_isParaRicciLikeSoliton_ξ p q) α β
  rw [ex2_halfDim] at h
  convert h using 1 <;> push_cast <;> ring

end GeneralizedConnection

end Papers.arxiv_2304_00911

end
