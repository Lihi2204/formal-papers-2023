module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17508.ConeGeometry

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature, Ricci, and Scalar Curvatures of Warped Cones over 2D Norden Manifolds

Formalization of the Section 6 curvature, Ricci tensor, scalar curvature `τ`, associated quantity
`τ^*`, and associated scalar curvature `τ̃` formulas for warped cones `PosReal ×_t N` over
2-dimensional almost complex Norden manifolds `(N, J, g')` from Mancho Manev, *Pairs of associated
Yamabe almost solitons with vertical potential on almost contact complex Riemannian manifolds*
(`arXiv:2305.17508v1`).

## Main declarations

- **General warped-cone curvature tensor**:
  `warpedCone_curvatureTensor_right_unitTimeField`,
  `warpedCone_curvatureTensor_left_unitTimeField`, `warpedCone_curvatureTensor`.
- **Constant-sectional-curvature cone formulas (`HasConstSectionalCurvature S2 k'`)**:
  `coneBMetric_curvatureTensor_of_hasConstSectionalCurvature`,
  `coneBMetric_curvatureTensor_fbasis` (`R_{1212} = (k' - 1) / t²`),
  `coneBMetric_curvatureTensor_eq_zero_iff` (`R = 0 ↔ k' = 1`),
  `coneBMetric_ricciTensor_of_hasConstSectionalCurvature`,
  `coneBMetric_ricciTensor_fbasis` (`ρ_{11} = -ρ_{22} = (k' - 1) / t²`),
  `coneBMetric_scalarCurvature_of_hasConstSectionalCurvature` (`τ = 2 (k' - 1) / t²`),
  `coneBMetric_starScalarCurvature_of_hasConstSectionalCurvature` (`τ^* = 0`),
  `coneBMetric_associatedScalarCurvature_of_twin_hasConstSectionalCurvature`
  (`τ̃ = 2 (k̃' - 1) / t²`).
- **Kähler–Norden (`𝒲₀`) and class `𝓕₅` specializations**:
  `coneBMetric_scalarCurvature_of_isW0` (`τ = -2 / t²`),
  `coneBMetric_associatedScalarCurvature_of_isW0` (`τ̃ = -2 / t²`),
  `coneBMetric_associatedScalarCurvature_of_isF5` (`τ̃ = -2 / t²`),
  `eq_zero_of_coneBMetric_isF5_hasConstSectionalCurvature` (`k' = 0`),
  `coneBMetric_not_flat_of_isF5` (`R_p ≠ 0`).

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 6:
  L838–857 (`R_{1212}`, `ρ_{11}`, `ρ_{22}`, `\eqref{tau-k}`, `\eqref{ttt}`).

## Formalization notes

- In `main.tex` (L823–857), the warped cone `coneBMetric S2` is
  assumed to lie in class `𝓕₅` while the 2-dimensional base `(N, J, g')` is simultaneously
  assigned arbitrary constant sectional curvature `k'` (including the flatness condition `k' = 1`
  at L842). As shown in `ConeGeometry.lean` (`coneBMetric_isF5_iff`,
  `eq_zero_of_hasConstSectionalCurvature_of_isW0_of_dim_two`) and here
  (`eq_zero_of_coneBMetric_isF5_hasConstSectionalCurvature`, `coneBMetric_not_flat_of_isF5`),
  membership in `𝓕₅` forces `S2.IsW0` and hence `k' = 0`, so an `𝓕₅` cone is never flat.
- Accordingly, the general curvature, Ricci, `τ`, and `τ^* = 0` formulas are proved under
  `HasConstSectionalCurvature S2 k'` for arbitrary `k' : ℝ` (without assuming `𝓕₅`), the
  associated scalar curvature `τ̃ = 2 (k̃' - 1) / t²` is proved under
  `HasConstSectionalCurvature S2.toAssociatedStructure ktilde`, and the specialization
  `τ = τ̃ = -2 / t²` is proved both under `S2.IsW0` and directly under `(coneBMetric S2).IsF5`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_17508

private lemma contMDiff_zeroPosReal :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t)) :=
  contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))

private lemma hbm_diag {f : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i j, f i j = if i = j then (![1, -1, 1] : Fin 3 → ℝ) i else 0) :
    f 0 0 = 1 ∧ f 1 1 = -1 ∧ f 0 1 = 0 ∧ f 1 0 = 0 ∧ f 0 2 = 0 ∧ f 1 2 = 0 := by simp [h]

private lemma isManifold_minSmoothness_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I (minSmoothness ℝ 2) M := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)

section WarpedCone

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HF N] [IsManifold JF ∞ N]

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] in
private lemma mvfderiv_fst_comp_posReal {h : ℝ → ℝ} {p : PosReal × N}
    (hh : DifferentiableAt ℝ h p.1.1) (z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : PosReal × N ↦ h q.1.1) p z =
      deriv h p.1.1 * NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p z).1) := by
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod JF) ((h ∘ Subtype.val) ∘ Prod.fst) p z =
      mvfderiv 𝓘(ℝ, ℝ) (h ∘ Subtype.val) p.1 (tangentSpaceProdEquiv p z).1 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
  change mvfderiv (𝓘(ℝ, ℝ).prod JF) ((h ∘ Subtype.val) ∘ Prod.fst) p z = _
  rw [hfst, mvfderiv_openReal_eq_mul_timeDeriv, timeDeriv_comp_subtypeVal posRealOpens hh, mul_comm]

/-! ### 1. Curvature Tensor of a General Warped Cone `PosReal ×_t N` -/

section WarpedConeCurvature

variable [T2Space N]

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] [T2Space N] in
private lemma warpedCone_decomp (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    u = NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) •
          grwUnitTimeField (JF := JF) posRealOpens N p +
        (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p u).2) :=
  (tangentSpaceProdEquiv p).injective (by
    rw [map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      (tangentSpaceProdEquiv p).apply_symm_apply]
    refine Prod.ext ?_ (by simp)
    change (tangentSpaceProdEquiv p u).1 = (NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) •
      openRealUnitField posRealOpens p.1) + 0
    rw [add_zero, ← eq_smul_openRealUnitField posRealOpens p.1])

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] [T2Space N] in
private lemma prodVectorField_zero_eq_symm (Y₂ : Π y : N, TangentSpace JF y) (p : PosReal × N) :
    prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) Y₂ p =
      (tangentSpaceProdEquiv p).symm (0, Y₂ p.2) :=
  (tangentSpaceProdEquiv p).injective (by
    rw [tangentSpaceProdEquiv_prodVectorField, (tangentSpaceProdEquiv p).apply_symm_apply]; rfl)

omit [T2Space N] in
private lemma mlieBracket_prod_zero {X₂ Y₂ : Π y : N, TangentSpace JF y} {p : PosReal × N}
    (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2) :
    mlieBracket (𝓘(ℝ, ℝ).prod JF)
      (prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) X₂)
      (prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) Y₂) p =
      prodVectorField 0 (mlieBracket JF X₂ Y₂) p := by
  have _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) PosReal := isManifold_minSmoothness_two
  have _ : IsManifold JF (minSmoothness ℝ 2) N := isManifold_minSmoothness_two
  have h0 := (contMDiff_zeroPosReal p.1).mdifferentiableAt (by simp)
  rw [mlieBracket_prodVectorField h0 h0 hX₂ hY₂]; apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
    show mlieBracket 𝓘(ℝ, ℝ) (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) 0 p.1 = 0 by
      rw [mlieBracket_self]; rfl]; rfl

/-- On any warped cone `PosReal ×_t N`, `R(u, v) ∂_t = 0`. -/
theorem warpedCone_curvatureTensor_right_unitTimeField
    (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    (p : PosReal × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (warpedConeMetric g₂).leviCivitaConnection.curvatureTensor p u v
      (grwUnitTimeField (JF := JF) posRealOpens N p) = 0 := by
  set gw := warpedConeMetric g₂; set D := gw.leviCivitaConnection
  set ξ := grwUnitTimeField (JF := JF) posRealOpens N
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  let lift (A₂ : Π y : N, TangentSpace JF y) :=
    prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) A₂
  have hξ_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% ξ) :=
    contMDiff_grwUnitTimeField (JF := JF) posRealOpens (F := N)
  have _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) PosReal := isManifold_minSmoothness_two
  have _ : IsManifold JF (minSmoothness ℝ 2) N := isManifold_minSmoothness_two
  have _ : IsManifold (𝓘(ℝ, ℝ).prod JF) (minSmoothness ℝ 2) (PosReal × N) :=
    isManifold_minSmoothness_two
  have minv : MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ)
      (fun q : PosReal × N ↦ (1 : ℝ) / q.1.1) p :=
    ((contMDiffAt_const (c := (1 : ℝ))).div₀ (contMDiff_coneCoord (JF := JF) (N := N) p)
      p.1.2.ne').mdifferentiableAt (by simp)
  have hcov_ξ_ξ : (fun q ↦ D ξ q (ξ q)) = 0 := funext fun q ↦ (tangentSpaceProdEquiv q).injective
    (by rw [warpedCone_cov_unitTimeField, tangentSpaceProdEquiv_grwUnitTimeField]; simp; rfl)
  have hcov_ξ_vert : ∀ A₂, (fun q ↦ D ξ q (lift A₂ q)) =
      (fun q : PosReal × N ↦ (1 : ℝ) / q.1.1) • lift A₂ := fun A₂ ↦ funext fun q ↦
    (tangentSpaceProdEquiv q).injective (by
      rw [warpedCone_cov_unitTimeField, Pi.smul_apply', map_smul,
        tangentSpaceProdEquiv_prodVectorField]; exact Prod.ext (by simp) rfl)
  have hmvf_inv : ∀ (q : PosReal × N) (z : TangentSpace (𝓘(ℝ, ℝ).prod JF) q),
      mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun r : PosReal × N ↦ (1 : ℝ) / r.1.1) q z =
        -(1 / q.1.1 ^ 2) * NormedSpace.fromTangentSpace q.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (tangentSpaceProdEquiv q z).1) := fun q z ↦ by
    rw [mvfderiv_fst_comp_posReal (h := fun x : ℝ ↦ 1 / x)
      ((differentiableAt_const (1 : ℝ)).div differentiableAt_id q.1.2.ne') z]
    congr 1; simp only [one_div, deriv_inv]
  have hcase_ξv : ∀ v₂ : TangentSpace JF p.2,
      D.curvatureTensor p (ξ p) (e.symm (0, v₂)) (ξ p) = 0 := fun v₂ ↦ by
    obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ v₂
    have hY_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (lift Y₂)) :=
      contMDiff_prodVectorField (I := 𝓘(ℝ, ℝ)) contMDiff_zeroPosReal hY₂
    have mY := (hY_sm p).mdifferentiableAt (by simp)
    have hbr : mlieBracket (𝓘(ℝ, ℝ).prod JF) ξ (lift Y₂) p = 0 := by
      rw [show ξ = prodVectorField (openRealUnitField posRealOpens) 0 from grwUnitTimeField_def ..]
      exact mlieBracket_prodVectorField_horizontal_vertical
        ((contMDiff_openRealUnitField posRealOpens p.1).mdifferentiableAt (by simp))
        ((hY₂ p.2).mdifferentiableAt (by simp))
    have hcov_ξY : D (lift Y₂) p (ξ p) = (1 / p.1.1) • lift Y₂ p := by
      have htf := (D.torsion_eq_zero_iff.mp gw.isLeviCivitaConnection_leviCivitaConnection.torsion)
        ((hξ_sm p).mdifferentiableAt (by simp)) mY
      rw [hbr, sub_eq_zero] at htf; exact htf.trans (congr_fun (hcov_ξ_vert Y₂) p)
    rw [← prodVectorField_zero_eq_symm Y₂ p, D.curvatureTensor_apply p hξ_sm hY_sm hξ_sm,
      CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, hcov_ξ_ξ,
      D.isCovariantDerivativeOnUniv.zero, zero_apply, sub_zero, hcov_ξ_vert Y₂,
      D.isCovariantDerivativeOnUniv.leibniz mY minv trivial]
    simp only [ξ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hmvf_inv, hcov_ξY,
      tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField, mul_one]
    rw [← mul_smul, ← add_smul, show 1 / p.1.1 * (1 / p.1.1) + -(1 / p.1.1 ^ 2) = 0 by ring,
      zero_smul]
  have hcase_vv : ∀ u₂ v₂ : TangentSpace JF p.2,
      D.curvatureTensor p (e.symm (0, u₂)) (e.symm (0, v₂)) (ξ p) = 0 := fun u₂ v₂ ↦ by
    obtain ⟨X₂, hX₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ u₂
    obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ v₂
    have hX_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (lift X₂)) :=
      contMDiff_prodVectorField (I := 𝓘(ℝ, ℝ)) contMDiff_zeroPosReal hX₂
    have hY_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (lift Y₂)) :=
      contMDiff_prodVectorField (I := 𝓘(ℝ, ℝ)) contMDiff_zeroPosReal hY₂
    have mX := (hX_sm p).mdifferentiableAt (by simp)
    have mY := (hY_sm p).mdifferentiableAt (by simp)
    have hbr := mlieBracket_prod_zero ((hX₂ p.2).mdifferentiableAt (by simp))
      ((hY₂ p.2).mdifferentiableAt (by simp))
    have hcov_br : D ξ p (mlieBracket (𝓘(ℝ, ℝ).prod JF) (lift X₂) (lift Y₂) p) =
        (1 / p.1.1) • mlieBracket (𝓘(ℝ, ℝ).prod JF) (lift X₂) (lift Y₂) p := e.injective (by
      rw [warpedCone_cov_unitTimeField, hbr, map_smul, tangentSpaceProdEquiv_prodVectorField]
      exact Prod.ext (by simp) rfl)
    rw [← prodVectorField_zero_eq_symm X₂ p, ← prodVectorField_zero_eq_symm Y₂ p,
      D.curvatureTensor_apply p hX_sm hY_sm hξ_sm, CovariantDerivative.curvatureOperator_apply,
      hcov_ξ_vert Y₂, hcov_ξ_vert X₂, hcov_br,
      D.isCovariantDerivativeOnUniv.leibniz mY minv trivial,
      D.isCovariantDerivativeOnUniv.leibniz mX minv trivial]
    simp only [lift, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hmvf_inv,
      tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, mul_zero, zero_smul, add_zero]
    rw [← smul_sub, ← smul_sub,
      (D.torsion_eq_zero_iff.mp gw.isLeviCivitaConnection_leviCivitaConnection.torsion) mX mY,
      sub_self, smul_zero]
  dsimp only [D, ξ, e] at hcase_ξv hcase_vv ⊢
  conv_lhs => rw [warpedCone_decomp p u, warpedCone_decomp p v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    CovariantDerivative.curvatureTensor_self, hcase_ξv, hcase_vv, smul_zero, add_zero, zero_add]
  rw [D.curvatureTensor_antisymm p _ (grwUnitTimeField posRealOpens N p), LinearMap.neg_apply,
    hcase_ξv, neg_zero, smul_zero]

/-- On any warped cone `PosReal ×_t N`, `R(∂_t, v) w = 0`. -/
theorem warpedCone_curvatureTensor_left_unitTimeField
    (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    (p : PosReal × N) (v w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (warpedConeMetric g₂).leviCivitaConnection.curvatureTensor p
      (grwUnitTimeField (JF := JF) posRealOpens N p) v w = 0 := by
  refine ((warpedConeMetric g₂).nondegenerate p).1 _ fun z ↦ ?_
  change (warpedConeMetric g₂) p ((warpedConeMetric g₂).leviCivitaConnection.curvatureTensor p
    (grwUnitTimeField (JF := JF) posRealOpens N p) v w) z = 0
  have hlc := (warpedConeMetric g₂).isLeviCivitaConnection_leviCivitaConnection
  rw [hlc.apply_curvatureTensor_swap_pairs, warpedCone_curvatureTensor_right_unitTimeField,
    map_zero, zero_apply]

/-- **General warped cone curvature formula**: for any smooth nondegenerate metric `g₂` on `N`,
`R(u, v) w = (0, R₂(u₂, v₂) w₂ - g₂(v₂, w₂) u₂ + g₂(u₂, w₂) v₂)`. -/
theorem warpedCone_curvatureTensor (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    (p : PosReal × N) (u v w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p ((warpedConeMetric g₂).leviCivitaConnection.curvatureTensor p u v w) =
      (0, g₂.leviCivitaConnection.curvatureTensor p.2 (tangentSpaceProdEquiv p u).2
            (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 -
          g₂ p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 •
            (tangentSpaceProdEquiv p u).2 +
          g₂ p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2 •
            (tangentSpaceProdEquiv p v).2) := by
  set gw := warpedConeMetric g₂; set D := gw.leviCivitaConnection
  set D₂ := g₂.leviCivitaConnection; set ξ := grwUnitTimeField (JF := JF) posRealOpens N
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  let lift (A₂ : Π y : N, TangentSpace JF y) :=
    prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) A₂
  have hfiber : ∀ u₂ v₂ w₂ : TangentSpace JF p.2,
      e (D.curvatureTensor p (e.symm (0, u₂)) (e.symm (0, v₂)) (e.symm (0, w₂))) =
        (0, D₂.curvatureTensor p.2 u₂ v₂ w₂ - g₂ p.2 v₂ w₂ • u₂ + g₂ p.2 u₂ w₂ • v₂) := by
    intro u₂ v₂ w₂
    obtain ⟨X₂, hX₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ u₂
    obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ v₂
    obtain ⟨Z₂, hZ₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ w₂
    have hX_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (lift X₂)) :=
      contMDiff_prodVectorField (I := 𝓘(ℝ, ℝ)) contMDiff_zeroPosReal hX₂
    have hY_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (lift Y₂)) :=
      contMDiff_prodVectorField (I := 𝓘(ℝ, ℝ)) contMDiff_zeroPosReal hY₂
    have hZ_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (lift Z₂)) :=
      contMDiff_prodVectorField (I := 𝓘(ℝ, ℝ)) contMDiff_zeroPosReal hZ₂
    have hξ_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% ξ) :=
      contMDiff_grwUnitTimeField (JF := JF) posRealOpens (F := N)
    have hiter : ∀ {A₂ B₂ : Π y : N, TangentSpace JF y}, CMDiff ∞ (T% A₂) → CMDiff ∞ (T% B₂) →
        e (D (fun q ↦ D (lift Z₂) q (lift B₂ q)) p (lift A₂ p)) =
          (-(p.1.1 * (mvfderiv JF (fun y ↦ g₂ y (B₂ y) (Z₂ y)) p.2 (A₂ p.2) +
              g₂ p.2 (A₂ p.2) (D₂ Z₂ p.2 (B₂ p.2)))) • openRealUnitField posRealOpens p.1,
            D₂ (fun y ↦ D₂ Z₂ y (B₂ y)) p.2 (A₂ p.2) - g₂ p.2 (B₂ p.2) (Z₂ p.2) • A₂ p.2) := by
      intro A₂ B₂ hA₂ hB₂
      let fB : PosReal × N → ℝ := fun q ↦ -(q.1.1 * g₂ q.2 (B₂ q.2) (Z₂ q.2))
      let W₂ : Π y : N, TangentSpace JF y := fun y ↦ D₂ Z₂ y (B₂ y)
      have hW₂_sm : CMDiff ∞ (T% W₂) := D₂.contMDiff_apply hB₂ hZ₂
      have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod JF) JF ∞ (Prod.snd : PosReal × N → N) := contMDiff_snd
      have hfB_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ fB :=
        ((contMDiff_coneCoord (JF := JF) (N := N)).mul
          ((contMDiff_metric_apply g₂ hB₂ hZ₂).comp hsnd)).neg
      have hsplit : (fun q ↦ D (lift Z₂) q (lift B₂ q)) = fB • ξ + lift W₂ := funext fun q ↦
        (tangentSpaceProdEquiv q).injective (by
          rw [warpedCone_cov_fiberLift g₂ ((hZ₂ q.2).mdifferentiableAt (by simp)), Pi.add_apply,
            Pi.smul_apply', map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
            tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
          exact Prod.ext (by simp [fB]) (by simp [W₂, D₂, map_zero]))
      have hmvf_fB : mvfderiv (𝓘(ℝ, ℝ).prod JF) fB p (lift A₂ p) =
          -(p.1.1 * mvfderiv JF (fun y ↦ g₂ y (B₂ y) (Z₂ y)) p.2 (A₂ p.2)) := by
        have hmc : mvfderiv (𝓘(ℝ, ℝ).prod JF) (coneCoord (N := N)) p (lift A₂ p) = 0 := by
          change mvfderiv (𝓘(ℝ, ℝ).prod JF) ((fun t : PosReal ↦ t.1) ∘ Prod.fst) p _ = 0
          rw [TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, Pi.zero_apply, map_zero]
        rw [show fB = -(coneCoord * ((fun y ↦ g₂ y (B₂ y) (Z₂ y)) ∘ Prod.snd)) from rfl,
          mvfderiv_neg, neg_apply,
          mvfderiv_mul ((contMDiff_coneCoord (JF := JF) (N := N) p).mdifferentiableAt (by simp))
            (((contMDiff_metric_apply g₂ hB₂ hZ₂).comp hsnd p).mdifferentiableAt (by simp)),
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hmc, mul_zero, add_zero,
          TauCeti.mvfderiv_comp_snd_apply, prodVectorField_snd]; rfl
      have mfB := (hfB_sm p).mdifferentiableAt (by simp)
      have mξ := (hξ_sm p).mdifferentiableAt (by simp)
      rw [hsplit, D.isCovariantDerivativeOnUniv.add (mfB.smul_section mξ)
        ((contMDiff_prodVectorField contMDiff_zeroPosReal hW₂_sm p).mdifferentiableAt (by simp))
        trivial, add_apply, D.isCovariantDerivativeOnUniv.leibniz mξ mfB trivial, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_add, map_smul, map_smul,
        tangentSpaceProdEquiv_grwUnitTimeField, warpedCone_cov_unitTimeField,
        warpedCone_cov_fiberLift g₂ ((hW₂_sm p.2).mdifferentiableAt (by simp)), hmvf_fB,
        tangentSpaceProdEquiv_prodVectorField]
      refine Prod.ext (by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.zero_apply, smul_zero, zero_add]
        rw [← add_smul]; congr 1; dsimp only [W₂]; ring) ?_
      simp only [Prod.snd_add, Prod.smul_snd, Pi.zero_apply, map_zero, zero_div, zero_smul,
        zero_add, smul_zero, add_zero]
      rw [smul_smul]; dsimp only [fB, W₂]
      rw [show -(p.1.1 * g₂ p.2 (B₂ p.2) (Z₂ p.2)) * (1 / p.1.1) = -g₂ p.2 (B₂ p.2) (Z₂ p.2) by
        field_simp [p.1.2.ne'], neg_smul, add_comm, sub_eq_add_neg]
    have mX₂ := (hX₂ p.2).mdifferentiableAt (by simp)
    have mY₂ := (hY₂ p.2).mdifferentiableAt (by simp)
    have mZ₂ := (hZ₂ p.2).mdifferentiableAt (by simp)
    rw [← prodVectorField_zero_eq_symm X₂ p, ← prodVectorField_zero_eq_symm Y₂ p,
      ← prodVectorField_zero_eq_symm Z₂ p, D.curvatureTensor_apply p hX_sm hY_sm hZ_sm,
      CovariantDerivative.curvatureOperator_apply, map_sub, map_sub, hiter hX₂ hY₂, hiter hY₂ hX₂,
      mlieBracket_prod_zero mX₂ mY₂, warpedCone_cov_fiberLift g₂ mZ₂,
      tangentSpaceProdEquiv_prodVectorField, D₂.curvatureTensor_apply p.2 hX₂ hY₂ hZ₂,
      CovariantDerivative.curvatureOperator_apply]
    have hm := g₂.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    have htf := (D₂.torsion_eq_zero_iff.mp
      g₂.isLeviCivitaConnection_leviCivitaConnection.torsion) mX₂ mY₂
    refine Prod.ext ?_ (by
      simp only [Prod.snd_sub, Pi.zero_apply, map_zero, zero_div, zero_smul, zero_add]; abel)
    simp only [Prod.fst_sub, ← sub_smul]
    rw [hm.mvfderiv_eq mY₂ mZ₂ (X₂ p.2), hm.mvfderiv_eq mX₂ mZ₂ (Y₂ p.2)]
    have hzero : g₂ p.2 (D₂ Y₂ p.2 (X₂ p.2)) (Z₂ p.2) - g₂ p.2 (D₂ X₂ p.2 (Y₂ p.2)) (Z₂ p.2) -
        g₂ p.2 (mlieBracket JF X₂ Y₂ p.2) (Z₂ p.2) = 0 := by
      rw [← sub_apply, ← map_sub, ← sub_apply, ← map_sub, htf, sub_self, map_zero, zero_apply]
    rw [← zero_smul ℝ (openRealUnitField posRealOpens p.1)]; congr 1
    linear_combination -p.1.1 * hzero
  conv_lhs => rw [warpedCone_decomp p u, warpedCone_decomp p v, warpedCone_decomp p w]
  have hmid : ∀ a c : TangentSpace (𝓘(ℝ, ℝ).prod JF) p, D.curvatureTensor p a (ξ p) c = 0 :=
    fun a c ↦ by rw [D.curvatureTensor_antisymm, LinearMap.neg_apply,
      warpedCone_curvatureTensor_left_unitTimeField, neg_zero]
  dsimp only [D, gw, ξ] at hmid ⊢
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    warpedCone_curvatureTensor_left_unitTimeField, warpedCone_curvatureTensor_right_unitTimeField,
    hmid, smul_zero, add_zero, zero_add]
  exact hfiber _ _ _

end WarpedConeCurvature

/-! ### 2. Curvature, Ricci, `τ`, `τ^*`, and `τ̃` of `coneBMetric S2` -/

section ConeCurvature

variable [T2Space N] (S2 : Manifold.NordenStructure JF N)

/-- Curvature tensor of `coneBMetric S2` when `(N, J, g')` has constant sectional curvature `k'`:
`R(u, v) w = ((k' - 1) / t²) (g(h v, h w) h u - g(h u, h w) h v)`. -/
theorem coneBMetric_curvatureTensor_of_hasConstSectionalCurvature
    (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') (p : PosReal × N)
    (u v w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).cov.curvatureTensor p u v w =
      ((k' - 1) / p.1.1 ^ 2) •
        ((coneBMetric S2).metric p ((coneBMetric S2).horizProj p v)
              ((coneBMetric S2).horizProj p w) • (coneBMetric S2).horizProj p u -
          (coneBMetric S2).metric p ((coneBMetric S2).horizProj p u)
              ((coneBMetric S2).horizProj p w) • (coneBMetric S2).horizProj p v) := by
  have hR2 := (hasConstSectionalCurvature_iff_curvatureTensor S2 hdim k').mp hsec p.2
  have hcov2 : S2.metric.leviCivitaConnection.curvatureTensor p.2 = S2.cov.curvatureTensor p.2 :=
    S2.metric.leviCivitaConnection.curvatureTensor_congr (fun _ _ _ ↦ by rw [S2.cov_def]) p.2
  have hcov_eq : (coneBMetric S2).cov.curvatureTensor p =
      (warpedConeMetric S2.metric).leviCivitaConnection.curvatureTensor p :=
    (coneBMetric S2).cov.curvatureTensor_congr (fun _ _ _ ↦ by
      rw [AlmostContactBMetricStructure.cov_def, coneBMetric_metric, coneMetric_def]) p
  apply (tangentSpaceProdEquiv p).injective
  rw [hcov_eq, warpedCone_curvatureTensor S2.metric p u v w, hcov2, hR2, map_smul, map_sub,
    map_smul,
    map_smul, coneBMetric_horizProj_apply, coneBMetric_horizProj_apply, coneBMetric_metric_apply,
    coneBMetric_metric_apply, coneBMetric_horizProj_apply, coneBMetric_horizProj_apply,
    coneBMetric_horizProj_apply]
  refine Prod.ext (by simp) ?_
  simp only [Prod.smul_snd, Prod.snd_sub, map_zero, mul_zero, zero_add]
  rw [smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul, sub_add_eq_add_sub]
  have hc : ∀ x : ℝ, (k' - 1) / p.1.1 ^ 2 * (p.1.1 ^ 2 * x) = (k' - 1) * x := fun x ↦ by
    field_simp [p.1.2.ne']
  rw [hc, hc]; module

/-- Component `R_{1212} = g(R(e₁, e₂) e₁, e₂) = (k' - 1) / t²` in any adapted basis
`\eqref{fbasis}`. -/
theorem coneBMetric_curvatureTensor_fbasis (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k')
    (p : PosReal × N) {e₁ e₂ : TangentSpace (𝓘(ℝ, ℝ).prod JF) p}
    (h11 : (coneBMetric S2).metric p e₁ e₁ = 1) (h22 : (coneBMetric S2).metric p e₂ e₂ = -1)
    (h12 : (coneBMetric S2).metric p e₁ e₂ = 0)
    (h13 : (coneBMetric S2).metric p e₁ ((coneBMetric S2).ξ p) = 0)
    (h23 : (coneBMetric S2).metric p e₂ ((coneBMetric S2).ξ p) = 0) :
    (coneBMetric S2).metric p ((coneBMetric S2).cov.curvatureTensor p e₁ e₂ e₁) e₂ =
      (k' - 1) / p.1.1 ^ 2 := by
  have hR := coneBMetric_curvatureTensor_of_hasConstSectionalCurvature S2 hdim hsec p e₁ e₂ e₁
  set S := coneBMetric S2
  have hh : ∀ v, S.metric p v (S.ξ p) = 0 → S.horizProj p v = v := fun v hv ↦ by
    rw [S.horizProj_apply, ← S.metric_apply_ξ, hv, zero_smul, sub_zero]
  rw [hR, hh e₁ h13, hh e₂ h23, S.metric.apply_comm p e₂ e₁, h12, h11]
  simp only [zero_smul, one_smul, zero_sub, smul_neg, map_neg, map_smul, neg_apply, smul_apply,
    smul_eq_mul, h22]; ring

/-- When `(N, J, g')` has constant sectional curvature `k'`, `coneBMetric S2` is flat iff `k' = 1`
(L842). -/
theorem coneBMetric_curvatureTensor_eq_zero_iff [Nonempty N]
    (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') :
    (∀ p : PosReal × N, (coneBMetric S2).cov.curvatureTensor p = 0) ↔ k' = 1 := by
  refine ⟨fun hflat ↦ ?_, fun hk p ↦ by
    subst hk; ext u v w
    rw [coneBMetric_curvatureTensor_of_hasConstSectionalCurvature S2 hdim hsec p u v w]; simp⟩
  obtain ⟨y⟩ := ‹Nonempty N›; let p : PosReal × N := (⟨1, mem_PosReal.mpr (by norm_num)⟩, y)
  obtain ⟨e₁, e₂, e₃, _, _, he₃, h11, h22, _, h12, h13, h23⟩ :=
    coneBMetric_exists_fbasis S2 hdim p
  rw [he₃] at h13 h23
  have hcomp := coneBMetric_curvatureTensor_fbasis S2 hdim hsec p h11 h22 h12 h13 h23
  rw [hflat p, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    map_zero, zero_apply] at hcomp
  dsimp only [p] at hcomp; linarith

/-- Ricci tensor of `coneBMetric S2` when `(N, J, g')` has constant sectional curvature `k'`
(L844): `ρ(u, v) = ((k' - 1) / t²) g(horizProj u, horizProj v)`. -/
theorem coneBMetric_ricciTensor_of_hasConstSectionalCurvature
    (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') (p : PosReal × N)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).cov.ricciTensor p u v =
      ((k' - 1) / p.1.1 ^ 2) *
        (coneBMetric S2).metric p ((coneBMetric S2).horizProj p u)
          ((coneBMetric S2).horizProj p v) := by
  have hR := coneBMetric_curvatureTensor_of_hasConstSectionalCurvature S2 hdim hsec p
  obtain ⟨b, _, _, hb2, hh₁, hh₂, hbm, hdecomp⟩ := coneBMetric_exists_fbasis_pack S2 hdim p
  set S := coneBMetric S2
  obtain ⟨h11, h22, h12, h21, h13, h23⟩ := hbm_diag (f := fun i j ↦ S.metric p (b i) (b j)) hbm
  rw [hb2] at h13 h23
  rw [ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal S.metric S.cov p b
    (![1, -1, 1] : Fin 3 → ℝ) (fun i ↦ by fin_cases i <;> norm_num) hbm, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hR, hh₁, hh₂, hb2, S.horizProj_ξ, map_zero, zero_apply, zero_smul, sub_zero,
    map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h11, h22]
  have hguv : S.metric p (S.horizProj p u) (S.horizProj p v) =
      S.metric p u (b 0) * S.metric p v (b 0) - S.metric p u (b 1) * S.metric p v (b 1) := by
    rw [hdecomp u, hdecomp v]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h11, h22, h12, h21]; ring
  have hho : ∀ x e, S.metric p e (S.ξ p) = 0 → S.metric p (S.horizProj p x) e = S.metric p x e :=
    fun x e he ↦ by
      rw [S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        S.metric.apply_comm p (S.ξ p) e, he, mul_zero, sub_zero]
  rw [hho u (b 0) h13, hho u (b 1) h23, S.metric.apply_comm p (b 0), hho v (b 0) h13,
    S.metric.apply_comm p (b 1), hho v (b 1) h23, hguv]; ring

/-- Ricci tensor components in any adapted basis `{e₁, e₂, e₃}` (`\eqref{fbasis}`, L844):
`ρ(e₁, e₁) = (k' - 1) / t²`, `ρ(e₂, e₂) = -(k' - 1) / t²`, and all other pairs vanish. -/
theorem coneBMetric_ricciTensor_fbasis (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') (p : PosReal × N)
    {e₁ e₂ e₃ : TangentSpace (𝓘(ℝ, ℝ).prod JF) p}
    (he₃ : e₃ = (coneBMetric S2).ξ p)
    (h11 : (coneBMetric S2).metric p e₁ e₁ = 1)
    (h22 : (coneBMetric S2).metric p e₂ e₂ = -1)
    (h12 : (coneBMetric S2).metric p e₁ e₂ = 0)
    (h13 : (coneBMetric S2).metric p e₁ e₃ = 0)
    (h23 : (coneBMetric S2).metric p e₂ e₃ = 0) :
    (coneBMetric S2).cov.ricciTensor p e₁ e₁ = (k' - 1) / p.1.1 ^ 2 ∧
      (coneBMetric S2).cov.ricciTensor p e₂ e₂ = -(k' - 1) / p.1.1 ^ 2 ∧
      (coneBMetric S2).cov.ricciTensor p e₁ e₂ = 0 ∧
      (coneBMetric S2).cov.ricciTensor p e₂ e₁ = 0 ∧
      (coneBMetric S2).cov.ricciTensor p e₁ e₃ = 0 ∧
      (coneBMetric S2).cov.ricciTensor p e₃ e₁ = 0 ∧
      (coneBMetric S2).cov.ricciTensor p e₂ e₃ = 0 ∧
      (coneBMetric S2).cov.ricciTensor p e₃ e₂ = 0 ∧
      (coneBMetric S2).cov.ricciTensor p e₃ e₃ = 0 := by
  set S := coneBMetric S2
  have hρ := coneBMetric_ricciTensor_of_hasConstSectionalCurvature S2 hdim hsec p
  have hh₁ : S.horizProj p e₁ = e₁ := by
    rw [S.horizProj_apply, ← S.metric_apply_ξ, ← he₃, h13, zero_smul, sub_zero]
  have hh₂ : S.horizProj p e₂ = e₂ := by
    rw [S.horizProj_apply, ← S.metric_apply_ξ, ← he₃, h23, zero_smul, sub_zero]
  have hh₃ : S.horizProj p e₃ = 0 := by rw [he₃, S.horizProj_ξ]
  have h21 : S.metric p e₂ e₁ = 0 := by rw [S.metric.apply_comm, h12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ, hh₁, h11, mul_one]
  · rw [hρ, hh₂, h22]; ring
  · rw [hρ, hh₁, hh₂, h12, mul_zero]
  · rw [hρ, hh₂, hh₁, h21, mul_zero]
  · rw [hρ, hh₁, hh₃, map_zero, mul_zero]
  · rw [hρ, hh₃, hh₁, map_zero, zero_apply, mul_zero]
  · rw [hρ, hh₂, hh₃, map_zero, mul_zero]
  · rw [hρ, hh₃, hh₂, map_zero, zero_apply, mul_zero]
  · rw [hρ, hh₃, map_zero, mul_zero]

/-- `\eqref{tau-k}` (first equality): scalar curvature `τ = 2 (k' - 1) / t²` of `coneBMetric S2`
when `(N, J, g')` has constant sectional curvature `k'`. -/
theorem coneBMetric_scalarCurvature_of_hasConstSectionalCurvature
    (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') (p : PosReal × N) :
    (coneBMetric S2).scalarCurvature p = 2 * (k' - 1) / p.1.1 ^ 2 := by
  have hρ := coneBMetric_ricciTensor_of_hasConstSectionalCurvature S2 hdim hsec p
  obtain ⟨b, _, _, hb2, hh₁, hh₂, hbm, _⟩ := coneBMetric_exists_fbasis_pack S2 hdim p
  set S := coneBMetric S2
  obtain ⟨h11, h22, _, _, _, _⟩ := hbm_diag (f := fun i j ↦ S.metric p (b i) (b j)) hbm
  rw [AlmostContactBMetricStructure.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal S.metric S.cov p b
      (![1, -1, 1] : Fin 3 → ℝ) (fun i ↦ by fin_cases i <;> norm_num) hbm, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hρ, hh₁, hh₂, hb2, S.horizProj_ξ, map_zero, h11, h22]; ring

/-- `\eqref{tau-k}` (second equality): associated scalar curvature `τ^* = 0` of `coneBMetric S2`
when `(N, J, g')` has constant sectional curvature `k'`. -/
theorem coneBMetric_starScalarCurvature_of_hasConstSectionalCurvature
    (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') (p : PosReal × N) :
    (coneBMetric S2).starScalarCurvature p = 0 := by
  have hρ := coneBMetric_ricciTensor_of_hasConstSectionalCurvature S2 hdim hsec p
  set S := coneBMetric S2; rw [AlmostContactBMetricStructure.starScalarCurvature_def]
  have hbil : LinearMap.BilinForm.compRight (S.cov.ricciTensor p) (S.φ p) =
      ((k' - 1) / p.1.1 ^ 2) • ((S.metric p).toBilinForm.compRight (S.φ p)) := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, hρ, S.horizProj_apply, S.η_φ, zero_smul, sub_zero,
      map_sub, map_smul, sub_apply, smul_apply, S.metric_ξ_apply, mul_zero]
  rw [hbil, LinearMap.BilinForm.metricTrace_smul, metricTrace_metric_compRight_φ, mul_zero]

private lemma coneBMetric_associatedScalarCurvature_eq_toAssociated (p : PosReal × N) :
    (coneBMetric S2).associatedScalarCurvature p =
      (coneBMetric S2.toAssociatedStructure).scalarCurvature p := by
  rw [AlmostContactBMetricStructure.associatedScalarCurvature_def,
    AlmostContactBMetricStructure.scalarCurvature_def]
  have hg : (coneBMetric S2).associatedMetric =
      (coneBMetric S2.toAssociatedStructure).metric := by
    rw [coneBMetric_associatedMetric_eq, coneBMetric_metric, coneMetric_def,
      toAssociatedStructure_norden_metric]
  have hcov : (coneBMetric S2).associatedCov =
      (coneBMetric S2.toAssociatedStructure).cov := by
    rw [AlmostContactBMetricStructure.associatedCov_def, AlmostContactBMetricStructure.cov_def, hg]
  exact (by rintro g _ c _ _ _ rfl rfl; congr! :
    ∀ {g₁ g₂ c₁ c₂} [ContMDiffCovariantDerivative c₁ ∞] [ContMDiffCovariantDerivative c₂ ∞],
      g₁ = g₂ → c₁ = c₂ → g₁.scalarCurvature c₁ p = g₂.scalarCurvature c₂ p) hg hcov

/-- Associated scalar curvature `τ̃ = 2 (k̃' - 1) / t²` when the associated Norden structure
`S2.toAssociatedStructure` has constant sectional curvature `k̃'`. -/
theorem coneBMetric_associatedScalarCurvature_of_twin_hasConstSectionalCurvature
    (hdim : Module.finrank ℝ EF = 2) {ktilde : ℝ}
    (hsec : HasConstSectionalCurvature S2.toAssociatedStructure ktilde) (p : PosReal × N) :
    (coneBMetric S2).associatedScalarCurvature p = 2 * (ktilde - 1) / p.1.1 ^ 2 := by
  rw [coneBMetric_associatedScalarCurvature_eq_toAssociated]
  exact coneBMetric_scalarCurvature_of_hasConstSectionalCurvature
    S2.toAssociatedStructure hdim hsec p

/-- On a 2D Kähler–Norden (`𝒲₀`) warped cone, `τ = -2 / t²`. -/
theorem coneBMetric_scalarCurvature_of_isW0 (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) (p : PosReal × N) :
    (coneBMetric S2).scalarCurvature p = -2 / p.1.1 ^ 2 := by
  rw [coneBMetric_scalarCurvature_of_hasConstSectionalCurvature S2 hdim
    (hasConstSectionalCurvature_zero_of_isW0_of_dim_two S2 hdim hK) p]; ring

/-- `\eqref{ttt}`: on a 2D Kähler–Norden (`𝒲₀`) warped cone, `τ̃ = -2 / t²`. -/
theorem coneBMetric_associatedScalarCurvature_of_isW0 (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) (p : PosReal × N) :
    (coneBMetric S2).associatedScalarCurvature p = -2 / p.1.1 ^ 2 := by
  rw [coneBMetric_associatedScalarCurvature_of_twin_hasConstSectionalCurvature S2 hdim
    (toAssociatedStructure_hasConstSectionalCurvature_zero_of_isW0_of_dim_two S2 hdim hK) p]
  ring

/-- `\eqref{ttt}`: on any 3-dimensional warped cone `coneBMetric S2` in class `𝓕₅`,
`τ̃ = -2 / t²`. -/
theorem coneBMetric_associatedScalarCurvature_of_isF5 (hdim : Module.finrank ℝ EF = 2)
    (h5 : (coneBMetric S2).IsF5) (p : PosReal × N) :
    (coneBMetric S2).associatedScalarCurvature p = -2 / p.1.1 ^ 2 :=
  coneBMetric_associatedScalarCurvature_of_isW0 S2 hdim ((coneBMetric_isF5_iff S2 hdim).mp h5) p

/-- If a nonempty 3-dimensional warped cone `coneBMetric S2` lies in class `𝓕₅` and `(N, J, g')`
has constant sectional curvature `k'`, then `k' = 0`. -/
theorem eq_zero_of_coneBMetric_isF5_hasConstSectionalCurvature [Nonempty N]
    (hdim : Module.finrank ℝ EF = 2) (h5 : (coneBMetric S2).IsF5)
    {k' : ℝ} (hsec : HasConstSectionalCurvature S2 k') : k' = 0 :=
  eq_zero_of_hasConstSectionalCurvature_of_isW0_of_dim_two S2 hdim
    ((coneBMetric_isF5_iff S2 hdim).mp h5) hsec

/-- No `𝓕₅` warped cone `coneBMetric S2` is flat at any point (`R_p ≠ 0`). -/
theorem coneBMetric_not_flat_of_isF5 (hdim : Module.finrank ℝ EF = 2)
    (h5 : (coneBMetric S2).IsF5) (p : PosReal × N) :
    (coneBMetric S2).cov.curvatureTensor p ≠ 0 := by
  intro hflat
  have htau := coneBMetric_scalarCurvature_of_isW0 S2 hdim
    ((coneBMetric_isF5_iff S2 hdim).mp h5) p
  rw [AlmostContactBMetricStructure.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ _ p hflat]
    at htau
  exact (div_ne_zero (by norm_num) (pow_ne_zero 2 p.1.2.ne')) htau.symm

end ConeCurvature
end WarpedCone
end Papers.arxiv_2305_17508
end
