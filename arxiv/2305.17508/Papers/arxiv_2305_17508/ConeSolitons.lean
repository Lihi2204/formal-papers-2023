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

public import Papers.arxiv_2305_17508.ConeCurvature
public import Papers.arxiv_2305_17508.TorseForming

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Yamabe Almost Solitons with Vertical Potential on Warped Cones

Formalization of the Section 6 Yamabe almost soliton theory on 3-dimensional warped cones
`coneBMetric S2` over 2-dimensional almost complex Norden manifolds `(N, J, g')` from Mancho
Manev, *Pairs of associated Yamabe almost solitons with vertical potential on almost contact
complex Riemannian manifolds* (`arXiv:2305.17508v1`).

## Main declarations

- **General Section 6 soliton characterization on `coneBMetric S2`**:
  - `ratio_eq_inv_coneCoord_of_torseForming` (`\eqref{fkt}`),
    `associatedRatio_eq_inv_coneCoord_of_torseForming` (`\eqref{fkt2}`).
  - `scale_and_conformalScalar_of_torseForming_yamabe` (`\eqref{kct}`, `\eqref{f}`),
    `associatedScale_and_conformalScalar_of_torseForming_yamabe` (`\eqref{ckt2}`, `\eqref{f2}`).
- **Explicit vertical concircular potentials and associated Yamabe almost soliton pairs**:
  - `conePotential`, `coneSolitonFunc`, `contMDiff_conePotential`, `contMDiff_coneSolitonFunc`,
    `isVerticalPotential_conePotential`.
  - `cov_conePotential`, `associatedCov_conePotential`,
    `isConcircularField_conePotential`, `isConcurrentField_conePotential_one`,
    `isTorquedField_conePotential`, `isConcircularField_associated_conePotential`,
    `isConcurrentField_associated_conePotential_one`, `isTorquedField_associated_conePotential`.
  - `lieDerivMetric_conePotential` (`\eqref{Lg=2cg}`),
    `lieDerivAssociatedMetric_conePotential` (`\eqref{Lg=2cg2}`),
    `isYamabeAlmostSoliton_conePotential` (`\eqref{lm}`),
    `isYamabeAlmostSoliton_associated_conePotential` (`\eqref{lm2}`),
    `isAssociatedYamabeAlmostSolitonPair_of_isW0`,
    `isAssociatedYamabeAlmostSolitonPair_of_isF5`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 6:
  L860–952 (`\eqref{fkt}`, `\eqref{kct}`, `\eqref{f}`, `\eqref{Lg=2cg}`, `\eqref{lm}`,
  `\eqref{fkt2}`, `\eqref{ckt2}`, `\eqref{f2}`, `\eqref{Lg=2cg2}`, `\eqref{lm2}`).

## Formalization notes

- In `main.tex` (L823–952), the warped cone `coneBMetric S2` is
  assumed to belong to class `𝓕₅` while `(N, J, g')` is simultaneously assigned arbitrary constant
  sectional curvature `k'`. As shown in `ConeGeometry.lean` and `ConeCurvature.lean`, membership
  in `𝓕₅` forces `S2.IsW0` (Kähler–Norden) and hence `k' = 0` and `k̃' = 0`.
- Accordingly, the general soliton theorems `isYamabeAlmostSoliton_conePotential` and
  `isYamabeAlmostSoliton_associated_conePotential` are proved under
  `HasConstSectionalCurvature S2 k'` and
  `HasConstSectionalCurvature S2.toAssociatedStructure ktilde` for arbitrary `k', ktilde : ℝ`,
  and the pair theorem `λ = -2 / t² - c`, `λ̃ = -2 / t² - c̃` is proved both under `S2.IsW0`
  (`isAssociatedYamabeAlmostSolitonPair_of_isW0`) and directly under `(coneBMetric S2).IsF5`
  (`isAssociatedYamabeAlmostSolitonPair_of_isF5`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_17508

/-! ### 1. General Yamabe Almost Solitons on `coneBMetric S2` -/

section ConeSolitonFuncDef

/-- The Yamabe almost soliton function `λ(t, y) = (2 / t²)(k' - 1) - c` on `PosReal × N`
(`\eqref{lm}`, `\eqref{lm2}`). -/
def coneSolitonFunc {N : Type*} (k' c : ℝ) (p : PosReal × N) : ℝ :=
  2 / p.1.1 ^ 2 * (k' - 1) - c

theorem coneSolitonFunc_def {N : Type*} (k' c : ℝ) (p : PosReal × N) :
    coneSolitonFunc k' c p = 2 / p.1.1 ^ 2 * (k' - 1) - c := by rfl

@[simp] theorem coneSolitonFunc_apply {N : Type*} (k' c : ℝ) (p : PosReal × N) :
    coneSolitonFunc k' c p = 2 / p.1.1 ^ 2 * (k' - 1) - c := by rfl

end ConeSolitonFuncDef

private lemma coneCoord_eq_fst {N : Type*} :
    (coneCoord (N := N)) = (fun s : PosReal ↦ s.1) ∘ Prod.fst :=
  funext coneCoord_def

section GeneralConeSolitons

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HF N] [IsManifold JF ∞ N]

private lemma posReal_pos (t : PosReal) : (0 : ℝ) < t.1 := mem_PosReal.mp t.2

private lemma posReal_ne_zero (t : PosReal) : (t.1 : ℝ) ≠ 0 := (posReal_pos t).ne'

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] in
private lemma mvfderiv_coneCoord (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (coneCoord (N := N)) p u =
      NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) := by
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod JF) (coneCoord (N := N)) p u =
      mvfderiv 𝓘(ℝ, ℝ) (fun s : PosReal ↦ s.1) p.1 (tangentSpaceProdEquiv p u).1 := by
    rw [coneCoord_eq_fst, TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
  rw [hfst, mvfderiv_openReal_eq_mul_timeDeriv,
    show timeDeriv posRealOpens (fun s : PosReal ↦ s.1) p.1 = 1 by
      simpa [deriv_id''] using timeDeriv_comp_subtypeVal posRealOpens (h := _root_.id)
        differentiableAt_id, mul_one]

private lemma mvfderiv_coneCoord_eq_η (S2 : Manifold.NordenStructure JF N) (p : PosReal × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (coneCoord (N := N)) p u = (coneBMetric S2).η p u := by
  rw [mvfderiv_coneCoord, coneBMetric_η_apply]

/-- `\eqref{fkt}` (L866): any torse-forming vertical potential `V = k • ξ` with conformal scalar
`f` on `coneBMetric S2` satisfies `f / k = 1 / t`. -/
theorem ratio_eq_inv_coneCoord_of_torseForming (S2 : Manifold.NordenStructure JF N)
    (hdim : Module.finrank ℝ EF = 2)
    {V : Π q : PosReal × N, TangentSpace (𝓘(ℝ, ℝ).prod JF) q} {k f : PosReal × N → ℝ}
    {γ : ∀ q : PosReal × N, Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) q)}
    (hV : IsVerticalPotential (coneBMetric S2) V k)
    (htf : (coneBMetric S2).IsTorseFormingField V f γ) (p : PosReal × N) :
    f p / k p = 1 / p.1.1 := by
  have hre := ((coneBMetric S2).isTorseFormingReeb_iff _).1
    (isTorseFormingReeb_of_torseForming_vertical hV htf) p
  obtain ⟨u, huη, hguu⟩ :=
    exists_ker_η_metric_ne_zero (coneBMetric S2) (by simp [coneBMetric_halfDim S2 hdim]) p
  have hcov := (hre u).symm.trans (coneBMetric_cov_ξ S2 p u)
  have hpair := congrArg (fun z ↦ (coneBMetric S2).metric p z u) hcov
  simp only [map_smul, smul_apply, smul_eq_mul] at hpair
  rw [(coneBMetric S2).metric_φ_apply, (coneBMetric S2).metric_φ_φ', huη, mul_zero, add_zero]
    at hpair
  have hneg : -(coneBMetric S2).metric p u u ≠ 0 := neg_ne_zero.mpr hguu
  have hdiff : (-(f p / k p) - -(1 / p.1.1)) * -(coneBMetric S2).metric p u u = 0 := by linarith
  have h0 : -(f p / k p) - -(1 / p.1.1) = 0 := (mul_eq_zero.mp hdiff).resolve_right hneg
  linarith

/-- `\eqref{fkt2}` (L919): any `∇̃`-torse-forming vertical potential `Ṽ = k̃ • ξ` with conformal
scalar `f̃` on `coneBMetric S2` satisfies `f̃ / k̃ = 1 / t`. -/
theorem associatedRatio_eq_inv_coneCoord_of_torseForming (S2 : Manifold.NordenStructure JF N)
    (hdim : Module.finrank ℝ EF = 2)
    {Vtilde : Π q : PosReal × N, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {ktilde ftilde : PosReal × N → ℝ}
    {γtilde : ∀ q : PosReal × N, Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) q)}
    (hVt : IsVerticalPotential (coneBMetric S2) Vtilde ktilde)
    (htft : (coneBMetric S2).toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (p : PosReal × N) :
    ftilde p / ktilde p = 1 / p.1.1 := by
  have hre := ((coneBMetric S2).toAssociatedStructure.isTorseFormingReeb_iff _).1
    (isTorseFormingReeb_associated_of_torseForming_vertical hVt htft) p
  have hξfun : (coneBMetric S2).toAssociatedStructure.ξ = (coneBMetric S2).ξ :=
    funext (toAssociatedStructure_ξ (coneBMetric S2))
  obtain ⟨u, huη, hguu⟩ := exists_ker_η_metric_ne_zero (coneBMetric S2).toAssociatedStructure
    (by rw [toAssociatedStructure_halfDim]; simp [coneBMetric_halfDim S2 hdim]) p
  have hcov : -(ftilde p / ktilde p) • (coneBMetric S2).φ p ((coneBMetric S2).φ p u) =
      -(1 / p.1.1) • (coneBMetric S2).φ p ((coneBMetric S2).φ p u) := by
    have h1 := hre u
    simp only [toAssociatedStructure_cov, toAssociatedStructure_φ, hξfun] at h1
    exact h1.symm.trans (coneBMetric_associatedCov_ξ S2 p u)
  have hpair := congrArg (fun z ↦ (coneBMetric S2).toAssociatedStructure.metric p z u) hcov
  simp only [map_smul, smul_apply, smul_eq_mul] at hpair
  have hφφ : (coneBMetric S2).toAssociatedStructure.metric p
      ((coneBMetric S2).φ p ((coneBMetric S2).φ p u)) u =
      -(coneBMetric S2).toAssociatedStructure.metric p u u := by
    have h1 := (coneBMetric S2).toAssociatedStructure.metric_φ_apply p
      ((coneBMetric S2).φ p u) u
    have h2 := (coneBMetric S2).toAssociatedStructure.metric_φ_φ' p u u
    simp only [toAssociatedStructure_φ, toAssociatedStructure_η] at h1 h2
    simp only [toAssociatedStructure_η] at huη
    rw [h1, h2, huη, mul_zero, add_zero]
  rw [hφφ] at hpair
  have hneg : -(coneBMetric S2).toAssociatedStructure.metric p u u ≠ 0 := neg_ne_zero.mpr hguu
  have hdiff : (-(ftilde p / ktilde p) - -(1 / p.1.1)) *
      -(coneBMetric S2).toAssociatedStructure.metric p u u = 0 := by linarith
  have h0 : -(ftilde p / ktilde p) - -(1 / p.1.1) = 0 := (mul_eq_zero.mp hdiff).resolve_right hneg
  linarith

private lemma preconnectedSpace_posReal : PreconnectedSpace PosReal := by
  have hset : (posRealOpens : Set ℝ) = Set.Ioi (0 : ℝ) := Set.ext fun _ ↦ mem_PosReal
  exact Subtype.preconnectedSpace (hset ▸ isPreconnected_Ioi)

private lemma exists_const_mul_coneCoord_of_mvfderiv_eq [PreconnectedSpace N]
    (S2 : Manifold.NordenStructure JF N) {k f : PosReal × N → ℝ}
    (hk_diff : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) k p) (hk_ne : ∀ p, k p ≠ 0)
    (hratio : ∀ p, f p / k p = 1 / p.1.1)
    (hdk : ∀ p u, mvfderiv (𝓘(ℝ, ℝ).prod JF) k p u = f p * (coneBMetric S2).η p u) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ p : PosReal × N, k p = c * p.1.1) ∧ (∀ p : PosReal × N, f p = c) := by
  by_cases hN : Nonempty N
  · obtain ⟨y₀⟩ := hN
    let p₀ : PosReal × N := (⟨1, mem_PosReal.mpr (by norm_num)⟩, y₀)
    let g : PosReal × N → ℝ := fun p ↦ k p / coneCoord p
    have hg_diff : MDifferentiable (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) g := fun p ↦
      (hk_diff p).div ((contMDiff_coneCoord p).mdifferentiableAt (by simp)) (coneCoord_ne_zero p)
    have hg_zero : ∀ p, mfderiv (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) g p = 0 := fun p ↦ by
      rw [← TauCeti.mvfderiv_eq_zero_iff]
      ext u
      have ht_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) (coneCoord (N := N)) p :=
        (contMDiff_coneCoord p).mdifferentiableAt (by simp)
      have ht0 : coneCoord p ≠ 0 := coneCoord_ne_zero p
      have hdiv : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q ↦ k q * (coneCoord q)⁻¹) p u =
          k p * mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q ↦ (coneCoord q)⁻¹) p u +
            (coneCoord p)⁻¹ * mvfderiv (𝓘(ℝ, ℝ).prod JF) k p u := by
        have h := congrArg (fun L ↦ L u) (mvfderiv_fun_mul (hk_diff p) (ht_diff.inv ht0))
        simp only [add_apply, smul_apply, smul_eq_mul] at h
        exact h
      have hinv : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q ↦ (coneCoord q)⁻¹) p u =
          -(coneCoord p ^ 2)⁻¹ * (coneBMetric S2).η p u := by
        change mvfderiv (𝓘(ℝ, ℝ).prod JF) (Inv.inv ∘ coneCoord) p u = _
        rw [TauCeti.mvfderiv_scalar_comp ht_diff (differentiableAt_inv ht0)]
        simp only [smul_apply, deriv_inv, smul_eq_mul, neg_mul]
        rw [mvfderiv_coneCoord_eq_η S2 p u]
      have hgeq : g = fun q ↦ k q * (coneCoord q)⁻¹ := funext fun q ↦ div_eq_mul_inv _ _
      have hfp : f p = k p / coneCoord p := by
        have hr := hratio p
        rw [← coneCoord_def] at hr
        have hk0 := hk_ne p
        field_simp [hk0, ht0] at hr ⊢
        linarith
      rw [hgeq, hdiv, hinv, hdk p u, hfp, zero_apply]
      field_simp [ht0]
      ring
    have : PreconnectedSpace PosReal := preconnectedSpace_posReal
    have : IsManifold (𝓘(ℝ, ℝ).prod JF) 1 (PosReal × N) := IsManifold.of_le (n := ∞) (by simp)
    refine ⟨g p₀, div_ne_zero (hk_ne p₀) (coneCoord_ne_zero p₀), fun p ↦ ?_, fun p ↦ ?_⟩
    · have hconst : g p = g p₀ := hg_diff.apply_eq_of_mfderiv_eq_zero hg_zero p p₀
      have ht0 : p.1.1 ≠ 0 := posReal_ne_zero p.1
      dsimp only [g] at hconst ⊢; simp only [coneCoord_def] at hconst ⊢
      rw [div_eq_iff ht0] at hconst; exact hconst
    · have hconst : g p = g p₀ := hg_diff.apply_eq_of_mfderiv_eq_zero hg_zero p p₀
      have hr := hratio p; have hk0 := hk_ne p; have ht0 : p.1.1 ≠ 0 := posReal_ne_zero p.1
      dsimp only [g] at hconst ⊢; simp only [coneCoord_def] at hconst ⊢
      have hk : k p = (k p₀ / p₀.1.1) * p.1.1 := by rw [div_eq_iff ht0] at hconst; exact hconst
      have hf : f p = k p / p.1.1 := by
        have hmul := congrArg (· * k p) hr
        rw [div_mul_cancel₀ _ hk0, one_div, inv_mul_eq_div] at hmul; exact hmul
      rw [hf, hk, mul_div_cancel_right₀ _ ht0]
  · refine ⟨1, one_ne_zero, fun p ↦ (hN ⟨p.2⟩).elim, fun p ↦ (hN ⟨p.2⟩).elim⟩

/-- `\eqref{kct}` & `\eqref{f}` (L873–878): on a connected base `N`, any torse-forming vertical
potential `V = k • ξ` of a Yamabe almost soliton `(g; V, λ)` on `coneBMetric S2` satisfies
`k(t, y) = c t` and `f(t, y) = c` for a nonzero constant `c`. -/
theorem scale_and_conformalScalar_of_torseForming_yamabe [T2Space N] [PreconnectedSpace N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    {V : Π q : PosReal × N, TangentSpace (𝓘(ℝ, ℝ).prod JF) q} {k f lm : PosReal × N → ℝ}
    {γ : ∀ q : PosReal × N, Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) q)}
    (hV : IsVerticalPotential (coneBMetric S2) V k)
    (htf : (coneBMetric S2).IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton (coneBMetric S2).metric V lm) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ p : PosReal × N, k p = c * p.1.1) ∧ (∀ p : PosReal × N, f p = c) := by
  refine exists_const_mul_coneCoord_of_mvfderiv_eq S2 hV.mdiffAt hV.ne_zero
    (ratio_eq_inv_coneCoord_of_torseForming S2 hdim hV htf) fun p u ↦ ?_
  have hdk := mvfderiv_k_eq_of_torseForming_vertical hV htf p u
  have hγ := generatingForm_eq_zero_of_torseForming_yamabe
    (by simp [coneBMetric_halfDim S2 hdim]) hV htf hsol p
  rw [hγ, LinearMap.zero_apply, mul_zero, add_zero] at hdk
  exact hdk

/-- `\eqref{ckt2}` & `\eqref{f2}` (L925–929): on a connected base `N`, any `∇̃`-torse-forming
vertical potential `Ṽ = k̃ • ξ` of an associated Yamabe almost soliton `(g̃; Ṽ, λ̃)` on
`coneBMetric S2` satisfies `k̃(t, y) = c̃ t` and `f̃(t, y) = c̃` for a nonzero constant `c̃`. -/
theorem associatedScale_and_conformalScalar_of_torseForming_yamabe [T2Space N] [PreconnectedSpace N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    {Vtilde : Π q : PosReal × N, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {ktilde ftilde lmtilde : PosReal × N → ℝ}
    {γtilde : ∀ q : PosReal × N, Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) q)}
    (hVt : IsVerticalPotential (coneBMetric S2) Vtilde ktilde)
    (htft : (coneBMetric S2).toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton (coneBMetric S2).associatedMetric Vtilde lmtilde) :
    ∃ ctilde : ℝ, ctilde ≠ 0 ∧
      (∀ p : PosReal × N, ktilde p = ctilde * p.1.1) ∧
      (∀ p : PosReal × N, ftilde p = ctilde) := by
  refine exists_const_mul_coneCoord_of_mvfderiv_eq S2 hVt.mdiffAt hVt.ne_zero
    (associatedRatio_eq_inv_coneCoord_of_torseForming S2 hdim hVt htft) fun p u ↦ ?_
  have hdk := mvfderiv_k_eq_of_torseForming_vertical
    ((isVerticalPotential_toAssociatedStructure_iff (coneBMetric S2) Vtilde ktilde).2 hVt) htft p u
  have hγ := generatingForm_associated_eq_zero_of_torseForming_yamabe
    (by simp [coneBMetric_halfDim S2 hdim]) hVt htft hsolt p
  rw [hγ, LinearMap.zero_apply, mul_zero, add_zero, toAssociatedStructure_η] at hdk
  exact hdk

/-! ### 2. Explicit Vertical Concircular Potentials and Yamabe Almost Solitons -/

/-- The canonical vertical potential `V = c t ξ` on the warped cone `coneBMetric S2` (L894). -/
def conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) (p : PosReal × N) :
    TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  (c * p.1.1) • (coneBMetric S2).ξ p

theorem conePotential_def (S2 : Manifold.NordenStructure JF N) (c : ℝ) (p : PosReal × N) :
    conePotential S2 c p = (c * p.1.1) • (coneBMetric S2).ξ p := by rfl

@[simp] theorem conePotential_apply (S2 : Manifold.NordenStructure JF N) (c : ℝ)
    (p : PosReal × N) :
    conePotential S2 c p = (c * p.1.1) • (coneBMetric S2).ξ p := by rfl

/-- Smoothness of the canonical vertical potential `conePotential S2 c = (c t) • ξ`. -/
theorem contMDiff_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞ (T% (conePotential S2 c)) :=
  ((contMDiff_const (c := c)).mul (contMDiff_coneCoord (JF := JF) (N := N))).smul_section
    (coneBMetric S2).contMDiff_ξ

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] in
/-- Smoothness of `coneSolitonFunc k' c` on `PosReal × N`. -/
theorem contMDiff_coneSolitonFunc (k' c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (coneSolitonFunc (N := N) k' c) := by
  have heq : coneSolitonFunc (N := N) k' c = fun p ↦ 2 / coneCoord p ^ 2 * (k' - 1) - c :=
    funext fun p ↦ by rw [coneSolitonFunc_apply, coneCoord_def]
  rw [heq]
  have ht2 : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (fun p : PosReal × N ↦ coneCoord p ^ 2) :=
    (contMDiff_coneCoord (JF := JF) (N := N)).pow 2
  have hdiv : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞
      (fun p : PosReal × N ↦ (2 : ℝ) / coneCoord p ^ 2) :=
    contMDiff_const.div₀ ht2 fun p ↦ pow_ne_zero 2 (coneCoord_ne_zero p)
  exact (hdiv.mul contMDiff_const).sub contMDiff_const

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] in
private lemma mdifferentiableAt_mul_coneCoord (c : ℝ) (p : PosReal × N) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) (fun q : PosReal × N ↦ c * q.1.1) p := by
  have heq : (fun q : PosReal × N ↦ c * q.1.1) = fun q ↦ c * coneCoord q :=
    funext fun q ↦ by rw [coneCoord_def]
  rw [heq]
  exact ((contMDiff_const (c := c)).mul
    (contMDiff_coneCoord (JF := JF) (N := N)) p).mdifferentiableAt (by simp)

private lemma mvfderiv_mul_coneCoord (S2 : Manifold.NordenStructure JF N) (c : ℝ) (p : PosReal × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : PosReal × N ↦ c * q.1.1) p u =
      c * (coneBMetric S2).η p u := by
  have heq : (fun q : PosReal × N ↦ c * q.1.1) = fun q ↦ c * coneCoord q :=
    funext fun q ↦ by rw [coneCoord_def]
  rw [heq]
  have h := TauCeti.mvfderiv_const_smul (I := 𝓘(ℝ, ℝ).prod JF)
    ((contMDiff_coneCoord (JF := JF) (N := N) p).mdifferentiableAt (by simp)) c
  have hu := congrArg (fun L ↦ L u) h
  simpa only [smul_eq_mul, smul_apply, mvfderiv_coneCoord_eq_η S2 p u] using hu

/-- For every nonzero constant `c`, `conePotential S2 c` is a vertical potential with scale
function `(t, y) ↦ c t`. -/
theorem isVerticalPotential_conePotential (S2 : Manifold.NordenStructure JF N) {c : ℝ}
    (hc : c ≠ 0) :
    IsVerticalPotential (coneBMetric S2) (conePotential S2 c) (fun p ↦ c * p.1.1) := by
  rw [isVerticalPotential_iff]
  exact ⟨mdifferentiableAt_mul_coneCoord c, fun p ↦ mul_ne_zero hc (posReal_ne_zero p.1),
    fun _ ↦ rfl⟩

/-- L896: `∇_u (c t ξ) = c u` on `coneBMetric S2`. -/
theorem cov_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) (p : PosReal × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).cov (conePotential S2 c) p u = c • u := by
  change (coneBMetric S2).cov (fun q ↦ (c * q.1.1) • (coneBMetric S2).ξ q) p u = c • u
  rw [cov_smul_ξ (coneBMetric S2) (mdifferentiableAt_mul_coneCoord c p) u,
    mvfderiv_mul_coneCoord S2 c p u, coneBMetric_cov_ξ S2 p u, (coneBMetric S2).φ_apply_φ,
    smul_smul, show c * p.1.1 * -(1 / p.1.1) = -c by field_simp [posReal_ne_zero p.1]]
  module

/-- L945: `∇̃_u (c t ξ) = c u` on `coneBMetric S2`. -/
theorem associatedCov_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) (p : PosReal × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).associatedCov (conePotential S2 c) p u = c • u := by
  change (coneBMetric S2).associatedCov (fun q ↦ (c * q.1.1) • (coneBMetric S2).ξ q) p u = c • u
  rw [associatedCov_smul_ξ (coneBMetric S2) (mdifferentiableAt_mul_coneCoord c p) u,
    mvfderiv_mul_coneCoord S2 c p u, coneBMetric_associatedCov_ξ S2 p u,
    (coneBMetric S2).φ_apply_φ, smul_smul,
    show c * p.1.1 * -(1 / p.1.1) = -c by field_simp [posReal_ne_zero p.1]]
  module

/-- L898: `conePotential S2 c` is concircular with conformal scalar `c` for `∇`. -/
theorem isConcircularField_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) :
    IsConcircularField (coneBMetric S2) (conePotential S2 c) (fun _ ↦ c) := by
  rw [isConcircularField_iff]
  exact cov_conePotential S2 c

/-- L898: `conePotential S2 1` is concurrent for `∇`. -/
theorem isConcurrentField_conePotential_one (S2 : Manifold.NordenStructure JF N) :
    IsConcurrentField (coneBMetric S2) (conePotential S2 1) := by
  rw [isConcurrentField_iff]
  intro p u
  rw [cov_conePotential S2 1 p u, one_smul]

/-- L899: `conePotential S2 c` is torqued (with zero generating `1`-form) for `∇`. -/
theorem isTorquedField_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) :
    IsTorquedField (coneBMetric S2) (conePotential S2 c) (fun _ ↦ c) 0 :=
  (isConcircularField_conePotential S2 c).isTorquedField

/-- L947: `conePotential S2 c` is concircular with conformal scalar `c` for `∇̃`. -/
theorem isConcircularField_associated_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) :
    IsConcircularField (coneBMetric S2).toAssociatedStructure
      (conePotential S2 c) (fun _ ↦ c) := by
  rw [isConcircularField_iff]
  intro p u
  rw [toAssociatedStructure_cov]
  exact associatedCov_conePotential S2 c p u

/-- L947: `conePotential S2 1` is concurrent for `∇̃`. -/
theorem isConcurrentField_associated_conePotential_one (S2 : Manifold.NordenStructure JF N) :
    IsConcurrentField (coneBMetric S2).toAssociatedStructure (conePotential S2 1) := by
  rw [isConcurrentField_iff]
  intro p u
  rw [toAssociatedStructure_cov, associatedCov_conePotential S2 1 p u, one_smul]

/-- L948: `conePotential S2 c` is torqued (with zero generating `1`-form) for `∇̃`. -/
theorem isTorquedField_associated_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) :
    IsTorquedField (coneBMetric S2).toAssociatedStructure (conePotential S2 c) (fun _ ↦ c) 0 :=
  (isConcircularField_associated_conePotential S2 c).isTorquedField

/-- `\eqref{Lg=2cg}` (L883): `(𝓛_{c t ξ} g)(u, v) = 2 c g(u, v)` on `coneBMetric S2`. -/
theorem lieDerivMetric_conePotential (S2 : Manifold.NordenStructure JF N) (c : ℝ) (p : PosReal × N)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).metric.lieDerivMetric (coneBMetric S2).cov (conePotential S2 c) p u v =
      2 * c * (coneBMetric S2).metric p u v := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, cov_conePotential, cov_conePotential]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- `\eqref{Lg=2cg2}` (L934): `(𝓛_{c̃ t ξ} g̃)(u, v) = 2 c̃ g̃(u, v)` on `coneBMetric S2`. -/
theorem lieDerivAssociatedMetric_conePotential (S2 : Manifold.NordenStructure JF N) (ctilde : ℝ)
    (p : PosReal × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).associatedMetric.lieDerivMetric (coneBMetric S2).associatedCov
        (conePotential S2 ctilde) p u v =
      2 * ctilde * (coneBMetric S2).associatedMetric p u v := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, associatedCov_conePotential,
    associatedCov_conePotential]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- `\eqref{lm}` (L888–890): when `S2` has constant sectional curvature `k'`,
`(g; c t ξ, (2 / t²)(k' - 1) - c)` is a Yamabe almost soliton on `coneBMetric S2`. -/
theorem isYamabeAlmostSoliton_conePotential [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2) {k' : ℝ}
    (hsec : HasConstSectionalCurvature S2 k') (c : ℝ) :
    IsYamabeAlmostSoliton (coneBMetric S2).metric (conePotential S2 c)
      (coneSolitonFunc k' c) := by
  rw [isYamabeAlmostSoliton_metric_iff]
  intro p u v
  rw [lieDerivMetric_conePotential,
    coneBMetric_scalarCurvature_of_hasConstSectionalCurvature S2 hdim hsec p, coneSolitonFunc_apply]
  ring

/-- `\eqref{lm2}` (L939–942): when the associated Norden structure `S2.toAssociatedStructure` has
constant sectional curvature `k̃'`, `(g̃; c̃ t ξ, (2 / t²)(k̃' - 1) - c̃)` is an associated Yamabe
almost soliton on `coneBMetric S2`. -/
theorem isYamabeAlmostSoliton_associated_conePotential [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2) {ktilde : ℝ}
    (hsect : HasConstSectionalCurvature S2.toAssociatedStructure ktilde) (ctilde : ℝ) :
    IsYamabeAlmostSoliton (coneBMetric S2).associatedMetric (conePotential S2 ctilde)
      (coneSolitonFunc ktilde ctilde) := by
  rw [isYamabeAlmostSoliton_associatedMetric_iff]
  intro p u v
  rw [lieDerivAssociatedMetric_conePotential,
    coneBMetric_associatedScalarCurvature_of_twin_hasConstSectionalCurvature S2 hdim hsect p,
    coneSolitonFunc_apply]
  ring

/-- L888–950: on every Kähler–Norden (`𝒲₀`) 3-dimensional warped cone `coneBMetric S2`, the
explicit potentials `c t ξ` and `c̃ t ξ` form a pair of associated Yamabe almost solitons with
soliton functions `λ = -2 / t² - c` and `λ̃ = -2 / t² - c̃`. -/
theorem isAssociatedYamabeAlmostSolitonPair_of_isW0 [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) (c ctilde : ℝ) :
    IsAssociatedYamabeAlmostSolitonPair (coneBMetric S2)
      (conePotential S2 c) (fun p ↦ -(2 / p.1.1 ^ 2) - c)
      (conePotential S2 ctilde) (fun p ↦ -(2 / p.1.1 ^ 2) - ctilde) := by
  have h1 : (fun p : PosReal × N ↦ -(2 / p.1.1 ^ 2) - c) = coneSolitonFunc 0 c := by
    ext p; rw [coneSolitonFunc_apply]; ring
  have h2 : (fun p : PosReal × N ↦ -(2 / p.1.1 ^ 2) - ctilde) = coneSolitonFunc 0 ctilde := by
    ext p; rw [coneSolitonFunc_apply]; ring
  rw [isAssociatedYamabeAlmostSolitonPair_iff, h1, h2]
  exact ⟨isYamabeAlmostSoliton_conePotential S2 hdim
      (hasConstSectionalCurvature_zero_of_isW0_of_dim_two S2 hdim hK) c,
    isYamabeAlmostSoliton_associated_conePotential S2 hdim
      (toAssociatedStructure_hasConstSectionalCurvature_zero_of_isW0_of_dim_two S2 hdim hK)
      ctilde⟩

/-- L888–950: on every 3-dimensional warped cone `coneBMetric S2` in class `𝓕₅`, the explicit
potentials `c t ξ` and `c̃ t ξ` form a pair of associated Yamabe almost solitons with soliton
functions `λ = -2 / t² - c` and `λ̃ = -2 / t² - c̃`. -/
theorem isAssociatedYamabeAlmostSolitonPair_of_isF5 [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (h5 : (coneBMetric S2).IsF5) (c ctilde : ℝ) :
    IsAssociatedYamabeAlmostSolitonPair (coneBMetric S2)
      (conePotential S2 c) (fun p ↦ -(2 / p.1.1 ^ 2) - c)
      (conePotential S2 ctilde) (fun p ↦ -(2 / p.1.1 ^ 2) - ctilde) :=
  isAssociatedYamabeAlmostSolitonPair_of_isW0 S2 hdim
    ((coneBMetric_isF5_iff S2 hdim).mp h5) c ctilde

end GeneralConeSolitons

end Papers.arxiv_2305_17508

end
