module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Galloway, "A note on null
   distance and causality encoding", arXiv:2306.17128 (v1), https://arxiv.org/abs/2306.17128v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17128.Defs
public import PaperLib.Geometry.Lorentzian.CauchyHorizon
public import PaperLib.Geometry.Lorentzian.OpenSpacetime
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Lorentzian.CauchyHorizonSlice
import PaperLib.Geometry.Lorentzian.HalfInextendibleCurve
import PaperLib.Geometry.Lorentzian.LipschitzProduct
import PaperLib.Geometry.Lorentzian.NullCausalityEncoding
import PaperLib.Geometry.Lorentzian.NullDistanceTopology
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# General-Dimension Punctured Minkowski Examples

Formalizes the `(1 + n)`-dimensional (`n ≥ 1`) punctured Minkowski space examples from Galloway's
note (`main.tex`, `arXiv:2306.17128v1`, lines 364–365):

* `Papers.arxiv_2306_17128.puncturedMinkowski_slice_isFutureCausallyComplete_not_isFutureCauchy`:
  on `M = (EuclideanSpace ℝ (Fin n) × ℝ) \ {(0, 1)}` (`n ≥ 1`), every time slice `t = t₀ < 1` is
  future causally complete, yet not future Cauchy.
* `Papers.arxiv_2306_17128.puncturedMinkowski_hyperboloid_isFutureCausallyComplete_neither`:
  on `M = (EuclideanSpace ℝ (Fin n) × ℝ) \ {(0, 1)}` (`n ≥ 1`), for every `a ∈ (0, 1)`, the
  hyperboloid `t = √(a² + ∑ i, (x i)²)` is future causally complete, yet neither future nor past
  Cauchy.

## Source correspondence

* `main.tex` (`arXiv:2306.17128v1`, lines 364–365):
  - Time slices `t = t₀ < 1`:
    `puncturedMinkowski_slice_isFutureCausallyComplete_not_isFutureCauchy`.
  - Hyperboloids `t = √(a² + ∑_i (x^i)²)`, `a ∈ (0, 1)`:
    `puncturedMinkowski_hyperboloid_isFutureCausallyComplete_neither`.
-/

public section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2306_17128

open Manifold PaperLib.Geometry.Lorentzian TauCeti TauCeti.Manifold

section PuncturedMinkowskiGeneral

/-! ### 1. Euclidean Riemannian Distance and `(1 + n)`-Minkowski Causality Helpers -/

private theorem euclideanSpace_single_norm {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

private theorem preconnectedSpace_compl_singleton_euclidean {n : ℕ} (hn : 1 ≤ n)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    PreconnectedSpace
      (⟨({p} : Set (EuclideanSpace ℝ (Fin n) × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩ :
        Opens (EuclideanSpace ℝ (Fin n) × ℝ)) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_self]
    exact_mod_cast (by omega : 1 < n + 1)
  exact Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank hrank p).isPreconnected

private theorem isCompact_preimage_open_prod {E : Type*} [TopologicalSpace E]
    {U : Opens (E × ℝ)} {K₀ : Set (E × ℝ)} (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ (U : Set (E × ℝ))) :
    IsCompact ((Subtype.val : U → E × ℝ) ⁻¹' K₀) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
    show (Subtype.val : U → E × ℝ) '' (Subtype.val ⁻¹' K₀) = K₀ from
      Set.ext fun z ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨⟨z, hsub hz⟩, hz, rfl⟩⟩]
  exact hK₀

private theorem riemannianMetricVectorSpace_ofLE_inner_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    (((riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner x) v v =
      ‖NormedSpace.fromTangentSpace x v‖ ^ 2 := by
  rw [ContMDiffRiemannianMetric.ofLE_inner,
    ← ContMDiffRiemannianMetric.norm_sq (riemannianMetricVectorSpace E),
    norm_tangentSpace_vectorSpace]

private theorem euclidean_withMetric_dist_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    let _ : MetricSpace (WithMetric g_E) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (WithMetric g_E)
    dist (WithMetric.toWithMetric g_E x) (WithMetric.toWithMetric g_E y) = dist x y := by
  intro E g_E _
  have hed_le : edist x y ≤
      riemannianEDist 𝓘(ℝ, E) (WithMetric.toWithMetric g_E x) (WithMetric.toWithMetric g_E y) := by
    let f : WithMetric g_E → E := WithMetric.ofWithMetric
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := WithMetric.contMDiff_ofWithMetric
    have hC : ∀ (z : WithMetric g_E) (v : TangentSpace 𝓘(ℝ, E) z),
        ‖mvfderiv 𝓘(ℝ, E) f z v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := fun z v ↦ by
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hmv : mvfderiv 𝓘(ℝ, E) f z v = (v : E) :=
        WithMetric.mfderiv_ofWithMetric_apply (g := g_E) z v
      have hmf : NormedSpace.fromTangentSpace z.ofWithMetric
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z v) = (v : E) :=
        WithMetric.mfderiv_ofWithMetric_apply (g := g_E) z v
      rw [hmv]
      conv_rhs =>
        rw [norm_eq_sqrt_real_inner, WithMetric.inner_def (g := g_E) z v v,
          riemannianMetricVectorSpace_ofLE_inner_norm_sq, Real.sqrt_sq (norm_nonneg _), hmf]
    have hkey := TauCeti.Manifold.edist_le_mul_riemannianEDist hf one_ne_zero hC
      (WithMetric.toWithMetric g_E x) (WithMetric.toWithMetric g_E y)
    simpa only [f, WithMetric.ofWithMetric_toWithMetric, ENNReal.coe_one, one_mul] using hkey
  have hle_ed :
      riemannianEDist 𝓘(ℝ, E) (WithMetric.toWithMetric g_E x) (WithMetric.toWithMetric g_E y) ≤
        edist x y := by
    let γ₀ : ℝ → E := fun t ↦ x + t • (y - x)
    let γ : ℝ → WithMetric g_E := WithMetric.toWithMetric g_E ∘ γ₀
    have hγ₀_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ₀ (Icc 0 1) :=
      (contMDiffOn_iff_contDiffOn.mpr
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn).of_le le_top
    have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) :=
      (WithMetric.contMDiff_toWithMetric.of_le le_top).comp_contMDiffOn hγ₀_sm
    have hlen := riemannianEDist_le_pathELength (x := WithMetric.toWithMetric g_E x)
      (y := WithMetric.toWithMetric g_E y) hγ_sm
      (by simp [γ, γ₀]) (by simp [γ, γ₀, add_sub_cancel]) zero_le_one
    refine hlen.trans_eq ?_
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    have hed : edist x y = ∫⁻ _ in Icc (0 : ℝ) 1, ‖y - x‖ₑ := by
      simp [edist_comm x y, eDist_eq_eNorm_sub]
    rw [hed]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hv_norm : ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1‖ₑ =
        ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ (Icc 0 1) t 1‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      have hfun : WithMetric.ofWithMetric ∘ γ = γ₀ := funext fun s ↦ by simp [γ]
      have hcomp_clm := mfderivWithin_comp (u := (univ : Set (WithMetric g_E))) t
        (WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero _).mdifferentiableWithinAt
        (hγ_sm.mdifferentiableOn one_ne_zero t ht) (subset_univ _)
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht))
      rw [hfun, mfderivWithin_univ] at hcomp_clm
      have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1) =
          mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ (Icc 0 1) t 1 := by
        simpa only [ContinuousLinearMap.comp_apply] using congrArg (· 1) hcomp_clm.symm
      rw [norm_eq_sqrt_real_inner, WithMetric.inner_def (g := g_E) (γ t) _ _,
        riemannianMetricVectorSpace_ofLE_inner_norm_sq, Real.sqrt_sq (norm_nonneg _),
        hcomp, norm_tangentSpace_vectorSpace]
      rfl
    rw [hv_norm, ← ofReal_norm, ← ofReal_norm]
    congr 1
    rw [norm_tangentSpace_vectorSpace, mfderivWithin_eq_fderivWithin]
    have hderiv : fderivWithin ℝ γ₀ (Icc 0 1) t 1 = y - x := by
      have hd_γ₀ : HasDerivAt γ₀ (y - x) t := by
        simpa only [one_smul, zero_add] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
      exact hd_γ₀.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    change ‖fderivWithin ℝ γ₀ (Icc 0 1) t 1‖ = ‖y - x‖
    rw [hderiv]
  have hed_eq :
      riemannianEDist 𝓘(ℝ, E) (WithMetric.toWithMetric g_E x) (WithMetric.toWithMetric g_E y) =
        edist x y := le_antisymm hle_ed hed_le
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist 𝓘(ℝ, E), hed_eq, ← dist_edist]

private theorem euclidean_withMetric_completeSpace {n : ℕ} :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    let _ : MetricSpace (WithMetric g_E) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (WithMetric g_E)
    CompleteSpace (WithMetric g_E) := by
  intro E g_E _
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_E : CauchySeq (fun k ↦ (u k).ofWithMetric) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun j hj k hk ↦ by
        have h := hN j hj k hk
        rw [← WithMetric.toWithMetric_ofWithMetric g_E (u j),
          ← WithMetric.toWithMetric_ofWithMetric g_E (u k),
          euclidean_withMetric_dist_eq] at h
        exact h⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_E
  refine ⟨WithMetric.toWithMetric g_E L, ?_⟩
  simpa only [Function.comp_def, WithMetric.toWithMetric_ofWithMetric] using
    (WithMetric.continuous_toWithMetric (g := g_E)).continuousAt.tendsto.comp hL

private theorem lipCausalLe_euclidean_lorentzProd_iff {n : ℕ}
    (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    LipCausalLe (lorentzProdTimeOrientation g_E) p q ↔ ‖q.1 - p.1‖ ≤ q.2 - p.2 := by
  intro E g_E
  let _ : MetricSpace (WithMetric g_E) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (WithMetric g_E)
  have hcomp : CompleteSpace (WithMetric g_E) := euclidean_withMetric_completeSpace
  have hiff := lipCausalLe_lorentzProd_iff g_E hcomp p.1 q.1 p.2 q.2
  dsimp only at hiff
  rw [Prod.mk.eta, Prod.mk.eta, euclidean_withMetric_dist_eq, dist_eq_norm'] at hiff
  exact hiff

private theorem isFutureInextendible_open_lorentzProd_of_smooth {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin n) × ℝ)) {q : U}
    {γ₁ : ℝ → EuclideanSpace ℝ (Fin n)} {γ₂ : ℝ → ℝ}
    {v₁ : ℝ → EuclideanSpace ℝ (Fin n)} {v₂ : ℝ → ℝ}
    (h0 : (γ₁ 0, γ₂ 0) = (q : EuclideanSpace ℝ (Fin n) × ℝ))
    (hsm₁ : ContDiffOn ℝ ∞ γ₁ (Ici 0)) (hsm₂ : ContDiffOn ℝ ∞ γ₂ (Ici 0))
    (hmem : ∀ r ≥ 0, (γ₁ r, γ₂ r) ∈ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)))
    (hd₁ : ∀ r ≥ 0, HasDerivAt γ₁ (v₁ r) r) (hd₂ : ∀ r ≥ 0, HasDerivAt γ₂ (v₂ r) r)
    (hvel : ∀ r ≥ 0, ‖v₁ r‖ ^ 2 ≤ (v₂ r) ^ 2 ∧ 0 < v₂ r)
    (hinext : ¬ ∃ p : U, Tendsto (fun r ↦ (γ₁ r, γ₂ r)) atTop
      (𝓝 (p : EuclideanSpace ℝ (Fin n) × ℝ))) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    IsFutureInextendibleLipCausalFrom
      (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U)
      q (fun r ↦ if hr : 0 ≤ r then ⟨(γ₁ r, γ₂ r), hmem r hr⟩ else q) := by
  intro E g_E
  let γ₀ : ℝ → E × ℝ := fun r ↦ (γ₁ r, γ₂ r)
  let γ : ℝ → U := fun r ↦ if hr : 0 ≤ r then ⟨γ₀ r, hmem r hr⟩ else q
  have hγ_eq : EqOn (Subtype.val ∘ γ) γ₀ (Ici 0) := fun r hr ↦ by
    dsimp only [Function.comp_apply, γ]; split_ifs with h <;> [rfl; exact absurd (mem_Ici.mp hr) h]
  have hγ0 : γ 0 = q := Subtype.ext <| by
    dsimp only [γ]; split_ifs with h <;> [exact h0; exact absurd le_rfl h]
  refine (isFutureInextendibleLipCausalFrom_iff _ _ _).mpr ⟨hγ0, fun a b ha hab ↦ ?_, ?_⟩
  · rw [isLipFutureCausalCurveOn_restrictOpen_iff]
    have hsm₁_cc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ₁ (Icc a b) :=
      contMDiffOn_iff_contDiffOn.mpr (hsm₁.mono fun r hr ↦ ha.trans hr.1)
    have hsm₂_cc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ₂ (Icc a b) :=
      contMDiffOn_iff_contDiffOn.mpr (hsm₂.mono fun r hr ↦ ha.trans hr.1)
    have hsm_X : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ γ₀ (Icc a b) :=
      hsm₁_cc.prodMk hsm₂_cc
    have heq_ab : EqOn (Subtype.val ∘ γ) γ₀ (Icc a b) := fun s hs ↦ hγ_eq (ha.trans hs.1)
    refine ((IsFutureCausalCurveOn.of_contMDiffOn hab hsm_X fun t ht ↦ ?_).congr
      heq_ab).isLipFutureCausalCurveOn
    have htnn : 0 ≤ t := ha.trans ht.1
    have hmd_X : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) γ₀ (Icc a b) t :=
      hsm_X.mdifferentiableOn (by simp) t ht
    rw [isFutureCausalVector_lorentzProd_iff]
    have hcv₁ :
        NormedSpace.fromTangentSpace (γ₀ t).1
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (γ₀ t)
            (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) γ₀ (Icc a b) t)).1 = v₁ t := by
      have hmap := curveVelocityWithin_map (hasMFDerivAt_fst (γ₀ t)).mdifferentiableAt
        (uniqueDiffOn_Icc hab t ht) hmd_X
      rw [mfderiv_fst] at hmap
      have h1 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (γ₀ t)
          (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) γ₀ (Icc a b) t)).1 =
          curveVelocityWithin 𝓘(ℝ, E) (Prod.fst ∘ γ₀) (Icc a b) t := by
        rw [hmap, tangentSpaceProdEquiv_apply]; rfl
      rw [h1, curveVelocityWithin_eq_derivWithin]
      change derivWithin (Prod.fst ∘ γ₀) (Icc a b) t = v₁ t
      exact (hd₁ t htnn).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    have hcv₂ :
        NormedSpace.fromTangentSpace (γ₀ t).2
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (γ₀ t)
            (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) γ₀ (Icc a b) t)).2 = v₂ t := by
      have hmap := curveVelocityWithin_map (hasMFDerivAt_snd (γ₀ t)).mdifferentiableAt
        (uniqueDiffOn_Icc hab t ht) hmd_X
      rw [mfderiv_snd] at hmap
      have h2 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (γ₀ t)
          (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) γ₀ (Icc a b) t)).2 =
          curveVelocityWithin 𝓘(ℝ, ℝ) (Prod.snd ∘ γ₀) (Icc a b) t := by
        rw [hmap, tangentSpaceProdEquiv_apply]; rfl
      rw [h2, curveVelocityWithin_eq_derivWithin]
      change derivWithin (Prod.snd ∘ γ₀) (Icc a b) t = v₂ t
      exact (hd₂ t htnn).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    rw [riemannianMetricVectorSpace_ofLE_inner_norm_sq, hcv₁, hcv₂]
    exact hvel t htnn
  · rintro ⟨p, hp⟩
    have hp_X : Tendsto (Subtype.val ∘ γ) atTop (𝓝 (p : E × ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hp
    exact hinext ⟨p, hp_X.congr' (eventually_atTop.mpr ⟨0, fun r hr ↦ hγ_eq hr⟩)⟩

private theorem isPastInextendible_open_lorentzProd_of_smooth {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin n) × ℝ)) {q : U}
    {η₁ : ℝ → EuclideanSpace ℝ (Fin n)} {η₂ : ℝ → ℝ}
    {v₁ : ℝ → EuclideanSpace ℝ (Fin n)} {v₂ : ℝ → ℝ}
    (h0 : (η₁ 0, η₂ 0) = (q : EuclideanSpace ℝ (Fin n) × ℝ))
    (hsm₁ : ContDiffOn ℝ ∞ η₁ (Ici 0)) (hsm₂ : ContDiffOn ℝ ∞ η₂ (Ici 0))
    (hmem : ∀ r ≥ 0, (η₁ r, η₂ r) ∈ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)))
    (hd₁ : ∀ r ≥ 0, HasDerivAt η₁ (v₁ r) r) (hd₂ : ∀ r ≥ 0, HasDerivAt η₂ (v₂ r) r)
    (hvel : ∀ r ≥ 0, ‖v₁ r‖ ^ 2 ≤ (v₂ r) ^ 2 ∧ v₂ r < 0)
    (hinext : ¬ ∃ p : U, Tendsto (fun r ↦ (η₁ r, η₂ r)) atTop
      (𝓝 (p : EuclideanSpace ℝ (Fin n) × ℝ))) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    IsPastInextendibleLipCausalFrom
      (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U)
      q (fun r ↦ if hr : 0 ≤ r then ⟨(η₁ r, η₂ r), hmem r hr⟩ else q) := by
  intro E g_E
  let η₀ : ℝ → E × ℝ := fun r ↦ (η₁ r, η₂ r)
  let η : ℝ → U := fun r ↦ if hr : 0 ≤ r then ⟨η₀ r, hmem r hr⟩ else q
  have hη_eq : EqOn (Subtype.val ∘ η) η₀ (Ici 0) := fun r hr ↦ by
    dsimp only [Function.comp_apply, η]; split_ifs with h <;> [rfl; exact absurd (mem_Ici.mp hr) h]
  have hη0 : η 0 = q := Subtype.ext <| by
    dsimp only [η]; split_ifs with h <;> [exact h0; exact absurd le_rfl h]
  rw [isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation,
    isFutureInextendibleLipCausalFrom_iff]
  refine ⟨hη0, fun a b ha hab ↦ ?_, ?_⟩
  · rw [← restrictOpenTimeOrientation_reverseTimeOrientation,
      isLipFutureCausalCurveOn_restrictOpen_iff]
    have hsm₁_cc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ η₁ (Icc a b) :=
      contMDiffOn_iff_contDiffOn.mpr (hsm₁.mono fun r hr ↦ ha.trans hr.1)
    have hsm₂_cc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ η₂ (Icc a b) :=
      contMDiffOn_iff_contDiffOn.mpr (hsm₂.mono fun r hr ↦ ha.trans hr.1)
    have hsm_X : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ η₀ (Icc a b) :=
      hsm₁_cc.prodMk hsm₂_cc
    have heq_ab : EqOn (Subtype.val ∘ η) η₀ (Icc a b) := fun s hs ↦ hη_eq (ha.trans hs.1)
    refine ((IsFutureCausalCurveOn.of_contMDiffOn hab hsm_X fun t ht ↦ ?_).congr
      heq_ab).isLipFutureCausalCurveOn
    have htnn : 0 ≤ t := ha.trans ht.1
    have hmd_X : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) η₀ (Icc a b) t :=
      hsm_X.mdifferentiableOn (by simp) t ht
    rw [isFutureCausalVector_reverseTimeOrientation_iff, isFutureCausalVector_lorentzProd_iff,
      map_neg]
    have hcv₁ :
        NormedSpace.fromTangentSpace (η₀ t).1
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (η₀ t)
            (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) η₀ (Icc a b) t)).1 = v₁ t := by
      have hmap := curveVelocityWithin_map (hasMFDerivAt_fst (η₀ t)).mdifferentiableAt
        (uniqueDiffOn_Icc hab t ht) hmd_X
      rw [mfderiv_fst] at hmap
      have h1 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (η₀ t)
          (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) η₀ (Icc a b) t)).1 =
          curveVelocityWithin 𝓘(ℝ, E) (Prod.fst ∘ η₀) (Icc a b) t := by
        rw [hmap, tangentSpaceProdEquiv_apply]; rfl
      rw [h1, curveVelocityWithin_eq_derivWithin]
      change derivWithin (Prod.fst ∘ η₀) (Icc a b) t = v₁ t
      exact (hd₁ t htnn).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    have hcv₂ :
        NormedSpace.fromTangentSpace (η₀ t).2
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (η₀ t)
            (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) η₀ (Icc a b) t)).2 = v₂ t := by
      have hmap := curveVelocityWithin_map (hasMFDerivAt_snd (η₀ t)).mdifferentiableAt
        (uniqueDiffOn_Icc hab t ht) hmd_X
      rw [mfderiv_snd] at hmap
      have h2 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℝ)) (η₀ t)
          (curveVelocityWithin (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) η₀ (Icc a b) t)).2 =
          curveVelocityWithin 𝓘(ℝ, ℝ) (Prod.snd ∘ η₀) (Icc a b) t := by
        rw [hmap, tangentSpaceProdEquiv_apply]; rfl
      rw [h2, curveVelocityWithin_eq_derivWithin]
      change derivWithin (Prod.snd ∘ η₀) (Icc a b) t = v₂ t
      exact (hd₂ t htnn).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    simp only [Prod.fst_neg, Prod.snd_neg, map_neg, neg_apply, neg_neg]
    rw [riemannianMetricVectorSpace_ofLE_inner_norm_sq, hcv₁, hcv₂]
    obtain ⟨hcone, hneg⟩ := hvel t htnn
    exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨p, hp⟩
    have hp_X : Tendsto (Subtype.val ∘ η) atTop (𝓝 (p : E × ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hp
    exact hinext ⟨p, hp_X.congr' (eventually_atTop.mpr ⟨0, fun r hr ↦ hη_eq hr⟩)⟩

private theorem not_mem_futureCauchyDev_punctured01_e0 {n : ℕ} (hn : 1 ≤ n)
    (U : Opens (EuclideanSpace ℝ (Fin n) × ℝ))
    {S : Set U}
    (hU : (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)) =
      ({((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))} : Set (EuclideanSpace ℝ (Fin n) × ℝ))ᶜ)
    (hq_mem : ((EuclideanSpace.single ⟨0, hn⟩ 1 : EuclideanSpace ℝ (Fin n)), (2 : ℝ)) ∈
      (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)))
    (hS : ∀ r ≥ 0,
      (⟨(Real.exp (-r) • (EuclideanSpace.single ⟨0, hn⟩ 1 : EuclideanSpace ℝ (Fin n)),
          1 + Real.exp (-r)), by
        change (Real.exp (-r) • (EuclideanSpace.single ⟨0, hn⟩ 1 : EuclideanSpace ℝ (Fin n)),
            1 + Real.exp (-r)) ∈ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ))
        rw [hU]; intro h01
        have h2 := congrArg Prod.snd h01
        dsimp only at h2
        linarith [Real.exp_pos (-r)]⟩ : U) ∉ S) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    (⟨(EuclideanSpace.single ⟨0, hn⟩ 1, 2), hq_mem⟩ : U) ∉
      futureCauchyDev (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U) S := by
  intro E g_E
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := euclideanSpace_single_norm ⟨0, hn⟩
  let q : U := ⟨(e₀, 2), hq_mem⟩
  let η₁ : ℝ → E := fun r ↦ Real.exp (-r) • e₀
  let η₂ : ℝ → ℝ := fun r ↦ 1 + Real.exp (-r)
  have hmem : ∀ r ≥ 0, (η₁ r, η₂ r) ∈ (U : Set (E × ℝ)) := fun r _ ↦ by
    rw [hU, mem_compl_iff, mem_singleton_iff]
    intro h01
    have h2 := congrArg Prod.snd h01
    dsimp only [η₂] at h2
    linarith [Real.exp_pos (-r)]
  have hsm₁ : ContDiffOn ℝ ∞ η₁ (Ici 0) :=
    ((Real.contDiff_exp.comp contDiff_neg).smul contDiff_const).contDiffOn
  have hsm₂ : ContDiffOn ℝ ∞ η₂ (Ici 0) :=
    (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  have hd_exp : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := fun r ↦ by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg r).exp
  have hd₁ : ∀ r ≥ 0, HasDerivAt η₁ (-Real.exp (-r) • e₀) r := fun r _ ↦
    (hd_exp r).smul_const e₀
  have hd₂ : ∀ r ≥ 0, HasDerivAt η₂ (-Real.exp (-r)) r := fun r _ ↦
    (hd_exp r).const_add 1
  have hvel : ∀ r ≥ 0, ‖-Real.exp (-r) • e₀‖ ^ 2 ≤ (-Real.exp (-r)) ^ 2 ∧ -Real.exp (-r) < 0 :=
    fun r _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos (-r)), he₀_norm, mul_one]
      exact ⟨by ring_nf; exact le_rfl, neg_lt_zero.mpr (Real.exp_pos (-r))⟩
  have hinext : ¬ ∃ p : U, Tendsto (fun r ↦ (η₁ r, η₂ r)) atTop (𝓝 (p : E × ℝ)) := by
    rintro ⟨p, hp⟩
    have he := Real.tendsto_exp_neg_atTop_nhds_zero
    have h01 : Tendsto (fun r ↦ (η₁ r, η₂ r)) atTop (𝓝 ((0 : E), (1 : ℝ))) := by
      have ht₁ : Tendsto η₁ atTop (𝓝 (0 : E)) := by
        simpa only [zero_smul] using he.smul_const e₀
      have ht₂ : Tendsto η₂ atTop (𝓝 (1 : ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add he
      exact ht₁.prodMk_nhds ht₂
    have hp_eq := tendsto_nhds_unique hp h01
    have hp_mem := p.2
    change (p : E × ℝ) ∈ (U : Set (E × ℝ)) at hp_mem
    rw [hU, mem_compl_iff, mem_singleton_iff] at hp_mem
    exact hp_mem hp_eq
  have hη := isPastInextendible_open_lorentzProd_of_smooth U (q := q)
    (by simp only [η₁, η₂, neg_zero, Real.exp_zero, one_smul]; norm_num; rfl)
    hsm₁ hsm₂ hmem hd₁ hd₂ hvel hinext
  intro hq_dev
  obtain ⟨r, hr_nn, hr_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hq_dev _ hη
  have hrmem : (⟨(η₁ r, η₂ r), hmem r hr_nn⟩ : U) ∈ S := by
    simpa only [hr_nn, ↓reduceDIte] using hr_S
  exact hS r hr_nn hrmem

private theorem mem_futureCauchyDev_open_prod_of_trap {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n) × ℝ)} [PreconnectedSpace U]
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf_cont : Continuous f)
    {p₀ : U} (hp₀_pos : 0 < f (p₀ : EuclideanSpace ℝ (Fin n) × ℝ))
    {K₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)))
    (htrap : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      let E := EuclideanSpace ℝ (Fin n)
      let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
        (riemannianMetricVectorSpace E).ofLE le_top
      LipCausalLe (lorentzProdTimeOrientation g_E) z (p₀ : E × ℝ) → 0 < f z → z ∈ K₀) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    p₀ ∈ futureCauchyDev (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U)
      {p : U | f (p : E × ℝ) = 0} := by
  intro E g_E
  have hg_U : IsLorentzianMetric n ((lorentzProdMetric g_E).restrictOpenTangentSpace U) := by
    have h :=
      isLorentzianMetric_restrictOpenTangentSpace (isLorentzianMetric_lorentzProdMetric g_E) U
    rwa [finrank_euclideanSpace_fin] at h
  have htime_U : IsTimeFunction (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U)
      (Prod.snd ∘ Subtype.val : U → ℝ) :=
    isTimeFunction_restrictOpen_comp
      (IsTemporalFunction.isTimeFunction (isLorentzianMetric_lorentzProdMetric g_E)
        (isTemporalFunction_lorentzProd_snd g_E)) U
  rw [mem_futureCauchyDev_iff]
  intro η hη
  by_contra hnone
  push Not at hnone
  have hη_pos : ∀ s ≥ 0, 0 < f (η s : E × ℝ) := fun s hs ↦ by
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn (fun r ↦ f (η r : E × ℝ)) (Icc 0 s) :=
      hf_cont.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (hη.continuousOn.mono Icc_subset_Ici_self))
    have h0 : f (η 0 : E × ℝ) = f (p₀ : E × ℝ) := by rw [hη.zero_eq]
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs hcont ⟨hle, h0 ▸ hp₀_pos.le⟩
    exact hnone r hr.1 hr0
  have hmaps : MapsTo η (Ici 0) (Subtype.val ⁻¹' K₀) := fun s hs ↦
    htrap (η s : E × ℝ) (lipCausalLe_subtypeVal (hη.zero_eq ▸ hη.lipCausalLe le_rfl hs))
      (hη_pos s hs)
  exact not_mapsTo_isCompact_of_isPastInextendibleLipCausalFrom hg_U htime_U
    (isCompact_preimage_open_prod hK₀ hK₀_sub) hη hmaps

private theorem mem_pastCauchyDev_open_prod_of_trap {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n) × ℝ)} [PreconnectedSpace U]
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf_cont : Continuous f)
    {p₀ : U} (hp₀_neg : f (p₀ : EuclideanSpace ℝ (Fin n) × ℝ) < 0)
    {K₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)))
    (htrap : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      let E := EuclideanSpace ℝ (Fin n)
      let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
        (riemannianMetricVectorSpace E).ofLE le_top
      LipCausalLe (lorentzProdTimeOrientation g_E) (p₀ : E × ℝ) z → f z < 0 → z ∈ K₀) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    p₀ ∈ pastCauchyDev (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U)
      {p : U | f (p : E × ℝ) = 0} := by
  intro E g_E
  have hg_U : IsLorentzianMetric n ((lorentzProdMetric g_E).restrictOpenTangentSpace U) := by
    have h :=
      isLorentzianMetric_restrictOpenTangentSpace (isLorentzianMetric_lorentzProdMetric g_E) U
    rwa [finrank_euclideanSpace_fin] at h
  have htime_U : IsTimeFunction (restrictOpenTimeOrientation (lorentzProdTimeOrientation g_E) U)
      (Prod.snd ∘ Subtype.val : U → ℝ) :=
    isTimeFunction_restrictOpen_comp
      (IsTemporalFunction.isTimeFunction (isLorentzianMetric_lorentzProdMetric g_E)
        (isTemporalFunction_lorentzProd_snd g_E)) U
  rw [mem_pastCauchyDev_iff]
  intro γ hγ
  by_contra hnone
  push Not at hnone
  have hγ_neg : ∀ s ≥ 0, f (γ s : E × ℝ) < 0 := fun s hs ↦ by
    by_contra hge
    push Not at hge
    have hcont : ContinuousOn (fun r ↦ f (γ r : E × ℝ)) (Icc 0 s) :=
      hf_cont.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self))
    have h0 : f (γ 0 : E × ℝ) = f (p₀ : E × ℝ) := by rw [hγ.zero_eq]
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs hcont ⟨h0 ▸ hp₀_neg.le, hge⟩
    exact hnone r hr.1 hr0
  have hmaps : MapsTo γ (Ici 0) (Subtype.val ⁻¹' K₀) := fun s hs ↦
    htrap (γ s : E × ℝ) (lipCausalLe_subtypeVal (hγ.zero_eq ▸ hγ.lipCausalLe le_rfl hs))
      (hγ_neg s hs)
  exact not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom hg_U htime_U
    (isCompact_preimage_open_prod hK₀ hK₀_sub) hγ hmaps

/-! ### 2. Punctured `(1 + n)`-Minkowski Slices and Hyperboloids -/

/-- On `(1 + n)`-dimensional Minkowski space punctured at `(0, 1)` (`n ≥ 1`), every horizontal
slice `t = t₀ < 1` is future causally complete, yet not future Cauchy (since `(e₀, 2) ∈ H⁺(S)`). -/
theorem puncturedMinkowski_slice_isFutureCausallyComplete_not_isFutureCauchy
    {n : ℕ} (hn : 1 ≤ n) {t₀ : ℝ} (ht₀ : t₀ < 1) :
    (let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    let τ_M := lorentzProdTimeOrientation g_E
    let U : Opens (E × ℝ) :=
      ⟨({((0 : E), (1 : ℝ))} : Set (E × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩
    let S : Set U := {p : U | (p : E × ℝ).2 = t₀}
    IsFutureCausallyComplete (restrictOpenTimeOrientation τ_M U) S ∧
      ¬ IsFutureCauchy (restrictOpenTimeOrientation τ_M U) S) := by
  intro E g_E τ_M U S
  let _ : PreconnectedSpace U := preconnectedSpace_compl_singleton_euclidean hn ((0 : E), (1 : ℝ))
  let τ_U := restrictOpenTimeOrientation τ_M U
  have hg_U : IsLorentzianMetric n ((lorentzProdMetric g_E).restrictOpenTangentSpace U) := by
    have h :=
      isLorentzianMetric_restrictOpenTangentSpace (isLorentzianMetric_lorentzProdMetric g_E) U
    rwa [finrank_euclideanSpace_fin] at h
  have htime_U : IsTimeFunction τ_U (Prod.snd ∘ Subtype.val : U → ℝ) :=
    isTimeFunction_restrictOpen_comp
      (IsTemporalFunction.isTimeFunction (isLorentzianMetric_lorentzProdMetric g_E)
        (isTemporalFunction_lorentzProd_snd g_E)) U
  have hS_cl : IsClosed S :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hS_ac : IsAcausalHypersurface τ_U S := isAcausalHypersurface_levelSet htime_U t₀
  refine ⟨(isFutureCausallyComplete_iff _ _).mpr ⟨hS_ac, fun p _ ↦ ?_⟩, fun hFut ↦ ?_⟩
  · rw [isCompact_closure_preimage_iff]
    let K₀ : Set (E × ℝ) := Metric.closedBall (p : E × ℝ).1 ((p : E × ℝ).2 - t₀) ×ˢ {t₀}
    have hK₀_cpct : IsCompact K₀ :=
      (isCompact_closedBall (p : E × ℝ).1 ((p : E × ℝ).2 - t₀)).prod isCompact_singleton
    have hK₀_cl : IsClosed K₀ := isClosed_closedBall.prod isClosed_singleton
    have h01_not : ((0 : E), (1 : ℝ)) ∉ K₀ := fun hmem ↦ ht₀.ne (mem_singleton_iff.mp hmem.2).symm
    let K_U : Set U := Subtype.val ⁻¹' K₀
    have hK_cpct : IsCompact K_U :=
      isCompact_preimage_open_prod hK₀_cpct fun _ hz hmem ↦ h01_not (hmem ▸ hz)
    have hK_cl : IsClosed K_U := hK₀_cl.preimage continuous_subtype_val
    have hsub : lipCausalPast τ_U p ∩ S ⊆ K_U := fun x ⟨hx_past, hx_S⟩ ↦ by
      have hle := (lipCausalLe_euclidean_lorentzProd_iff (x : E × ℝ) (p : E × ℝ)).mp
        (lipCausalLe_subtypeVal ((mem_lipCausalPast_iff _ _ _).mp hx_past))
      have hx2 : (x : E × ℝ).2 = t₀ := hx_S
      rw [hx2, norm_sub_rev] at hle
      exact ⟨hle, hx2⟩
    exact hK_cpct.of_isClosed_subset (isClosed_closure.inter hS_cl)
      (inter_subset_left.trans (closure_minimal hsub hK_cl))
  · let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := euclideanSpace_single_norm ⟨0, hn⟩
    have hq_mem : (e₀, (2 : ℝ)) ∈ (U : Set (E × ℝ)) := by
      simp only [U, Opens.coe_mk, mem_compl_iff, mem_singleton_iff, Prod.ext_iff]
      intro ⟨_, h2⟩; norm_num at h2
    let q : U := ⟨(e₀, 2), hq_mem⟩
    have hq_cl : q ∈ closure (futureCauchyDev τ_U S) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ_pos
      let ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hqε_mem : ((1 + ε) • e₀, (2 : ℝ)) ∈ (U : Set (E × ℝ)) := by
        simp only [U, Opens.coe_mk, mem_compl_iff, mem_singleton_iff, Prod.ext_iff]
        intro ⟨_, h2⟩; norm_num at h2
      let qε : U := ⟨((1 + ε) • e₀, 2), hqε_mem⟩
      let K₀ : Set (E × ℝ) :=
        (Metric.closedBall ((1 + ε) • e₀) (2 - t₀) ×ˢ Icc t₀ 2) ∩
          {z : E × ℝ | z.2 - inner ℝ z.1 e₀ ≤ 1 - ε}
      have hK₀ : IsCompact K₀ :=
        ((isCompact_closedBall ((1 + ε) • e₀) (2 - t₀)).prod isCompact_Icc).inter_right
          (isClosed_le (continuous_snd.sub (continuous_fst.inner continuous_const))
            continuous_const)
      have hK₀_sub : K₀ ⊆ (U : Set (E × ℝ)) := fun _ hmem h01 ↦ by
        rw [mem_singleton_iff] at h01
        have h1 : (1 : ℝ) - inner ℝ (0 : E) e₀ ≤ 1 - ε := by
          have h2 := hmem.2
          rw [h01] at h2
          exact h2
        rw [inner_zero_left] at h1
        linarith
      have hdev : qε ∈ futureCauchyDev τ_U S := by
        have hS_eq : S = {p : U | (p : E × ℝ).2 - t₀ = 0} := by
          ext p; simp [S, sub_eq_zero]
        rw [hS_eq]
        refine mem_futureCauchyDev_open_prod_of_trap (continuous_snd.sub continuous_const)
          (by change (2 : ℝ) - t₀ > 0; linarith) hK₀ hK₀_sub fun z hz hz_pos ↦ ?_
        change 0 < z.2 - t₀ at hz_pos
        have hle := (lipCausalLe_euclidean_lorentzProd_iff z (qε : E × ℝ)).mp hz
        dsimp only [qε] at hle
        have hz2_le : z.2 ≤ 2 := by linarith [norm_nonneg ((1 + ε) • e₀ - z.1)]
        have hcs : (1 + ε) - inner ℝ z.1 e₀ ≤ 2 - z.2 := by
          have hin : inner ℝ ((1 + ε) • e₀ - z.1) e₀ = (1 + ε) - inner ℝ z.1 e₀ := by
            rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
              mul_one, conj_trivial]
          have hle_in : inner ℝ ((1 + ε) • e₀ - z.1) e₀ ≤ ‖(1 + ε) • e₀ - z.1‖ := by
            simpa only [he₀_norm, mul_one] using real_inner_le_norm ((1 + ε) • e₀ - z.1) e₀
          linarith [hin, hle_in]
        refine ⟨⟨?_, ⟨by linarith, hz2_le⟩⟩, by change z.2 - inner ℝ z.1 e₀ ≤ 1 - ε; linarith⟩
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        linarith
      refine ⟨qε, hdev, ?_⟩
      rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, dist_eq_norm]
      have hsub : (1 + ε) • e₀ - e₀ = ε • e₀ := by
        rw [add_smul, one_smul, add_sub_cancel_left]
      dsimp only [q, qε]
      change max ‖e₀ - (1 + ε) • e₀‖ 0 < δ
      rw [norm_sub_rev, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, he₀_norm, mul_one,
        max_eq_left hε_pos.le]
      exact half_lt_self hδ_pos
    have hq_not : q ∉ futureCauchyDev τ_U S :=
      not_mem_futureCauchyDev_punctured01_e0 hn U rfl hq_mem fun r _ hSmem ↦ by
        have h1 : 1 + Real.exp (-r) = t₀ := hSmem; linarith [Real.exp_pos (-r)]
    have hmem_hor : q ∈ futureCauchyHorizon τ_U S := by
      rw [futureCauchyHorizon_eq_closure_diff_of_isClosed hg_U hS_cl hS_ac]
      exact ⟨hq_cl, hq_not⟩
    rw [hFut.futureCauchyHorizon_eq_empty] at hmem_hor
    exact hmem_hor

private theorem hyperboloid_timeFn_euclidean_isTimeFunction {n : ℕ} {a : ℝ} (ha : 0 < a) :
    let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    IsTimeFunction (lorentzProdTimeOrientation g_E)
      (fun p : E × ℝ ↦ p.2 - Real.sqrt (a ^ 2 + ∑ i : Fin n, p.1 i ^ 2)) := by
  intro E g_E
  have hfn_eq : (fun p : E × ℝ ↦ p.2 - Real.sqrt (a ^ 2 + ∑ i : Fin n, p.1 i ^ 2)) =
      fun p : E × ℝ ↦ p.2 - Real.sqrt (a ^ 2 + ‖p.1‖ ^ 2) := by
    ext p; rw [EuclideanSpace.real_norm_sq_eq]
  rw [hfn_eq, isTimeFunction_iff]
  refine ⟨continuous_snd.sub
      (Real.continuous_sqrt.comp
        (continuous_const.add ((continuous_norm.comp continuous_fst).pow 2))),
    fun p q hpq hpq_ne ↦ ?_⟩
  have hdt : ‖q.1 - p.1‖ ≤ q.2 - p.2 := (lipCausalLe_euclidean_lorentzProd_iff p q).mp hpq
  let u := Real.sqrt (a ^ 2 + ‖q.1‖ ^ 2)
  let v := Real.sqrt (a ^ 2 + ‖p.1‖ ^ 2)
  by_cases h1 : ‖q.1‖ = ‖p.1‖
  · have h2 : p.2 < q.2 := by
      by_cases hq1 : q.1 = p.1
      · have hp2 : p.2 ≠ q.2 := fun h ↦ hpq_ne (Prod.ext hq1.symm h)
        exact lt_of_le_of_ne (by linarith [norm_nonneg (q.1 - p.1)]) hp2
      · have hlt : 0 < q.2 - p.2 :=
          lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hq1)) hdt
        linarith
    have huv : u = v := by dsimp only [u, v]; rw [h1]
    change p.2 - v < q.2 - u; linarith
  · have hdiff_ne : ‖q.1‖ - ‖p.1‖ ≠ 0 := sub_ne_zero.mpr h1
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have huv_gt : a ^ 2 + ‖q.1‖ * ‖p.1‖ < u * v := by
      have hsq_lt : (a ^ 2 + ‖q.1‖ * ‖p.1‖) ^ 2 < (u * v) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_pos_of_pos ha, mul_self_pos.mpr hdiff_ne]
      exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hu_pos hv_pos).le hsq_lt
    have hdiff_sq : (u - v) ^ 2 < (‖q.1‖ - ‖p.1‖) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    have hnorm_sq : (‖q.1‖ - ‖p.1‖) ^ 2 ≤ ‖q.1 - p.1‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le q.1 p.1) 2
    have hdt_pos : 0 < q.2 - p.2 :=
      lt_of_lt_of_le ((abs_pos.mpr hdiff_ne).trans_le (abs_norm_sub_norm_le q.1 p.1)) hdt
    have hdt_sq : ‖q.1 - p.1‖ ^ 2 ≤ (q.2 - p.2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdt 2
    change p.2 - v < q.2 - u
    nlinarith

/-- On `(1 + n)`-dimensional Minkowski space punctured at `(0, 1)` (`n ≥ 1`), for every
`a ∈ (0, 1)`, the hyperboloid `t = √(a² + ∑ i, (x i)²)` is future causally complete, yet neither
future Cauchy (since `(e₀, 2) ∈ H⁺(S)`) nor past Cauchy (since `(0, 0) ∈ H⁻(S)`). -/
theorem puncturedMinkowski_hyperboloid_isFutureCausallyComplete_neither
    {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (let E := EuclideanSpace ℝ (Fin n)
    let g_E : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
      (riemannianMetricVectorSpace E).ofLE le_top
    let τ_M := lorentzProdTimeOrientation g_E
    let U : Opens (E × ℝ) :=
      ⟨({((0 : E), (1 : ℝ))} : Set (E × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩
    let S : Set U :=
      {p : U | (p : E × ℝ).2 = Real.sqrt (a ^ 2 + ∑ i : Fin n, (p : E × ℝ).1 i ^ 2)}
    IsFutureCausallyComplete (restrictOpenTimeOrientation τ_M U) S ∧
      ¬ IsFutureCauchy (restrictOpenTimeOrientation τ_M U) S ∧
      ¬ IsPastCauchy (restrictOpenTimeOrientation τ_M U) S) := by
  intro E g_E τ_M U S
  let _ : PreconnectedSpace U := preconnectedSpace_compl_singleton_euclidean hn ((0 : E), (1 : ℝ))
  let τ_U := restrictOpenTimeOrientation τ_M U
  have hg_U : IsLorentzianMetric n ((lorentzProdMetric g_E).restrictOpenTangentSpace U) := by
    have h :=
      isLorentzianMetric_restrictOpenTangentSpace (isLorentzianMetric_lorentzProdMetric g_E) U
    rwa [finrank_euclideanSpace_fin] at h
  let τ_hyp : E × ℝ → ℝ := fun p ↦ p.2 - Real.sqrt (a ^ 2 + ∑ i : Fin n, p.1 i ^ 2)
  have htime_hyp : IsTimeFunction τ_M τ_hyp := hyperboloid_timeFn_euclidean_isTimeFunction ha.1
  have htime_U : IsTimeFunction τ_U (τ_hyp ∘ Subtype.val : U → ℝ) :=
    isTimeFunction_restrictOpen_comp htime_hyp U
  have hS_eq : S = (τ_hyp ∘ Subtype.val : U → ℝ) ⁻¹' {0} := by
    ext p; simp [S, τ_hyp, sub_eq_zero]
  have hS_eq' : S = {p : U | τ_hyp (p : E × ℝ) = 0} := hS_eq
  have hS_cl : IsClosed S := hS_eq ▸ isClosed_singleton.preimage htime_U.continuous
  have hS_ac : IsAcausalHypersurface τ_U S := hS_eq ▸ isAcausalHypersurface_levelSet htime_U 0
  refine ⟨(isFutureCausallyComplete_iff _ _).mpr ⟨hS_ac, fun p _ ↦ ?_⟩,
    fun hFut ↦ ?_, fun hPast ↦ ?_⟩
  · rw [isCompact_closure_preimage_iff]
    let R : ℝ := ((p : E × ℝ).2 + ‖(p : E × ℝ).1‖) / 2
    let T : ℝ := Real.sqrt (a ^ 2 + R ^ 2)
    let K₀ : Set (E × ℝ) :=
      {z : E × ℝ | 2 * ‖z.1‖ ≤ (p : E × ℝ).2 + ‖(p : E × ℝ).1‖ ∧
        z.2 = Real.sqrt (a ^ 2 + ‖z.1‖ ^ 2)}
    have hK₀_cl : IsClosed K₀ :=
      (isClosed_le (continuous_const.mul (continuous_norm.comp continuous_fst))
        continuous_const).inter
        (isClosed_eq continuous_snd
          (Real.continuous_sqrt.comp (continuous_const.add
            ((continuous_norm.comp continuous_fst).pow 2))))
    have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : E) R ×ˢ Icc 0 T := fun z ⟨hz1, hz2⟩ ↦ by
      have hzR : ‖z.1‖ ≤ R := by dsimp only [R]; linarith
      have hz_sq : ‖z.1‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
      exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hzR,
        ⟨hz2 ▸ Real.sqrt_nonneg _, hz2 ▸ Real.sqrt_le_sqrt (by linarith)⟩⟩
    have hK₀_U : K₀ ⊆ (U : Set (E × ℝ)) := fun z hz hmem ↦ by
      rw [mem_singleton_iff] at hmem
      have h2 : (1 : ℝ) = Real.sqrt (a ^ 2 + ‖(0 : E)‖ ^ 2) := by
        simpa only [hmem] using hz.2
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.1.le] at h2
      linarith [ha.2]
    have hK_cpct : IsCompact (Subtype.val ⁻¹' K₀ : Set U) := isCompact_preimage_open_prod
      (((isCompact_closedBall (0 : E) R).prod isCompact_Icc).of_isClosed_subset hK₀_cl hK₀_sub)
      hK₀_U
    have hsub : lipCausalPast τ_U p ∩ S ⊆ Subtype.val ⁻¹' K₀ := fun x ⟨hx_past, hx_S⟩ ↦ by
      have hdx : ‖(p : E × ℝ).1 - (x : E × ℝ).1‖ ≤ (p : E × ℝ).2 - (x : E × ℝ).2 :=
        (lipCausalLe_euclidean_lorentzProd_iff _ _).mp
          (lipCausalLe_subtypeVal ((mem_lipCausalPast_iff _ _ _).mp hx_past))
      have hx2 : (x : E × ℝ).2 = Real.sqrt (a ^ 2 + ‖(x : E × ℝ).1‖ ^ 2) := by
        simpa only [S, mem_ofPred_eq, ← EuclideanSpace.real_norm_sq_eq] using hx_S
      have hnorm_x : ‖(x : E × ℝ).1‖ ≤ Real.sqrt (a ^ 2 + ‖(x : E × ℝ).1‖ ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
      have htri : ‖(x : E × ℝ).1‖ - ‖(p : E × ℝ).1‖ ≤ ‖(p : E × ℝ).1 - (x : E × ℝ).1‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      exact ⟨by linarith, hx2⟩
    exact hK_cpct.of_isClosed_subset (isClosed_closure.inter hS_cl)
      (inter_subset_left.trans (closure_minimal hsub (hK₀_cl.preimage continuous_subtype_val)))
  · let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := euclideanSpace_single_norm ⟨0, hn⟩
    have hq_mem : (e₀, (2 : ℝ)) ∈ (U : Set (E × ℝ)) := by
      simp only [U, Opens.coe_mk, mem_compl_iff, mem_singleton_iff, Prod.ext_iff]
      intro ⟨_, h2⟩; norm_num at h2
    let q : U := ⟨(e₀, 2), hq_mem⟩
    have hq_cl : q ∈ closure (futureCauchyDev τ_U S) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ_pos
      let ε : ℝ := min (δ / 2) (1 / 4)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
      have hε_half : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
      have hqε_mem : ((1 + ε) • e₀, (2 : ℝ)) ∈ (U : Set (E × ℝ)) := by
        simp only [U, Opens.coe_mk, mem_compl_iff, mem_singleton_iff, Prod.ext_iff]
        intro ⟨_, h2⟩; norm_num at h2
      let qε : U := ⟨((1 + ε) • e₀, 2), hqε_mem⟩
      have h0_pos : 0 < τ_hyp (qε : E × ℝ) := by
        dsimp only [τ_hyp, qε]
        rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 1 + ε), he₀_norm, mul_one]
        have hlt : Real.sqrt (a ^ 2 + (1 + ε) ^ 2) < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [ha.1, ha.2, hε_pos, hε_half])
        linarith
      let K₀ : Set (E × ℝ) :=
        (Metric.closedBall ((1 + ε) • e₀) 2 ×ˢ Icc a 2) ∩
          {z : E × ℝ | z.2 - inner ℝ z.1 e₀ ≤ 1 - ε}
      have hK₀ : IsCompact K₀ :=
        ((isCompact_closedBall ((1 + ε) • e₀) 2).prod isCompact_Icc).inter_right
          (isClosed_le (continuous_snd.sub (continuous_fst.inner continuous_const))
            continuous_const)
      have hK₀_sub : K₀ ⊆ (U : Set (E × ℝ)) := fun _ hmem h01 ↦ by
        rw [mem_singleton_iff] at h01
        have h1 : (1 : ℝ) - inner ℝ (0 : E) e₀ ≤ 1 - ε := by
          have h2 := hmem.2
          rw [h01] at h2
          exact h2
        rw [inner_zero_left] at h1
        linarith
      have hdev : qε ∈ futureCauchyDev τ_U S := by
        rw [hS_eq']
        refine mem_futureCauchyDev_open_prod_of_trap htime_hyp.continuous h0_pos hK₀ hK₀_sub
          fun z hz hz_pos ↦ ?_
        have hle := (lipCausalLe_euclidean_lorentzProd_iff z (qε : E × ℝ)).mp hz
        dsimp only [qε] at hle
        dsimp only [τ_hyp] at hz_pos
        rw [← EuclideanSpace.real_norm_sq_eq] at hz_pos
        have ha_le : a ≤ Real.sqrt (a ^ 2 + ‖z.1‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
        have hz2_le : z.2 ≤ 2 := by linarith [norm_nonneg ((1 + ε) • e₀ - z.1)]
        have hball : ‖z.1 - (1 + ε) • e₀‖ ≤ 2 := by
          rw [norm_sub_rev]; linarith [ha.1]
        have hcs : (1 + ε) - inner ℝ z.1 e₀ ≤ 2 - z.2 := by
          have hin : inner ℝ ((1 + ε) • e₀ - z.1) e₀ = (1 + ε) - inner ℝ z.1 e₀ := by
            rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
              mul_one, conj_trivial]
          have hle_in : inner ℝ ((1 + ε) • e₀ - z.1) e₀ ≤ ‖(1 + ε) • e₀ - z.1‖ := by
            simpa only [he₀_norm, mul_one] using real_inner_le_norm ((1 + ε) • e₀ - z.1) e₀
          linarith [hin, hle_in]
        refine ⟨⟨?_, ⟨by linarith, hz2_le⟩⟩, by change z.2 - inner ℝ z.1 e₀ ≤ 1 - ε; linarith⟩
        rwa [Metric.mem_closedBall, dist_eq_norm]
      refine ⟨qε, hdev, ?_⟩
      rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, dist_eq_norm]
      have hsub : (1 + ε) • e₀ - e₀ = ε • e₀ := by
        rw [add_smul, one_smul, add_sub_cancel_left]
      dsimp only [q, qε]
      change max ‖e₀ - (1 + ε) • e₀‖ 0 < δ
      rw [norm_sub_rev, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, he₀_norm, mul_one,
        max_eq_left hε_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hq_not : q ∉ futureCauchyDev τ_U S :=
      not_mem_futureCauchyDev_punctured01_e0 hn U rfl hq_mem fun r _ hSmem ↦ by
        have h1 : 1 + Real.exp (-r) =
            Real.sqrt (a ^ 2 + ∑ i : Fin n, (Real.exp (-r) • e₀) i ^ 2) := hSmem
        rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos (-r)), he₀_norm, mul_one] at h1
        have hsq : (1 + Real.exp (-r)) ^ 2 = a ^ 2 + (Real.exp (-r)) ^ 2 := by
          rw [h1, Real.sq_sqrt (by positivity)]
        nlinarith [ha.1, ha.2, Real.exp_pos (-r)]
    have hmem_hor : q ∈ futureCauchyHorizon τ_U S := by
      rw [futureCauchyHorizon_eq_closure_diff_of_isClosed hg_U hS_cl hS_ac]
      exact ⟨hq_cl, hq_not⟩
    rw [hFut.futureCauchyHorizon_eq_empty] at hmem_hor; exact hmem_hor
  · have hFut_rev : IsFutureCauchy (reverseTimeOrientation τ_U) S :=
      (isFutureCauchy_reverseTimeOrientation_iff τ_U S).mpr hPast
    have hS_ac_rev : IsAcausalHypersurface (reverseTimeOrientation τ_U) S :=
      hFut_rev.isAcausalHypersurface
    have hq₀_mem : ((0 : E), (0 : ℝ)) ∈ (U : Set (E × ℝ)) := by
      simp only [U, Opens.coe_mk, mem_compl_iff, mem_singleton_iff, Prod.ext_iff]
      intro ⟨_, h2⟩; norm_num at h2
    let q₀ : U := ⟨((0 : E), 0), hq₀_mem⟩
    have hq₀_cl : q₀ ∈ closure (pastCauchyDev τ_U S) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ_pos
      let ε : ℝ := min (δ / 2) (a / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos ha.1)
      have hε_lt_a : ε < a := (min_le_right _ _).trans_lt (half_lt_self ha.1)
      have hqε_mem : ((0 : E), ε) ∈ (U : Set (E × ℝ)) := by
        simp only [U, Opens.coe_mk, mem_compl_iff, mem_singleton_iff, Prod.ext_iff]
        intro ⟨_, h2⟩; linarith [hε_lt_a, ha.2]
      let qε : U := ⟨((0 : E), ε), hqε_mem⟩
      have h0_neg : τ_hyp (qε : E × ℝ) < 0 := by
        dsimp only [τ_hyp, qε]
        rw [← EuclideanSpace.real_norm_sq_eq, norm_zero, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq ha.1.le]
        linarith
      let R : ℝ := (a ^ 2 - ε ^ 2) / (2 * ε)
      let T : ℝ := Real.sqrt (a ^ 2 + R ^ 2)
      let K₀ : Set (E × ℝ) :=
        {z : E × ℝ | ε + ‖z.1‖ ≤ z.2 ∧ z.2 ≤ Real.sqrt (a ^ 2 + ‖z.1‖ ^ 2)}
      have hK₀_cl : IsClosed K₀ :=
        (isClosed_le (continuous_const.add (continuous_norm.comp continuous_fst))
          continuous_snd).inter
          (isClosed_le continuous_snd (Real.continuous_sqrt.comp
            (continuous_const.add ((continuous_norm.comp continuous_fst).pow 2))))
      have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : E) R ×ˢ Icc 0 T := fun z ⟨hz1, hz2⟩ ↦ by
        have hsq : (ε + ‖z.1‖) ^ 2 ≤ a ^ 2 + ‖z.1‖ ^ 2 := by
          simpa only [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + ‖z.1‖ ^ 2)] using
            pow_le_pow_left₀ (by positivity) (hz1.trans hz2) 2
        have hzR : ‖z.1‖ ≤ R := by
          dsimp only [R]; rw [le_div_iff₀ (by positivity)]
          linarith
        have hz_sq : ‖z.1‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
        exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hzR,
          ⟨by linarith [norm_nonneg z.1], hz2.trans (Real.sqrt_le_sqrt (by linarith))⟩⟩
      have hK₀_U : K₀ ⊆ (U : Set (E × ℝ)) := fun z hz h01 ↦ by
        rw [mem_singleton_iff] at h01
        have h1 : (1 : ℝ) ≤ a := by
          simpa only [h01, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, Real.sqrt_sq ha.1.le] using hz.2
        linarith [ha.2]
      have hdev : qε ∈ pastCauchyDev τ_U S := by
        rw [hS_eq']
        refine mem_pastCauchyDev_open_prod_of_trap htime_hyp.continuous h0_neg
          (((isCompact_closedBall (0 : E) R).prod isCompact_Icc).of_isClosed_subset hK₀_cl hK₀_sub)
          hK₀_U fun z hz hz_neg ↦ ?_
        have hle := (lipCausalLe_euclidean_lorentzProd_iff (qε : E × ℝ) z).mp hz
        dsimp only [qε] at hle
        dsimp only [τ_hyp] at hz_neg
        rw [← EuclideanSpace.real_norm_sq_eq] at hz_neg
        rw [sub_zero] at hle
        exact ⟨by linarith, by linarith⟩
      refine ⟨qε, hdev, ?_⟩
      rw [Subtype.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos hε_pos, max_eq_right hε_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hq₀_not : q₀ ∉ pastCauchyDev τ_U S := by
      let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀_norm : ‖e₀‖ = 1 := euclideanSpace_single_norm ⟨0, hn⟩
      let γ₁ : ℝ → E := fun r ↦ r • e₀
      let γ₂ : ℝ → ℝ := fun r ↦ r
      have hmem : ∀ r ≥ 0, (γ₁ r, γ₂ r) ∈ (U : Set (E × ℝ)) := fun r _ h01 ↦ by
        have h1 := congrArg Prod.fst h01; have h2 := congrArg Prod.snd h01
        dsimp only [γ₁, γ₂] at h1 h2
        have hnorm : ‖r • e₀‖ = ‖(0 : E)‖ := congrArg norm h1
        rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, norm_zero, abs_eq_zero] at hnorm
        linarith
      have hinext : ¬ ∃ p : U, Tendsto (fun r ↦ (γ₁ r, γ₂ r)) atTop (𝓝 (p : E × ℝ)) :=
        fun ⟨p, hp⟩ ↦ not_tendsto_nhds_of_tendsto_atTop tendsto_id _
          (continuous_snd.continuousAt.tendsto.comp hp)
      have hγ := isFutureInextendible_open_lorentzProd_of_smooth U (q := q₀)
        (γ₁ := γ₁) (γ₂ := γ₂) (v₁ := fun _ ↦ e₀) (v₂ := fun _ ↦ 1)
        (by simp only [γ₁, γ₂, zero_smul]; rfl)
        (contDiff_id.smul contDiff_const).contDiffOn contDiff_id.contDiffOn hmem
        (fun r _ ↦ by simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const e₀)
        (fun r _ ↦ hasDerivAt_id' r)
        (fun _ _ ↦ by
          rw [he₀_norm, one_pow]; exact ⟨le_rfl, one_pos⟩)
        hinext
      intro hq₀_dev
      obtain ⟨r, hr_nn, hr_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp hq₀_dev _ hγ
      have hr_eq : r = Real.sqrt (a ^ 2 + r ^ 2) := by
        change ((if hr : 0 ≤ r then ⟨(γ₁ r, γ₂ r), hmem r hr⟩ else q₀ : U) : E × ℝ).2 =
          Real.sqrt (a ^ 2 + ∑ i : Fin n,
            ((if hr : 0 ≤ r then ⟨(γ₁ r, γ₂ r), hmem r hr⟩ else q₀ : U) : E × ℝ).1 i ^ 2) at hr_S
        simpa only [hr_nn, ↓reduceDIte, ← EuclideanSpace.real_norm_sq_eq, γ₁, γ₂, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hr_nn, he₀_norm, mul_one] using hr_S
      have hsq : r ^ 2 = a ^ 2 + r ^ 2 :=
        (congrArg (· ^ 2) hr_eq).trans (Real.sq_sqrt (by positivity))
      nlinarith [ha.1]
    have hmem_hor : q₀ ∈ futureCauchyHorizon (reverseTimeOrientation τ_U) S := by
      rw [futureCauchyHorizon_eq_closure_diff_of_isClosed hg_U hS_cl hS_ac_rev,
        futureCauchyDev_reverseTimeOrientation]
      exact ⟨hq₀_cl, hq₀_not⟩
    rw [hFut_rev.futureCauchyHorizon_eq_empty] at hmem_hor; exact hmem_hor

end PuncturedMinkowskiGeneral

end Papers.arxiv_2306_17128

end
