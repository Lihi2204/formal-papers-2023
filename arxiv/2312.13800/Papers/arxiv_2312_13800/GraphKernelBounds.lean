module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.Basic
public import PaperLib.MeasureTheory.Geometric.ParabolicHausdorff.Frostman
public import PaperLib.MeasureTheory.Geometric.RieszCapacity
public import PaperLib.Probability.LevyProcess.IsotropicStable.Covering

import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Converted Graph Kernel, Frostman Lemmas, and Kernel Estimates (`arXiv:2312.13800`, Section 5)

This module formalizes the potential-theoretic preliminaries and a priori kernel upper estimates of
Section 5 of Kern–Pleschberger (`arXiv:2312.13800v1`) under standard Lean axioms.

## Main declarations

- `graphDiffKernel`, `graphDiffKernel_def`, `graphDiffKernel_apply`: the converted graph difference
  kernel `K^β(t, x) = E[‖(t, sign(t) X_{|t|} + x)‖^{-β}]` together with
  `MeasureTheory.diffKernelEnergy` and `MeasureTheory.diffKernelEnergyCapacity`.
- `thm_frostman_parabolic_riesz`: Frostman's theorem and parabolic dimension comparison for Suslin
  sets in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`.
- `lemma_converted_kernel_graph_of_stationary`, `lemma_converted_kernel_graph`,
  `rieszCapacity_pos_graphOn_of_diffKernelEnergyCapacity_pos`: energy conversion from the random
  shifted graph measure to the converted difference kernel for processes with stationary increments
  and for isotropic `α`-stable Lévy processes.
- `thm_parabolic_frostman_lemma`: parabolic Frostman's lemma on Borel subsets of Euclidean
  spacetime.
- `spacetimeKernel_linearIsometryEquiv`, `spacetimeKernel_antitoneOn_norm`,
  `lemma_density_monotonicity`, `lemma_density_monotonicity_real`: rotational symmetry and radial
  antitonicity of `(t ^ 2 + ‖x‖ ^ 2) ^ (-β / 2)` together with the radial monotonicity convolution
  inequality in both `ℝ≥0∞` (`lintegral`) and `ℝ` (Bochner `integral`) forms.
- `lemma_kernel_estimate_graph`: all six a priori upper estimates for `graphDiffKernel` on
  `0 < |τ| ≤ 1`, `‖δ‖ ≤ 1`, with the required threshold `β ≤ d + 1` in the spatial bounds.

## Source correspondence

- `\label{def:energy}`: `graphDiffKernel`, `graphDiffKernel_def`, `graphDiffKernel_apply`,
  `MeasureTheory.diffKernelEnergy`, `MeasureTheory.diffKernelEnergyCapacity`,
  `MeasureTheory.rieszKernelEnergy`, `MeasureTheory.rieszCapacity`.
- `\label{th:Frostman's_Theorem}`: `thm_frostman_parabolic_riesz`.
- `\label{le:converted_kernel}`: `lemma_converted_kernel_graph_of_stationary`,
  `lemma_converted_kernel_graph`, `rieszCapacity_pos_graphOn_of_diffKernelEnergyCapacity_pos`.
- `\label{th:FrostmansLemma}`: `thm_parabolic_frostman_lemma`.
- `\label{le:density_monotocity}`: `spacetimeKernel_linearIsometryEquiv`,
  `spacetimeKernel_antitoneOn_norm`, `lemma_density_monotonicity`,
  `lemma_density_monotonicity_real`.
- `\label{le:kernel_estimate}` (`eq:Kernel_tau`, `eq:Kernel_delta`): `lemma_kernel_estimate_graph`.

## Formalization Notes

- In `\label{le:kernel_estimate}`, the spatial bounds `‖δ‖ ^ (-β)`
  (`α ∈ (0, 1]`, `|τ| ≤ ‖δ‖`) and `‖δ‖ ^ ((α - 1) * d - α * β)` (`α ∈ [1, 2)`, `β > d`,
  `|τ| ≤ ‖δ‖ ^ α`) require `β ≤ d + 1` so that `d + 1 - β ≥ 0` when bounding `|τ| ^ (d + 1 - β)`.
  A compiling counterexample for `β > d + 1` is proved in `GraphLowerBound.lean`.
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Difference-Kernel Energy and Frostman's Theorem -/

/-- The converted graph difference kernel
`K^β(t, x) = ∫⁻ ω, edist (WithLp.toLp 2 (t, Real.sign t • X |t| ω + x)) 0 ^ (-β) ∂P`
associated with a stochastic process `X` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def graphDiffKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ ω, edist (WithLp.toLp 2 (p.fst, Real.sign p.fst • X |p.fst| ω + p.snd)) 0 ^ (-β) ∂P

/-- Definitional unfolding of `graphDiffKernel`. -/
lemma graphDiffKernel_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    graphDiffKernel P X β p =
      ∫⁻ ω, edist (WithLp.toLp 2 (p.fst, Real.sign p.fst • X |p.fst| ω + p.snd)) 0 ^ (-β) ∂P := by
  rw [graphDiffKernel]

/-- Pointwise evaluation of `graphDiffKernel` on a spacetime pair `WithLp.toLp 2 (τ, δ)`. -/
@[simp]
lemma graphDiffKernel_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (β τ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) :
    graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) =
      ∫⁻ ω, edist (WithLp.toLp 2 (τ, Real.sign τ • X |τ| ω + δ)) 0 ^ (-β) ∂P := by
  rw [graphDiffKernel]; simp

/-- **Frostman's theorem with parabolic dimension comparison**: for any `α : ℝ` and any analytic
(Suslin) set `A ⊆ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, `dimH A ≤ parabolicHausdorffDim d α A`
and `dimH A = ⨆ (β : ℝ) (_ : 0 < rieszCapacity β A), ENNReal.ofReal β`. -/
theorem thm_frostman_parabolic_riesz {d : ℕ} (α : ℝ)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hA : AnalyticSet A) :
    dimH A ≤ parabolicHausdorffDim d α A ∧
      dimH A = ⨆ (β : ℝ) (_ : 0 < rieszCapacity β A), ENNReal.ofReal β := by
  refine ⟨dimH_le_parabolicHausdorffDim d α A, le_antisymm ?_ ?_⟩
  · rw [dimH_eq_iSup_rieszCapacity_pos_prod hA]
    refine iSup₂_le fun β hβ ↦ ?_
    simpa using le_iSup₂ (f := fun b (_ : 0 < rieszCapacity b A) ↦ ENNReal.ofReal b) (β : ℝ) hβ
  · exact iSup₂_le fun _ hβ ↦ ofReal_le_dimH_of_rieszCapacity_pos hA hβ

/-! ### Converted-Kernel Energy Identity -/

private lemma lintegral_edist_increment_eq_graphDiffKernel_of_stationary
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_eval : ∀ {t : ℝ}, 0 ≤ t → Measurable (X t))
    (hstat : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s)))
    (β : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (δ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, edist (WithLp.toLp 2 (t - s, X t ω - X s ω + δ)) 0 ^ (-β) ∂P =
      graphDiffKernel P X β (WithLp.toLp 2 (t - s, δ)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun v ↦ edist (WithLp.toLp 2 (t - s, v + δ)) 0 ^ (-β)
  have hg : Measurable g :=
    (((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).comp
      (continuous_const.prodMk (continuous_id.add continuous_const))).measurable.edist
      measurable_const).pow_const (-β)
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hpos : 0 < t - s := sub_pos.mpr hst
    calc ∫⁻ ω, g (X t ω - X s ω) ∂P
        = ∫⁻ v, g v ∂(P.map (fun ω ↦ X t ω - X s ω)) :=
          (lintegral_map hg ((hX_eval ht).sub (hX_eval hs))).symm
      _ = ∫⁻ v, g v ∂(P.map (X (t - s))) := by rw [hstat hs hst.le]
      _ = ∫⁻ ω, g (X (t - s) ω) ∂P := lintegral_map hg (hX_eval hpos.le)
      _ = graphDiffKernel P X β (WithLp.toLp 2 (t - s, δ)) := by
          simp [graphDiffKernel_apply, g, Real.sign_of_pos hpos, abs_of_pos hpos]
  · simp [graphDiffKernel_apply]
  · have hneg : t - s < 0 := sub_neg.mpr hts
    have hpos : 0 < s - t := sub_pos.mpr hts
    have hm1 : Measurable (fun ω ↦ X s ω - X t ω) := (hX_eval hs).sub (hX_eval ht)
    have hneg_map : P.map (fun ω ↦ X t ω - X s ω) = P.map (fun ω ↦ -X (s - t) ω) :=
      calc P.map (fun ω ↦ X t ω - X s ω)
          = (P.map (fun ω ↦ X s ω - X t ω)).map Neg.neg := by
            rw [Measure.map_map measurable_neg hm1]; congr 1; ext ω; simp
        _ = (P.map (X (s - t))).map Neg.neg := by rw [hstat ht hts.le]
        _ = P.map (fun ω ↦ -X (s - t) ω) := by
            rw [Measure.map_map measurable_neg (hX_eval hpos.le)]; rfl
    calc ∫⁻ ω, g (X t ω - X s ω) ∂P
        = ∫⁻ v, g v ∂(P.map (fun ω ↦ X t ω - X s ω)) :=
          (lintegral_map hg ((hX_eval ht).sub (hX_eval hs))).symm
      _ = ∫⁻ v, g v ∂(P.map (fun ω ↦ -X (s - t) ω)) := by rw [hneg_map]
      _ = ∫⁻ ω, g (-X (s - t) ω) ∂P := lintegral_map hg (hX_eval hpos.le).neg
      _ = graphDiffKernel P X β (WithLp.toLp 2 (t - s, δ)) := by
          simp [graphDiffKernel_apply, g, Real.sign_of_neg hneg, abs_of_neg hneg]

/-- **Converted-kernel energy identity for stationary-increment processes**: for a Borel set
`T ⊆ [0, ∞)`, a jointly measurable stochastic process `X` with stationary increments on
`EuclideanSpace ℝ (Fin d)`, a Borel measurable drift `f`, and a Borel probability measure `μ`
supported on `graphOn f T`, the expected Riesz `β`-energy of the pathwise shifted pushforward
`μ.map (fun p ↦ p + WithLp.toLp 2 (0, X (max p.fst 0) ω))` equals
`diffKernelEnergy μ (graphDiffKernel P X β)`. Consequently, finite converted energy implies
almost-sure positive Riesz `β`-capacity and `ENNReal.ofReal β ≤ dimH (graphOn (X · + f) T)`. -/
theorem lemma_converted_kernel_graph_of_stationary {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_eval : ∀ {t : ℝ}, 0 ≤ t → Measurable (X t))
    (hX_unc : Measurable (fun p : ℝ × Ω ↦ X (max p.1 0) p.2))
    (hstat : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s)))
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hμ : μ (graphOn f T)ᶜ = 0) (β : ℝ) :
    (∫⁻ ω, rieszKernelEnergy (μ.map fun p ↦ p + WithLp.toLp 2 (0, X (max p.fst 0) ω)) β ∂P) =
      diffKernelEnergy μ (graphDiffKernel P X β) ∧
      (diffKernelEnergy μ (graphDiffKernel P X β) < ⊤ →
        (∀ᵐ ω ∂P, 0 < rieszCapacity β (graphOn (fun t ↦ X t ω + f t) T)) ∧
        (∀ᵐ ω ∂P, ENNReal.ofReal β ≤ dimH (graphOn (fun t ↦ X t ω + f t) T))) := by
  have hX_path : ∀ ω, Measurable (fun t : ℝ ↦ X (max t 0) ω) := fun ω ↦
    hX_unc.comp (measurable_id.prodMk measurable_const)
  let shift (ω : Ω) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    p + WithLp.toLp 2 (0, X (max p.fst 0) ω)
  have hshift_meas : ∀ ω, Measurable (shift ω) := fun ω ↦
    measurable_id.add ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).measurable.comp
      (measurable_const.prodMk ((hX_path ω).comp
        (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin d))).measurable)))
  let hshift_bij : ∀ ω, MeasurableEquiv (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
      (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := fun ω ↦
    { toFun := shift ω
      invFun := fun p ↦ p - WithLp.toLp 2 (0, X (max p.fst 0) ω)
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (by simp [shift]) ?_
        change p.snd + X (max p.fst 0) ω - X (max (p.fst + 0) 0) ω = p.snd; simp
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (by simp [shift]) ?_
        change p.snd - X (max p.fst 0) ω + X (max (p.fst - 0) 0) ω = p.snd; simp
      measurable_toFun := hshift_meas ω
      measurable_invFun :=
        measurable_id.sub ((WithLp.prod_continuous_toLp 2 ℝ _).measurable.comp
          (measurable_const.prodMk ((hX_path ω).comp
            (WithLp.continuous_fst 2 ℝ _).measurable))) }
  have hshift_coe : ∀ ω, (hshift_bij ω : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) = shift ω := fun _ ↦ rfl
  have hshift_diff : ∀ ω p q, edist (shift ω p) (shift ω q) =
      edist (WithLp.toLp 2 (p.fst - q.fst,
        X (max p.fst 0) ω - X (max q.fst 0) ω + (p.snd - q.snd))) 0 := fun ω p q ↦ by
    rw [eDist_eq_eNorm_sub, edist_zero_right]; congr 1
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [shift]) ?_
    change (p.snd + X (max p.fst 0) ω) - (q.snd + X (max q.fst 0) ω) =
      X (max p.fst 0) ω - X (max q.fst 0) ω + (p.snd - q.snd)
    abel
  have hF_meas : Measurable (fun u : Ω × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
      edist (shift u.1 u.2.1) (shift u.1 u.2.2) ^ (-β)) := by
    let U := Ω × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))
    have hX1 : Measurable (fun u : U ↦ X (max u.2.1.fst 0) u.1) :=
      hX_unc.comp ((((WithLp.continuous_fst 2 ℝ _).measurable.comp
        (measurable_fst.comp (measurable_snd (α := Ω))))).prodMk measurable_fst)
    have hX2 : Measurable (fun u : U ↦ X (max u.2.2.fst 0) u.1) :=
      hX_unc.comp ((((WithLp.continuous_fst 2 ℝ _).measurable.comp
        (measurable_snd.comp (measurable_snd (α := Ω))))).prodMk measurable_fst)
    have hs1 : Measurable (fun u : U ↦ shift u.1 u.2.1) :=
      (measurable_fst.comp (measurable_snd (α := Ω))).add
        ((WithLp.prod_continuous_toLp 2 ℝ _).measurable.comp (measurable_const.prodMk hX1))
    have hs2 : Measurable (fun u : U ↦ shift u.1 u.2.2) :=
      (measurable_snd.comp (measurable_snd (α := Ω))).add
        ((WithLp.prod_continuous_toLp 2 ℝ _).measurable.comp (measurable_const.prodMk hX2))
    exact (hs1.edist hs2).pow_const (-β)
  have hμ_ge0 : ∀ᵐ p ∂μ, 0 ≤ p.fst := by
    filter_upwards [ae_iff.mpr hμ] with p hp
    exact hT0 (mem_graphOn_iff.mp hp).1
  have hid : (∫⁻ ω, rieszKernelEnergy (μ.map (shift ω)) β ∂P) =
      diffKernelEnergy μ (graphDiffKernel P X β) := by
    have hrew : ∀ ω, rieszKernelEnergy (μ.map (shift ω)) β =
        ∫⁻ p, ∫⁻ q, edist (shift ω p) (shift ω q) ^ (-β) ∂μ ∂μ := fun ω ↦ by
      rw [rieszKernelEnergy_def, ← hshift_coe ω, kernelEnergy_map_equiv]
      rfl
    simp_rw [hrew]
    have hton1 : (∫⁻ ω, ∫⁻ p, ∫⁻ q, edist (shift ω p) (shift ω q) ^ (-β) ∂μ ∂μ ∂P) =
        ∫⁻ ω, ∫⁻ pq : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
          edist (shift ω pq.1) (shift ω pq.2) ^ (-β) ∂(μ.prod μ) ∂P :=
      lintegral_congr fun ω ↦ (lintegral_prod _
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    rw [hton1, lintegral_lintegral_swap hF_meas.aemeasurable,
      lintegral_prod (fun pq ↦ ∫⁻ ω, edist (shift ω pq.1) (shift ω pq.2) ^ (-β) ∂P)
        hF_meas.lintegral_prod_left'.aemeasurable, diffKernelEnergy_apply]
    refine lintegral_congr_ae ?_
    filter_upwards [hμ_ge0] with p hp0
    refine lintegral_congr_ae ?_
    filter_upwards [hμ_ge0] with q hq0
    have hdiff : ∀ ω, edist (shift ω p) (shift ω q) ^ (-β) =
        edist (WithLp.toLp 2 (p.fst - q.fst, X p.fst ω - X q.fst ω + (p.snd - q.snd))) 0 ^ (-β) :=
      fun ω ↦ by rw [hshift_diff ω p q, max_eq_left hp0, max_eq_left hq0]
    simp_rw [hdiff]
    exact lintegral_edist_increment_eq_graphDiffKernel_of_stationary
      hX_eval hstat β hp0 hq0 (p.snd - q.snd)
  refine ⟨hid, fun hfin ↦ ?_⟩
  have hae_fin : ∀ᵐ ω ∂P, rieszKernelEnergy (μ.map (shift ω)) β < ⊤ := by
    refine ae_lt_top' ?_ (hid.symm ▸ hfin).ne
    refine (hF_meas.lintegral_prod_right' (ν := μ.prod μ)).aemeasurable.congr
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [rieszKernelEnergy_def, ← hshift_coe ω, kernelEnergy_map_equiv, kernelEnergy_def]
    exact lintegral_prod _ (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hcap : ∀ᵐ ω ∂P, 0 < rieszCapacity β (graphOn (fun t ↦ X t ω + f t) T) := by
    filter_upwards [hae_fin] with ω hω
    let ν : ProbabilityMeasure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
      ⟨μ.map (shift ω), (Measure.isProbabilityMeasure_map_iff (hshift_meas ω).aemeasurable).mpr
        inferInstance⟩
    refine rieszCapacity_pos_iff_exists_probabilityMeasure.mpr ⟨ν, ?_, hω⟩
    have hpre : shift ω ⁻¹' (graphOn (fun t ↦ X t ω + f t) T)ᶜ = (graphOn f T)ᶜ := by
      ext p
      simp only [mem_preimage, mem_compl_iff, mem_graphOn_iff, shift, WithLp.add_fst,
        WithLp.toLp_fst, add_zero, WithLp.add_snd, WithLp.toLp_snd]
      refine not_congr (and_congr_right fun ht ↦ ?_)
      rw [max_eq_left (hT0 ht), add_comm (X p.fst ω) (f p.fst)]
      exact ⟨fun h ↦ add_right_cancel h, fun h ↦ congrArg (· + X p.fst ω) h⟩
    have hmap : (ν : Measure _) (graphOn (fun t ↦ X t ω + f t) T)ᶜ =
        μ (shift ω ⁻¹' (graphOn (fun t ↦ X t ω + f t) T)ᶜ) := by
      change (μ.map (shift ω)) (graphOn (fun t ↦ X t ω + f t) T)ᶜ = _
      rw [← hshift_coe ω]
      exact (hshift_bij ω).measurableEmbedding.map_apply _ _
    rw [hmap, hpre, hμ]
  have hanal : ∀ ω, AnalyticSet (graphOn (fun t ↦ X t ω + f t) T) := fun ω ↦ by
    have heq : graphOn (fun t ↦ X t ω + f t) T = graphOn (fun t ↦ X (max t 0) ω + f t) T := by
      ext p
      simp only [mem_graphOn_iff]
      exact ⟨fun ⟨ht, hsnd⟩ ↦ ⟨ht, by rw [max_eq_left (hT0 ht)]; exact hsnd⟩,
        fun ⟨ht, hsnd⟩ ↦ ⟨ht, by rwa [max_eq_left (hT0 ht)] at hsnd⟩⟩
    rw [heq]
    exact analyticSet_graphOn_of_measurable ((hX_path ω).add hf) hT
  exact ⟨hcap, hcap.mono fun ω hω ↦ ofReal_le_dimH_of_rieszCapacity_pos (hanal ω) hω⟩

/-- **Converted-kernel energy identity for isotropic stable Lévy processes**: specialization of
`lemma_converted_kernel_graph_of_stationary` to an isotropic `α`-stable Lévy process `X`. -/
theorem lemma_converted_kernel_graph {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hμ : μ (graphOn f T)ᶜ = 0) (β : ℝ) :
    (∫⁻ ω, rieszKernelEnergy (μ.map fun p ↦ p + WithLp.toLp 2 (0, X (max p.fst 0) ω)) β ∂P) =
      diffKernelEnergy μ (graphDiffKernel P X β) ∧
      (diffKernelEnergy μ (graphDiffKernel P X β) < ⊤ →
        (∀ᵐ ω ∂P, 0 < rieszCapacity β (graphOn (fun t ↦ X t ω + f t) T)) ∧
        (∀ᵐ ω ∂P, ENNReal.ofReal β ≤ dimH (graphOn (fun t ↦ X t ω + f t) T))) := by
  have hP := hX.isLevyProcess.isProbabilityMeasure
  exact lemma_converted_kernel_graph_of_stationary
    (fun ht ↦ hX.isLevyProcess.measurable_eval ht)
    hX.measurable_uncurry
    (fun hs hst ↦ hX.isLevyProcess.map_sub_eq hs hst)
    hf hT hT0 hμ β

/-- Capacity form of the converted-kernel lemma: strictly positive `graphDiffKernel`-capacity
of `graphOn f T` implies almost-sure strictly positive Riesz `β`-capacity and
`ENNReal.ofReal β ≤ dimH (graphOn (fun t ↦ X t ω + f t) T)`. -/
theorem rieszCapacity_pos_graphOn_of_diffKernelEnergyCapacity_pos {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) {β : ℝ}
    (hcap : 0 < diffKernelEnergyCapacity (graphDiffKernel P X β) (graphOn f T)) :
    (∀ᵐ ω ∂P, 0 < rieszCapacity β (graphOn (fun t ↦ X t ω + f t) T)) ∧
      (∀ᵐ ω ∂P, ENNReal.ofReal β ≤ dimH (graphOn (fun t ↦ X t ω + f t) T)) := by
  obtain ⟨μ, hμAc, hE⟩ := diffKernelEnergyCapacity_pos_iff_exists_probabilityMeasure.mp hcap
  exact (lemma_converted_kernel_graph hX hf hT hT0 hμAc β).2 hE

/-! ### Parabolic Frostman's Lemma and Radial Density Monotonicity -/

/-- **Parabolic Frostman's Lemma**: for any Borel set
`A ⊆ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` and `α > 0`, if
`ENNReal.ofReal β < parabolicHausdorffDim d α A`, there exists a Borel probability measure `μ`
supported on `A` and `C > 0` with `c ^ β` (`α ≤ 1`) or `c ^ (β / α)` (`1 ≤ α`) parabolic cylinder
decay on `c ∈ (0, 1]`. -/
theorem thm_parabolic_frostman_lemma {d : ℕ} {α β : ℝ} (hα : 0 < α)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet A)
    (hdim : ENNReal.ofReal β < parabolicHausdorffDim d α A) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤
          ENNReal.ofReal (C * c ^ (if α ≤ 1 then β else β / α)) := by
  obtain ⟨μ, C, hprob, hAc, hC, hbd⟩ := exists_parabolicFrostmanMeasure_of_measurableSet hα hA hdim
  refine ⟨μ, C, hprob, hAc, hC, fun t x c hc ↦ ?_⟩
  have hexp : β / max α 1 = if α ≤ 1 then β else β / α := by
    split_ifs with h
    · rw [max_eq_right h, div_one]
    · rw [max_eq_left (le_of_not_ge h)]
  simpa [hexp] using hbd t x hc

/-- Rotational invariance of the spacetime Riesz kernel
`x ↦ (t ^ 2 + ‖x‖ ^ 2) ^ (-β / 2)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem spacetimeKernel_linearIsometryEquiv {d : ℕ} (t β : ℝ)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (t ^ 2 + ‖L x‖ ^ 2) ^ (-β / 2) = (t ^ 2 + ‖x‖ ^ 2) ^ (-β / 2) := by
  rw [L.norm_map]

/-- Radial antitonicity of the spacetime Riesz kernel `x ↦ (t ^ 2 + ‖x‖ ^ 2) ^ (-β / 2)` for
`0 ≤ β` whenever `0 < t ^ 2 + ‖x‖ ^ 2` (in particular whenever `t ≠ 0` or `x ≠ 0`). -/
theorem spacetimeKernel_antitoneOn_norm {d : ℕ} {t β : ℝ} (hβ : 0 ≤ β)
    {x y : EuclideanSpace ℝ (Fin d)} (hpos : 0 < t ^ 2 + ‖x‖ ^ 2) (hxy : ‖x‖ ≤ ‖y‖) :
    (t ^ 2 + ‖y‖ ^ 2) ^ (-β / 2) ≤ (t ^ 2 + ‖x‖ ^ 2) ^ (-β / 2) :=
  Real.rpow_le_rpow_of_nonpos hpos
    (add_le_add_right (sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg y]) hxy) _)
    (by linarith)

/-- **Radial density monotonicity inequality (`ℝ≥0∞` form)**: if
`h, p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞` are radially antitone (`‖x‖ ≤ ‖y‖ → f y ≤ f x`), then for
every shift `u : EuclideanSpace ℝ (Fin d)`,
`∫⁻ x, h (x + u) * p x ≤ 2 * ∫⁻ x, h x * p x`. -/
theorem lemma_density_monotonicity {d : ℕ}
    {h p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hh : ∀ x y, ‖x‖ ≤ ‖y‖ → h y ≤ h x) (hp : ∀ x y, ‖x‖ ≤ ‖y‖ → p y ≤ p x)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), h (x + u) * p x ≤
      2 * ∫⁻ x : EuclideanSpace ℝ (Fin d), h x * p x := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ ‖x + u‖}
  have hS : MeasurableSet S :=
    measurableSet_le continuous_norm.measurable
      (continuous_norm.comp (continuous_id.add continuous_const)).measurable
  rw [← lintegral_add_compl (fun x ↦ h (x + u) * p x) hS, two_mul]
  refine add_le_add ?_ ?_
  · calc ∫⁻ x in S, h (x + u) * p x
        ≤ ∫⁻ x in S, h x * p x :=
          setLIntegral_mono' hS fun x hx ↦ mul_le_mul_left (hh x (x + u) hx) (p x)
      _ ≤ ∫⁻ x, h x * p x := setLIntegral_le_lintegral _ _
  · calc ∫⁻ x in Sᶜ, h (x + u) * p x
        ≤ ∫⁻ x in Sᶜ, h (x + u) * p (x + u) :=
          setLIntegral_mono' hS.compl fun x hx ↦
            mul_le_mul_right (hp (x + u) x (le_of_not_ge hx)) (h (x + u))
      _ ≤ ∫⁻ x, h (x + u) * p (x + u) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, h x * p x := lintegral_add_right_eq_self (fun x ↦ h x * p x) u

/-- **Radial density monotonicity inequality (real Bochner integral form)**: if
`h, p : EuclideanSpace ℝ (Fin d) → ℝ` are nonnegative and radially antitone, and both
`x ↦ h (x + u) * p x` and `x ↦ h x * p x` are Lebesgue integrable, then
`∫ x, h (x + u) * p x ≤ 2 * ∫ x, h x * p x`. -/
theorem lemma_density_monotonicity_real {d : ℕ}
    {h p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh0 : ∀ x, 0 ≤ h x) (hp0 : ∀ x, 0 ≤ p x)
    (hh : ∀ x y, ‖x‖ ≤ ‖y‖ → h y ≤ h x) (hp : ∀ x y, ‖x‖ ≤ ‖y‖ → p y ≤ p x)
    (u : EuclideanSpace ℝ (Fin d))
    (hint_shift : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ h (x + u) * p x))
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ h x * p x)) :
    ∫ x : EuclideanSpace ℝ (Fin d), h (x + u) * p x ≤
      2 * ∫ x : EuclideanSpace ℝ (Fin d), h x * p x := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ ‖x + u‖}
  have hS : MeasurableSet S :=
    measurableSet_le continuous_norm.measurable
      (continuous_norm.comp (continuous_id.add continuous_const)).measurable
  have hint_trans : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ h (x + u) * p (x + u)) :=
    hint.comp_add_right u
  rw [← integral_add_compl hS hint_shift, two_mul]
  refine add_le_add ?_ ?_
  · calc ∫ x in S, h (x + u) * p x
        ≤ ∫ x in S, h x * p x :=
          setIntegral_mono_on hint_shift.integrableOn hint.integrableOn hS fun x hx ↦
            mul_le_mul_of_nonneg_right (hh x (x + u) hx) (hp0 x)
      _ ≤ ∫ x, h x * p x :=
          setIntegral_le_integral hint (ae_of_all _ fun x ↦ mul_nonneg (hh0 x) (hp0 x))
  · calc ∫ x in Sᶜ, h (x + u) * p x
        ≤ ∫ x in Sᶜ, h (x + u) * p (x + u) :=
          setIntegral_mono_on hint_shift.integrableOn hint_trans.integrableOn hS.compl fun x hx ↦
            mul_le_mul_of_nonneg_left (hp (x + u) x (le_of_not_ge hx)) (hh0 (x + u))
      _ ≤ ∫ x, h (x + u) * p (x + u) :=
          setIntegral_le_integral hint_trans
            (ae_of_all _ fun x ↦ mul_nonneg (hh0 (x + u)) (hp0 (x + u)))
      _ = ∫ x, h x * p x := integral_add_right_eq_self (fun x ↦ h x * p x) u

/-! ### A Priori Upper Estimates for the Converted Graph Difference Kernel -/

private lemma edist_toLp_pair_rpow_neg_le_abs {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    edist (WithLp.toLp 2 (τ, x)) 0 ^ (-β) ≤ ENNReal.ofReal |τ| ^ (-β) := by
  rw [edist_dist, dist_zero_right, ENNReal.rpow_neg, ENNReal.rpow_neg]
  refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hβ)
  rw [WithLp.prod_norm_eq_of_L2]
  exact (Real.sqrt_sq (abs_nonneg τ)).symm.trans_le
    (Real.sqrt_le_sqrt (by simp [Real.norm_eq_abs, sq_abs]))

private lemma edist_toLp_pair_rpow_neg_le_norm {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    edist (WithLp.toLp 2 (τ, x)) 0 ^ (-β) ≤ edist x 0 ^ (-β) := by
  rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right, ENNReal.rpow_neg, ENNReal.rpow_neg]
  refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hβ)
  rw [WithLp.prod_norm_eq_of_L2]
  exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- Self-similar rescaling identity for `graphDiffKernel` in terms of the unit-time density
`stableTimeOneDensity d α C`. -/
lemma graphDiffKernel_eq_rescaled {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (β : ℝ)
    {τ : ℝ} (hτ : 0 < |τ|) (δ : EuclideanSpace ℝ (Fin d)) :
    graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) =
      ENNReal.ofReal (|τ| ^ (-β / α)) *
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          edist (WithLp.toLp 2 (τ / |τ| ^ (1 / α),
            Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) *
          ENNReal.ofReal (stableTimeOneDensity d α C x) := by
  have hα0 := hX.alpha_pos; have hα2 := hX.alpha_le_two; have hC := hX.scale_pos
  set s : ℝ := |τ| ^ (1 / α)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hτ _
  have hs_inv : s⁻¹ = |τ| ^ (-(1 / α)) := by dsimp [s]; rw [← Real.rpow_neg hτ.le]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    edist (WithLp.toLp 2 (τ, Real.sign τ • y + δ)) 0 ^ (-β)
  have hφ : Measurable φ :=
    (((WithLp.prod_continuous_toLp 2 ℝ _).comp (continuous_const.prodMk
      ((continuous_const_smul (Real.sign τ)).add continuous_const))).measurable.edist
      measurable_const).pow_const (-β)
  have hscale : ∀ x : EuclideanSpace ℝ (Fin d),
      φ (s • x) = ENNReal.ofReal (|τ| ^ (-β / α)) *
        edist (WithLp.toLp 2 (τ / s, Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) :=
    fun x ↦ by
      have hvec : WithLp.toLp 2 (τ, Real.sign τ • (s • x) + δ) =
          s • WithLp.toLp 2 (τ / s, Real.sign τ • x + |τ| ^ (-(1 / α)) • δ) := by
        apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
        · change τ = s * (τ / s); exact (mul_div_cancel₀ τ hs_pos.ne').symm
        · change Real.sign τ • (s • x) + δ = s • (Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)
          rw [smul_add, smul_comm (Real.sign τ) s x, ← hs_inv, smul_inv_smul₀ hs_pos.ne']
      have hnorm : ‖WithLp.toLp 2 (τ, Real.sign τ • (s • x) + δ)‖ =
          s * ‖WithLp.toLp 2 (τ / s, Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)‖ := by
        rw [hvec, norm_smul, Real.norm_of_nonneg hs_pos.le]
      dsimp only [φ]
      rw [edist_dist, dist_zero_right, hnorm, ENNReal.ofReal_mul hs_pos.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.ofReal_rpow_of_pos hs_pos, edist_dist, dist_zero_right]
      congr 2; dsimp [s]; rw [← Real.rpow_mul hτ.le]; congr 1; ring
  have hφs : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (s • x)) :=
    hφ.comp (continuous_const_smul s).measurable
  calc graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))
      = ∫⁻ y, φ y ∂(P.map (X |τ|)) :=
        (lintegral_map hφ (hX.isLevyProcess.measurable_eval hτ.le)).symm
    _ = ∫⁻ y, φ y ∂((P.map (X 1)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ s • x)) := by
        rw [hX.map_eq_smul_map_one hτ.le]
    _ = ∫⁻ x, φ (s • x) ∂(P.map (X 1)) :=
        lintegral_map hφ (continuous_const_smul s).measurable
    _ = ∫⁻ x, φ (s • x) * ENNReal.ofReal (stableTimeOneDensity d α C x) := by
        rw [hX.map_one_eq_withDensity,
          lintegral_withDensity_eq_lintegral_mul _
            (measurable_stableTimeOneDensity hα0 hα2 hC).ennreal_ofReal hφs]
        exact lintegral_congr fun _ ↦ mul_comm _ _
    _ = ∫⁻ x, ENNReal.ofReal (|τ| ^ (-β / α)) *
          (edist (WithLp.toLp 2 (τ / s, Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) *
            ENNReal.ofReal (stableTimeOneDensity d α C x)) :=
        lintegral_congr fun x ↦ by rw [hscale x, mul_assoc]
    _ = ENNReal.ofReal (|τ| ^ (-β / α)) *
          ∫⁻ x, edist (WithLp.toLp 2 (τ / s, Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) *
            ENNReal.ofReal (stableTimeOneDensity d α C x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma lintegral_ball_volume_le (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * r ^ d) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (-r) r) := by
    intro x hx j _
    have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact abs_le.mp (h1.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
      ≤ volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Icc (-r) r)) := measure_mono hsub
    _ = volume (Set.univ.pi fun _ : Fin d ↦ Icc (-r) r) :=
        hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
    _ = ∏ _j : Fin d, ENNReal.ofReal (2 * r) := by
        rw [volume_pi_pi]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * r ^ d) := by
        rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity), mul_pow]

private lemma lintegral_norm_rpow_neg_closedBall_le {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβd : β < d)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, edist x 0 ^ (-β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + β) * (1 - (2 : ℝ) ^ (β - d))⁻¹ * R ^ ((d : ℝ) - β)) := by
  have h1sub : 0 < 1 - (2 : ℝ) ^ (β - d) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
  have h0_null : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 := by
    have hd0 : 0 < d := by exact_mod_cast (hβ0.trans_lt hβd)
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨EuclideanSpace.single ⟨0, hd0⟩ 1, 0, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd0⟩) h; simp at h0⟩⟩
    exact measure_singleton 0
  let S (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (R * (2 : ℝ) ^ (-(k : ℤ))) \
      Metric.closedBall 0 (R * (2 : ℝ) ^ (-(k + 1 : ℤ)))
  have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ {0} ∪ ⋃ k : ℕ, S k := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · have hnp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hnl : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hex : ∃ m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) < ‖x‖ / R := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / ‖x‖) one_lt_two
        refine ⟨m, ?_⟩
        rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          inv_lt_comm₀ (pow_pos zero_lt_two _) (div_pos hnp hR), inv_div]
        exact hm.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ m))
      classical
      let k := Nat.find hex
      have hlo : R * (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖x‖ := by
        have := (lt_div_iff₀ hR).mp (Nat.find_spec hex); linarith
      have hhi : ‖x‖ ≤ R * (2 : ℝ) ^ (-(k : ℤ)) := by
        cases hk : k with
        | zero => simpa using hnl
        | succ m =>
          have h1 : ‖x‖ / R ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
            le_of_not_gt (Nat.find_min hex (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m) hk.symm))
          have h2 := (div_le_iff₀ hR).mp h1
          have hcast : (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by omega
          rw [hcast] at h2; linarith
      exact Or.inr (mem_iUnion.mpr ⟨k,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hhi,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hlo⟩)
  have hshell : ∀ k : ℕ, ∫⁻ x in S k, edist x 0 ^ (-β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + β) * R ^ ((d : ℝ) - β)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (β - d))) ^ k := fun k ↦ by
    have hS_m : MeasurableSet (S k) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    calc ∫⁻ x in S k, edist x 0 ^ (-β)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-β)) :=
          setLIntegral_mono' hS_m fun x hx ↦ by
            have hgt : R * (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖x‖ := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
            rw [edist_dist, dist_zero_right, ENNReal.rpow_neg,
              ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < R * (2 : ℝ) ^ (-(k + 1 : ℤ))),
              ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr
              (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hgt.le) hβ0)
      _ = ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-β)) * volume (S k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-β)) *
            ENNReal.ofReal ((2 : ℝ) ^ d * (R * (2 : ℝ) ^ (-(k : ℤ))) ^ d) := by
          gcongr
          exact (measure_mono sdiff_subset).trans (lintegral_ball_volume_le d (by positivity))
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + β) * R ^ ((d : ℝ) - β)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (β - d))) ^ k := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [show (2 : ℝ) ^ (-(k + 1 : ℤ)) = (2 : ℝ) ^ (-((k : ℝ) + 1)) from by
              rw [← Real.rpow_intCast]; push_cast; rfl,
            show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) from by
              rw [← Real.rpow_intCast]; push_cast; rfl,
            Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul zero_le_two, mul_pow,
            ← Real.rpow_natCast R d, ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ))) d,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) d,
            ← Real.rpow_natCast ((2 : ℝ) ^ (β - d)) k, ← Real.rpow_mul zero_le_two]
          calc R ^ (-β) * (2 : ℝ) ^ (-((k : ℝ) + 1) * -β) *
                ((2 : ℝ) ^ (d : ℝ) * (R ^ (d : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ))))
              = (R ^ (d : ℝ) * R ^ (-β)) *
                  ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + 1) * -β) *
                    (2 : ℝ) ^ (-(k : ℝ) * (d : ℝ))) := by ring
            _ = R ^ ((d : ℝ) - β) *
                  (2 : ℝ) ^ (((d : ℝ) + β) + (β - (d : ℝ)) * (k : ℝ)) := by
                rw [← Real.rpow_add hR, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                  sub_eq_add_neg]; congr 2; ring
            _ = (2 : ℝ) ^ ((d : ℝ) + β) * R ^ ((d : ℝ) - β) * (2 : ℝ) ^ ((β - (d : ℝ)) * k) := by
                rw [Real.rpow_add zero_lt_two]; ring
  calc ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, edist x 0 ^ (-β)
      ≤ (∫⁻ x in ({0} : Set _), edist x 0 ^ (-β)) +
          ∫⁻ x in ⋃ k : ℕ, S k, edist x 0 ^ (-β) :=
        (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, edist x 0 ^ (-β) := by
        rw [setLIntegral_measure_zero _ _ h0_null, zero_add]; exact lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + β) * R ^ ((d : ℝ) - β)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (β - d))) ^ k := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + β) * R ^ ((d : ℝ) - β)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - d)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + β) * (1 - (2 : ℝ) ^ (β - d))⁻¹ * R ^ ((d : ℝ) - β)) :=
        by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
            ← ENNReal.ofReal_inv_of_pos h1sub, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

private lemma lintegral_norm_rpow_neg_compl_ball_le {d : ℕ} {β : ℝ} (hβd : (d : ℝ) < β)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, edist x 0 ^ (-β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
        r ^ ((d : ℝ) - β)) := by
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg d).trans hβd.le
  have h1sub : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - β) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
  let S (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball 0 (r * (2 : ℝ) ^ k)
  have hcov : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ ⊆ ⋃ k : ℕ, S k := by
    intro x hx
    have hge : r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hex : ∃ m : ℕ, ‖x‖ / r < (2 : ℝ) ^ m := pow_unbounded_of_one_lt (‖x‖ / r) one_lt_two
    classical
    set m := Nat.find hex with hm_def
    have hm_spec : ‖x‖ / r < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hm_spec
      linarith [(one_le_div hr).mpr hge]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hlo : r * (2 : ℝ) ^ k ≤ ‖x‖ := by
      have h1 := (le_div_iff₀ hr).mp (le_of_not_gt (Nat.find_min hex (by omega : k < m))); linarith
    have hhi : ‖x‖ ≤ r * (2 : ℝ) ^ (k + 1) := by
      rw [hk, Nat.succ_eq_add_one] at hm_spec
      have h1 := (div_lt_iff₀ hr).mp hm_spec
      linarith [mul_comm ((2 : ℝ) ^ (k + 1)) r]
    exact mem_iUnion.mpr ⟨k, by simpa [Metric.mem_closedBall, dist_zero_right] using hhi,
      by simpa [Metric.mem_ball, dist_zero_right] using hlo⟩
  have hshell : ∀ k : ℕ, ∫⁻ x in S k, edist x 0 ^ (-β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := fun k ↦ by
    have hS_m : MeasurableSet (S k) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    calc ∫⁻ x in S k, edist x 0 ^ (-β)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-β)) :=
          setLIntegral_mono' hS_m fun x hx ↦ by
            have hge : r * (2 : ℝ) ^ k ≤ ‖x‖ := by
              simpa [Metric.mem_ball, dist_zero_right] using hx.2
            rw [edist_dist, dist_zero_right, ENNReal.rpow_neg,
              ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < r * (2 : ℝ) ^ k),
              ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hβ0)
      _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-β)) * volume (S k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-β)) *
            ENNReal.ofReal ((2 : ℝ) ^ d * (r * (2 : ℝ) ^ (k + 1)) ^ d) := by
          gcongr
          exact (measure_mono sdiff_subset).trans (lintegral_ball_volume_le d (by positivity))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, mul_pow, ← Real.rpow_natCast r d,
            ← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) d, ← Real.rpow_natCast (2 : ℝ) (k + 1),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) d,
            ← Real.rpow_natCast (2 : ℝ) (2 * d), ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - β)) k,
            ← Real.rpow_mul zero_le_two]
          calc r ^ (-β) * (2 : ℝ) ^ ((k : ℝ) * -β) *
                ((2 : ℝ) ^ (d : ℝ) * (r ^ (d : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (d : ℝ))))
              = (r ^ (d : ℝ) * r ^ (-β)) *
                  ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ ((k : ℝ) * -β) *
                    (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (d : ℝ))) := by ring
            _ = r ^ ((d : ℝ) - β) *
                  (2 : ℝ) ^ (((2 * d : ℕ) : ℝ) + ((d : ℝ) - β) * (k : ℝ)) := by
                rw [← Real.rpow_add hr, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                  sub_eq_add_neg]; congr 2; push_cast; ring
            _ = (2 : ℝ) ^ ((2 * d : ℕ) : ℝ) * r ^ ((d : ℝ) - β) *
                  (2 : ℝ) ^ (((d : ℝ) - β) * (k : ℝ)) := by
                rw [Real.rpow_add zero_lt_two]; ring
  calc ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, edist x 0 ^ (-β)
      ≤ ∑' k : ℕ, ∫⁻ x in S k, edist x 0 ^ (-β) :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
          r ^ ((d : ℝ) - β)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
          ← ENNReal.ofReal_inv_of_pos h1sub, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma lintegral_sign_smul_add_eq {d : ℕ} {τ : ℝ} (hτ : 0 < |τ|)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), g (Real.sign τ • x + u) = ∫⁻ y, g y := by
  rcases Real.sign_apply_eq_of_ne_zero τ (abs_pos.mp hτ) with hs | hs
  · rw [hs]
    have hcongr : (∫⁻ x : EuclideanSpace ℝ (Fin d), g ((-1 : ℝ) • x + u)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin d), g (-x + u) :=
      lintegral_congr fun x ↦ by simp
    rw [hcongr, lintegral_neg_eq_self (fun x ↦ g (x + u)), lintegral_add_right_eq_self g u]
  · rw [hs]
    have hcongr : (∫⁻ x : EuclideanSpace ℝ (Fin d), g ((1 : ℝ) • x + u)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin d), g (x + u) :=
      lintegral_congr fun x ↦ by simp
    rw [hcongr, lintegral_add_right_eq_self g u]

private lemma lintegral_stableTimeOneDensity_eq_one {d : ℕ} {α C : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (stableTimeOneDensity d α C x) = 1 := by
  have hint : Integrable (stableTimeOneDensity d α C) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_stableTimeOneDensity_eq_one hα0 hα2 hC]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (stableTimeOneDensity_nonneg d α C)),
    integral_stableTimeOneDensity_eq_one hα0 hα2 hC, ENNReal.ofReal_one]

/-- Helper decomposing `graphDiffKernel` into the near-origin, far-shifted, small-ball, and
annular regions used in the spatial kernel bounds. -/
private lemma graphDiffKernel_delta_decomp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {β K : ℝ} (hβ0 : 0 ≤ β) (hK_pos : 0 < K)
    (hK : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      stableTimeOneDensity d α C x ≤ K * ‖x‖ ^ (-(d : ℝ) - α))
    {τ : ℝ} (hτ : 0 < |τ|) {δ : EuclideanSpace ℝ (Fin d)} (hδ : 0 < ‖δ‖) :
    graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β)) +
      ENNReal.ofReal (K * (2 : ℝ) ^ ((d : ℝ) + α) * |τ| ^ (1 + (d : ℝ) / α - β / α) *
        ‖δ‖ ^ (-(d : ℝ) - α)) *
        (ENNReal.ofReal ((2 : ℝ) ^ d * (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β)) +
          ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (-(1 / α)) * ‖δ‖) \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (1 - 1 / α)), edist y 0 ^ (-β)) := by
  have hα0 := hX.alpha_pos; have hα2 := hX.alpha_le_two; have hC := hX.scale_pos
  have hp_int := lintegral_stableTimeOneDensity_eq_one (d := d) hα0 hα2 hC
  rw [graphDiffKernel_eq_rescaled hX β hτ δ]
  set τt : ℝ := τ / |τ| ^ (1 / α)
  set rτ : ℝ := |τ| ^ (1 - 1 / α)
  set δt : EuclideanSpace ℝ (Fin d) := |τ| ^ (-(1 / α)) • δ
  set rδ : ℝ := |τ| ^ (-(1 / α)) * ‖δ‖
  have hrτ_pos : 0 < rτ := Real.rpow_pos_of_pos hτ _
  have hrδ_pos : 0 < rδ := mul_pos (Real.rpow_pos_of_pos hτ _) hδ
  have hδt_norm : ‖δt‖ = rδ := by
    dsimp [δt, rδ]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
  have hτt_abs : |τt| = rτ := by
    dsimp [τt, rτ]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _), Real.rpow_sub hτ, Real.rpow_one]
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    edist (WithLp.toLp 2 (τt, Real.sign τ • x + δt)) 0 ^ (-β) *
      ENNReal.ofReal (stableTimeOneDensity d α C x)
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (rδ / 2)
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | rδ < ‖Real.sign τ • x + δt‖}
  let D₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | rδ / 2 < ‖x‖ ∧ ‖Real.sign τ • x + δt‖ < rτ}
  let D₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | rδ / 2 < ‖x‖ ∧ rτ ≤ ‖Real.sign τ • x + δt‖ ∧ ‖Real.sign τ • x + δt‖ ≤ rδ}
  have hA_m : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hB_m : MeasurableSet B := measurableSet_lt measurable_const
    ((continuous_const_smul _).add continuous_const).norm.measurable
  have hD₁_m : MeasurableSet D₁ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt ((continuous_const_smul _).add continuous_const).norm.measurable
        measurable_const)
  have hD₂_m : MeasurableSet D₂ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      ((measurableSet_le measurable_const
        ((continuous_const_smul _).add continuous_const).norm.measurable).inter
        (measurableSet_le ((continuous_const_smul _).add continuous_const).norm.measurable
          measurable_const))
  have hcov : (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ A ∪ (B ∪ (D₁ ∪ D₂)) := by
    intro x _
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · have hxgt : rδ / 2 < ‖x‖ := by
        simpa [A, Metric.mem_closedBall, dist_zero_right] using hxA
      by_cases hxB : x ∈ B
      · exact Or.inr (Or.inl hxB)
      · by_cases hlt : ‖Real.sign τ • x + δt‖ < rτ
        · exact Or.inr (Or.inr (Or.inl ⟨hxgt, hlt⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hxgt, not_lt.mp hlt, not_lt.mp hxB⟩))
  have hpart : ∫⁻ x, g x ≤ (∫⁻ x in A, g x) + (∫⁻ x in B, g x) +
      ((∫⁻ x in D₁, g x) + (∫⁻ x in D₂, g x)) := by
    calc ∫⁻ x, g x = ∫⁻ x in univ, g x := by simp [Measure.restrict_univ]
      _ ≤ (∫⁻ x in A, g x) + ((∫⁻ x in B, g x) + ((∫⁻ x in D₁, g x) + (∫⁻ x in D₂, g x))) :=
          (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
            (add_le_add_right ((lintegral_union_le _ _ _).trans
              (add_le_add_right (lintegral_union_le _ _ _) _)) _))
      _ = (∫⁻ x in A, g x) + (∫⁻ x in B, g x) + ((∫⁻ x in D₁, g x) + (∫⁻ x in D₂, g x)) := by
          ac_rfl
  have hA_le : ∫⁻ x in A, g x ≤ ENNReal.ofReal ((2 : ℝ) ^ β * rδ ^ (-β)) := by
    have hpt : ∀ x ∈ A, g x ≤ ENNReal.ofReal ((2 : ℝ) ^ β * rδ ^ (-β)) *
        ENNReal.ofReal (stableTimeOneDensity d α C x) := fun x hx ↦ by
      have hxle : ‖x‖ ≤ rδ / 2 := by simpa [A, Metric.mem_closedBall, dist_zero_right] using hx
      have hsn : ‖Real.sign τ • x‖ = ‖x‖ := by
        rcases Real.sign_apply_eq_of_ne_zero τ (abs_pos.mp hτ) with hs | hs <;> simp [hs]
      have hge : rδ / 2 ≤ ‖Real.sign τ • x + δt‖ := by
        have htri := norm_add_le (Real.sign τ • x + δt) (-(Real.sign τ • x))
        rw [add_neg_cancel_comm, hδt_norm, norm_neg, hsn] at htri; linarith
      have h1 : edist (WithLp.toLp 2 (τt, Real.sign τ • x + δt)) 0 ^ (-β) ≤
          ENNReal.ofReal ((rδ / 2) ^ (-β)) := by
        refine (edist_toLp_pair_rpow_neg_le_norm hβ0 _ _).trans ?_
        rw [edist_dist, dist_zero_right, ENNReal.rpow_neg,
          ← ENNReal.ofReal_rpow_of_pos (half_pos hrδ_pos), ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hβ0)
      rw [show (rδ / 2) ^ (-β) = (2 : ℝ) ^ β * rδ ^ (-β) by
        rw [div_eq_mul_inv, Real.mul_rpow hrδ_pos.le (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]] at h1
      exact mul_le_mul_left h1 _
    exact (setLIntegral_mono' hA_m hpt).trans ((setLIntegral_le_lintegral _ _).trans
      (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hp_int, mul_one]))
  have hB_le : ∫⁻ x in B, g x ≤ ENNReal.ofReal (rδ ^ (-β)) := by
    have hpt : ∀ x ∈ B, g x ≤ ENNReal.ofReal (rδ ^ (-β)) *
        ENNReal.ofReal (stableTimeOneDensity d α C x) := fun x hx ↦
      mul_le_mul_left ((edist_toLp_pair_rpow_neg_le_norm hβ0 _ _).trans (by
        rw [edist_dist, dist_zero_right, ENNReal.rpow_neg, ← ENNReal.ofReal_rpow_of_pos hrδ_pos,
          ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hx)) hβ0))) _
    exact (setLIntegral_mono' hB_m hpt).trans ((setLIntegral_le_lintegral _ _).trans
      (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hp_int, mul_one]))
  set Ptail : ℝ := K * (2 : ℝ) ^ ((d : ℝ) + α) * rδ ^ (-(d : ℝ) - α)
  have hp_tail : ∀ x : EuclideanSpace ℝ (Fin d), rδ / 2 < ‖x‖ →
      ENNReal.ofReal (stableTimeOneDensity d α C x) ≤ ENNReal.ofReal Ptail := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal
      ((hK x (norm_pos_iff.mp ((half_pos hrδ_pos).trans hx))).trans ?_)
    have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hrδ_pos) hx.le
      (by linarith [Nat.cast_nonneg (α := ℝ) d] : -(d : ℝ) - α ≤ 0)
    rw [show (rδ / 2) ^ (-(d : ℝ) - α) = (2 : ℝ) ^ ((d : ℝ) + α) * rδ ^ (-(d : ℝ) - α) by
      rw [div_eq_mul_inv, Real.mul_rpow hrδ_pos.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring, mul_comm]] at hpow
    calc K * ‖x‖ ^ (-(d : ℝ) - α) ≤ K * ((2 : ℝ) ^ ((d : ℝ) + α) * rδ ^ (-(d : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left hpow hK_pos.le
      _ = Ptail := by dsimp [Ptail]; ring
  have hD₁_le : ∫⁻ x in D₁, g x ≤ ENNReal.ofReal Ptail *
      ENNReal.ofReal ((2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) := by
    have hpt : ∀ x ∈ D₁, g x ≤ ENNReal.ofReal Ptail *
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ).indicator
          (fun _ ↦ ENNReal.ofReal (rτ ^ (-β))) (Real.sign τ • x + δt)) := fun x hx ↦ by
      rw [indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.le),
        mul_comm]
      exact mul_le_mul' ((edist_toLp_pair_rpow_neg_le_abs hβ0 _ _).trans_eq
        (by rw [hτt_abs, ENNReal.ofReal_rpow_of_pos hrτ_pos])) (hp_tail x hx.1)
    calc ∫⁻ x in D₁, g x
        ≤ ∫⁻ x, ENNReal.ofReal Ptail *
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ).indicator
              (fun _ ↦ ENNReal.ofReal (rτ ^ (-β))) (Real.sign τ • x + δt)) :=
          (setLIntegral_mono' hD₁_m hpt).trans (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal Ptail * (ENNReal.ofReal (rτ ^ (-β)) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sign_smul_add_eq hτ δt,
            lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      _ ≤ ENNReal.ofReal Ptail * (ENNReal.ofReal (rτ ^ (-β)) *
            ENNReal.ofReal ((2 : ℝ) ^ d * rτ ^ d)) := by
          gcongr; exact lintegral_ball_volume_le d hrτ_pos.le
      _ = ENNReal.ofReal Ptail * ENNReal.ofReal ((2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 2
          rw [← Real.rpow_natCast rτ d, mul_left_comm, ← Real.rpow_add hrτ_pos,
            show -β + (d : ℝ) = (d : ℝ) - β by ring]
  let Ann : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 rδ \ Metric.ball 0 rτ
  have hD₂_le : ∫⁻ x in D₂, g x ≤ ENNReal.ofReal Ptail * ∫⁻ y in Ann, edist y 0 ^ (-β) := by
    have hAnn_m : MeasurableSet Ann :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hpt : ∀ x ∈ D₂, g x ≤ ENNReal.ofReal Ptail *
        (Ann.indicator (fun y ↦ edist y 0 ^ (-β)) (Real.sign τ • x + δt)) := fun x hx ↦ by
      have hmem : Real.sign τ • x + δt ∈ Ann :=
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.2,
         by simpa [Metric.mem_ball, dist_zero_right] using hx.2.1⟩
      rw [indicator_of_mem hmem, mul_comm]
      exact mul_le_mul' (edist_toLp_pair_rpow_neg_le_norm hβ0 _ _) (hp_tail x hx.1)
    calc ∫⁻ x in D₂, g x
        ≤ ∫⁻ x, ENNReal.ofReal Ptail *
            (Ann.indicator (fun y ↦ edist y 0 ^ (-β)) (Real.sign τ • x + δt)) :=
          (setLIntegral_mono' hD₂_m hpt).trans (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal Ptail * ∫⁻ y in Ann, edist y 0 ^ (-β) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sign_smul_add_eq hτ δt,
            lintegral_indicator hAnn_m]
  have hAB_eq : ENNReal.ofReal (|τ| ^ (-β / α)) *
      (ENNReal.ofReal ((2 : ℝ) ^ β * rδ ^ (-β)) + ENNReal.ofReal (rδ ^ (-β))) =
      ENNReal.ofReal (((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show rδ ^ (-β) = |τ| ^ (β / α) * ‖δ‖ ^ (-β) by
      dsimp [rδ]; rw [Real.mul_rpow (by positivity) hδ.le, ← Real.rpow_mul hτ.le]; congr 2; ring]
    calc |τ| ^ (-β / α) * ((2 : ℝ) ^ β * (|τ| ^ (β / α) * ‖δ‖ ^ (-β)) +
          |τ| ^ (β / α) * ‖δ‖ ^ (-β))
        = (|τ| ^ (-β / α) * |τ| ^ (β / α)) * (((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β)) := by ring
      _ = ((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β) := by
          rw [← Real.rpow_add hτ, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
  have hPtail_eq : ENNReal.ofReal (|τ| ^ (-β / α)) * ENNReal.ofReal Ptail =
      ENNReal.ofReal (K * (2 : ℝ) ^ ((d : ℝ) + α) * |τ| ^ (1 + (d : ℝ) / α - β / α) *
        ‖δ‖ ^ (-(d : ℝ) - α)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hrδ_pow : rδ ^ (-(d : ℝ) - α) = |τ| ^ (1 + (d : ℝ) / α) * ‖δ‖ ^ (-(d : ℝ) - α) := by
      dsimp [rδ]; rw [Real.mul_rpow (by positivity) hδ.le, ← Real.rpow_mul hτ.le]
      congr 2; field_simp [hα0.ne']; ring
    dsimp only [Ptail]; rw [hrδ_pow]
    calc |τ| ^ (-β / α) * (K * (2 : ℝ) ^ ((d : ℝ) + α) *
          (|τ| ^ (1 + (d : ℝ) / α) * ‖δ‖ ^ (-(d : ℝ) - α)))
        = K * (2 : ℝ) ^ ((d : ℝ) + α) * (|τ| ^ (-β / α) * |τ| ^ (1 + (d : ℝ) / α)) *
            ‖δ‖ ^ (-(d : ℝ) - α) := by ring
      _ = K * (2 : ℝ) ^ ((d : ℝ) + α) * |τ| ^ (1 + (d : ℝ) / α - β / α) *
            ‖δ‖ ^ (-(d : ℝ) - α) := by rw [← Real.rpow_add hτ]; congr 3; ring
  calc ENNReal.ofReal (|τ| ^ (-β / α)) * ∫⁻ x, g x
      ≤ ENNReal.ofReal (|τ| ^ (-β / α)) *
          ((ENNReal.ofReal ((2 : ℝ) ^ β * rδ ^ (-β)) + ENNReal.ofReal (rδ ^ (-β))) +
            (ENNReal.ofReal Ptail * ENNReal.ofReal ((2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) +
              ENNReal.ofReal Ptail * ∫⁻ y in Ann, edist y 0 ^ (-β))) := by
        gcongr; exact hpart.trans (add_le_add (add_le_add hA_le hB_le) (add_le_add hD₁_le hD₂_le))
    _ = ENNReal.ofReal (((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β)) +
          ENNReal.ofReal (K * (2 : ℝ) ^ ((d : ℝ) + α) * |τ| ^ (1 + (d : ℝ) / α - β / α) *
            ‖δ‖ ^ (-(d : ℝ) - α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) +
              ∫⁻ y in Ann, edist y 0 ^ (-β)) := by
        rw [mul_add, hAB_eq, ← mul_add (ENNReal.ofReal Ptail), ← mul_assoc, hPtail_eq]

/-- Algebraic combiner for `graphDiffKernel_delta_decomp`: turns a bound on the annular integral
together with three real term inequalities into the final spatial kernel bound. -/
private lemma graphDiffKernel_delta_combine {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {β K : ℝ} (hβ0 : 0 ≤ β) (hK_pos : 0 < K)
    (hK : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      stableTimeOneDensity d α C x ≤ K * ‖x‖ ^ (-(d : ℝ) - α))
    {τ : ℝ} (hτ : 0 < |τ|) {δ : EuclideanSpace ℝ (Fin d)} (hδ : 0 < ‖δ‖)
    {cAnn vAnn bound : ℝ} (hcAnn : 0 ≤ cAnn) (hvAnn : 0 ≤ vAnn)
    (hAnn : ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (-(1 / α)) * ‖δ‖) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (1 - 1 / α)), edist y 0 ^ (-β) ≤
      ENNReal.ofReal (cAnn * vAnn))
    (hbase : ‖δ‖ ^ (-β) ≤ bound)
    (hD1 : |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
        (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β) ≤ bound)
    (hD2 : |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) * vAnn ≤ bound) :
    graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ β + 1) +
        K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn)) * bound) := by
  calc graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))
      ≤ ENNReal.ofReal (((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β)) +
          ENNReal.ofReal (K * (2 : ℝ) ^ ((d : ℝ) + α) * |τ| ^ (1 + (d : ℝ) / α - β / α) *
            ‖δ‖ ^ (-(d : ℝ) - α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ d * (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β)) +
              ENNReal.ofReal (cAnn * vAnn)) :=
        (graphDiffKernel_delta_decomp hX hβ0 hK_pos hK hτ hδ).trans (by gcongr)
    _ = ENNReal.ofReal (((2 : ℝ) ^ β + 1) * ‖δ‖ ^ (-β) +
          K * (2 : ℝ) ^ ((d : ℝ) + α) * (2 : ℝ) ^ d *
            (|τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
              (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β)) +
          K * (2 : ℝ) ^ ((d : ℝ) + α) * cAnn *
            (|τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) * vAnn)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ β + 1) +
          K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn)) * bound) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (2 : ℝ) ^ β + 1)
        have h1 := mul_le_mul_of_nonneg_left hD1
          (by positivity : 0 ≤ K * (2 : ℝ) ^ ((d : ℝ) + α) * (2 : ℝ) ^ d)
        have h2 := mul_le_mul_of_nonneg_left hD2
          (by positivity : 0 ≤ K * (2 : ℝ) ^ ((d : ℝ) + α) * cAnn)
        linarith

/-- **Kernel upper estimates for the converted graph kernel**: for an isotropic `α`-stable Lévy
process `X` (`α ∈ (0, 2]`) in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), `β ≥ 0`, `0 < |τ| ≤ 1`,
and `‖δ‖ ≤ 1`, provides all six temporal and spatial upper bounds in `ℝ≥0∞` with uniform positive
constants independent of `(τ, δ)`, assuming the sharp threshold `β ≤ d + 1` in the spatial bounds
where `β` can exceed `d`. -/
theorem lemma_kernel_estimate_graph {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ τ δ, 0 < |τ| → graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤ ENNReal.ofReal (|τ| ^ (-β))) ∧
    (β < d → ∃ C₁ > 0, ∀ τ δ, 0 < |τ| → |τ| ≤ 1 →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤ ENNReal.ofReal (C₁ * |τ| ^ (-β / α))) ∧
    ((d : ℝ) < β → ∃ C₂ > 0, ∀ τ δ, 0 < |τ| → |τ| ≤ 1 →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
        ENNReal.ofReal (C₂ * |τ| ^ ((1 - 1 / α) * (d : ℝ) - β))) ∧
    (α ≤ 1 → β ≤ (d : ℝ) + 1 → ∃ C₃ > 0, ∀ τ δ, 0 < |τ| → |τ| ≤ ‖δ‖ → ‖δ‖ ≤ 1 →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤ ENNReal.ofReal (C₃ * ‖δ‖ ^ (-β))) ∧
    (1 ≤ α → β < d → ∃ C₄ > 0, ∀ τ δ, 0 < |τ| → |τ| ≤ ‖δ‖ ^ α → ‖δ‖ ≤ 1 →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤ ENNReal.ofReal (C₄ * ‖δ‖ ^ (-β))) ∧
    (1 ≤ α → (d : ℝ) < β → β ≤ (d : ℝ) + 1 → ∃ C₅ > 0, ∀ τ δ, 0 < |τ| → |τ| ≤ ‖δ‖ ^ α →
      ‖δ‖ ≤ 1 → graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
        ENNReal.ofReal (C₅ * ‖δ‖ ^ ((α - 1) * (d : ℝ) - α * β))) := by
  have hP := hX.isLevyProcess.isProbabilityMeasure
  have hα0 := hX.alpha_pos; have hα2 := hX.alpha_le_two; have hC := hX.scale_pos
  obtain ⟨M, hM_pos, hM⟩ := exists_stableTimeOneDensity_le (d := d) hα0 hα2 hC
  obtain ⟨K, hK_pos, hK⟩ := exists_stableTimeOneDensity_le_norm_rpow (d := d) hα0 hα2 hC
  have htau_mono : ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
        ENNReal.ofReal (2 * |τ| ^ (-β / α)) *
          ∫⁻ x : EuclideanSpace ℝ (Fin d),
            edist (WithLp.toLp 2 (|τ| ^ (1 - 1 / α), x)) 0 ^ (-β) *
            ENNReal.ofReal (stableTimeOneDensity d α C x) := by
    intro τ δ hτ
    rw [graphDiffKernel_eq_rescaled hX β hτ δ]
    set τt : ℝ := τ / |τ| ^ (1 / α)
    set δt : EuclideanSpace ℝ (Fin d) := |τ| ^ (-(1 / α)) • δ
    have hτt_abs : |τt| = |τ| ^ (1 - 1 / α) := by
      dsimp [τt]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _), Real.rpow_sub hτ, Real.rpow_one]
    have hsign_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        edist (WithLp.toLp 2 (τt, Real.sign τ • x + δt)) 0 ^ (-β) =
          edist (WithLp.toLp 2 (|τt|, x + Real.sign τ • δt)) 0 ^ (-β) := fun x ↦ by
      congr 1
      rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right,
        WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have h1 : ‖τt‖ ^ 2 = ‖|τt|‖ ^ 2 := by simp [Real.norm_eq_abs]
      have h2 : ‖Real.sign τ • x + δt‖ = ‖x + Real.sign τ • δt‖ := by
        rcases Real.sign_apply_eq_of_ne_zero τ (abs_pos.mp hτ) with hs | hs
        · rw [hs]; simp only [neg_smul, one_smul]
          rw [show -x + δt = -(x + -δt) by abel, norm_neg]
        · rw [hs]; simp
      rw [h1, h2]
    simp_rw [hsign_eq, hτt_abs]
    have hmono := lemma_density_monotonicity (d := d)
      (h := fun x ↦ edist (WithLp.toLp 2 (|τ| ^ (1 - 1 / α), x)) 0 ^ (-β))
      (p := fun x ↦ ENNReal.ofReal (stableTimeOneDensity d α C x))
      (fun x y hxy ↦ by
        rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right, ENNReal.rpow_neg,
          ENNReal.rpow_neg]
        refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hβ0)
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        exact Real.sqrt_le_sqrt (add_le_add_right
          (sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg y]) hxy) _))
      (fun x y hxy ↦ ENNReal.ofReal_le_ofReal (stableTimeOneDensity_antitoneOn_norm hα0 hα2 hC hxy))
      (Real.sign τ • δt)
    calc ENNReal.ofReal (|τ| ^ (-β / α)) *
          ∫⁻ x, edist (WithLp.toLp 2 (|τ| ^ (1 - 1 / α), x + Real.sign τ • δt)) 0 ^ (-β) *
            ENNReal.ofReal (stableTimeOneDensity d α C x)
        ≤ ENNReal.ofReal (|τ| ^ (-β / α)) *
            (2 * ∫⁻ x, edist (WithLp.toLp 2 (|τ| ^ (1 - 1 / α), x)) 0 ^ (-β) *
              ENNReal.ofReal (stableTimeOneDensity d α C x)) := by gcongr
      _ = ENNReal.ofReal (2 * |τ| ^ (-β / α)) *
            ∫⁻ x, edist (WithLp.toLp 2 (|τ| ^ (1 - 1 / α), x)) 0 ^ (-β) *
              ENNReal.ofReal (stableTimeOneDensity d α C x) := by
          rw [← mul_assoc, show ENNReal.ofReal (|τ| ^ (-β / α)) * 2 =
            ENNReal.ofReal (2 * |τ| ^ (-β / α)) from by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]]
  have hexp_tau : ∀ {τ : ℝ}, 0 < |τ| →
      |τ| ^ (1 + (d : ℝ) / α - β / α) * (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β) =
        |τ| ^ ((d : ℝ) + 1 - β) := fun {τ} hτ ↦ by
    rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]; congr 1; ring
  have hexp_delta : ∀ {τ : ℝ} {δ : EuclideanSpace ℝ (Fin d)}, 0 < |τ| → 0 < ‖δ‖ →
      |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
        (|τ| ^ (-(1 / α)) * ‖δ‖) ^ ((d : ℝ) - β) = |τ| * ‖δ‖ ^ (-α - β) := fun {τ δ} hτ hδ ↦ by
    rw [Real.mul_rpow (by positivity) hδ.le, ← Real.rpow_mul hτ.le]
    calc |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
          (|τ| ^ (-(1 / α) * ((d : ℝ) - β)) * ‖δ‖ ^ ((d : ℝ) - β))
        = (|τ| ^ (1 + (d : ℝ) / α - β / α) * |τ| ^ (-(1 / α) * ((d : ℝ) - β))) *
            (‖δ‖ ^ (-(d : ℝ) - α) * ‖δ‖ ^ ((d : ℝ) - β)) := by ring
      _ = |τ| ^ (1 : ℝ) * ‖δ‖ ^ (-α - β) := by
          rw [← Real.rpow_add hτ, ← Real.rpow_add hδ]
          congr 2 <;> [ring; ring]
      _ = |τ| * ‖δ‖ ^ (-α - β) := by rw [Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: trivial `|τ| ^ (-β)`
    intro τ δ hτ
    calc graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))
        ≤ ∫⁻ _ω, ENNReal.ofReal |τ| ^ (-β) ∂P :=
          lintegral_mono fun ω ↦ edist_toLp_pair_rpow_neg_le_abs hβ0 τ _
      _ = ENNReal.ofReal (|τ| ^ (-β)) := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_rpow_of_pos hτ]
  · -- Part 2: `β < d`, `|τ| ^ (-β / α)`
    intro hβd
    have hmom_lt := hX.lintegral_edist_rpow_neg_lt_top hβ0 hβd
    have hmom_eq : ∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ (-β) *
        ENNReal.ofReal (stableTimeOneDensity d α C x) < ⊤ := by
      have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ edist y 0 ^ (-β)) :=
        measurable_edist_left.pow_const (-β)
      have h1 : (∫⁻ ω, edist (X 1 ω) 0 ^ (-β) ∂P) =
          ∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ (-β) *
            ENNReal.ofReal (stableTimeOneDensity d α C x) := by
        rw [← lintegral_map hm (hX.isLevyProcess.measurable_eval zero_le_one),
          hX.map_one_eq_withDensity,
          lintegral_withDensity_eq_lintegral_mul _
            (measurable_stableTimeOneDensity hα0 hα2 hC).ennreal_ofReal hm]
        exact lintegral_congr fun _ ↦ mul_comm _ _
      rwa [← h1]
    set I0 : ℝ := (∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ (-β) *
      ENNReal.ofReal (stableTimeOneDensity d α C x)).toReal
    set C₁ : ℝ := 2 * I0 + 1
    refine ⟨C₁, by positivity, fun τ δ hτ _ ↦ ?_⟩
    calc graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))
        ≤ ENNReal.ofReal (2 * |τ| ^ (-β / α)) *
            ∫⁻ x, edist x 0 ^ (-β) * ENNReal.ofReal (stableTimeOneDensity d α C x) :=
          (htau_mono τ δ hτ).trans (mul_le_mul_right (lintegral_mono fun x ↦
            mul_le_mul_left (edist_toLp_pair_rpow_neg_le_norm hβ0 _ x) _) _)
      _ = ENNReal.ofReal ((2 * I0) * |τ| ^ (-β / α)) := by
          rw [show (∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ (-β) *
                ENNReal.ofReal (stableTimeOneDensity d α C x)) = ENNReal.ofReal I0 from
              (ENNReal.ofReal_toReal hmom_eq.ne).symm,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C₁ * |τ| ^ (-β / α)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith)
            (Real.rpow_nonneg hτ.le _))
  · -- Part 3: `d < β`, `|τ| ^ ((1 - 1 / α) * d - β)`
    intro hβd
    have hratio : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - β) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
    set C₂ : ℝ := 2 * (M * (2 : ℝ) ^ d + M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹)
    refine ⟨C₂, by positivity, fun τ δ hτ _ ↦ ?_⟩
    set rτ : ℝ := |τ| ^ (1 - 1 / α)
    have hrτ_pos : 0 < rτ := Real.rpow_pos_of_pos hτ _
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
      edist (WithLp.toLp 2 (rτ, x)) 0 ^ (-β) * ENNReal.ofReal (stableTimeOneDensity d α C x)
    have hball_le : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ, f x ≤
        ENNReal.ofReal (M * (2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) := by
      have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ,
          f x ≤ ENNReal.ofReal (M * rτ ^ (-β)) := fun x _ ↦ by
        rw [ENNReal.ofReal_mul hM_pos.le, mul_comm]
        exact mul_le_mul' ((edist_toLp_pair_rpow_neg_le_abs hβ0 _ _).trans_eq
          (by rw [abs_of_pos hrτ_pos, ENNReal.ofReal_rpow_of_pos hrτ_pos]))
          (ENNReal.ofReal_le_ofReal (hM x))
      calc ∫⁻ x in Metric.ball 0 rτ, f x
          ≤ ENNReal.ofReal (M * rτ ^ (-β)) * ENNReal.ofReal ((2 : ℝ) ^ d * rτ ^ d) :=
            ((setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt).trans_eq
              (setLIntegral_const _ _)).trans (mul_le_mul_right ((measure_mono
                Metric.ball_subset_closedBall).trans (lintegral_ball_volume_le d hrτ_pos.le)) _)
        _ = ENNReal.ofReal (M * (2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            rw [← Real.rpow_natCast rτ d]
            calc M * rτ ^ (-β) * ((2 : ℝ) ^ d * rτ ^ (d : ℝ))
                = M * (2 : ℝ) ^ d * (rτ ^ (d : ℝ) * rτ ^ (-β)) := by ring
              _ = M * (2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β) := by
                  rw [← Real.rpow_add hrτ_pos, sub_eq_add_neg]
    have hcompl_le : ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ)ᶜ, f x ≤
        ENNReal.ofReal (M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
          rτ ^ ((d : ℝ) - β)) := by
      calc ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ)ᶜ, f x
          ≤ ENNReal.ofReal M *
              ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ)ᶜ, edist x 0 ^ (-β) :=
            (setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl fun x _ ↦ by
              rw [mul_comm]; exact mul_le_mul' (edist_toLp_pair_rpow_neg_le_norm hβ0 _ _)
                (ENNReal.ofReal_le_ofReal (hM x))).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((2 : ℝ) ^ (2 * d) *
              (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ * rτ ^ ((d : ℝ) - β)) := by
            gcongr; exact lintegral_norm_rpow_neg_compl_ball_le hβd hrτ_pos
        _ = ENNReal.ofReal (M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
              rτ ^ ((d : ℝ) - β)) := by rw [← ENNReal.ofReal_mul hM_pos.le]; congr 1; ring
    calc graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))
        ≤ ENNReal.ofReal (2 * |τ| ^ (-β / α)) *
            ((∫⁻ x in Metric.ball 0 rτ, f x) + ∫⁻ x in (Metric.ball 0 rτ)ᶜ, f x) := by
          rw [lintegral_add_compl f Metric.isOpen_ball.measurableSet]; exact htau_mono τ δ hτ
      _ ≤ ENNReal.ofReal (2 * |τ| ^ (-β / α)) *
            (ENNReal.ofReal (M * (2 : ℝ) ^ d * rτ ^ ((d : ℝ) - β)) +
              ENNReal.ofReal (M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
                rτ ^ ((d : ℝ) - β))) := by gcongr
      _ = ENNReal.ofReal (C₂ * |τ| ^ ((1 - 1 / α) * (d : ℝ) - β)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [show rτ ^ ((d : ℝ) - β) = |τ| ^ ((1 - 1 / α) * ((d : ℝ) - β)) from by
            dsimp [rτ]; rw [← Real.rpow_mul hτ.le]]
          calc 2 * |τ| ^ (-β / α) * (M * (2 : ℝ) ^ d * |τ| ^ ((1 - 1 / α) * ((d : ℝ) - β)) +
                M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
                  |τ| ^ ((1 - 1 / α) * ((d : ℝ) - β)))
              = C₂ * (|τ| ^ (-β / α) * |τ| ^ ((1 - 1 / α) * ((d : ℝ) - β))) := by
                dsimp [C₂]; ring
            _ = C₂ * |τ| ^ ((1 - 1 / α) * (d : ℝ) - β) := by
                rw [← Real.rpow_add hτ]; congr 2; ring
  · -- Part 4: `α ≤ 1`, `β ≤ d + 1`, `|τ| ≤ ‖δ‖ ≤ 1` → `C₃ * ‖δ‖ ^ (-β)`
    intro hα1 hβ_le
    have hD1_bound : ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| → |τ| ≤ ‖δ‖ → ‖δ‖ ≤ 1 →
        |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
          (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β) ≤ ‖δ‖ ^ (-β) := fun τ δ hτ hτδ hδ1 ↦ by
      have hδ_pos : 0 < ‖δ‖ := hτ.trans_le hτδ
      calc |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
            (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β)
          = |τ| ^ ((d : ℝ) + 1 - β) * ‖δ‖ ^ (-(d : ℝ) - α) := by
            rw [mul_right_comm, hexp_tau hτ]
        _ ≤ ‖δ‖ ^ ((d : ℝ) + 1 - β) * ‖δ‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.le hτδ (by linarith)) (by positivity)
        _ = ‖δ‖ ^ (1 - α) * ‖δ‖ ^ (-β) := by
            rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]; congr 1; ring
        _ ≤ 1 * ‖δ‖ ^ (-β) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hδ_pos.le hδ1 (sub_nonneg.mpr hα1)) (by positivity)
        _ = ‖δ‖ ^ (-β) := one_mul _
    rcases lt_trichotomy β (d : ℝ) with hβd | rfl | hβd
    · have h1sub : 0 < 1 - (2 : ℝ) ^ (β - d) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
      set cAnn : ℝ := (2 : ℝ) ^ ((d : ℝ) + β) * (1 - (2 : ℝ) ^ (β - d))⁻¹
      refine ⟨((2 : ℝ) ^ β + 1) + K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn),
        by positivity, fun τ δ hτ hτδ hδ1 ↦ ?_⟩
      have hδ_pos : 0 < ‖δ‖ := hτ.trans_le hτδ
      refine graphDiffKernel_delta_combine hX hβ0 hK_pos hK hτ hδ_pos
        (by positivity) (by positivity)
        ((lintegral_mono_set sdiff_subset).trans
          (lintegral_norm_rpow_neg_closedBall_le hβ0 hβd
            (mul_pos (Real.rpow_pos_of_pos hτ _) hδ_pos)))
        le_rfl (hD1_bound τ δ hτ hτδ hδ1) ?_
      rw [hexp_delta hτ hδ_pos]
      calc |τ| * ‖δ‖ ^ (-α - β) ≤ ‖δ‖ * ‖δ‖ ^ (-α - β) :=
            mul_le_mul_of_nonneg_right hτδ (by positivity)
        _ = ‖δ‖ ^ (1 : ℝ) * ‖δ‖ ^ (-α - β) := by rw [Real.rpow_one]
        _ = ‖δ‖ ^ (1 - α) * ‖δ‖ ^ (-β) := by
            rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]; congr 1; ring
        _ ≤ 1 * ‖δ‖ ^ (-β) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hδ_pos.le hδ1 (sub_nonneg.mpr hα1)) (by positivity)
        _ = ‖δ‖ ^ (-β) := one_mul _
    · -- Critical case `β = d`: on `‖y‖ ≤ rδ`, `‖y‖ ^ (-d) ≤ rδ ^ (1/2) * ‖y‖ ^ (-(d + 1/2))`
      have h1sub : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
      set cAnn : ℝ := (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
      refine ⟨((2 : ℝ) ^ (d : ℝ) + 1) + K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn),
        by positivity, fun τ δ hτ hτδ hδ1 ↦ ?_⟩
      have hδ_pos : 0 < ‖δ‖ := hτ.trans_le hτδ
      set rτ : ℝ := |τ| ^ (1 - 1 / α)
      set rδ : ℝ := |τ| ^ (-(1 / α)) * ‖δ‖
      have hrτ_pos : 0 < rτ := Real.rpow_pos_of_pos hτ _
      have hrδ_pos : 0 < rδ := mul_pos (Real.rpow_pos_of_pos hτ _) hδ_pos
      have hAnn : ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rδ \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ, edist y 0 ^ (-(d : ℝ)) ≤
          ENNReal.ofReal (cAnn * (rδ ^ (1 / 2 : ℝ) * rτ ^ (-(1 / 2 : ℝ)))) := by
        have hAnn_m : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rδ \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ) :=
          Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
        have hsub_c : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rδ \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ ⊆
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ)ᶜ := fun _ h ↦ h.2
        have hpt : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rδ \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ,
            edist y 0 ^ (-(d : ℝ)) ≤
              ENNReal.ofReal (rδ ^ (1 / 2 : ℝ)) * edist y 0 ^ (-((d : ℝ) + 1 / 2)) :=
          fun y hy ↦ by
            have hy_le : ‖y‖ ≤ rδ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
            have hy_ge : rτ ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
            have hy_pos : 0 < ‖y‖ := hrτ_pos.trans_le hy_ge
            rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_pos hy_pos,
              ENNReal.ofReal_rpow_of_pos hy_pos, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : ‖y‖ ^ (1 / 2 : ℝ) ≤ rδ ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
            calc ‖y‖ ^ (-(d : ℝ)) = ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (-((d : ℝ) + 1 / 2)) := by
                  rw [← Real.rpow_add hy_pos]; congr 1; ring
              _ ≤ rδ ^ (1 / 2 : ℝ) * ‖y‖ ^ (-((d : ℝ) + 1 / 2)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
        calc ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rδ \
              Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ, edist y 0 ^ (-(d : ℝ))
            ≤ ENNReal.ofReal (rδ ^ (1 / 2 : ℝ)) *
                ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rδ \
                  Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ,
                  edist y 0 ^ (-((d : ℝ) + 1 / 2)) :=
              (setLIntegral_mono' hAnn_m hpt).trans_eq
                (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
          _ ≤ ENNReal.ofReal (rδ ^ (1 / 2 : ℝ)) *
                ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rτ)ᶜ,
                  edist y 0 ^ (-((d : ℝ) + 1 / 2)) := by
              gcongr
          _ ≤ ENNReal.ofReal (rδ ^ (1 / 2 : ℝ)) *
                ENNReal.ofReal ((2 : ℝ) ^ (2 * d) *
                  (1 - (2 : ℝ) ^ ((d : ℝ) - ((d : ℝ) + 1 / 2)))⁻¹ *
                  rτ ^ ((d : ℝ) - ((d : ℝ) + 1 / 2))) := by
              gcongr; exact lintegral_norm_rpow_neg_compl_ball_le (by linarith) hrτ_pos
          _ = ENNReal.ofReal (cAnn * (rδ ^ (1 / 2 : ℝ) * rτ ^ (-(1 / 2 : ℝ)))) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                show (d : ℝ) - ((d : ℝ) + 1 / 2) = -(1 / 2) by ring]
              dsimp [cAnn]; congr 1; ring
      refine graphDiffKernel_delta_combine hX hβ0 hK_pos hK hτ hδ_pos
        (by positivity) (by positivity)
        hAnn le_rfl (hD1_bound τ δ hτ hτδ hδ1) ?_
      have hr_prod : rδ ^ (1 / 2 : ℝ) * rτ ^ (-(1 / 2 : ℝ)) =
          |τ| ^ (-(1 / 2 : ℝ)) * ‖δ‖ ^ (1 / 2 : ℝ) := by
        dsimp [rδ, rτ]
        rw [Real.mul_rpow (by positivity) hδ_pos.le, ← Real.rpow_mul hτ.le,
          ← Real.rpow_mul hτ.le, mul_right_comm, ← Real.rpow_add hτ]
        congr 2; ring
      rw [hr_prod, show (1 : ℝ) + (d : ℝ) / α - (d : ℝ) / α = 1 by ring, Real.rpow_one]
      calc |τ| * ‖δ‖ ^ (-(d : ℝ) - α) * (|τ| ^ (-(1 / 2 : ℝ)) * ‖δ‖ ^ (1 / 2 : ℝ))
          = (|τ| ^ (1 : ℝ) * |τ| ^ (-(1 / 2 : ℝ))) *
              (‖δ‖ ^ (-(d : ℝ) - α) * ‖δ‖ ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = |τ| ^ (1 / 2 : ℝ) * ‖δ‖ ^ (-(d : ℝ) - α + 1 / 2) := by
            rw [← Real.rpow_add hτ, ← Real.rpow_add hδ_pos]; congr 2; norm_num
        _ ≤ ‖δ‖ ^ (1 / 2 : ℝ) * ‖δ‖ ^ (-(d : ℝ) - α + 1 / 2) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.le hτδ (by norm_num)) (by positivity)
        _ = ‖δ‖ ^ (1 - α) * ‖δ‖ ^ (-(d : ℝ)) := by
            rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]; congr 1; ring
        _ ≤ 1 * ‖δ‖ ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hδ_pos.le hδ1 (sub_nonneg.mpr hα1)) (by positivity)
        _ = ‖δ‖ ^ (-(d : ℝ)) := one_mul _
    · have h1sub : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - β) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
      set cAnn : ℝ := (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹
      refine ⟨((2 : ℝ) ^ β + 1) + K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn),
        by positivity, fun τ δ hτ hτδ hδ1 ↦ ?_⟩
      have hδ_pos : 0 < ‖δ‖ := hτ.trans_le hτδ
      have hsub_compl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (|τ| ^ (-(1 / α)) * ‖δ‖) \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (1 - 1 / α)) ⊆
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (1 - 1 / α)))ᶜ := fun _ h ↦ h.2
      exact graphDiffKernel_delta_combine hX hβ0 hK_pos hK hτ hδ_pos (by positivity) (by positivity)
        ((lintegral_mono_set hsub_compl).trans
          (lintegral_norm_rpow_neg_compl_ball_le hβd (Real.rpow_pos_of_pos hτ _)))
        le_rfl (hD1_bound τ δ hτ hτδ hδ1) (hD1_bound τ δ hτ hτδ hδ1)
  · -- Part 5: `1 ≤ α`, `β < d`, `|τ| ≤ ‖δ‖ ^ α`, `‖δ‖ ≤ 1` → `C₄ * ‖δ‖ ^ (-β)`
    intro hα1 hβd
    have h1sub : 0 < 1 - (2 : ℝ) ^ (β - d) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
    set cAnn : ℝ := (2 : ℝ) ^ ((d : ℝ) + β) * (1 - (2 : ℝ) ^ (β - d))⁻¹
    refine ⟨((2 : ℝ) ^ β + 1) + K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn),
      by positivity, fun τ δ hτ hτδ hδ1 ↦ ?_⟩
    have hδ_pos : 0 < ‖δ‖ := by
      by_contra h0
      have h0' : ‖δ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg δ)
      rw [h0', Real.zero_rpow hα0.ne'] at hτδ; linarith
    refine graphDiffKernel_delta_combine hX hβ0 hK_pos hK hτ hδ_pos (by positivity) (by positivity)
      ((lintegral_mono_set sdiff_subset).trans
        (lintegral_norm_rpow_neg_closedBall_le hβ0 hβd
          (mul_pos (Real.rpow_pos_of_pos hτ _) hδ_pos)))
      le_rfl ?_ ?_
    · calc |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
            (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β)
          = |τ| ^ ((d : ℝ) + 1 - β) * ‖δ‖ ^ (-(d : ℝ) - α) := by
            rw [mul_right_comm, hexp_tau hτ]
        _ ≤ (‖δ‖ ^ α) ^ ((d : ℝ) + 1 - β) * ‖δ‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.le hτδ (by linarith)) (by positivity)
        _ = ‖δ‖ ^ ((α - 1) * ((d : ℝ) - β)) * ‖δ‖ ^ (-β) := by
            rw [← Real.rpow_mul hδ_pos.le, ← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
            congr 1; ring
        _ ≤ 1 * ‖δ‖ ^ (-β) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hδ_pos.le hδ1
              (mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hβd.le)))
            (by positivity)
        _ = ‖δ‖ ^ (-β) := one_mul _
    · rw [hexp_delta hτ hδ_pos]
      calc |τ| * ‖δ‖ ^ (-α - β) ≤ ‖δ‖ ^ α * ‖δ‖ ^ (-α - β) :=
            mul_le_mul_of_nonneg_right hτδ (by positivity)
        _ = ‖δ‖ ^ (-β) := by rw [← Real.rpow_add hδ_pos]; congr 1; ring
  · -- Part 6: `1 ≤ α`, `d < β ≤ d + 1`, `|τ| ≤ ‖δ‖ ^ α`, `‖δ‖ ≤ 1` → `C₅ * ‖δ‖ ^ ((α - 1)d - αβ)`
    intro hα1 hβd hβ_le
    have h1sub : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - β) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
    set cAnn : ℝ := (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹
    refine ⟨((2 : ℝ) ^ β + 1) + K * (2 : ℝ) ^ ((d : ℝ) + α) * ((2 : ℝ) ^ d + cAnn),
      by positivity, fun τ δ hτ hτδ hδ1 ↦ ?_⟩
    have hδ_pos : 0 < ‖δ‖ := by
      by_contra h0
      have h0' : ‖δ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg δ)
      rw [h0', Real.zero_rpow hα0.ne'] at hτδ; linarith
    have hsub_compl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
          (|τ| ^ (-(1 / α)) * ‖δ‖) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (1 - 1 / α)) ⊆
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (|τ| ^ (1 - 1 / α)))ᶜ := fun _ h ↦ h.2
    have hD1 : |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
        (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β) ≤ ‖δ‖ ^ ((α - 1) * (d : ℝ) - α * β) := by
      calc |τ| ^ (1 + (d : ℝ) / α - β / α) * ‖δ‖ ^ (-(d : ℝ) - α) *
            (|τ| ^ (1 - 1 / α)) ^ ((d : ℝ) - β)
          = |τ| ^ ((d : ℝ) + 1 - β) * ‖δ‖ ^ (-(d : ℝ) - α) := by
            rw [mul_right_comm, hexp_tau hτ]
        _ ≤ (‖δ‖ ^ α) ^ ((d : ℝ) + 1 - β) * ‖δ‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.le hτδ (by linarith)) (by positivity)
        _ = ‖δ‖ ^ ((α - 1) * (d : ℝ) - α * β) := by
            rw [← Real.rpow_mul hδ_pos.le, ← Real.rpow_add hδ_pos]; congr 1; ring
    exact graphDiffKernel_delta_combine hX hβ0 hK_pos hK hτ hδ_pos (by positivity) (by positivity)
      ((lintegral_mono_set hsub_compl).trans
        (lintegral_norm_rpow_neg_compl_ball_le hβd (Real.rpow_pos_of_pos hτ _)))
      (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1 (by nlinarith)) hD1 hD1

end Papers.arxiv_2312_13800
