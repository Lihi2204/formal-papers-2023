module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.PhaseThresholds
public import Papers.arxiv_2302_11657.BroadcastingSpectrum
public import Papers.arxiv_2302_11657.NonReconstruction
public import Papers.arxiv_2302_11657.Reconstruction

import PaperLib.Probability.BranchingProcess.Martingale
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Broadcasting with Random Matrices: Regular Trees, Galton–Watson Trees, and Sparse Random Graphs

Formalization of the main phase-transition theorems for regular $\Delta$-ary trees, general
Galton–Watson random trees, and the diluted Edwards–Anderson model on sparse binomial random graphs
$G(n, d/n)$ from Efthymiou and Zampetakis, *"Broadcasting with Random Matrices"*
(`arXiv:2302.11657v1`).

## Main declarations

- **Section 2 (`thrm:GeneralDeltary`, `cor:EAIsingDeltaAry`, broadcasting bridge)**:
  `randomMatrixReconstruction_spinGlass_iff`,
  `generalDeltaAry_reconstruction_and_nonReconstruction`,
  `eaIsingDeltaAry_reconstruction_and_nonReconstruction`.
- **Sections 8 & 13 (`thrm:GeneralGWtree`, `cor:EAIsingGW`)**: `gw_nonReconstruction`,
  `gw_secondMoment_sphereTV_lowerBound`, `gw_reconstruction`,
  `generalGWTree_reconstruction_and_nonReconstruction`,
  `eaIsingGWTree_reconstruction_and_nonReconstruction`.
- **Section 2.2 (`thrm:DcondValueEAIsingG`, `def:GnpRecon`, $d_{\mathrm{recon}}(\beta) =
  d_{\mathrm{cond}}(\beta)$)**: `poisson_offspringMean`, `poisson_integrable_sq`,
  `eaCondThreshold_eq_eaThreshold`, `eaCondThreshold_le_eaGraphReconThreshold`,
  `eaGraphReconThreshold_eq_eaCondThreshold`, `eaGraph_reconstruction_and_nonReconstruction`.

## Source correspondence

In Efthymiou & Zampetakis (`arXiv:2302.11657v1`):
- Sections 1.2 & 2 (`def:RandomReconstruction`, `\eqref{def:SpinGlass}`, `thrm:GeneralDeltary`,
  `cor:EAIsingDeltaAry`): `randomMatrixReconstruction_spinGlass_iff`,
  `generalDeltaAry_reconstruction_and_nonReconstruction`,
  `eaIsingDeltaAry_reconstruction_and_nonReconstruction`.
- Sections 2.1, 8, & 13 (`def:GWRandomRecon`, `thrm:GeneralGWtree`, `cor:EAIsingGW`,
  `\eqref{eq:GWTVtoSecond}`): `gw_nonReconstruction`, `gw_secondMoment_sphereTV_lowerBound`,
  `gw_reconstruction`, `generalGWTree_reconstruction_and_nonReconstruction`,
  `eaIsingGWTree_reconstruction_and_nonReconstruction`.
- Section 2.2 (`thrm:DcondValueEAIsingG`, `def:GnpRecon`, $d_{\mathrm{recon}}(\beta) =
  d_{\mathrm{cond}}(\beta)$): `poisson_offspringMean`, `poisson_integrable_sq`,
  `eaCondThreshold_eq_eaThreshold`, `eaCondThreshold_le_eaGraphReconThreshold`,
  `eaGraphReconThreshold_eq_eaCondThreshold`, `eaGraph_reconstruction_and_nonReconstruction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11657

open Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Regular $\Delta$-ary tree phase transition and random-matrix broadcasting bridge -/

section DeltaAryPhaseTransition

private lemma sphereCondLaw_spinGlass_eq (ω : List ℕ → ℕ) (h : ℕ)
    (J : Sym2 (ulamHarrisBallFinset ω h) → ℝ) (β : ℝ) (s : Bool) :
    sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h (fun e ↦ spinGlassMatrix β (J e))) s =
      spinGlassCondSphereLaw (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h s := by
  change ((randomMatrixBroadcastMeasure ω h (fun e ↦ spinGlassMatrix β (J e)))[|_]).map _ = _
  rw [randomMatrixBroadcastMeasure_spinGlass_eq, spinGlassCondSphereLaw_def]

private lemma measurable_broadcast_half_tvDist (ω : List ℕ → ℕ) (h : ℕ) (i j : Bool) :
    Measurable fun M : Sym2 (ulamHarrisBallFinset ω h) → Matrix Bool Bool ℝ ↦
      (1 / 2 : ℝ) * MeasureTheory.tvDist
        (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) i)
        (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) j) := by
  classical
  let V := ulamHarrisBallFinset ω h
  let Λ := spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h
  let _ : Fintype (V → Bool) := Fintype.ofFinite _
  let _ : Fintype (Λ → Bool) := Fintype.ofFinite _
  have hm_wt : ∀ σ : V → Bool, Measurable fun M : Sym2 V → Matrix Bool Bool ℝ ↦
      edgeBroadcastWeight M σ := fun σ ↦ by
    simp only [edgeBroadcastWeight_def]
    refine measurable_const.mul (Finset.measurable_prod Finset.univ fun w _ ↦ ?_)
    by_cases hw : w.1 = []
    · simp only [ite_eq_left hw]; exact measurable_const
    · simp only [ite_eq_right hw]
      exact (Matrix.measurable_apply (i := σ (uhParent w)) (j := σ w)).comp
        (measurable_pi_apply s(uhParent w, w))
  have hm_meas : ∀ A : Set (V → Bool), Measurable fun M : Sym2 V → Matrix Bool Bool ℝ ↦
      randomMatrixBroadcastMeasure ω h M A := fun A ↦ by
    rw [show (fun M : Sym2 V → Matrix Bool Bool ℝ ↦ randomMatrixBroadcastMeasure ω h M A) =
        fun M ↦ ∑ σ : V → Bool,
          if σ ∈ A then ENNReal.ofReal (edgeBroadcastWeight M σ) else 0 from funext fun M ↦ by
      change (Measure.sum fun σ : V → Bool ↦
        ENNReal.ofReal (edgeBroadcastWeight M σ) • Measure.dirac σ) A = _
      rw [Measure.sum_apply _ (Set.toFinite A).measurableSet, tsum_fintype]
      exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hσ : σ ∈ A <;> simp [hσ]]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    by_cases hσ : σ ∈ A
    · simp only [ite_eq_left hσ]; exact ENNReal.measurable_ofReal.comp (hm_wt σ)
    · simp only [ite_eq_right hσ]; exact measurable_const
  have hres : Measurable (fun (σ : V → Bool) (v : Λ) ↦ σ v.1) :=
    measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.1
  have hm_cond : ∀ (s : Bool) (τ : Λ → Bool), Measurable fun M : Sym2 V → Matrix Bool Bool ℝ ↦
      (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) s).real {τ} := fun s τ ↦ by
    let A : Set (V → Bool) := {σ | σ (ulamHarrisTreeRoot ω h) = s}
    let B : Set (V → Bool) := {σ | ∀ v : Λ, σ v.1 = τ v}
    rw [show (fun M : Sym2 V → Matrix Bool Bool ℝ ↦
        (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) s).real {τ}) =
        fun M ↦ ((randomMatrixBroadcastMeasure ω h M A)⁻¹ *
          randomMatrixBroadcastMeasure ω h M (A ∩ B)).toReal from funext fun M ↦ by
      change (((randomMatrixBroadcastMeasure ω h M)[|A]).map _ {τ}).toReal = _
      rw [Measure.map_apply hres (measurableSet_singleton τ),
        show (fun (σ : V → Bool) (v : Λ) ↦ σ v.1) ⁻¹' {τ} = B from by ext σ; simp [B, funext_iff],
        cond_apply (Set.toFinite A).measurableSet]]
    exact ENNReal.measurable_toReal.comp (((hm_meas A).inv).mul (hm_meas (A ∩ B)))
  have hfin : ∀ (M : Sym2 V → Matrix Bool Bool ℝ) (s : Bool),
      IsFiniteMeasure (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) s) :=
    fun M s ↦ IsFiniteMeasure.mk <| by
      let μ := randomMatrixBroadcastMeasure ω h M
      let A : Set (V → Bool) := {σ | σ (ulamHarrisTreeRoot ω h) = s}
      have : IsFiniteMeasure μ := IsFiniteMeasure.mk <| by
        change (Measure.sum fun σ : V → Bool ↦
          ENNReal.ofReal (edgeBroadcastWeight M σ) • Measure.dirac σ) Set.univ < ⊤
        rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun σ _ ↦ by simp [ENNReal.ofReal_lt_top]
      change ((μ[|A]).map (fun (σ : V → Bool) (v : Λ) ↦ σ v.1)) Set.univ < ⊤
      rw [Measure.map_apply hres MeasurableSet.univ, Set.preimage_univ]
      by_cases h0 : μ A = 0
      · rw [cond_eq_zero.mpr (Or.inr h0)]; simp
      · have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure h0; simp
  rw [show (fun M : Sym2 V → Matrix Bool Bool ℝ ↦ (1 / 2 : ℝ) * MeasureTheory.tvDist
      (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) i)
      (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) j)) = fun M ↦ (1 / 2 : ℝ) * ∑ τ,
        |(sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) i).real {τ} -
          (sphereCondLaw ω h (randomMatrixBroadcastMeasure ω h M) j).real {τ}| from
    funext fun M ↦ by
      have := hfin M i; have := hfin M j
      rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun τ _ ↦
    continuous_abs.measurable.comp ((hm_cond i τ).sub (hm_cond j τ)))

/-- **Section 1.2 & Section 2 Broadcasting-to-Gibbs Reconstruction Equivalence
(`def:RandomReconstruction`, `\eqref{def:SpinGlass}`)**:
For any inverse temperature `β : ℝ`, coupling probability distribution `φ` on `ℝ`, and degree
`Δ : ℕ`, `RandomMatrixReconstruction Bool (φ.map (spinGlassMatrix β)) Δ` holds if and only if
`DeltaArySpinGlassReconstruction Δ β φ` holds. -/
theorem randomMatrixReconstruction_spinGlass_iff (Δ : ℕ) (β : ℝ) (φ : Measure ℝ)
    [IsProbabilityMeasure φ] :
    RandomMatrixReconstruction Bool (φ.map (spinGlassMatrix β)) Δ ↔
      DeltaArySpinGlassReconstruction Δ β φ := by
  let ωΔ : List ℕ → ℕ := fun _ ↦ Δ
  have : IsProbabilityMeasure (φ.map (spinGlassMatrix β)) :=
    ⟨by rw [Measure.map_apply (measurable_spinGlassMatrix β) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hexp_eq : ∀ (h : ℕ) (i j : Bool),
      (∫ M : Sym2 (ulamHarrisBallFinset ωΔ h) → Matrix Bool Bool ℝ,
        (1 / 2 : ℝ) * MeasureTheory.tvDist
          (sphereCondLaw ωΔ h (randomMatrixBroadcastMeasure ωΔ h M) i)
          (sphereCondLaw ωΔ h (randomMatrixBroadcastMeasure ωΔ h M) j)
        ∂Measure.pi (fun _ ↦ φ.map (spinGlassMatrix β))) =
      if i = j then 0 else deltaArySpinGlassExpectedTV Δ β φ h := fun h i j ↦ by
    have hpi_map : Measure.pi (fun _ : Sym2 (ulamHarrisBallFinset ωΔ h) ↦
        φ.map (spinGlassMatrix β)) =
        (treeSpinGlassMeasure (ulamHarrisBallFinset ωΔ h) φ).map
          (fun J e ↦ spinGlassMatrix β (J e)) := by
      rw [treeSpinGlassMeasure_def]
      exact (Measure.pi_map_pi fun _ ↦ (measurable_spinGlassMatrix β).aemeasurable).symm
    have hm_map : Measurable fun (J : Sym2 (ulamHarrisBallFinset ωΔ h) → ℝ)
        (e : Sym2 (ulamHarrisBallFinset ωΔ h)) ↦ spinGlassMatrix β (J e) :=
      measurable_pi_iff.mpr fun e ↦ (measurable_spinGlassMatrix β).comp (measurable_pi_apply e)
    rw [hpi_map, integral_map hm_map.aemeasurable
      (measurable_broadcast_half_tvDist ωΔ h i j).aestronglyMeasurable]
    simp_rw [sphereCondLaw_spinGlass_eq]
    cases i <;> cases j
    · simp [tvDist_self]
    · rw [ite_eq_right (by decide), deltaArySpinGlassExpectedTV_def]
      exact integral_congr_ae (ae_of_all _ fun J ↦ by
        dsimp only; rw [tvDist_comm, ← spinGlassSphereTV_eq_half_tvDist])
    · rw [ite_eq_right (by decide), deltaArySpinGlassExpectedTV_def]
      exact integral_congr_ae (ae_of_all _ fun J ↦ by
        dsimp only; rw [← spinGlassSphereTV_eq_half_tvDist])
    · simp [tvDist_self]
  change (∃ i j : Bool, 0 < Filter.limsup (fun h : ℕ ↦
    ∫ M : Sym2 (ulamHarrisBallFinset ωΔ h) → Matrix Bool Bool ℝ,
      (1 / 2 : ℝ) * MeasureTheory.tvDist
        (sphereCondLaw ωΔ h (randomMatrixBroadcastMeasure ωΔ h M) i)
        (sphereCondLaw ωΔ h (randomMatrixBroadcastMeasure ωΔ h M) j)
      ∂Measure.pi (fun _ ↦ φ.map (spinGlassMatrix β))) Filter.atTop) ↔ _
  simp_rw [hexp_eq]
  refine ⟨fun ⟨i, j, hij_pos⟩ ↦ ?_,
    fun hrec ↦ ⟨true, false, by simpa [deltaArySpinGlassReconstruction_iff] using hrec⟩⟩
  by_cases hij : i = j
  · simp [hij] at hij_pos
  · simpa [hij, deltaArySpinGlassReconstruction_iff] using hij_pos

/-- **Theorem `thrm:GeneralDeltary`**:
For any inverse temperature `β : ℝ`, coupling probability distribution `φ` on `ℝ`, and degree
`Δ : ℕ`, the spin-glass Gibbs distribution `μ_{β, φ}` on the regular `Δ`-ary tree exhibits
reconstruction when `ksThreshold β φ < Δ` and non-reconstruction when `Δ < ksThreshold β φ`
(where `ksThreshold β φ = generalDeltaKS (φ.map (spinGlassMatrix β))`). -/
theorem generalDeltaAry_reconstruction_and_nonReconstruction (Δ : ℕ) (β : ℝ) (φ : Measure ℝ)
    [IsProbabilityMeasure φ] :
    (ksThreshold β φ < (Δ : ℝ≥0∞) → DeltaArySpinGlassReconstruction Δ β φ) ∧
      ((Δ : ℝ≥0∞) < ksThreshold β φ → ¬ DeltaArySpinGlassReconstruction Δ β φ) :=
  ⟨deltaAry_reconstruction φ, fun hlt ↦ (deltaAry_nonReconstruction hlt).2.2⟩

/-- **Corollary `cor:EAIsingDeltaAry`**:
For the Edwards–Anderson spin-glass model (`φ = gaussianReal 0 1`) at inverse temperature `β : ℝ`
on the regular `Δ`-ary tree, the Gibbs distribution exhibits reconstruction when
`eaThreshold β < Δ` and non-reconstruction when `Δ < eaThreshold β`. -/
theorem eaIsingDeltaAry_reconstruction_and_nonReconstruction (Δ : ℕ) (β : ℝ) :
    (eaThreshold β < (Δ : ℝ≥0∞) → DeltaArySpinGlassReconstruction Δ β (gaussianReal 0 1)) ∧
      ((Δ : ℝ≥0∞) < eaThreshold β → ¬ DeltaArySpinGlassReconstruction Δ β (gaussianReal 0 1)) := by
  rw [eaThreshold_def]
  exact generalDeltaAry_reconstruction_and_nonReconstruction Δ β (gaussianReal 0 1)

end DeltaAryPhaseTransition

/-! ### 2. Galton–Watson tree non-reconstruction and second-moment lower bound -/

section GaltonWatsonPhaseTransition

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) : (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have h4 := sq_integral_le_four_mul_of_sq_le P hf hf2 (integrable_const (1 / 4 : ℝ))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ by norm_num) (fun ω ↦ by ring_nf; exact le_rfl)
  rw [integral_const, probReal_univ, one_smul] at h4; linarith

private lemma hasFiniteOffspringMean_of_integrable_sq {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) : HasFiniteOffspringMean ζ where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := hζ2.mono' (by fun_prop) (Filter.Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

private lemma integrable_ulamHarrisGenSize_sq {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) (n : ℕ) :
    Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω n : ℝ) ^ 2) (gwTreeMeasure ζ) := by
  have hdesc := integrable_sq_gwDescendantMeasure ζ hζ2 n
  rw [← gwTreeMeasure_map_ulamHarrisGenSize ζ n] at hdesc
  exact (integrable_map_measure (by fun_prop) (measurable_ulamHarrisGenSize n).aemeasurable).mp
    hdesc

private lemma measurable_ulamHarrisBallFinset_local (h : ℕ) :
    Measurable fun ω : List ℕ → ℕ ↦ ulamHarrisBallFinset ω h := by
  rw [measurable_finset_iff]
  intro u; change Measurable (· ∈ {ω : List ℕ → ℕ | u ∈ ulamHarrisBallFinset ω h})
  rw [measurable_mem]; simp_rw [mem_ulamHarrisBallFinset]
  have halive : MeasurableSet {ω : List ℕ → ℕ | ulamHarrisAlive ω u = true} := by
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton v _ ih =>
      simp_rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq]
      exact ih.inter (measurableSet_lt measurable_const (measurable_pi_apply v))
  exact (by by_cases hu : u.length ≤ h <;> simp [hu] :
    MeasurableSet {ω : List ℕ → ℕ | u.length ≤ h}).inter halive

private lemma measurableSingletonClass_finset_list_nat_local :
    MeasurableSingletonClass (Finset (List ℕ)) where
  measurableSet_singleton S := by
    rw [show ({S} : Set (Finset (List ℕ))) = (⋂ u ∈ S, {s : Finset (List ℕ) | u ∈ s}) ∩
        (⋂ u ∈ (Set.univ \ (S : Set (List ℕ))), {s : Finset (List ℕ) | u ∉ s}) from by
      ext s
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe,
        Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, Finset.ext_iff]
      exact ⟨fun hs ↦ ⟨fun u hu ↦ (hs u).mpr hu, fun u hu ↦ mt (hs u).mp hu⟩,
        fun ⟨h1, h2⟩ u ↦ ⟨fun hu ↦ by_contra fun huS ↦ h2 u huS hu, fun hu ↦ h1 u hu⟩⟩]
    exact MeasurableSet.inter
      (MeasurableSet.biInter S.countable_toSet fun u _ ↦ measurableSet_mem_finset u)
      (MeasurableSet.biInter (Set.to_countable _) fun u _ ↦ (measurableSet_mem_finset u).compl)

private lemma measurableSet_mem_ulamHarrisGenFinset_local (ℓ : ℕ) {z : List ℕ} (hz : z.length = ℓ) :
    MeasurableSet {ω : List ℕ → ℕ | z ∈ ulamHarrisGenFinset ω ℓ} := by
  rw [show {ω : List ℕ → ℕ | z ∈ ulamHarrisGenFinset ω ℓ} =
      {ω : List ℕ → ℕ | z ∈ ulamHarrisBallFinset ω ℓ} from by
    ext ω; simp [mem_ulamHarrisGenFinset, mem_ulamHarrisBallFinset, hz]]
  have := measurableSingletonClass_finset_list_nat_local
  exact (measurable_ulamHarrisBallFinset_local ℓ) (measurableSet_mem_finset z)

/-- **Theorem `thrm:GeneralGWtree` (Non-Reconstruction Half, Section 8)**:
For any finite-mean offspring distribution `ζ` on `ℕ` (`[HasFiniteOffspringMean ζ]`) with mean
`d = offspringMean ζ`, inverse temperature `β : ℝ`, and coupling probability distribution `φ` on `ℝ`
satisfying `ENNReal.ofReal d < ksThreshold β φ`, the height-`h` Galton–Watson expected sphere total
variation distance `gwSpinGlassExpectedTV ζ β φ h` converges to `0` as `h → ∞`, its `limsup` is `0`,
and `¬ GWSpinGlassReconstruction ζ β φ`. -/
theorem gw_nonReconstruction {ζ : Measure ℕ} [HasFiniteOffspringMean ζ] {d β : ℝ}
    {φ : Measure ℝ} [IsProbabilityMeasure φ] (hmean : offspringMean ζ = d)
    (hlt : ENNReal.ofReal d < ksThreshold β φ) :
    Filter.Tendsto (gwSpinGlassExpectedTV ζ β φ) Filter.atTop (nhds 0) ∧
      Filter.limsup (gwSpinGlassExpectedTV ζ β φ) Filter.atTop = 0 ∧
      ¬ GWSpinGlassReconstruction ζ β φ := by
  have hd_nn : 0 ≤ d := hmean ▸ offspringMean_nonneg ζ
  let I : ℝ := ∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ
  have hI0 : 0 ≤ I := integral_nonneg (ksIntegrand_nonneg β)
  have hdI_lt : d * I < 1 := by
    rcases eq_or_lt_of_le hd_nn with rfl | hd_pos
    · simp
    · rw [ksThreshold_def, ENNReal.lt_inv_iff_lt_inv, ← ENNReal.ofReal_inv_of_pos hd_pos,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hd_pos), inv_eq_one_div, lt_div_iff₀ hd_pos]
        at hlt
      linarith
  set ε : ℝ := 1 - d * I
  have hε0 : 0 < ε := sub_pos.mpr hdI_lt
  have hε1 : ε ≤ 1 := by linarith [mul_nonneg hd_nn hI0]
  let X : ℕ → (List ℕ → ℕ) → ℝ := fun h ω ↦
    ∫ J : Sym2 (ulamHarrisBallFinset ω h) → ℝ,
      spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
  have hX_meas : ∀ h : ℕ, Measurable (X h) := measurable_gwSpinGlassExpectedTV_integrand β φ
  have hX0 : ∀ h ω, 0 ≤ X h ω :=
    fun h ω ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β _ h
  have hX1 : ∀ h ω, X h ω ≤ 1 := fun h ω ↦
    (integral_mono_of_nonneg (ae_of_all _ fun J ↦ spinGlassSphereTV_nonneg _ J β _ h)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun J ↦ spinGlassSphereTV_le_one _ J β _ h)).trans (by simp)
  have hX_sq : ∀ h : ℕ, 0 < h → (∫ ω, X h ω ^ 2 ∂gwTreeMeasure ζ) ≤ (1 - ε) ^ h := fun h hh ↦ by
    have hpt : ∀ ω : List ℕ → ℕ, X h ω ^ 2 ≤ (ulamHarrisGenSize ω h : ℝ) * I ^ h := fun ω ↦ by
      let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
      let μJ := treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
      have hint1 : Integrable (fun J ↦ spinGlassSphereTV T J β r h) μJ :=
        Integrable.of_bound (measurable_spinGlassSphereTV T β r h).aestronglyMeasurable 1
          (ae_of_all _ fun J ↦ by
            rw [Real.norm_of_nonneg (spinGlassSphereTV_nonneg T J β r h)]
            exact spinGlassSphereTV_le_one T J β r h)
      have hint2 : Integrable (fun J ↦ spinGlassSphereTV T J β r h ^ 2) μJ :=
        Integrable.of_bound
          ((measurable_spinGlassSphereTV T β r h).pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ fun J ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [spinGlassSphereTV_nonneg T J β r h, spinGlassSphereTV_le_one T J β r h])
      exact (sq_integral_le_integral_sq_prob μJ hint1 hint2).trans
        ((expected_sphereTV_sq_le_card_mul_pow T (isTree_ulamHarrisTreeGraph ω h) β r hh φ).trans_eq
          (by rw [card_spinGlassSphereFinset_ulamHarrisTreeGraph ω h]))
    have hint_lhs : Integrable (fun ω ↦ X h ω ^ 2) (gwTreeMeasure ζ) :=
      Integrable.of_bound ((hX_meas h).pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hX0 h ω, hX1 h ω])
    calc (∫ ω, X h ω ^ 2 ∂gwTreeMeasure ζ)
        ≤ ∫ ω, (ulamHarrisGenSize ω h : ℝ) * I ^ h ∂gwTreeMeasure ζ :=
          integral_mono hint_lhs ((integrable_ulamHarrisGenSize ζ h).mul_const (I ^ h)) hpt
      _ = (1 - ε) ^ h := by
          rw [integral_mul_const, integral_ulamHarrisGenSize ζ h, hmean, ← mul_pow]
          dsimp only [ε]; ring
  have htend : Filter.Tendsto (gwSpinGlassExpectedTV ζ β φ) Filter.atTop (nhds 0) := by
    rw [show gwSpinGlassExpectedTV ζ β φ = fun h : ℕ ↦ ∫ ω, X h ω ∂gwTreeMeasure ζ from
      funext (gwSpinGlassExpectedTV_def ζ β φ)]
    exact tendsto_zero_of_sq_integral_le_pow (fun _ ↦ gwTreeMeasure ζ) X hX_meas hX0 hX1 hε0 hε1
      hX_sq
  exact ⟨htend, htend.limsup_eq,
    by rw [gwSpinGlassReconstruction_iff, htend.limsup_eq]; exact lt_irrefl 0⟩

/-- **Section 13 Galton–Watson Second-Moment Sphere-TV Lower Bound (`\eqref{eq:GWTVtoSecond}`)**:
Extension of Theorem `thm:TVtoSecond` to random Ulam–Harris trees under `gwTreeMeasure ζ`. -/
theorem gw_secondMoment_sphereTV_lowerBound (ζ : Measure ℕ) [IsProbabilityMeasure ζ]
    (β : ℝ) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : ∀ ω : List ℕ → ℕ, (Sym2 (ulamHarrisBallFinset ω h) → ℝ) →
      (spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h → Bool) → ℝ)
    (hmeas_J : ∀ ω τ, Measurable fun J ↦ stat ω J τ)
    (hint_J : ∀ ω τ, Integrable (fun J ↦ (stat ω J τ) ^ 2)
      (treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ))
    (hint_diff : Integrable (fun ω : List ℕ → ℕ ↦
      ∫ J, ((∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
          (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h true) -
        (∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
          (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h false))
        ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) (gwTreeMeasure ζ))
    (hint_sq : Integrable (fun ω : List ℕ → ℕ ↦
      ∫ J, (∫ σ, (stat ω J (fun v ↦ σ v.1)) ^ 2
        ∂spinGlassGibbsMeasure (ulamHarrisTreeGraph ω h) J β)
        ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) (gwTreeMeasure ζ)) :
    (((∫ ω, (∫ J, ((∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
          (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h true) -
        (∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
          (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h false))
        ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) ∂gwTreeMeasure ζ) ^ 2) /
      (4 * ∫ ω, (∫ J, (∫ σ, (stat ω J (fun v ↦ σ v.1)) ^ 2
        ∂spinGlassGibbsMeasure (ulamHarrisTreeGraph ω h) J β)
        ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) ∂gwTreeMeasure ζ)) ≤
      gwSpinGlassExpectedTV ζ β φ h := by
  let D_tree : (List ℕ → ℕ) → ℝ := fun ω ↦
    ∫ J, ((∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
        (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h true) -
      (∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
        (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h false))
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
  let A_tree : (List ℕ → ℕ) → ℝ := fun ω ↦
    ∫ J, (∫ σ, (stat ω J (fun v ↦ σ v.1)) ^ 2
      ∂spinGlassGibbsMeasure (ulamHarrisTreeGraph ω h) J β)
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
  let B_tree : (List ℕ → ℕ) → ℝ := fun ω ↦
    ∫ J, spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
  have hpt_ω : ∀ ω : List ℕ → ℕ, D_tree ω ^ 2 ≤ 4 * A_tree ω * B_tree ω := fun ω ↦ by
    let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
    have hsm := secondMoment_sphereTV_lowerBound T β r h φ (stat ω) (hmeas_J ω) (hint_J ω)
    have hA_nn : 0 ≤ 4 * A_tree ω := mul_nonneg (by norm_num)
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le hA_nn with hzero | hpos
    · have hA0 : A_tree ω = 0 := by linarith
      have hcs := sq_expected_diff_le_four_mul_secondMoment T β r h φ (stat ω)
        (hmeas_J ω) (hint_J ω)
      change D_tree ω ^ 2 ≤ 4 * A_tree ω * _ at hcs
      rw [hA0, mul_zero, zero_mul] at hcs ⊢; exact hcs
    · exact ((div_le_iff₀ hpos).mp hsm).trans (le_of_eq (mul_comm _ _))
  have houter := sq_integral_le_four_mul_of_sq_le (gwTreeMeasure ζ)
    hint_diff hint_sq (integrable_gwSpinGlassExpectedTV_integrand ζ β φ h)
    (fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β _ h) hpt_ω
  rw [gwSpinGlassExpectedTV_def]
  have hden_nn : 0 ≤ 4 * ∫ ω, A_tree ω ∂gwTreeMeasure ζ :=
    mul_nonneg (by norm_num)
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hden_nn with hzero | hpos
  · change _ / (4 * ∫ ω, A_tree ω ∂gwTreeMeasure ζ) ≤ _
    rw [← hzero, div_zero]
    exact integral_nonneg fun _ ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β _ h
  · rw [div_le_iff₀ hpos, mul_comm]; exact houter

private lemma exists_uhPrefixPath (ω : List ℕ → ℕ) (h : ℕ)
    (a b : ulamHarrisBallFinset ω h) (hab : a.1 <+: b.1) :
    ∃ p : (ulamHarrisTreeGraph ω h).Walk a b,
      p.IsPath ∧ ∀ x : ulamHarrisBallFinset ω h, x ∈ p.support ↔ a.1 <+: x.1 ∧ x.1 <+: b.1 := by
  rcases hab with ⟨t, ht⟩
  induction t using List.reverseRecOn generalizing b with
  | nil =>
    have hab_eq : a = b := Subtype.ext (by simpa using ht)
    subst hab_eq
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun x ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Subtype.ext_iff]
    exact ⟨fun hx ↦ ⟨hx ▸ List.prefix_rfl, hx ▸ List.prefix_rfl⟩,
      fun ⟨h1, h2⟩ ↦ List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le)⟩
  | append_singleton t' i ih =>
    have hb_eq : b.1 = (a.1 ++ t') ++ [i] := by simpa [List.append_assoc] using ht.symm
    have hb_mem := mem_ulamHarrisBallFinset.mp b.2
    let m : ulamHarrisBallFinset ω h := ⟨a.1 ++ t', mem_ulamHarrisBallFinset.mpr
      ⟨le_trans (by rw [hb_eq]; simp) hb_mem.1,
        ulamHarrisAlive_of_prefix ⟨[i], hb_eq.symm⟩ hb_mem.2⟩⟩
    rcases ih m rfl with ⟨q, hq_path, hq_supp⟩
    have hadj : (ulamHarrisTreeGraph ω h).Adj m b :=
      ulamHarrisTreeGraph_adj.mpr (by rw [hb_eq]; exact ulamHarrisGraph_adj_snoc _ i)
    let p := q.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have hpref : ∀ w : List ℕ, w <+: (a.1 ++ t') ++ [i] ↔
        w <+: a.1 ++ t' ∨ w = (a.1 ++ t') ++ [i] := fun w ↦ by
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h1 ↦ h1.elim (·.trans ⟨[i], rfl⟩) (· ▸ List.prefix_rfl)⟩
      rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
      · exact Or.inr (by simpa using hr)
      · exact Or.inl ⟨r', by simpa using congrArg List.dropLast hr⟩
    have hsupp : ∀ x : ulamHarrisBallFinset ω h, x ∈ p.support ↔ a.1 <+: x.1 ∧ x.1 <+: b.1 :=
      fun x ↦ by
        simp only [p, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton,
          hq_supp x, Subtype.ext_iff, hb_eq, hpref x.1]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩)
            (fun hx ↦ ⟨hx ▸ ⟨t' ++ [i], by simp [List.append_assoc]⟩, Or.inr hx⟩),
          fun ⟨h1, h2⟩ ↦ h2.elim (fun h2' ↦ Or.inl ⟨h1, h2'⟩) Or.inr⟩
    refine ⟨p, ?_, hsupp⟩
    rw [SimpleGraph.Walk.isPath_def]; dsimp only [p]
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons]
    refine List.nodup_append.mpr
      ⟨hq_path.support_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    have hle := ((hq_supp b).mp ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)).2.length_le
    dsimp only [m] at hle; rw [hb_eq] at hle; simp at hle

private lemma lca_offDiag_branch_indices (ω : List ℕ → ℕ) (h : ℕ)
    {u v : ulamHarrisBallFinset ω h}
    (hu : u ∈ spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h)
    (hv : v ∈ spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h)
    (huv : u ≠ v) :
    let z := treeLowestCommonAncestor (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) u v
    z.1.length < h ∧ z.1 ∈ ulamHarrisGenFinset ω z.1.length ∧
      ∃ i < ω z.1, ∃ j < ω z.1, i ≠ j ∧ (z.1 ++ [i]) <+: u.1 ∧ (z.1 ++ [j]) <+: v.1 := by
  let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
  intro z
  have hu_len : u.1.length = h := by
    simpa [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hu
  have hv_len : v.1.length = h := by
    simpa [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hv
  rcases prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω h u v with ⟨⟨tu, htu⟩, ⟨tv, htv⟩⟩
  change z.1 ++ tu = u.1 at htu; change z.1 ++ tv = v.1 at htv
  have htu_len := congrArg List.length htu; have htv_len := congrArg List.length htv
  rw [List.length_append, hu_len] at htu_len; rw [List.length_append, hv_len] at htv_len
  have hz_lt : z.1.length < h := by
    by_contra hnot
    have htu0 : tu = [] := List.length_eq_zero_iff.mp (by omega)
    have htv0 : tv = [] := List.length_eq_zero_iff.mp (by omega)
    rw [htu0, List.append_nil] at htu; rw [htv0, List.append_nil] at htv
    exact huv (Subtype.ext (htu.symm.trans htv))
  rcases tu with _ | ⟨i, tu'⟩; · simp at htu_len; omega
  rcases tv with _ | ⟨j, tv'⟩; · simp at htv_len; omega
  have hpu : (z.1 ++ [i]) <+: u.1 := ⟨tu', by simpa [List.append_assoc] using htu⟩
  have hpv : (z.1 ++ [j]) <+: v.1 := ⟨tv', by simpa [List.append_assoc] using htv⟩
  have hi_al := ulamHarrisAlive_of_prefix hpu (mem_ulamHarrisBallFinset.mp u.2).2
  have hj_al := ulamHarrisAlive_of_prefix hpv (mem_ulamHarrisBallFinset.mp v.2).2
  refine ⟨hz_lt, mem_ulamHarrisGenFinset.mpr ⟨rfl, (mem_ulamHarrisBallFinset.mp z.2).2⟩,
    i, (by simpa [ulamHarrisAlive_snoc] using hi_al : _ ∧ i < ω z.1).2,
    j, (by simpa [ulamHarrisAlive_snoc] using hj_al : _ ∧ j < ω z.1).2, ?_, hpu, hpv⟩
  rintro rfl; classical
  let w : ulamHarrisBallFinset ω h :=
    ⟨z.1 ++ [i], mem_ulamHarrisBallFinset.mpr ⟨by simp; omega, hi_al⟩⟩
  have hT : T.IsTree := isTree_ulamHarrisTreeGraph ω h
  have hadj_zw : T.Adj z w := ulamHarrisTreeGraph_adj.mpr (ulamHarrisGraph_adj_snoc z.1 i)
  have he_mem : ∀ x : ulamHarrisBallFinset ω h, w.1 <+: x.1 → s(z, w) ∈ treePathEdges T z x :=
    fun x hwx ↦ by
      rcases exists_uhPrefixPath ω h w x hwx with ⟨qx, hqx, hqx_supp⟩
      have hpx : (SimpleGraph.Walk.cons hadj_zw qx).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff hadj_zw qx).mpr ⟨hqx, fun hz_in ↦ by
          have hle := ((hqx_supp z).mp hz_in).1.length_le; dsimp only [w] at hle; simp at hle⟩
      rw [treePathEdges_eq_edges_toFinset T hT hpx]; simp
  exact Finset.disjoint_left.mp (disjoint_treePathEdges_lca T hT r u v)
    (he_mem u hpu) (he_mem v hpv)

private lemma card_sphere_filter_prefix_shift (ω : List ℕ → ℕ) (h : ℕ) {w : List ℕ}
    (hw_len : w.length ≤ h) (hw_alive : ulamHarrisAlive ω w = true) :
    ((spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h).filter
      (fun u ↦ w <+: u.1)).card = ulamHarrisGenSize (ulamHarrisShift w ω) (h - w.length) := by
  rw [ulamHarrisGenSize_apply]
  refine (Finset.card_bij
    (fun (t : List ℕ) (ht : t ∈ ulamHarrisGenFinset (ulamHarrisShift w ω) (h - w.length)) ↦
      (⟨w ++ t, mem_ulamHarrisBallFinset.mpr ⟨by
        rw [List.length_append, (mem_ulamHarrisGenFinset.mp ht).1]; omega, by
        rw [ulamHarrisAlive_append, hw_alive, Bool.true_and]
        exact (mem_ulamHarrisGenFinset.mp ht).2⟩⟩ : ulamHarrisBallFinset ω h))
    (fun t ht ↦ Finset.mem_filter.mpr ⟨by
      rw [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot, ENat.natCast_inj,
        List.length_append, (mem_ulamHarrisGenFinset.mp ht).1]; omega, ⟨t, rfl⟩⟩)
    (fun _ _ _ _ heq ↦ List.append_cancel_left (Subtype.mk.inj heq)) fun u hu ↦ ?_).symm
  rcases Finset.mem_filter.mp hu with ⟨hu_sph, t, hwt⟩
  have hu_len : u.1.length = h := by
    simpa [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hu_sph
  have ht_len : t.length = h - w.length := by
    have h1 := congrArg List.length hwt; rw [List.length_append, hu_len] at h1; omega
  have ht_alive : ulamHarrisAlive (ulamHarrisShift w ω) t = true := by
    have hu_alive := (mem_ulamHarrisBallFinset.mp u.2).2
    rw [← hwt, ulamHarrisAlive_append, Bool.and_eq_true] at hu_alive; exact hu_alive.2
  exact ⟨t, mem_ulamHarrisGenFinset.mpr ⟨ht_len, ht_alive⟩, Subtype.ext hwt⟩

private lemma sum_lca_pow_le_diag_add_offDiag (ω : List ℕ → ℕ) (h : ℕ) {K : ℝ} (hK0 : 0 ≤ K) :
    let T := ulamHarrisTreeGraph ω h
    let r := ulamHarrisTreeRoot ω h
    let Λ := spinGlassSphereFinset T r h
    (∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card) ≤
      (ulamHarrisGenSize ω h : ℝ) * K ^ h +
        ∑ ℓ ∈ Finset.range h, K ^ ℓ * ∑ z ∈ ulamHarrisGenFinset ω ℓ,
          ∑ p ∈ (Finset.range (ω z) ×ˢ Finset.range (ω z)).filter (fun p ↦ p.1 ≠ p.2),
            (ulamHarrisGenSize (ulamHarrisShift (z ++ [p.1]) ω) (h - 1 - ℓ) : ℝ) *
              (ulamHarrisGenSize (ulamHarrisShift (z ++ [p.2]) ω) (h - 1 - ℓ) : ℝ) := by
  classical
  intro T r Λ
  rw [← Finset.sum_product',
    ← Finset.sum_filter_add_sum_filter_not (Λ ×ˢ Λ) (fun q ↦ q.1 = q.2)]
  refine add_le_add ?_ ?_
  · have hdiag_card : ((Λ ×ˢ Λ).filter (fun q ↦ q.1 = q.2)).card = ulamHarrisGenSize ω h := by
      rw [← card_spinGlassSphereFinset_ulamHarrisTreeGraph ω h]
      exact Finset.card_bij (fun q _ ↦ q.1)
        (fun _ hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
        (fun _ h1 _ h2 hq ↦ Prod.ext hq
          (((Finset.mem_filter.mp h1).2.symm.trans hq).trans (Finset.mem_filter.mp h2).2))
        (fun u hu ↦ ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
    refine le_of_eq ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ K ^ h) fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_eq⟩
      have hu_len : q.1.1.length = h := by
        simpa [Λ, T, r, mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using
          (Finset.mem_product.mp hq_mem).1
      rw [← hq_eq, treeLowestCommonAncestor_self T (isTree_ulamHarrisTreeGraph ω h),
        card_treePathEdges_ulamHarrisTreeRoot ω h, hu_len],
      Finset.sum_const, nsmul_eq_mul, hdiag_card]
  · let Off := (Λ ×ˢ Λ).filter (fun q ↦ ¬ q.1 = q.2)
    have hoff_lca : ∀ q ∈ Off, (treeLowestCommonAncestor T r q.1 q.2).1.length ∈ Finset.range h :=
      fun q hq ↦ Finset.mem_range.mpr (lca_offDiag_branch_indices ω h
        (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
        (Finset.mem_filter.mp hq).2).1
    rw [← Finset.sum_fiberwise_of_maps_to hoff_lca]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ_lt : ℓ < h := Finset.mem_range.mp hℓ
    rw [Finset.sum_congr rfl (g := fun _ ↦ K ^ ℓ) fun q hq ↦ by
      rw [card_treePathEdges_ulamHarrisTreeRoot ω h, (Finset.mem_filter.mp hq).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm _ (K ^ ℓ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK0 ℓ)
    let U := (ulamHarrisGenFinset ω ℓ).biUnion fun z ↦
      ((Finset.range (ω z) ×ˢ Finset.range (ω z)).filter (fun p ↦ p.1 ≠ p.2)).biUnion fun p ↦
        (Λ.filter (fun u ↦ (z ++ [p.1]) <+: u.1)) ×ˢ (Λ.filter (fun v ↦ (z ++ [p.2]) <+: v.1))
    have hsub : Off.filter (fun q ↦ (treeLowestCommonAncestor T r q.1 q.2).1.length = ℓ) ⊆ U :=
      fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq_off, hz_len⟩
        rcases Finset.mem_filter.mp hq_off with ⟨hq_mem, hne⟩
        rcases Finset.mem_product.mp hq_mem with ⟨hu, hv⟩
        rcases lca_offDiag_branch_indices ω h hu hv hne with
          ⟨_, hz_gen, i, hi, j, hj, hij, hpu, hpv⟩
        rw [hz_len] at hz_gen
        exact Finset.mem_biUnion.mpr ⟨_, hz_gen, Finset.mem_biUnion.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hij⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hpu⟩,
              Finset.mem_filter.mpr ⟨hv, hpv⟩⟩⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun z hz ↦ (Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun p hp ↦ by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
          rcases mem_ulamHarrisGenFinset.mp hz with ⟨hz_len, hz_alive⟩
          have ha1 : ulamHarrisAlive ω (z ++ [p.1]) = true := by
            simpa [ulamHarrisAlive_snoc, hz_alive] using Finset.mem_range.mp hp1
          have ha2 : ulamHarrisAlive ω (z ++ [p.2]) = true := by
            simpa [ulamHarrisAlive_snoc, hz_alive] using Finset.mem_range.mp hp2
          have hl1 : (z ++ [p.1]).length = ℓ + 1 := by simp [hz_len]
          have hl2 : (z ++ [p.2]).length = ℓ + 1 := by simp [hz_len]
          rw [Finset.card_product, card_sphere_filter_prefix_shift ω h (hl1 ▸ hℓ_lt) ha1,
            card_sphere_filter_prefix_shift ω h (hl2 ▸ hℓ_lt) ha2, hl1, hl2,
            show h - (ℓ + 1) = h - 1 - ℓ by omega])))

private lemma lintegral_offDiag_term_eq (ζ : Measure ℕ) [HasFiniteOffspringMean ζ]
    (ℓ m : ℕ) {z : List ℕ} (hz : z.length = ℓ) {i j : ℕ} (hij : i ≠ j) :
    (∫⁻ ω, ENNReal.ofReal
      (Set.indicator {ω' | z ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω *
        Set.indicator {ω' | i < ω' z ∧ j < ω' z} (fun _ ↦ (1 : ℝ)) ω *
        (ulamHarrisGenSize (ulamHarrisShift (z ++ [i]) ω) m : ℝ) *
        (ulamHarrisGenSize (ulamHarrisShift (z ++ [j]) ω) m : ℝ)) ∂gwTreeMeasure ζ) =
      ENNReal.ofReal ((gwTreeMeasure ζ).real {ω' | z ∈ ulamHarrisGenFinset ω' ℓ}) *
        ENNReal.ofReal (ζ.real {k : ℕ | i < k ∧ j < k}) *
        ENNReal.ofReal ((offspringMean ζ) ^ m) * ENNReal.ofReal ((offspringMean ζ) ^ m) := by
  let α : Fin 4 → Type
    | 0 => {w : List ℕ // w.length < ℓ}
    | 1 => Unit
    | 2 => List ℕ
    | 3 => List ℕ
  let φ : ∀ k : Fin 4, α k → List ℕ
    | 0 => Subtype.val
    | 1 => fun _ ↦ z
    | 2 => fun t ↦ (z ++ [i]) ++ t
    | 3 => fun t ↦ (z ++ [j]) ++ t
  have hφ_inj : ∀ k : Fin 4, Function.Injective (φ k) := by
    intro k; fin_cases k
    exacts [Subtype.val_injective, fun _ _ _ ↦ rfl, fun _ _ h ↦ List.append_cancel_left h,
      fun _ _ h ↦ List.append_cancel_left h]
  have hdisj_lt_eq : Disjoint (Set.range (φ 0)) (Set.range (φ 1)) :=
    Set.disjoint_left.mpr fun _ ⟨w, hw⟩ ⟨_, hw'⟩ ↦ by
      have h1 := w.2; dsimp only [φ] at hw hw'; rw [hw, ← hw', hz] at h1; exact lt_irrefl ℓ h1
  have hdisj_sub : ∀ (k₀ k₁ : Fin 4), (k₀ = 0 ∨ k₀ = 1) → (k₁ = 2 ∨ k₁ = 3) →
      Disjoint (Set.range (φ k₀)) (Set.range (φ k₁)) := fun k₀ k₁ hk₀ hk₁ ↦
    Set.disjoint_left.mpr fun x ⟨a, ha⟩ ⟨t, ht⟩ ↦ by
      have hlen : ℓ + 1 ≤ x.length := by
        rcases hk₁ with rfl | rfl <;>
          (dsimp only [φ] at ht; rw [← ht, List.length_append, List.length_append,
            List.length_singleton, hz]; omega)
      rcases hk₀ with rfl | rfl
      · have h2 := a.2; dsimp only [φ] at ha; rw [ha] at h2; omega
      · dsimp only [φ] at ha; rw [← ha, hz] at hlen; omega
  have hdisj_23 : Disjoint (Set.range (φ 2)) (Set.range (φ 3)) :=
    Set.disjoint_left.mpr fun _ ⟨_, ht₁⟩ ⟨_, ht₂⟩ ↦ hij <| by
      have heq := ht₁.trans ht₂.symm; dsimp only [φ] at heq
      rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at heq
      exact (List.cons.inj (List.append_cancel_left heq)).1
  have hφ_disj : Pairwise fun k₁ k₂ ↦ Disjoint (Set.range (φ k₁)) (Set.range (φ k₂)) := by
    intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂
    exacts [(hne rfl).elim, hdisj_lt_eq, hdisj_sub 0 2 (Or.inl rfl) (Or.inl rfl),
      hdisj_sub 0 3 (Or.inl rfl) (Or.inr rfl), hdisj_lt_eq.symm, (hne rfl).elim,
      hdisj_sub 1 2 (Or.inr rfl) (Or.inl rfl), hdisj_sub 1 3 (Or.inr rfl) (Or.inr rfl),
      (hdisj_sub 0 2 (Or.inl rfl) (Or.inl rfl)).symm,
      (hdisj_sub 1 2 (Or.inr rfl) (Or.inl rfl)).symm, (hne rfl).elim, hdisj_23,
      (hdisj_sub 0 3 (Or.inl rfl) (Or.inr rfl)).symm,
      (hdisj_sub 1 3 (Or.inr rfl) (Or.inr rfl)).symm, hdisj_23.symm, (hne rfl).elim]
  have hind_raw : iIndepFun (fun k (ω : List ℕ → ℕ) (a : α k) ↦ ω (φ k a)) (gwTreeMeasure ζ) := by
    rw [gwTreeMeasure_def]
    exact iIndepFun_infinitePi_comp_of_pairwiseDisjoint (fun _ : List ℕ ↦ ζ) φ hφ_inj hφ_disj
  let ext0 : (α 0 → ℕ) → List ℕ → ℕ := fun f w ↦ if hw : w.length < ℓ then f ⟨w, hw⟩ else 0
  have hext0_meas : Measurable ext0 := measurable_pi_iff.mpr fun w ↦ by
    dsimp only [ext0]; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  let g : ∀ k : Fin 4, (α k → ℕ) → ℝ≥0∞
    | 0 => fun f ↦ ENNReal.ofReal
        (Set.indicator {ω' | z ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) (ext0 f))
    | 1 => fun f ↦ ENNReal.ofReal (if i < f () ∧ j < f () then (1 : ℝ) else 0)
    | 2 => fun f ↦ ENNReal.ofReal (ulamHarrisGenSize f m : ℝ)
    | 3 => fun f ↦ ENNReal.ofReal (ulamHarrisGenSize f m : ℝ)
  have hm_gen := measurableSet_mem_ulamHarrisGenFinset_local ℓ hz
  have hm_gs : Measurable fun f : List ℕ → ℕ ↦ ENNReal.ofReal (ulamHarrisGenSize f m : ℝ) :=
    ENNReal.measurable_ofReal.comp (measurable_from_top.comp (measurable_ulamHarrisGenSize m))
  have hg_meas : ∀ k : Fin 4, Measurable (g k) := fun k ↦ by
    fin_cases k
    · exact ENNReal.measurable_ofReal.comp ((measurable_const.indicator hm_gen).comp hext0_meas)
    · exact ENNReal.measurable_ofReal.comp
        ((measurable_of_countable (fun n : ℕ ↦ if i < n ∧ j < n then (1 : ℝ) else 0)).comp
          (measurable_pi_apply ()))
    · exact hm_gs
    · exact hm_gs
  let X : Fin 4 → (List ℕ → ℕ) → ℝ≥0∞ := fun k ω ↦ g k (fun a ↦ ω (φ k a))
  have hX0_fn : X 0 = fun ω ↦ ENNReal.ofReal
      (Set.indicator {ω' | z ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; dsimp only [X, g]
    let S : Set (List ℕ → ℕ) := {ω' | z ∈ ulamHarrisGenFinset ω' ℓ}
    have h0_eq : ext0 (fun a : α 0 ↦ ω (φ 0 a)) ∈ S ↔ ω ∈ S := by
      simp only [S, Set.mem_ofPred_eq, mem_ulamHarrisGenFinset, hz, true_and]
      rw [ulamHarrisAlive_congr_of_length_lt (ω₁ := ext0 (fun a : α 0 ↦ ω (φ 0 a))) (ω₂ := ω)
        (fun w hw ↦ by rw [hz] at hw; simp [ext0, φ, hw])]
    by_cases hz_in : ω ∈ S
    · rw [Set.indicator_of_mem (h0_eq.mpr hz_in), Set.indicator_of_mem hz_in]
    · rw [Set.indicator_of_notMem (mt h0_eq.mp hz_in), Set.indicator_of_notMem hz_in]
  have hprod_eq : ∀ ω : List ℕ → ℕ, ENNReal.ofReal
      (Set.indicator {ω' | z ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω *
        Set.indicator {ω' | i < ω' z ∧ j < ω' z} (fun _ ↦ (1 : ℝ)) ω *
        (ulamHarrisGenSize (ulamHarrisShift (z ++ [i]) ω) m : ℝ) *
        (ulamHarrisGenSize (ulamHarrisShift (z ++ [j]) ω) m : ℝ)) = ∏ k : Fin 4, X k ω :=
    fun ω ↦ by
      have hX1 : X 1 ω = ENNReal.ofReal
          (Set.indicator {ω' | i < ω' z ∧ j < ω' z} (fun _ ↦ (1 : ℝ)) ω) := by
        dsimp only [X, g, φ]; by_cases hij_in : i < ω z ∧ j < ω z <;> simp [hij_in]
      have hnn0 := Set.indicator_nonneg (s := {ω' : List ℕ → ℕ | z ∈ ulamHarrisGenFinset ω' ℓ})
        (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω
      have hnn1 := Set.indicator_nonneg (s := {ω' : List ℕ → ℕ | i < ω' z ∧ j < ω' z})
        (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω
      rw [Fin.prod_univ_four, congrFun hX0_fn ω, hX1]
      dsimp only [X, g, φ, ulamHarrisShift_def]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hnn0 hnn1) (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (mul_nonneg hnn0 hnn1), ENNReal.ofReal_mul hnn0]
  simp_rw [hprod_eq]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X (hind_raw.comp g hg_meas)
    (fun k ↦ (hg_meas k).comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (φ k a))),
    Fin.prod_univ_four]
  have hI0 : (∫⁻ ω, X 0 ω ∂gwTreeMeasure ζ) =
      ENNReal.ofReal ((gwTreeMeasure ζ).real {ω' | z ∈ ulamHarrisGenFinset ω' ℓ}) := by
    rw [hX0_fn, ← ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).indicator hm_gen)
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
      integral_indicator_const 1 hm_gen, smul_eq_mul, mul_one]
  have hI1 : (∫⁻ ω, X 1 ω ∂gwTreeMeasure ζ) = ENNReal.ofReal (ζ.real {k : ℕ | i < k ∧ j < k}) := by
    have hm_set : MeasurableSet {k : ℕ | i < k ∧ j < k} := .of_discrete
    have hX1_eq : ∀ ω : List ℕ → ℕ, X 1 ω = ENNReal.ofReal
        (Set.indicator {k' : ℕ | i < k' ∧ j < k'} (fun _ ↦ (1 : ℝ)) (ω z)) := fun ω ↦ by
      dsimp only [X, g, φ]; by_cases hij_in : i < ω z ∧ j < ω z <;> simp [hij_in]
    simp_rw [hX1_eq]
    have hmap := lintegral_map (μ := gwTreeMeasure ζ)
      (f := fun k : ℕ ↦ ENNReal.ofReal
        (Set.indicator {k' : ℕ | i < k' ∧ j < k'} (fun _ ↦ (1 : ℝ)) k))
      (g := fun ω : List ℕ → ℕ ↦ ω z)
      (ENNReal.measurable_ofReal.comp (measurable_const.indicator hm_set)) (measurable_pi_apply z)
    rw [gwTreeMeasure_map_eval ζ z] at hmap
    rw [← hmap, ← ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).indicator hm_set)
      (ae_of_all _ fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k),
      integral_indicator_const 1 hm_set, smul_eq_mul, mul_one]
  have hI_sub : ∀ c : ℕ, (∫⁻ ω, ENNReal.ofReal
      (ulamHarrisGenSize (ulamHarrisShift (z ++ [c]) ω) m : ℝ) ∂gwTreeMeasure ζ) =
      ENNReal.ofReal ((offspringMean ζ) ^ m) := fun c ↦ by
    have hmap := lintegral_map (μ := gwTreeMeasure ζ)
      (f := fun ω' : List ℕ → ℕ ↦ ENNReal.ofReal (ulamHarrisGenSize ω' m : ℝ))
      (g := ulamHarrisShift (z ++ [c])) hm_gs (measurable_ulamHarrisShift (z ++ [c]))
    rw [(measurePreserving_ulamHarrisShift_gwTreeMeasure ζ (z ++ [c])).map_eq] at hmap
    rw [← hmap, ← ofReal_integral_eq_lintegral_ofReal (integrable_ulamHarrisGenSize ζ m)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _), integral_ulamHarrisGenSize ζ m]
  rw [hI0, hI1, show X 2 = fun ω ↦ ENNReal.ofReal
      (ulamHarrisGenSize (ulamHarrisShift (z ++ [i]) ω) m : ℝ) from rfl,
    show X 3 = fun ω ↦ ENNReal.ofReal
      (ulamHarrisGenSize (ulamHarrisShift (z ++ [j]) ω) m : ℝ) from rfl, hI_sub i, hI_sub j]

private lemma tsum_genFinset_prob_eq (ζ : Measure ℕ) [HasFiniteOffspringMean ζ] (ℓ : ℕ) :
    (∑' z : {z : List ℕ // z.length = ℓ},
      ENNReal.ofReal ((gwTreeMeasure ζ).real {ω | z.1 ∈ ulamHarrisGenFinset ω ℓ})) =
      ENNReal.ofReal ((offspringMean ζ) ^ ℓ) := by
  let L : Type := {z : List ℕ // z.length = ℓ}
  have hm_gen : ∀ z : L, MeasurableSet {ω : List ℕ → ℕ | z.1 ∈ ulamHarrisGenFinset ω ℓ} :=
    fun z ↦ measurableSet_mem_ulamHarrisGenFinset_local ℓ z.2
  have hterm : ∀ z : L,
      ENNReal.ofReal ((gwTreeMeasure ζ).real {ω | z.1 ∈ ulamHarrisGenFinset ω ℓ}) =
        ∫⁻ ω, ENNReal.ofReal
          (Set.indicator {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω)
          ∂gwTreeMeasure ζ := fun z ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).indicator (hm_gen z))
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
      integral_indicator_const 1 (hm_gen z), smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun z : L ↦ fun ω ↦ ENNReal.ofReal
      (Set.indicator {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω))
    (fun z ↦ (ENNReal.measurable_ofReal.comp
      (measurable_const.indicator (hm_gen z))).aemeasurable)]
  have hpt : ∀ ω : List ℕ → ℕ, (∑' z : L, ENNReal.ofReal
      (Set.indicator {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω)) =
      ENNReal.ofReal (ulamHarrisGenSize ω ℓ : ℝ) := fun ω ↦ by
    let S : Finset L := (ulamHarrisGenFinset ω ℓ).subtype (fun w ↦ w.length = ℓ)
    rw [tsum_eq_sum (s := S) fun z hz ↦ by
      have hz' : ω ∉ {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} :=
        fun hm ↦ hz (Finset.mem_subtype.mpr hm)
      rw [Set.indicator_of_notMem hz']; simp]
    have hcard : S.card = ulamHarrisGenSize ω ℓ := by
      rw [ulamHarrisGenSize_apply]
      exact Finset.card_bij (fun z _ ↦ z.1) (fun _ hz ↦ Finset.mem_subtype.mp hz)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (mem_ulamHarrisGenFinset.mp hw).1⟩, Finset.mem_subtype.mpr hw, rfl⟩)
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun z hz ↦ by
      have hz' : ω ∈ {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} := Finset.mem_subtype.mp hz
      rw [Set.indicator_of_mem hz']; simp,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard, ENNReal.ofReal_natCast]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ulamHarrisGenSize ζ ℓ)
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _), integral_ulamHarrisGenSize ζ ℓ]

private lemma tsum_offDiag_offspring_le_sq {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) :
    (∑' p : {p : ℕ × ℕ // p.1 ≠ p.2},
      ENNReal.ofReal (ζ.real {k : ℕ | p.1.1 < k ∧ p.1.2 < k})) ≤
      ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) := by
  let P2 : Type := {p : ℕ × ℕ // p.1 ≠ p.2}
  have hterm : ∀ p : P2, ENNReal.ofReal (ζ.real {k : ℕ | p.1.1 < k ∧ p.1.2 < k}) =
      ∫⁻ k : ℕ, ENNReal.ofReal
        (Set.indicator {k' : ℕ | p.1.1 < k' ∧ p.1.2 < k'} (fun _ ↦ (1 : ℝ)) k) ∂ζ := fun p ↦ by
    have hm : MeasurableSet {k' : ℕ | p.1.1 < k' ∧ p.1.2 < k'} := .of_discrete
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).indicator hm)
      (ae_of_all _ fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k),
      integral_indicator_const 1 hm, smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun p : P2 ↦ fun k : ℕ ↦ ENNReal.ofReal
      (Set.indicator {k' : ℕ | p.1.1 < k' ∧ p.1.2 < k'} (fun _ ↦ (1 : ℝ)) k))
    (fun _ ↦ (measurable_of_countable _).aemeasurable)]
  have hpt : ∀ k : ℕ, (∑' p : P2, ENNReal.ofReal
      (Set.indicator {k' : ℕ | p.1.1 < k' ∧ p.1.2 < k'} (fun _ ↦ (1 : ℝ)) k)) ≤
      ENNReal.ofReal ((k : ℝ) ^ 2) := fun k ↦ by
    classical
    let F := (Finset.range k ×ˢ Finset.range k).filter (fun q ↦ q.1 ≠ q.2)
    let S : Finset P2 := F.subtype (fun q ↦ q.1 ≠ q.2)
    rw [tsum_eq_sum (s := S) fun p hp ↦ by
      have hp' : k ∉ {k' : ℕ | p.1.1 < k' ∧ p.1.2 < k'} := fun ⟨h1, h2⟩ ↦
        hp (Finset.mem_subtype.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩, p.2⟩))
      rw [Set.indicator_of_notMem hp']; simp]
    have hcard_le : S.card ≤ k * k := by
      rw [Finset.card_bij (fun p _ ↦ p.1) (fun _ hp ↦ Finset.mem_subtype.mp hp)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_subtype.mpr hq, rfl⟩)]
      exact (Finset.card_filter_le _ _).trans (by simp)
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun p hp ↦ by
      rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hp)).1 with ⟨h1, h2⟩
      rw [Set.indicator_of_mem (⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩ :
        k ∈ {k' : ℕ | p.1.1 < k' ∧ p.1.2 < k'})]; simp, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr hcard_le).trans_eq (by rw [← ENNReal.ofReal_natCast, Nat.cast_mul, sq])
  exact (lintegral_mono hpt).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hζ2 (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

private lemma lintegral_offDiag_level_le {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {h ℓ : ℕ} (hℓ : ℓ < h) :
    (∫⁻ ω, ENNReal.ofReal
      (∑ z ∈ ulamHarrisGenFinset ω ℓ,
        ∑ p ∈ (Finset.range (ω z) ×ˢ Finset.range (ω z)).filter (fun p ↦ p.1 ≠ p.2),
          (ulamHarrisGenSize (ulamHarrisShift (z ++ [p.1]) ω) (h - 1 - ℓ) : ℝ) *
            (ulamHarrisGenSize (ulamHarrisShift (z ++ [p.2]) ω) (h - 1 - ℓ) : ℝ))
      ∂gwTreeMeasure ζ) ≤
      ENNReal.ofReal ((∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) * (offspringMean ζ) ^ (2 * h - ℓ - 2)) := by
  have : HasFiniteOffspringMean ζ := hasFiniteOffspringMean_of_integrable_sq hζ2
  let m := h - 1 - ℓ; let L : Type := {z : List ℕ // z.length = ℓ}
  let P2 : Type := {p : ℕ × ℕ // p.1 ≠ p.2}
  let term : L × P2 → (List ℕ → ℕ) → ℝ≥0∞ := fun ⟨z, p⟩ ω ↦
    ENNReal.ofReal
      (Set.indicator {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} (fun _ ↦ (1 : ℝ)) ω *
        Set.indicator {ω' | p.1.1 < ω' z.1 ∧ p.1.2 < ω' z.1} (fun _ ↦ (1 : ℝ)) ω *
        (ulamHarrisGenSize (ulamHarrisShift (z.1 ++ [p.1.1]) ω) m : ℝ) *
        (ulamHarrisGenSize (ulamHarrisShift (z.1 ++ [p.1.2]) ω) m : ℝ))
  have hterm_meas : ∀ idx : L × P2, Measurable (term idx) := fun ⟨z, p⟩ ↦ by
    have hm_gen := measurableSet_mem_ulamHarrisGenFinset_local ℓ z.2
    have hm_deg : MeasurableSet {ω' : List ℕ → ℕ | p.1.1 < ω' z.1 ∧ p.1.2 < ω' z.1} :=
      (measurableSet_lt measurable_const (measurable_pi_apply z.1)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply z.1))
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.indicator hm_gen).mul (measurable_const.indicator hm_deg)).mul
        (measurable_from_top.comp ((measurable_ulamHarrisGenSize m).comp
          (measurable_ulamHarrisShift (z.1 ++ [p.1.1]))))).mul
        (measurable_from_top.comp ((measurable_ulamHarrisGenSize m).comp
          (measurable_ulamHarrisShift (z.1 ++ [p.1.2])))))
  have hpt : ∀ ω : List ℕ → ℕ, ENNReal.ofReal
      (∑ z ∈ ulamHarrisGenFinset ω ℓ,
        ∑ p ∈ (Finset.range (ω z) ×ˢ Finset.range (ω z)).filter (fun p ↦ p.1 ≠ p.2),
          (ulamHarrisGenSize (ulamHarrisShift (z ++ [p.1]) ω) m : ℝ) *
            (ulamHarrisGenSize (ulamHarrisShift (z ++ [p.2]) ω) m : ℝ)) =
      ∑' idx : L × P2, term idx ω := fun ω ↦ by
    classical
    let Sz : Finset L := (ulamHarrisGenFinset ω ℓ).subtype (fun w ↦ w.length = ℓ)
    let Sp : L → Finset P2 := fun z ↦
      ((Finset.range (ω z.1) ×ˢ Finset.range (ω z.1)).filter (fun p ↦ p.1 ≠ p.2)).subtype
        (fun p ↦ p.1 ≠ p.2)
    let S : Finset (L × P2) := Sz.sigma Sp |>.map
      ⟨fun x ↦ (x.1, x.2), fun a b h ↦ Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
    rw [tsum_eq_sum (s := S) fun ⟨z, p⟩ hnot ↦ by
      by_cases hz : z ∈ Sz
      · have hp : p ∉ Sp z := fun hp_in ↦ hnot (Finset.mem_map.mpr
          ⟨⟨z, p⟩, Finset.mem_sigma.mpr ⟨hz, hp_in⟩, rfl⟩)
        have hp' : ω ∉ {ω' | p.1.1 < ω' z.1 ∧ p.1.2 < ω' z.1} := fun ⟨h1, h2⟩ ↦
          hp (Finset.mem_subtype.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩, p.2⟩))
        dsimp only [term]; rw [Set.indicator_of_notMem hp']; simp
      · have hz' : ω ∉ {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} :=
          fun hm ↦ hz (Finset.mem_subtype.mpr hm)
        dsimp only [term]; rw [Set.indicator_of_notMem hz']; simp]
    rw [Finset.sum_map, Finset.sum_sigma, ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    refine (Finset.sum_bij (fun (z : L) _ ↦ z.1) (fun _ hz ↦ Finset.mem_subtype.mp hz)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (mem_ulamHarrisGenFinset.mp hw).1⟩, Finset.mem_subtype.mpr hw, rfl⟩)
      fun z hz ↦ ?_).symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    refine Finset.sum_bij (fun (p : P2) _ ↦ p.1) (fun _ hp ↦ Finset.mem_subtype.mp hp)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_subtype.mpr hq, rfl⟩)
      fun p hp ↦ ?_
    rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hp)).1 with ⟨h1, h2⟩
    have hz' : ω ∈ {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ} := Finset.mem_subtype.mp hz
    change term (z, p) ω = _; dsimp only [term]
    rw [Set.indicator_of_mem hz', Set.indicator_of_mem (⟨Finset.mem_range.mp h1,
      Finset.mem_range.mp h2⟩ : ω ∈ {ω' | p.1.1 < ω' z.1 ∧ p.1.2 < ω' z.1}), one_mul, one_mul]
  rw [lintegral_congr hpt, lintegral_tsum fun idx ↦ (hterm_meas idx).aemeasurable,
    tsum_prod (f := fun (z : L) (p : P2) ↦ ∫⁻ a, term (z, p) a ∂gwTreeMeasure ζ)]
  have heq_lp : ∀ (z : L) (p : P2), (∫⁻ a, term (z, p) a ∂gwTreeMeasure ζ) =
      ENNReal.ofReal ((gwTreeMeasure ζ).real {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ}) *
        ENNReal.ofReal (ζ.real {k : ℕ | p.1.1 < k ∧ p.1.2 < k}) *
        ENNReal.ofReal ((offspringMean ζ) ^ m) * ENNReal.ofReal ((offspringMean ζ) ^ m) :=
    fun z p ↦ lintegral_offDiag_term_eq ζ ℓ m z.2 p.2
  simp_rw [heq_lp]
  have hexp_eq : 2 * h - ℓ - 2 = ℓ + (m + m) := by dsimp only [m]; omega
  calc
    (∑' z : L, ∑' p : P2,
        ENNReal.ofReal ((gwTreeMeasure ζ).real {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ}) *
          ENNReal.ofReal (ζ.real {k : ℕ | p.1.1 < k ∧ p.1.2 < k}) *
          ENNReal.ofReal ((offspringMean ζ) ^ m) * ENNReal.ofReal ((offspringMean ζ) ^ m))
      = (∑' z : L, ENNReal.ofReal ((gwTreeMeasure ζ).real {ω' | z.1 ∈ ulamHarrisGenFinset ω' ℓ})) *
          (∑' p : P2, ENNReal.ofReal (ζ.real {k : ℕ | p.1.1 < k ∧ p.1.2 < k})) *
          ENNReal.ofReal ((offspringMean ζ) ^ m) * ENNReal.ofReal ((offspringMean ζ) ^ m) := by
            simp_rw [mul_assoc, ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.tsum_mul_right]; ring
    _ ≤ ENNReal.ofReal ((offspringMean ζ) ^ ℓ) * ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) *
          ENNReal.ofReal ((offspringMean ζ) ^ m) * ENNReal.ofReal ((offspringMean ζ) ^ m) := by
            rw [tsum_genFinset_prob_eq ζ ℓ]; gcongr; exact tsum_offDiag_offspring_le_sq hζ2
    _ = ENNReal.ofReal ((∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) * (offspringMean ζ) ^ (2 * h - ℓ - 2)) := by
            have hd0 := offspringMean_nonneg ζ
            have hsq0 : 0 ≤ ∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ := integral_nonneg fun _ ↦ sq_nonneg _
            rw [← ENNReal.ofReal_mul (pow_nonneg hd0 ℓ),
              ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hd0 ℓ) hsq0),
              ← ENNReal.ofReal_mul
                (mul_nonneg (mul_nonneg (pow_nonneg hd0 ℓ) hsq0) (pow_nonneg hd0 m)),
              hexp_eq, pow_add, pow_add]
            congr 1; ring

private lemma measurable_via_ballFinset_local {α : Type*} [MeasurableSpace α] (h : ℕ)
    {F : (List ℕ → ℕ) → α}
    (hcongr : ∀ ω₁ ω₂ : List ℕ → ℕ, ulamHarrisBallFinset ω₁ h = ulamHarrisBallFinset ω₂ h →
      F ω₁ = F ω₂) : Measurable F := by
  classical
  have := measurableSingletonClass_finset_list_nat_local
  let rep : Finset (List ℕ) → List ℕ → ℕ := fun S ↦
    if hS : ∃ ω, ulamHarrisBallFinset ω h = S then hS.choose else fun _ ↦ 0
  rw [show F = (fun S ↦ F (rep S)) ∘ (fun ω ↦ ulamHarrisBallFinset ω h) from funext fun ω ↦ by
    have hex : ∃ ω', ulamHarrisBallFinset ω' h = ulamHarrisBallFinset ω h := ⟨ω, rfl⟩
    dsimp only [Function.comp_apply, rep]; rw [dite_eq_left hex]
    exact hcongr ω hex.choose hex.choose_spec.symm]
  exact (measurable_of_countable _).comp (measurable_ulamHarrisBallFinset_local h)

private lemma ksThreshold_lt_ofReal_props {d β : ℝ} (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (hks : ksThreshold β φ < ENNReal.ofReal d) :
    let p : ℝ := ∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ
    let K : ℝ := (ksThreshold β φ).toReal
    1 < d ∧ 0 < p ∧ 1 ≤ K ∧ K < d ∧ p * K = 1 := by
  intro p K
  have h1_le : 1 ≤ ksThreshold β φ := one_le_ksThreshold β φ
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal d := lt_of_le_of_lt h1_le hks
  have hd_pos : 0 < d := ENNReal.ofReal_pos.mp (zero_lt_one.trans h1_lt)
  have hks_lt_top : ksThreshold β φ < ⊤ := hks.trans ENNReal.ofReal_lt_top
  have hp_eq : p = ∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ :=
    integral_congr_ae (ae_of_all _ fun x ↦ edgeInfluence_sq_eq β x)
  have hp_pos : 0 < p := by
    rw [hp_eq]; rwa [ksThreshold_def, ENNReal.inv_lt_top, ENNReal.ofReal_pos] at hks_lt_top
  exact ⟨by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hd_pos] at h1_lt, hp_pos,
    by simpa [K] using ENNReal.toReal_mono hks_lt_top.ne h1_le,
    by simpa [K, ENNReal.toReal_ofReal hd_pos.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hks,
    by dsimp only [K]; rw [ksThreshold_def, ← hp_eq, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp_pos.le, mul_inv_cancel₀ hp_pos.ne']⟩

private lemma measurable_lcaPowSum_local (h : ℕ) (K : ℝ) :
    Measurable fun ω : List ℕ → ℕ ↦
      let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
      let Λ := spinGlassSphereFinset T r h
      ∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card := by
  refine measurable_via_ballFinset_local h fun ω₁ ω₂ hball ↦ ?_
  let eV : ulamHarrisBallFinset ω₁ h ≃ ulamHarrisBallFinset ω₂ h :=
    ⟨fun x ↦ ⟨x.1, hball ▸ x.2⟩, fun y ↦ ⟨y.1, hball.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let fHom : ulamHarrisTreeGraph ω₁ h →g ulamHarrisTreeGraph ω₂ h := ⟨eV, fun {a b} hab ↦ by
    rw [ulamHarrisTreeGraph_adj]; exact (ulamHarrisTreeGraph_adj (u := a) (v := b)).mp hab⟩
  have hsph : ∀ x : ulamHarrisBallFinset ω₁ h,
      (x ∈ spinGlassSphereFinset (ulamHarrisTreeGraph ω₁ h) (ulamHarrisTreeRoot ω₁ h) h) ↔
        (eV x ∈ spinGlassSphereFinset (ulamHarrisTreeGraph ω₂ h) (ulamHarrisTreeRoot ω₂ h) h) :=
    fun _ ↦ by simp only [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot]; rfl
  have hlca_len : ∀ u v : ulamHarrisBallFinset ω₁ h,
      (treeLowestCommonAncestor (ulamHarrisTreeGraph ω₁ h) (ulamHarrisTreeRoot ω₁ h) u v).1.length =
        (treeLowestCommonAncestor (ulamHarrisTreeGraph ω₂ h) (ulamHarrisTreeRoot ω₂ h)
          (eV u) (eV v)).1.length := fun u v ↦ by
    obtain ⟨q₁, hq₁, _⟩ := (isTree_ulamHarrisTreeGraph ω₁ h).existsUnique_path u v
    have hq₂ : (q₁.map fHom).IsPath := hq₁.map eV.injective
    have hcard_uv : (treePathEdges (ulamHarrisTreeGraph ω₁ h) u v).card =
        (treePathEdges (ulamHarrisTreeGraph ω₂ h) (eV u) (eV v)).card := by
      rw [treePathEdges_eq_edges_toFinset _ (isTree_ulamHarrisTreeGraph ω₁ h) hq₁,
        show eV u = fHom u from rfl, show eV v = fHom v from rfl,
        treePathEdges_eq_edges_toFinset _ (isTree_ulamHarrisTreeGraph ω₂ h) hq₂,
        List.toFinset_card_of_nodup hq₁.edges_nodup, List.toFinset_card_of_nodup hq₂.edges_nodup,
        SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_map]
    let n₁ :=
      (treeLowestCommonAncestor (ulamHarrisTreeGraph ω₁ h) (ulamHarrisTreeRoot ω₁ h) u v).1.length
    let n₂ := (treeLowestCommonAncestor (ulamHarrisTreeGraph ω₂ h) (ulamHarrisTreeRoot ω₂ h)
      (eV u) (eV v)).1.length
    have hc1 := card_treePathEdges_ulamHarrisTreeGraph_eq ω₁ h u v
    have hc2 := card_treePathEdges_ulamHarrisTreeGraph_eq ω₂ h (eV u) (eV v)
    change (treePathEdges (ulamHarrisTreeGraph ω₁ h) u v).card =
      (u.1.length - n₁) + (v.1.length - n₁) at hc1
    change (treePathEdges (ulamHarrisTreeGraph ω₂ h) (eV u) (eV v)).card =
      (u.1.length - n₂) + (v.1.length - n₂) at hc2
    have h1 := (prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω₁ h u v).1.length_le
    have h2 := (prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω₁ h u v).2.length_le
    have h3 := (prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω₂ h (eV u) (eV v)).1.length_le
    have h4 := (prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω₂ h (eV u) (eV v)).2.length_le
    change n₁ ≤ u.1.length at h1; change n₁ ≤ v.1.length at h2
    change n₂ ≤ u.1.length at h3; change n₂ ≤ v.1.length at h4; omega
  refine Finset.sum_bij (fun u _ ↦ eV u) (fun u hu ↦ (hsph u).mp hu)
    (fun _ _ _ _ h1 ↦ eV.injective h1)
    (fun y hy ↦ ⟨eV.symm y, (hsph (eV.symm y)).mpr (by simpa using hy), eV.apply_symm_apply y⟩)
    fun u _ ↦ Finset.sum_bij (fun v _ ↦ eV v) (fun v hv ↦ (hsph v).mp hv)
      (fun _ _ _ _ h1 ↦ eV.injective h1)
      (fun y hy ↦ ⟨eV.symm y, (hsph (eV.symm y)).mpr (by simpa using hy), eV.apply_symm_apply y⟩)
      fun v _ ↦ by
        rw [card_treePathEdges_ulamHarrisTreeRoot ω₁ h,
          card_treePathEdges_ulamHarrisTreeRoot ω₂ h, hlca_len u v]

private lemma measurable_offDiagLevel_local (h ℓ : ℕ) (hℓ_lt : ℓ < h) :
    Measurable fun ω : List ℕ → ℕ ↦
      ∑ z ∈ ulamHarrisGenFinset ω ℓ,
        ∑ q ∈ (Finset.range (ω z) ×ˢ Finset.range (ω z)).filter (fun q ↦ q.1 ≠ q.2),
          (ulamHarrisGenSize (ulamHarrisShift (z ++ [q.1]) ω) (h - 1 - ℓ) : ℝ) *
            (ulamHarrisGenSize (ulamHarrisShift (z ++ [q.2]) ω) (h - 1 - ℓ) : ℝ) := by
  refine measurable_via_ballFinset_local h fun ω₁ ω₂ hball ↦ ?_
  have hval_le : ∀ (a b : List ℕ → ℕ), ulamHarrisBallFinset a h = ulamHarrisBallFinset b h →
      ∀ w : List ℕ, ulamHarrisAlive a w = true → w.length < h → a w ≤ b w :=
    fun a b hab w hw_a hw_lt ↦ by_contra fun hnot ↦ by
      have hmem : w ++ [b w] ∈ ulamHarrisBallFinset a h := mem_ulamHarrisBallFinset.mpr
        ⟨by simp; omega, by simpa [ulamHarrisAlive_snoc, hw_a] using lt_of_not_ge hnot⟩
      rw [hab, mem_ulamHarrisBallFinset, ulamHarrisAlive_snoc, Bool.and_eq_true,
        decide_eq_true_eq] at hmem
      exact lt_irrefl _ hmem.2.2
  have hgen_eq : ulamHarrisGenFinset ω₁ ℓ = ulamHarrisGenFinset ω₂ ℓ := by
    ext z; simp only [mem_ulamHarrisGenFinset]
    exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hz1, (mem_ulamHarrisBallFinset.mp
        (hball ▸ mem_ulamHarrisBallFinset.mpr ⟨hz1 ▸ hℓ_lt.le, hz2⟩)).2⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨hz1, (mem_ulamHarrisBallFinset.mp
        (hball.symm ▸ mem_ulamHarrisBallFinset.mpr ⟨hz1 ▸ hℓ_lt.le, hz2⟩)).2⟩⟩
  rw [hgen_eq]; refine Finset.sum_congr rfl fun z hz ↦ ?_
  rcases mem_ulamHarrisGenFinset.mp hz with ⟨hz_len, hz_alive2⟩
  have hz_alive1 := (mem_ulamHarrisGenFinset.mp (hgen_eq ▸ hz)).2
  have hval_z : ω₁ z = ω₂ z := le_antisymm
    (hval_le ω₁ ω₂ hball z hz_alive1 (hz_len ▸ hℓ_lt))
    (hval_le ω₂ ω₁ hball.symm z hz_alive2 (hz_len ▸ hℓ_lt))
  rw [hval_z]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
  have hsub_gen : ∀ c < ω₂ z,
      ulamHarrisGenSize (ulamHarrisShift (z ++ [c]) ω₁) (h - 1 - ℓ) =
        ulamHarrisGenSize (ulamHarrisShift (z ++ [c]) ω₂) (h - 1 - ℓ) := fun c hc ↦ by
    have ha1 : ulamHarrisAlive ω₁ (z ++ [c]) = true := by
      simpa [ulamHarrisAlive_snoc, hz_alive1, hval_z] using hc
    have ha2 : ulamHarrisAlive ω₂ (z ++ [c]) = true := by
      simpa [ulamHarrisAlive_snoc, hz_alive2] using hc
    have hlen_zc : (z ++ [c]).length = ℓ + 1 := by simp [hz_len]
    have hsub_eq : h - (z ++ [c]).length = h - 1 - ℓ := by rw [hlen_zc]; omega
    rw [← hsub_eq, ← card_sphere_filter_prefix_shift ω₁ h (hlen_zc ▸ hℓ_lt) ha1,
      ← card_sphere_filter_prefix_shift ω₂ h (hlen_zc ▸ hℓ_lt) ha2]
    exact Finset.card_bij (fun u _ ↦ ⟨u.1, hball ▸ u.2⟩)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨by simpa [mem_spinGlassSphereFinset,
        edist_ulamHarrisTreeRoot] using (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h1 ↦ Subtype.ext (Subtype.mk.inj h1))
      (fun v hv ↦ ⟨⟨v.1, hball.symm ▸ v.2⟩, Finset.mem_filter.mpr ⟨by
        simpa [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using
          (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
  rw [hsub_gen q.1 (Finset.mem_range.mp hq1), hsub_gen q.2 (Finset.mem_range.mp hq2)]

private lemma integrable_lcaPowSum_gwTreeMeasure {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {K : ℝ} (h1K : 1 ≤ K) (h : ℕ) :
    Integrable (fun ω : List ℕ → ℕ ↦
      let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
      let Λ := spinGlassSphereFinset T r h
      ∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card)
      (gwTreeMeasure ζ) := by
  refine ((integrable_ulamHarrisGenSize_sq hζ2 h).const_mul (K ^ h)).mono'
    (measurable_lcaPowSum_local h K).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
  let Λ := spinGlassSphereFinset T r h
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    pow_nonneg (zero_le_one.trans h1K) _)]
  calc (∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card)
      ≤ ∑ _u ∈ Λ, ∑ _v ∈ Λ, K ^ h := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun _ _ ↦ by
        rw [card_treePathEdges_ulamHarrisTreeRoot ω h]
        have hu_len : u.1.length = h := by
          simpa [T, r, Λ, mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hu
        exact pow_le_pow_right₀ h1K
          ((prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω h u _).1.length_le.trans
            hu_len.le)
    _ = K ^ h * (ulamHarrisGenSize ω h : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [card_spinGlassSphereFinset_ulamHarrisTreeGraph ω h]; ring

private lemma integral_lcaPowSum_le_gwTreeMeasure {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {d K : ℝ} (hmean : offspringMean ζ = d)
    (h1K : 1 ≤ K) (hKd : K < d) (h : ℕ) :
    let E2 : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ
    (∫ ω, (let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
        let Λ := spinGlassSphereFinset T r h
        ∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card)
      ∂gwTreeMeasure ζ) ≤ (E2 / d ^ 2) * d ^ (2 * h) * (1 - K / d)⁻¹ := by
  intro E2
  have : HasFiniteOffspringMean ζ := hasFiniteOffspringMean_of_integrable_sq hζ2
  have hd_pos : 0 < d := lt_of_lt_of_le (zero_lt_one.trans_le h1K) hKd.le
  have hK_pos : 0 < K := zero_lt_one.trans_le h1K
  have hd_sq_le : d ^ 2 ≤ E2 := by
    rw [show d = ∫ k : ℕ, (k : ℝ) ∂ζ by rw [← hmean, offspringMean_def]]
    exact sq_integral_le_integral_sq_prob ζ HasFiniteOffspringMean.integrable_natCast hζ2
  let M : ℝ := E2 / d ^ 2
  have hM_pos : 0 < M :=
    div_pos (lt_of_lt_of_le (sq_pos_of_pos hd_pos) hd_sq_le) (sq_pos_of_pos hd_pos)
  let S_lca : (List ℕ → ℕ) → ℝ := fun ω ↦
    let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
    let Λ := spinGlassSphereFinset T r h
    ∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card
  let f_off : ℕ → (List ℕ → ℕ) → ℝ := fun ℓ ω ↦
    ∑ z ∈ ulamHarrisGenFinset ω ℓ,
      ∑ q ∈ (Finset.range (ω z) ×ˢ Finset.range (ω z)).filter (fun q ↦ q.1 ≠ q.2),
        (ulamHarrisGenSize (ulamHarrisShift (z ++ [q.1]) ω) (h - 1 - ℓ) : ℝ) *
          (ulamHarrisGenSize (ulamHarrisShift (z ++ [q.2]) ω) (h - 1 - ℓ) : ℝ)
  have hf_nn : ∀ ℓ ω, 0 ≤ f_off ℓ ω := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hstep1 : (∫⁻ ω, ENNReal.ofReal (S_lca ω) ∂gwTreeMeasure ζ) ≤
      (∫⁻ ω, ENNReal.ofReal ((ulamHarrisGenSize ω h : ℝ) * K ^ h) ∂gwTreeMeasure ζ) +
        ∑ ℓ ∈ Finset.range h,
          ∫⁻ ω, ENNReal.ofReal (K ^ ℓ) * ENNReal.ofReal (f_off ℓ ω) ∂gwTreeMeasure ζ := by
    have hpt : ∀ ω : List ℕ → ℕ, ENNReal.ofReal (S_lca ω) ≤
        ENNReal.ofReal ((ulamHarrisGenSize ω h : ℝ) * K ^ h) +
          ∑ ℓ ∈ Finset.range h, ENNReal.ofReal (K ^ ℓ) * ENNReal.ofReal (f_off ℓ ω) := fun ω ↦ by
      refine (ENNReal.ofReal_le_ofReal (sum_lca_pow_le_diag_add_offDiag ω h hK_pos.le)).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK_pos.le h))
          (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (pow_nonneg hK_pos.le ℓ) (hf_nn ℓ ω)),
        ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ mul_nonneg (pow_nonneg hK_pos.le ℓ) (hf_nn ℓ ω)]
      congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ ENNReal.ofReal_mul (pow_nonneg hK_pos.le ℓ)
    have hsum_int : (∫⁻ ω, ∑ ℓ ∈ Finset.range h,
        ENNReal.ofReal (K ^ ℓ) * ENNReal.ofReal (f_off ℓ ω) ∂gwTreeMeasure ζ) =
        ∑ ℓ ∈ Finset.range h,
          ∫⁻ ω, ENNReal.ofReal (K ^ ℓ) * ENNReal.ofReal (f_off ℓ ω) ∂gwTreeMeasure ζ := by
      have hm_sub : ∀ ℓ : Fin h, AEMeasurable (fun ω ↦ ENNReal.ofReal (K ^ (ℓ : ℕ)) *
          ENNReal.ofReal (f_off (ℓ : ℕ) ω)) (gwTreeMeasure ζ) := fun ℓ ↦
        ((ENNReal.measurable_ofReal.comp
          (measurable_offDiagLevel_local h ℓ.1 ℓ.2)).const_mul _).aemeasurable
      simp_rw [← Fin.sum_univ_eq_sum_range]
      rw [show (fun ω ↦ ∑ i : Fin h, ENNReal.ofReal (K ^ (i : ℕ)) *
          ENNReal.ofReal (f_off (i : ℕ) ω)) = fun ω ↦ ∑' i : Fin h,
            ENNReal.ofReal (K ^ (i : ℕ)) * ENNReal.ofReal (f_off (i : ℕ) ω) from
          funext fun _ ↦ (tsum_fintype _).symm,
        lintegral_tsum hm_sub, tsum_fintype]
    have hm_diag : Measurable fun ω : List ℕ → ℕ ↦
        ENNReal.ofReal ((ulamHarrisGenSize ω h : ℝ) * K ^ h) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_from_top.comp (measurable_ulamHarrisGenSize h)).mul_const _)
    exact (lintegral_mono hpt).trans_eq (by rw [lintegral_add_left hm_diag, hsum_int])
  have hdiag_int : (∫⁻ ω, ENNReal.ofReal ((ulamHarrisGenSize ω h : ℝ) * K ^ h) ∂gwTreeMeasure ζ) ≤
      ENNReal.ofReal (M * d ^ (2 * h) * (K / d) ^ h) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_ulamHarrisGenSize ζ h).mul_const (K ^ h))
        (ae_of_all _ fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK_pos.le h)),
      integral_mul_const, integral_ulamHarrisGenSize ζ h, hmean]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show d ^ h * K ^ h = 1 * d ^ (2 * h) * (K / d) ^ h by
      rw [div_pow, two_mul, pow_add]; field_simp [pow_ne_zero h hd_pos.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((one_le_div (sq_pos_of_pos hd_pos)).mpr hd_sq_le) (pow_nonneg hd_pos.le (2 * h)))
      (pow_nonneg (div_nonneg hK_pos.le hd_pos.le) h)
  have hoff_sum : (∑ ℓ ∈ Finset.range h,
      ∫⁻ ω, ENNReal.ofReal (K ^ ℓ) * ENNReal.ofReal (f_off ℓ ω) ∂gwTreeMeasure ζ) ≤
      ∑ ℓ ∈ Finset.range h, ENNReal.ofReal (M * d ^ (2 * h) * (K / d) ^ ℓ) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ by
      have hℓ_lt : ℓ < h := Finset.mem_range.mp hℓ
      have hm_f : Measurable fun ω : List ℕ → ℕ ↦ ENNReal.ofReal (f_off ℓ ω) :=
        ENNReal.measurable_ofReal.comp (measurable_offDiagLevel_local h ℓ hℓ_lt)
      rw [lintegral_const_mul _ hm_f]
      refine (mul_le_mul_right (lintegral_offDiag_level_le hζ2 hℓ_lt) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hK_pos.le ℓ), hmean]
      congr 1; dsimp only [M, E2]
      have hexp : 2 * h = 2 + ℓ + (2 * h - ℓ - 2) := by omega
      nth_rw 2 [hexp]; rw [div_pow, pow_add, pow_add]
      field_simp [hd_pos.ne', pow_ne_zero ℓ hd_pos.ne']
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (S_lca ω) ∂gwTreeMeasure ζ) ≤
      ENNReal.ofReal (M * d ^ (2 * h) * ∑ ℓ ∈ Finset.range (h + 1), (K / d) ^ ℓ) := by
    refine hstep1.trans ((add_le_add hdiag_int hoff_sum).trans_eq ?_)
    rw [Finset.sum_range_succ, add_comm,
      ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ by positivity,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun ℓ _ ↦ by positivity) (by positivity)]
    congr 1; rw [← Finset.mul_sum, mul_add]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_lcaPowSum_gwTreeMeasure hζ2 h1K h)
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      pow_nonneg hK_pos.le _)] at hlint_le
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hM_pos.le
    (pow_nonneg hd_pos.le _))
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg hK_pos.le hd_pos.le) _))).mp hlint_le
  have h1sub_pos : 0 < 1 - K / d := sub_pos.mpr ((div_lt_one hd_pos).mpr hKd)
  have hgeom : (∑ ℓ ∈ Finset.range (h + 1), (K / d) ^ ℓ) ≤ (1 - K / d)⁻¹ := by
    have hident : ∀ n : ℕ, (∑ ℓ ∈ Finset.range n, (K / d) ^ ℓ) * (1 - K / d) =
        1 - (K / d) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    rw [← one_div, le_div_iff₀ h1sub_pos]
    linarith [hident (h + 1), pow_nonneg (div_nonneg hK_pos.le hd_pos.le) (h + 1)]
  exact hle_real.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))

private lemma gw_flippedMajorityVote_lowerBound {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {d β : ℝ} {φ : Measure ℝ}
    [IsProbabilityMeasure φ] (hmean : offspringMean ζ = d)
    (hks : ksThreshold β φ < ENNReal.ofReal d) (h : ℕ) :
    let K : ℝ := (ksThreshold β φ).toReal
    let M : ℝ := (∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) / d ^ 2
    (1 - K / d) / M ≤ gwSpinGlassExpectedTV ζ β φ h := by
  intro K M
  have : HasFiniteOffspringMean ζ := hasFiniteOffspringMean_of_integrable_sq hζ2
  rcases ksThreshold_lt_ofReal_props φ hks with ⟨hd_gt1, hp_pos, h1K, hKd, hpK⟩
  have hd_pos : 0 < d := zero_lt_one.trans hd_gt1
  let p : ℝ := ∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ
  let c : ℝ := (1 - K / d) / M
  have hc_pos : 0 < c := div_pos (sub_pos.mpr ((div_lt_one hd_pos).mpr hKd))
    (div_pos (lt_of_lt_of_le (sq_pos_of_pos hd_pos) (by
      rw [show d = ∫ k : ℕ, (k : ℝ) ∂ζ by rw [← hmean, offspringMean_def]]
      exact sq_integral_le_integral_sq_prob ζ HasFiniteOffspringMean.integrable_natCast hζ2))
      (sq_pos_of_pos hd_pos))
  have hm_sig : Measurable (signedEdgeInfluence β) := by
    change Measurable fun x : ℝ ↦ signedEdgeInfluence β x
    simp_rw [signedEdgeInfluence_def]; fun_prop
  let stat : ∀ ω : List ℕ → ℕ, (Sym2 (ulamHarrisBallFinset ω h) → ℝ) →
      (spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h → Bool) → ℝ :=
    fun ω J ↦ flippedMajorityVote (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
  have hmeas_J : ∀ ω τ, Measurable fun J ↦ stat ω J τ := fun ω τ ↦ by
    dsimp only [stat]; simp_rw [flippedMajorityVote_def]
    exact Finset.measurable_sum Finset.univ fun u _ ↦ measurable_const.mul
      (Finset.measurable_prod _ fun e _ ↦ hm_sig.comp (measurable_pi_apply e))
  have hint_J : ∀ ω τ, Integrable (fun J ↦ (stat ω J τ) ^ 2)
      (treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) := fun ω τ ↦ by
    let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
    refine Integrable.of_bound ((hmeas_J ω τ).pow_const 2).aestronglyMeasurable
      ((ulamHarrisGenSize ω h : ℝ) ^ 2) (ae_of_all _ fun J ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (stat ω J τ)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp only [stat]; rw [flippedMajorityVote_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun u _ ↦ by
      rw [abs_mul, abs_isingSpin, one_mul, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        fun e _ ↦ (abs_signedEdgeInfluence β (J e)).le.trans (edgeInfluence_le_one β (J e))).trans
      (by rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one,
        card_spinGlassSphereFinset_ulamHarrisTreeGraph ω h]))
  let D_tree : (List ℕ → ℕ) → ℝ := fun ω ↦
    ∫ J, ((∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
        (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h true) -
      (∫ τ, stat ω J τ ∂spinGlassCondSphereLaw
        (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h false))
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
  let A_tree : (List ℕ → ℕ) → ℝ := fun ω ↦
    ∫ J, (∫ σ, (stat ω J (fun v ↦ σ v.1)) ^ 2
      ∂spinGlassGibbsMeasure (ulamHarrisTreeGraph ω h) J β)
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ
  let S_lca : (List ℕ → ℕ) → ℝ := fun ω ↦
    let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
    let Λ := spinGlassSphereFinset T r h
    ∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card
  have hD_eq : ∀ ω : List ℕ → ℕ, D_tree ω = 2 * p ^ h * (ulamHarrisGenSize ω h : ℝ) := fun ω ↦ by
    let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
    dsimp only [D_tree, stat]
    rw [flippedMajorityVote_expected_diff T (isTree_ulamHarrisTreeGraph ω h) β r h φ]
    have hv_prod : ∀ v ∈ spinGlassSphereFinset T r h,
        (∏ e ∈ treePathEdges T r v,
          ∫ J, edgeInfluence β (J e) ^ 2 ∂treeSpinGlassMeasure _ φ) = p ^ h := fun v hv ↦ by
      simp_rw [expected_edgeInfluence_sq_eq β φ, Finset.prod_const]
      have hv_len : v.1.length = h := by
        simpa [T, r, mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hv
      rw [card_treePathEdges_ulamHarrisTreeRoot ω h v, hv_len]
    rw [Finset.sum_congr rfl hv_prod, Finset.sum_const,
      card_spinGlassSphereFinset_ulamHarrisTreeGraph ω h, nsmul_eq_mul]; ring
  have hA_eq : ∀ ω : List ℕ → ℕ, A_tree ω = p ^ (2 * h) * S_lca ω := fun ω ↦ by
    let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
    dsimp only [A_tree, stat, S_lca]
    rw [flippedMajorityVote_expected_sq T (isTree_ulamHarrisTreeGraph ω h) β r h φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp_rw [expected_edgeInfluence_sq_eq β φ, Finset.prod_const]
      have hu_len : u.1.length = h := by
        simpa [T, r, mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hu
      have hv_len : v.1.length = h := by
        simpa [T, r, mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot] using hv
      let z := treeLowestCommonAncestor T r u v
      have hz_le : z.1.length ≤ h :=
        (prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ω h u v).1.length_le.trans hu_len.le
      have hc := card_treePathEdges_ulamHarrisTreeGraph_eq ω h u v
      change (treePathEdges T u v).card =
        (u.1.length - z.1.length) + (v.1.length - z.1.length) at hc
      rw [show (treePathEdges T u v).card = 2 * (h - z.1.length) by omega,
        show (treePathEdges T r (treeLowestCommonAncestor T r u v)).card = z.1.length
          from card_treePathEdges_ulamHarrisTreeRoot ω h z]
      calc p ^ (2 * (h - z.1.length)) * p ^ z.1.length
          = p ^ (2 * (h - z.1.length) + z.1.length) * (p * K) ^ z.1.length := by
              rw [hpK, one_pow, mul_one, pow_add]
        _ = p ^ (2 * h) * K ^ z.1.length := by
              rw [mul_pow, ← mul_assoc, ← pow_add,
                show (2 * (h - z.1.length) + z.1.length) + z.1.length = 2 * h by omega]
  have hS_int : Integrable S_lca (gwTreeMeasure ζ) := integrable_lcaPowSum_gwTreeMeasure hζ2 h1K h
  have hS_pos : 0 < ∫ ω, S_lca ω ∂gwTreeMeasure ζ := by
    have h1 : ∀ ω : List ℕ → ℕ, (ulamHarrisGenSize ω h : ℝ) ≤ S_lca ω := fun ω ↦ by
      dsimp only [S_lca]; let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
      let Λ := spinGlassSphereFinset T r h
      calc (ulamHarrisGenSize ω h : ℝ)
          = ∑ _u ∈ Λ, (1 : ℝ) := by
              rw [← card_spinGlassSphereFinset_ulamHarrisTreeGraph ω h, Finset.sum_const,
                nsmul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u u)).card :=
              Finset.sum_le_sum fun u _ ↦ one_le_pow₀ h1K
        _ ≤ ∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card :=
              Finset.sum_le_sum fun u hu ↦ Finset.single_le_sum
                (f := fun v ↦ K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card)
                (fun _ _ ↦ pow_nonneg (zero_le_one.trans h1K) _) hu
    have := integral_mono (integrable_ulamHarrisGenSize ζ h) hS_int h1
    rw [integral_ulamHarrisGenSize ζ h, hmean] at this; exact lt_of_lt_of_le (pow_pos hd_pos h) this
  have hA_exp_le : (∫ ω, A_tree ω ∂gwTreeMeasure ζ) ≤
      p ^ (2 * h) * (M * d ^ (2 * h) * (1 - K / d)⁻¹) := by
    rw [funext hA_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_lcaPowSum_le_gwTreeMeasure hζ2 hmean h1K hKd h) (pow_nonneg hp_pos.le _)
  have hA_pos : 0 < 4 * ∫ ω, A_tree ω ∂gwTreeMeasure ζ := by
    rw [funext hA_eq, integral_const_mul]
    exact mul_pos (by norm_num) (mul_pos (pow_pos hp_pos (2 * h)) hS_pos)
  have hratio : c ≤ (∫ ω, D_tree ω ∂gwTreeMeasure ζ) ^ 2 / (4 * ∫ ω, A_tree ω ∂gwTreeMeasure ζ) :=
    by
      rw [le_div_iff₀ hA_pos, funext hD_eq, integral_const_mul,
        integral_ulamHarrisGenSize ζ h, hmean]
      have hcancel : c * (M * (1 - K / d)⁻¹) = 1 := by
        dsimp only [c, M]
        have hM_ne : ((∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) / d ^ 2) ≠ 0 := by
          intro h0; simp [c, M, h0] at hc_pos
        field_simp [hM_ne, (sub_pos.mpr ((div_lt_one hd_pos).mpr hKd)).ne', (sub_pos.mpr hKd).ne']
        exact div_self (mul_ne_zero (sub_pos.mpr hKd).ne' fun h0 ↦ by
          simp [c, M, h0] at hc_pos)
      calc c * (4 * ∫ ω, A_tree ω ∂gwTreeMeasure ζ)
          ≤ c * (4 * (p ^ (2 * h) * (M * d ^ (2 * h) * (1 - K / d)⁻¹))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_exp_le (by norm_num)) hc_pos.le
        _ = (c * (M * (1 - K / d)⁻¹)) * (4 * p ^ (2 * h) * d ^ (2 * h)) := by ring
        _ = (2 * p ^ h * d ^ h) ^ 2 := by
            rw [hcancel, one_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm h 2]; ring
  exact hratio.trans (gw_secondMoment_sphereTV_lowerBound ζ β h φ stat hmeas_J hint_J
    (show Integrable D_tree (gwTreeMeasure ζ) by
      rw [funext hD_eq]; exact (integrable_ulamHarrisGenSize ζ h).const_mul (2 * p ^ h))
    (show Integrable A_tree (gwTreeMeasure ζ) by
      rw [funext hA_eq]; exact hS_int.const_mul (p ^ (2 * h))))

/-- **Theorem `thrm:GeneralGWtree` (Reconstruction Half, Section 13)**:
For any offspring probability distribution `ζ` on `ℕ` with bounded second moment
(`Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ`) and expectation `d = offspringMean ζ`, inverse
temperature `β : ℝ`, and coupling probability distribution `φ` on `ℝ` satisfying
`ksThreshold β φ < ENNReal.ofReal d`, the disordered spin-glass Gibbs distribution on the
Galton–Watson tree exhibits reconstruction (`GWSpinGlassReconstruction ζ β φ`). -/
theorem gw_reconstruction {ζ : Measure ℕ} [IsProbabilityMeasure ζ]
    (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {d β : ℝ} {φ : Measure ℝ}
    [IsProbabilityMeasure φ] (hmean : offspringMean ζ = d)
    (hks : ksThreshold β φ < ENNReal.ofReal d) :
    GWSpinGlassReconstruction ζ β φ := by
  have : HasFiniteOffspringMean ζ := hasFiniteOffspringMean_of_integrable_sq hζ2
  rcases ksThreshold_lt_ofReal_props φ hks with ⟨hd_gt1, _, _, hKd, _⟩
  have hd_pos : 0 < d := zero_lt_one.trans hd_gt1
  have hc_pos : 0 < (1 - (ksThreshold β φ).toReal / d) / ((∫ k : ℕ, (k : ℝ) ^ 2 ∂ζ) / d ^ 2) :=
    div_pos (sub_pos.mpr ((div_lt_one hd_pos).mpr hKd))
      (div_pos (lt_of_lt_of_le (sq_pos_of_pos hd_pos) (by
        rw [show d = ∫ k : ℕ, (k : ℝ) ∂ζ by rw [← hmean, offspringMean_def]]
        exact sq_integral_le_integral_sq_prob ζ HasFiniteOffspringMean.integrable_natCast hζ2))
      (sq_pos_of_pos hd_pos))
  rw [gwSpinGlassReconstruction_iff]
  exact lt_of_lt_of_le hc_pos (Filter.le_limsup_of_frequently_le
    ((Filter.Eventually.of_forall
      (gw_flippedMajorityVote_lowerBound hζ2 hmean hks)).frequently)
    ⟨1, Filter.eventually_map.mpr
      (Filter.Eventually.of_forall (gwSpinGlassExpectedTV_le_one ζ β φ))⟩)

/-- **Theorem `thrm:GeneralGWtree`**:
For any offspring probability distribution `ζ` on `ℕ` with bounded second moment
(`Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ`) and expectation `d = offspringMean ζ`, inverse
temperature `β : ℝ`, and coupling probability distribution `φ` on `ℝ`, the spin-glass Gibbs
distribution on the Galton–Watson tree exhibits reconstruction when
`ksThreshold β φ < ENNReal.ofReal d` and non-reconstruction when
`ENNReal.ofReal d < ksThreshold β φ`. -/
theorem generalGWTree_reconstruction_and_nonReconstruction {ζ : Measure ℕ}
    [IsProbabilityMeasure ζ] (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {d β : ℝ}
    (φ : Measure ℝ) [IsProbabilityMeasure φ] (hmean : offspringMean ζ = d) :
    (ksThreshold β φ < ENNReal.ofReal d → GWSpinGlassReconstruction ζ β φ) ∧
      (ENNReal.ofReal d < ksThreshold β φ → ¬ GWSpinGlassReconstruction ζ β φ) := by
  have : HasFiniteOffspringMean ζ := hasFiniteOffspringMean_of_integrable_sq hζ2
  exact ⟨gw_reconstruction hζ2 hmean, fun hlt ↦ (gw_nonReconstruction hmean hlt).2.2⟩

/-- **Corollary `cor:EAIsingGW`**:
For the Edwards–Anderson spin-glass model (`φ = gaussianReal 0 1`) at inverse temperature `β : ℝ`
on a Galton–Watson tree whose offspring distribution `ζ` has expectation `d = offspringMean ζ` and
bounded second moment (`Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ`), the Gibbs distribution exhibits
reconstruction when `eaThreshold β < ENNReal.ofReal d` and non-reconstruction when
`ENNReal.ofReal d < eaThreshold β`. -/
theorem eaIsingGWTree_reconstruction_and_nonReconstruction {ζ : Measure ℕ}
    [IsProbabilityMeasure ζ] (hζ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ζ) {d β : ℝ}
    (hmean : offspringMean ζ = d) :
    (eaThreshold β < ENNReal.ofReal d → GWSpinGlassReconstruction ζ β (gaussianReal 0 1)) ∧
      (ENNReal.ofReal d < eaThreshold β → ¬ GWSpinGlassReconstruction ζ β (gaussianReal 0 1)) := by
  rw [eaThreshold_def]
  exact generalGWTree_reconstruction_and_nonReconstruction hζ2 (gaussianReal 0 1) hmean

end GaltonWatsonPhaseTransition

/-! ### 3. Diluted Edwards–Anderson model on $G(n, d/n)$ (Section 2.2) -/

section DilutedEAGraph

private lemma isProbabilityMeasure_poissonMeasure_local (r : ℝ≥0) :
    IsProbabilityMeasure (poissonMeasure r) := by infer_instance

/-- Mean of the `Poisson(d)` offspring distribution (`poissonMeasure ⟨d, hd⟩`). -/
theorem poisson_offspringMean {d : ℝ} (hd : 0 ≤ d) :
    offspringMean (poissonMeasure ⟨d, hd⟩) = d := by
  rw [offspringMean_def]; exact TauCeti.Probability.integral_natCast_poissonMeasure ⟨d, hd⟩

/-- Finite second moment of the `Poisson(d)` offspring distribution (`poissonMeasure ⟨d, hd⟩`). -/
theorem poisson_integrable_sq {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure ⟨d, hd⟩) := by
  simpa [Real.rpow_two] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure ⟨d, hd⟩ (p := 2) (by norm_num)

/-- **Theorem `thrm:DcondValueEAIsingG` (Guerra & Toninelli 2004)**:
For every inverse temperature `β > 0`, the condensation threshold `eaCondThreshold β` of the
diluted Edwards–Anderson model on `G(n, d/n)` equals `eaThreshold β`. -/
theorem eaCondThreshold_eq_eaThreshold {β : ℝ} (hβ : 0 < β) :
    eaCondThreshold β = eaThreshold β :=
  guerraToninelli_diluted_spinGlass_condensation hβ

private lemma eaIsingGW_poisson {d : ℝ} (hd : 0 < d) (β : ℝ) :
    (eaThreshold β < ENNReal.ofReal d →
        GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1)) ∧
      (ENNReal.ofReal d < eaThreshold β →
        ¬ GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure (poissonMeasure ⟨d, hd.le⟩) :=
    isProbabilityMeasure_poissonMeasure_local ⟨d, hd.le⟩
  exact eaIsingGWTree_reconstruction_and_nonReconstruction
    (poisson_integrable_sq hd.le) (poisson_offspringMean hd.le)

/-- **Section 2.2 Lower Bound ($d_{\mathrm{cond}}(\beta) \le d_{\mathrm{recon}}(\beta)$)**
under `EAGraphLocalWeakConvergenceConjecture`. -/
theorem eaCondThreshold_le_eaGraphReconThreshold
    (hlwc : EAGraphLocalWeakConvergenceConjecture) {β : ℝ} (hβ : 0 < β) :
    eaCondThreshold β ≤ eaGraphReconThreshold β :=
  eaCondThreshold_le_eaGraphReconThreshold_of_poisson_nonRecon hlwc hβ
    (fun _ hd hlt ↦ (eaIsingGW_poisson hd β).2 hlt)

/-- **Section 2.2 Main Theorem ($d_{\mathrm{recon}}(\beta) = d_{\mathrm{cond}}(\beta)$)**
under `EAGraphLocalWeakConvergenceConjecture` and `EAGraphSupercriticalTransferConjecture`. -/
theorem eaGraphReconThreshold_eq_eaCondThreshold
    (hlwc : EAGraphLocalWeakConvergenceConjecture)
    (htransfer : EAGraphSupercriticalTransferConjecture) {β : ℝ} (hβ : 0 < β) :
    eaGraphReconThreshold β = eaCondThreshold β :=
  (eaCondThreshold_eq_eaGraphReconThreshold_of_poisson hlwc htransfer hβ
    (fun _ hd hlt ↦ (eaIsingGW_poisson hd β).2 hlt)
    (fun _ hd hgt ↦ (eaIsingGW_poisson hd β).1 hgt)).symm

/-- **Section 2.2 Phase Transition on $G(n, d/n)$** under
`EAGraphLocalWeakConvergenceConjecture` and `EAGraphSupercriticalTransferConjecture`. -/
theorem eaGraph_reconstruction_and_nonReconstruction
    (hlwc : EAGraphLocalWeakConvergenceConjecture)
    (htransfer : EAGraphSupercriticalTransferConjecture) {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    (eaCondThreshold β < ENNReal.ofReal d → EAGraphReconstruction d β) ∧
      (ENNReal.ofReal d < eaCondThreshold β → ¬ EAGraphReconstruction d β) := by
  refine ⟨fun hgt ↦ ?_, fun hlt hrec ↦ ?_⟩
  · exact eaGraphSupercriticalTransferConjecture_iff.mp htransfer hβ hd hgt
      ((eaIsingGW_poisson hd β).1 (eaCondThreshold_eq_eaThreshold hβ ▸ hgt))
  · have hle := eaCondThreshold_le_eaGraphReconThreshold hlwc hβ
    rw [eaGraphReconThreshold_def] at hle
    exact not_le_of_gt (lt_of_lt_of_le hlt hle) (iInf₂_le_of_le d hd (iInf_le _ hrec))

end DilutedEAGraph

end Papers.arxiv_2302_11657
