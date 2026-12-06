module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Convexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2303_05888.Defs
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Probability.Distributions.Gumbel.Max
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Classical RUM, MNL/GEV, $\phi$-Divergence Properties, and Basic DRO Surplus Properties

This module formalizes Sections 2 and 3.1–3.2 (up to Corollary 1) of *A Distributionally Robust
Random Utility Model* (`arXiv:2303.05888v1`) inside `Papers.«arxiv-2303.05888»`.

## Main declarations

* **Section 2 — Classical RUM & WDZ Theorem**: `rumSurplus_convex`,
  `choiceProbVec_mem_fullSimplex`, `continuous_choiceProbVec`, `hasGradientAt_rumSurplus`,
  `gradient_rumSurplus_eq_choiceProbVec`.
* **Section 2 — MNL & GEV models**: `mnlSurplus`, `mnlChoiceProb`,
  `rumSurplus_gumbel_eq_mnlSurplus`, `hasGradientAt_mnlSurplus`, `mnlChoiceProb_div_mnlChoiceProb`,
  `gevSurplus`, `gevChoiceProb`, `hasGradientAt_gevSurplus`, `gevSurplus_mnlGen_eq_mnlSurplus`.
* **Section 3.1 — $\phi$-Divergence Properties (Proposition 1)**: `phiDivergence_eq_fDiv_of_real`,
  `phiDivergence_nonneg`, `phiDivergence_self`, `phiDivergence_eq_zero_iff_of_real`,
  `phiDivergence_eq_zero_iff_of_isPhiDivGen`, `phiDivergence_smul_add_smul_le_add`,
  `phiDivergence_mix_left_le`, `phiDivergence_mix_right_le`.
* **Section 3.2 — Basic Properties of the DRO Surplus (Lemma 1 & Corollary 1)**:
  `droSurplus_add_smul_ones`, `droSurplus_mono`, `coord_expectation_le_droSurplus`,
  `droSurplus_convex_combo_le`, `uncertaintySet_zero_eq_singleton`, `droSurplus_zero_eq_rumSurplus`.

## Source correspondence

Compiled source `Robust_RUM_March_2023_copy.tex`
(`arXiv:2303.05888v1`):
* Sec. 2 (The Random Utility Model): Eq. (2), WDZ theorem, Eq. (3), Eq. (4),
  and GEV choice probabilities.
* Sec. 3.1: Prop. 1.
* Sec. 3.2: Lemma 1, Corollary 1 (`ρ = 0`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05888

/-! ### Section 2: Classical RUM and the Williams–Daly–Zachary Theorem -/

section ClassicalRUM

/-- Under `IsRumNominal F`, `ε ↦ surplusKernel u ε` is `F`-integrable for every `u`. -/
theorem integrable_surplusKernel_of_isRumNominal {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : Integrable (fun ε ↦ surplusKernel u ε) F := by
  have _ := hF.isProb; exact integrable_surplusKernel_of_coords F hF.integrable_coord u

/-- Translation equivariance of classical RUM social surplus: `W(u + c e) = W(u) + c`. -/
theorem rumSurplus_add_smul_ones {J : ℕ} {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (hF : IsRumNominal F) (u : EuclideanSpace ℝ (Fin (J + 1))) (c : ℝ) :
    rumSurplus F (u + c • onesVec J) = rumSurplus F u + c := by
  have _ := hF.isProb; simp only [rumSurplus_apply, surplusKernel_add_smul_ones]
  rw [integral_add (integrable_surplusKernel_of_isRumNominal hF u) (integrable_const c),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- Monotonicity of classical RUM social surplus in `u`. -/
theorem rumSurplus_mono {J : ℕ} {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (hF : IsRumNominal F) {u v : EuclideanSpace ℝ (Fin (J + 1))} (huv : ∀ j, v j ≤ u j) :
    rumSurplus F v ≤ rumSurplus F u := by
  rw [rumSurplus_apply, rumSurplus_apply]
  exact integral_mono (integrable_surplusKernel_of_isRumNominal hF v)
    (integrable_surplusKernel_of_isRumNominal hF u) (fun ε ↦ surplusKernel_mono huv)

/-- Convexity of classical RUM social surplus `W` on `ℝ^{J+1}`. -/
theorem rumSurplus_convex {J : ℕ} {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (hF : IsRumNominal F) : ConvexOn ℝ Set.univ (rumSurplus F) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hu := integrable_surplusKernel_of_isRumNominal hF u
  have hv := integrable_surplusKernel_of_isRumNominal hF v
  simp only [rumSurplus_apply, smul_eq_mul]
  exact (integral_mono (integrable_surplusKernel_of_isRumNominal hF (a • u + b • v))
    ((hu.const_mul a).add (hv.const_mul b)) (g := fun ε ↦ a * surplusKernel u ε +
      b * surplusKernel v ε) fun ε ↦ surplusKernel_convex_left u v ε ha hb hab).trans_eq
    (by rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul, integral_const_mul])

private def tieHyperplane {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1)))
    (j k : Fin (J + 1)) : Set (EuclideanSpace ℝ (Fin (J + 1))) := { ε | u j + ε j = u k + ε k }

private def eqCoordSubmodule (J : ℕ) (j k : Fin (J + 1)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (J + 1))) where
  carrier := { ε | ε j = ε k }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]

private lemma volume_tieHyperplane_eq_zero {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1)))
    {j k : Fin (J + 1)} (hjk : j ≠ k) : volume (tieHyperplane u j k) = 0 := by
  classical
  have hne_top : eqCoordSubmodule J j k ≠ ⊤ := fun htop ↦ by
    have hmem : WithLp.toLp 2 (Pi.single j (1 : ℝ)) ∈ eqCoordSubmodule J j k := by
      rw [htop]; trivial
    have hmem' : (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin (J + 1))) j =
        (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin (J + 1))) k := hmem
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm] at hmem'
    exact one_ne_zero hmem'
  let ε₀ : EuclideanSpace ℝ (Fin (J + 1)) := WithLp.toLp 2 (Pi.single j (u k - u j))
  have hpre : tieHyperplane u j k = (fun ε ↦ (-ε₀) + ε) ⁻¹'
      (eqCoordSubmodule J j k : Set (EuclideanSpace ℝ (Fin (J + 1)))) := by
    ext ε; change u j + ε j = u k + ε k ↔ ((-ε₀) + ε) j = ((-ε₀) + ε) k
    simp only [PiLp.add_apply, PiLp.neg_apply, ε₀, Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hpre, measure_preimage_add volume (-ε₀), Measure.addHaar_submodule volume _ hne_top]

private def allTiesSet {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Set (EuclideanSpace ℝ (Fin (J + 1))) :=
  ⋃ (j : Fin (J + 1)) (k : Fin (J + 1)) (_ : j ≠ k), tieHyperplane u j k

private lemma measurableSet_allTiesSet {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    MeasurableSet (allTiesSet u) :=
  MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_eq_fun (measurable_const.add (PiLp.continuous_apply 2 _ j).measurable)
      (measurable_const.add (PiLp.continuous_apply 2 _ k).measurable)

private lemma measure_allTiesSet_eq_zero {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : F (allTiesSet u) = 0 := by
  simp only [allTiesSet, measure_iUnion_null_iff]
  exact fun j k hjk ↦ hF.ac_volume (volume_tieHyperplane_eq_zero u hjk)

private lemma isOpen_strictChoiceEvent {J : ℕ}
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) : IsOpen (strictChoiceEvent u j) := by
  classical
  rw [show strictChoiceEvent u j = ⋂ k ∈ (Finset.univ.erase j : Finset (Fin (J + 1))),
      { ε | u k + ε k < u j + ε j } from by
    ext ε; simp [mem_strictChoiceEvent_iff, Finset.mem_erase]]
  exact isOpen_biInter_finset fun k _ ↦ isOpen_lt
    (continuous_const.add (PiLp.continuous_apply 2 _ k))
    (continuous_const.add (PiLp.continuous_apply 2 _ j))

private lemma strictChoiceEvent_pairwiseDisjoint {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    ((Finset.univ : Finset (Fin (J + 1))) : Set (Fin (J + 1))).PairwiseDisjoint
      (strictChoiceEvent u) :=
  fun j _ k _ hjk ↦ Set.disjoint_left.mpr fun ε hj hk ↦ by
    rw [mem_strictChoiceEvent_iff] at hj hk; linarith [hj k hjk.symm, hk j hjk]

private lemma compl_allTiesSet_subset_iUnion_strictChoiceEvent {J : ℕ}
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    (allTiesSet u)ᶜ ⊆ ⋃ j : Fin (J + 1), strictChoiceEvent u j := fun ε hε ↦ by
  obtain ⟨j, hj⟩ := exists_eq_surplusKernel u ε
  refine Set.mem_iUnion.mpr ⟨j, mem_strictChoiceEvent_iff.mpr fun k hkj ↦ ?_⟩
  exact lt_of_le_of_ne (hj ▸ le_surplusKernel u ε k) fun heq ↦
    hε (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hkj, heq⟩⟩⟩)

/-- Under `IsRumNominal F`, `choiceEvent u j` and `strictChoiceEvent u j` have equal `F`-measure. -/
theorem measure_choiceEvent_eq_strictChoiceEvent {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    F (choiceEvent u j) = F (strictChoiceEvent u j) := by
  refine le_antisymm ?_ (measure_mono (strictChoiceEvent_subset_choiceEvent u j))
  calc F (choiceEvent u j)
      ≤ F (strictChoiceEvent u j ∪ allTiesSet u) := measure_mono fun ε hε ↦ by
        if htie : ε ∈ allTiesSet u then exact Or.inr htie else
          refine Or.inl (mem_strictChoiceEvent_iff.mpr fun k hkj ↦ ?_)
          rw [mem_choiceEvent_iff] at hε
          exact lt_of_le_of_ne (hε ▸ le_surplusKernel u ε k) fun heq ↦
            htie (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hkj, heq⟩⟩⟩)
    _ ≤ F (strictChoiceEvent u j) + F (allTiesSet u) := measure_union_le _ _
    _ = F (strictChoiceEvent u j) := by rw [measure_allTiesSet_eq_zero hF u, add_zero]

/-- Choice probability `p_j(u)` equals `F.real (strictChoiceEvent u j)` under `IsRumNominal F`. -/
theorem choiceProb_eq_real_strictChoiceEvent {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    choiceProb F u j = F.real (strictChoiceEvent u j) := by
  simp only [choiceProb_apply, Measure.real, measure_choiceEvent_eq_strictChoiceEvent hF u j]

/-- Under `IsRumNominal F`, the choice probabilities sum to `1`. -/
theorem sum_choiceProb_eq_one {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : ∑ j : Fin (J + 1), choiceProb F u j = 1 := by
  have _ := hF.isProb; simp_rw [choiceProb_eq_real_strictChoiceEvent hF u, Measure.real]
  rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top F _),
    ← measure_biUnion_finset (strictChoiceEvent_pairwiseDisjoint u)
      (fun j _ ↦ (isOpen_strictChoiceEvent u j).measurableSet)]
  have huniv : F (⋃ j ∈ (Finset.univ : Finset (Fin (J + 1))), strictChoiceEvent u j) = 1 := by
    apply le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp))
    have h1 : F ((allTiesSet u)ᶜ) = 1 := by
      rw [prob_compl_eq_one_sub (measurableSet_allTiesSet u), measure_allTiesSet_eq_zero hF u]; simp
    rw [← h1]; refine measure_mono fun ε hε ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (compl_allTiesSet_subset_iUnion_strictChoiceEvent u hε)
    exact Set.mem_biUnion (Finset.mem_univ j) hj
  rw [huniv, ENNReal.toReal_one]

/-- Under `IsRumNominal F`, `choiceProbVec F u` lies in the probability simplex `fullSimplex J`. -/
theorem choiceProbVec_mem_fullSimplex {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : choiceProbVec F u ∈ fullSimplex J := by
  rw [mem_fullSimplex_iff]
  exact ⟨fun j ↦ by rw [choiceProbVec_apply, choiceProb_apply]; exact measureReal_nonneg,
    by simp_rw [choiceProbVec_apply]; exact sum_choiceProb_eq_one hF u⟩

/-- Continuity of `u ↦ choiceProb F u j` under `IsRumNominal F`. -/
theorem continuous_choiceProb {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (j : Fin (J + 1)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin (J + 1)) ↦ choiceProb F u j) := by
  classical
  have _ := hF.isProb; rw [continuous_iff_seqContinuous]; intro useq u₀ hu
  simp_rw [show ∀ u, choiceProb F u j =
      ∫ ε, (strictChoiceEvent u j).indicator (fun _ ↦ (1 : ℝ)) ε ∂F from fun u ↦ by
    rw [choiceProb_eq_real_strictChoiceEvent hF u j,
      integral_indicator_const (1 : ℝ) (isOpen_strictChoiceEvent u j).measurableSet]; simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.indicator
      (isOpen_strictChoiceEvent (useq n) j).measurableSet).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun ε ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)) ?_
  have hnull : ∀ᵐ ε ∂F, ε ∉ allTiesSet u₀ := by
    rw [ae_iff]; convert measure_allTiesSet_eq_zero hF u₀ using 2; ext ε; simp
  filter_upwards [hnull] with ε hε
  by_cases hmem : ε ∈ strictChoiceEvent u₀ j
  · have hopen : IsOpen { u : EuclideanSpace ℝ (Fin (J + 1)) | ε ∈ strictChoiceEvent u j } := by
      rw [show { u : EuclideanSpace ℝ (Fin (J + 1)) | ε ∈ strictChoiceEvent u j } =
          ⋂ k ∈ (Finset.univ.erase j : Finset (Fin (J + 1))), { u | u k + ε k < u j + ε j } from by
        ext u; simp [mem_strictChoiceEvent_iff, Finset.mem_erase]]
      exact isOpen_biInter_finset fun k _ ↦ isOpen_lt
        ((PiLp.continuous_apply 2 _ k).add continuous_const)
        ((PiLp.continuous_apply 2 _ j).add continuous_const)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually (hopen.mem_nhds hmem)] with n hn
    simp [Set.indicator_of_mem hn, Set.indicator_of_mem hmem]
  · rw [mem_strictChoiceEvent_iff] at hmem; push Not at hmem; obtain ⟨k, hkj, hnotlt⟩ := hmem
    have hlt0 : u₀ j + ε j < u₀ k + ε k := lt_of_le_of_ne hnotlt fun heq ↦
      hε (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkj.symm, heq⟩⟩⟩)
    have hopen : IsOpen { u : EuclideanSpace ℝ (Fin (J + 1)) | u j + ε j < u k + ε k } :=
      isOpen_lt ((PiLp.continuous_apply 2 _ j).add continuous_const)
        ((PiLp.continuous_apply 2 _ k).add continuous_const)
    have hev : ∀ᶠ n in atTop, ε ∉ strictChoiceEvent (useq n) j := by
      filter_upwards [hu.eventually (hopen.mem_nhds hlt0)] with n hn hmemn
      exact not_lt.mpr hn.le ((mem_strictChoiceEvent_iff.mp hmemn) k hkj)
    refine tendsto_const_nhds.congr' ?_; filter_upwards [hev] with n hn
    have hnot0 : ε ∉ strictChoiceEvent u₀ j := fun h0 ↦
      not_lt.mpr hlt0.le ((mem_strictChoiceEvent_iff.mp h0) k hkj)
    simp [Set.indicator_of_notMem hn, Set.indicator_of_notMem hnot0]

/-- Continuity of the choice probability vector map `u ↦ choiceProbVec F u`. -/
theorem continuous_choiceProbVec {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) :
    Continuous (choiceProbVec F) := by
  rw [show choiceProbVec F = fun u ↦ (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm
      (choiceProb F u) from funext fun u ↦ choiceProbVec_def F u]
  exact (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun j ↦ continuous_choiceProb hF j)

/-- `choiceProbVec F u` is a subgradient of `rumSurplus F` at `u`. -/
theorem choiceProbVec_mem_subdifferential_rumSurplus {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    choiceProbVec F u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (J + 1))))
        (fun z ↦ (rumSurplus F z : EReal)) u := by
  have _ := hF.isProb; rw [TauCeti.mem_subdifferential_coe_iff]; intro u'
  rw [show innerₗ (EuclideanSpace ℝ (Fin (J + 1))) (u' - u) (choiceProbVec F u) =
      ∑ j : Fin (J + 1), (u' j - u j) * choiceProb F u j from by
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, choiceProbVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  simp_rw [show ∀ j : Fin (J + 1), (u' j - u j) * choiceProb F u j =
      ∫ ε, (strictChoiceEvent u j).indicator (fun _ ↦ u' j - u j) ε ∂F from fun j ↦ by
    rw [choiceProb_eq_real_strictChoiceEvent hF u j,
      integral_indicator_const _ (isOpen_strictChoiceEvent u j).measurableSet,
      smul_eq_mul, mul_comm]]
  have hint_ind : ∀ j : Fin (J + 1),
      Integrable (fun ε ↦ (strictChoiceEvent u j).indicator (fun _ ↦ u' j - u j) ε) F :=
    fun j ↦ (integrable_const (u' j - u j)).indicator (isOpen_strictChoiceEvent u j).measurableSet
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_ind j), rumSurplus_apply, rumSurplus_apply,
    ← integral_add (integrable_surplusKernel_of_isRumNominal hF u)
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_ind j)]
  refine integral_mono_ae
    ((integrable_surplusKernel_of_isRumNominal hF u).add
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_ind j))
    (integrable_surplusKernel_of_isRumNominal hF u') ?_
  have hnull : ∀ᵐ ε ∂F, ε ∉ allTiesSet u := by
    rw [ae_iff]; convert measure_allTiesSet_eq_zero hF u using 2; ext ε; simp
  filter_upwards [hnull] with ε hε
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (compl_allTiesSet_subset_iUnion_strictChoiceEvent u hε)
  have hsum_eq : ∑ k : Fin (J + 1),
      (strictChoiceEvent u k).indicator (fun _ ↦ u' k - u k) ε = u' j - u j := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ Set.indicator_of_notMem (fun hk ↦
        Set.disjoint_left.mp (strictChoiceEvent_pairwiseDisjoint u (Finset.mem_coe.mpr
          (Finset.mem_univ j)) (Finset.mem_coe.mpr (Finset.mem_univ k)) hkj.symm) hj hk) _)
      (fun hnotmem ↦ False.elim (hnotmem (Finset.mem_univ j)))]
    exact Set.indicator_of_mem hj _
  change surplusKernel u ε + ∑ k : Fin (J + 1),
    (strictChoiceEvent u k).indicator (fun _ ↦ u' k - u k) ε ≤ surplusKernel u' ε
  rw [hsum_eq, (mem_choiceEvent_iff.mp (strictChoiceEvent_subset_choiceEvent u j hj)).symm]
  exact (show u j + ε j + (u' j - u j) = u' j + ε j by ring).trans_le (le_surplusKernel u' ε j)

/-- **Williams–Daly–Zachary (WDZ) Theorem**: under `IsRumNominal F`, the classical RUM social
surplus `rumSurplus F` is differentiable everywhere with gradient `choiceProbVec F u`. -/
theorem hasGradientAt_rumSurplus {J : ℕ} {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (hF : IsRumNominal F) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    HasGradientAt (rumSurplus F) (choiceProbVec F u) u := by
  have hgrad := TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient
    (f := fun z ↦ (rumSurplus F z : EReal)) (x := u) (continuous_choiceProbVec hF).continuousAt
    (Filter.Eventually.of_forall (choiceProbVec_mem_subdifferential_rumSurplus hF))
  rwa [show (fun z ↦ ((rumSurplus F z : EReal)).toReal) = rumSurplus F from
    funext fun z ↦ EReal.toReal_coe (rumSurplus F z)] at hgrad

/-- Under `IsRumNominal F`, `gradient (rumSurplus F) u = choiceProbVec F u`. -/
theorem gradient_rumSurplus_eq_choiceProbVec {J : ℕ} {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (hF : IsRumNominal F) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    gradient (rumSurplus F) u = choiceProbVec F u := (hasGradientAt_rumSurplus hF u).gradient

end ClassicalRUM
/-! ### Section 2 (continued): Multinomial Logit (MNL) and GEV Models -/
section MNLandGEV

/-- Closed-form multinomial logit (MNL) social surplus (Sec. 2, Eq. (3)):
`W(u) = η log(∑_j exp(u_j / η)) + η γ`. -/
def mnlSurplus {J : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) : ℝ :=
  η * Real.log (∑ j : Fin (J + 1), Real.exp (u j / η)) + η * Real.eulerMascheroniConstant
theorem mnlSurplus_def {J : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    mnlSurplus η u = η * Real.log (∑ j : Fin (J + 1), Real.exp (u j / η)) +
      η * Real.eulerMascheroniConstant := by rfl

/-- Closed-form multinomial logit (MNL) choice probability (Sec. 2, Eq. (4)):
`p_j(u) = exp(u_j / η) / ∑_l exp(u_l / η)`. -/
def mnlChoiceProb {J : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) : ℝ :=
  Real.exp (u j / η) / ∑ l : Fin (J + 1), Real.exp (u l / η)
theorem mnlChoiceProb_def {J : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    mnlChoiceProb η u j = Real.exp (u j / η) / ∑ l : Fin (J + 1), Real.exp (u l / η) := by rfl

private lemma continuous_sup_add_pi {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Continuous (fun x : Fin (J + 1) → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + x j) := by
  rw [show (fun x : Fin (J + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + x j) =
      Finset.univ.sup' Finset.univ_nonempty (fun j (x : Fin (J + 1) → ℝ) ↦ u j + x j) from by
    funext x; simp]
  exact Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦
    continuous_const.add (continuous_apply j)

private lemma map_sup_add_pi_gumbelMeasure {J : ℕ} {η : ℝ} (hη : 0 < η)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    ((Measure.pi fun _ : Fin (J + 1) ↦ TauCeti.Probability.gumbelMeasure 0 η).map
        (fun x : Fin (J + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + x j)) =
      TauCeti.Probability.gumbelMeasure
        (η * Real.log (∑ j : Fin (J + 1), Real.exp (u j / η))) η := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hη 0
  let P := Measure.pi fun _ : Fin (J + 1) ↦ TauCeti.Probability.gumbelMeasure 0 η
  let g := fun x : Fin (J + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + x j
  have hg_cont : Continuous g := continuous_sup_add_pi u
  let _ : IsProbabilityMeasure (P.map g) := ⟨by
    rw [Measure.map_apply hg_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let c : ℝ := η * Real.log (∑ j : Fin (J + 1), Real.exp (u j / η))
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hη c
  have hS_pos : 0 < ∑ j : Fin (J + 1), Real.exp (u j / η) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine Measure.ext_of_Iic (P.map g) (TauCeti.Probability.gumbelMeasure c η) fun x ↦ ?_
  rw [Measure.map_apply hg_cont.measurable measurableSet_Iic, TauCeti.Probability.gumbelMeasure_Iic
      hη c x,
    show g ⁻¹' Set.Iic x = Set.univ.pi fun j : Fin (J + 1) ↦ Set.Iic (x - u j) from by
      ext y; simp only [g, Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Finset.mem_univ,
        forall_true_left, Set.mem_pi]
      exact ⟨fun h j _ ↦ by linarith [h j], fun h j ↦ by linarith [h j (Set.mem_univ j)]⟩,
    Measure.pi_pi]
  simp_rw [TauCeti.Probability.gumbelMeasure_Iic hη 0 (x - u _), sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]; congr 2
  simp_rw [show ∀ j : Fin (J + 1),
      -Real.exp (-((x - u j) / η)) = -Real.exp (-x / η) * Real.exp (u j / η) from fun j ↦ by
    rw [neg_mul, ← Real.exp_add]; congr 2; ring, ← Finset.mul_sum]
  have hexp_c : Real.exp (c / η) = ∑ j : Fin (J + 1), Real.exp (u j / η) := by
    dsimp [c]; rw [mul_div_cancel_left₀ _ hη.ne', Real.exp_log hS_pos]
  rw [show Real.exp (-((x - c) / η)) =
      Real.exp (-x / η) * ∑ j : Fin (J + 1), Real.exp (u j / η) from by
    rw [← hexp_c, ← Real.exp_add]; congr 1; ring, neg_mul]

/-- When `ε` has i.i.d. `Gumbel(0, η)` entries (`η > 0`), `rumSurplus F u = mnlSurplus η u`
(Sec. 2, Eq. (3)). -/
theorem rumSurplus_gumbel_eq_mnlSurplus {J : ℕ} {η : ℝ} (hη : 0 < η)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    rumSurplus ((Measure.pi fun _ : Fin (J + 1) ↦ TauCeti.Probability.gumbelMeasure 0 η).map
      (WithLp.toLp 2)) u = mnlSurplus η u := by
  let P := Measure.pi fun _ : Fin (J + 1) ↦ TauCeti.Probability.gumbelMeasure 0 η
  let g := fun x : Fin (J + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + x j
  have htoLp_cont : Continuous (@WithLp.toLp 2 (Fin (J + 1) → ℝ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm.continuous
  rw [rumSurplus_apply,
    integral_map htoLp_cont.aemeasurable (continuous_surplusKernel_right u).aestronglyMeasurable,
    show (fun x : Fin (J + 1) → ℝ ↦ surplusKernel u (WithLp.toLp 2 x)) = fun x ↦ g x from
      funext fun x ↦ surplusKernel_def u (WithLp.toLp 2 x)]
  have hmap_int : ∫ x, g x ∂P = ∫ y, y ∂(P.map g) :=
    (integral_map (continuous_sup_add_pi u).aemeasurable aestronglyMeasurable_id).symm
  rw [hmap_int, map_sup_add_pi_gumbelMeasure hη u,
    TauCeti.Probability.integral_id_gumbelMeasure hη _, mnlSurplus_def]

/-- Gradient of the MNL surplus function (Sec. 2, Eq. (4)):
`∇ W_MNL(u) = (exp(u_j / η) / ∑_l exp(u_l / η))_j`. -/
theorem hasGradientAt_mnlSurplus {J : ℕ} {η : ℝ} (hη : 0 < η)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    HasGradientAt (mnlSurplus η) (WithLp.toLp 2 (mnlChoiceProb η u)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let S := fun x : EuclideanSpace ℝ (Fin (J + 1)) ↦ ∑ j : Fin (J + 1), Real.exp (x j / η)
  have hS_pos : 0 < S u := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let Lproj : Fin (J + 1) → (EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin (J + 1) ↦ ℝ) j
  have hterm : ∀ j : Fin (J + 1), HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (J + 1)) ↦
      Real.exp (x j / η)) ((Real.exp (u j / η) * η⁻¹) • Lproj j) u := fun j ↦ by
    simpa [div_eq_inv_mul, mul_smul] using
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin (J + 1) ↦ ℝ) 2 u j).const_mul η⁻¹).exp
  have hS_deriv : HasFDerivAt S
      (∑ j : Fin (J + 1), (Real.exp (u j / η) * η⁻¹) • Lproj j) u := by
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin (J + 1)))) fun j _ ↦ hterm j
    rwa [show (∑ j ∈ (Finset.univ : Finset (Fin (J + 1))),
        fun x : EuclideanSpace ℝ (Fin (J + 1)) ↦ Real.exp (x j / η)) = S from by
      funext x; simp [S]] at hsum
  have hlog : HasFDerivAt (mnlSurplus η)
      (η • ((S u)⁻¹ • ∑ j : Fin (J + 1), (Real.exp (u j / η) * η⁻¹) • Lproj j)) u := by
    have h1 := ((hS_deriv.log hS_pos.ne').const_mul η).add_const (η * Real.eulerMascheroniConstant)
    rwa [show (fun x ↦ η * Real.log (S x) + η * Real.eulerMascheroniConstant) = mnlSurplus η from
      funext fun x ↦ (mnlSurplus_def η x).symm] at h1
  refine hlog.congr_fderiv ?_; ext h; rw [toDual_apply_apply, PiLp.inner_apply]
  simp only [Lproj, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    PiLp.proj_apply, RCLike.inner_apply, conj_trivial, mnlChoiceProb_def, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]; field_simp [hη.ne', hS_pos.ne']

/-- Independence of Irrelevant Alternatives (IIA) ratio property for MNL choice probabilities. -/
theorem mnlChoiceProb_div_mnlChoiceProb {J : ℕ} (η : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j k : Fin (J + 1)) :
    mnlChoiceProb η u j / mnlChoiceProb η u k = Real.exp ((u j - u k) / η) := by
  have hS_ne := (Finset.sum_pos (fun l _ ↦ Real.exp_pos (u l / η)) Finset.univ_nonempty).ne'
  simp only [mnlChoiceProb_def]; rw [div_div_div_cancel_right₀ hS_ne, ← Real.exp_sub, sub_div]

/-- Generalized Extreme Value (GEV) surplus `W(u) = η log G(e^u) + η γ` (Sec. 2). -/
def gevSurplus {J : ℕ} (G : (Fin (J + 1) → ℝ) → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : ℝ :=
  η * Real.log (G (fun j ↦ Real.exp (u j))) + η * Real.eulerMascheroniConstant
theorem gevSurplus_def {J : ℕ} (G : (Fin (J + 1) → ℝ) → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    gevSurplus G η u =
      η * Real.log (G (fun j ↦ Real.exp (u j))) + η * Real.eulerMascheroniConstant := by rfl

/-- GEV choice probability formula (Sec. 2):
`p_j(u) = η (∂G(e^u)/∂x_j) · e^{u_j} / G(e^u)`. -/
def gevChoiceProb {J : ℕ} (G : (Fin (J + 1) → ℝ) → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) : ℝ :=
  η * fderiv ℝ G (fun l ↦ Real.exp (u l)) (Pi.single j 1) *
    Real.exp (u j) / G (fun l ↦ Real.exp (u l))
theorem gevChoiceProb_def {J : ℕ} (G : (Fin (J + 1) → ℝ) → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    gevChoiceProb G η u j = η * fderiv ℝ G (fun l ↦ Real.exp (u l)) (Pi.single j 1) *
      Real.exp (u j) / G (fun l ↦ Real.exp (u l)) := by rfl

/-- Gradient identity for GEV social surplus (Sec. 2). -/
theorem hasGradientAt_gevSurplus {J : ℕ} {G : (Fin (J + 1) → ℝ) → ℝ} (η : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hG_diff : DifferentiableAt ℝ G (fun l ↦ Real.exp (u l)))
    (hG_ne : G (fun l ↦ Real.exp (u l)) ≠ 0) :
    HasGradientAt (gevSurplus G η) (WithLp.toLp 2 (gevChoiceProb G η u)) u := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  let e : EuclideanSpace ℝ (Fin (J + 1)) → (Fin (J + 1) → ℝ) := fun x l ↦ Real.exp (x l)
  let Lproj : Fin (J + 1) → (EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] ℝ) :=
    fun l ↦ PiLp.proj 2 (fun _ : Fin (J + 1) ↦ ℝ) l
  let De : EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] (Fin (J + 1) → ℝ) :=
    ContinuousLinearMap.pi fun l : Fin (J + 1) ↦ Real.exp (u l) • Lproj l
  have he_deriv : HasFDerivAt e De u := hasFDerivAt_pi.mpr fun l ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin (J + 1) ↦ ℝ) 2 u l).exp
  have hfull := (((hG_diff.hasFDerivAt.comp u he_deriv).log hG_ne).const_mul η).add_const
    (η * Real.eulerMascheroniConstant)
  rw [show (fun x ↦ η * Real.log ((G ∘ e) x) + η * Real.eulerMascheroniConstant) =
      gevSurplus G η from funext fun x ↦ (gevSurplus_def G η x).symm] at hfull
  refine hfull.congr_fderiv ?_; ext h
  have hDe_eq : De h = ∑ j : Fin (J + 1), (Real.exp (u j) * h j) • Pi.single j 1 := by
    ext j; simp [De, Lproj, Pi.single_apply]
  rw [toDual_apply_apply, PiLp.inner_apply]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply, Function.comp_apply,
    RCLike.inner_apply, conj_trivial, gevChoiceProb_def, smul_eq_mul]
  rw [hDe_eq, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]
  change η * ((G (e u))⁻¹ * ((Real.exp (u j) * h j) * fderiv ℝ G (e u) (Pi.single j 1))) =
    h j * (η * fderiv ℝ G (e u) (Pi.single j 1) * Real.exp (u j) / G (e u))
  field_simp [hG_ne]

/-- The MNL surplus arises from `gevSurplus` via `G(x) = ∑_j x_j^{1/η}`. -/
theorem gevSurplus_mnlGen_eq_mnlSurplus {J : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    gevSurplus (fun x : Fin (J + 1) → ℝ ↦ ∑ j : Fin (J + 1), x j ^ (1 / η)) η u =
      mnlSurplus η u := by
  simp only [gevSurplus_def, mnlSurplus_def]; congr 3
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_mul, mul_one_div]

end MNLandGEV

/-! ### Section 3.1: Properties of $\phi$-Divergences (Proposition 1) -/

section PhiDivProperties

/-- Bridge between `phiDivergence` and `InformationTheory.fDiv` (Sec. 3.1, Def. 1). -/
theorem phiDivergence_eq_fDiv_of_real {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (G F : Measure α) [IsProbabilityMeasure G] [IsProbabilityMeasure F] :
    phiDivergence (fun t ↦ if 0 ≤ t then (f t : EReal) else ⊤) G F =
      InformationTheory.fDiv f G F := by
  by_cases hGF : G ≪ F
  · rw [phiDivergence_of_ac _ hGF,
      InformationTheory.fDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hGF]
    exact lintegral_congr fun x ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ENNReal.toReal_nonneg)), erealToENNReal_coe]
  · rw [phiDivergence_of_not_ac _ hGF, InformationTheory.fDiv_of_not_ac f hGF]

/-- Proposition 1 (nonnegativity, Sec. 3.1): `0 ≤ D_φ(G ‖ F)`. -/
theorem phiDivergence_nonneg {α : Type*} [MeasurableSpace α] (φ : ℝ → EReal) (G F : Measure α) :
    0 ≤ phiDivergence φ G F := bot_le

/-- Proposition 1 (vanishing on the diagonal, Sec. 3.1): `D_φ(F ‖ F) = 0`. -/
theorem phiDivergence_self {α : Type*} [MeasurableSpace α] {φ : ℝ → EReal} (h1 : φ 1 = 0)
    (F : Measure α) [SigmaFinite F] : phiDivergence φ F F = 0 := by
  rw [phiDivergence_of_ac φ Measure.AbsolutelyContinuous.rfl]
  refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
  filter_upwards [F.rnDeriv_self] with x hx using by simp [hx, h1]

/-- Proposition 1 (strict zero characterization for real-represented generators, Sec. 3.1):
under `HasStrictSupportingLineAtOne f`, `D_φ(G ‖ F) = 0 ↔ G = F`. -/
theorem phiDivergence_eq_zero_iff_of_real {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hstrict : InformationTheory.HasStrictSupportingLineAtOne f)
    (G F : Measure α) [IsProbabilityMeasure G] [IsProbabilityMeasure F] :
    phiDivergence (fun t ↦ if 0 ≤ t then (f t : EReal) else ⊤) G F = 0 ↔ G = F := by
  rw [phiDivergence_eq_fDiv_of_real hf hf1 hnonneg hcont0 G F,
    InformationTheory.fDiv_eq_zero_iff hf hf1 hstrict G F]

/-- Proposition 1 (strict zero characterization for general `IsPhiDivGen φ`, Sec. 3.1):
when `t ↦ (φ t).toReal` admits a strict supporting line at `1`, `D_φ(G ‖ F) = 0 ↔ G = F`. -/
theorem phiDivergence_eq_zero_iff_of_isPhiDivGen {α : Type*} [MeasurableSpace α]
    {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    (hstrict : InformationTheory.HasStrictSupportingLineAtOne (fun t ↦ (φ t).toReal))
    (G F : Measure α) [IsProbabilityMeasure G] [IsProbabilityMeasure F] :
    phiDivergence φ G F = 0 ↔ G = F := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ phiDivergence_self hφ.map_one F⟩
  have hGF : G ≪ F := by
    by_contra hnac; rw [phiDivergence_of_not_ac φ hnac] at h0; exact ENNReal.top_ne_zero h0
  have hm : Measurable (fun x ↦ erealToENNReal (φ (G.rnDeriv F x).toReal)) :=
    measurable_erealToENNReal.comp
      (hφ.closed_lsc.measurable.comp (G.measurable_rnDeriv F).ennreal_toReal)
  rw [phiDivergence_of_ac φ hGF, lintegral_eq_zero_iff hm] at h0; obtain ⟨a, ha⟩ := hstrict
  have ha_zero_lt : a * ((0 : ℝ) - 1) < (φ 0).toReal := by
    have h0_bot : φ 0 ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg 0))
    have h0_mem : ((0 : ℝ), (φ 0).toReal) ∈ { p : ℝ × ℝ | φ p.1 ≤ p.2 } := by
      simp [EReal.coe_toReal hφ.finite_at_zero h0_bot]
    have h1_mem : ((1 : ℝ), (0 : ℝ)) ∈ { p : ℝ × ℝ | φ p.1 ≤ p.2 } := by simp [hφ.map_one]
    have hmid := hφ.convex_epigraph h0_mem h1_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero,
      zero_add, add_zero] at hmid
    have hmid_bot : φ (1 / 2) ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg (1 / 2)))
    have hmid_real : (φ (1 / 2)).toReal ≤ 1 / 2 * (φ 0).toReal :=
      (EReal.toReal_le_toReal hmid hmid_bot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
    linarith [ha (1 / 2) (by norm_num) (by norm_num)]
  have hreal_zero_ae : ∀ᵐ x ∂F, (φ (G.rnDeriv F x).toReal).toReal = 0 := by
    filter_upwards [h0] with x hx; simp only [Pi.zero_apply] at hx
    have htop : φ (G.rnDeriv F x).toReal ≠ ⊤ := fun ht ↦
      ENNReal.top_ne_zero (by rwa [ht, erealToENNReal_top] at hx)
    rw [erealToENNReal_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (htop h)),
      ENNReal.ofReal_eq_zero] at hx
    exact le_antisymm hx (EReal.toReal_nonneg (hφ.nonneg _))
  have hae_nonpos : ∀ᵐ x ∂F, a * ((G.rnDeriv F x).toReal - 1) ≤ 0 := by
    filter_upwards [hreal_zero_ae] with x hreal0
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := G.rnDeriv F x)) with hr0 | hr_pos
    · rw [← hr0] at hreal0 ⊢; linarith [ha_zero_lt]
    · rcases eq_or_ne (G.rnDeriv F x).toReal 1 with hr1 | hrne1
      · simp [hr1]
      · linarith [ha _ hr_pos hrne1]
  have hint_rn : Integrable (fun x ↦ (G.rnDeriv F x).toReal) F := Measure.integrable_toReal_rnDeriv
  have hint_lin : ∫ x, a * ((G.rnDeriv F x).toReal - 1) ∂F = 0 := by
    rw [integral_const_mul, integral_sub hint_rn (integrable_const (1 : ℝ)),
      Measure.integral_toReal_rnDeriv hGF, integral_const]; simp
  have hae_eq_zero : ∀ᵐ x ∂F, a * ((G.rnDeriv F x).toReal - 1) = 0 := by
    have hnonneg_ae : ∀ᵐ x ∂F, 0 ≤ -(a * ((G.rnDeriv F x).toReal - 1)) := by
      filter_upwards [hae_nonpos] with x hx using neg_nonneg.mpr hx
    have hiff := integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
      ((hint_rn.sub (integrable_const (1 : ℝ))).const_mul a).neg
    filter_upwards [hiff.mp (by rw [integral_neg, hint_lin, neg_zero])] with x hx using
      by simpa using hx
  have hrn_eq_one : G.rnDeriv F =ᵐ[F] 1 := by
    filter_upwards [hreal_zero_ae, hae_eq_zero] with x hreal0 hlin
    refine (ENNReal.toReal_eq_one_iff (G.rnDeriv F x)).1 ?_; by_contra hrne1
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := G.rnDeriv F x)) with hr0 | hr_pos
    · rw [← hr0] at hreal0 hlin; linarith [ha_zero_lt]
    · linarith [ha _ hr_pos hrne1]
  exact (Measure.withDensity_rnDeriv_eq G F hGF).symm.trans
    ((withDensity_congr_ae hrn_eq_one).trans withDensity_one)

private lemma ac_left_of_nnreal_smul_add {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} {a b : ℝ≥0} (ha : a ≠ 0) :
    ν₁ ≪ a • ν₁ + b • ν₂ :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).trans
    (Measure.absolutelyContinuous_of_le fun _ ↦ by
      rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)

private lemma ac_right_of_nnreal_smul_add {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} {a b : ℝ≥0} (hb : b ≠ 0) :
    ν₂ ≪ a • ν₁ + b • ν₂ :=
  add_comm (a • ν₁) (b • ν₂) ▸ ac_left_of_nnreal_smul_add hb

private lemma rnDeriv_smul_add_toReal_ae {α : Type*} [MeasurableSpace α]
    (ν₁ ν₂ : Measure α) [SigmaFinite ν₁] [SigmaFinite ν₂] (a b : ℝ≥0) :
    let ρ := a • ν₁ + b • ν₂
    ∀ᵐ x ∂ρ, (a : ℝ) * (ν₁.rnDeriv ρ x).toReal + b * (ν₂.rnDeriv ρ x).toReal = 1 := by
  intro ρ
  filter_upwards [Measure.rnDeriv_add' (a • ν₁) (b • ν₂) ρ,
    Measure.rnDeriv_smul_left' ν₁ ρ a, Measure.rnDeriv_smul_left' ν₂ ρ b, ρ.rnDeriv_self,
    Measure.rnDeriv_lt_top ν₁ ρ, Measure.rnDeriv_lt_top ν₂ ρ] with
    x hadd hν₁ hν₂ hself h1lt h2lt
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hν₁ hν₂
  simp only [Measure.coe_nnreal_smul] at hadd hν₁ hν₂
  have h1 : (a : ℝ≥0∞) * ν₁.rnDeriv ρ x + (b : ℝ≥0∞) * ν₂.rnDeriv ρ x = 1 := by
    rw [← hν₁, ← hν₂, ← hadd]; simpa only [ρ, Measure.coe_nnreal_smul] using hself
  have h1' := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h1lt.ne)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top h2lt.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_one] at h1'

private lemma erealToENNReal_phi_convex_combo {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    {w₁ w₂ r₁ r₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    erealToENNReal (φ (w₁ * r₁ + w₂ * r₂)) ≤
      ENNReal.ofReal w₁ * erealToENNReal (φ r₁) +
        ENNReal.ofReal w₂ * erealToENNReal (φ r₂) := by
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
  · have hw₂_eq : w₂ = 1 := by linarith
    subst hw₂_eq
    simp
  rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
  · have hw₁_eq : w₁ = 1 := by linarith
    subst hw₁_eq
    simp
  rcases eq_or_ne (φ r₁) ⊤ with hr₁_top | hr₁_ne
  · rw [hr₁_top, erealToENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw₁_pos).ne',
      top_add]
    exact le_top
  rcases eq_or_ne (φ r₂) ⊤ with hr₂_top | hr₂_ne
  · rw [hr₂_top, erealToENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw₂_pos).ne',
      add_top]
    exact le_top
  have hr₁_bot : φ r₁ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg r₁))
  have hr₂_bot : φ r₂ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg r₂))
  have h1_mem : (r₁, (φ r₁).toReal) ∈ { p : ℝ × ℝ | φ p.1 ≤ p.2 } := by
    simp [EReal.coe_toReal hr₁_ne hr₁_bot]
  have h2_mem : (r₂, (φ r₂).toReal) ∈ { p : ℝ × ℝ | φ p.1 ≤ p.2 } := by
    simp [EReal.coe_toReal hr₂_ne hr₂_bot]
  have hcombo := hφ.convex_epigraph h1_mem h2_mem hw₁ hw₂ hw
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcombo
  have hmono := erealToENNReal_mono (hφ.nonneg _) hcombo
  rw [erealToENNReal_coe, ENNReal.ofReal_add (mul_nonneg hw₁ (EReal.toReal_nonneg (hφ.nonneg r₁)))
    (mul_nonneg hw₂ (EReal.toReal_nonneg (hφ.nonneg r₂))),
    ENNReal.ofReal_mul hw₁, ENNReal.ofReal_mul hw₂] at hmono
  refine hmono.trans_eq ?_
  rw [erealToENNReal_def, ite_eq_right hr₁_ne, erealToENNReal_def, ite_eq_right hr₂_ne]

/-- Proposition 1 (joint convexity, Sec. 3.1): for an arbitrary generator
`φ` satisfying `IsPhiDivGen φ`, `D_φ` is jointly convex in `(G, F)`. -/
theorem phiDivergence_smul_add_smul_le_add {α : Type*} [MeasurableSpace α] {φ : ℝ → EReal}
    (hφ : IsPhiDivGen φ)
    (G₁ G₂ F₁ F₂ : Measure α) [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] {a b : ℝ≥0} (hab : a + b = 1) :
    phiDivergence φ (a • G₁ + b • G₂) (a • F₁ + b • F₂) ≤
      (a : ℝ≥0∞) * phiDivergence φ G₁ F₁ + (b : ℝ≥0∞) * phiDivergence φ G₂ F₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [show b = 1 by simpa using hab]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [show a = 1 by simpa using hab]
  by_cases hGF₁ : G₁ ≪ F₁; swap
  · rw [phiDivergence_of_not_ac φ hGF₁, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha), top_add]
    exact le_top
  by_cases hGF₂ : G₂ ≪ F₂; swap
  · rw [phiDivergence_of_not_ac φ hGF₂, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb), add_top]
    exact le_top
  set F : Measure α := a • F₁ + b • F₂
  set G : Measure α := a • G₁ + b • G₂
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  have _ : IsProbabilityMeasure G := ⟨by simp [G, hab']⟩
  have _ : IsProbabilityMeasure F := ⟨by simp [F, hab']⟩
  have hF₁F : F₁ ≪ F := ac_left_of_nnreal_smul_add ha
  have hF₂F : F₂ ≪ F := ac_right_of_nnreal_smul_add hb
  have hGF : G ≪ F :=
    ((hGF₁.trans hF₁F).smul_left a).add_left ((hGF₂.trans hF₂F).smul_left b)
  have h_ae : ∀ᵐ x ∂F,
      erealToENNReal (φ (G.rnDeriv F x).toReal) ≤
        (a : ℝ≥0∞) * (F₁.rnDeriv F x * erealToENNReal (φ (G₁.rnDeriv F₁ x).toReal)) +
          (b : ℝ≥0∞) * (F₂.rnDeriv F x * erealToENNReal (φ (G₂.rnDeriv F₂ x).toReal)) := by
    filter_upwards [Measure.rnDeriv_add' (a • G₁) (b • G₂) F,
      Measure.rnDeriv_smul_left' G₁ F a, Measure.rnDeriv_smul_left' G₂ F b,
      Measure.rnDeriv_mul_rnDeriv (κ := F) hGF₁, Measure.rnDeriv_mul_rnDeriv (κ := F) hGF₂,
      rnDeriv_smul_add_toReal_ae F₁ F₂ a b, Measure.rnDeriv_lt_top F₁ F,
      Measure.rnDeriv_lt_top F₂ F, Measure.rnDeriv_lt_top G₁ F, Measure.rnDeriv_lt_top G₂ F] with
      x hG_add hG₁_smul hG₂_smul hchain₁ hchain₂ hv_sum h1lt h2lt hu1lt hu2lt
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ENNReal.smul_def, smul_eq_mul]
      at hG_add hG₁_smul hG₂_smul hchain₁ hchain₂
    simp only [Measure.coe_nnreal_smul] at hG_add hG₁_smul hG₂_smul
    have hmix : (G.rnDeriv F x).toReal =
        ((a : ℝ) * (F₁.rnDeriv F x).toReal) * (G₁.rnDeriv F₁ x).toReal +
          ((b : ℝ) * (F₂.rnDeriv F x).toReal) * (G₂.rnDeriv F₂ x).toReal := by
      dsimp only [G]
      rw [hG_add, hG₁_smul, hG₂_smul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hu1lt.ne)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hu2lt.ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        ← hchain₁, ← hchain₂, ENNReal.toReal_mul, ENNReal.toReal_mul]
      ring
    have hpt := erealToENNReal_phi_convex_combo hφ
      (r₁ := (G₁.rnDeriv F₁ x).toReal) (r₂ := (G₂.rnDeriv F₂ x).toReal)
      (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg) hv_sum
    refine (hmix ▸ hpt).trans_eq ?_
    rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal h1lt.ne, ENNReal.ofReal_toReal h2lt.ne, mul_assoc, mul_assoc]
  rw [phiDivergence_of_ac φ hGF, phiDivergence_of_ac φ hGF₁, phiDivergence_of_ac φ hGF₂]
  have hm1 : Measurable (fun x ↦ erealToENNReal (φ (G₁.rnDeriv F₁ x).toReal)) :=
    measurable_erealToENNReal.comp
      (hφ.closed_lsc.measurable.comp (G₁.measurable_rnDeriv F₁).ennreal_toReal)
  have hm2 : Measurable (fun x ↦ erealToENNReal (φ (G₂.rnDeriv F₂ x).toReal)) :=
    measurable_erealToENNReal.comp
      (hφ.closed_lsc.measurable.comp (G₂.measurable_rnDeriv F₂).ennreal_toReal)
  have hm1_mul :
      Measurable (fun x ↦ F₁.rnDeriv F x * erealToENNReal (φ (G₁.rnDeriv F₁ x).toReal)) :=
    (F₁.measurable_rnDeriv F).mul hm1
  have hm2_mul :
      Measurable (fun x ↦ F₂.rnDeriv F x * erealToENNReal (φ (G₂.rnDeriv F₂ x).toReal)) :=
    (F₂.measurable_rnDeriv F).mul hm2
  refine (lintegral_mono_ae h_ae).trans_eq ?_
  rw [lintegral_add_left (hm1_mul.const_mul _),
    lintegral_const_mul _ hm1_mul, lintegral_const_mul _ hm2_mul,
    lintegral_rnDeriv_mul hF₁F hm1.aemeasurable, lintegral_rnDeriv_mul hF₂F hm2.aemeasurable]

/-- Proposition 1 (convexity in first argument, Sec. 3.1): for an arbitrary
generator `φ` satisfying `IsPhiDivGen φ`, `D_φ(· ‖ F)` is convex. -/
theorem phiDivergence_mix_left_le {α : Type*} [MeasurableSpace α] {φ : ℝ → EReal}
    (hφ : IsPhiDivGen φ) (G₁ G₂ F : Measure α) [IsProbabilityMeasure G₁]
    [IsProbabilityMeasure G₂] [IsProbabilityMeasure F] {a b : ℝ≥0} (hab : a + b = 1) :
    phiDivergence φ (a • G₁ + b • G₂) F ≤
      (a : ℝ≥0∞) * phiDivergence φ G₁ F + (b : ℝ≥0∞) * phiDivergence φ G₂ F := by
  simpa only [← add_smul, hab, one_smul] using
    phiDivergence_smul_add_smul_le_add hφ G₁ G₂ F F hab

/-- Proposition 1 (convexity in second argument, Sec. 3.1): for an arbitrary
generator `φ` satisfying `IsPhiDivGen φ`, `D_φ(G ‖ ·)` is convex. -/
theorem phiDivergence_mix_right_le {α : Type*} [MeasurableSpace α] {φ : ℝ → EReal}
    (hφ : IsPhiDivGen φ) (G F₁ F₂ : Measure α) [IsProbabilityMeasure G]
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] {a b : ℝ≥0} (hab : a + b = 1) :
    phiDivergence φ G (a • F₁ + b • F₂) ≤
      (a : ℝ≥0∞) * phiDivergence φ G F₁ + (b : ℝ≥0∞) * phiDivergence φ G F₂ := by
  simpa only [← add_smul, hab, one_smul] using
    phiDivergence_smul_add_smul_le_add hφ G G F₁ F₂ hab

end PhiDivProperties
/-! ### Section 3.2: Basic Properties of the DRO Surplus (Lemma 1 and Corollary 1) -/
section DROSurplusProps

/-- When `φ(1) = 0` and `IsRumNominal F`, `F` belongs to `uncertaintySet φ F ρ` for every `ρ`. -/
theorem mem_uncertaintySet_self {J : ℕ} {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ) :
    F ∈ uncertaintySet φ F ρ := by
  have _ := hF.isProb; rw [mem_uncertaintySet_iff]
  exact ⟨hF.isProb, Measure.AbsolutelyContinuous.rfl, by rw [phiDivergence_self h1 F]; exact bot_le⟩

/-- Under `IsRumNominal F` and `φ(1) = 0`, `F` is feasible in `droSurplus φ F ρ`. -/
theorem mem_feasibleDroSet_self {J : ℕ} {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ) :
    F ∈ { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G } :=
  ⟨mem_uncertaintySet_self h1 hF ρ, integrable_surplusKernel_of_isRumNominal hF 0⟩

/-- The classical RUM surplus `W(u)` is always bounded above by `W^{DRO}(u)`. -/
theorem rumSurplus_le_droSurplus {J : ℕ} {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : (rumSurplus F u : EReal) ≤ droSurplus φ F ρ u := by
  rw [rumSurplus_apply, droSurplus_def]
  exact le_biSup (fun G ↦ ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal))
    (mem_feasibleDroSet_self h1 hF ρ)

/-- **Lemma 1 (i)** (Sec. 3.2): translation equivariance of `W^{DRO}`,
`W^{DRO}(u + c e) = W^{DRO}(u) + c`. -/
theorem droSurplus_add_smul_ones {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (c : ℝ) :
    droSurplus φ F ρ (u + c • onesVec J) = droSurplus φ F ρ u + ((c : ℝ) : EReal) := by
  let 𝒮 := { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G }
  have h_shift : ∀ G ∈ 𝒮, ((∫ ε, surplusKernel (u + c • onesVec J) ε ∂G : ℝ) : EReal) =
      ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) + ((c : ℝ) : EReal) := fun G hG ↦ by
    have _ := (mem_uncertaintySet_iff.mp hG.1).1
    have hu := (integrable_surplusKernel_iff_zero G u).2 hG.2
    simp only [surplusKernel_add_smul_ones]
    rw [integral_add hu (integrable_const c), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, EReal.coe_add]
  apply le_antisymm
  · rw [droSurplus_def, droSurplus_def]
    exact iSup₂_le fun G hG ↦ (h_shift G hG).trans_le <| add_le_add_left
      (le_biSup (fun G ↦ ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)) hG) ((c : ℝ) : EReal)
  · set M := droSurplus φ F ρ (u + c • onesVec J) with hM_def
    have hM_ne_bot : M ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le
      (rumSurplus_le_droSurplus hφ.map_one hF ρ (u + c • onesVec J)))
    rcases eq_or_ne M ⊤ with hM_top | hM_ne_top
    · rw [hM_top]; exact le_top
    · have hM_coe : M = (M.toReal : EReal) := (EReal.coe_toReal hM_ne_top hM_ne_bot).symm
      rw [hM_coe, droSurplus_def]
      have hsup : (⨆ G ∈ 𝒮, ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)) ≤
          ((M.toReal - c : ℝ) : EReal) := iSup₂_le fun G hG ↦ by
        have hle : ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) + ((c : ℝ) : EReal) ≤
            (M.toReal : EReal) := by
          rw [← h_shift G hG, ← hM_coe, hM_def, droSurplus_def]
          exact le_biSup (fun G ↦ ((∫ ε, surplusKernel (u + c • onesVec J) ε ∂G : ℝ) : EReal)) hG
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      exact (add_le_add_left hsup ((c : ℝ) : EReal)).trans_eq
        (by rw [← EReal.coe_add]; congr 1; ring)

/-- **Lemma 1 (ii)** (Sec. 3.2): monotonicity of `W^{DRO}` in `u`. -/
theorem droSurplus_mono {J : ℕ} (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (ρ : ℝ) {u v : EuclideanSpace ℝ (Fin (J + 1))} (huv : ∀ j, v j ≤ u j) :
    droSurplus φ F ρ v ≤ droSurplus φ F ρ u := by
  rw [droSurplus_def, droSurplus_def]; refine iSup₂_le fun G hG ↦ ?_
  have _ := (mem_uncertaintySet_iff.mp hG.1).1
  exact (EReal.coe_le_coe_iff.mpr (integral_mono ((integrable_surplusKernel_iff_zero G v).2 hG.2)
    ((integrable_surplusKernel_iff_zero G u).2 hG.2) fun ε ↦ surplusKernel_mono huv)).trans
    (le_biSup (fun G ↦ ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)) hG)

/-- **Lemma 1 (iii)** (Sec. 3.2): coordinatewise expectation lower bound
`u_j + E_F[ε_j] ≤ W^{DRO}(u)` for every alternative `j`. -/
theorem coord_expectation_le_droSurplus {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    ((u j + ∫ ε, ε j ∂F : ℝ) : EReal) ≤ droSurplus φ F ρ u := by
  have _ := hF.isProb
  have hle : u j + ∫ ε, ε j ∂F ≤ rumSurplus F u := by
    rw [show u j + ∫ ε, ε j ∂F = ∫ ε, (u j + ε j) ∂F from by
      rw [integral_add (integrable_const (u j)) (hF.integrable_coord j),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul], rumSurplus_apply]
    exact integral_mono ((integrable_const (u j)).add (hF.integrable_coord j))
      (integrable_surplusKernel_of_isRumNominal hF u) (fun ε ↦ le_surplusKernel u ε j)
  exact (EReal.coe_le_coe_iff.mpr hle).trans (rumSurplus_le_droSurplus hφ.map_one hF ρ u)

/-- **Lemma 1 (iv)** (Sec. 3.2): convexity of `W^{DRO}` in `u`. -/
theorem droSurplus_convex_combo_le {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin (J + 1)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    droSurplus φ F ρ (a • u + b • v) ≤
      (a : EReal) * droSurplus φ F ρ u + (b : EReal) * droSurplus φ F ρ v := by
  rw [droSurplus_def, droSurplus_def, droSurplus_def]; refine iSup₂_le fun G hG ↦ ?_
  have _ := (mem_uncertaintySet_iff.mp hG.1).1
  have hu := (integrable_surplusKernel_iff_zero G u).2 hG.2
  have hv := (integrable_surplusKernel_iff_zero G v).2 hG.2
  have hint : ∫ ε, surplusKernel (a • u + b • v) ε ∂G ≤
      a * ∫ ε, surplusKernel u ε ∂G + b * ∫ ε, surplusKernel v ε ∂G :=
    (integral_mono ((integrable_surplusKernel_iff_zero G (a • u + b • v)).2 hG.2)
      ((hu.const_mul a).add (hv.const_mul b)) (g := fun ε ↦ a * surplusKernel u ε +
        b * surplusKernel v ε) fun ε ↦ surplusKernel_convex_left u v ε ha hb hab).trans_eq
      (by rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul,
        integral_const_mul])
  have hcoe : ((∫ ε, surplusKernel (a • u + b • v) ε ∂G : ℝ) : EReal) ≤
      (a : EReal) * ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) +
        (b : EReal) * ((∫ ε, surplusKernel v ε ∂G : ℝ) : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr hint
  exact hcoe.trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (le_biSup (fun G ↦ ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)) hG) (EReal.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left
      (le_biSup (fun G ↦ ((∫ ε, surplusKernel v ε ∂G : ℝ) : EReal)) hG) (EReal.coe_nonneg.mpr hb)))

/-- **Corollary 1 (uncertainty set collapse at `ρ = 0`)**: when `ρ = 0` and `t ↦ (φ t).toReal`
admits a strict supporting line at `1`, `M_φ(F) = {F}`. -/
theorem uncertaintySet_zero_eq_singleton {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    (hstrict : InformationTheory.HasStrictSupportingLineAtOne (fun t ↦ (φ t).toReal))
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) :
    uncertaintySet φ F 0 = {F} := by
  have _ := hF.isProb; ext G; simp only [mem_uncertaintySet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hdiv⟩; rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hdiv
    exact (phiDivergence_eq_zero_iff_of_isPhiDivGen hφ hstrict G F).1 hdiv
  · rintro rfl; exact mem_uncertaintySet_iff.mp (mem_uncertaintySet_self hφ.map_one hF 0)

/-- **Corollary 1**: when `ρ = 0` and `t ↦ (φ t).toReal` admits a strict supporting line at `1`,
the DRO social surplus reduces to the classical RUM surplus: `W^{DRO}(u) = W(u)`. -/
theorem droSurplus_zero_eq_rumSurplus {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    (hstrict : InformationTheory.HasStrictSupportingLineAtOne (fun t ↦ (φ t).toReal))
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    droSurplus φ F 0 u = (rumSurplus F u : EReal) := by
  refine le_antisymm ?_ (rumSurplus_le_droSurplus hφ.map_one hF 0 u)
  rw [droSurplus_def]; refine iSup₂_le fun G hG ↦ ?_
  have hGF : G = F :=
    Set.mem_singleton_iff.mp (uncertaintySet_zero_eq_singleton hφ hstrict hF ▸ hG.1)
  subst hGF; rw [rumSurplus_apply]

end DROSurplusProps

attribute [nolint defsWithUnderscore] mnlSurplus mnlChoiceProb gevSurplus gevChoiceProb

end Papers.arxiv_2303_05888
end
