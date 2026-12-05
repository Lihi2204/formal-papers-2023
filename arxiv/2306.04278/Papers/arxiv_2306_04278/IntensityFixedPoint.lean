module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.GlivenkoCantelli
public import Papers.arxiv_2306_04278.RandomOrder

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Independence.InfinitePi

/-!
# Intensity Measure Fixed Point and Thinning-Splitting Machinery

This module formalizes Lemmas 4.3 and 4.4 of Valentin Féray and Kelvin Rivera-Lopez, *The permuton
limit of random recursive separable permutations* (`arXiv:2306.04278`), together with the sequence
thinning and splitting identities used to characterize the intensity measure of `μ^{rec}_p`.

## Main declarations

* `Papers.«arxiv-2306.04278».recIntensityMeasure`,
  `Papers.«arxiv-2306.04278».recIntensityMeasure_eq_map_pair_recPhi`:
  intensity measure `I μ^{rec}_p` and Lemma 4.3 (`lem:Mickael`) identifying it as the law of
  `(U, φ(U))`.
* `Papers.«arxiv-2306.04278».edist_betaGlueLaw_le`,
  `Papers.«arxiv-2306.04278».contractingWith_betaGlueLaw`,
  `Papers.«arxiv-2306.04278».betaFixedPt`,
  `Papers.«arxiv-2306.04278».existsUnique_betaGlueLaw`:
  Lemma 4.4 (`lem:Xp`: `1 / 2`-contraction and unique fixed point `ν_p` of `Ψ_p`).
* `Papers.«arxiv-2306.04278».mergeSeq`, `Papers.«arxiv-2306.04278».tailSplitSeq`,
  `Papers.«arxiv-2306.04278».prependSeq`, `Papers.«arxiv-2306.04278».zOf`,
  `Papers.«arxiv-2306.04278».map_prod_zOf_splitSeq`,
  `Papers.«arxiv-2306.04278».ae_tendsto_cL_cR_zOf`:
  measure-preserving sequence splitting and thinning machinery for Proposition 4.5.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Intensity Measure and Lemma 4.3 -/

private lemma measurable_toMeasure_recPermuton :
    Measurable (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).toMeasure) := by
  have heq : (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).toMeasure) =
      fun ω ↦ (((recPermuton ω.1 ω.2).toProbMeasure : ProbabilityMeasure (ℝ × ℝ)) :
        Measure (ℝ × ℝ)) := by
    ext ω : 1
    rw [Permuton.toMeasure_toProbMeasure]
  rw [heq]
  exact measurable_subtype_coe.comp (Permuton.measurable_toProbMeasure.comp measurable_recPermuton)

/-- Intensity measure `I μ^{rec}_p` of the recursive separable permuton `μ^{rec}_p`, defined on
Borel sets `A ⊆ ℝ × ℝ` by `I μ^{rec}_p(A) = E[μ^{rec}_p(A)]`. -/
def recIntensityMeasure (p : unitInterval) : Measure (ℝ × ℝ) :=
  (recProbMeasure p).bind fun ω ↦ (recPermuton ω.1 ω.2).toMeasure

/-- Definitional unfolding of `recIntensityMeasure`. -/
theorem recIntensityMeasure_def (p : unitInterval) :
    recIntensityMeasure p =
      (recProbMeasure p).bind fun ω ↦ (recPermuton ω.1 ω.2).toMeasure := by
  rfl

/-- Measure-evaluation formula `(I μ^{rec}_p)(A) = E[μ^{rec}_p(A)]` (in `ℝ≥0∞`). -/
theorem recIntensityMeasure_apply (p : unitInterval) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    recIntensityMeasure p A = ∫⁻ ω, (recPermuton ω.1 ω.2).toMeasure A ∂(recProbMeasure p) := by
  rw [recIntensityMeasure_def, Measure.bind_apply hA measurable_toMeasure_recPermuton.aemeasurable]

/-- Real-valued expectation formula `(I μ^{rec}_p).real A = E[μ^{rec}_p(A)]`. -/
theorem recIntensityMeasure_real_apply (p : unitInterval) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    (recIntensityMeasure p).real A =
      ∫ ω, (recPermuton ω.1 ω.2).toMeasure.real A ∂(recProbMeasure p) := by
  have hmeas : Measurable (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).toMeasure A) :=
    (Measure.measurable_coe hA).comp measurable_toMeasure_recPermuton
  have hbound : ∀ ω : ΩSeq, (recPermuton ω.1 ω.2).toMeasure A ≤ 1 := fun ω ↦
    (measure_mono (Set.subset_univ A)).trans_eq measure_univ
  have hae : ∀ ω : ΩSeq, (recPermuton ω.1 ω.2).toMeasure A ≠ ∞ := fun ω ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (hbound ω)
  rw [measureReal_def, recIntensityMeasure_apply p hA]
  simp_rw [measureReal_def]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (ENNReal.measurable_toReal.comp hmeas).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (ENNReal.ofReal_toReal (hae ω)).symm

/-- **Lemma 4.3 (`lem:Mickael`)**: `I μ^{rec}_p` equals the distribution of `(U, φ(U))` for
independent `U ~ Unif([0, 1])` and `(U_j, S_j)_{j ≥ 1} ~ recProbMeasure p`. -/
theorem recIntensityMeasure_eq_map_pair_recPhi (p : unitInterval) :
    recIntensityMeasure p =
      ((recProbMeasure p).prod unitUniformMeasure).map
        fun q ↦ (q.2, recPhi q.1.1 q.1.2 q.2) := by
  have hmap : Measurable (fun q : ΩSeq × ℝ ↦ (q.2, recPhi q.1.1 q.1.2 q.2)) :=
    (measurable_snd).prodMk measurable_recPhi_joint
  ext A hA
  rw [recIntensityMeasure_apply p hA, Measure.map_apply hmap hA,
    Measure.prod_apply (hA.preimage hmap)]
  refine lintegral_congr_ae ((ae_goodEvent p).mono fun ω hω ↦ ?_)
  dsimp only
  have hgr : (recPermuton ω.1 ω.2).toMeasure = graphMeasure (recPhi ω.1 ω.2) :=
    toMeasure_recPermuton_of_goodEvent hω ω.2
  have hgr_meas : Measurable (fun x : ℝ ↦ (x, recPhi ω.1 ω.2 x)) :=
    measurable_id.prodMk (measurable_recPhi ω.1 ω.2)
  rw [hgr, graphMeasure_def, Measure.map_apply hgr_meas hA]
  rfl

/-- `recIntensityMeasure p` is a probability measure for every `p : unitInterval`. -/
instance instIsProbabilityMeasureRecIntensityMeasure (p : unitInterval) :
    IsProbabilityMeasure (recIntensityMeasure p) := by
  rw [recIntensityMeasure_eq_map_pair_recPhi]
  have hmap : Measurable (fun q : ΩSeq × ℝ ↦ (q.2, recPhi q.1.1 q.1.2 q.2)) :=
    (measurable_snd).prodMk measurable_recPhi_joint
  exact (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance

theorem isProbabilityMeasure_recIntensityMeasure (p : unitInterval) :
    IsProbabilityMeasure (recIntensityMeasure p) :=
  inferInstance

/-! ### 2. Contraction and Unique Fixed Point of `betaGlueLaw` (Lemma 4.4) -/

private lemma integral_unitInterval_one_sub :
    ∫ v : I, (1 - (v : ℝ)) ∂volume = 1 / 2 := by
  have heq : ∫ v : I, (1 - (v : ℝ)) ∂volume = ∫ x : ℝ, (1 - x) ∂unitUniformMeasure := by
    rw [unitUniformMeasure_def, ← unitInterval.measurePreserving_coe.map_eq,
      integral_map unitInterval.measurableEmbedding_coe.measurable.aemeasurable (by fun_prop)]
  rw [heq, integral_unitUniformMeasure,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma dist_betaGlueFun (b : Bool) (v x y : I) :
    dist (betaGlueFun b v x) (betaGlueFun b v y) = (1 - (v : ℝ)) * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_betaGlueFun,
    coe_betaGlueFun]
  have hsub : ((if b then (v : ℝ) else 0) + (1 - (v : ℝ)) * (x : ℝ)) -
      ((if b then (v : ℝ) else 0) + (1 - (v : ℝ)) * (y : ℝ)) =
      (1 - (v : ℝ)) * ((x : ℝ) - (y : ℝ)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (unitInterval.one_sub_nonneg v)]

private lemma edist_betaGlueFun (b : Bool) (v x y : I) :
    edist (betaGlueFun b v x) (betaGlueFun b v y) =
      ENNReal.ofReal (1 - (v : ℝ)) * edist x y := by
  rw [edist_dist, edist_dist, dist_betaGlueFun,
    ENNReal.ofReal_mul (unitInterval.one_sub_nonneg v)]

private lemma toMeasure_betaGlueLaw_swap (p : unitInterval)
    (ν : TauCeti.WassersteinSpace 1 I) :
    ((betaGlueLaw p ν : ProbabilityMeasure I) : Measure I) =
      (((ν : ProbabilityMeasure I) : Measure I).prod
          ((bernoulliMeasure true false p).prod (volume : Measure I))).map
        fun q : I × (Bool × I) ↦ betaGlueFun q.2.1 q.2.2 q.1 := by
  rw [toMeasure_betaGlueLaw]
  have hswap :
      (((bernoulliMeasure true false p).prod (volume : Measure I)).prod
          ((ν : ProbabilityMeasure I) : Measure I)) =
        ((((ν : ProbabilityMeasure I) : Measure I).prod
            ((bernoulliMeasure true false p).prod (volume : Measure I)))).map Prod.swap := by
    rw [Measure.prod_swap]
  rw [hswap, Measure.map_map measurable_betaGlueFun measurable_swap]
  rfl

/-- **Lemma 4.4 (contraction bound)**: `betaGlueLaw p` is `(1 / 2)`-Lipschitz in `W₁` on `I`. -/
theorem edist_betaGlueLaw_le (p : unitInterval) (ν₁ ν₂ : TauCeti.WassersteinSpace 1 I) :
    edist (betaGlueLaw p ν₁) (betaGlueLaw p ν₂) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist ν₁ ν₂ := by
  let μ₁ : Measure I := (ν₁ : ProbabilityMeasure I)
  let μ₂ : Measure I := (ν₂ : ProbabilityMeasure I)
  let η : Measure (Bool × I) := (bernoulliMeasure true false p).prod (volume : Measure I)
  obtain ⟨π₀, hπ₀, hπ₀_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (X := I) one_ne_zero ENNReal.one_ne_top μ₁ μ₂
    ⟨μ₁.prod μ₂, TauCeti.isCoupling_prod μ₁ μ₂⟩
  have hπ₀_prob : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure
  let F : I × (Bool × I) → I := fun q ↦ betaGlueFun q.2.1 q.2.2 q.1
  have hF : Measurable F := measurable_betaGlueFun.comp measurable_swap
  have hcoup : TauCeti.IsCoupling
      ((π₀.prod η).map fun w : (I × I) × (Bool × I) ↦ (F (w.1.1, w.2), F (w.1.2, w.2)))
      ((betaGlueLaw p ν₁ : ProbabilityMeasure I) : Measure I)
      ((betaGlueLaw p ν₂ : ProbabilityMeasure I) : Measure I) := by
    rw [toMeasure_betaGlueLaw_swap, toMeasure_betaGlueLaw_swap]
    exact hπ₀.map_prod η hF hF
  rw [TauCeti.WassersteinSpace.edist_def]
  refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
  have hpair : Measurable (fun w : (I × I) × (Bool × I) ↦ (F (w.1.1, w.2), F (w.1.2, w.2))) :=
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hpair.aemeasurable,
    eLpNorm_one_eq_lintegral_eNorm (measurable_edist.comp hpair).aestronglyMeasurable]
  simp only [Function.comp_apply, eNorm_eq_self]
  have hcomp_meas : AEMeasurable
      (fun w : (I × I) × (Bool × I) ↦ edist (F (w.1.1, w.2)) (F (w.1.2, w.2))) (π₀.prod η) :=
    (measurable_edist.comp hpair).aemeasurable
  rw [lintegral_prod_symm _ hcomp_meas]
  have hinner : ∀ h : Bool × I,
      ∫⁻ x : I × I, edist (F (x.1, h)) (F (x.2, h)) ∂π₀ =
        ENNReal.ofReal (1 - (h.2 : ℝ)) * edist ν₁ ν₂ := by
    intro ⟨b, v⟩
    have hpt : ∀ x : I × I,
        edist (F (x.1, (b, v))) (F (x.2, (b, v))) =
          ENNReal.ofReal (1 - (v : ℝ)) * edist x.1 x.2 :=
      fun x ↦ edist_betaGlueFun b v x.1 x.2
    simp_rw [hpt]
    rw [lintegral_const_mul _ measurable_edist]
    have hπ₀_lint : ∫⁻ x : I × I, edist x.1 x.2 ∂π₀ = edist ν₁ ν₂ := by
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ₀_eq
      rw [TauCeti.WassersteinSpace.edist_def]
      simpa only [eNorm_eq_self] using hπ₀_eq
    rw [hπ₀_lint]
  simp_rw [hinner]
  have hη_meas : AEMeasurable
      (fun h : Bool × I ↦ ENNReal.ofReal (1 - (h.2 : ℝ)) * edist ν₁ ν₂) η :=
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub
      (continuous_subtype_val.measurable.comp measurable_snd))).mul_const _).aemeasurable
  dsimp only [η]
  rw [lintegral_prod_symm _ hη_meas]
  simp_rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hval : ∫⁻ v : I, ENNReal.ofReal (1 - (v : ℝ)) ∂volume = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    have hint : Integrable (fun v : I ↦ (1 - (v : ℝ))) volume :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun v ↦ unitInterval.one_sub_nonneg v),
      integral_unitInterval_one_sub, ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    rfl
  rw [hval]

/-- **Lemma 4.4 (`lem:Xp`)**: `betaGlueLaw p` is a `(1 / 2)`-contraction on
`TauCeti.WassersteinSpace 1 I`. -/
theorem contractingWith_betaGlueLaw (p : unitInterval) :
    ContractingWith (1 / 2 : ℝ≥0) (betaGlueLaw p) :=
  ⟨by norm_num, edist_betaGlueLaw_le p⟩

private instance instNonemptyWassersteinSpaceI :
    Nonempty (TauCeti.WassersteinSpace 1 I) :=
  ⟨TauCeti.WassersteinSpace.mk (Measure.dirac (0 : I)).toProbabilityMeasure
    (TauCeti.hasFiniteMoment_dirac 1 _)⟩

/-- Unique fixed point `ν_p` of `betaGlueLaw p` in `TauCeti.WassersteinSpace 1 I`. -/
def betaFixedPt (p : unitInterval) : TauCeti.WassersteinSpace 1 I :=
  (contractingWith_betaGlueLaw p).fixedPoint (betaGlueLaw p)

/-- `betaFixedPt p` is a fixed point of `betaGlueLaw p`. -/
theorem betaFixedPt_isFixedPt (p : unitInterval) :
    betaGlueLaw p (betaFixedPt p) = betaFixedPt p :=
  (contractingWith_betaGlueLaw p).fixedPoint_isFixedPt

/-- **Lemma 4.4 (`lem:Xp`)**: `betaGlueLaw p` has a unique fixed point in
`TauCeti.WassersteinSpace 1 I`. -/
theorem existsUnique_betaGlueLaw (p : unitInterval) :
    ∃! ν : TauCeti.WassersteinSpace 1 I, betaGlueLaw p ν = ν :=
  ⟨betaFixedPt p, betaFixedPt_isFixedPt p,
    fun _ hν ↦ (contractingWith_betaGlueLaw p).fixedPoint_unique hν⟩

/-! ### 3. Sequence Thinning and Splitting Machinery -/

/-- Count of indices `i ∈ {1, ..., j}` where `z i = b`. -/
def countBool (b : Bool) (z : ℕ → Bool) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 j).filter fun i ↦ z i = b).card

/-- Left-count `cL z j = countBool true z j`. -/
abbrev cL (z : ℕ → Bool) (j : ℕ) : ℕ := countBool true z j

/-- Right-count `cR z j = countBool false z j`. -/
abbrev cR (z : ℕ → Bool) (j : ℕ) : ℕ := countBool false z j

private lemma countBool_zero (b : Bool) (z : ℕ → Bool) : countBool b z 0 = 0 := by
  simp [countBool]

private lemma countBool_succ (b : Bool) (z : ℕ → Bool) (j : ℕ) :
    countBool b z (j + 1) = countBool b z j + if z (j + 1) = b then 1 else 0 := by
  have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  dsimp only [countBool]
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma monotone_countBool (b : Bool) (z : ℕ → Bool) : Monotone (countBool b z) :=
  monotone_nat_of_le_succ fun j ↦ by rw [countBool_succ]; omega

theorem one_le_countBool {b : Bool} {z : ℕ → Bool} {j : ℕ} (hj : 1 ≤ j) (hz : z j = b) :
    1 ≤ countBool b z j :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, le_rfl⟩, hz⟩⟩

theorem strictMonoOn_countBool (b : Bool) (z : ℕ → Bool) :
    StrictMonoOn (countBool b z) {j : ℕ | 1 ≤ j ∧ z j = b} := by
  intro j₁ _ j₂ hj₂ hlt
  have hsub : j₂ = (j₂ - 1) + 1 := by omega
  have hle : countBool b z j₁ ≤ countBool b z (j₂ - 1) := monotone_countBool b z (by omega)
  rw [hsub, countBool_succ, ← hsub, ite_eq_left_iff.mpr fun h ↦ absurd hj₂.2 h]
  omega

theorem exists_unique_countBool_eq {b : Bool} {z : ℕ → Bool}
    (hz : Tendsto (countBool b z) atTop atTop) {m : ℕ} (hm : 1 ≤ m) :
    ∃! j : ℕ, 1 ≤ j ∧ z j = b ∧ countBool b z j = m := by
  classical
  have hex : ∃ j : ℕ, m ≤ countBool b z j := (hz.eventually (eventually_ge_atTop m)).exists
  let j := Nat.find hex
  have hj_le : m ≤ countBool b z j := Nat.find_spec hex
  have hj1 : 1 ≤ j := by
    by_contra hj0
    rw [show j = 0 from by omega, countBool_zero] at hj_le
    omega
  have hprev : countBool b z (j - 1) < m := Nat.not_le.mp (Nat.find_min hex (by omega))
  have hsucc : countBool b z j = countBool b z (j - 1) + if z j = b then 1 else 0 := by
    have h := countBool_succ b z (j - 1)
    rwa [show (j - 1) + 1 = j from by omega] at h
  have hzb : z j = b := by
    by_contra hzf
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzf, add_zero] at hsucc
    omega
  have hjeq : countBool b z j = m := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hzb h] at hsucc
    omega
  refine ⟨j, ⟨hj1, hzb, hjeq⟩, fun k hk ↦ ?_⟩
  exact (strictMonoOn_countBool b z).injOn ⟨hk.1, hk.2.1⟩ ⟨hj1, hzb⟩ (hk.2.2.trans hjeq.symm)

private lemma countBool_eq_of_agree (b : Bool) {z₁ z₂ : ℕ → Bool} {j : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 j, z₁ i = z₂ i) : countBool b z₁ j = countBool b z₂ j := by
  dsimp only [countBool]
  exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ by rw [h i hi])

/-- Interleave two `ΩSeq` streams according to selector `z` with maps `fL, fR` and right sign
transformation `gR`. -/
def splitSeq (fL fR : ℝ → ℝ) (gR : Bool → Bool) (z : ℕ → Bool) (ωL ωR : ΩSeq) : ΩSeq :=
  (fun j ↦ if j = 0 then ωL.1 0 else if z j then fL (ωL.1 (cL z j)) else fR (ωR.1 (cR z j)),
   fun j ↦ if j = 0 then ωL.2 0 else if z j then ωL.2 (cL z j) else gR (ωR.2 (cR z j)))

/-- Thinning-inversion sequence `mergeSeq u z ωL ωR` interleaving left (`(0, u)`) and
order-reversed sign-flipped right (`(u, 1)`) uniform-Bernoulli streams. -/
def mergeSeq (u : ℝ) (z : ℕ → Bool) (ωL ωR : ΩSeq) : ΩSeq :=
  splitSeq (fun x ↦ u * x) (fun x ↦ 1 - (1 - u) * x) Bool.not z ωL ωR

/-- Right-preserving split sequence `tailSplitSeq u z ωL ωR` scaling left into `(0, u)` and right
into `(u, 1)`. -/
def tailSplitSeq (u : ℝ) (z : ℕ → Bool) (ωL ωR : ΩSeq) : ΩSeq :=
  splitSeq (fun x ↦ u * x) (fun x ↦ u + (1 - u) * x) _root_.id z ωL ωR

/-- Prepend `(u, b)` at index `1` of an `ΩSeq` stream (keeping index `0` unchanged). -/
def prependSeq (u : ℝ) (b : Bool) (ω : ΩSeq) : ΩSeq :=
  (fun j ↦ if j = 0 then ω.1 0 else if j = 1 then u else ω.1 (j - 1),
   fun j ↦ if j = 0 then ω.2 0 else if j = 1 then b else ω.2 (j - 1))

@[simp]
theorem splitSeq_fst_apply (fL fR : ℝ → ℝ) (gR : Bool → Bool) (z : ℕ → Bool) (ωL ωR : ΩSeq)
    (j : ℕ) :
    (splitSeq fL fR gR z ωL ωR).1 j =
      if j = 0 then ωL.1 0 else if z j then fL (ωL.1 (cL z j)) else fR (ωR.1 (cR z j)) := by
  rfl

@[simp]
theorem splitSeq_snd_apply (fL fR : ℝ → ℝ) (gR : Bool → Bool) (z : ℕ → Bool) (ωL ωR : ΩSeq)
    (j : ℕ) :
    (splitSeq fL fR gR z ωL ωR).2 j =
      if j = 0 then ωL.2 0 else if z j then ωL.2 (cL z j) else gR (ωR.2 (cR z j)) := by
  rfl

theorem mergeSeq_def (u : ℝ) (z : ℕ → Bool) (ωL ωR : ΩSeq) :
    mergeSeq u z ωL ωR =
      splitSeq (fun x ↦ u * x) (fun x ↦ 1 - (1 - u) * x) Bool.not z ωL ωR := by
  rfl

theorem tailSplitSeq_def (u : ℝ) (z : ℕ → Bool) (ωL ωR : ΩSeq) :
    tailSplitSeq u z ωL ωR =
      splitSeq (fun x ↦ u * x) (fun x ↦ u + (1 - u) * x) _root_.id z ωL ωR := by
  rfl

@[simp]
theorem prependSeq_fst_apply (u : ℝ) (b : Bool) (ω : ΩSeq) (j : ℕ) :
    (prependSeq u b ω).1 j = if j = 0 then ω.1 0 else if j = 1 then u else ω.1 (j - 1) := by
  rfl

@[simp]
theorem prependSeq_snd_apply (u : ℝ) (b : Bool) (ω : ΩSeq) (j : ℕ) :
    (prependSeq u b ω).2 j = if j = 0 then ω.2 0 else if j = 1 then b else ω.2 (j - 1) := by
  rfl

private lemma measurable_nat_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ} (hf : Measurable f) {g : ℕ → α → β} (hg : ∀ n, Measurable (g n)) :
    Measurable (fun a ↦ g (f a) a) := fun s hs ↦ by
  rw [show (fun a ↦ g (f a) a) ⁻¹' s = ⋃ n : ℕ, f ⁻¹' {n} ∩ (g n) ⁻¹' s by ext a; simp [eq_comm]]
  exact MeasurableSet.iUnion fun n ↦ (hf (measurableSet_singleton n)).inter (hg n hs)

private lemma measurable_countBool (b : Bool) (j : ℕ) :
    Measurable (fun z : ℕ → Bool ↦ countBool b z j) := by
  have heq : (fun z : ℕ → Bool ↦ countBool b z j) =
      fun z ↦ ∑ i ∈ Finset.Icc 1 j, if z i = b then (1 : ℕ) else 0 := by
    ext z; rw [countBool, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const

theorem measurable_splitSeq {fL fR : ℝ → ℝ → ℝ}
    (hfL : Measurable (Function.uncurry fL)) (hfR : Measurable (Function.uncurry fR))
    (gR : Bool → Bool) :
    Measurable (fun q : (ℝ × (ℕ → Bool)) × (ΩSeq × ΩSeq) ↦
      splitSeq (fL q.1.1) (fR q.1.1) gR q.1.2 q.2.1 q.2.2) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]; fun_prop
    · simp only [hj0, ↓reduceIte]
      have hz : MeasurableSet {q : (ℝ × (ℕ → Bool)) × (ΩSeq × ΩSeq) | q.1.2 j = true} :=
        measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
          measurable_const
      refine Measurable.ite hz (hfL.comp ((measurable_fst.comp measurable_fst).prodMk ?_))
        (hfR.comp ((measurable_fst.comp measurable_fst).prodMk ?_))
      · exact measurable_nat_apply
          ((measurable_countBool true j).comp (measurable_snd.comp measurable_fst)) fun n ↦
          (measurable_pi_apply n).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
      · exact measurable_nat_apply
          ((measurable_countBool false j).comp (measurable_snd.comp measurable_fst)) fun n ↦
          (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]; fun_prop
    · simp only [hj0, ↓reduceIte]
      have hz : MeasurableSet {q : (ℝ × (ℕ → Bool)) × (ΩSeq × ΩSeq) | q.1.2 j = true} :=
        measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
          measurable_const
      refine Measurable.ite hz ?_ (Measurable.comp (g := gR) measurable_from_top ?_)
      · exact measurable_nat_apply
          ((measurable_countBool true j).comp (measurable_snd.comp measurable_fst)) fun n ↦
          (measurable_pi_apply n).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
      · exact measurable_nat_apply
          ((measurable_countBool false j).comp (measurable_snd.comp measurable_fst)) fun n ↦
          (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

private def toSeqPair : ΩSeq ≃ᵐ (ℕ → ℝ × Bool) where
  toFun ω j := (ω.1 j, ω.2 j)
  invFun f := (fun j ↦ (f j).1, fun j ↦ (f j).2)
  left_inv ω := by ext <;> rfl
  right_inv f := by ext <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  measurable_invFun := (measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp (measurable_pi_apply j)).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j))

private lemma map_toSeqPair_recProbMeasure (p : unitInterval) :
    (recProbMeasure p).map toSeqPair =
      Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure.prod (bernoulliMeasure true false p) := by
  refine Measure.eq_infinitePi
    (fun _ : ℕ ↦ unitUniformMeasure.prod (bernoulliMeasure true false p)) fun s T hT ↦ ?_
  rw [Measure.map_apply toSeqPair.measurable (MeasurableSet.pi s.countable_toSet fun i _ ↦ hT i)]
  have hpre : toSeqPair ⁻¹' (Set.pi (↑s) T) =
      {ω : ΩSeq | ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ T i} := by
    ext ω; simp [toSeqPair]
  have hmeas_set : MeasurableSet {ω : ΩSeq | ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ T i} := by
    rw [← hpre]
    exact (MeasurableSet.pi s.countable_toSet fun i _ ↦ hT i).preimage toSeqPair.measurable
  rw [hpre, recProbMeasure_def, Measure.prod_apply hmeas_set]
  have hslice : ∀ u : ℕ → ℝ,
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)
          (Prod.mk u ⁻¹' {ω : ΩSeq | ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ T i}) =
        ∏ i : s, bernoulliMeasure true false p (Prod.mk (u i) ⁻¹' T i) := by
    intro u
    have hpre_u : Prod.mk u ⁻¹' {ω : ΩSeq | ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ T i} =
        Set.pi (↑s) (fun i ↦ Prod.mk (u i) ⁻¹' T i) := by
      ext b; simp
    rw [hpre_u, Measure.infinitePi_pi _ fun i _ ↦ (hT i).preimage measurable_prodMk_left]
    exact (Finset.prod_coe_sort s _).symm
  simp_rw [hslice]
  let g : (i : s) → ℝ → ℝ≥0∞ := fun i x ↦ bernoulliMeasure true false p (Prod.mk x ⁻¹' T i)
  have hg : ∀ i : s, Measurable (g i) := fun i ↦ measurable_measure_prodMk_left (hT i)
  let f : (s → ℝ) → ℝ≥0∞ := fun y ↦ ∏ i : s, g i (y i)
  have hf : Measurable f := Finset.measurable_prod _ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
  change ∫⁻ u : ℕ → ℝ, f (s.restrict u)
      ∂(Measure.infinitePi fun _ ↦ unitUniformMeasure) = _
  rw [MeasureTheory.lintegral_restrict_infinitePi (fun _ : ℕ ↦ unitUniformMeasure) hf,
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ : s ↦ unitUniformMeasure) hg,
    Finset.prod_coe_sort s (fun i ↦ ∫⁻ x, bernoulliMeasure true false p (Prod.mk x ⁻¹' T i)
      ∂unitUniformMeasure)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_apply (hT i)]

private lemma recProbMeasure_thinning_cyl {p : unitInterval} {S : Finset ℕ}
    {c : ℕ → ℕ} (hc_pos : ∀ j ∈ S, 1 ≤ c j) (hc_inj : Set.InjOn c (↑S))
    {φ : ℝ × Bool → ℝ × Bool} (hφ : Measurable φ)
    {T₀ : Set (ℝ × Bool)} (hT₀ : MeasurableSet T₀)
    {T : ℕ → Set (ℝ × Bool)} (hT : ∀ j, MeasurableSet (T j))
    {μ : Measure (ℝ × Bool)}
    (hμ : (unitUniformMeasure.prod (bernoulliMeasure true false p)).map φ = μ) :
    recProbMeasure p {ω : ΩSeq | (ω.1 0, ω.2 0) ∈ T₀ ∧
        ∀ j ∈ S, φ (ω.1 (c j), ω.2 (c j)) ∈ T j} =
      (unitUniformMeasure.prod (bernoulliMeasure true false p)) T₀ * ∏ j ∈ S, μ (T j) := by
  classical
  let img : Finset ℕ := insert 0 (S.image c)
  let T' : ℕ → Set (ℝ × Bool) := fun k ↦
    if k = 0 then T₀
    else if hk : ∃ j ∈ S, c j = k then φ ⁻¹' T hk.choose
    else Set.univ
  have hT'_meas : ∀ k, MeasurableSet (T' k) := fun k ↦ by
    dsimp only [T']
    split_ifs <;> [exact hT₀; exact (hT _).preimage hφ; exact MeasurableSet.univ]
  have hT'_val : ∀ j ∈ S, T' (c j) = φ ⁻¹' T j := fun j hj ↦ by
    have hpos : c j ≠ 0 := Nat.pos_iff_ne_zero.mp (hc_pos j hj)
    have hex : ∃ j' ∈ S, c j' = c j := ⟨j, hj, rfl⟩
    have hch : hex.choose = j := hc_inj hex.choose_spec.1 hj hex.choose_spec.2
    simp only [T', hpos, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hpre : {ω : ΩSeq | (ω.1 0, ω.2 0) ∈ T₀ ∧ ∀ j ∈ S, φ (ω.1 (c j), ω.2 (c j)) ∈ T j} =
      toSeqPair ⁻¹' Set.pi (↑img) T' := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, img,
      Finset.mem_insert, Finset.mem_image, toSeqPair, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨h0, hS⟩ k (rfl | ⟨j, hj, rfl⟩)
      · simpa [T'] using h0
      · rw [hT'_val j hj]; exact hS j hj
    · intro h
      refine ⟨by simpa [T'] using h 0 (Or.inl rfl), fun j hj ↦ ?_⟩
      have hmem := h (c j) (Or.inr ⟨j, hj, rfl⟩)
      rwa [hT'_val j hj] at hmem
  have h0_not : (0 : ℕ) ∉ S.image c := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj _; have := hc_pos j hj; omega
  rw [hpre, ← Measure.map_apply toSeqPair.measurable
      (MeasurableSet.pi img.countable_toSet fun i _ ↦ hT'_meas i),
    map_toSeqPair_recProbMeasure, Measure.infinitePi_pi _ fun i _ ↦ hT'_meas i,
    Finset.prod_insert h0_not, show T' 0 = T₀ from rfl,
    Finset.prod_image fun _ ha _ hb h ↦ hc_inj ha hb h]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [hT'_val j hj, ← Measure.map_apply hφ (hT j), hμ]

private lemma pi_range_subset_eq {α : Type*} [MeasurableSpace α] (s : Finset ℕ) (N : ℕ)
    (hs : ∀ i ∈ s, i < N + 1) (T : ℕ → Set α) (μ : Measure α) [IsProbabilityMeasure μ] :
    Set.pi (↑s) T = Set.pi (↑(Finset.range (N + 1))) (fun i ↦ if i ∈ s then T i else Set.univ) ∧
      ∏ i ∈ s, μ (T i) =
        ∏ i ∈ Finset.range (N + 1), μ (if i ∈ s then T i else Set.univ) := by
  classical
  let T' : ℕ → Set α := fun i ↦ if i ∈ s then T i else Set.univ
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_pi, Finset.mem_coe]
    exact ⟨fun hx i _ ↦ by split_ifs with hi <;> [exact hx i hi; exact Set.mem_univ _],
      fun hx i hi ↦ by have h := hx i (Finset.mem_range.mpr (hs i hi)); simpa [hi] using h⟩
  · rw [← Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr (hs i hi))
      fun i _ hi ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, measure_univ]]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]

private lemma prod_ite_eq_prod_filter {I₁ : Finset ℕ} (z' : I₁ → Bool) (z : ℕ → Bool) (b : Bool)
    (f : ℕ → ℝ≥0∞) (hagree : ∀ j (hj : j ∈ I₁), z j = z' ⟨j, hj⟩) :
    (∏ i : I₁, if z' i = b then f i.1 else 1) = ∏ j ∈ I₁.filter (fun j ↦ z j = b), f j := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  exact Finset.prod_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨i.2, by
      rw [hagree i.1 i.2]; exact (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [← hagree j (Finset.mem_filter.mp hj).1]; exact (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma map_splitSeq_eq_recProbMeasure {u p q : unitInterval} {fL fR : ℝ → ℝ}
    (hfL : Measurable fL) (hfR : Measurable fR) (gR : Bool → Bool)
    (hf : ENNReal.ofReal (u : ℝ) • unitUniformMeasure.map fL +
        ENNReal.ofReal (1 - (u : ℝ)) • unitUniformMeasure.map fR = unitUniformMeasure)
    (hg : (bernoulliMeasure true false q).map gR = bernoulliMeasure true false p) :
    ((Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u).prod
        ((recProbMeasure p).prod (recProbMeasure q))).map
      (fun w ↦ splitSeq fL fR gR w.1 w.2.1 w.2.2) = recProbMeasure p := by
  let μZ := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u
  let μAux := μZ.prod ((recProbMeasure p).prod (recProbMeasure q))
  let F : (ℕ → Bool) × (ΩSeq × ΩSeq) → ΩSeq := fun w ↦ splitSeq fL fR gR w.1 w.2.1 w.2.2
  have hF : Measurable F := (measurable_splitSeq (fL := fun _ ↦ fL) (fR := fun _ ↦ fR)
    (hfL.comp measurable_snd) (hfR.comp measurable_snd) gR).comp
    (((measurable_const (a := (0 : ℝ))).prodMk measurable_fst).prodMk measurable_snd)
  apply toSeqPair.measurableEmbedding.map_injective
  rw [Measure.map_map toSeqPair.measurable hF, map_toSeqPair_recProbMeasure]
  refine Measure.eq_infinitePi
    (fun _ : ℕ ↦ unitUniformMeasure.prod (bernoulliMeasure true false p)) fun s T hT ↦ ?_
  symm
  let N : ℕ := s.sup id
  let T' : ℕ → Set (ℝ × Bool) := fun i ↦ if i ∈ s then T i else Set.univ
  have hT' : ∀ i, MeasurableSet (T' i) := fun i ↦ by by_cases hi : i ∈ s <;> simp [T', hi, hT i]
  obtain ⟨hpi_eq, hprod_eq⟩ := pi_range_subset_eq s N
    (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) T
    (unitUniformMeasure.prod (bernoulliMeasure true false p))
  let E := (toSeqPair ∘ F) ⁻¹' Set.pi (↑(Finset.range (N + 1))) T'
  have hE : MeasurableSet E :=
    (MeasurableSet.pi (Finset.range (N + 1)).countable_toSet fun i _ ↦ hT' i).preimage
      (toSeqPair.measurable.comp hF)
  rw [hpi_eq, hprod_eq, Measure.map_apply (toSeqPair.measurable.comp hF)
    (MeasurableSet.pi (Finset.range (N + 1)).countable_toSet fun i _ ↦ hT' i)]
  change ∏ i ∈ Finset.range (N + 1), _ = μAux E
  rw [Measure.prod_apply hE]
  let I₁ := Finset.Icc 1 N
  let zExt : (I₁ → Bool) → ℕ → Bool := fun z' i ↦ if hi : i ∈ I₁ then z' ⟨i, hi⟩ else false
  let sliceMeas : (I₁ → Bool) → ℝ≥0∞ := fun z' ↦
    ((recProbMeasure p).prod (recProbMeasure q)) (Prod.mk (zExt z') ⁻¹' E)
  have hslice_eq : ∀ z : ℕ → Bool,
      ((recProbMeasure p).prod (recProbMeasure q)) (Prod.mk z ⁻¹' E) =
        sliceMeas (I₁.restrict z) := fun z ↦ by
    congr 1; ext ⟨ωL, ωR⟩
    simp only [Set.mem_preimage, E, Function.comp_apply, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, toSeqPair, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, F, splitSeq]
    refine forall₂_congr fun j hj ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hag : ∀ i ∈ Finset.Icc 1 j, z i = zExt (I₁.restrict z) i := fun i hi ↦ by
        have hi_mem : i ∈ I₁ := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (by omega)⟩
        simp [zExt, hi_mem]
      dsimp only [cL, cR]
      rw [hag j (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, le_rfl⟩),
        countBool_eq_of_agree true hag, countBool_eq_of_agree false hag]
  simp_rw [hslice_eq]
  change _ = ∫⁻ z : ℕ → Bool, sliceMeas (I₁.restrict z) ∂μZ
  rw [MeasureTheory.lintegral_restrict_infinitePi _ (fun _ _ ↦ (Set.toFinite _).measurableSet),
    MeasureTheory.lintegral_fintype]
  simp_rw [fun z' : I₁ → Bool ↦
    Measure.pi_singleton (fun _ : I₁ ↦ bernoulliMeasure true false u) z']
  let μ₀ := unitUniformMeasure.prod (bernoulliMeasure true false p)
  let μL := (unitUniformMeasure.map fL).prod (bernoulliMeasure true false p)
  let μR := (unitUniformMeasure.map fR).prod (bernoulliMeasure true false p)
  have hmix : ∀ j : ℕ,
      ENNReal.ofReal (u : ℝ) * μL (T' j) + ENNReal.ofReal (1 - (u : ℝ)) * μR (T' j) =
        μ₀ (T' j) := fun j ↦ by
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_apply, ← smul_apply, ← add_apply]
    have hadd : ENNReal.ofReal (u : ℝ) • μL + ENNReal.ofReal (1 - (u : ℝ)) • μR = μ₀ := by
      dsimp only [μL, μR, μ₀]; ext A hA
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.prod_apply hA, Measure.prod_apply hA]
      conv_rhs => rw [Measure.prod_apply hA, ← hf, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
    rw [hadd]
  have hphiL_map : (unitUniformMeasure.prod (bernoulliMeasure true false p)).map
      (Prod.map fL (_root_.id : Bool → Bool)) = μL := by
    dsimp only [μL]; rw [← Measure.map_prod_map _ _ hfL measurable_id, Measure.map_id]
  have hphiR_map : (unitUniformMeasure.prod (bernoulliMeasure true false q)).map
      (Prod.map fR gR) = μR := by
    dsimp only [μR]; rw [← Measure.map_prod_map _ _ hfR (measurable_from_top : Measurable gR), hg]
  have hslice_val : ∀ z' : I₁ → Bool,
      sliceMeas z' = μ₀ (T' 0) * ((∏ i : I₁, if z' i = true then μL (T' i) else 1) *
        (∏ i : I₁, if z' i = false then μR (T' i) else 1)) := by
    intro z'; classical
    let z := zExt z'
    let S_L := I₁.filter fun j ↦ z j = true
    let S_R := I₁.filter fun j ↦ z j = false
    let A_L : Set ΩSeq :=
      {ωL | (ωL.1 0, ωL.2 0) ∈ T' 0 ∧ ∀ j ∈ S_L, (fL (ωL.1 (cL z j)), ωL.2 (cL z j)) ∈ T' j}
    let A_R : Set ΩSeq :=
      {ωR | (ωR.1 0, ωR.2 0) ∈ Set.univ ∧
        ∀ j ∈ S_R, (fR (ωR.1 (cR z j)), gR (ωR.2 (cR z j))) ∈ T' j}
    have hpre_eq : Prod.mk z ⁻¹' E = A_L ×ˢ A_R := by
      ext ⟨ωL, ωR⟩
      simp only [Set.mem_preimage, E, Function.comp_apply, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, toSeqPair, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, F, splitSeq,
        Set.mem_prod, A_L, A_R, Set.mem_ofPred_eq, Set.mem_univ, true_and, S_L, S_R,
        Finset.mem_filter]
      constructor
      · intro h
        refine ⟨⟨by simpa using h 0 (Nat.zero_lt_succ N), fun j ⟨hjI, hzt⟩ ↦ ?_⟩,
            fun j ⟨hjI, hzf⟩ ↦ ?_⟩
        · have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hjI).1; omega
          simpa [hj0, hzt] using h j (Nat.lt_succ_of_le (Finset.mem_Icc.mp hjI).2)
        · have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hjI).1; omega
          simpa [hj0, hzf] using h j (Nat.lt_succ_of_le (Finset.mem_Icc.mp hjI).2)
      · rintro ⟨⟨h0, hL⟩, hR⟩ j hjN
        by_cases hj0 : j = 0
        · subst hj0; simpa using h0
        · have hjI : j ∈ I₁ := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, by omega⟩
          cases hzj : z j <;> [simpa [hj0, hzj] using hR j ⟨hjI, hzj⟩;
            simpa [hj0, hzj] using hL j ⟨hjI, hzj⟩]
    have hAL_meas : recProbMeasure p A_L = μ₀ (T' 0) * ∏ j ∈ S_L, μL (T' j) :=
      recProbMeasure_thinning_cyl
        (fun j hj ↦ one_le_countBool (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          (Finset.mem_filter.mp hj).2)
        (fun a ha b hb h ↦ (strictMonoOn_countBool true z).injOn
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, (Finset.mem_filter.mp hb).2⟩ h)
        (hfL.prodMap measurable_id) (hT' 0) hT' hphiL_map
    have hAR_meas : recProbMeasure q A_R = ∏ j ∈ S_R, μR (T' j) := by
      have h : recProbMeasure q A_R =
          (unitUniformMeasure.prod (bernoulliMeasure true false q)) Set.univ *
            ∏ j ∈ S_R, μR (T' j) :=
        recProbMeasure_thinning_cyl
          (fun j hj ↦ one_le_countBool (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            (Finset.mem_filter.mp hj).2)
          (fun a ha b hb h ↦ (strictMonoOn_countBool false z).injOn
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, (Finset.mem_filter.mp hb).2⟩ h)
          (hfR.prodMap (measurable_from_top : Measurable gR)) MeasurableSet.univ hT' hphiR_map
      simpa [measure_univ] using h
    dsimp only [sliceMeas]
    rw [hpre_eq, Measure.prod_prod, hAL_meas, hAR_meas, mul_assoc]
    congr 1; congr 1
    · exact (prod_ite_eq_prod_filter z' z true (fun j ↦ μL (T' j))
        (fun j hj ↦ by dsimp only [z, zExt]; simp only [hj, ↓reduceDIte])).symm
    · exact (prod_ite_eq_prod_filter z' z false (fun j ↦ μR (T' j))
        (fun j hj ↦ by dsimp only [z, zExt]; simp only [hj, ↓reduceDIte])).symm
  simp_rw [hslice_val]
  have hsum_eq : (∑ z' : I₁ → Bool, μ₀ (T' 0) * ((∏ i : I₁, if z' i = true then μL (T' i) else 1) *
        (∏ i : I₁, if z' i = false then μR (T' i) else 1)) *
        ∏ i : I₁, bernoulliMeasure true false u {z' i}) =
      μ₀ (T' 0) * ∑ z' : I₁ → Bool, ∏ i : I₁,
        (if z' i = true then ENNReal.ofReal (u : ℝ) * μL (T' i)
        else ENNReal.ofReal (1 - (u : ℝ)) * μR (T' i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hzi : z' i
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [bernoulliMeasure_apply_of_notMem_of_mem u (measurableSet_singleton false)
        (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq, mul_comm]
    · simp only [Bool.true_eq_false, ↓reduceIte, mul_one]
      rw [bernoulliMeasure_apply_of_mem_of_notMem u (measurableSet_singleton true)
        (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, mul_comm]
  rw [hsum_eq, ← Fintype.prod_sum (fun (i : I₁) (b : Bool) ↦
    if b = true then ENNReal.ofReal (u : ℝ) * μL (T' i)
    else ENNReal.ofReal (1 - (u : ℝ)) * μR (T' i))]
  have hbool : ∀ i : I₁,
      (∑ b : Bool, if b = true then ENNReal.ofReal (u : ℝ) * μL (T' i)
        else ENNReal.ofReal (1 - (u : ℝ)) * μR (T' i)) = μ₀ (T' i) := fun i ↦ by
    rw [Fintype.sum_bool]; simpa [add_comm] using hmix i.val
  simp_rw [hbool, Finset.prod_coe_sort I₁ (fun i ↦ μ₀ (T' i))]
  rw [Finset.prod_range_succ' (fun j ↦ μ₀ (T' j)) N, mul_comm (μ₀ (T' 0))]
  congr 1
  exact Finset.prod_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by simpa using Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

theorem unitUniformMeasure_split (u : unitInterval) :
    ENNReal.ofReal (u : ℝ) • unitUniformMeasure.map (fun x ↦ (u : ℝ) * x) +
      ENNReal.ofReal (1 - (u : ℝ)) •
        unitUniformMeasure.map (fun x ↦ (u : ℝ) + (1 - (u : ℝ)) * x) =
      unitUniformMeasure := by
  have hL : ENNReal.ofReal (u : ℝ) • unitUniformMeasure.map (fun x ↦ (u : ℝ) * x) =
      volume.restrict (Set.Ico 0 (u : ℝ)) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc]
    simpa [add_zero, zero_add] using smul_map_unitUniformMeasure_affine u.2.1 0
  have hR : ENNReal.ofReal (1 - (u : ℝ)) •
        unitUniformMeasure.map (fun x ↦ (u : ℝ) + (1 - (u : ℝ)) * x) =
      volume.restrict (Set.Icc (u : ℝ) 1) := by
    rw [show (fun x : ℝ ↦ (u : ℝ) + (1 - (u : ℝ)) * x) =
      fun x ↦ (1 - (u : ℝ)) * x + (u : ℝ) from by ext x; ring]
    simpa [add_sub_cancel] using
      smul_map_unitUniformMeasure_affine (unitInterval.one_sub_nonneg u) (u : ℝ)
  have hdisj : Disjoint (Set.Ico 0 (u : ℝ)) (Set.Icc (u : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have hunion : Set.Ico 0 (u : ℝ) ∪ Set.Icc (u : ℝ) 1 = Set.Icc 0 1 := by
    ext x; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro (⟨h0, hu⟩ | ⟨hu, h1⟩)
      · exact ⟨h0, hu.le.trans u.2.2⟩
      · exact ⟨u.2.1.trans hu, h1⟩
    · intro ⟨h0, h1⟩
      exact (lt_or_ge x (u : ℝ)).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩)
  rw [hL, hR, ← Measure.restrict_union' hdisj measurableSet_Ico, hunion, unitUniformMeasure_def]

theorem unitUniformMeasure_split_rev (u : unitInterval) :
    ENNReal.ofReal (u : ℝ) • unitUniformMeasure.map (fun x ↦ (u : ℝ) * x) +
      ENNReal.ofReal (1 - (u : ℝ)) •
        unitUniformMeasure.map (fun x ↦ 1 - (1 - (u : ℝ)) * x) =
      unitUniformMeasure := by
  have hcomp : (fun x : ℝ ↦ 1 - (1 - (u : ℝ)) * x) =
      (fun x : ℝ ↦ (u : ℝ) + (1 - (u : ℝ)) * x) ∘ (fun x ↦ 1 - x) := by
    ext x; dsimp; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), Permuton.unitUniformMeasure_map_one_sub]
  exact unitUniformMeasure_split u

theorem map_not_bernoulliMeasure (p : unitInterval) :
    (bernoulliMeasure true false (σ p)).map Bool.not = bernoulliMeasure true false p := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.map_apply (measurable_from_top : Measurable Bool.not) (measurableSet_singleton b)]
  cases b
  · rw [show Bool.not ⁻¹' {false} = {true} from by ext x; cases x <;> simp,
      bernoulliMeasure_apply_of_mem_of_notMem (σ p) (measurableSet_singleton true)
        (by simp) (by simp),
      bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) (by simp)]
  · rw [show Bool.not ⁻¹' {true} = {false} from by ext x; cases x <;> simp,
      bernoulliMeasure_apply_of_notMem_of_mem (σ p) (measurableSet_singleton false)
        (by simp) (by simp),
      bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
        (by simp) (by simp),
      unitInterval.symm_symm]

theorem measurable_prependSeq :
    Measurable (fun q : (ℝ × Bool) × ΩSeq ↦ prependSeq q.1.1 q.1.2 q.2) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

theorem map_prependSeq_eq_recProbMeasure (p : unitInterval) :
    ((unitUniformMeasure.prod (bernoulliMeasure true false p)).prod (recProbMeasure p)).map
      (fun q ↦ prependSeq q.1.1 q.1.2 q.2) = recProbMeasure p := by
  let F : (ℝ × Bool) × ΩSeq → ΩSeq := fun q ↦ prependSeq q.1.1 q.1.2 q.2
  apply toSeqPair.measurableEmbedding.map_injective
  rw [Measure.map_map toSeqPair.measurable measurable_prependSeq, map_toSeqPair_recProbMeasure]
  refine Measure.eq_infinitePi
    (fun _ : ℕ ↦ unitUniformMeasure.prod (bernoulliMeasure true false p)) fun s T hT ↦ ?_
  let N : ℕ := max 1 (s.sup id)
  let T' : ℕ → Set (ℝ × Bool) := fun i ↦ if i ∈ s then T i else Set.univ
  have hT' : ∀ i, MeasurableSet (T' i) := fun i ↦ by by_cases hi : i ∈ s <;> simp [T', hi, hT i]
  obtain ⟨hpi_eq, hprod_eq⟩ := pi_range_subset_eq s N
    (fun i hi ↦ Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right _ _))) T
    (unitUniformMeasure.prod (bernoulliMeasure true false p))
  let T'' : ℕ → Set (ℝ × Bool) := fun k ↦ if k = 0 then T' 0 else T' (k + 1)
  have hT'' : ∀ k, MeasurableSet (T'' k) := fun k ↦ by dsimp only [T'']; split_ifs <;> exact hT' _
  have hpre : (toSeqPair ∘ F) ⁻¹' Set.pi (↑(Finset.range (N + 1))) T' =
      T' 1 ×ˢ (toSeqPair ⁻¹' Set.pi (↑(Finset.range N)) T'') := by
    ext ⟨⟨u, b⟩, ω⟩
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, toSeqPair, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, F, prependSeq,
      Set.mem_prod, T'']
    constructor
    · intro h
      refine ⟨by simpa using h 1 (by omega), fun k hk ↦ ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; simpa using h 0 (by omega)
      · simpa [hk0, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega] using h (k + 1) (by omega)
    · rintro ⟨h1, hrest⟩ j hj
      by_cases hj0 : j = 0
      · subst hj0; simpa using hrest 0 (by omega)
      · by_cases hj1 : j = 1
        · subst hj1; simpa using h1
        · have hj1' : j - 1 ≠ 0 := by omega
          have hj_eq : j - 1 + 1 = j := by omega
          have hmem := hrest (j - 1) (by omega)
          simpa [hj0, hj1, hj1', hj_eq] using hmem
  rw [hpi_eq, hprod_eq, Measure.map_apply (toSeqPair.measurable.comp measurable_prependSeq)
      (MeasurableSet.pi (Finset.range (N + 1)).countable_toSet fun i _ ↦ hT' i),
    hpre, Measure.prod_prod, ← Measure.map_apply toSeqPair.measurable
      (MeasurableSet.pi (Finset.range N).countable_toSet fun i _ ↦ hT'' i),
    map_toSeqPair_recProbMeasure, Measure.infinitePi_pi _ fun i _ ↦ hT'' i]
  let μ₀ := unitUniformMeasure.prod (bernoulliMeasure true false p)
  have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel (le_max_left 1 _)).symm
  rw [hN, Finset.prod_range_succ' (fun k ↦ μ₀ (T'' k)) (N - 1),
    Finset.prod_range_succ' (fun j ↦ μ₀ (T' j)) ((N - 1) + 1),
    Finset.prod_range_succ' (fun j ↦ μ₀ (T' (j + 1))) (N - 1),
    Finset.prod_congr rfl fun k (_ : k ∈ Finset.range (N - 1)) ↦ show μ₀ (T'' (k + 1)) =
      μ₀ (T' (k + 1 + 1)) from by simp [T''],
    show T'' 0 = T' 0 from rfl]
  ring

private lemma ae_frequently_eq_bernoulli (u : unitInterval) (b : Bool)
    (hlt : bernoulliMeasure true false u {!b} < 1) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u),
      ∀ k : ℕ, ∃ j : ℕ, max 1 k ≤ j ∧ z j = b := by
  let μZ := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u
  let Bad : ℕ → Set (ℕ → Bool) := fun k ↦ ⋂ m : ℕ, Set.pi (Finset.Ico (max 1 k) (max 1 k + m))
    fun _ ↦ {!b}
  have hsub : {z : ℕ → Bool | ¬ ∀ k : ℕ, ∃ j : ℕ, max 1 k ≤ j ∧ z j = b} ⊆ ⋃ k : ℕ, Bad k := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hz
    obtain ⟨k, hk⟩ := hz
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iInter.mpr fun m i hi ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_Ico] at hi
    cases hzi : z i <;> cases hb : b <;> simp_all
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) fun m ↦ ?_) bot_le
  have hm := measure_mono (Set.iInter_subset (fun n ↦
    Set.pi (↑(Finset.Ico (max 1 k) (max 1 k + n))) fun _ ↦ {!b}) m) (μ := μZ)
  rwa [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton (!b)),
    Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left] at hm

private lemma ae_tendsto_countBool {u : unitInterval} (b : Bool)
    (hb : bernoulliMeasure true false u {!b} < 1) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u),
      Tendsto (countBool b z) atTop atTop := by
  refine (ae_frequently_eq_bernoulli u b hb).mono fun z hz ↦ ?_
  rw [tendsto_atTop_atTop]; intro m; induction m with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨j₀, hj₀⟩ := ih
    obtain ⟨j₁, hj₁_ge, hj₁_b⟩ := hz (j₀ + 1)
    have hj₁_pos : 1 ≤ j₁ := (le_max_left 1 (j₀ + 1)).trans hj₁_ge
    have hj₀_le : j₀ ≤ j₁ - 1 := by have := (le_max_right 1 (j₀ + 1)).trans hj₁_ge; omega
    refine ⟨j₁, fun n hn ↦ ?_⟩
    have hstep := countBool_succ b z (j₁ - 1)
    rw [show j₁ - 1 + 1 = j₁ from by omega, ite_eq_left_iff.mpr fun h ↦ absurd hj₁_b h] at hstep
    exact (show m + 1 ≤ countBool b z j₁ by have := hj₀ (j₁ - 1) hj₀_le; omega).trans
      (monotone_countBool b z hn)

private lemma ae_tendsto_cL {u : unitInterval} (hu0 : 0 < (u : ℝ)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u),
      Tendsto (cL z) atTop atTop := by
  refine ae_tendsto_countBool true ?_
  rw [Bool.not_true, bernoulliMeasure_apply_of_notMem_of_mem u (measurableSet_singleton false)
    (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]
  exact ENNReal.ofReal_lt_one.mpr (by linarith)

private lemma ae_tendsto_cR {u : unitInterval} (hu1 : (u : ℝ) < 1) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u),
      Tendsto (cR z) atTop atTop := by
  refine ae_tendsto_countBool false ?_
  rw [Bool.not_false, bernoulliMeasure_apply_of_mem_of_notMem u (measurableSet_singleton true)
    (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  exact ENNReal.ofReal_lt_one.mpr hu1

theorem ae_unitUniformMeasure_ne (a : ℝ) : ∀ᵐ y ∂unitUniformMeasure, y ≠ a := by
  rw [unitUniformMeasure_def]
  exact ae_restrict_of_ae ((volume : Measure ℝ).ae_ne a)

theorem ae_mem_Ioo_unitInterval : ∀ᵐ v : I ∂volume, (v : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x : ℝ ∂unitUniformMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure, ae_unitUniformMeasure_ne 0,
      ae_unitUniformMeasure_ne 1] with x hx hx0 hx1
    exact ⟨lt_of_le_of_ne hx.1 hx0.symm, lt_of_le_of_ne hx.2 hx1⟩
  rw [unitUniformMeasure_def] at h1
  exact unitInterval.measurePreserving_coe.quasiMeasurePreserving.ae h1

/-- Threshold Bernoulli selector sequence `zOf u w j = decide (w j ≤ u)`. -/
def zOf (u : ℝ) (w : ℕ → ℝ) (j : ℕ) : Bool := decide (w j ≤ u)

theorem measurable_zOf : Measurable (fun q : ℝ × (ℕ → ℝ) ↦ zOf q.1 q.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun q : ℝ × (ℕ → ℝ) ↦ zOf q.1 q.2 j) =
      fun q ↦ if q.2 j ≤ q.1 then true else false := by
    ext q; by_cases h : q.2 j ≤ q.1 <;> simp [zOf, h]
  rw [heq]
  have hle : MeasurableSet {q : ℝ × (ℕ → ℝ) | q.2 j ≤ q.1} :=
    measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst
  exact Measurable.ite hle measurable_const measurable_const

private lemma map_zOf_infinitePi (u : unitInterval) :
    (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).map (zOf (u : ℝ)) =
      Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false u := by
  have hm : ∀ i : ℕ, Measurable (fun x : ℝ ↦ decide (x ≤ (u : ℝ))) := fun _ ↦ by
    have heq : (fun x : ℝ ↦ decide (x ≤ (u : ℝ))) =
        fun x ↦ if x ≤ (u : ℝ) then true else false := by
      ext x; by_cases h : x ≤ (u : ℝ) <;> simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  have hfun : zOf (u : ℝ) = fun (w : ℕ → ℝ) (i : ℕ) ↦ decide (w i ≤ (u : ℝ)) := rfl
  rw [hfun]
  refine (Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ unitUniformMeasure) hm).trans ?_
  congr 1; funext _
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.map_apply (hm 0) (measurableSet_singleton b)]
  cases b
  · rw [show (fun x : ℝ ↦ decide (x ≤ (u : ℝ))) ⁻¹' {false} = Set.Ioi (u : ℝ) from by ext x; simp,
      bernoulliMeasure_apply_of_notMem_of_mem u (measurableSet_singleton false)
        (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioi,
      show Set.Ioi (u : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (u : ℝ) 1 from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, u.2.1.trans h1.le, h2⟩⟩,
      Real.volume_Ioc]
  · rw [show (fun x : ℝ ↦ decide (x ≤ (u : ℝ))) ⁻¹' {true} = Set.Iic (u : ℝ) from by ext x; simp,
      bernoulliMeasure_apply_of_mem_of_notMem u (measurableSet_singleton true)
        (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic (u : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (u : ℝ) from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans u.2.2⟩⟩,
      Real.volume_Icc, sub_zero]

theorem map_prod_zOf_splitSeq {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (v : X → unitInterval) (hv : Measurable v) {p q : unitInterval}
    {fL fR : ℝ → ℝ → ℝ} (hfL : Measurable (Function.uncurry fL))
    (hfR : Measurable (Function.uncurry fR)) (gR : Bool → Bool)
    (hf : ∀ u : unitInterval, ENNReal.ofReal (u : ℝ) • unitUniformMeasure.map (fL (u : ℝ)) +
      ENNReal.ofReal (1 - (u : ℝ)) • unitUniformMeasure.map (fR (u : ℝ)) = unitUniformMeasure)
    (hg : (bernoulliMeasure true false q).map gR = bernoulliMeasure true false p) :
    (μX.prod ((Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
        ((recProbMeasure p).prod (recProbMeasure q)))).map
      (fun r : X × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) ↦
        (r.1, splitSeq (fL (v r.1 : ℝ)) (fR (v r.1 : ℝ)) gR
          (zOf (v r.1 : ℝ) r.2.1) r.2.2.1 r.2.2.2)) =
      μX.prod (recProbMeasure p) := by
  let F : X × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) → X × ΩSeq := fun r ↦
    (r.1, splitSeq (fL (v r.1 : ℝ)) (fR (v r.1 : ℝ)) gR
      (zOf (v r.1 : ℝ) r.2.1) r.2.2.1 r.2.2.2)
  have hF : Measurable F := measurable_fst.prodMk <|
    (measurable_splitSeq hfL hfR gR).comp
      (((continuous_subtype_val.measurable.comp (hv.comp measurable_fst)).prodMk
        (measurable_zOf.comp ((continuous_subtype_val.measurable.comp
          (hv.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd))
  ext E hE
  rw [Measure.map_apply hF hE, Measure.prod_apply (hE.preimage hF), Measure.prod_apply hE]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  let u := v x
  let τ : (ℕ → ℝ) × (ΩSeq × ΩSeq) → ΩSeq :=
    fun t ↦ splitSeq (fL (u : ℝ)) (fR (u : ℝ)) gR (zOf (u : ℝ) t.1) t.2.1 t.2.2
  have hz_meas : Measurable (zOf (u : ℝ)) :=
    measurable_zOf.comp (measurable_const.prodMk measurable_id)
  have hsplit : Measurable (fun w : (ℕ → Bool) × (ΩSeq × ΩSeq) ↦
      splitSeq (fL (u : ℝ)) (fR (u : ℝ)) gR w.1 w.2.1 w.2.2) :=
    (measurable_splitSeq hfL hfR gR).comp
      (((measurable_const (a := (u : ℝ))).prodMk measurable_fst).prodMk measurable_snd)
  have hτ_meas : Measurable τ := hsplit.comp (hz_meas.prodMap measurable_id)
  have hfL_u : Measurable (fL (u : ℝ)) := hfL.comp (measurable_const.prodMk measurable_id)
  have hfR_u : Measurable (fR (u : ℝ)) := hfR.comp (measurable_const.prodMk measurable_id)
  have hτ_map : ((Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
      ((recProbMeasure p).prod (recProbMeasure q))).map τ = recProbMeasure p := by
    rw [show τ = (fun w : (ℕ → Bool) × (ΩSeq × ΩSeq) ↦
        splitSeq (fL (u : ℝ)) (fR (u : ℝ)) gR w.1 w.2.1 w.2.2) ∘
        Prod.map (zOf (u : ℝ)) _root_.id from rfl,
      ← Measure.map_map hsplit (hz_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hz_meas measurable_id, Measure.map_id,
      map_zOf_infinitePi u, map_splitSeq_eq_recProbMeasure hfL_u hfR_u gR (hf u) hg]
  change ((Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
      ((recProbMeasure p).prod (recProbMeasure q))) (τ ⁻¹' (Prod.mk x ⁻¹' E)) =
    (recProbMeasure p) (Prod.mk x ⁻¹' E)
  rw [← Measure.map_apply hτ_meas (hE.preimage measurable_prodMk_left), hτ_map]

theorem ae_tendsto_cL_cR_zOf {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (v : X → unitInterval) (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂μX, (v x : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {p q : unitInterval} :
    ∀ᵐ r : X × ((ℕ → ℝ) × (ΩSeq × ΩSeq))
      ∂(μX.prod ((Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
        ((recProbMeasure p).prod (recProbMeasure q)))),
      Tendsto (cL (zOf (v r.1 : ℝ) r.2.1)) atTop atTop ∧
        Tendsto (cR (zOf (v r.1 : ℝ) r.2.1)) atTop atTop := by
  let μT := (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
    ((recProbMeasure p).prod (recProbMeasure q))
  have hmeas_c : ∀ b : Bool,
      MeasurableSet {z : ℕ → Bool | Tendsto (countBool b z) atTop atTop} := by
    intro b
    have heq : {z : ℕ → Bool | Tendsto (countBool b z) atTop atTop} =
        ⋂ m : ℕ, ⋃ j : ℕ, {z : ℕ → Bool | m ≤ countBool b z j} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h m ↦ (h.eventually (eventually_ge_atTop m)).exists, fun h ↦
        tendsto_atTop_atTop.mpr fun m ↦ let ⟨j, hj⟩ := h m;
          ⟨j, fun _ hn ↦ hj.trans (monotone_countBool b z hn)⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun j ↦
      measurableSet_le measurable_const (measurable_countBool b j)
  let S_L : Set (ℕ → Bool) := {z | Tendsto (cL z) atTop atTop}
  let S_R : Set (ℕ → Bool) := {z | Tendsto (cR z) atTop atTop}
  have hSL : MeasurableSet S_L := hmeas_c true
  have hSR : MeasurableSet S_R := hmeas_c false
  let Bad : Set (X × ((ℕ → ℝ) × (ΩSeq × ΩSeq))) :=
    {r | (v r.1 : ℝ) ∈ Set.Ioo 0 1 ∧ ¬ (zOf (v r.1 : ℝ) r.2.1 ∈ S_L ∩ S_R)}
  have hBad : MeasurableSet Bad :=
    (measurableSet_Ioo.preimage
      (continuous_subtype_val.measurable.comp (hv.comp measurable_fst))).inter
      ((hSL.inter hSR).preimage (measurable_zOf.comp ((continuous_subtype_val.measurable.comp
        (hv.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))).compl
  have hBad_null : (μX.prod μT) Bad = 0 := by
    rw [Measure.prod_apply hBad]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hBad).aemeasurable).mpr
      (hv_ae.mono fun x hx ↦ ?_)
    dsimp only
    have hpre : Prod.mk x ⁻¹' Bad = (zOf (v x : ℝ) ∘ Prod.fst) ⁻¹' (S_L ∩ S_R)ᶜ := by
      ext ⟨w, ωp⟩
      simp only [Bad, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, Function.comp_apply,
        hx, true_and]
    have hzm : Measurable (zOf (v x : ℝ)) :=
      measurable_zOf.comp (measurable_const.prodMk measurable_id)
    have hm1 : Measurable (zOf (v x : ℝ) ∘ Prod.fst : (ℕ → ℝ) × (ΩSeq × ΩSeq) → ℕ → Bool) :=
      hzm.comp measurable_fst
    rw [hpre, ← Measure.map_apply hm1 (hSL.inter hSR).compl, ← Measure.map_map hzm measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, map_zOf_infinitePi (v x)]
    exact ae_iff.mp ((ae_tendsto_cL hx.1).and (ae_tendsto_cR hx.2))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv_ae,
    ae_iff.mpr (by simpa using hBad_null : (μX.prod μT) {r | ¬ ¬ (r ∈ Bad)} = 0)]
    with r hr hnotBad
  by_contra hnot
  exact hnotBad ⟨hr, hnot⟩

end Papers.arxiv_2306_04278
