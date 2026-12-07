module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07039.ConvergenceRate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Intended-Domain Non-Vacuity Witness for Convergence Rate Theorems

Joint intended-domain witness verifying that all hypotheses of Theorem 3.5
(`lipschitzInterp_convergence_rate`, `limsup_iSup_lipschitzInterp_convergence_rate`),
Corollary 3.6 (`altLipschitzCeiling_convergence_rate`,
`altLipschitzFloor_convergence_rate`), and the asymmetric boundary-regression rate theorems
(`asymLipschitzCeiling_convergence_rate`, `asymLipschitzFloor_convergence_rate`) are jointly
satisfied on the unit hypercube `[0, 1]^d ⊂ PiLp p (Fin d → ℝ)` (`1 ≤ d`, `1 ≤ p`, `α ∈ (0, 1]`)
with uniform i.i.d. sampling, independent uniform noise on `[-1, 1]`, and a genuinely non-constant
snowflaked Lipschitz target function `f(x) = dist(toSnowflaking x, toSnowflaking 0)`.

## Main declarations

- `Papers.arxiv_2310_07039.convergenceRate_unitCube_nonvacuity`: joint existence of a
  probability space, independent uniform sampling on `[0, 1]^d`, independent uniform noise on
  `[-1, 1]`, and a non-constant snowflaked `1`-Lipschitz function satisfying every rate theorem
  in `ConvergenceRate.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking ofSnowflaking)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

section WitnessConstruction

private noncomputable def witnessCube (d : ℕ) (p : ℝ≥0∞) :
    Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

private lemma measurableSet_witnessCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MeasurableSet (witnessCube d p) :=
  (hasRegularBallGeom_unitCube d p).1.isClosed.measurableSet

private lemma haarPiLp_witnessCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    haarPiLp p d (witnessCube d p) = 1 := by
  have hm := measurableSet_witnessCube d p
  have hpre : (WithLp.toLp p) ⁻¹' witnessCube d p =
      Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_preimage, witnessCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp p _) hm, hpre,
    MeasureTheory.volume_pi_pi]
  simp

private noncomputable def witnessSampleMeasure (d : ℕ) (p : ℝ≥0∞) :
    Measure (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  (haarPiLp p d).withDensity ((witnessCube d p).indicator fun _ ↦ (1 : ℝ≥0∞))

private lemma isProbabilityMeasure_witnessSampleMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsProbabilityMeasure (witnessSampleMeasure d p) := by
  refine ⟨?_⟩
  have hm := measurableSet_witnessCube d p
  rw [witnessSampleMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator hm, setLIntegral_const, one_mul, haarPiLp_witnessCube]

private noncomputable def witnessNoiseMeasure : Measure ℝ :=
  volume.withDensity ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))

private lemma isProbabilityMeasure_witnessNoiseMeasure :
    IsProbabilityMeasure witnessNoiseMeasure := by
  refine ⟨?_⟩
  rw [witnessNoiseMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma indepFun_fst_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have h1 : (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) = A ×ˢ B := rfl
  have h2 : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' A = A ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  have h3 : (Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' B = Set.univ ×ˢ B := by ext ⟨x, y⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, mul_one, one_mul]

private lemma iIndepFun_eval_infinitePi_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure (ℕ → Ω₁)} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂]
    (hP₁ : iIndepFun (fun k (w : ℕ → Ω₁) ↦ w k) P₁) :
    iIndepFun (fun k (ω : (ℕ → Ω₁) × Ω₂) ↦ ω.1 k) (P₁.prod P₂) := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap_fst : Measure.map (Prod.fst : (ℕ → Ω₁) × Ω₂ → ℕ → Ω₁) (P₁.prod P₂) = P₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmeas_int : MeasurableSet (⋂ i ∈ S, (fun w : ℕ → Ω₁ ↦ w i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  have hpre_int : (⋂ i ∈ S, (fun ω : (ℕ → Ω₁) × Ω₂ ↦ ω.1 i) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, (fun w : ℕ → Ω₁ ↦ w i) ⁻¹' sets i) := by
    ext ω
    simp
  have hpre_single : ∀ i ∈ S, (fun ω : (ℕ → Ω₁) × Ω₂ ↦ ω.1 i) ⁻¹' sets i =
      Prod.fst ⁻¹' ((fun w : ℕ → Ω₁ ↦ w i) ⁻¹' sets i) := fun _ _ ↦ rfl
  rw [hpre_int, ← Measure.map_apply measurable_fst hmeas_int, hmap_fst]
  have hind := hP₁.meas_biInter (S := S) (s := fun i ↦ (fun w : ℕ → Ω₁ ↦ w i) ⁻¹' sets i)
    (fun i hi ↦ ⟨sets i, hsets i hi, rfl⟩)
  rw [hind]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre_single i hi, ← Measure.map_apply measurable_fst ((measurable_pi_apply i) (hsets i hi)),
    hmap_fst]

private lemma iIndepFun_eval_infinitePi_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure (ℕ → Ω₂)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₂ : iIndepFun (fun k (w : ℕ → Ω₂) ↦ w k) P₂) :
    iIndepFun (fun k (ω : Ω₁ × (ℕ → Ω₂)) ↦ ω.2 k) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap_snd : Measure.map (Prod.snd : Ω₁ × (ℕ → Ω₂) → ℕ → Ω₂) (P₁.prod P₂) = P₂ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmeas_int : MeasurableSet (⋂ i ∈ S, (fun w : ℕ → Ω₂ ↦ w i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  have hpre_int : (⋂ i ∈ S, (fun ω : Ω₁ × (ℕ → Ω₂) ↦ ω.2 i) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, (fun w : ℕ → Ω₂ ↦ w i) ⁻¹' sets i) := by
    ext ω
    simp
  have hpre_single : ∀ i ∈ S, (fun ω : Ω₁ × (ℕ → Ω₂) ↦ ω.2 i) ⁻¹' sets i =
      Prod.snd ⁻¹' ((fun w : ℕ → Ω₂ ↦ w i) ⁻¹' sets i) := fun _ _ ↦ rfl
  rw [hpre_int, ← Measure.map_apply measurable_snd hmeas_int, hmap_snd]
  have hind := hP₂.meas_biInter (S := S) (s := fun i ↦ (fun w : ℕ → Ω₂ ↦ w i) ⁻¹' sets i)
    (fun i hi ↦ ⟨sets i, hsets i hi, rfl⟩)
  rw [hind]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre_single i hi, ← Measure.map_apply measurable_snd ((measurable_pi_apply i) (hsets i hi)),
    hmap_snd]

end WitnessConstruction

section JointWitness

/-- Joint intended-domain non-vacuity check for `lipschitzInterp_convergence_rate`,
`limsup_iSup_lipschitzInterp_convergence_rate`, `altLipschitzCeiling_convergence_rate`,
`altLipschitzFloor_convergence_rate`, `asymLipschitzCeiling_convergence_rate`, and
`asymLipschitzFloor_convergence_rate`: on the unit hypercube `𝓧 = [0, 1]^d` in
`PiLp p (Fin d → ℝ)` (`1 ≤ d`, `1 ≤ p`, `α ∈ (0, 1]`), with i.i.d. uniform sampling on `𝓧`,
independent i.i.d. uniform noise on `[-1, 1]`, and the non-constant snowflaked `1`-Lipschitz
target function `f x = dist (toSnowflaking x) (toSnowflaking 0)`, all hypotheses and all six
uniform rate conclusions hold simultaneously. -/
theorem convergenceRate_unitCube_nonvacuity (d : ℕ) (hd : 1 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (e : ℕ → Ω → ℝ)
      (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
      let 𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
        {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
      IsProbabilityMeasure P ∧
      HasRegularBallGeom 𝓧 ∧
      HasBoundedBelowDensity s P 𝓧 ∧
      IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P ∧
      IsBoundaryNoise e P 1 1 ∧
      LipschitzOnWith (1 : ℝ≥0) (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) ∧
      ((0 : PiLp p (fun _ : Fin d ↦ ℝ)) ∈ 𝓧 ∧ f 0 = 0 ∧ ∃ x₁ ∈ 𝓧, 0 < f x₁) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
            |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ g (s i ω) + e i ω) 1
              (toSnowflaking x) - g x|) '' 𝓧) ∂P ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop
            (fun n ↦ ⨆ g : {g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
                LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
                  (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
                (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
                  |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
                    (Finset.range (n + 1)) (rangeSucc_nonempty n)
                    (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ g.1 (s i ω) + e i ω) 1
                    (toSnowflaking x) - g.1 x|) '' 𝓧) ∂P) ∧
          Filter.limsup (fun n ↦ ⨆ g : {g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
              LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
                (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
              (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
                |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
                  (Finset.range (n + 1)) (rangeSucc_nonempty n)
                  (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ g.1 (s i ω) + e i ω) 1
                  (toSnowflaking x) - g.1 x|) '' 𝓧) ∂P) atTop ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
            |altLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ g (s i ω) + e i ω) 1 1
              (toSnowflaking x) - g x|) '' 𝓧) ∂P ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
            |altLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ g (s i ω) + e i ω) 1 1
              (toSnowflaking x) - g x|) '' 𝓧) ∂P ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop,
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
            |asymLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) 1 (-1)
              (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop,
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, sSup ((fun x ↦
            |asymLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) 1 1
              (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C) := by
  have hμs : IsProbabilityMeasure (witnessSampleMeasure d p) :=
    isProbabilityMeasure_witnessSampleMeasure d p
  have hμe : IsProbabilityMeasure witnessNoiseMeasure :=
    isProbabilityMeasure_witnessNoiseMeasure
  let P₁ : Measure (ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) :=
    Measure.infinitePi fun _ ↦ witnessSampleMeasure d p
  let P₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ witnessNoiseMeasure
  let P : Measure ((ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) × (ℕ → ℝ)) := P₁.prod P₂
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hP₂ : IsProbabilityMeasure P₂ := inferInstance
  have hP : IsProbabilityMeasure P := inferInstance
  let s : ℕ → ((ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) × (ℕ → ℝ)) →
      PiLp p (fun _ : Fin d ↦ ℝ) := fun k ω ↦ ω.1 k
  let e : ℕ → ((ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) × (ℕ → ℝ)) → ℝ := fun k ω ↦ ω.2 k
  let f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ := fun x ↦
    dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking 0)
  have hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P :=
    indepFun_fst_snd_prod P₁ P₂
  have hindep_s : iIndepFun s P :=
    iIndepFun_eval_infinitePi_fst (TauCeti.Probability.iIndepFun_eval_infinitePi
      fun _ ↦ witnessSampleMeasure d p)
  have hindep_e : iIndepFun e P :=
    iIndepFun_eval_infinitePi_snd (TauCeti.Probability.iIndepFun_eval_infinitePi
      fun _ ↦ witnessNoiseMeasure)
  have hs_meas : ∀ k, Measurable (s k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have he_meas : ∀ k, Measurable (e k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hmap_s : ∀ k, Measure.map (s k) P = witnessSampleMeasure d p := fun k ↦ by
    have hcomp : s k = (fun w : ℕ → PiLp p (fun _ : Fin d ↦ ℝ) ↦ w k) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_fst]
    have hfst : Measure.map (Prod.fst :
        (ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) × (ℕ → ℝ) → _) P = P₁ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [hfst, Measure.infinitePi_map_eval]
  have hmap_e : ∀ k, Measure.map (e k) P = witnessNoiseMeasure := fun k ↦ by
    have hcomp : e k = (fun w : ℕ → ℝ ↦ w k) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_snd]
    have hsnd : Measure.map (Prod.snd :
        (ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) × (ℕ → ℝ) → _) P = P₂ := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [hsnd, Measure.infinitePi_map_eval]
  have hreg : HasRegularBallGeom (witnessCube d p) := hasRegularBallGeom_unitCube d p
  have hs_dens : HasBoundedBelowDensity s P (witnessCube d p) := by
    refine ⟨hP, hindep_s, fun k₁ k₂ ↦ ⟨(hs_meas k₁).aemeasurable, (hs_meas k₂).aemeasurable,
      (hmap_s k₁).trans (hmap_s k₂).symm⟩, fun k ↦ ?_, 1, one_pos,
      (witnessCube d p).indicator fun _ ↦ (1 : ℝ≥0∞),
      measurable_const.indicator (measurableSet_witnessCube d p), fun x hx ↦ ?_, hmap_s⟩
    · rw [ae_iff]
      have hpre : {ω | ¬ s k ω ∈ witnessCube d p} = s k ⁻¹' (witnessCube d p)ᶜ := rfl
      rw [hpre, ← Measure.map_apply (hs_meas k) (measurableSet_witnessCube d p).compl, hmap_s k,
        witnessSampleMeasure, withDensity_apply _ (measurableSet_witnessCube d p).compl]
      exact le_antisymm
        ((setLIntegral_mono' (measurableSet_witnessCube d p).compl fun x hx ↦
          (Set.indicator_of_notMem hx _).le).trans (by simp))
        bot_le
    · rw [Set.indicator_of_mem hx, ENNReal.ofReal_one]
  have hbnd : IsBoundaryNoise e P 1 1 :=
    isBoundaryNoise_of_uniform one_pos hindep_e he_meas fun k ↦ by
      rw [hmap_e k]
      simp [witnessNoiseMeasure, one_div]
  have hf_lip : LipschitzOnWith (1 : ℝ≥0) (f ∘ ofSnowflaking)
      (toSnowflaking '' witnessCube d p :
        Set (Metric.Snowflaking _ α hα₀ hα₁)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u _ v _
    simp only [Function.comp_def, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_dist_sub_le u v (toSnowflaking 0)
  have hf_nonconst : (0 : PiLp p (fun _ : Fin d ↦ ℝ)) ∈ witnessCube d p ∧
      f 0 = 0 ∧ ∃ x₁ ∈ witnessCube d p, 0 < f x₁ := by
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_,
      WithLp.toLp p (fun _ : Fin d ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    · simp [f, Real.zero_rpow hα₀.ne']
    · simp only [f, Metric.Snowflaking.dist_toSnowflaking_toSnowflaking]
      refine Real.rpow_pos_of_pos (dist_pos.mpr fun h ↦ ?_) α
      have h0 := congrArg (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦ z ⟨0, hd⟩) h
      norm_num at h0
  have hr1 := lipschitzInterp_convergence_rate hα₀ hα₁ hreg hs_dens hindep_se hbnd
    (Lstar := (1 : ℝ≥0)) (L := 1) le_rfl
  have hr2 := limsup_iSup_lipschitzInterp_convergence_rate hα₀ hα₁ hreg hs_dens hindep_se hbnd
    (Lstar := (1 : ℝ≥0)) (L := 1) le_rfl
  have hr3 := altLipschitzCeiling_convergence_rate hα₀ hα₁ hreg hs_dens hindep_se hbnd
    (Lstar := (1 : ℝ≥0)) (L := 1) le_rfl
  have hr4 := altLipschitzFloor_convergence_rate hα₀ hα₁ hreg hs_dens hindep_se hbnd
    (Lstar := (1 : ℝ≥0)) (L := 1) le_rfl
  have hbnd' := hbnd
  obtain ⟨⟨_, -, hidist_e, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hbnd'
  obtain ⟨C5, hC5_nn, hC5_ev⟩ := asymLipschitzCeiling_convergence_rate hα₀ hα₁ hreg hs_dens
    hindep_se hindep_e hidist_e hη heps hγ hae_e (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) (Lstar := (1 : ℝ≥0)) (L := 1) le_rfl
  obtain ⟨C6, hC6_nn, hC6_ev⟩ := asymLipschitzFloor_convergence_rate hα₀ hα₁ hreg hs_dens
    hindep_se hindep_e hidist_e hη heps hγ hae_e (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) (Lstar := (1 : ℝ≥0)) (L := 1) le_rfl
  exact ⟨_, inferInstance, P, s, e, f, hP, hreg, hs_dens, hindep_se, hbnd, hf_lip,
    hf_nonconst, hr1, hr2, hr3, hr4,
    ⟨C5, hC5_nn, hC5_ev.mono fun _ hn ↦ hn f hf_lip⟩,
    ⟨C6, hC6_nn, hC6_ev.mono fun _ hn ↦ hn f hf_lip⟩⟩

end JointWitness

end Papers.arxiv_2310_07039
