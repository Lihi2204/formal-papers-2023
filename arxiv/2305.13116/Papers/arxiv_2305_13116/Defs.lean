module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Definitions and Basic Properties for Rate-Distortion-Perception with Side Information

This module formalizes the foundational definitions, induced joint code distributions,
conditional independence / Markov-chain identities, uniform integrability, achievability sets,
and single-letter regions for `arXiv:2305.13116v1` (Hamdi–Gündüz, *The
Rate-Distortion-Perception Trade-off with Side Information*), using standard Lean axioms.

## Main declarations

* `IsDistortionMeasure`, `seqDistortion`: nonnegative measurable distortion measures and
  $n$-letter average distortion.
* `msgCard`, `uniformFinMeasure`, `srcProdLaw`: codebook sizes $\lfloor 2^{nR} \rfloor$,
  uniform message/common-randomness measures, and i.i.d. product source laws $p_{X,Z}^{\otimes n}$.
* `DCode`, `EDCode`, `DCodeInf`, `EDCodeInf`, `CodeSample`, `codeJointLaw`, `dCodeLaw`,
  `edCodeLaw`, `dCodeInfLaw`, `edCodeInfLaw`: finite and infinite common-randomness codes and
  their induced joint distributions with marginal, independence, and Markov-chain properties.
* `IsDAchievableNearPerfect`, `IsDAchievablePerfect`, `IsEDAchievableNearPerfect`,
  `IsEDAchievablePerfect`, `IsDInfAchievableNearPerfect`, `IsDInfAchievablePerfect`,
  `IsEDInfAchievableNearPerfect`, `IsEDInfAchievablePerfect`, and `achievableSet*`:
  near-perfect and perfect realism achievability guarded via `ENNReal` Lebesgue integration.
* `IsUniformlyIntegrable`, `IsUniformlyIntegrable.setLIntegral_le`: uniform integrability of a
  distortion-marginal pair and universe-polymorphic small-event integral control.
* `InSingleLetterDomainD`, `InSingleLetterDomainED`, `singleLetterRegionDInf`,
  `singleLetterRegionEDInf`, `singleLetterRegionD`, `condIndepFun_iff_condMutualInfoRV_eq_zero`:
  single-letter domains and regions $\mathcal{D}_D, \mathcal{D}_{E\text{-}D},
  \mathcal{S}_{D,\infty}, \mathcal{S}_{E\text{-}D,\infty}, \mathcal{S}_D$.
* `exists_bool_inSingleLetterDomainD_and_ui_witness`: joint non-vacuity witness on `Bool`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u v

section Distortion
variable {𝓧 : Type*}

/-- The $n$-letter average distortion $d(x^n, y^n) = \frac{1}{n} \sum_{i=1}^n d(x_i, y_i)$. -/
def seqDistortion (d : 𝓧 → 𝓧 → ℝ) (n : ℕ) (x y : Fin n → 𝓧) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, d (x i) (y i)
theorem seqDistortion_def (d : 𝓧 → 𝓧 → ℝ) (n : ℕ) :
    seqDistortion d n = fun x y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, d (x i) (y i) := (rfl)
@[simp] theorem seqDistortion_apply (d : 𝓧 → 𝓧 → ℝ) (n : ℕ) (x y : Fin n → 𝓧) :
    seqDistortion d n x y = (n : ℝ)⁻¹ * ∑ i : Fin n, d (x i) (y i) := (rfl)

variable [MeasurableSpace 𝓧]

/-- A **distortion measure** on a measurable alphabet `𝓧` is a nonnegative measurable function
$d : \mathcal{X} \times \mathcal{X} \to [0, \infty)$. -/
def IsDistortionMeasure (d : 𝓧 → 𝓧 → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ Measurable (Function.uncurry d)
theorem isDistortionMeasure_iff (d : 𝓧 → 𝓧 → ℝ) :
    IsDistortionMeasure d ↔ (∀ x y, 0 ≤ d x y) ∧ Measurable (Function.uncurry d) := Iff.rfl
theorem IsDistortionMeasure.nonneg {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (x y : 𝓧) :
    0 ≤ d x y := hd.1 x y
theorem IsDistortionMeasure.measurable {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    Measurable (Function.uncurry d) := hd.2

theorem seqDistortion_nonneg {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d)
    (n : ℕ) (x y : Fin n → 𝓧) : 0 ≤ seqDistortion d n x y := by
  rw [seqDistortion_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hd.nonneg (x i) (y i))

theorem measurable_seqDistortion {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (n : ℕ) :
    Measurable (Function.uncurry (seqDistortion d n)) := by
  have hterm : ∀ i : Fin n, Measurable fun p : (Fin n → 𝓧) × (Fin n → 𝓧) ↦
      d (p.1 i) (p.2 i) := fun i ↦
    hd.measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd) :
        Measurable fun p : (Fin n → 𝓧) × (Fin n → 𝓧) ↦ (p.1 i, p.2 i))
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hterm i)
end Distortion

section CodebookAndProduct

/-- Message / common-randomness alphabet cardinality $\lfloor 2^{n R} \rfloor$. -/
def msgCard (n : ℕ) (R : ℝ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊
theorem msgCard_def (n : ℕ) (R : ℝ) : msgCard n R = ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ := (rfl)
theorem one_le_msgCard (n : ℕ) {R : ℝ} (hR : 0 ≤ R) : 1 ≤ msgCard n R := by
  rw [msgCard_def, Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
theorem pos_msgCard (n : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 < msgCard n R := one_le_msgCard n hR
theorem neZero_msgCard (n : ℕ) {R : ℝ} (hR : 0 ≤ R) : NeZero (msgCard n R) :=
  ⟨(pos_msgCard n hR).ne'⟩
theorem msgCard_mono (n : ℕ) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) : msgCard n R₁ ≤ msgCard n R₂ :=
  Nat.floor_mono <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

/-- Uniform probability measure on `Fin m` (equal to `0` if `m = 0`). -/
def uniformFinMeasure (m : ℕ) : Measure (Fin m) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin m))
theorem uniformFinMeasure_def (m : ℕ) :
    uniformFinMeasure m = Measure.uniformOfFinset (Finset.univ : Finset (Fin m)) := (rfl)
@[simp] theorem uniformFinMeasure_singleton (m : ℕ) (a : Fin m) :
    uniformFinMeasure m {a} = (m : ℝ≥0∞)⁻¹ := by simp [uniformFinMeasure_def]
theorem isProbabilityMeasure_uniformFinMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (uniformFinMeasure m) := by
  refine ⟨?_⟩; rw [uniformFinMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)
instance instIsProbabilityMeasure_uniformFinMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (uniformFinMeasure m) :=
  isProbabilityMeasure_uniformFinMeasure (Nat.pos_of_ne_zero (NeZero.ne m))
instance instIsZeroOrProbabilityMeasure_uniformFinMeasure (m : ℕ) :
    IsZeroOrProbabilityMeasure (uniformFinMeasure m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · refine ⟨Or.inl ?_⟩; rw [uniformFinMeasure_def, Measure.uniformOfFinset_apply]; simp
  · exact ⟨Or.inr (isProbabilityMeasure_uniformFinMeasure hm).measure_univ⟩
theorem uniformFinMeasure_map_up {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure ((uniformFinMeasure m).map (ULift.up : Fin m → ULift.{u} (Fin m))) := by
  have : IsProbabilityMeasure (uniformFinMeasure m) := isProbabilityMeasure_uniformFinMeasure hm
  exact ⟨by rw [Measure.map_apply measurable_up MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private def piPairEquiv (𝓧 𝓩 : Type*) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] (n : ℕ) :
    (Fin n → 𝓧 × 𝓩) ≃ᵐ (Fin n → 𝓧) × (Fin n → 𝓩) where
  toFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv w := by ext i <;> rfl
  right_inv p := by ext i <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

/-- I.i.d. product source law $p_{X,Z}^{\otimes n}$ on `(Fin n → 𝓧) × (Fin n → 𝓩)`. -/
def srcProdLaw {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (n : ℕ) : Measure ((Fin n → 𝓧) × (Fin n → 𝓩)) :=
  (Measure.pi fun _ : Fin n ↦ pXZ).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
theorem srcProdLaw_def {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (n : ℕ) :
    srcProdLaw pXZ n =
      (Measure.pi fun _ : Fin n ↦ pXZ).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2) := (rfl)
private lemma srcProdLaw_eq_map_piPairEquiv {𝓧 𝓩 : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] (pXZ : Measure (𝓧 × 𝓩)) (n : ℕ) :
    srcProdLaw pXZ n = (Measure.pi fun _ : Fin n ↦ pXZ).map (piPairEquiv 𝓧 𝓩 n) := (rfl)

section SrcProdProps
variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
  (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (n : ℕ)

theorem isProbabilityMeasure_srcProdLaw : IsProbabilityMeasure (srcProdLaw pXZ n) := by
  rw [srcProdLaw_eq_map_piPairEquiv]
  exact ⟨by rw [Measure.map_apply (piPairEquiv 𝓧 𝓩 n).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
instance instIsProbabilityMeasure_srcProdLaw : IsProbabilityMeasure (srcProdLaw pXZ n) :=
  isProbabilityMeasure_srcProdLaw pXZ n
theorem srcProdLaw_fst : (srcProdLaw pXZ n).fst = Measure.pi fun _ : Fin n ↦ pXZ.fst := by
  rw [srcProdLaw_eq_map_piPairEquiv, Measure.fst,
    Measure.map_map measurable_fst (piPairEquiv 𝓧 𝓩 n).measurable]
  exact Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)
theorem srcProdLaw_snd : (srcProdLaw pXZ n).snd = Measure.pi fun _ : Fin n ↦ pXZ.snd := by
  rw [srcProdLaw_eq_map_piPairEquiv, Measure.snd,
    Measure.map_map measurable_snd (piPairEquiv 𝓧 𝓩 n).measurable]
  exact Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)
theorem srcProdLaw_map_eval (i : Fin n) :
    (srcProdLaw pXZ n).map (fun p ↦ (p.1 i, p.2 i)) = pXZ := by
  rw [srcProdLaw_eq_map_piPairEquiv,
    Measure.map_map (by fun_prop) (piPairEquiv 𝓧 𝓩 n).measurable]
  exact (measurePreserving_eval (fun _ : Fin n ↦ pXZ) i).map_eq
theorem iIndepFun_srcProdLaw :
    iIndepFun (fun (i : Fin n) (p : (Fin n → 𝓧) × (Fin n → 𝓩)) ↦ (p.1 i, p.2 i))
      (srcProdLaw pXZ n) := by
  have hmeas : ∀ i : Fin n, Measurable fun p : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ (p.1 i, p.2 i) :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)]
  have hjoint : (srcProdLaw pXZ n).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun _ : Fin n ↦ pXZ := by
    rw [srcProdLaw_eq_map_piPairEquiv,
      Measure.map_map (measurable_pi_iff.mpr hmeas) (piPairEquiv 𝓧 𝓩 n).measurable]
    exact Measure.map_id
  rw [hjoint]; congr 1; funext i; exact (srcProdLaw_map_eval pXZ n i).symm
end SrcProdProps

end CodebookAndProduct

section CodesAndLaws

/-- An $(n, R, R_c)$ **D-code** (side information available only at the decoder). -/
@[ext] structure DCode (𝓧 𝓩 : Type*) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (n : ℕ) (R Rc : ℝ) where
  /-- Encoder kernel. -/ enc : Kernel ((Fin n → 𝓧) × Fin (msgCard n Rc)) (Fin (msgCard n R))
  /-- Decoder kernel. -/
  dec : Kernel ((Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n R)) (Fin n → 𝓧)
  isMarkov_enc : IsMarkovKernel enc
  isMarkov_dec : IsMarkovKernel dec

/-- An $(n, R, R_c)$ **E-D-code** (side information available at both encoder and decoder). -/
@[ext] structure EDCode (𝓧 𝓩 : Type*) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (n : ℕ) (R Rc : ℝ) where
  /-- Encoder kernel. -/
  enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × Fin (msgCard n Rc)) (Fin (msgCard n R))
  /-- Decoder kernel. -/
  dec : Kernel ((Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n R)) (Fin n → 𝓧)
  isMarkov_enc : IsMarkovKernel enc
  isMarkov_dec : IsMarkovKernel dec

section FinCodeInst
variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] {n : ℕ} {R Rc : ℝ}
instance DCode.instIsMarkovKernel_enc (c : DCode 𝓧 𝓩 n R Rc) : IsMarkovKernel c.enc :=
  c.isMarkov_enc
instance DCode.instIsMarkovKernel_dec (c : DCode 𝓧 𝓩 n R Rc) : IsMarkovKernel c.dec :=
  c.isMarkov_dec
instance EDCode.instIsMarkovKernel_enc (c : EDCode 𝓧 𝓩 n R Rc) : IsMarkovKernel c.enc :=
  c.isMarkov_enc
instance EDCode.instIsMarkovKernel_dec (c : EDCode 𝓧 𝓩 n R Rc) : IsMarkovKernel c.dec :=
  c.isMarkov_dec

/-- View a D-code as an E-D-code whose encoder ignores $Z^n$. -/
@[expose] def DCode.toEDCode (c : DCode 𝓧 𝓩 n R Rc) : EDCode 𝓧 𝓩 n R Rc where
  enc := c.enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  dec := c.dec; isMarkov_enc := inferInstance; isMarkov_dec := c.isMarkov_dec
end FinCodeInst

/-- An $(n, R, \infty)$ **D-code** with infinite common randomness on a Polish space `𝓙`. -/
structure DCodeInf (𝓧 𝓩 : Type u) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] (n : ℕ) (R : ℝ) where
  /-- Common-randomness space. -/ 𝓙 : Type u
  /-- Topology on `𝓙`. -/ [topJ : TopologicalSpace 𝓙]
  /-- Measurable structure on `𝓙`. -/ [measJ : MeasurableSpace 𝓙]
  /-- Borel compatibility on `𝓙`. -/ [borelJ : BorelSpace 𝓙]
  /-- Polish space structure on `𝓙`. -/ [polishJ : PolishSpace 𝓙]
  /-- Common-randomness law. -/ pJ : Measure 𝓙
  [probJ : IsProbabilityMeasure pJ]
  /-- Encoder kernel. -/ enc : Kernel ((Fin n → 𝓧) × 𝓙) (Fin (msgCard n R))
  /-- Decoder kernel. -/ dec : Kernel ((Fin n → 𝓩) × 𝓙 × Fin (msgCard n R)) (Fin n → 𝓧)
  [isMarkov_enc : IsMarkovKernel enc]
  [isMarkov_dec : IsMarkovKernel dec]

/-- An $(n, R, \infty)$ **E-D-code** with infinite common randomness on a Polish space `𝓙`. -/
structure EDCodeInf (𝓧 𝓩 : Type u) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] (n : ℕ) (R : ℝ) where
  /-- Common-randomness space. -/ 𝓙 : Type u
  /-- Topology on `𝓙`. -/ [topJ : TopologicalSpace 𝓙]
  /-- Measurable structure on `𝓙`. -/ [measJ : MeasurableSpace 𝓙]
  /-- Borel compatibility on `𝓙`. -/ [borelJ : BorelSpace 𝓙]
  /-- Polish space structure on `𝓙`. -/ [polishJ : PolishSpace 𝓙]
  /-- Common-randomness law. -/ pJ : Measure 𝓙
  [probJ : IsProbabilityMeasure pJ]
  /-- Encoder kernel. -/ enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) (Fin (msgCard n R))
  /-- Decoder kernel. -/ dec : Kernel ((Fin n → 𝓩) × 𝓙 × Fin (msgCard n R)) (Fin n → 𝓧)
  [isMarkov_enc : IsMarkovKernel enc]
  [isMarkov_dec : IsMarkovKernel dec]

section InfCodeInst
variable {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] {n : ℕ} {R : ℝ}
  (c : DCodeInf 𝓧 𝓩 n R) (c' : EDCodeInf 𝓧 𝓩 n R)
instance DCodeInf.instTopologicalSpace : TopologicalSpace c.𝓙 := c.topJ
instance DCodeInf.instMeasurableSpace : MeasurableSpace c.𝓙 := c.measJ
instance DCodeInf.instBorelSpace : BorelSpace c.𝓙 := c.borelJ
instance DCodeInf.instPolishSpace : PolishSpace c.𝓙 := c.polishJ
instance DCodeInf.instIsProbabilityMeasure : IsProbabilityMeasure c.pJ := c.probJ
instance DCodeInf.instIsMarkovKernel_enc : IsMarkovKernel c.enc := c.isMarkov_enc
instance DCodeInf.instIsMarkovKernel_dec : IsMarkovKernel c.dec := c.isMarkov_dec
instance EDCodeInf.instTopologicalSpace : TopologicalSpace c'.𝓙 := c'.topJ
instance EDCodeInf.instMeasurableSpace : MeasurableSpace c'.𝓙 := c'.measJ
instance EDCodeInf.instBorelSpace : BorelSpace c'.𝓙 := c'.borelJ
instance EDCodeInf.instPolishSpace : PolishSpace c'.𝓙 := c'.polishJ
instance EDCodeInf.instIsProbabilityMeasure : IsProbabilityMeasure c'.pJ := c'.probJ
instance EDCodeInf.instIsMarkovKernel_enc : IsMarkovKernel c'.enc := c'.isMarkov_enc
instance EDCodeInf.instIsMarkovKernel_dec : IsMarkovKernel c'.dec := c'.isMarkov_dec
end InfCodeInst

/-- View an infinite-common-randomness D-code as an E-D-code. -/
@[expose] def DCodeInf.toEDCodeInf {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) : EDCodeInf 𝓧 𝓩 n R where
  𝓙 := c.𝓙; pJ := c.pJ; dec := c.dec
  enc := c.enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)

theorem polishSpace_ulift_fin (m : ℕ) : PolishSpace (ULift.{u} (Fin m)) := by
  refine (Metric.isClosedEmbedding_of_pairwise_le_dist (f := fun x : ULift.{u} (Fin m) ↦
      (x.down.val : ℝ)) zero_lt_one fun x y hxy ↦ ?_).polishSpace
  have hne : x.down.val ≠ y.down.val := fun h ↦ hxy (ULift.ext (Fin.ext h))
  change 1 ≤ dist (x.down.val : ℝ) (y.down.val : ℝ); rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : (x.down.val : ℝ) + 1 ≤ (y.down.val : ℝ) := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : (y.down.val : ℝ) + 1 ≤ (x.down.val : ℝ) := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

/-- Embed a finite common-randomness D-code into an infinite common-randomness D-code via
`ULift` on `Fin (msgCard n Rc)`. -/
@[expose] def DCode.toDCodeInf {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {n : ℕ} {R Rc : ℝ} (hRc : 0 ≤ Rc) (c : DCode 𝓧 𝓩 n R Rc) :
    DCodeInf 𝓧 𝓩 n R where
  𝓙 := ULift.{u} (Fin (msgCard n Rc)); polishJ := polishSpace_ulift_fin (msgCard n Rc)
  pJ := (uniformFinMeasure (msgCard n Rc)).map ULift.up
  probJ := uniformFinMeasure_map_up (pos_msgCard n hRc)
  enc := c.enc.comap (Prod.map id ULift.down)
    (measurable_fst.prodMk (measurable_down.comp measurable_snd))
  dec := c.dec.comap (Prod.map id (Prod.map ULift.down id))
    (measurable_fst.prodMk ((measurable_down.comp measurable_snd.fst).prodMk measurable_snd.snd))

/-- Unified joint sample space $(X^n, Z^n, J, M, Y^n)$ for finite and infinite codes. -/
abbrev CodeSample (𝓧 𝓩 𝓙 : Type*) (n : ℕ) (M : Type*) :=
  ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) × (Fin n → 𝓧)

section CodeSampleProj
variable {𝓧 𝓩 𝓙 M : Type*} {n : ℕ}
/-- Source $X^n$. -/ def codeX (ω : CodeSample 𝓧 𝓩 𝓙 n M) : Fin n → 𝓧 := ω.1.1.1.1
/-- Side info $Z^n$. -/ def codeZ (ω : CodeSample 𝓧 𝓩 𝓙 n M) : Fin n → 𝓩 := ω.1.1.1.2
/-- Randomness $J$. -/ def codeJ (ω : CodeSample 𝓧 𝓩 𝓙 n M) : 𝓙 := ω.1.1.2
/-- Message $M$. -/ def codeM (ω : CodeSample 𝓧 𝓩 𝓙 n M) : M := ω.1.2
/-- Output $Y^n$. -/ def codeY (ω : CodeSample 𝓧 𝓩 𝓙 n M) : Fin n → 𝓧 := ω.2
theorem codeX_def : (codeX : CodeSample 𝓧 𝓩 𝓙 n M → Fin n → 𝓧) = fun ω ↦ ω.1.1.1.1 := (rfl)
theorem codeZ_def : (codeZ : CodeSample 𝓧 𝓩 𝓙 n M → Fin n → 𝓩) = fun ω ↦ ω.1.1.1.2 := (rfl)
theorem codeJ_def : (codeJ : CodeSample 𝓧 𝓩 𝓙 n M → 𝓙) = fun ω ↦ ω.1.1.2 := (rfl)
theorem codeM_def : (codeM : CodeSample 𝓧 𝓩 𝓙 n M → M) = fun ω ↦ ω.1.2 := (rfl)
theorem codeY_def : (codeY : CodeSample 𝓧 𝓩 𝓙 n M → Fin n → 𝓧) = fun ω ↦ ω.2 := (rfl)
@[simp] theorem codeX_apply (ω : CodeSample 𝓧 𝓩 𝓙 n M) : codeX ω = ω.1.1.1.1 := (rfl)
@[simp] theorem codeZ_apply (ω : CodeSample 𝓧 𝓩 𝓙 n M) : codeZ ω = ω.1.1.1.2 := (rfl)
@[simp] theorem codeJ_apply (ω : CodeSample 𝓧 𝓩 𝓙 n M) : codeJ ω = ω.1.1.2 := (rfl)
@[simp] theorem codeM_apply (ω : CodeSample 𝓧 𝓩 𝓙 n M) : codeM ω = ω.1.2 := (rfl)
@[simp] theorem codeY_apply (ω : CodeSample 𝓧 𝓩 𝓙 n M) : codeY ω = ω.2 := (rfl)

section Measurability
variable [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
@[fun_prop] theorem measurable_codeX : Measurable (codeX : CodeSample 𝓧 𝓩 𝓙 n M → Fin n → 𝓧) :=
  by rw [codeX_def]; fun_prop
@[fun_prop] theorem measurable_codeZ : Measurable (codeZ : CodeSample 𝓧 𝓩 𝓙 n M → Fin n → 𝓩) :=
  by rw [codeZ_def]; fun_prop
@[fun_prop] theorem measurable_codeJ : Measurable (codeJ : CodeSample 𝓧 𝓩 𝓙 n M → 𝓙) := by
  rw [codeJ_def]; fun_prop
@[fun_prop] theorem measurable_codeM : Measurable (codeM : CodeSample 𝓧 𝓩 𝓙 n M → M) := by
  rw [codeM_def]; fun_prop
@[fun_prop] theorem measurable_codeY : Measurable (codeY : CodeSample 𝓧 𝓩 𝓙 n M → Fin n → 𝓧) :=
  by rw [codeY_def]; fun_prop
end Measurability
end CodeSampleProj

section LawDefs
variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- Joint distribution $P_{X^n, Z^n, J, M, Y^n} = p_{X,Z}^{\otimes n} \cdot p_J \cdot F \cdot G$
induced by a general encoder-decoder pair. -/
def codeJointLaw {𝓙 M : Type*} [MeasurableSpace 𝓙] [MeasurableSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) (pJ : Measure 𝓙) (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M)
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) :
    Measure (CodeSample 𝓧 𝓩 𝓙 n M) :=
  (((srcProdLaw pXZ n).prod pJ) ⊗ₘ
    enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) ⊗ₘ
    dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
theorem codeJointLaw_def {𝓙 M : Type*} [MeasurableSpace 𝓙] [MeasurableSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) (pJ : Measure 𝓙) (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M)
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) :
    codeJointLaw pXZ pJ n enc dec =
      (((srcProdLaw pXZ n).prod pJ) ⊗ₘ
        enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) ⊗ₘ
        dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
          (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)) := (rfl)

/-- Joint law induced by an E-D-code. -/
def edCodeLaw (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R Rc : ℝ} (c : EDCode 𝓧 𝓩 n R Rc) :
    Measure (CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R))) :=
  codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n c.enc c.dec
theorem edCodeLaw_def (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R Rc : ℝ} (c : EDCode 𝓧 𝓩 n R Rc) :
    edCodeLaw pXZ c = codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n c.enc c.dec := (rfl)

/-- Joint law induced by a D-code. -/
def dCodeLaw (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R Rc : ℝ} (c : DCode 𝓧 𝓩 n R Rc) :
    Measure (CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R))) :=
  edCodeLaw pXZ c.toEDCode
theorem dCodeLaw_def (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R Rc : ℝ} (c : DCode 𝓧 𝓩 n R Rc) :
    dCodeLaw pXZ c = edCodeLaw pXZ c.toEDCode := (rfl)
end LawDefs

/-- Joint law induced by an infinite-common-randomness E-D-code. -/
def edCodeInfLaw {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R : ℝ} (c : EDCodeInf 𝓧 𝓩 n R) :
    Measure (CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R))) :=
  codeJointLaw pXZ c.pJ n c.enc c.dec
theorem edCodeInfLaw_def {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R : ℝ} (c : EDCodeInf 𝓧 𝓩 n R) :
    edCodeInfLaw pXZ c = codeJointLaw pXZ c.pJ n c.enc c.dec := (rfl)

/-- Joint law induced by an infinite-common-randomness D-code. -/
def dCodeInfLaw {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    Measure (CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R))) :=
  edCodeInfLaw pXZ c.toEDCodeInf
theorem dCodeInfLaw_def {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    dCodeInfLaw pXZ c = edCodeInfLaw pXZ c.toEDCodeInf := (rfl)
theorem dCodeInfLaw_eq_codeJointLaw {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    dCodeInfLaw pXZ c = codeJointLaw pXZ c.pJ n
      (c.enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)) c.dec := by
  rw [dCodeInfLaw_def, edCodeInfLaw_def]; rfl

section CodeLawProperties

section JointLawInst
variable {𝓧 𝓩 𝓙 M : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙]
  [MeasurableSpace M] (pXZ : Measure (𝓧 × 𝓩)) (pJ : Measure 𝓙) (n : ℕ)
  (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
  (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec]

instance instIsFiniteMeasure_codeJointLaw [IsFiniteMeasure pXZ] [IsFiniteMeasure pJ] :
    IsFiniteMeasure (codeJointLaw pXZ pJ n enc dec) := by
  rw [codeJointLaw_def]
  have : IsFiniteMeasure (srcProdLaw pXZ n) := by
    rw [srcProdLaw_eq_map_piPairEquiv]; exact Measure.isFiniteMeasure_map _ _
  infer_instance
theorem isProbabilityMeasure_codeJointLaw [IsProbabilityMeasure pXZ] [IsProbabilityMeasure pJ] :
    IsProbabilityMeasure (codeJointLaw pXZ pJ n enc dec) := by rw [codeJointLaw_def]; infer_instance
instance instIsProbabilityMeasure_codeJointLaw [IsProbabilityMeasure pXZ]
    [IsProbabilityMeasure pJ] : IsProbabilityMeasure (codeJointLaw pXZ pJ n enc dec) :=
  isProbabilityMeasure_codeJointLaw pXZ pJ n enc dec
end JointLawInst

section FiniteCodeInst
variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
  (pXZ : Measure (𝓧 × 𝓩)) {n : ℕ} {R Rc : ℝ}
instance instIsFiniteMeasure_edCodeLaw [IsFiniteMeasure pXZ] (c : EDCode 𝓧 𝓩 n R Rc) :
    IsFiniteMeasure (edCodeLaw pXZ c) := by rw [edCodeLaw_def]; infer_instance
instance instIsFiniteMeasure_dCodeLaw [IsFiniteMeasure pXZ] (c : DCode 𝓧 𝓩 n R Rc) :
    IsFiniteMeasure (dCodeLaw pXZ c) := by rw [dCodeLaw_def]; infer_instance
theorem isProbabilityMeasure_edCodeLaw [IsProbabilityMeasure pXZ] (hRc : 0 ≤ Rc)
    (c : EDCode 𝓧 𝓩 n R Rc) : IsProbabilityMeasure (edCodeLaw pXZ c) := by
  have := neZero_msgCard n hRc; rw [edCodeLaw_def]; infer_instance
theorem isProbabilityMeasure_dCodeLaw [IsProbabilityMeasure pXZ] (hRc : 0 ≤ Rc)
    (c : DCode 𝓧 𝓩 n R Rc) : IsProbabilityMeasure (dCodeLaw pXZ c) :=
  isProbabilityMeasure_edCodeLaw pXZ hRc c.toEDCode
end FiniteCodeInst

instance instIsProbabilityMeasure_edCodeInfLaw {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : EDCodeInf 𝓧 𝓩 n R) :
    IsProbabilityMeasure (edCodeInfLaw pXZ c) := by rw [edCodeInfLaw_def]; infer_instance
instance instIsProbabilityMeasure_dCodeInfLaw {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    IsProbabilityMeasure (dCodeInfLaw pXZ c) := by
  rw [dCodeInfLaw_eq_codeJointLaw]; infer_instance

section CodeMarginals
variable {𝓧 𝓩 𝓙 M : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙]
  [MeasurableSpace M] (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
  (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
  (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
  (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec]

private lemma codeJointLaw_map_XZJ :
    (codeJointLaw pXZ pJ n enc dec).map (fun ω ↦ ((codeX ω, codeZ ω), codeJ ω)) =
      (srcProdLaw pXZ n).prod pJ := by
  rw [codeJointLaw_def]
  have h1 : ((((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) ⊗ₘ
      dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))).map
        Prod.fst =
      ((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) :=
    Measure.fst_compProd _ _
  have h2 : (((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).map Prod.fst =
      (srcProdLaw pXZ n).prod pJ := Measure.fst_compProd _ _
  have hmap : (fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ ((codeX ω, codeZ ω), codeJ ω)) =
      Prod.fst ∘ Prod.fst := by ext ω <;> rfl
  rw [hmap, ← Measure.map_map measurable_fst measurable_fst, h1, h2]

theorem codeJointLaw_map_XZ :
    (codeJointLaw pXZ pJ n enc dec).map (fun ω ↦ (codeX ω, codeZ ω)) = srcProdLaw pXZ n := by
  have hcomp : (fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ (codeX ω, codeZ ω)) =
      Prod.fst ∘ fun ω ↦ ((codeX ω, codeZ ω), codeJ ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop), codeJointLaw_map_XZJ pXZ pJ n enc dec]
  change ((srcProdLaw pXZ n).prod pJ).fst = _; exact Measure.fst_prod

theorem codeJointLaw_map_J : (codeJointLaw pXZ pJ n enc dec).map codeJ = pJ := by
  have hcomp : (codeJ : CodeSample 𝓧 𝓩 𝓙 n M → 𝓙) =
      Prod.snd ∘ fun ω ↦ ((codeX ω, codeZ ω), codeJ ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), codeJointLaw_map_XZJ pXZ pJ n enc dec]
  change ((srcProdLaw pXZ n).prod pJ).snd = _; exact Measure.snd_prod

theorem codeJointLaw_map_coord_XZ (t : Fin n) :
    (codeJointLaw pXZ pJ n enc dec).map (fun ω ↦ (codeX ω t, codeZ ω t)) = pXZ := by
  have hcomp : (fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ (codeX ω t, codeZ ω t)) =
      (fun p : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ (p.1 t, p.2 t)) ∘ fun ω ↦ (codeX ω, codeZ ω) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    codeJointLaw_map_XZ pXZ pJ n enc dec, srcProdLaw_map_eval]

theorem indepFun_codeXZ_codeJ :
    (fun ω ↦ (codeX ω, codeZ ω)) ⟂ᵢ[codeJointLaw pXZ pJ n enc dec] codeJ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) measurable_codeJ.aemeasurable,
    codeJointLaw_map_XZJ, codeJointLaw_map_XZ, codeJointLaw_map_J]
end CodeMarginals

private lemma map_prodMap_compProd_comap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    {φ : α → β} (hφ : Measurable φ) :
    (μ ⊗ₘ (κ.comap φ hφ)).map (Prod.map φ id) = (μ.map φ) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply ((hφ.prodMap measurable_id) hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ]
  refine lintegral_congr fun a ↦ ?_; rw [Kernel.comap_apply]; rfl

private lemma condIndepFun_of_compProd_comap {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → γ} (hf : Measurable f)
    {g : Ω → α} (hg : Measurable g) {k : Ω → β} (hk : Measurable k)
    (κ : Kernel β γ) [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ ((k ω, g ω), f ω)) =
      (P.map (fun ω ↦ (k ω, g ω))) ⊗ₘ κ.prodMkRight α) :
    g ⟂ᵢ[k, hk; P] f := by
  have hcond_kg : condDistrib f (fun ω ↦ (k ω, g ω)) P =ᵐ[P.map (fun ω ↦ (k ω, g ω))]
      κ.prodMkRight α :=
    condDistrib_ae_eq_of_measure_eq_compProd (hk.prodMk hg).aemeasurable hf.aemeasurable hjoint
  have hjoint_kf : P.map (fun ω ↦ (k ω, f ω)) = (P.map k) ⊗ₘ κ := by
    have hlhs : P.map (fun ω ↦ (k ω, f ω)) =
        (P.map (fun ω ↦ ((k ω, g ω), f ω))).map (Prod.map Prod.fst id) := by
      rw [Measure.map_map (measurable_fst.prodMap measurable_id) ((hk.prodMk hg).prodMk hf)]; rfl
    have hmap_k : (P.map (fun ω ↦ (k ω, g ω))).map Prod.fst = P.map k := by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; rfl
    rw [hlhs, hjoint, Kernel.prodMkRight, map_prodMap_compProd_comap, hmap_k]
  have hcond_k : condDistrib f k P =ᵐ[P.map k] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hk.aemeasurable hf.aemeasurable hjoint_kf
  have hqmp : QuasiMeasurePreserving Prod.fst (P.map (fun ω ↦ (k ω, g ω))) (P.map k) :=
    ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; exact hs0⟩
  have hprodMk : (condDistrib f k P).prodMkRight α =ᵐ[P.map (fun ω ↦ (k ω, g ω))]
      κ.prodMkRight α := by
    filter_upwards [hqmp.ae hcond_k] with p hp
    rw [Kernel.prodMkRight_apply, Kernel.prodMkRight_apply, hp]
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hf hg hk]
  exact hcond_kg.trans hprodMk.symm

private lemma condIndepFun_of_eq {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : Ω → α} {g : Ω → β} {k : Ω → γ} (hk : Measurable k)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν)
    (hν : f ⟂ᵢ[k, hk; ν] g) : f ⟂ᵢ[k, hk; μ] g := by subst h; exact hν

theorem condIndepFun_codeY_codeX_given_ZJM {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace 𝓙] [StandardBorelSpace 𝓙] [MeasurableSpace M] [StandardBorelSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (pJ : Measure 𝓙)
    [IsProbabilityMeasure pJ] (n : ℕ) (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M)
    [IsMarkovKernel enc] (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧))
    [IsMarkovKernel dec] :
    codeY ⟂ᵢ[(fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ (codeZ ω, codeJ ω, codeM ω)),
      (measurable_codeZ.prodMk (measurable_codeJ.prodMk measurable_codeM));
      codeJointLaw pXZ pJ n enc dec] codeX := by
  let P := codeJointLaw pXZ pJ n enc dec
  have hneX : Nonempty (Fin n → 𝓧) := ⟨codeX (nonempty_of_isProbabilityMeasure P).some⟩
  let e₀ : (((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M ≃ᵐ
      ((Fin n → 𝓩) × 𝓙 × M) × (Fin n → 𝓧) :=
    { toFun := fun q ↦ ((q.1.1.2, q.1.2, q.2), q.1.1.1)
      invFun := fun r ↦ (((r.2, r.1.1), r.1.2.1), r.1.2.2)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)).prodMk
          measurable_fst.fst.fst
      measurable_invFun :=
        ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd.fst).prodMk
          measurable_fst.snd.snd }
  let enc' : Kernel (((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) M := enc.comap
    (fun p ↦ (p.1.1, p.1.2, p.2))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let P₀ := ((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc'
  have hP : P = P₀ ⊗ₘ (dec.comap (fun q ↦ (e₀ q).1) (measurable_fst.comp e₀.measurable)) :=
    codeJointLaw_def pXZ pJ n enc dec
  have hjoint : P.map (fun ω ↦ (((codeZ ω, codeJ ω, codeM ω), codeX ω), codeY ω)) =
      (P.map (fun ω ↦ ((codeZ ω, codeJ ω, codeM ω), codeX ω))) ⊗ₘ
        dec.prodMkRight (Fin n → 𝓧) := by
    have hmap1 : P.map (fun ω ↦ (((codeZ ω, codeJ ω, codeM ω), codeX ω), codeY ω)) =
        P.map (Prod.map (e₀ : _ → _) id) := rfl
    have hcomap : (dec.comap (fun q ↦ (e₀ q).1) (measurable_fst.comp e₀.measurable)) =
        (dec.prodMkRight (Fin n → 𝓧)).comap e₀ e₀.measurable := rfl
    have hP₀ : P₀.map e₀ = P.map (fun ω ↦ ((codeZ ω, codeJ ω, codeM ω), codeX ω)) := by
      have hf : P.map Prod.fst = P₀ := by rw [hP]; exact Measure.fst_compProd _ _
      rw [← hf, Measure.map_map e₀.measurable measurable_fst]; rfl
    conv_lhs => rw [hmap1, hP, hcomap, map_prodMap_compProd_comap, hP₀]
  exact (condIndepFun_of_compProd_comap measurable_codeY measurable_codeX
    (measurable_codeZ.prodMk (measurable_codeJ.prodMk measurable_codeM)) dec hjoint).symm

theorem condIndepFun_codeM_codeZ_of_dCode_aux {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace 𝓙] [StandardBorelSpace 𝓙] [MeasurableSpace M] [StandardBorelSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] (pJ : Measure 𝓙)
    [IsProbabilityMeasure pJ] (n : ℕ) (enc₀ : Kernel ((Fin n → 𝓧) × 𝓙) M)
    [IsMarkovKernel enc₀] (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧))
    [IsMarkovKernel dec] :
    codeM ⟂ᵢ[(fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ (codeX ω, codeJ ω)),
      (measurable_codeX.prodMk measurable_codeJ);
      codeJointLaw pXZ pJ n
        (enc₀.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd))
        dec] codeZ := by
  let enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M :=
    enc₀.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  let P := codeJointLaw pXZ pJ n enc dec
  have hne : Nonempty (CodeSample 𝓧 𝓩 𝓙 n M) := nonempty_of_isProbabilityMeasure P
  have hneZ : Nonempty (Fin n → 𝓩) := ⟨codeZ hne.some⟩
  have hneM : Nonempty M := ⟨codeM hne.some⟩
  let enc' := enc.comap (fun p : ((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙 ↦ (p.1.1, p.1.2, p.2))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let P₁ := ((srcProdLaw pXZ n).prod pJ) ⊗ₘ enc'
  have hfstP : P.map Prod.fst = P₁ := by
    rw [show P = codeJointLaw pXZ pJ n enc dec from rfl, codeJointLaw_def]
    exact Measure.fst_compProd _ _
  let e₁ : ((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙 ≃ᵐ ((Fin n → 𝓧) × 𝓙) × (Fin n → 𝓩) :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
      measurable_invFun := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd }
  have henc' : enc' = (enc₀.prodMkRight (Fin n → 𝓩)).comap e₁ e₁.measurable := rfl
  have hjoint : P.map (fun ω ↦ (((codeX ω, codeJ ω), codeZ ω), codeM ω)) =
      (P.map (fun ω ↦ ((codeX ω, codeJ ω), codeZ ω))) ⊗ₘ enc₀.prodMkRight (Fin n → 𝓩) := by
    have hmapL : P.map (fun ω ↦ (((codeX ω, codeJ ω), codeZ ω), codeM ω)) =
        P₁.map (Prod.map (e₁ : _ → _) id) := by
      rw [← hfstP, Measure.map_map (e₁.measurable.prodMap measurable_id) measurable_fst]; rfl
    have hmapR : ((srcProdLaw pXZ n).prod pJ).map e₁ =
        P.map (fun ω ↦ ((codeX ω, codeJ ω), codeZ ω)) := by
      rw [← codeJointLaw_map_XZJ pXZ pJ n enc dec, Measure.map_map e₁.measurable (by fun_prop)]; rfl
    rw [hmapL]; dsimp only [P₁]; rw [henc', map_prodMap_compProd_comap, hmapR]
  exact (condIndepFun_of_compProd_comap measurable_codeM measurable_codeZ
    (measurable_codeX.prodMk measurable_codeJ) enc₀ hjoint).symm

theorem condIndepFun_codeM_codeZ_of_dCode {𝓧 𝓩 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R Rc : ℝ} (hRc : 0 ≤ Rc) (c : DCode 𝓧 𝓩 n R Rc) :
    codeM ⟂ᵢ[(fun ω ↦ (codeX ω, codeJ ω)),
      (measurable_codeX.prodMk measurable_codeJ); dCodeLaw pXZ c] codeZ := by
  have := neZero_msgCard n hRc
  refine condIndepFun_of_eq (measurable_codeX.prodMk measurable_codeJ)
    ((dCodeLaw_def pXZ c).trans (edCodeLaw_def pXZ c.toEDCode)) ?_
  exact condIndepFun_codeM_codeZ_of_dCode_aux pXZ (uniformFinMeasure (msgCard n Rc)) n c.enc c.dec

theorem condIndepFun_codeM_codeZ_of_dCodeInf {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    codeM ⟂ᵢ[(fun ω ↦ (codeX ω, codeJ ω)),
      (measurable_codeX.prodMk measurable_codeJ); dCodeInfLaw pXZ c] codeZ := by
  refine condIndepFun_of_eq (measurable_codeX.prodMk measurable_codeJ)
    (dCodeInfLaw_eq_codeJointLaw pXZ c) ?_
  exact condIndepFun_codeM_codeZ_of_dCode_aux pXZ c.pJ n c.enc c.dec

/-- Lift a finite-common-randomness `CodeSample` to the `ULift` common-randomness space. -/
def liftCodeSample {𝓧 𝓩 : Type u} {n : ℕ} {R Rc : ℝ} :
    CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) →
      CodeSample 𝓧 𝓩 (ULift.{u} (Fin (msgCard n Rc))) n (Fin (msgCard n R)) :=
  fun ω ↦ ((((ω.1.1.1.1, ω.1.1.1.2), ULift.up ω.1.1.2), ω.1.2), ω.2)
theorem liftCodeSample_def {𝓧 𝓩 : Type u} {n : ℕ} {R Rc : ℝ} :
    (liftCodeSample : CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) →
      CodeSample 𝓧 𝓩 (ULift.{u} (Fin (msgCard n Rc))) n (Fin (msgCard n R))) =
      fun ω ↦ ((((ω.1.1.1.1, ω.1.1.1.2), ULift.up ω.1.1.2), ω.1.2), ω.2) := (rfl)
@[simp] theorem liftCodeSample_apply {𝓧 𝓩 : Type u} {n : ℕ} {R Rc : ℝ}
    (ω : CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R))) :
    liftCodeSample ω = ((((ω.1.1.1.1, ω.1.1.1.2), ULift.up ω.1.1.2), ω.1.2), ω.2) := (rfl)
@[fun_prop] theorem measurable_liftCodeSample {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] {n : ℕ} {R Rc : ℝ} :
    Measurable (liftCodeSample : CodeSample 𝓧 𝓩 (Fin (msgCard n Rc)) n (Fin (msgCard n R)) →
      CodeSample 𝓧 𝓩 (ULift.{u} (Fin (msgCard n Rc))) n (Fin (msgCard n R))) := by
  rw [liftCodeSample_def]
  exact (((measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.fst.snd).prodMk
    (measurable_up.comp measurable_fst.fst.snd)).prodMk measurable_fst.snd).prodMk measurable_snd

section LiftCodeProps
variable {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

theorem dCodeInfLaw_toDCodeInf_eq_map (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R Rc : ℝ} (hRc : 0 ≤ Rc) (c : DCode 𝓧 𝓩 n R Rc) :
    dCodeInfLaw pXZ (c.toDCodeInf hRc) = (dCodeLaw pXZ c).map liftCodeSample := by
  have := neZero_msgCard n hRc
  let pJ' : Measure (ULift.{u} (Fin (msgCard n Rc))) :=
    (uniformFinMeasure (msgCard n Rc)).map ULift.up
  have h1 : (((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc)))).map
      (Prod.map id ULift.up) = (srcProdLaw pXZ n).prod pJ' := by
    conv_rhs => rw [← Measure.map_id (μ := srcProdLaw pXZ n)]
    exact (Measure.map_prod_map (srcProdLaw pXZ n) (uniformFinMeasure (msgCard n Rc))
      measurable_id measurable_up).symm
  let enc' : Kernel (((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc)) (Fin (msgCard n R)) :=
    c.toEDCode.enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let dec' : Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc)) × Fin (msgCard n R))
      (Fin n → 𝓧) :=
    c.toEDCode.dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have henc_lift : ((srcProdLaw pXZ n).prod pJ') ⊗ₘ
        (enc'.comap (Prod.map (Prod.map id id) ULift.down)
          ((measurable_fst.prodMk (measurable_down.comp measurable_snd)) :
            Measurable (Prod.map (Prod.map id id) ULift.down))) =
      (((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))) ⊗ₘ enc').map
        (Prod.map (Prod.map id ULift.up) id) := by
    rw [← h1, ← map_prodMap_compProd_comap _ _ (measurable_id.prodMap measurable_up)]; rfl
  change (((srcProdLaw pXZ n).prod pJ') ⊗ₘ
      (enc'.comap (Prod.map (Prod.map id id) ULift.down)
        ((measurable_fst.prodMk (measurable_down.comp measurable_snd)) :
          Measurable (Prod.map (Prod.map id id) ULift.down)))) ⊗ₘ
      (dec'.comap (Prod.map (Prod.map (Prod.map id id) ULift.down) id)
        (((measurable_fst.fst.prodMk (measurable_down.comp measurable_fst.snd)).prodMk
          measurable_snd) :
          Measurable (Prod.map (Prod.map (Prod.map id id) ULift.down) id))) =
      ((((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))) ⊗ₘ enc') ⊗ₘ dec').map
        liftCodeSample
  rw [henc_lift, ← map_prodMap_compProd_comap _ _
    ((measurable_id.prodMap measurable_up).prodMap measurable_id)]; rfl

theorem dCodeInfLaw_toDCodeInf_map_codeY (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R Rc : ℝ} (hRc : 0 ≤ Rc) (c : DCode 𝓧 𝓩 n R Rc) :
    (dCodeInfLaw pXZ (c.toDCodeInf hRc)).map codeY = (dCodeLaw pXZ c).map codeY := by
  rw [dCodeInfLaw_toDCodeInf_eq_map pXZ hRc c]
  exact (Measure.map_map (by fun_prop) measurable_liftCodeSample).trans rfl

theorem dCodeInfLaw_toDCodeInf_lintegral_seqDistortion (pXZ : Measure (𝓧 × 𝓩))
    [IsProbabilityMeasure pXZ] {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d)
    {n : ℕ} {R Rc : ℝ} (hRc : 0 ≤ Rc) (c : DCode 𝓧 𝓩 n R Rc) :
    ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
        ∂(dCodeInfLaw pXZ (c.toDCodeInf hRc)) =
      ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) ∂(dCodeLaw pXZ c) := by
  have hmeas_dist : Measurable fun ω :
      CodeSample 𝓧 𝓩 (ULift.{u} (Fin (msgCard n Rc))) n (Fin (msgCard n R)) ↦
      ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_seqDistortion hd n).comp (measurable_codeX.prodMk measurable_codeY))
  rw [dCodeInfLaw_toDCodeInf_eq_map pXZ hRc c]
  exact lintegral_map hmeas_dist measurable_liftCodeSample
end LiftCodeProps

end CodeLawProperties

end CodesAndLaws

section Achievability

section FinAchievability
variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- $(R, R_c, \Delta)$ is **D-achievable with near-perfect realism** (`Def 3`). -/
def IsDAchievableNearPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Rc Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, DCode 𝓧 𝓩 n R Rc,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(dCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    Filter.Tendsto (fun n ↦ probTvDist ((dCodeLaw pXZ (c n)).map codeY)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0)

/-- $(R, R_c, \Delta)$ is **D-achievable with perfect realism** (`Def 3`). -/
def IsDAchievablePerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Rc Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, DCode 𝓧 𝓩 n R Rc,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(dCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    ∃ N : ℕ, ∀ n ≥ N, (dCodeLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst

/-- $(R, R_c, \Delta)$ is **E-D-achievable with near-perfect realism** (`Def 3`). -/
def IsEDAchievableNearPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Rc Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(edCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    Filter.Tendsto (fun n ↦ probTvDist ((edCodeLaw pXZ (c n)).map codeY)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0)

/-- $(R, R_c, \Delta)$ is **E-D-achievable with perfect realism** (`Def 3`). -/
def IsEDAchievablePerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Rc Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(edCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    ∃ N : ℕ, ∀ n ≥ N, (edCodeLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst

theorem isDAchievableNearPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Rc Δ : ℝ} :
    IsDAchievableNearPerfect pXZ d R Rc Δ ↔ 0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, DCode 𝓧 𝓩 n R Rc,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        Filter.Tendsto (fun n ↦ probTvDist ((dCodeLaw pXZ (c n)).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0) := Iff.rfl
theorem isDAchievablePerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Rc Δ : ℝ} :
    IsDAchievablePerfect pXZ d R Rc Δ ↔ 0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, DCode 𝓧 𝓩 n R Rc,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        ∃ N : ℕ, ∀ n ≥ N, (dCodeLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst :=
  Iff.rfl
theorem isEDAchievableNearPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Rc Δ : ℝ} :
    IsEDAchievableNearPerfect pXZ d R Rc Δ ↔ 0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        Filter.Tendsto (fun n ↦ probTvDist ((edCodeLaw pXZ (c n)).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0) := Iff.rfl
theorem isEDAchievablePerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Rc Δ : ℝ} :
    IsEDAchievablePerfect pXZ d R Rc Δ ↔ 0 ≤ R ∧ 0 ≤ Rc ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        ∃ N : ℕ, ∀ n ≥ N, (edCodeLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst :=
  Iff.rfl
theorem IsDAchievablePerfect.nearPerfect {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Rc Δ : ℝ} (h : IsDAchievablePerfect pXZ d R Rc Δ) :
    IsDAchievableNearPerfect pXZ d R Rc Δ := by
  rcases h with ⟨hR, hRc, hΔ, c, hdist, N, hperf⟩
  refine ⟨hR, hRc, hΔ, c, hdist, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn; rw [hperf n hn, probTvDist_self]
theorem IsEDAchievablePerfect.nearPerfect {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Rc Δ : ℝ} (h : IsEDAchievablePerfect pXZ d R Rc Δ) :
    IsEDAchievableNearPerfect pXZ d R Rc Δ := by
  rcases h with ⟨hR, hRc, hΔ, c, hdist, N, hperf⟩
  refine ⟨hR, hRc, hΔ, c, hdist, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn; rw [hperf n hn, probTvDist_self]
theorem IsDAchievableNearPerfect.edAchievable {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Rc Δ : ℝ} (h : IsDAchievableNearPerfect pXZ d R Rc Δ) :
    IsEDAchievableNearPerfect pXZ d R Rc Δ :=
  let ⟨hR, hRc, hΔ, c, hdist, htv⟩ := h; ⟨hR, hRc, hΔ, fun n ↦ (c n).toEDCode, hdist, htv⟩
theorem IsDAchievablePerfect.edAchievable {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Rc Δ : ℝ} (h : IsDAchievablePerfect pXZ d R Rc Δ) :
    IsEDAchievablePerfect pXZ d R Rc Δ :=
  let ⟨hR, hRc, hΔ, c, hdist, N, hperf⟩ := h
  ⟨hR, hRc, hΔ, fun n ↦ (c n).toEDCode, hdist, N, hperf⟩

/-- Achievable region $\mathcal{A}_D$ (near-perfect realism, finite common randomness). -/
def achievableSetD (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | IsDAchievableNearPerfect pXZ d r.1 r.2.1 r.2.2}
/-- Achievable region $\mathcal{A}_{D,\mathrm{perf}}$ (perfect realism, finite $J$). -/
def achievableSetDPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | IsDAchievablePerfect pXZ d r.1 r.2.1 r.2.2}
/-- Achievable region $\mathcal{A}_{E\text{-}D}$ (near-perfect realism). -/
def achievableSetED (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | IsEDAchievableNearPerfect pXZ d r.1 r.2.1 r.2.2}
/-- Achievable region $\mathcal{A}_{E\text{-}D,\mathrm{perf}}$ (perfect realism). -/
def achievableSetEDPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | IsEDAchievablePerfect pXZ d r.1 r.2.1 r.2.2}
@[simp] theorem mem_achievableSetD_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ × ℝ} : r ∈ achievableSetD pXZ d ↔ IsDAchievableNearPerfect pXZ d r.1 r.2.1 r.2.2 :=
  Iff.rfl
@[simp] theorem mem_achievableSetDPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ × ℝ} :
    r ∈ achievableSetDPerfect pXZ d ↔ IsDAchievablePerfect pXZ d r.1 r.2.1 r.2.2 := Iff.rfl
@[simp] theorem mem_achievableSetED_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ × ℝ} :
    r ∈ achievableSetED pXZ d ↔ IsEDAchievableNearPerfect pXZ d r.1 r.2.1 r.2.2 := Iff.rfl
@[simp] theorem mem_achievableSetEDPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ × ℝ} :
    r ∈ achievableSetEDPerfect pXZ d ↔ IsEDAchievablePerfect pXZ d r.1 r.2.1 r.2.2 := Iff.rfl
end FinAchievability

section InfAchievability
variable {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- $(R, \Delta)$ is **D-achievable with near-perfect realism** and infinite common randomness. -/
def IsDInfAchievableNearPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, DCodeInf 𝓧 𝓩 n R,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(dCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    Filter.Tendsto (fun n ↦ probTvDist ((dCodeInfLaw pXZ (c n)).map codeY)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0)

/-- $(R, \Delta)$ is **D-achievable with perfect realism** and infinite common randomness. -/
def IsDInfAchievablePerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, DCodeInf 𝓧 𝓩 n R,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(dCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    ∃ N : ℕ, ∀ n ≥ N, (dCodeInfLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst

/-- $(R, \Delta)$ is **E-D-achievable with near-perfect realism** and infinite $J$. -/
def IsEDInfAchievableNearPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(edCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    Filter.Tendsto (fun n ↦ probTvDist ((edCodeInfLaw pXZ (c n)).map codeY)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0)

/-- $(R, \Delta)$ is **E-D-achievable with perfect realism** and infinite common randomness. -/
def IsEDInfAchievablePerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) (R Δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ ∧ ∃ c : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R,
    Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(edCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
    ∃ N : ℕ, ∀ n ≥ N, (edCodeInfLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst

theorem isDInfAchievableNearPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Δ : ℝ} :
    IsDInfAchievableNearPerfect pXZ d R Δ ↔ 0 ≤ R ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, DCodeInf 𝓧 𝓩 n R,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        Filter.Tendsto (fun n ↦ probTvDist ((dCodeInfLaw pXZ (c n)).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0) := Iff.rfl
theorem isDInfAchievablePerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Δ : ℝ} :
    IsDInfAchievablePerfect pXZ d R Δ ↔ 0 ≤ R ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, DCodeInf 𝓧 𝓩 n R,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        ∃ N : ℕ, ∀ n ≥ N, (dCodeInfLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst :=
  Iff.rfl
theorem isEDInfAchievableNearPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Δ : ℝ} :
    IsEDInfAchievableNearPerfect pXZ d R Δ ↔ 0 ≤ R ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        Filter.Tendsto (fun n ↦ probTvDist ((edCodeInfLaw pXZ (c n)).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0) := Iff.rfl
theorem isEDInfAchievablePerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Δ : ℝ} :
    IsEDInfAchievablePerfect pXZ d R Δ ↔ 0 ≤ R ∧ 0 ≤ Δ ∧
      ∃ c : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R,
        Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (c n))) Filter.atTop ≤ ENNReal.ofReal Δ ∧
        ∃ N : ℕ, ∀ n ≥ N, (edCodeInfLaw pXZ (c n)).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst :=
  Iff.rfl
theorem IsDInfAchievablePerfect.nearPerfect {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Δ : ℝ} (h : IsDInfAchievablePerfect pXZ d R Δ) :
    IsDInfAchievableNearPerfect pXZ d R Δ := by
  rcases h with ⟨hR, hΔ, c, hdist, N, hperf⟩
  refine ⟨hR, hΔ, c, hdist, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn; rw [hperf n hn, probTvDist_self]
theorem IsEDInfAchievablePerfect.nearPerfect {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Δ : ℝ} (h : IsEDInfAchievablePerfect pXZ d R Δ) :
    IsEDInfAchievableNearPerfect pXZ d R Δ := by
  rcases h with ⟨hR, hΔ, c, hdist, N, hperf⟩
  refine ⟨hR, hΔ, c, hdist, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn; rw [hperf n hn, probTvDist_self]
theorem IsDInfAchievableNearPerfect.edAchievable {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Δ : ℝ} (h : IsDInfAchievableNearPerfect pXZ d R Δ) :
    IsEDInfAchievableNearPerfect pXZ d R Δ :=
  let ⟨hR, hΔ, c, hdist, htv⟩ := h; ⟨hR, hΔ, fun n ↦ (c n).toEDCodeInf, hdist, htv⟩
theorem IsDInfAchievablePerfect.edAchievable {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {R Δ : ℝ} (h : IsDInfAchievablePerfect pXZ d R Δ) :
    IsEDInfAchievablePerfect pXZ d R Δ :=
  let ⟨hR, hΔ, c, hdist, N, hperf⟩ := h; ⟨hR, hΔ, fun n ↦ (c n).toEDCodeInf, hdist, N, hperf⟩

/-- Achievable region $\mathcal{A}_{D,\infty}$ (near-perfect realism, infinite $J$). -/
def achievableSetDInf (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | IsDInfAchievableNearPerfect pXZ d r.1 r.2}
/-- Achievable region $\mathcal{A}_{D,\infty,\mathrm{perf}}$ (perfect realism, infinite $J$). -/
def achievableSetDInfPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | IsDInfAchievablePerfect pXZ d r.1 r.2}
/-- Achievable region $\mathcal{A}_{E\text{-}D,\infty}$ (near-perfect realism, infinite $J$). -/
def achievableSetEDInf (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | IsEDInfAchievableNearPerfect pXZ d r.1 r.2}
/-- Achievable region $\mathcal{A}_{E\text{-}D,\infty,\mathrm{perf}}$ (perfect realism). -/
def achievableSetEDInfPerfect (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | IsEDInfAchievablePerfect pXZ d r.1 r.2}
@[simp] theorem mem_achievableSetDInf_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ} : r ∈ achievableSetDInf pXZ d ↔ IsDInfAchievableNearPerfect pXZ d r.1 r.2 :=
  Iff.rfl
@[simp] theorem mem_achievableSetDInfPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ} : r ∈ achievableSetDInfPerfect pXZ d ↔ IsDInfAchievablePerfect pXZ d r.1 r.2 :=
  Iff.rfl
@[simp] theorem mem_achievableSetEDInf_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ} : r ∈ achievableSetEDInf pXZ d ↔ IsEDInfAchievableNearPerfect pXZ d r.1 r.2 :=
  Iff.rfl
@[simp] theorem mem_achievableSetEDInfPerfect_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ}
    {r : ℝ × ℝ} : r ∈ achievableSetEDInfPerfect pXZ d ↔ IsEDInfAchievablePerfect pXZ d r.1 r.2 :=
  Iff.rfl

theorem achievableSetD_proj_subset_DInf (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.2)) '' achievableSetD pXZ d ⊆ achievableSetDInf pXZ d := by
  rintro _ ⟨⟨R, Rc, Δ⟩, ⟨hR, hRc, hΔ, c, hdist, htv⟩, rfl⟩
  refine ⟨hR, hΔ, fun n ↦ (c n).toDCodeInf hRc, ?_, ?_⟩
  · simpa only [dCodeInfLaw_toDCodeInf_lintegral_seqDistortion pXZ hd hRc] using hdist
  · simpa only [dCodeInfLaw_toDCodeInf_map_codeY pXZ hRc] using htv
theorem achievableSetDPerfect_proj_subset_DInfPerfect (pXZ : Measure (𝓧 × 𝓩))
    [IsProbabilityMeasure pXZ] {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.2)) '' achievableSetDPerfect pXZ d ⊆
      achievableSetDInfPerfect pXZ d := by
  rintro _ ⟨⟨R, Rc, Δ⟩, ⟨hR, hRc, hΔ, c, hdist, N, hperf⟩, rfl⟩
  refine ⟨hR, hΔ, fun n ↦ (c n).toDCodeInf hRc, ?_, N, ?_⟩
  · simpa only [dCodeInfLaw_toDCodeInf_lintegral_seqDistortion pXZ hd hRc] using hdist
  · intro n hn; simpa only [dCodeInfLaw_toDCodeInf_map_codeY pXZ hRc] using hperf n hn
end InfAchievability

end Achievability

section UniformIntegrability

/-- Uniform integrability of $(d, p)$ (`Def 4`), guarded with `ENNReal` Lebesgue integrals. -/
def IsUniformlyIntegrable {𝓧 : Type u} [MeasurableSpace 𝓧]
    (d : 𝓧 → 𝓧 → ℝ) (p : Measure 𝓧) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → 𝓧), Measurable X → Measurable Y → P.map X = p → P.map Y = p →
      ∀ (B : Set Ω), MeasurableSet B → P B ≤ ENNReal.ofReal τ →
      ∫⁻ ω in B, ENNReal.ofReal (d (X ω) (Y ω)) ∂P ≤ ENNReal.ofReal ε

theorem isUniformlyIntegrable_iff {𝓧 : Type u} [MeasurableSpace 𝓧]
    (d : 𝓧 → 𝓧 → ℝ) (p : Measure 𝓧) :
    IsUniformlyIntegrable d p ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X Y : Ω → 𝓧), Measurable X → Measurable Y → P.map X = p → P.map Y = p →
          ∀ (B : Set Ω), MeasurableSet B → P B ≤ ENNReal.ofReal τ →
          ∫⁻ ω in B, ENNReal.ofReal (d (X ω) (Y ω)) ∂P ≤ ENNReal.ofReal ε := Iff.rfl

/-- Transfer `IsUniformlyIntegrable` to an arbitrary probability space `Ω' : Type v` in any
universe `v` and almost-everywhere measurable random variables. -/
theorem IsUniformlyIntegrable.setLIntegral_le {𝓧 : Type u} [MeasurableSpace 𝓧]
    {d : 𝓧 → 𝓧 → ℝ} {p : Measure 𝓧} (hui : IsUniformlyIntegrable d p)
    (hd : Measurable (Function.uncurry d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
        {X Y : Ω' → 𝓧}, AEMeasurable X P → AEMeasurable Y P → P.map X = p → P.map Y = p →
        ∀ {B : Set Ω'}, MeasurableSet B → P B ≤ ENNReal.ofReal τ →
        ∫⁻ ω in B, ENNReal.ofReal (d (X ω) (Y ω)) ∂P ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨τ, hτ, hbound⟩ := hui ε hε
  refine ⟨τ, hτ, fun {Ω'} _ P _ X Y hX hY hPX hPY B hB hPB ↦ ?_⟩
  let X₀ := hX.mk X; let Y₀ := hY.mk Y
  let φ : Ω' → (𝓧 × 𝓧) × Bool := fun ω ↦ ((X₀ ω, Y₀ ω), if ω ∈ B then true else false)
  have hφ : Measurable φ :=
    (hX.measurable_mk.prodMk hY.measurable_mk).prodMk (Measurable.ite hB measurable_const
      measurable_const)
  let P' : Measure ((𝓧 × 𝓧) × Bool) := P.map φ
  have hP' : IsProbabilityMeasure P' :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let X' : (𝓧 × 𝓧) × Bool → 𝓧 := fun q ↦ q.1.1
  let Y' : (𝓧 × 𝓧) × Bool → 𝓧 := fun q ↦ q.1.2
  have hX' : Measurable X' := measurable_fst.fst
  have hY' : Measurable Y' := measurable_fst.snd
  let B' : Set ((𝓧 × 𝓧) × Bool) := {q | q.2 = true}
  have hB' : MeasurableSet B' := (measurableSet_singleton true).preimage measurable_snd
  have hpre : φ ⁻¹' B' = B := by ext ω; simp [φ, B']
  have hPX' : P'.map X' = p := by
    rw [Measure.map_map hX' hφ, show X' ∘ φ = X₀ from rfl, ← Measure.map_congr hX.ae_eq_mk, hPX]
  have hPY' : P'.map Y' = p := by
    rw [Measure.map_map hY' hφ, show Y' ∘ φ = Y₀ from rfl, ← Measure.map_congr hY.ae_eq_mk, hPY]
  have hPB' : P' B' ≤ ENNReal.ofReal τ := by rwa [Measure.map_apply hφ hB', hpre]
  have hbound' := hbound ((𝓧 × 𝓧) × Bool) P' X' Y' hX' hY' hPX' hPY' B' hB' hPB'
  have heq_int : ∫⁻ ω in B, ENNReal.ofReal (d (X ω) (Y ω)) ∂P =
      ∫⁻ q in B', ENNReal.ofReal (d (X' q) (Y' q)) ∂P' := by
    have hae : (fun ω ↦ ENNReal.ofReal (d (X ω) (Y ω))) =ᵐ[P.restrict B]
        (fun ω ↦ ENNReal.ofReal (d (X₀ ω) (Y₀ ω))) := by
      filter_upwards [ae_restrict_of_ae hX.ae_eq_mk, ae_restrict_of_ae hY.ae_eq_mk]
        with ω hx hy; rw [hx, hy]
    have hmeas_g : Measurable fun q : (𝓧 × 𝓧) × Bool ↦ ENNReal.ofReal (d (X' q) (Y' q)) :=
      ENNReal.measurable_ofReal.comp (hd.comp (hX'.prodMk hY'))
    rw [lintegral_congr_ae hae, ← lintegral_indicator hB, ← lintegral_indicator hB',
      lintegral_map (hmeas_g.indicator hB') hφ]
    congr 1; ext ω; by_cases hω : ω ∈ B
    · have hω' : φ ω ∈ B' := by rw [← Set.mem_preimage, hpre]; exact hω
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
    · have hω' : φ ω ∉ B' := by rw [← Set.mem_preimage, hpre]; exact hω
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
  rwa [heq_int]

theorem isUniformlyIntegrable_of_bound {𝓧 : Type u} [MeasurableSpace 𝓧]
    (d : 𝓧 → 𝓧 → ℝ) (p : Measure 𝓧) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ x y, d x y ≤ M) :
    IsUniformlyIntegrable d p := by
  intro ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun Ω _ P _ X Y _ _ _ _ B hB hPB ↦ ?_⟩
  calc ∫⁻ ω in B, ENNReal.ofReal (d (X ω) (Y ω)) ∂P
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂P :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle (X ω) (Y ω))
    _ = ENNReal.ofReal M * P B := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (ε / (M + 1)) := by gcongr
    _ = ENNReal.ofReal (M * (ε / (M + 1))) := (ENNReal.ofReal_mul hM).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        have hpos : 0 < M + 1 := by linarith
        rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith)

end UniformIntegrability

section SingleLetter

/-- Source $X$. -/ def slX {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : 𝓧 := q.1
/-- Side info $Z$. -/ def slZ {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : 𝓩 := q.2.1
/-- Auxiliary $V$. -/ def slV {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : 𝒱 := q.2.2.1
/-- Output $Y$. -/ def slY {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : 𝓧 := q.2.2.2
theorem slX_def {𝓧 𝓩 𝒱 : Type*} : (slX : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓧) = fun q ↦ q.1 := (rfl)
theorem slZ_def {𝓧 𝓩 𝒱 : Type*} : (slZ : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓩) = fun q ↦ q.2.1 := (rfl)
theorem slV_def {𝓧 𝓩 𝒱 : Type*} : (slV : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝒱) = fun q ↦ q.2.2.1 := (rfl)
theorem slY_def {𝓧 𝓩 𝒱 : Type*} : (slY : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓧) = fun q ↦ q.2.2.2 := (rfl)
@[simp] theorem slX_apply {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : slX q = q.1 := (rfl)
@[simp] theorem slZ_apply {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : slZ q = q.2.1 := (rfl)
@[simp] theorem slV_apply {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : slV q = q.2.2.1 := (rfl)
@[simp] theorem slY_apply {𝓧 𝓩 𝒱 : Type*} (q : 𝓧 × 𝓩 × 𝒱 × 𝓧) : slY q = q.2.2.2 := (rfl)

section SlMeasurable
variable {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
@[fun_prop] theorem measurable_slX : Measurable (slX : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓧) := by
  rw [slX_def]; fun_prop
@[fun_prop] theorem measurable_slZ : Measurable (slZ : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓩) := by
  rw [slZ_def]; fun_prop
@[fun_prop] theorem measurable_slV : Measurable (slV : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝒱) := by
  rw [slV_def]; fun_prop
@[fun_prop] theorem measurable_slY : Measurable (slY : 𝓧 × 𝓩 × 𝒱 × 𝓧 → 𝓧) := by
  rw [slY_def]; fun_prop
end SlMeasurable

/-- Single-letter distribution domain $\mathcal{D}_D$ (`eq:def_D_D`). -/
def InSingleLetterDomainD {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩] (pXZ : Measure (𝓧 × 𝓩))
    (𝒱 : Type*) [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) : Prop :=
  ∃ (_ : IsProbabilityMeasure p), p.map (fun q ↦ (slX q, slZ q)) = pXZ ∧
    p.map slY = pXZ.fst ∧ slZ ⟂ᵢ[slX, measurable_slX; p] slV ∧
    slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY ∧
    mutualInfoRV slZ slV p ≠ ∞

/-- Single-letter distribution domain $\mathcal{D}_{E\text{-}D}$ (`eq:def_D_E_D`). -/
def InSingleLetterDomainED {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩] (pXZ : Measure (𝓧 × 𝓩))
    (𝒱 : Type*) [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) : Prop :=
  ∃ (_ : IsProbabilityMeasure p), p.map (fun q ↦ (slX q, slZ q)) = pXZ ∧
    p.map slY = pXZ.fst ∧
    slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY ∧
    mutualInfoRV slZ slV p ≠ ∞

section DomainAPI
variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
  [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩]
  {pXZ : Measure (𝓧 × 𝓩)} {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
  {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)}

theorem InSingleLetterDomainD.isProbabilityMeasure (h : InSingleLetterDomainD pXZ 𝒱 p) :
    IsProbabilityMeasure p := h.1
theorem InSingleLetterDomainD.map_XZ (h : InSingleLetterDomainD pXZ 𝒱 p) :
    p.map (fun q ↦ (slX q, slZ q)) = pXZ := h.2.1
theorem InSingleLetterDomainD.map_Y (h : InSingleLetterDomainD pXZ 𝒱 p) :
    p.map slY = pXZ.fst := h.2.2.1
theorem InSingleLetterDomainD.markov_ZXV (h : InSingleLetterDomainD pXZ 𝒱 p) :
    have : IsProbabilityMeasure p := h.isProbabilityMeasure
    slZ ⟂ᵢ[slX, measurable_slX; p] slV := h.2.2.2.1
theorem InSingleLetterDomainD.markov_XZVY (h : InSingleLetterDomainD pXZ 𝒱 p) :
    have : IsProbabilityMeasure p := h.isProbabilityMeasure
    slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY :=
  h.2.2.2.2.1
theorem InSingleLetterDomainD.mutualInfo_ZV_ne_top (h : InSingleLetterDomainD pXZ 𝒱 p) :
    mutualInfoRV slZ slV p ≠ ∞ := h.2.2.2.2.2
theorem InSingleLetterDomainD.inSingleLetterDomainED (h : InSingleLetterDomainD pXZ 𝒱 p) :
    InSingleLetterDomainED pXZ 𝒱 p := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem InSingleLetterDomainED.isProbabilityMeasure (h : InSingleLetterDomainED pXZ 𝒱 p) :
    IsProbabilityMeasure p := h.1
theorem InSingleLetterDomainED.map_XZ (h : InSingleLetterDomainED pXZ 𝒱 p) :
    p.map (fun q ↦ (slX q, slZ q)) = pXZ := h.2.1
theorem InSingleLetterDomainED.map_Y (h : InSingleLetterDomainED pXZ 𝒱 p) :
    p.map slY = pXZ.fst := h.2.2.1
theorem InSingleLetterDomainED.markov_XZVY (h : InSingleLetterDomainED pXZ 𝒱 p) :
    have : IsProbabilityMeasure p := h.isProbabilityMeasure
    slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY := h.2.2.2.1
theorem InSingleLetterDomainED.mutualInfo_ZV_ne_top (h : InSingleLetterDomainED pXZ 𝒱 p) :
    mutualInfoRV slZ slV p ≠ ∞ := h.2.2.2.2
theorem inSingleLetterDomainD_iff : InSingleLetterDomainD pXZ 𝒱 p ↔
    ∃ (_ : IsProbabilityMeasure p), p.map (fun q ↦ (slX q, slZ q)) = pXZ ∧
      p.map slY = pXZ.fst ∧ slZ ⟂ᵢ[slX, measurable_slX; p] slV ∧
      slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY ∧
      mutualInfoRV slZ slV p ≠ ∞ := Iff.rfl
theorem inSingleLetterDomainED_iff : InSingleLetterDomainED pXZ 𝒱 p ↔
    ∃ (_ : IsProbabilityMeasure p), p.map (fun q ↦ (slX q, slZ q)) = pXZ ∧
      p.map slY = pXZ.fst ∧
      slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY ∧
      mutualInfoRV slZ slV p ≠ ∞ := Iff.rfl
end DomainAPI

section Regions
variable {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
  [StandardBorelSpace 𝓧] [StandardBorelSpace 𝓩]

/-- Single-letter region $\mathcal{S}_{D,\infty}$ (`eq:def_S_D_infty`). -/
def singleLetterRegionDInf (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱) (_ : MeasurableSpace 𝒱)
    (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainD pXZ 𝒱 p),
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
      ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2}

/-- Single-letter region $\mathcal{S}_{E\text{-}D,\infty}$ (`eq:def_S_E_D`). -/
def singleLetterRegionEDInf (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱) (_ : MeasurableSpace 𝒱)
    (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainED pXZ 𝒱 p),
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
      ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2}

/-- Single-letter region $\mathcal{S}_D$ (`eq:def_S_D`). -/
def singleLetterRegionD (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 ∧ ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱)
    (_ : MeasurableSpace 𝒱) (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainD pXZ 𝒱 p),
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
      mutualInfoRV slY slV p ≤
        ENNReal.ofReal ((r.1 + r.2.1) * Real.log 2) + mutualInfoRV slZ slV p ∧
      ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2.2}

theorem mem_singleLetterRegionDInf_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {r : ℝ × ℝ} :
    r ∈ singleLetterRegionDInf pXZ d ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
      ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱) (_ : MeasurableSpace 𝒱)
        (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
        (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainD pXZ 𝒱 p),
        have : IsProbabilityMeasure p := hp.isProbabilityMeasure
        have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
        have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
        condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
          ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2 := Iff.rfl

theorem mem_singleLetterRegionEDInf_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {r : ℝ × ℝ} :
    r ∈ singleLetterRegionEDInf pXZ d ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
      ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱) (_ : MeasurableSpace 𝒱)
        (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
        (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainED pXZ 𝒱 p),
        have : IsProbabilityMeasure p := hp.isProbabilityMeasure
        have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
        have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
        condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
          ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2 := Iff.rfl

theorem mem_singleLetterRegionD_iff {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {r : ℝ × ℝ × ℝ} :
    r ∈ singleLetterRegionD pXZ d ↔ 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 ∧
      ∃ (𝒱 : Type u) (_ : TopologicalSpace 𝒱) (_ : MeasurableSpace 𝒱)
        (_ : BorelSpace 𝒱) (_ : PolishSpace 𝒱)
        (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (hp : InSingleLetterDomainD pXZ 𝒱 p),
        have : IsProbabilityMeasure p := hp.isProbabilityMeasure
        have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
        have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
        condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (r.1 * Real.log 2) ∧
          mutualInfoRV slY slV p ≤
            ENNReal.ofReal ((r.1 + r.2.1) * Real.log 2) + mutualInfoRV slZ slV p ∧
          ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal r.2.2 := Iff.rfl

theorem singleLetterRegionD_subset_DInf (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) :
    (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.2)) '' singleLetterRegionD pXZ d ⊆
      singleLetterRegionDInf pXZ d := by
  rintro _ ⟨⟨R, Rc, Δ⟩, ⟨hR, _, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hI, _, hD⟩, rfl⟩
  exact ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hI, hD⟩

theorem singleLetterRegionDInf_subset_EDInf (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) :
    singleLetterRegionDInf pXZ d ⊆ singleLetterRegionEDInf pXZ d := by
  rintro ⟨R, Δ⟩ ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hI, hD⟩
  exact ⟨hR, hΔ, 𝒱, htop, hmeas, hborel, hpolish, p, hp.inSingleLetterDomainED, hI, hD⟩
end Regions

/-- Conditional independence $X \perp_P Y \mid Z$ is equivalent to vanishing conditional mutual
information $I_P(X; Y \mid Z) = 0$ on standard Borel spaces. -/
theorem condIndepFun_iff_condMutualInfoRV_eq_zero {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    X ⟂ᵢ[Z, hZ; P] Y ↔ condMutualInfoRV X Y Z P = 0 := by
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  have hm_ρ : Measurable fun ω ↦ (Z ω, (X ω, Y ω)) := hZ.prodMk (hX.prodMk hY)
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hm_ρ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ.aemeasurable (hX.prodMk hY).aemeasurable
  have hmeas_mi : Measurable fun z ↦ mutualInfo (ρ.condKernel z) := by
    have heq : (fun z ↦ mutualInfo (ρ.condKernel z)) = fun z ↦ klDiv (ρ.condKernel z)
        (Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel) z) := by
      ext z; rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]; rfl
    rw [heq]
    exact Kernel.measurable_klDiv ρ.condKernel
      (Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel))
  constructor
  · intro hind
    rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ] at hind
    have hcomp : ρ = ρ.fst ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P) := by
      rw [hfst, Measure.compProd_eq_comp_prod]; exact hind
    have hae := eq_condKernel_of_measure_eq_compProd (condDistrib X Z P ×ₖ condDistrib Y Z P) hcomp
    rw [condMutualInfoRV_def]
    refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans lintegral_zero
    rw [← hz, Kernel.prod_apply, mutualInfo_prod]
  · intro h0
    rw [condMutualInfoRV_def, lintegral_eq_zero_iff hmeas_mi] at h0
    have hprod_ae : ρ.condKernel =ᵐ[ρ.fst] Kernel.fst ρ.condKernel ×ₖ Kernel.snd ρ.condKernel := by
      filter_upwards [h0] with z hz
      rw [Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
      exact (mutualInfo_eq_zero_iff (ρ := ρ.condKernel z)).1 hz
    have hdisj : ρ = ρ.fst ⊗ₘ (Kernel.fst ρ.condKernel ×ₖ Kernel.snd ρ.condKernel) := by
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      exact Measure.compProd_congr hprod_ae
    have hfst_cond : Kernel.fst ρ.condKernel =ᵐ[P.map Z] condDistrib X Z P := by
      have hZX : P.map (fun ω ↦ (Z ω, X ω)) = (P.map Z) ⊗ₘ Kernel.fst ρ.condKernel := by
        have hm : P.map (fun ω ↦ (Z ω, X ω)) = ρ.map (Prod.map id Prod.fst) := by
          rw [Measure.map_map (measurable_id.prodMap measurable_fst) hm_ρ]; rfl
        rw [hm, ← hfst]; conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
        rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
      exact (condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hX.aemeasurable hZX).symm
    have hsnd_cond : Kernel.snd ρ.condKernel =ᵐ[P.map Z] condDistrib Y Z P := by
      have hZY : P.map (fun ω ↦ (Z ω, Y ω)) = (P.map Z) ⊗ₘ Kernel.snd ρ.condKernel := by
        have hm : P.map (fun ω ↦ (Z ω, Y ω)) = ρ.map (Prod.map id Prod.snd) := by
          rw [Measure.map_map (measurable_id.prodMap measurable_snd) hm_ρ]; rfl
        rw [hm, ← hfst]; conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
        rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq]
      exact (condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hY.aemeasurable hZY).symm
    have hkern_eq : Kernel.fst ρ.condKernel ×ₖ Kernel.snd ρ.condKernel =ᵐ[P.map Z]
        condDistrib X Z P ×ₖ condDistrib Y Z P := by
      filter_upwards [hfst_cond, hsnd_cond] with z hz₁ hz₂
      rw [Kernel.prod_apply, Kernel.prod_apply, hz₁, hz₂]
    rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ,
      ← Measure.compProd_eq_comp_prod, ← hfst, ← Measure.compProd_congr (hfst ▸ hkern_eq)]
    exact hdisj

theorem condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] :
    have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    slZ ⟂ᵢ[slX, measurable_slX; p] slV ↔ condMutualInfoRV slZ slV slX p = 0 := by
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  exact condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slZ measurable_slV measurable_slX p

theorem condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] :
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
    slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY ↔
      condMutualInfoRV slX slY (fun q ↦ (slZ q, slV q)) p = 0 := by
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  exact condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slX measurable_slY
    (measurable_slZ.prodMk measurable_slV) p

end SingleLetter

section Witnesses

/-- Joint non-vacuity witness on `Bool`: there exist a correlated joint law $p_{X,Z}$ on
`Bool × Bool`, a nontrivial distortion measure $d$ such that $(d, p_X)$ is uniformly integrable,
and a single-letter law $p \in \mathcal{D}_D$ with $I(X; Z) > 0$, $I(Z; V) > 0$, and
$(0, 0, 0) \in \mathcal{S}_D(p_{X,Z}, d)$. -/
theorem exists_bool_inSingleLetterDomainD_and_ui_witness :
    ∃ (pXZ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure pXZ)
      (d : Bool → Bool → ℝ) (p : Measure (Bool × Bool × Bool × Bool)),
      IsDistortionMeasure d ∧ (∃ x y, 0 < d x y) ∧
        IsUniformlyIntegrable d pXZ.fst ∧ InSingleLetterDomainD pXZ Bool p ∧
        0 < mutualInfoRV slX slZ p ∧ 0 < mutualInfoRV slZ slV p ∧
        (0, 0, 0) ∈ singleLetterRegionD pXZ d := by
  classical
  let pXZ := InformationTheory.diagonalBoolMeasure
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  let φ₀ : Bool → Bool × Bool × Bool × Bool := fun b ↦ (b, b, b, b)
  let p : Measure (Bool × Bool × Bool × Bool) := InformationTheory.uniformBoolMeasure.map φ₀
  have hφ₀ : Measurable φ₀ := Measurable.of_discrete
  have hd : IsDistortionMeasure d :=
    ⟨fun x y ↦ by dsimp [d]; split_ifs <;> norm_num, Measurable.of_discrete⟩
  have hui : IsUniformlyIntegrable d pXZ.fst :=
    isUniformlyIntegrable_of_bound d pXZ.fst (M := 1) (by norm_num) fun x y ↦ by
      dsimp [d]; split_ifs <;> norm_num
  have hp_prob : IsProbabilityMeasure p :=
    ⟨by rw [Measure.map_apply hφ₀ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hdiag : ∀ (f g : Bool × Bool × Bool × Bool → Bool),
      (∀ b, f (φ₀ b) = b) → (∀ b, g (φ₀ b) = b) →
      p.map (fun q ↦ (f q, g q)) = InformationTheory.diagonalBoolMeasure := by
    intro f g hf hg
    rw [show p = InformationTheory.uniformBoolMeasure.map φ₀ from rfl,
      Measure.map_map (Measurable.of_discrete : Measurable fun q ↦ (f q, g q)) hφ₀,
      show ((fun q ↦ (f q, g q)) ∘ φ₀) = fun b ↦ (b, b) from funext fun b ↦ by simp [hf b, hg b]]
    exact InformationTheory.diagonalBoolMeasure_def.symm
  have hmap_XZ : p.map (fun q ↦ (slX q, slZ q)) = pXZ := hdiag slX slZ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hmap_Y : p.map slY = pXZ.fst := by
    rw [InformationTheory.fst_diagonalBoolMeasure, show p = InformationTheory.uniformBoolMeasure.map
      φ₀ from rfl, Measure.map_map measurable_slY hφ₀]; exact Measure.map_id
  have hae_coord : ∀ {f g : Bool × Bool × Bool × Bool → Bool},
      (∀ b, f (φ₀ b) = b) → (∀ b, g (φ₀ b) = b) → f =ᵐ[p] g := by
    intro f g hf hg
    rw [Filter.EventuallyEq, show p = InformationTheory.uniformBoolMeasure.map φ₀ from rfl,
      ae_map_iff hφ₀.aemeasurable (measurableSet_eq_fun Measurable.of_discrete
        Measurable.of_discrete)]
    exact ae_of_all _ fun b ↦ (hf b).trans (hg b).symm
  have hZXV : slZ ⟂ᵢ[slX, measurable_slX; p] slV := by
    have heq : (slV : Bool × Bool × Bool × Bool → Bool) =ᵐ[p] slX :=
      hae_coord (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hself' := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slX
      measurable_slZ measurable_slX).1 (condIndepFun_self_right (μ := p) measurable_slZ
      measurable_slX)
    rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slV measurable_slZ
      measurable_slX, condDistrib_congr_left heq, condDistrib_congr_left heq]; exact hself'
  have hXZVY : slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)),
      (measurable_slZ.prodMk measurable_slV); p] slY := by
    have heq : (slY : Bool × Bool × Bool × Bool → Bool) =ᵐ[p]
        (Prod.snd ∘ fun q ↦ (slZ q, slV q)) := hae_coord (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hbase := (condIndepFun_self_right (μ := p) measurable_slX
      (measurable_slZ.prodMk measurable_slV)).comp measurable_id measurable_snd
    have hbase' := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
      (measurable_snd.comp (measurable_slZ.prodMk measurable_slV)) measurable_slX
      (measurable_slZ.prodMk measurable_slV)).1 hbase
    rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slY measurable_slX
      (measurable_slZ.prodMk measurable_slV), condDistrib_congr_left heq,
      condDistrib_congr_left heq]; exact hbase'
  have hmi_ZV : mutualInfoRV slZ slV p = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, hdiag slZ slV (fun _ ↦ rfl) (fun _ ↦ rfl),
      InformationTheory.mutualInfo_diagonalBoolMeasure]
  have hmi_XZ : mutualInfoRV slX slZ p = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, hmap_XZ, InformationTheory.mutualInfo_diagonalBoolMeasure]
  have hmi_YV : mutualInfoRV slY slV p = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, hdiag slY slV (fun _ ↦ rfl) (fun _ ↦ rfl),
      InformationTheory.mutualInfo_diagonalBoolMeasure]
  have hdom : InSingleLetterDomainD pXZ Bool p :=
    ⟨hp_prob, hmap_XZ, hmap_Y, hZXV, hXZVY, by rw [hmi_ZV]; exact ENNReal.ofReal_ne_top⟩
  have hpos_log : 0 < ENNReal.ofReal (Real.log 2) :=
    ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  have hcmi : condMutualInfoRV slX slV slZ p = 0 := by
    rw [← condIndepFun_iff_condMutualInfoRV_eq_zero measurable_slX measurable_slV measurable_slZ p]
    have heqX : (slX : Bool × Bool × Bool × Bool → Bool) =ᵐ[p] slZ :=
      hae_coord (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hself' := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slV
      measurable_slZ measurable_slZ).1 (condIndepFun_self_left (μ := p) measurable_slV
      measurable_slZ)
    have hcongr1 : condDistrib slV (fun ω ↦ (slZ ω, slX ω)) p =
        condDistrib slV (fun ω ↦ (slZ ω, slZ ω)) p :=
      condDistrib_congr_right (μ := p) (Y := slV) (X := fun ω ↦ (slZ ω, slX ω))
        (X' := fun ω ↦ (slZ ω, slZ ω)) (by filter_upwards [heqX] with q hq; exact Prod.ext rfl hq)
    have hcongr2 : Measure.map (fun ω ↦ (slZ ω, slX ω)) p =
        Measure.map (fun ω ↦ (slZ ω, slZ ω)) p :=
      Measure.map_congr (by filter_upwards [heqX] with q hq; exact Prod.ext rfl hq)
    rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slV measurable_slX
      measurable_slZ, hcongr1, hcongr2]
    exact hself'
  have hdist0 : ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p = 0 := by
    have hmg : Measurable fun q : Bool × Bool × Bool × Bool ↦ ENNReal.ofReal (d (slX q) (slY q)) :=
      ENNReal.measurable_ofReal.comp (hd.measurable.comp (measurable_slX.prodMk measurable_slY))
    rw [show p = InformationTheory.uniformBoolMeasure.map φ₀ from rfl, lintegral_map hmg hφ₀]
    simp [d, φ₀]
  refine ⟨pXZ, inferInstance, d, p, hd, ⟨false, true, by simp [d]⟩, hui, hdom,
    by rw [hmi_XZ]; exact hpos_log, by rw [hmi_ZV]; exact hpos_log,
    ⟨le_rfl, le_rfl, le_rfl, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
      p, hdom, by rw [hcmi]; exact bot_le, by rw [hmi_YV, hmi_ZV]; norm_num,
      by rw [hdist0]; exact bot_le⟩⟩
end Witnesses

end Papers.arxiv_2305_13116
