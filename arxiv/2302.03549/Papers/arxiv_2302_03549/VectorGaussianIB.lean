module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v3), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2302_03549.Defs

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Parallel QPSK and Vector Gaussian Mixture Information Bottleneck

This module formalizes the QPSK parallel-channel extension, the multivariate binary Gaussian
mixture information bottleneck (IB) problem, the coordinatewise product representation channel,
mutual-information subadditivity over product channels, and achievability transfer from entrywise
scalar IB problems to the vector IB problem from Remark 4, Section IV, and Appendix C of
`arXiv:2302.03549v3`.

## Main declarations

* `Papers.arxiv_2302_03549.qpskSourceMeasure`, `Papers.arxiv_2302_03549.awgnQpskKernel`,
  `Papers.arxiv_2302_03549.qpskProductChannel`,
  `Papers.arxiv_2302_03549.mutualInfo_gmmProd_compProd_qpskProductChannel`,
  `Papers.arxiv_2302_03549.toReal_mutualInfo_qpskSource_compProd_qpskProductChannel`.
* `Papers.arxiv_2302_03549.vectorAwgnBpskKernel`, `Papers.arxiv_2302_03549.vectorBpskAwgnJoint`,
  `Papers.arxiv_2302_03549.vectorGmmMeasure`,
  `Papers.arxiv_2302_03549.map_eval_vectorGmmMeasure`,
  `Papers.arxiv_2302_03549.vectorIbComplexity`, `Papers.arxiv_2302_03549.vectorIbRelevance`,
  `Papers.arxiv_2302_03549.vectorIbAchievableSet`,
  `Papers.arxiv_2302_03549.vectorIbOptimalRate`.
* `Papers.arxiv_2302_03549.coordProductKernel`, `Papers.arxiv_2302_03549.prefixCoordKernel`,
  `Papers.arxiv_2302_03549.mutualInfo_prefix_coordProductKernel_succ_le`,
  `Papers.arxiv_2302_03549.mutualInfo_compProd_coordProductKernel_le_sum`,
  `Papers.arxiv_2302_03549.vectorIbComplexity_coordProductKernel_le_sum`.
* `Papers.arxiv_2302_03549.vectorCoordIbAchievableSet`,
  `Papers.arxiv_2302_03549.vectorCoordIbOptimalRate`,
  `Papers.arxiv_2302_03549.vectorCoordIbOptimalRate_le_vectorIbOptimalRate`.

## Source correspondence

* Remark 4 (`paper_v7.tex:687-689`): `qpskSourceMeasure`, `awgnQpskKernel`, `qpskProductChannel`,
  `awgnQpskKernel_comp_qpskSourceMeasure`, `mutualInfo_gmmProd_compProd_qpskProductChannel`,
  `toReal_mutualInfo_qpskSource_compProd_qpskProductChannel`.
* `\label{sec: application}`,
  `\label{eq:security constr}` (`paper_v7.tex:691-708`): `vectorAwgnBpskKernel`,
  `vectorBpskAwgnJoint`, `vectorGmmMeasure`, `map_eval_vectorGmmMeasure`, `vectorIbComplexity`,
  `vectorIbRelevance`, `vectorIbAchievableSet`, `vectorIbOptimalRate`.
* `\label{eq:obj_func_entry}`, `\label{eq:rate allocation}`
  (`paper_v7.tex:709-723`): `coordProductKernel`, `vectorCoordIbAchievableSet`,
  `vectorCoordIbOptimalRate`, `vectorIbComplexity_coordProductKernel_le_of_sum_le`,
  `vectorIbRelevance_coordProductKernel_le_vectorIbOptimalRate`,
  `vectorCoordIbOptimalRate_le_vectorIbOptimalRate`.
* `\label{sec:achievability proof}`, `\label{eq:by markov again}`
  (`paper_v7.tex:3513-3546`): `prefixCoordKernel`, `mutualInfo_prefix_coordProductKernel_succ_le`,
  `mutualInfo_compProd_coordProductKernel_add_multiInfo`,
  `mutualInfo_compProd_coordProductKernel_le_sum`, `vectorIbComplexity_coordProductKernel_le_sum`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_03549

/-! ### Internal kernel and mutual-information helpers -/

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : Measure α) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_cons ha
    rw [heq, Finset.sum_cons, lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

section InternalHelpers

variable {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
  [MeasurableSpace β₁] [MeasurableSpace β₂]

private lemma comap_fst_prod_comap_snd_eq_parallelComp
    (κ₁ : Kernel α₁ β₁) [IsSFiniteKernel κ₁] (κ₂ : Kernel α₂ β₂) [IsSFiniteKernel κ₂] :
    (κ₁.comap Prod.fst measurable_fst) ×ₖ (κ₂.comap Prod.snd measurable_snd) = κ₁ ∥ₖ κ₂ := by
  ext x : 1
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, Kernel.parallelComp_apply]

private lemma parallelComp_comp_prod_measure
    (μ₁ : Measure α₁) [SFinite μ₁] (μ₂ : Measure α₂) [SFinite μ₂]
    (κ₁ : Kernel α₁ β₁) [IsSFiniteKernel κ₁] (κ₂ : Kernel α₂ β₂) [IsSFiniteKernel κ₂] :
    (κ₁ ∥ₖ κ₂) ∘ₘ (μ₁.prod μ₂) = (κ₁ ∘ₘ μ₁).prod (κ₂ ∘ₘ μ₂) := by
  rw [← Kernel.id_parallelComp_comp_parallelComp_id (κ := κ₂) (η := κ₁),
    ← Measure.comp_assoc, ← Measure.prod_comp_left, ← Measure.prod_comp_right]

private lemma mutualInfo_prod_compProd_parallelComp
    [MeasurableSpace.CountablyGenerated β₁] [MeasurableSpace.CountablyGenerated β₂]
    (μ₁ : Measure α₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure α₂) [IsProbabilityMeasure μ₂]
    (κ₁ : Kernel α₁ β₁) [IsMarkovKernel κ₁] (κ₂ : Kernel α₂ β₂) [IsMarkovKernel κ₂] :
    mutualInfo ((μ₁.prod μ₂) ⊗ₘ (κ₁ ∥ₖ κ₂)) = mutualInfo (μ₁ ⊗ₘ κ₁) + mutualInfo (μ₂ ⊗ₘ κ₂) := by
  rw [← channelMutualInfo_def, ← channelMutualInfo_def, ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv,
    channelMutualInfo_eq_lintegral_klDiv]
  have hm₁ : Measurable (fun a₁ : α₁ ↦ klDiv (κ₁ a₁) (κ₁ ∘ₘ μ₁)) :=
    Kernel.measurable_klDiv κ₁ (Kernel.const α₁ (κ₁ ∘ₘ μ₁))
  have hm₂ : Measurable (fun a₂ : α₂ ↦ klDiv (κ₂ a₂) (κ₂ ∘ₘ μ₂)) :=
    Kernel.measurable_klDiv κ₂ (Kernel.const α₂ (κ₂ ∘ₘ μ₂))
  have hcongr : ∀ x : α₁ × α₂, klDiv ((κ₁ ∥ₖ κ₂) x) ((κ₁ ∥ₖ κ₂) ∘ₘ (μ₁.prod μ₂)) =
      klDiv (κ₁ x.1) (κ₁ ∘ₘ μ₁) + klDiv (κ₂ x.2) (κ₂ ∘ₘ μ₂) := fun x ↦ by
    rw [Kernel.parallelComp_apply, parallelComp_comp_prod_measure, TauCeti.klDiv_prod_prod]
  simp_rw [hcongr]
  have hm₁' : Measurable (fun x : α₁ × α₂ ↦ klDiv (κ₁ x.1) (κ₁ ∘ₘ μ₁)) := hm₁.comp measurable_fst
  rw [lintegral_add_left hm₁']
  have hfst : (μ₁.prod μ₂).map Prod.fst = μ₁ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (μ₁.prod μ₂).map Prod.snd = μ₂ := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hl₁ : ∫⁻ x : α₁ × α₂, klDiv (κ₁ x.1) (κ₁ ∘ₘ μ₁) ∂(μ₁.prod μ₂) =
      ∫⁻ x₁, klDiv (κ₁ x₁) (κ₁ ∘ₘ μ₁) ∂μ₁ := by
    simpa [hfst] using (lintegral_map hm₁ measurable_fst (μ := μ₁.prod μ₂)).symm
  have hl₂ : ∫⁻ x : α₁ × α₂, klDiv (κ₂ x.2) (κ₂ ∘ₘ μ₂) ∂(μ₁.prod μ₂) =
      ∫⁻ x₂, klDiv (κ₂ x₂) (κ₂ ∘ₘ μ₂) ∂μ₂ := by
    simpa [hsnd] using (lintegral_map hm₂ measurable_snd (μ := μ₁.prod μ₂)).symm
  rw [hl₁, hl₂]

private lemma mutualInfo_compProd_map_equiv
    (μ : Measure α₁) [IsProbabilityMeasure μ] (κ : Kernel α₁ β₁) [IsMarkovKernel κ]
    (e : β₁ ≃ᵐ β₂) : mutualInfo (μ ⊗ₘ κ.map e) = mutualInfo (μ ⊗ₘ κ) := by
  have : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ e.measurable
  apply le_antisymm
  · rw [Measure.compProd_map e.measurable]
    exact mutualInfo_map_prodMap_le _ measurable_id e.measurable
  · have hsymm : κ = (κ.map e).map e.symm := by
      ext a : 1
      rw [Kernel.map_apply _ e.symm.measurable, Kernel.map_apply _ e.measurable,
        MeasurableEquiv.map_symm_map]
    conv_lhs => rw [hsymm]
    rw [Measure.compProd_map e.symm.measurable]
    exact mutualInfo_map_prodMap_le _ measurable_id e.symm.measurable

private lemma mutualInfo_compProd_comap_eq [MeasurableSpace.CountablyGenerated β₂]
    (μ : Measure α₁) [IsProbabilityMeasure μ] {f : α₁ → α₂} (hf : Measurable f)
    (ξ : Kernel α₂ β₂) [IsMarkovKernel ξ] :
    mutualInfo (μ ⊗ₘ ξ.comap f hf) = mutualInfo ((μ.map f) ⊗ₘ ξ) := by
  have : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hbind : ξ.comap f hf ∘ₘ μ = ξ ∘ₘ μ.map f := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      lintegral_map (Kernel.measurable_coe ξ hs) hf]; rfl
  have hm : Measurable (fun b : α₂ ↦ klDiv (ξ b) (ξ ∘ₘ μ.map f)) :=
    Kernel.measurable_klDiv ξ (Kernel.const α₂ (ξ ∘ₘ μ.map f))
  rw [← channelMutualInfo_def, ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv, lintegral_map hm hf]
  exact lintegral_congr fun a ↦ by rw [Kernel.comap_apply, hbind]

private lemma mutualInfo_compProd_prod_le_add
    [MeasurableSpace.CountablyGenerated β₁] [MeasurableSpace.CountablyGenerated β₂]
    (μ : Measure α₁) [IsProbabilityMeasure μ]
    (η₁ : Kernel α₁ β₁) [IsMarkovKernel η₁] (η₂ : Kernel α₁ β₂) [IsMarkovKernel η₂] :
    mutualInfo (μ ⊗ₘ (η₁ ×ₖ η₂)) ≤ mutualInfo (μ ⊗ₘ η₁) + mutualInfo (μ ⊗ₘ η₂) := by
  have hm₁ : Measurable (fun a : α₁ ↦ klDiv (η₁ a) (η₁ ∘ₘ μ)) :=
    Kernel.measurable_klDiv η₁ (Kernel.const α₁ (η₁ ∘ₘ μ))
  rw [← channelMutualInfo_def, ← channelMutualInfo_def, ← channelMutualInfo_def]
  calc
    channelMutualInfo μ (η₁ ×ₖ η₂) ≤
        ∫⁻ a, klDiv ((η₁ ×ₖ η₂) a) ((η₁ ∘ₘ μ).prod (η₂ ∘ₘ μ)) ∂μ :=
      channelMutualInfo_le_lintegral_klDiv μ (η₁ ×ₖ η₂) ((η₁ ∘ₘ μ).prod (η₂ ∘ₘ μ))
    _ = ∫⁻ a, (klDiv (η₁ a) (η₁ ∘ₘ μ) + klDiv (η₂ a) (η₂ ∘ₘ μ)) ∂μ :=
      lintegral_congr fun a ↦ by rw [Kernel.prod_apply, TauCeti.klDiv_prod_prod]
    _ = channelMutualInfo μ η₁ + channelMutualInfo μ η₂ := by
      rw [lintegral_add_left hm₁, ← channelMutualInfo_eq_lintegral_klDiv,
        ← channelMutualInfo_eq_lintegral_klDiv]

end InternalHelpers

private lemma measurable_measure_pi_kernel :
    ∀ (n : ℕ) {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
      (η : Fin n → Kernel α γ) [∀ i, IsMarkovKernel (η i)],
      Measurable (fun a : α ↦ Measure.pi fun i ↦ η i a)
  | 0, α, γ, _, _, η, _ => by
    have hconst : (fun a : α ↦ Measure.pi fun i : Fin 0 ↦ η i a) =
        fun _ ↦ Measure.dirac isEmptyElim := funext fun _ ↦ Measure.pi_of_empty _
    rw [hconst]; exact measurable_const
  | n + 1, α, γ, _, _, η, hη => by
    let e : (Fin (n + 1) → γ) ≃ᵐ γ × (Fin n → γ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ γ) 0
    have hη' : ∀ j : Fin n, IsMarkovKernel (η (Fin.succAbove 0 j)) := fun j ↦ hη (Fin.succAbove 0 j)
    let η' : Kernel α (Fin n → γ) :=
      { toFun := fun a ↦ Measure.pi fun j ↦ η (Fin.succAbove 0 j) a
        measurable' := measurable_measure_pi_kernel n (fun j ↦ η (Fin.succAbove 0 j)) }
    have : IsMarkovKernel η' := ⟨fun a ↦ by
      change IsProbabilityMeasure (Measure.pi fun j ↦ η (Fin.succAbove 0 j) a); infer_instance⟩
    have : IsMarkovKernel (η 0) := hη 0
    let ζ : Kernel α (Fin (n + 1) → γ) := ((η 0) ×ₖ η').map e.symm
    have hζ : (fun a : α ↦ Measure.pi fun i ↦ η i a) = fun a ↦ ζ a := funext fun a ↦ by
      have hmap : (Measure.pi fun i ↦ η i a).map e = (η 0 a).prod (η' a) :=
        (measurePreserving_piFinSuccAbove (fun i ↦ η i a) 0).map_eq
      change Measure.pi (fun i ↦ η i a) = ((η 0 ×ₖ η').map e.symm) a
      rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply, ← hmap,
        MeasurableEquiv.map_symm_map]
    rw [hζ]; exact Kernel.measurable ζ

/-! ### Extension to QPSK parallel Gaussian mixture channels -/

/-- Independent two-bit QPSK source law `uniformBoolMeasure.prod uniformBoolMeasure`. -/
noncomputable def qpskSourceMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

lemma qpskSourceMeasure_def : qpskSourceMeasure = uniformBoolMeasure.prod uniformBoolMeasure := by
  rfl

/-- `qpskSourceMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureQpskSourceMeasure : IsProbabilityMeasure qpskSourceMeasure := by
  rw [qpskSourceMeasure_def]; infer_instance

/-- Parallel QPSK-AWGN channel mapping `(b₁, b₂) ∈ Bool × Bool` to independent in-phase and
quadrature Gaussian laws $\mathcal{N}(\beta_1 Y_1, 1) \otimes \mathcal{N}(\beta_2 Y_2, 1)$. -/
noncomputable def awgnQpskKernel (β₁ β₂ : ℝ) : Kernel (Bool × Bool) (ℝ × ℝ) :=
  ((awgnBpskKernel β₁).comap Prod.fst measurable_fst) ×ₖ
    ((awgnBpskKernel β₂).comap Prod.snd measurable_snd)

lemma awgnQpskKernel_def (β₁ β₂ : ℝ) : awgnQpskKernel β₁ β₂ =
    ((awgnBpskKernel β₁).comap Prod.fst measurable_fst) ×ₖ
      ((awgnBpskKernel β₂).comap Prod.snd measurable_snd) := by rfl

@[simp]
theorem awgnQpskKernel_apply (β₁ β₂ : ℝ) (b : Bool × Bool) :
    awgnQpskKernel β₁ β₂ b = (awgnBpskKernel β₁ b.1).prod (awgnBpskKernel β₂ b.2) := by
  rw [awgnQpskKernel_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

/-- `awgnQpskKernel` is a Markov kernel for any amplitudes `β₁, β₂ : ℝ`. -/
instance instIsMarkovKernelAwgnQpskKernel (β₁ β₂ : ℝ) : IsMarkovKernel (awgnQpskKernel β₁ β₂) := by
  rw [awgnQpskKernel_def]; infer_instance

/-- Parallel product representation channel applying scalar channels `κ₁` and `κ₂` independently
to the in-phase and quadrature observations `(x₁, x₂) ∈ ℝ × ℝ`. -/
noncomputable def qpskProductChannel (κ₁ κ₂ : Kernel ℝ ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (κ₁.comap Prod.fst measurable_fst) ×ₖ (κ₂.comap Prod.snd measurable_snd)

lemma qpskProductChannel_def (κ₁ κ₂ : Kernel ℝ ℝ) : qpskProductChannel κ₁ κ₂ =
    (κ₁.comap Prod.fst measurable_fst) ×ₖ (κ₂.comap Prod.snd measurable_snd) := by rfl

@[simp]
theorem qpskProductChannel_apply (κ₁ κ₂ : Kernel ℝ ℝ) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    (x : ℝ × ℝ) : qpskProductChannel κ₁ κ₂ x = (κ₁ x.1).prod (κ₂ x.2) := by
  rw [qpskProductChannel_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

/-- `qpskProductChannel` is a Markov kernel whenever both coordinate channels are Markov. -/
instance instIsMarkovKernelQpskProductChannel (κ₁ κ₂ : Kernel ℝ ℝ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] : IsMarkovKernel (qpskProductChannel κ₁ κ₂) := by
  rw [qpskProductChannel_def]; infer_instance

/-- Under `qpskSourceMeasure` and `awgnQpskKernel`, the marginal observation distribution factors
as `(gmmMeasure β₁).prod (gmmMeasure β₂)`. -/
theorem awgnQpskKernel_comp_qpskSourceMeasure (β₁ β₂ : ℝ) :
    awgnQpskKernel β₁ β₂ ∘ₘ qpskSourceMeasure = (gmmMeasure β₁).prod (gmmMeasure β₂) := by
  rw [awgnQpskKernel_def, comap_fst_prod_comap_snd_eq_parallelComp, qpskSourceMeasure_def,
    parallelComp_comp_prod_measure, gmmMeasure_def, gmmMeasure_def]

/-- Exact complexity additivity across independent QPSK branches: `qpskProductChannel κ₁ κ₂` has
complexity `ibComplexity β₁ κ₁ + ibComplexity β₂ κ₂`. -/
theorem mutualInfo_gmmProd_compProd_qpskProductChannel (β₁ β₂ : ℝ) (κ₁ κ₂ : Kernel ℝ ℝ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    mutualInfo (((gmmMeasure β₁).prod (gmmMeasure β₂)) ⊗ₘ qpskProductChannel κ₁ κ₂) =
      ibComplexity β₁ κ₁ + ibComplexity β₂ κ₂ := by
  rw [qpskProductChannel_def, comap_fst_prod_comap_snd_eq_parallelComp,
    mutualInfo_prod_compProd_parallelComp, ibComplexity_def, ibComplexity_def]

/-- Exact real-valued relevance additivity across independent QPSK branches: the joint relevance
equals `ibRelevance β₁ κ₁ + ibRelevance β₂ κ₂`. -/
theorem toReal_mutualInfo_qpskSource_compProd_qpskProductChannel (β₁ β₂ : ℝ)
    (κ₁ κ₂ : Kernel ℝ ℝ) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (mutualInfo
        (qpskSourceMeasure ⊗ₘ (qpskProductChannel κ₁ κ₂ ∘ₖ awgnQpskKernel β₁ β₂))).toReal =
      ibRelevance β₁ κ₁ + ibRelevance β₂ κ₂ := by
  have hmi : mutualInfo (qpskSourceMeasure ⊗ₘ (qpskProductChannel κ₁ κ₂ ∘ₖ awgnQpskKernel β₁ β₂)) =
      mutualInfo (uniformBoolMeasure ⊗ₘ (κ₁ ∘ₖ awgnBpskKernel β₁)) +
        mutualInfo (uniformBoolMeasure ⊗ₘ (κ₂ ∘ₖ awgnBpskKernel β₂)) := by
    rw [qpskProductChannel_def, awgnQpskKernel_def, comap_fst_prod_comap_snd_eq_parallelComp,
      comap_fst_prod_comap_snd_eq_parallelComp, Kernel.parallelComp_comp_parallelComp,
      qpskSourceMeasure_def, mutualInfo_prod_compProd_parallelComp]
  rw [hmi, ENNReal.toReal_add
      (mutualInfo_uniformBoolMeasure_compProd_ne_top (κ₁ ∘ₖ awgnBpskKernel β₁))
      (mutualInfo_uniformBoolMeasure_compProd_ne_top (κ₂ ∘ₖ awgnBpskKernel β₂)),
    ibRelevance_def, ibRelevance_def]

/-! ### Multivariate Gaussian mixture observation model and vector IB problem -/

/-- Multivariate BPSK-AWGN channel sending $Y \in \mathrm{Bool}$ to the product Gaussian law
$\bigotimes_{i=1}^{d_0} \mathcal{N}(\beta_i \cdot \mathrm{bipolarSign}(Y), 1)$ on `Fin d₀ → ℝ`. -/
noncomputable def vectorAwgnBpskKernel {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    Kernel Bool (Fin d₀ → ℝ) where
  toFun b := Measure.pi fun i ↦ gaussianReal (β i * bipolarSign b) 1
  measurable' := measurable_of_countable _

@[simp]
theorem vectorAwgnBpskKernel_apply {d₀ : ℕ} (β : Fin d₀ → ℝ) (b : Bool) :
    vectorAwgnBpskKernel β b = Measure.pi fun i ↦ gaussianReal (β i * bipolarSign b) 1 := by rfl

/-- `vectorAwgnBpskKernel β` is a Markov kernel on `Fin d₀ → ℝ`. -/
instance instIsMarkovKernelVectorAwgnBpskKernel {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    IsMarkovKernel (vectorAwgnBpskKernel β) :=
  ⟨fun b ↦ by rw [vectorAwgnBpskKernel_apply]; infer_instance⟩

/-- Joint distribution of the symmetric binary label $Y \in \mathrm{Bool}$ and the $d_0$-dimensional
Gaussian mixture observation $\mathbf{X} \in \mathbb{R}^{d_0}$. -/
noncomputable def vectorBpskAwgnJoint {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    Measure (Bool × (Fin d₀ → ℝ)) :=
  uniformBoolMeasure ⊗ₘ vectorAwgnBpskKernel β

lemma vectorBpskAwgnJoint_def {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    vectorBpskAwgnJoint β = uniformBoolMeasure ⊗ₘ vectorAwgnBpskKernel β := by rfl

/-- `vectorBpskAwgnJoint β` is a probability measure on `Bool × (Fin d₀ → ℝ)`. -/
instance instIsProbabilityMeasureVectorBpskAwgnJoint {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    IsProbabilityMeasure (vectorBpskAwgnJoint β) := by
  rw [vectorBpskAwgnJoint_def]; infer_instance

/-- Marginal law of the $d_0$-dimensional symmetric Gaussian mixture $\mathbf{X} =
\boldsymbol{\beta} Y + \boldsymbol{\epsilon}$ on `Fin d₀ → ℝ`. -/
noncomputable def vectorGmmMeasure {d₀ : ℕ} (β : Fin d₀ → ℝ) : Measure (Fin d₀ → ℝ) :=
  vectorAwgnBpskKernel β ∘ₘ uniformBoolMeasure

lemma vectorGmmMeasure_def {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    vectorGmmMeasure β = vectorAwgnBpskKernel β ∘ₘ uniformBoolMeasure := by rfl

/-- `vectorGmmMeasure β` is a probability measure on `Fin d₀ → ℝ`. -/
instance instIsProbabilityMeasureVectorGmmMeasure {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    IsProbabilityMeasure (vectorGmmMeasure β) := by
  rw [vectorGmmMeasure_def]; infer_instance

/-- Every coordinate marginal of `vectorGmmMeasure β` equals the scalar `gmmMeasure (β i)`. -/
@[simp]
theorem map_eval_vectorGmmMeasure {d₀ : ℕ} (β : Fin d₀ → ℝ) (i : Fin d₀) :
    (vectorGmmMeasure β).map (Function.eval i) = gmmMeasure (β i) := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs, vectorGmmMeasure_def, gmmMeasure_def,
    Measure.bind_apply (measurable_pi_apply i hs) (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  refine lintegral_congr fun b ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply i) hs, vectorAwgnBpskKernel_apply,
    (measurePreserving_eval (fun j ↦ gaussianReal (β j * bipolarSign b) 1) i).map_eq,
    awgnBpskKernel_apply]

/-- Compression complexity $I(\mathbf{X}; \mathbf{T}) \in [0, \infty]$ of a Markov representation
channel $\kappa : \mathbb{R}^{d_0} \leadsto \mathbb{R}^d$ applied to `vectorGmmMeasure β`. -/
noncomputable def vectorIbComplexity {d₀ d : ℕ} (β : Fin d₀ → ℝ)
    (κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ)) : ℝ≥0∞ := mutualInfo (vectorGmmMeasure β ⊗ₘ κ)

lemma vectorIbComplexity_def {d₀ d : ℕ} (β : Fin d₀ → ℝ) (κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ)) :
    vectorIbComplexity β κ = mutualInfo (vectorGmmMeasure β ⊗ₘ κ) := by rfl

/-- Prediction relevance $I(Y; \mathbf{T}) \in \mathbb{R}$ (in nats) under
$Y \to \mathbf{X} \to \mathbf{T}$. -/
noncomputable def vectorIbRelevance {d₀ d : ℕ} (β : Fin d₀ → ℝ)
    (κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ)) : ℝ :=
  (mutualInfo (uniformBoolMeasure ⊗ₘ (κ ∘ₖ vectorAwgnBpskKernel β))).toReal

lemma vectorIbRelevance_def {d₀ d : ℕ} (β : Fin d₀ → ℝ) (κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ)) :
    vectorIbRelevance β κ =
      (mutualInfo (uniformBoolMeasure ⊗ₘ (κ ∘ₖ vectorAwgnBpskKernel β))).toReal := by rfl

private lemma vectorIbRelevance_const {d₀ d : ℕ} (β : Fin d₀ → ℝ) (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] : vectorIbRelevance β (Kernel.const (Fin d₀ → ℝ) ν) = 0 := by
  have hcomp : Kernel.const (Fin d₀ → ℝ) ν ∘ₖ vectorAwgnBpskKernel β = Kernel.const Bool ν := by
    ext b s hs; rw [Kernel.comp_apply' _ _ _ hs]; simp
  rw [vectorIbRelevance_def, hcomp, ← channelMutualInfo_def, channelMutualInfo_const]; simp

/-- Data processing inequality along $Y \to \mathbf{X} \to \mathbf{T}$:
$I(Y; \mathbf{T}) \le I(Y; \mathbf{X})$. -/
theorem vectorIbRelevance_le_toReal_mutualInfo_joint {d₀ d : ℕ} (β : Fin d₀ → ℝ)
    (κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ)) [IsMarkovKernel κ] :
    vectorIbRelevance β κ ≤ (mutualInfo (vectorBpskAwgnJoint β)).toReal := by
  rw [vectorIbRelevance_def, vectorBpskAwgnJoint_def]
  refine ENNReal.toReal_mono
    (mutualInfo_uniformBoolMeasure_compProd_ne_top (vectorAwgnBpskKernel β)) ?_
  rw [← channelMutualInfo_def, ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv]
  refine lintegral_mono fun b ↦ ?_
  rw [Kernel.comp_apply, ← Measure.comp_assoc]
  exact klDiv_comp_right_le (vectorAwgnBpskKernel β b)
    (vectorAwgnBpskKernel β ∘ₘ uniformBoolMeasure) κ

/-- The source-observation mutual information $I(Y; \mathbf{X})$ (in nats) never exceeds $\ln 2$. -/
theorem toReal_mutualInfo_vectorBpskAwgnJoint_le_log_two {d₀ : ℕ} (β : Fin d₀ → ℝ) :
    (mutualInfo (vectorBpskAwgnJoint β)).toReal ≤ Real.log 2 := by
  rw [vectorBpskAwgnJoint_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num))
    (mutualInfo_uniformBoolMeasure_compProd_le_log_two (vectorAwgnBpskKernel β))

/-- Achievable relevance set $\{I(Y; \mathbf{T}) \mid I(\mathbf{X}; \mathbf{T}) \le R\}$ for the
multivariate Gaussian mixture IB problem. -/
def vectorIbAchievableSet {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) : Set ℝ :=
  { v : ℝ | ∃ κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ),
      IsMarkovKernel κ ∧ vectorIbComplexity β κ ≤ ENNReal.ofReal R ∧ v = vectorIbRelevance β κ }

/-- Optimal relevance curve $I^\star(Y; \mathbf{T}) = \sup_{I(\mathbf{X}; \mathbf{T}) \le R}
I(Y; \mathbf{T})$ for the multivariate Gaussian mixture IB problem. -/
noncomputable def vectorIbOptimalRate {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) : ℝ :=
  sSup (vectorIbAchievableSet (d := d) β R)

lemma vectorIbOptimalRate_def {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) :
    vectorIbOptimalRate (d := d) β R = sSup (vectorIbAchievableSet (d := d) β R) := by rfl

private lemma zero_mem_vectorIbAchievableSet {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) :
    (0 : ℝ) ∈ vectorIbAchievableSet (d := d) β R := by
  refine ⟨Kernel.const (Fin d₀ → ℝ) (Measure.dirac (fun _ : Fin d ↦ (0 : ℝ))), inferInstance, ?_,
    by simp [vectorIbRelevance_const]⟩
  rw [vectorIbComplexity_def, ← channelMutualInfo_def, channelMutualInfo_const]; simp

/-- `vectorIbAchievableSet` is nonempty for all `β` and `R`. -/
theorem vectorIbAchievableSet_nonempty {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) :
    (vectorIbAchievableSet (d := d) β R).Nonempty := by
  exact ⟨0, zero_mem_vectorIbAchievableSet (d := d) β R⟩

/-- `vectorIbAchievableSet` is bounded above by $I(Y; \mathbf{X}) \le \ln 2$. -/
theorem bddAbove_vectorIbAchievableSet {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) :
    BddAbove (vectorIbAchievableSet (d := d) β R) := by
  refine ⟨(mutualInfo (vectorBpskAwgnJoint β)).toReal, ?_⟩
  rintro v ⟨κ, hκ, -, rfl⟩; exact @vectorIbRelevance_le_toReal_mutualInfo_joint d₀ d β κ hκ

/-- The optimal vector IB curve is nonnegative for every rate budget `R`. -/
theorem vectorIbOptimalRate_nonneg {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) :
    0 ≤ vectorIbOptimalRate (d := d) β R := by
  exact le_csSup (bddAbove_vectorIbAchievableSet (d := d) β R)
    (zero_mem_vectorIbAchievableSet (d := d) β R)

/-- Any Markov channel $\kappa : \mathbb{R}^{d_0} \leadsto \mathbb{R}^d$ satisfying
$I(\mathbf{X}; \mathbf{T}) \le R$ yields a lower bound on `vectorIbOptimalRate`. -/
theorem vectorIbRelevance_le_vectorIbOptimalRate {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ)
    (κ : Kernel (Fin d₀ → ℝ) (Fin d → ℝ)) [IsMarkovKernel κ]
    (hR : vectorIbComplexity β κ ≤ ENNReal.ofReal R) :
    vectorIbRelevance β κ ≤ vectorIbOptimalRate (d := d) β R := by
  exact le_csSup (bddAbove_vectorIbAchievableSet (d := d) β R) ⟨κ, inferInstance, hR, rfl⟩

/-- `vectorIbOptimalRate` never exceeds $\ln 2$. -/
theorem vectorIbOptimalRate_le_log_two {d₀ d : ℕ} (β : Fin d₀ → ℝ) (R : ℝ) :
    vectorIbOptimalRate (d := d) β R ≤ Real.log 2 := by
  refine csSup_le (vectorIbAchievableSet_nonempty (d := d) β R) ?_; rintro v ⟨κ, hκ, -, rfl⟩
  exact (@vectorIbRelevance_le_toReal_mutualInfo_joint d₀ d β κ hκ).trans
    (toReal_mutualInfo_vectorBpskAwgnJoint_le_log_two β)

/-! ### Coordinatewise product representation channel and mutual information subadditivity -/

/-- Coordinatewise product Markov channel on `Fin d₀ → ℝ` applying scalar Markov channels `κ i`
independently to each coordinate $x_i$, sending $x \mapsto \bigotimes_{i=1}^{d_0} \kappa_i(x_i)$. -/
noncomputable def coordProductKernel {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] : Kernel (Fin d₀ → ℝ) (Fin d₀ → ℝ) where
  toFun x := Measure.pi fun i ↦ κ i (x i)
  measurable' :=
    measurable_measure_pi_kernel d₀ fun i ↦ (κ i).comap (Function.eval i) (measurable_pi_apply i)

@[simp]
theorem coordProductKernel_apply {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (x : Fin d₀ → ℝ) : coordProductKernel κ x = Measure.pi fun i ↦ κ i (x i) := by rfl

/-- `coordProductKernel κ` is a Markov kernel whenever every coordinate kernel `κ i` is Markov. -/
instance instIsMarkovKernelCoordProductKernel {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (coordProductKernel κ) :=
  ⟨fun x ↦ by rw [coordProductKernel_apply]; infer_instance⟩

/-- Evaluating the $i$-th coordinate marginal of `coordProductKernel κ x` recovers `κ i (x i)`. -/
theorem map_eval_coordProductKernel_apply {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] (x : Fin d₀ → ℝ) (i : Fin d₀) :
    (coordProductKernel κ x).map (Function.eval i) = κ i (x i) := by
  rw [coordProductKernel_apply, (measurePreserving_eval (fun j ↦ κ j (x j)) i).map_eq]

/-- For any input measure $\mu$ on $\mathbb{R}^{d_0}$, the $i$-th coordinate marginal of
`coordProductKernel κ ∘ₘ μ` equals `κ i ∘ₘ (μ.map (Function.eval i))`. -/
theorem map_eval_coordProductKernel_comp {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] (μ : Measure (Fin d₀ → ℝ)) (i : Fin d₀) :
    (coordProductKernel κ ∘ₘ μ).map (Function.eval i) = κ i ∘ₘ (μ.map (Function.eval i)) := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs,
    Measure.bind_apply (measurable_pi_apply i hs) (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe (κ i) hs) (measurable_pi_apply i)]
  refine lintegral_congr fun x ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply i) hs, map_eval_coordProductKernel_apply]

/-- Projecting the joint law `μ ⊗ₘ coordProductKernel κ` onto its $i$-th input and output
coordinates recovers `(μ.map (Function.eval i)) ⊗ₘ κ i`. -/
theorem map_prodMap_eval_compProd_coordProductKernel {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] (μ : Measure (Fin d₀ → ℝ)) [IsProbabilityMeasure μ] (i : Fin d₀) :
    (μ ⊗ₘ coordProductKernel κ).map (Prod.map (Function.eval i) (Function.eval i)) =
      (μ.map (Function.eval i)) ⊗ₘ κ i := by
  let ev : (Fin d₀ → ℝ) → ℝ := Function.eval i
  have hev : Measurable ev := measurable_pi_apply i
  have : IsProbabilityMeasure (μ.map ev) :=
    ⟨by rw [Measure.map_apply hev MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hpre : Prod.map ev ev ⁻¹' (s ×ˢ t) = (ev ⁻¹' s) ×ˢ (ev ⁻¹' t) := by ext ⟨x, y⟩; simp [ev]
  have hrhs : (fun u : ℝ ↦ κ i u (Prod.mk u ⁻¹' (s ×ˢ t))) = s.indicator fun u ↦ κ i u t := by
    funext u; by_cases hu : u ∈ s
    · have hp : Prod.mk u ⁻¹' (s ×ˢ t) = t := by ext v; simp [hu]
      rw [hp, Set.indicator_of_mem hu]
    · have hp : Prod.mk u ⁻¹' (s ×ˢ t) = ∅ := by ext v; simp [hu]
      rw [hp, measure_empty, Set.indicator_of_notMem hu]
  change ((μ ⊗ₘ coordProductKernel κ).map (Prod.map ev ev)) (s ×ˢ t) =
    ((μ.map ev) ⊗ₘ κ i) (s ×ˢ t)
  rw [Measure.map_apply (hev.prodMap hev) (hs.prod ht), hpre,
    Measure.compProd_apply ((hev hs).prod (hev ht)), Measure.compProd_apply (hs.prod ht), hrhs,
    lintegral_map ((Kernel.measurable_coe (κ i) ht).indicator hs) hev]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x i ∈ s
  · have hp₁ : Prod.mk x ⁻¹' ((ev ⁻¹' s) ×ˢ (ev ⁻¹' t)) = ev ⁻¹' t := by ext y; simp [ev, hx]
    rw [hp₁, ← Measure.map_apply hev ht, map_eval_coordProductKernel_apply,
      show ev x = x i from rfl, Set.indicator_of_mem hx]
  · have hp₁ : Prod.mk x ⁻¹' ((ev ⁻¹' s) ×ˢ (ev ⁻¹' t)) = ∅ := by ext y; simp [ev, hx]
    rw [hp₁, measure_empty, show ev x = x i from rfl, Set.indicator_of_notMem hx]

/-- Prefix restriction of `coordProductKernel κ` to the first `k` coordinates (`k ≤ d₀`). -/
noncomputable def prefixCoordKernel {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] (k : ℕ) (hk : k ≤ d₀) : Kernel (Fin d₀ → ℝ) (Fin k → ℝ) :=
  (coordProductKernel κ).map (fun t (j : Fin k) ↦ t (Fin.castLE hk j))

lemma prefixCoordKernel_def {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (k : ℕ) (hk : k ≤ d₀) : prefixCoordKernel κ k hk =
      (coordProductKernel κ).map (fun t (j : Fin k) ↦ t (Fin.castLE hk j)) := by rfl

/-- `prefixCoordKernel κ k hk` is a Markov kernel. -/
instance instIsMarkovKernelPrefixCoordKernel {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] (k : ℕ) (hk : k ≤ d₀) :
    IsMarkovKernel (prefixCoordKernel κ k hk) := by
  rw [prefixCoordKernel_def]
  exact Kernel.IsMarkovKernel.map (coordProductKernel κ)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hk j))

/-- Explicit product-measure formula for `prefixCoordKernel κ k hk x` on the first `k` entries. -/
theorem prefixCoordKernel_apply {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (k : ℕ) (hk : k ≤ d₀) (x : Fin d₀ → ℝ) :
    prefixCoordKernel κ k hk x =
      Measure.pi fun j : Fin k ↦ κ (Fin.castLE hk j) (x (Fin.castLE hk j)) := by
  let g : (Fin d₀ → ℝ) → (Fin k → ℝ) := fun t j ↦ t (Fin.castLE hk j)
  have hg : Measurable g := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hk j)
  rw [prefixCoordKernel_def, Kernel.map_apply _ hg]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
  let S : Fin d₀ → Set ℝ := fun i ↦ if hi : i.1 < k then s ⟨i.1, hi⟩ else Set.univ
  have hpre : g ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext t; simp only [Set.mem_preimage, Set.mem_univ_pi, g, S]
    refine ⟨fun ht i ↦ ?_, fun ht j ↦ by simpa [j.isLt] using ht (Fin.castLE hk j)⟩
    split_ifs with hi
    · exact ht ⟨i.1, hi⟩
    · trivial
  rw [hpre, coordProductKernel_apply, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hk)))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change κ (Fin.castLE hk j) (x (Fin.castLE hk j)) (S (Fin.castLE hk j)) = _
    simp [S, j.isLt]
  · intro i _ hi
    have hnk : ¬ i.1 < k := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
    simp [S, hnk]

@[simp]
theorem prefixCoordKernel_self {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] :
    prefixCoordKernel κ d₀ le_rfl = coordProductKernel κ := by
  rw [prefixCoordKernel_def]
  have hid : (fun (t : Fin d₀ → ℝ) (j : Fin d₀) ↦ t (Fin.castLE le_rfl j)) = id := by
    funext t j; simp
  rw [hid, Kernel.map_id]

/-- Inductive chain-rule and conditional-independence step: extending `prefixCoordKernel κ` from
`k` to `k + 1` coordinates increases mutual information by at most $I(X_{k+1}; T_{k+1})$. -/
theorem mutualInfo_prefix_coordProductKernel_succ_le {d₀ : ℕ} (κ : Fin d₀ → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (κ i)] (μ : Measure (Fin d₀ → ℝ)) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : k + 1 ≤ d₀) :
    mutualInfo (μ ⊗ₘ prefixCoordKernel κ (k + 1) hk) ≤
      mutualInfo (μ ⊗ₘ prefixCoordKernel κ k (Nat.le_of_succ_le hk)) +
        mutualInfo ((μ.map (Function.eval ⟨k, hk⟩)) ⊗ₘ κ ⟨k, hk⟩) := by
  let hk' : k ≤ d₀ := Nat.le_of_succ_le hk
  let i₀ : Fin d₀ := ⟨k, hk⟩
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  let η₀ : Kernel (Fin d₀ → ℝ) ℝ := (κ i₀).comap (Function.eval i₀) (measurable_pi_apply i₀)
  have hmap_eq : (prefixCoordKernel κ (k + 1) hk).map e = η₀ ×ₖ prefixCoordKernel κ k hk' := by
    ext x : 1
    rw [Kernel.map_apply _ e.measurable, prefixCoordKernel_apply,
      (measurePreserving_piFinSuccAbove
        (fun j : Fin (k + 1) ↦ κ (Fin.castLE hk j) (x (Fin.castLE hk j))) (Fin.last k)).map_eq,
      Kernel.prod_apply, Kernel.comap_apply, prefixCoordKernel_apply]
    have hlast : Fin.castLE hk (Fin.last k) = i₀ := by ext; simp [i₀]
    have hsucc : ∀ j : Fin k, Fin.castLE hk ((Fin.last k).succAbove j) = Fin.castLE hk' j := by
      intro j; ext; simp [Fin.succAbove_last]
    rw [hlast]; simp_rw [hsucc]
  rw [← mutualInfo_compProd_map_equiv μ (prefixCoordKernel κ (k + 1) hk) e, hmap_eq]
  calc
    mutualInfo (μ ⊗ₘ (η₀ ×ₖ prefixCoordKernel κ k hk')) ≤
        mutualInfo (μ ⊗ₘ η₀) + mutualInfo (μ ⊗ₘ prefixCoordKernel κ k hk') :=
      mutualInfo_compProd_prod_le_add μ η₀ (prefixCoordKernel κ k hk')
    _ = mutualInfo (μ ⊗ₘ prefixCoordKernel κ k hk') +
          mutualInfo ((μ.map (Function.eval i₀)) ⊗ₘ κ i₀) := by
      rw [mutualInfo_compProd_comap_eq μ (measurable_pi_apply i₀) (κ i₀), add_comm]

/-- Exact multi-information identity for coordinatewise product channels:
$I(\mathbf{X}; \mathbf{T}) + I_{\mathrm{tot}}(\mathbf{T}) = \sum_{i=1}^{d_0} I(X_i; T_i)$. -/
theorem mutualInfo_compProd_coordProductKernel_add_multiInfo {d₀ : ℕ}
    (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (μ : Measure (Fin d₀ → ℝ)) [IsProbabilityMeasure μ] :
    mutualInfo (μ ⊗ₘ coordProductKernel κ) + multiInfo (coordProductKernel κ ∘ₘ μ) =
      ∑ i : Fin d₀, mutualInfo ((μ.map (Function.eval i)) ⊗ₘ κ i) := by
  have hprob : ∀ i : Fin d₀, IsProbabilityMeasure (μ.map (Function.eval i)) := fun i ↦
    ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  let ν : Fin d₀ → Measure ℝ := fun i ↦ κ i ∘ₘ (μ.map (Function.eval i))
  have hpi_eq : (Measure.pi fun i ↦ (coordProductKernel κ ∘ₘ μ).map (Function.eval i)) =
      Measure.pi ν := by congr 1; funext i; exact map_eval_coordProductKernel_comp κ μ i
  rw [← channelMutualInfo_def, multiInfo_def, hpi_eq,
    channelMutualInfo_add_klDiv_comp μ (coordProductKernel κ) (Measure.pi ν)]
  have hcongr : ∀ x : Fin d₀ → ℝ,
      klDiv (coordProductKernel κ x) (Measure.pi ν) = ∑ i : Fin d₀, klDiv (κ i (x i)) (ν i) := by
    intro x
    rw [coordProductKernel_apply, klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(measurePreserving_eval (fun j ↦ κ j (x j)) i).map_eq]
  simp_rw [hcongr]
  have hm : ∀ i : Fin d₀, Measurable (fun x : Fin d₀ → ℝ ↦ klDiv (κ i (x i)) (ν i)) := fun i ↦
    (Kernel.measurable_klDiv (κ i) (Kernel.const ℝ (ν i))).comp (measurable_pi_apply i)
  rw [lintegral_finset_sum_meas Finset.univ μ fun i _ ↦ hm i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm_i : Measurable (fun u : ℝ ↦ klDiv (κ i u) (ν i)) :=
    Kernel.measurable_klDiv (κ i) (Kernel.const ℝ (ν i))
  rw [← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv,
    lintegral_map hm_i (measurable_pi_apply i)]

/-- Subadditivity of mutual information over a coordinatewise product Markov channel: for any
probability measure $\mu$ on $\mathbb{R}^{d_0}$,
$I(\mathbf{X}; \mathbf{T}) \le \sum_{i=1}^{d_0} I(X_i; T_i)$. -/
theorem mutualInfo_compProd_coordProductKernel_le_sum {d₀ : ℕ}
    (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (μ : Measure (Fin d₀ → ℝ)) [IsProbabilityMeasure μ] :
    mutualInfo (μ ⊗ₘ coordProductKernel κ) ≤
      ∑ i : Fin d₀, mutualInfo ((μ.map (Function.eval i)) ⊗ₘ κ i) := by
  rw [← mutualInfo_compProd_coordProductKernel_add_multiInfo κ μ]; exact le_self_add

/-- Specializing mutual-information subadditivity to `vectorGmmMeasure β` yields
$I(\mathbf{X}; \mathbf{T}) \le \sum_{i=1}^{d_0} I(X_i; T_i)$. -/
theorem vectorIbComplexity_coordProductKernel_le_sum {d₀ : ℕ} (β : Fin d₀ → ℝ)
    (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] :
    vectorIbComplexity β (coordProductKernel κ) ≤ ∑ i : Fin d₀, ibComplexity (β i) (κ i) := by
  rw [vectorIbComplexity_def]
  refine (mutualInfo_compProd_coordProductKernel_le_sum κ (vectorGmmMeasure β)).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_eval_vectorGmmMeasure, ibComplexity_def]

/-! ### Achievability transfer from coordinatewise IB to vector IB -/

/-- Achievable relevance set of the coordinatewise rate-allocated vector IB subproblem over
product channels satisfying $I(X_i; T_i) \le R_i$ for every $i$. -/
def vectorCoordIbAchievableSet {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) : Set ℝ :=
  { v : ℝ | ∃ (κ : Fin d₀ → Kernel ℝ ℝ) (hκ : ∀ i, IsMarkovKernel (κ i)),
      (∀ i, ibComplexity (β i) (κ i) ≤ ENNReal.ofReal (R_coord i)) ∧
        v = vectorIbRelevance β (@coordProductKernel d₀ κ hκ) }

lemma mem_vectorCoordIbAchievableSet_iff {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) (v : ℝ) :
    v ∈ vectorCoordIbAchievableSet β R_coord ↔
      ∃ (κ : Fin d₀ → Kernel ℝ ℝ) (hκ : ∀ i, IsMarkovKernel (κ i)),
        (∀ i, ibComplexity (β i) (κ i) ≤ ENNReal.ofReal (R_coord i)) ∧
          v = vectorIbRelevance β (@coordProductKernel d₀ κ hκ) := by rfl

/-- Optimal relevance value of the coordinatewise rate-allocated vector IB subproblem. -/
noncomputable def vectorCoordIbOptimalRate {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) : ℝ :=
  sSup (vectorCoordIbAchievableSet β R_coord)

lemma vectorCoordIbOptimalRate_def {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    vectorCoordIbOptimalRate β R_coord = sSup (vectorCoordIbAchievableSet β R_coord) := by rfl

private lemma zero_mem_vectorCoordIbAchievableSet {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    (0 : ℝ) ∈ vectorCoordIbAchievableSet β R_coord := by
  let κ₀ : Fin d₀ → Kernel ℝ ℝ := fun _ ↦ Kernel.const ℝ (Measure.dirac (0 : ℝ))
  have hκ₀ : ∀ i, IsMarkovKernel (κ₀ i) := fun _ ↦ inferInstance
  have hconst : @coordProductKernel d₀ κ₀ hκ₀ =
      Kernel.const (Fin d₀ → ℝ) (Measure.pi fun _ : Fin d₀ ↦ Measure.dirac (0 : ℝ)) := by
    ext x : 1; simp [coordProductKernel_apply, κ₀]
  exact ⟨κ₀, hκ₀, fun i ↦ by simp [κ₀], by rw [hconst, vectorIbRelevance_const]⟩

/-- `vectorCoordIbAchievableSet` is nonempty for all `β` and `R_coord`. -/
theorem vectorCoordIbAchievableSet_nonempty {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    (vectorCoordIbAchievableSet β R_coord).Nonempty := by
  exact ⟨0, zero_mem_vectorCoordIbAchievableSet β R_coord⟩

/-- `vectorCoordIbAchievableSet` is bounded above by $I(Y; \mathbf{X}) \le \ln 2$. -/
theorem bddAbove_vectorCoordIbAchievableSet {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    BddAbove (vectorCoordIbAchievableSet β R_coord) := by
  refine ⟨(mutualInfo (vectorBpskAwgnJoint β)).toReal, ?_⟩; rintro v ⟨κ, hκ, -, rfl⟩
  have := hκ; exact vectorIbRelevance_le_toReal_mutualInfo_joint β (coordProductKernel κ)

/-- `vectorCoordIbOptimalRate` is nonnegative for all `β` and `R_coord`. -/
theorem vectorCoordIbOptimalRate_nonneg {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    0 ≤ vectorCoordIbOptimalRate β R_coord := by
  exact le_csSup (bddAbove_vectorCoordIbAchievableSet β R_coord)
    (zero_mem_vectorCoordIbAchievableSet β R_coord)

/-- Any coordinatewise feasible family `κ` under nonnegative coordinate rates summing to at most
`R` satisfies the joint rate constraint `vectorIbComplexity β (coordProductKernel κ) ≤ R`. -/
theorem vectorIbComplexity_coordProductKernel_le_of_sum_le {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ)
    {R : ℝ} (hR_nonneg : ∀ i, 0 ≤ R_coord i) (hR_sum : ∑ i, R_coord i ≤ R)
    (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (hκR : ∀ i, ibComplexity (β i) (κ i) ≤ ENNReal.ofReal (R_coord i)) :
    vectorIbComplexity β (coordProductKernel κ) ≤ ENNReal.ofReal R := by
  calc
    vectorIbComplexity β (coordProductKernel κ) ≤ ∑ i : Fin d₀, ibComplexity (β i) (κ i) :=
      vectorIbComplexity_coordProductKernel_le_sum β κ
    _ ≤ ∑ i : Fin d₀, ENNReal.ofReal (R_coord i) := Finset.sum_le_sum fun i _ ↦ hκR i
    _ = ENNReal.ofReal (∑ i : Fin d₀, R_coord i) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hR_nonneg i).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hR_sum

/-- Any coordinatewise feasible product channel under nonnegative coordinate rate budgets summing
to at most `R` achieves relevance at most `vectorIbOptimalRate (d := d₀) β R`. -/
theorem vectorIbRelevance_coordProductKernel_le_vectorIbOptimalRate {d₀ : ℕ}
    (β R_coord : Fin d₀ → ℝ) {R : ℝ} (hR_nonneg : ∀ i, 0 ≤ R_coord i)
    (hR_sum : ∑ i, R_coord i ≤ R) (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (hκR : ∀ i, ibComplexity (β i) (κ i) ≤ ENNReal.ofReal (R_coord i)) :
    vectorIbRelevance β (coordProductKernel κ) ≤ vectorIbOptimalRate (d := d₀) β R := by
  exact vectorIbRelevance_le_vectorIbOptimalRate (d := d₀) β R (coordProductKernel κ)
    (vectorIbComplexity_coordProductKernel_le_of_sum_le β R_coord hR_nonneg hR_sum κ hκR)

/-- Achievability transfer from the coordinatewise IB problem to the vector IB problem: whenever
`∀ i, 0 ≤ R_coord i` and `∑ i, R_coord i ≤ R`, `vectorCoordIbOptimalRate β R_coord ≤
vectorIbOptimalRate (d := d₀) β R`. -/
theorem vectorCoordIbOptimalRate_le_vectorIbOptimalRate {d₀ : ℕ}
    (β R_coord : Fin d₀ → ℝ) {R : ℝ} (hR_nonneg : ∀ i, 0 ≤ R_coord i)
    (hR_sum : ∑ i, R_coord i ≤ R) :
    vectorCoordIbOptimalRate β R_coord ≤ vectorIbOptimalRate (d := d₀) β R := by
  refine csSup_le_csSup (bddAbove_vectorIbAchievableSet (d := d₀) β R)
    (vectorCoordIbAchievableSet_nonempty β R_coord) ?_
  rintro v ⟨κ, hκ, hκR, rfl⟩; have := hκ
  exact ⟨coordProductKernel κ, inferInstance,
    vectorIbComplexity_coordProductKernel_le_of_sum_le β R_coord hR_nonneg hR_sum κ hκR, rfl⟩

end Papers.arxiv_2302_03549
