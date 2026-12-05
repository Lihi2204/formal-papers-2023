module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Shekhara Kaushik Valmeekam, Krishna
   Narayanan, Dileep Kalathil, Jean-Francois Chamberland, Srinivas Shakkottai, "LLMZip: Lossless
   Text Compression using Large Language Models", arXiv:2306.04050 (v1),
   https://arxiv.org/abs/2306.04050. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.SourceCoding.CoverKing
public import Papers.arxiv_2306_04050.Tokenizer

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Entropy Rate Identity and LLM Cross-Entropy Upper Bounds under Tokenization

Formalization of the information-theoretic entropy rate analysis for sequential variable-length
tokenizers from Section 3.1 of Valmeekam, Narayanan, Kalathil, Chamberland, and Shakkottai,
*"LLMZip: Lossless Text Compression using Large Language Models"* (`arXiv:2306.04050v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.04050».tokenProcess`: infinite token process
  $X_i(\omega) = T(\mathbf{S}(\omega))_i$ induced by applying a sequential tokenizer to an
  infinite character process, with measurability `measurable_tokenProcess`.
- `Papers.«arxiv-2306.04050».omegaS`, `Papers.«arxiv-2306.04050».omegaX`,
  `Papers.«arxiv-2306.04050».omegaB`: full-measure convergence events for the character
  Shannon–McMillan–Breiman limit, the token Shannon–McMillan–Breiman limit, and the strong law
  for normalized token hitting times $m_i(\mathbf{S}(\omega)) / i \to \mathbb{E}[B]$.
- `Papers.«arxiv-2306.04050».prefixLaw_token_eq_prefixLaw_char_hittingTime`: equality between the
  realized $i$-token cylinder probability and the realized $m_i(\mathbf{S}(\omega))$-character
  cylinder probability under `SequentialTokenizer.RestrictedInjective`.
- `Papers.«arxiv-2306.04050».processEntropyRateBits_char_eq_div` and
  `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_char_eq_div`: entropy rate scaling
  identity $H(\mathbf{S}) = H(\mathbf{X}) / \mathbb{E}[B]$ together with automatic positivity
  $1 \le \mathbb{E}[B]$ and its Birkhoff ergodic specialization
  `processEntropyRateBits_char_eq_div_of_ergodic`.
- `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_le_liminf_ereal_crossEntropy_div`,
  `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_le_liminf_crossEntropy_div`,
  `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_le_liminf_crossEntropy_div_of_pos`,
  `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_le_of_tendsto_crossEntropy`, and
  `Papers.«arxiv-2306.04050».processEntropyRateBits_le_integral_ofFiniteMemory_div`: asymptotic
  cross-entropy upper bounds on $H(\mathbf{S})$ for full-support causal and finite-memory LLM
  predictors.
-/

public section

open Filter Finset Function InformationTheory MeasureTheory PaperLib.InformationTheory
open ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2306_04050

section TokenProcessAndEvents

/-- Infinite token process `X_i(ω) = T(S(ω))_i` induced by applying a sequential tokenizer `tok`
to an infinite character process `S`. -/
noncomputable def tokenProcess {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (i : ℕ) (ω : Ω) : β :=
  tok.infTokenize (fun k ↦ S k ω) i

/-- Definitional unfolding of `tokenProcess`. -/
lemma tokenProcess_def {Ω α β : Type*} (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) :
    tokenProcess tok S = fun i ω ↦ tok.infTokenize (fun k ↦ S k ω) i := by rfl

/-- Pointwise evaluation of `tokenProcess`. -/
@[simp] lemma tokenProcess_apply {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (i : ℕ) (ω : Ω) :
    tokenProcess tok S i ω = tok.infTokenize (fun k ↦ S k ω) i := by rfl

private lemma measurable_of_depends_on_prefix {Ω α γ : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace γ]
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k)) (N : ℕ) (F : (ℕ → α) → γ)
    (hdep : ∀ s s' : ℕ → α, charPrefix s' N = charPrefix s N → F s' = F s) :
    Measurable (fun ω : Ω ↦ F (fun k ↦ S k ω)) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let g : (Fin N → α) → γ := fun w ↦ F (fun k ↦ if hk : k < N then w ⟨k, hk⟩ else a₀)
    have hg : Measurable g := by
      intro U _
      have huniv_fin : (g ⁻¹' U).Finite := Set.toFinite (g ⁻¹' U)
      rw [← Set.biUnion_of_singleton (g ⁻¹' U)]
      refine huniv_fin.measurableSet_biUnion fun w _ ↦ ?_
      have hsing : ({w} : Set (Fin N → α)) = Set.univ.pi (fun j : Fin N ↦ {w j}) := by
        ext v
        simp [funext_iff]
      rw [hsing]
      exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (w j)
    have hproj : Measurable (fun ω : Ω ↦ fun j : Fin N ↦ S j.1 ω) :=
      Measurable.of_eval fun j ↦ hS j.1
    have hcomp :
        (fun ω : Ω ↦ F (fun k ↦ S k ω)) = g ∘ (fun ω : Ω ↦ fun j : Fin N ↦ S j.1 ω) := by
      funext ω
      dsimp only [Function.comp_apply, g]
      refine hdep _ _ ?_
      rw [charPrefix_eq_iff_lt]
      intro k hk
      simp [hk]
    rw [hcomp]
    exact hg.comp hproj
  · intro U _
    have hempty : (fun ω : Ω ↦ F (fun k ↦ S k ω)) ⁻¹' U = ∅ := by
      ext ω
      exact False.elim (hne ⟨S 0 ω⟩)
    rw [hempty]
    exact MeasurableSet.empty

/-- Each coordinate `tokenProcess tok S i : Ω → β` of the induced token process is measurable
whenever the input character process `S` is measurable on a finite alphabet with measurable
singletons. -/
theorem measurable_tokenProcess {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (tok : SequentialTokenizer α β) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k)) (i : ℕ) :
    Measurable (tokenProcess tok S i) := by
  have heq : tokenProcess tok S i = fun ω ↦ tok.infTokenize (fun k ↦ S k ω) i := rfl
  rw [heq]
  exact measurable_of_depends_on_prefix hS ((i + 1) * tok.bound)
    (fun s ↦ tok.infTokenize s i)
    (fun s s' hpref ↦ tok.infTokenize_depends_on_prefix i hpref)

/-- Full-measure convergence event $\Omega_{\mathbf{S}}$ where the normalized base-$2$ character
prefix log-likelihood converges to `processEntropyRateBits μ S`. -/
def omegaS {Ω α : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    (μ : Measure Ω) (S : ℕ → Ω → α) : Set Ω :=
  {ω : Ω | Tendsto (fun n : ℕ ↦
    -(1 / (n : ℝ)) * Real.logb 2 ((prefixLaw μ S n).real {fun k : Fin n ↦ S k.1 ω}))
    atTop (𝓝 (processEntropyRateBits μ S))}

/-- Definitional unfolding of `omegaS`. -/
lemma omegaS_def {Ω α : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    (μ : Measure Ω) (S : ℕ → Ω → α) :
    omegaS μ S = {ω : Ω | Tendsto (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.logb 2 ((prefixLaw μ S n).real {fun k : Fin n ↦ S k.1 ω}))
      atTop (𝓝 (processEntropyRateBits μ S))} := by rfl

/-- Membership characterization for `omegaS`. -/
@[simp] lemma mem_omegaS_iff {Ω α : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    (μ : Measure Ω) (S : ℕ → Ω → α) (ω : Ω) :
    ω ∈ omegaS μ S ↔ Tendsto (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.logb 2 ((prefixLaw μ S n).real {fun k : Fin n ↦ S k.1 ω}))
      atTop (𝓝 (processEntropyRateBits μ S)) := by rfl

/-- Full-measure convergence event $\Omega_{\mathbf{X}}$ where the normalized base-$2$ token
prefix log-likelihood converges to `processEntropyRateBits μ (tokenProcess tok S)`. -/
noncomputable def omegaX {Ω α β : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    (μ : Measure Ω) (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) : Set Ω :=
  omegaS μ (tokenProcess tok S)

/-- Definitional unfolding of `omegaX`. -/
lemma omegaX_def {Ω α β : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    (μ : Measure Ω) (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) :
    omegaX μ tok S = omegaS μ (tokenProcess tok S) := by rfl

/-- Membership characterization for `omegaX`. -/
@[simp] lemma mem_omegaX_iff {Ω α β : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    (μ : Measure Ω) (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) (ω : Ω) :
    ω ∈ omegaX μ tok S ↔ Tendsto (fun i : ℕ ↦
      -(1 / (i : ℝ)) * Real.logb 2
        ((prefixLaw μ (tokenProcess tok S) i).real {fun j : Fin i ↦ tokenProcess tok S j.1 ω}))
      atTop (𝓝 (processEntropyRateBits μ (tokenProcess tok S))) := by rfl

/-- Full-measure convergence event $\Omega_B$ where the normalized token emission hitting time
`tok.hittingTime (fun k ↦ S k ω) i / i` converges to `eb`. -/
noncomputable def omegaB {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (eb : ℝ) : Set Ω :=
  {ω : Ω | Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / (i : ℝ))
    atTop (𝓝 eb)}

/-- Definitional unfolding of `omegaB`. -/
lemma omegaB_def {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (eb : ℝ) :
    omegaB tok S eb =
      {ω : Ω | Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / (i : ℝ))
        atTop (𝓝 eb)} := by rfl

/-- Membership characterization for `omegaB`. -/
@[simp] lemma mem_omegaB_iff {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (eb : ℝ) (ω : Ω) :
    ω ∈ omegaB tok S eb ↔
      Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / (i : ℝ))
        atTop (𝓝 eb) := by rfl

/-- Under ergodicity of the character process `S`, almost every `ω` belongs to `omegaS μ S`. -/
theorem ae_mem_omegaS {Ω α : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k)) (hErgS : Ergodic (shift α) (pathLaw μ S)) :
    ∀ᵐ ω ∂μ, ω ∈ omegaS μ S :=
  ae_tendsto_neg_logb_prefixLaw_div hS hErgS

/-- Under ergodicity of the induced token process, almost every `ω` belongs to
`omegaX μ tok S`. -/
theorem ae_mem_omegaX {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S))) :
    ∀ᵐ ω ∂μ, ω ∈ omegaX μ tok S :=
  ae_mem_omegaS (measurable_tokenProcess tok hS) hErgX

/-- Almost every `ω` belongs simultaneously to the three full-measure convergence events
`omegaS μ S`, `omegaX μ tok S`, and `omegaB tok S eb`. -/
theorem ae_mem_omegaS_inter_omegaX_inter_omegaB {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, ω ∈ omegaB tok S eb) :
    ∀ᵐ ω ∂μ, ω ∈ omegaS μ S ∩ omegaX μ tok S ∩ omegaB tok S eb := by
  filter_upwards [ae_mem_omegaS hS hErgS, ae_mem_omegaX tok hS hErgX, hB] with ω h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end TokenProcessAndEvents

section CylinderProbabilityEquivalence

/-- Cylinder-probability equivalence at hitting times: under `tok.RestrictedInjective`, the
probability of the realized `i`-token prefix equals the probability of the realized
`l_i = tok.hittingTime (fun k ↦ S k ω) i` character prefix for every `ω : Ω` and `i : ℕ`. -/
theorem prefixLaw_token_eq_prefixLaw_char_hittingTime {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) (tok : SequentialTokenizer α β) (hinj : tok.RestrictedInjective)
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k)) (ω : Ω) (i : ℕ) :
    (prefixLaw μ (tokenProcess tok S) i).real {fun j : Fin i ↦ tokenProcess tok S j.1 ω} =
      (prefixLaw μ S (tok.hittingTime (fun k ↦ S k ω) i)).real
        {fun k : Fin (tok.hittingTime (fun k ↦ S k ω) i) ↦ S k.1 ω} := by
  let s : ℕ → α := fun k ↦ S k ω
  let li : ℕ := tok.hittingTime s i
  have hX_meas : ∀ j, AEMeasurable (tokenProcess tok S j) μ := fun j ↦
    (measurable_tokenProcess tok hS j).aemeasurable
  have hS_meas : ∀ k, AEMeasurable (S k) μ := fun k ↦ (hS k).aemeasurable
  have hprefX : prefixLaw μ (tokenProcess tok S) i {fun j : Fin i ↦ tokenProcess tok S j.1 ω} =
      μ {ω' : Ω | ∀ j : Fin i, tokenProcess tok S j.1 ω' = tokenProcess tok S j.1 ω} :=
    prefixLaw_singleton_eq_measure hX_meas _
  have hprefS : prefixLaw μ S li {fun k : Fin li ↦ S k.1 ω} =
      μ {ω' : Ω | ∀ k : Fin li, S k.1 ω' = S k.1 ω} :=
    prefixLaw_singleton_eq_measure hS_meas _
  have hset_eq :
      {ω' : Ω | ∀ j : Fin i, tokenProcess tok S j.1 ω' = tokenProcess tok S j.1 ω} =
        {ω' : Ω | ∀ k : Fin li, S k.1 ω' = S k.1 ω} := by
    have hcyl := tok.cylinder_infTokenize_eq_cylinder_charPrefix hinj s i
    ext ω'
    simp only [Set.mem_ofPred_eq, tokenProcess_apply]
    exact Set.ext_iff.mp hcyl (fun k ↦ S k ω')
  rw [Measure.real, Measure.real, hprefX, hprefS, hset_eq]

end CylinderProbabilityEquivalence

section EntropyRateScaling

/-- Any limit `eb` of normalized hitting times `tok.hittingTime (fun k ↦ S k ω) i / i` satisfies
`1 ≤ eb` because `i ≤ tok.hittingTime s i` for every `i`. -/
theorem one_le_of_mem_omegaB {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) {eb : ℝ} {ω : Ω} (hω : ω ∈ omegaB tok S eb) :
    1 ≤ eb := by
  rw [mem_omegaB_iff] at hω
  refine ge_of_tendsto hω ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (i : ℝ) ≤ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) :=
    Nat.cast_le.mpr (tok.i_le_hittingTime (fun k ↦ S k ω) i)
  exact (one_le_div hi_pos).mpr hle

/-- Any limit `eb` of normalized hitting times `tok.hittingTime (fun k ↦ S k ω) i / i` is
strictly positive. -/
theorem pos_of_mem_omegaB {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) {eb : ℝ} {ω : Ω} (hω : ω ∈ omegaB tok S eb) :
    0 < eb :=
  lt_of_lt_of_le zero_lt_one (one_le_of_mem_omegaB tok S hω)

/-- If normalized hitting times converge almost surely to `eb` on a probability space, then
`1 ≤ eb`. -/
theorem one_le_of_ae_mem_omegaB {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) {eb : ℝ}
    (hB : ∀ᵐ ω ∂μ, ω ∈ omegaB tok S eb) :
    1 ≤ eb := by
  obtain ⟨ω, hω⟩ := hB.exists
  exact one_le_of_mem_omegaB tok S hω

private lemma tendsto_hittingTime_atTop {α β : Type*} (tok : SequentialTokenizer α β)
    (s : ℕ → α) :
    Tendsto (tok.hittingTime s) atTop atTop :=
  tendsto_atTop_mono (tok.i_le_hittingTime s) tendsto_id

private lemma entropyRateBits_eq_div_of_mem {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) (tok : SequentialTokenizer α β) (hinj : tok.RestrictedInjective)
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k)) {eb : ℝ} {ω : Ω}
    (hω : ω ∈ omegaS μ S ∩ omegaX μ tok S ∩ omegaB tok S eb) :
    processEntropyRateBits μ S = processEntropyRateBits μ (tokenProcess tok S) / eb := by
  obtain ⟨⟨hωS, hωX⟩, hωB⟩ := hω
  have heb_pos : 0 < eb := pos_of_mem_omegaB tok S hωB
  have heb_ne : eb ≠ 0 := heb_pos.ne'
  rw [mem_omegaS_iff] at hωS
  rw [mem_omegaX_iff] at hωX
  rw [mem_omegaB_iff] at hωB
  let s : ℕ → α := fun k ↦ S k ω
  let l : ℕ → ℕ := tok.hittingTime s
  have hl_tend : Tendsto l atTop atTop := tendsto_hittingTime_atTop tok s
  have hsub : Tendsto (fun i : ℕ ↦
      -(1 / (l i : ℝ)) * Real.logb 2 ((prefixLaw μ S (l i)).real {fun k : Fin (l i) ↦ S k.1 ω}))
      atTop (𝓝 (processEntropyRateBits μ S)) :=
    hωS.comp hl_tend
  have hsub_tok : Tendsto (fun i : ℕ ↦
      -(1 / (l i : ℝ)) * Real.logb 2
        ((prefixLaw μ (tokenProcess tok S) i).real {fun j : Fin i ↦ tokenProcess tok S j.1 ω}))
      atTop (𝓝 (processEntropyRateBits μ S)) := by
    refine hsub.congr fun i ↦ ?_
    rw [prefixLaw_token_eq_prefixLaw_char_hittingTime μ tok hinj hS ω i]
  have hinv_tend : Tendsto (fun i : ℕ ↦ (i : ℝ) / (l i : ℝ)) atTop (𝓝 eb⁻¹) := by
    have hinv := hωB.inv₀ heb_ne
    refine hinv.congr fun i ↦ ?_
    exact inv_div ((l i : ℝ)) (i : ℝ)
  have hprod_tend : Tendsto (fun i : ℕ ↦
      ((i : ℝ) / (l i : ℝ)) *
        (-(1 / (i : ℝ)) * Real.logb 2
          ((prefixLaw μ (tokenProcess tok S) i).real {fun j : Fin i ↦ tokenProcess tok S j.1 ω})))
      atTop (𝓝 (eb⁻¹ * processEntropyRateBits μ (tokenProcess tok S))) :=
    hinv_tend.mul hωX
  have hprod_congr : Tendsto (fun i : ℕ ↦
      -(1 / (l i : ℝ)) * Real.logb 2
        ((prefixLaw μ (tokenProcess tok S) i).real {fun j : Fin i ↦ tokenProcess tok S j.1 ω}))
      atTop (𝓝 (eb⁻¹ * processEntropyRateBits μ (tokenProcess tok S))) := by
    refine hprod_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hli_le : i ≤ l i := tok.i_le_hittingTime s i
    have hli_ne : (l i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have heq := tendsto_nhds_unique hsub_tok hprod_congr
  rw [heq, div_eq_inv_mul]

/-- **Entropy Rate Scaling Identity under Sequential Tokenization**: for an ergodic finite-alphabet
character process `S` and a restricted-injective sequential tokenizer `tok` whose induced token
process is ergodic and whose normalized hitting times converge almost surely to `eb`, the character
entropy rate equals the token entropy rate divided by `eb`. -/
theorem processEntropyRateBits_char_eq_div {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb)) :
    processEntropyRateBits μ S = processEntropyRateBits μ (tokenProcess tok S) / eb := by
  have hae := ae_mem_omegaS_inter_omegaX_inter_omegaB tok hS hErgS hErgX hB
  obtain ⟨ω, hω⟩ := hae.exists
  exact entropyRateBits_eq_div_of_mem μ tok hinj hS hω

/-- Almost-sure form of `processEntropyRateBits_char_eq_div`. -/
theorem ae_processEntropyRateBits_char_eq_div {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb)) :
    ∀ᵐ _ω ∂μ, processEntropyRateBits μ S = processEntropyRateBits μ (tokenProcess tok S) / eb :=
  Filter.Eventually.of_forall fun _ω ↦
    processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB

/-- Stochastic process `B_i(ω) = tok.tokenLength (fun k ↦ S k ω) i` of token character lengths. -/
noncomputable def tokenLengthProcess {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (i : ℕ) (ω : Ω) : ℕ :=
  tok.tokenLength (fun k ↦ S k ω) i

/-- Definitional unfolding of `tokenLengthProcess`. -/
lemma tokenLengthProcess_def {Ω α β : Type*} (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) :
    tokenLengthProcess tok S = fun i ω ↦ tok.tokenLength (fun k ↦ S k ω) i := by rfl

/-- Pointwise evaluation of `tokenLengthProcess`. -/
@[simp] lemma tokenLengthProcess_apply {Ω α β : Type*} (tok : SequentialTokenizer α β)
    (S : ℕ → Ω → α) (i : ℕ) (ω : Ω) :
    tokenLengthProcess tok S i ω = tok.tokenLength (fun k ↦ S k ω) i := by rfl

/-- Each coordinate `tokenLengthProcess tok S i : Ω → ℕ` is measurable when `S` is measurable
on a finite alphabet with measurable singletons. -/
theorem measurable_tokenLengthProcess {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (tok : SequentialTokenizer α β)
    {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k)) (i : ℕ) :
    Measurable (tokenLengthProcess tok S i) := by
  have heq : tokenLengthProcess tok S i = fun ω ↦ tok.tokenLength (fun k ↦ S k ω) i := rfl
  rw [heq]
  exact measurable_of_depends_on_prefix hS ((i + 1) * tok.bound)
    (fun s ↦ tok.tokenLength s i)
    (fun s s' hpref ↦ tok.tokenLength_depends_on_prefix i hpref)

/-- Birkhoff strong law for normalized hitting times: if the token-length process
`tokenLengthProcess tok S` is ergodic under the one-sided shift, then `m_i(S(ω)) / i` converges
almost surely to `∫ ω, (tok.tokenLength (fun k ↦ S k ω) 0 : ℝ) ∂μ`. -/
theorem ae_mem_omegaB_of_ergodic {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (tok : SequentialTokenizer α β) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgB : Ergodic (shift ℕ) (pathLaw μ (tokenLengthProcess tok S))) :
    ∀ᵐ ω ∂μ, ω ∈ omegaB tok S (∫ ω', (tok.tokenLength (fun k ↦ S k ω') 0 : ℝ) ∂μ) := by
  let B : ℕ → Ω → ℕ := tokenLengthProcess tok S
  have hB_meas : ∀ j, Measurable (B j) := measurable_tokenLengthProcess tok hS
  have hpath_meas : Measurable (fun ω : Ω ↦ fun j : ℕ ↦ B j ω) := Measurable.of_eval hB_meas
  have : IsProbabilityMeasure (pathLaw μ B) := by
    rw [pathLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hpath_meas.aemeasurable).mpr
      ‹IsProbabilityMeasure μ›
  let f : (ℕ → ℕ) → ℝ := fun y ↦ ((min (y 0) tok.bound : ℕ) : ℝ)
  have hf_meas : Measurable f :=
    measurable_from_top.comp ((measurable_pi_apply 0).min measurable_const)
  have hf_bdd : ∀ y : ℕ → ℕ, ‖f y‖ ≤ (tok.bound : ℝ) := fun y ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_right _ _)
  have hf_int : Integrable f (pathLaw μ B) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (tok.bound : ℝ)
      (Filter.Eventually.of_forall hf_bdd)
  have hf_eval : ∀ (ω : Ω) (j : ℕ),
      f ((shift ℕ)^[j] (fun r ↦ B r ω)) = (tok.tokenLength (fun k ↦ S k ω) j : ℝ) := by
    intro ω j
    dsimp only [f]
    rw [shift_iterate_apply, zero_add]
    have hle : B j ω ≤ tok.bound := (tok.tokenLength_lt_bound (fun k ↦ S k ω) j).le
    rw [Nat.min_eq_left hle]
    rfl
  have hint_eq : (∫ y : ℕ → ℕ, f y ∂(pathLaw μ B)) =
      ∫ ω', (tok.tokenLength (fun k ↦ S k ω') 0 : ℝ) ∂μ := by
    rw [pathLaw_def, integral_map hpath_meas.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
    simpa using hf_eval ω' 0
  have hbirk : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ birkhoffAverage ℝ (shift ℕ) f i (fun j ↦ B j ω))
      atTop (𝓝 (∫ y : ℕ → ℕ, f y ∂(pathLaw μ B))) :=
    ae_of_ae_map hpath_meas.aemeasurable (hErgB.ae_tendsto_birkhoffAverage_integral hf_int)
  filter_upwards [hbirk] with ω hω
  rw [hint_eq] at hω
  rw [mem_omegaB_iff]
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [birkhoffAverage, smul_eq_mul, birkhoffSum]
  have hsum : (∑ r ∈ Finset.range i, f ((shift ℕ)^[r] (fun j ↦ B j ω))) =
      (tok.hittingTime (fun k ↦ S k ω) i : ℝ) := by
    calc ∑ r ∈ Finset.range i, f ((shift ℕ)^[r] (fun j ↦ B j ω))
        = ∑ r ∈ Finset.range i, (tok.tokenLength (fun k ↦ S k ω) r : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ hf_eval ω r
      _ = ((∑ r ∈ Finset.range i, tok.tokenLength (fun k ↦ S k ω) r : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
      _ = (tok.hittingTime (fun k ↦ S k ω) i : ℝ) := by
            rw [tok.sum_tokenLength_eq_hittingTime]
  rw [hsum]
  field_simp

/-- Birkhoff ergodic specialization of `processEntropyRateBits_char_eq_div`: when the token-length
process `tokenLengthProcess tok S` is ergodic, the character entropy rate equals the token entropy
rate divided by the expected token character length
`∫ ω, (tok.tokenLength (fun k ↦ S k ω) 0 : ℝ) ∂μ`. -/
theorem processEntropyRateBits_char_eq_div_of_ergodic {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    (hErgB : Ergodic (shift ℕ) (pathLaw μ (tokenLengthProcess tok S))) :
    processEntropyRateBits μ S =
      processEntropyRateBits μ (tokenProcess tok S) /
        ∫ ω, (tok.tokenLength (fun k ↦ S k ω) 0 : ℝ) ∂μ :=
  processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX
    (ae_mem_omegaB_of_ergodic tok hS hErgB)

/-- Almost-sure form of `processEntropyRateBits_char_eq_div_of_ergodic`. -/
theorem ae_processEntropyRateBits_char_eq_div_of_ergodic {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    (hErgB : Ergodic (shift ℕ) (pathLaw μ (tokenLengthProcess tok S))) :
    ∀ᵐ _ω ∂μ, processEntropyRateBits μ S =
      processEntropyRateBits μ (tokenProcess tok S) /
        ∫ ω', (tok.tokenLength (fun k ↦ S k ω') 0 : ℝ) ∂μ :=
  Filter.Eventually.of_forall fun _ω ↦
    processEntropyRateBits_char_eq_div_of_ergodic tok hinj hS hErgS hErgX hErgB

end EntropyRateScaling

section CrossEntropyUpperBounds

private lemma ereal_div_le_liminf_of_le_liminf {a eb : ℝ} (heb : 0 < eb) {f : ℕ → ℝ}
    (hlim : (a : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (f n : EReal)) atTop) :
    ((a / eb : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((f n / eb : ℝ) : EReal)) atTop := by
  rw [le_liminf_iff]
  intro z hz
  cases z with
  | bot =>
    exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hz (not_lt_of_ge le_top)
  | coe r =>
    have hr : r < a / eb := EReal.coe_lt_coe_iff.mp hz
    have hreb : r * eb < a := (lt_div_iff₀ heb).mp hr
    have hreb_ereal :
        ((r * eb : ℝ) : EReal) < Filter.liminf (fun n : ℕ ↦ (f n : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hreb) hlim
    have hev : ∀ᶠ n : ℕ in atTop, ((r * eb : ℝ) : EReal) < (f n : EReal) :=
      Filter.eventually_lt_of_lt_liminf hreb_ereal
    filter_upwards [hev] with n hn
    have hfn : r < f n / eb := (lt_div_iff₀ heb).mpr (EReal.coe_lt_coe_iff.mp hn)
    exact EReal.coe_lt_coe_iff.mpr hfn

private lemma real_div_le_liminf_of_le_liminf {a eb : ℝ} (heb : 0 < eb) {f : ℕ → ℝ}
    (hlim : a ≤ Filter.liminf f atTop)
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop f)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop f) :
    a / eb ≤ Filter.liminf (fun n : ℕ ↦ f n / eb) atTop := by
  have hcobdd_div : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ f n / eb) := by
    obtain ⟨B, hB⟩ := hcobdd
    refine ⟨B / eb, fun c hc ↦ ?_⟩
    have hc_mul : ∀ᶠ n : ℕ in atTop, c * eb ≤ f n := by
      filter_upwards [hc] with n hn
      exact (le_div_iff₀ heb).mp hn
    exact (le_div_iff₀ heb).mpr (hB (c * eb) hc_mul)
  refine le_of_forall_lt fun r hr ↦ ?_
  let m : ℝ := (r + a / eb) / 2
  have hrm : r < m := by dsimp only [m]; linarith
  have hma : m < a / eb := by dsimp only [m]; linarith
  have hmeb : m * eb < Filter.liminf f atTop :=
    lt_of_lt_of_le ((lt_div_iff₀ heb).mp hma) hlim
  have hev : ∀ᶠ n : ℕ in atTop, m * eb < f n :=
    Filter.eventually_lt_of_lt_liminf hmeb hbdd
  have hm_le : m ≤ Filter.liminf (fun n : ℕ ↦ f n / eb) atTop := by
    refine Filter.le_liminf_of_le hcobdd_div ?_
    filter_upwards [hev] with n hn
    exact ((lt_div_iff₀ heb).mpr hn).le
  exact lt_of_lt_of_le hrm hm_le

/-- **Asymptotic Cross-Entropy Upper Bound under Tokenization (extended-real `liminf` form)**:
for any full-support causal LLM predictor `q : CausalSource β` on the token alphabet `β`,
the character entropy rate `processEntropyRateBits μ S` is almost surely bounded above in `EReal`
by the `liminf` of the normalized empirical cross-entropy rate divided by `eb`. -/
theorem ae_processEntropyRateBits_le_liminf_ereal_crossEntropy_div {Ω α β : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hq : ∀ ctx x, q ctx x ≠ 0) :
    ∀ᵐ ω ∂μ, (processEntropyRateBits μ S : EReal) ≤
      Filter.liminf (fun n : ℕ ↦
        ((q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω)) / eb : ℝ) :
          EReal)) atTop := by
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := lt_of_lt_of_le zero_lt_one (one_le_of_ae_mem_omegaB tok S hB)
  have hck := q.ae_processEntropyRateBits_le_liminf_ereal_crossEntropyRateBits
    (measurable_tokenProcess tok hS) hErgX hq
  filter_upwards [hck] with ω hω
  rw [h1]
  exact ereal_div_le_liminf_of_le_liminf heb_pos hω

/-- **Asymptotic Cross-Entropy Upper Bound under Tokenization (real `liminf` form)**:
under the hypotheses of `ae_processEntropyRateBits_le_liminf_ereal_crossEntropy_div` together
with almost-sure coboundedness `Filter.IsCoboundedUnder (· ≥ ·)` of the token cross-entropy
sequence, `processEntropyRateBits μ S` is almost surely at most the real `liminf` of
`q.crossEntropyRateBits (...) / eb`. -/
theorem ae_processEntropyRateBits_le_liminf_crossEntropy_div {Ω α β : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hq : ∀ ctx x, q ctx x ≠ 0)
    (hcobdd : ∀ᵐ ω ∂μ, Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω)))) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ S ≤
      Filter.liminf (fun n : ℕ ↦
        q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω)) / eb) atTop := by
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := lt_of_lt_of_le zero_lt_one (one_le_of_ae_mem_omegaB tok S hB)
  have hck := q.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits
    (measurable_tokenProcess tok hS) hErgX hq hcobdd
  filter_upwards [hck, hcobdd] with ω hω hω_cobdd
  rw [h1]
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω))) :=
    Filter.isBoundedUnder_of_eventually_ge (a := 0)
      (Filter.Eventually.of_forall fun _ ↦ CausalSource.crossEntropyRateBits_nonneg _ _)
  exact real_div_le_liminf_of_le_liminf heb_pos hω hbdd hω_cobdd

/-- **Asymptotic Cross-Entropy Upper Bound under Uniform Token Probability Positivity**:
when the causal predictor `q : CausalSource β` satisfies `∃ c > 0, ∀ ctx x, c ≤ (q ctx x).toReal`,
`processEntropyRateBits μ S` is almost surely bounded above by the real `liminf` of the token
empirical cross-entropy rate divided by `eb`. -/
theorem ae_processEntropyRateBits_le_liminf_crossEntropy_div_of_pos {Ω α β : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hpos : ∃ c : ℝ, 0 < c ∧ ∀ ctx x, c ≤ (q ctx x).toReal) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ S ≤
      Filter.liminf (fun n : ℕ ↦
        q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω)) / eb) atTop := by
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := lt_of_lt_of_le zero_lt_one (one_le_of_ae_mem_omegaB tok S hB)
  have hck := q.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits_of_pos
    (measurable_tokenProcess tok hS) hErgX hpos
  obtain ⟨c, hc_pos, hc_le⟩ := hpos
  have hsrc : ∀ ctx x, q ctx x ≠ 0 := fun ctx x h0 ↦ by
    have h := hc_le ctx x
    rw [h0, ENNReal.toReal_zero] at h
    exact not_lt_of_ge h hc_pos
  have hcobdd : ∀ ω : Ω, Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω))) := by
    intro ω
    refine Filter.isCoboundedUnder_ge_of_le atTop (x := -Real.logb 2 c) fun n ↦ ?_
    rw [CausalSource.crossEntropyRateBits_def]
    by_cases hn : n = 0
    · subst hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, div_zero]
      have hc1 : c ≤ 1 :=
        (hc_le [] (tokenProcess tok S 0 ω)).trans
          (ENNReal.toReal_mono ENNReal.one_ne_top ((q []).coe_le_one _))
      exact neg_nonneg.mpr (Real.logb_nonpos one_lt_two hc_pos.le hc1)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine (div_le_iff₀ hn_pos).mpr ?_
      calc ∑ i : Fin n, -Real.logb 2 (q (seqPrefix (prefixProj β n
              (fun j ↦ tokenProcess tok S j ω)) i)
            (prefixProj β n (fun j ↦ tokenProcess tok S j ω) i)).toReal
          ≤ ∑ _ : Fin n, -Real.logb 2 c := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact neg_le_neg ((Real.logb_le_logb one_lt_two hc_pos
              (ENNReal.toReal_pos (hsrc _ _) ((q _).apply_ne_top _))).mpr (hc_le _ _))
        _ = -Real.logb 2 c * (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  filter_upwards [hck] with ω hω
  rw [h1]
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω))) :=
    Filter.isBoundedUnder_of_eventually_ge (a := 0)
      (Filter.Eventually.of_forall fun _ ↦ CausalSource.crossEntropyRateBits_nonneg _ _)
  exact real_div_le_liminf_of_le_liminf heb_pos hω hbdd (hcobdd ω)

/-- **Asymptotic Cross-Entropy Upper Bound (convergent-rate form)**:
if the empirical token cross-entropy rate `q.crossEntropyRateBits` converges almost surely to
`L ω`, then `processEntropyRateBits μ S ≤ L ω / eb` almost surely. -/
theorem ae_processEntropyRateBits_le_of_tendsto_crossEntropy {Ω α β : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hq : ∀ ctx x, q ctx x ≠ 0) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω)))
      atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ S ≤ L ω / eb := by
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := lt_of_lt_of_le zero_lt_one (one_le_of_ae_mem_omegaB tok S hB)
  have hck := q.ae_processEntropyRateBits_le_of_tendsto
    (measurable_tokenProcess tok hS) hErgX hq hL
  filter_upwards [hck] with ω hω
  rw [h1]
  exact div_le_div_of_nonneg_right hω heb_pos.le

/-- **Asymptotic Cross-Entropy Upper Bound for Finite-Memory Causal LLM Predictors**:
for any full-support memory-`M` token predictor `memPred : (Fin M → β) → PMF β`,
`processEntropyRateBits μ S` is bounded above by the stationary expected one-step token log-loss
under `pathLaw μ (tokenProcess tok S)` divided by `eb`. -/
theorem processEntropyRateBits_le_integral_ofFiniteMemory_div {Ω α β : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (M : ℕ) {memPred : (Fin M → β) → PMF β} (hmem : ∀ w x, memPred w x ≠ 0) :
    processEntropyRateBits μ S ≤
      (∫ y : ℕ → β, -Real.logb 2 (memPred (fun j : Fin M ↦ y j.1) (y M)).toReal
        ∂(pathLaw μ (tokenProcess tok S))) / eb := by
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := lt_of_lt_of_le zero_lt_one (one_le_of_ae_mem_omegaB tok S hB)
  have hck := CausalSource.processEntropyRateBits_le_integral_ofFiniteMemory
    (measurable_tokenProcess tok hS) hErgX M hmem
  rw [h1]
  exact div_le_div_of_nonneg_right hck heb_pos.le

end CrossEntropyUpperBounds

end Papers.arxiv_2306_04050
