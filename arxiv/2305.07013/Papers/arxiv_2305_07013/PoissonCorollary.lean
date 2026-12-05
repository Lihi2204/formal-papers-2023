module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07013.PartialInformation
public import Papers.arxiv_2305_07013.PoissonSystem

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Independent Poisson Channels (Corollary 1), Blackwell Totality, and Non-Vacuity

This module formalizes the independent-channel specialization (`d₁' = d₂' = 1`) of Theorem 1
from Section III-B of Chaitanya Goswami, Amanda
Merkley, and Pulkit Grover, *Computing Unique Information for Poisson and Multinomial Systems*
(`arXiv:2305.07013v1`), together with Blackwell totality, the minimum-mutual-information redundancy
formula, a compiling counterexample refuting the reversed `<` (`\myleq`) inequality in
`\label{cor:ui_indep_poisson}`, and a strengthened dependent bivariate Poisson non-vacuity witness.

## Main declarations

* `Papers.arxiv_2305_07013.cor_indep_poisson_uniqueInfoMZY_eq_zero`,
  `Papers.arxiv_2305_07013.cor_indep_poisson_uniqueInfoMYZ_eq_zero`,
  `Papers.arxiv_2305_07013.cor_indep_poisson_ui_zero_or`,
  `Papers.arxiv_2305_07013.isBlackwellSufficient_total_indepPoisson`,
  `Papers.arxiv_2305_07013.redundantInfo_indep_poisson_eq_min`:
  repaired independent-channel specializations, UI trichotomy, Blackwell totality on
  $\mathbb{R}_{\ge 0}$, and $RI(M; \mathbf{Y}, \mathbf{Z}) = \min(I(M; \mathbf{Y}), I(M;
  \mathbf{Z}))$.
* `Papers.arxiv_2305_07013.twoPointPrior`,
  `Papers.arxiv_2305_07013.mutualInfo_twoPointPrior_compProd_ne_top`,
  `Papers.arxiv_2305_07013.counterexample_cor_indep_poisson_lt`:
  finite-mutual-information two-point prior and counterexample refuting the literal `<` (`\myleq`)
  inequality in `\label{cor:ui_indep_poisson}`.
* `Papers.arxiv_2305_07013.dependentBivariatePoissonWitness`:
  intended-domain joint non-vacuity witness on genuinely dependent bivariate Poisson channels
  ($d_1 = d_1' = d_2 = d_2' = 2$) with `Nonempty (BivariatePID P)` and $0 < RI(M; \mathbf{Y},
  \mathbf{Z})$.

## Source correspondence

* Section III-B (`\label{cor:ui_indep_poisson}`, lines 602–612):
  `cor_indep_poisson_uniqueInfoMZY_eq_zero`, `cor_indep_poisson_uniqueInfoMYZ_eq_zero`,
  `cor_indep_poisson_ui_zero_or`, `isBlackwellSufficient_total_indepPoisson`,
  `redundantInfo_indep_poisson_eq_min`, `counterexample_cor_indep_poisson_lt`.
* Section III-B (`\label{theorem:1:poisson_depend}`, lines 538–601):
  `dependentBivariatePoissonWitness`.

## Formalization Notes

* In `\label{cor:ui_indep_poisson}` (Section III-B, line 605), the displayed SNR condition writes
  $\sum_{i=1}^{d_1} \gamma_i^{\mathbf{Y}} \myleq \sum_{i=1}^{d_2} \gamma_i^{\mathbf{Z}}$, where
  the macro `\myleq` expands to `<` (line 74), reversing the $\ge$ dominance direction of
  `\label{theorem:1:poisson_depend}` (eq. (18), line 544) cited in its proof and prose (lines
  610–612). Under $\sum_{i=1}^{d_1} \gamma_i^{\mathbf{Y}} < \sum_{i=1}^{d_2}
  \gamma_i^{\mathbf{Z}}$, it is $UI(M; \mathbf{Y} \setminus \mathbf{Z})$ that vanishes
  (`cor_indep_poisson_uniqueInfoMYZ_eq_zero`), whereas $UI(M; \mathbf{Z} \setminus \mathbf{Y})$
  can be strictly positive (`counterexample_cor_indep_poisson_lt`); the intended specialization of
  `\label{theorem:1:poisson_depend}` is $\sum_{i=1}^{d_2} \gamma_i^{\mathbf{Z}} \le \sum_{i=1}^{d_1}
  \gamma_i^{\mathbf{Y}} \implies UI(M; \mathbf{Z} \setminus \mathbf{Y}) = 0$
  (`cor_indep_poisson_uniqueInfoMZY_eq_zero`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2305_07013

/-! ### 1. Independent Poisson channels -/

/-- **Repaired specialization of `\label{theorem:1:poisson_depend}` to independent Poisson channels
($d_1' = d_2' = 1$)**: when the total SNR of $\mathbf{Z}$ is at
most the total SNR of $\mathbf{Y}$, $\Delta_P$ contains a Markov chain $M \to \mathbf{Y} \to
\mathbf{Z}$ and $UI(M; \mathbf{Z} \setminus \mathbf{Y}) = 0$. -/
theorem cor_indep_poisson_uniqueInfoMZY_eq_zero {d₁ d₂ : ℕ}
    {P : Measure (ℝ × (Fin d₁ → ℕ) × (Fin d₂ → ℕ))} {μM : Measure ℝ}
    {γY : GenIdx d₁ 1 → ℝ≥0} {γZ : GenIdx d₂ 1 → ℝ≥0}
    (hP : IsPoissonBroadcast P μM γY γZ)
    (hsum : ∑ i : Fin d₂, γZ (singletonGenIdx le_rfl i) ≤
      ∑ i : Fin d₁, γY (singletonGenIdx le_rfl i)) :
    (∃ Q ∈ deltaP P, IsMarkovChainMYZ Q) ∧
      eUniqueInfoMZY P = 0 ∧ uniqueInfoMZY P = 0 := by
  refine uniqueInfoMZY_eq_zero_of_isPoissonBroadcast hP le_rfl fun j hj1 hjd ↦ ?_
  have hj : j = 1 := le_antisymm hjd hj1
  subst hj
  simpa only [orderSNRSum_one_one] using hsum

/-- **Complementary direction for independent Poisson channels ($d_1' = d_2' = 1$)**: under the
inequality $\sum_{i=1}^{d_1} \gamma_i^{\mathbf{Y}} \le \sum_{i=1}^{d_2} \gamma_i^{\mathbf{Z}}$
(and in particular under the strict inequality `<` written via `\myleq` in
`\label{cor:ui_indep_poisson}`), $\Delta_P$ contains a reverse Markov chain $M \to \mathbf{Z} \to
\mathbf{Y}$ and it is $UI(M; \mathbf{Y} \setminus \mathbf{Z})$ that vanishes. -/
theorem cor_indep_poisson_uniqueInfoMYZ_eq_zero {d₁ d₂ : ℕ}
    {P : Measure (ℝ × (Fin d₁ → ℕ) × (Fin d₂ → ℕ))} {μM : Measure ℝ}
    {γY : GenIdx d₁ 1 → ℝ≥0} {γZ : GenIdx d₂ 1 → ℝ≥0}
    (hP : IsPoissonBroadcast P μM γY γZ)
    (hsum : ∑ i : Fin d₁, γY (singletonGenIdx le_rfl i) ≤
      ∑ i : Fin d₂, γZ (singletonGenIdx le_rfl i)) :
    (∃ Q ∈ deltaP P, IsMarkovChainMZY Q) ∧
      eUniqueInfoMYZ P = 0 ∧ uniqueInfoMYZ P = 0 := by
  refine uniqueInfoMYZ_eq_zero_of_isPoissonBroadcast hP le_rfl fun j hj1 hjd ↦ ?_
  have hj : j = 1 := le_antisymm hjd hj1
  subst hj
  simpa only [orderSNRSum_one_one] using hsum

/-- **Unconditional unique information trichotomy for independent Poisson systems ($d_1' = d_2' =
1$)**: for any conditionally independent ideal Poisson broadcast system, at least one of
$UI(M; \mathbf{Z} \setminus \mathbf{Y})$ or $UI(M; \mathbf{Y} \setminus \mathbf{Z})$ vanishes. -/
theorem cor_indep_poisson_ui_zero_or {d₁ d₂ : ℕ}
    {P : Measure (ℝ × (Fin d₁ → ℕ) × (Fin d₂ → ℕ))} {μM : Measure ℝ}
    {γY : GenIdx d₁ 1 → ℝ≥0} {γZ : GenIdx d₂ 1 → ℝ≥0}
    (hP : IsPoissonBroadcast P μM γY γZ) :
    uniqueInfoMZY P = 0 ∨ uniqueInfoMYZ P = 0 := by
  rcases le_total
      (∑ i : Fin d₂, γZ (singletonGenIdx le_rfl i))
      (∑ i : Fin d₁, γY (singletonGenIdx le_rfl i)) with hZY | hYZ
  · exact Or.inl (cor_indep_poisson_uniqueInfoMZY_eq_zero hP hZY).2.2
  · exact Or.inr (cor_indep_poisson_uniqueInfoMYZ_eq_zero hP hYZ).2.2

/-- **Blackwell totality for independent multivariate Poisson channels ($d_1' = d_2' = 1$)**:
for any $d_1, d_2 \in \mathbb{N}$ and SNR vectors $\gamma^{\mathbf{Y}}, \gamma^{\mathbf{Z}}$,
one of the two channels on $\mathbb{R}_{\ge 0}$ is Blackwell sufficient for the other. -/
theorem isBlackwellSufficient_total_indepPoisson {d₁ d₂ : ℕ}
    (γY : GenIdx d₁ 1 → ℝ≥0) (γZ : GenIdx d₂ 1 → ℝ≥0) :
    ProbabilityTheory.IsBlackwellSufficient
        (poissonChannelKernelNNReal d₁ 1 γY)
        (poissonChannelKernelNNReal d₂ 1 γZ) ∨
      ProbabilityTheory.IsBlackwellSufficient
        (poissonChannelKernelNNReal d₂ 1 γZ)
        (poissonChannelKernelNNReal d₁ 1 γY) := by
  rcases le_total
      (∑ i : Fin d₂, γZ (singletonGenIdx le_rfl i))
      (∑ i : Fin d₁, γY (singletonGenIdx le_rfl i)) with hZY | hYZ
  · refine Or.inl (isBlackwellSufficient_poissonChannelKernelNNReal le_rfl γY γZ
      fun j hj1 hjd ↦ ?_)
    have hj : j = 1 := le_antisymm hjd hj1
    subst hj
    simpa only [orderSNRSum_one_one] using hZY
  · refine Or.inr (isBlackwellSufficient_poissonChannelKernelNNReal le_rfl γZ γY
      fun j hj1 hjd ↦ ?_)
    have hj : j = 1 := le_antisymm hjd hj1
    subst hj
    simpa only [orderSNRSum_one_one] using hYZ

/-- **Minimum-mutual-information redundancy formula** for any finite-information independent
Poisson broadcast system ($d_1' = d_2' = 1$):
$RI(M; \mathbf{Y}, \mathbf{Z}) = \min(I(M; \mathbf{Y}), I(M; \mathbf{Z}))$ unconditionally. -/
theorem redundantInfo_indep_poisson_eq_min {d₁ d₂ : ℕ}
    {P : Measure (ℝ × (Fin d₁ → ℕ) × (Fin d₂ → ℕ))} {μM : Measure ℝ}
    {γY : GenIdx d₁ 1 → ℝ≥0} {γZ : GenIdx d₂ 1 → ℝ≥0}
    (hP : IsPoissonBroadcast P μM γY γZ)
    (hfin : InformationTheory.mutualInfo P ≠ ∞) :
    redundantInfo P = min (mutualInfoMYReal P) (mutualInfoMZReal P) := by
  have : IsProbabilityMeasure P := (isPoissonBroadcast_iff.mp hP).1
  have hsymm := mutualInfoMYReal_sub_uniqueInfoMYZ_eq hfin
  rw [redundantInfo_def]
  rcases cor_indep_poisson_ui_zero_or hP with huZY | huYZ
  · have hle : mutualInfoMZReal P ≤ mutualInfoMYReal P := by linarith [uniqueInfoMYZ_nonneg P]
    rw [huZY, sub_zero, min_eq_right hle]
  · have hle : mutualInfoMYReal P ≤ mutualInfoMZReal P := by linarith [uniqueInfoMZY_nonneg P]
    rw [min_eq_left hle]
    linarith

/-! ### 2. Two-point prior and counterexample to `\myleq` (`<`) in `\label{cor:ui_indep_poisson}` -/

/-- The uniform two-point positive prior $\mu_M = \frac{1}{2} \delta_1 + \frac{1}{2} \delta_2$ on
$\mathbb{R}$, supported strictly inside $(0, \infty)$. -/
noncomputable def twoPointPrior : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)

/-- Definitional unfolding of `twoPointPrior`. -/
theorem twoPointPrior_def :
    twoPointPrior =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ) := by
  rfl

/-- `twoPointPrior` is a probability measure. -/
instance instIsProbabilityMeasureTwoPointPrior : IsProbabilityMeasure twoPointPrior := by
  refine ⟨?_⟩
  rw [twoPointPrior_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

/-- `twoPointPrior` assigns zero mass to $(-\infty, 0]$. -/
theorem twoPointPrior_le_zero : twoPointPrior {m : ℝ | m ≤ 0} = 0 := by
  have hm : MeasurableSet {m : ℝ | m ≤ 0} := measurableSet_Iic
  rw [twoPointPrior_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  have h1 : (1 : ℝ) ∉ {m : ℝ | m ≤ 0} := by simp
  have h2 : (2 : ℝ) ∉ {m : ℝ | m ≤ 0} := by simp
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp

/-- `twoPointPrior` assigns zero mass to $(-\infty, 0)$. -/
theorem twoPointPrior_lt_zero : twoPointPrior {m : ℝ | m < 0} = 0 :=
  measure_mono_null (fun _ (hm : _ < (0 : ℝ)) ↦ le_of_lt hm) twoPointPrior_le_zero

private lemma lintegral_twoPointPrior {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ m, f m ∂twoPointPrior = (2 : ℝ≥0∞)⁻¹ * f 1 + (2 : ℝ≥0∞)⁻¹ * f 2 := by
  rw [twoPointPrior_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' 1 hf, lintegral_dirac' 2 hf]
  simp only [smul_eq_mul]

private lemma smul_le_snd_twoPointPrior_compProd {X : Type*} [MeasurableSpace X]
    (κ : Kernel ℝ X) [IsMarkovKernel κ] :
    (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • κ 1 ≤ (twoPointPrior.compProd κ).snd) ∧
      (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • κ 2 ≤ (twoPointPrior.compProd κ).snd) := by
  have hcoe : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by simp
  have hsnd : ∀ s : Set X, MeasurableSet s →
      (twoPointPrior.compProd κ).snd s =
        (2 : ℝ≥0∞)⁻¹ * κ 1 s + (2 : ℝ≥0∞)⁻¹ * κ 2 s := by
    intro s hs
    rw [Measure.snd_apply hs, Measure.compProd_apply (hs.preimage measurable_snd)]
    have hpre : ∀ m : ℝ, Prod.mk m ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ ↦ rfl
    simp_rw [hpre]
    exact lintegral_twoPointPrior (Kernel.measurable_coe κ hs)
  refine ⟨Measure.le_iff.mpr fun s hs ↦ ?_, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  · rw [smul_apply, smul_eq_mul, hcoe, hsnd s hs]
    exact le_self_add
  · rw [smul_apply, smul_eq_mul, hcoe, hsnd s hs]
    exact le_add_self

/-- Any Markov kernel $\kappa : \mathrm{Kernel}\ \mathbb{R}\ X$ driven by `twoPointPrior` has
strictly finite mutual information $I(M; X) < \infty$. -/
theorem mutualInfo_twoPointPrior_compProd_ne_top {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated ℝ X]
    (κ : Kernel ℝ X) [IsMarkovKernel κ] :
    InformationTheory.mutualInfo (twoPointPrior.compProd κ) ≠ ∞ := by
  let R := (twoPointPrior.compProd κ).snd
  have : IsProbabilityMeasure R := inferInstance
  have hprod : (twoPointPrior.compProd κ).fst.prod R =
      twoPointPrior.compProd (Kernel.const ℝ R) := by
    rw [Measure.fst_compProd, Measure.compProd_const]
  rw [InformationTheory.mutualInfo_def, hprod, TauCeti.klDiv_compProd_right]
  have hmeas : Measurable (fun m : ℝ ↦ InformationTheory.klDiv (κ m) (Kernel.const ℝ R m)) :=
    Kernel.measurable_klDiv κ (Kernel.const ℝ R)
  have heq : (∫⁻ m, InformationTheory.klDiv (κ m) (Kernel.const ℝ R m) ∂twoPointPrior) =
      (2 : ℝ≥0∞)⁻¹ * InformationTheory.klDiv (κ 1) R +
        (2 : ℝ≥0∞)⁻¹ * InformationTheory.klDiv (κ 2) R := by
    simpa [Kernel.const_apply] using lintegral_twoPointPrior hmeas
  simp only [Kernel.const_apply] at heq ⊢
  rw [heq]
  obtain ⟨hle1, hle2⟩ := smul_le_snd_twoPointPrior_compProd κ
  have hc : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have hfin1 : InformationTheory.klDiv (κ 1) R ≠ ∞ :=
    InformationTheory.klDiv_ne_top_of_smul_le_right hc hle1 (by simp)
  have hfin2 : InformationTheory.klDiv (κ 2) R ≠ ∞ :=
    InformationTheory.klDiv_ne_top_of_smul_le_right hc hle2 (by simp)
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hfin1, ENNReal.mul_ne_top (by simp) hfin2⟩

private lemma map_eval_zero_fin_one (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 1 ↦ ν).map (fun y : Fin 1 → ℕ ↦ y 0) = ν := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  have hpre : (fun y : Fin 1 → ℕ ↦ y 0) ⁻¹' {k} = {fun _ : Fin 1 ↦ k} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ congrFun h 0⟩
    ext i
    fin_cases i
    exact h
  rw [hpre, Measure.pi_singleton, Fin.prod_univ_one]

private lemma map_eval_zero_fin_two (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 2 ↦ ν).map (fun z : Fin 2 → ℕ ↦ z 0) = ν := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hmeas : Measurable (fun z : Fin 2 → ℕ ↦ z 0) := measurable_pi_apply 0
  rw [Measure.map_apply hmeas (measurableSet_singleton k)]
  have hpre :
      (fun z : Fin 2 → ℕ ↦ z 0) ⁻¹' {k} =
        Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then {k} else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two]
    simp
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  simp

private lemma counterexample_slice_rect (P : Measure (ℝ × (Fin 1 → ℕ) × (Fin 2 → ℕ)))
    (hMZ : marginalMZ P = twoPointPrior.compProd (poissonChannelKernel 2 1 (fun _ ↦ 1)))
    (m₀ : ℝ) (hm₀ : m₀ = 1 ∨ m₀ = 2) (T : Set ℕ) :
    ((marginalMZ P).map (fun p : ℝ × (Fin 2 → ℕ) ↦ (p.1, p.2 0, p.2 1)))
        ({m₀} ×ˢ ({0} ×ˢ T)) =
      (2 : ℝ≥0∞)⁻¹ *
        (poissonMeasure (Real.toNNReal m₀) {0} * poissonMeasure (Real.toNNReal m₀) T) := by
  have he : Measurable (fun p : ℝ × (Fin 2 → ℕ) ↦ (p.1, p.2 0, p.2 1)) := by fun_prop
  have hT : MeasurableSet T := MeasurableSet.of_discrete
  have hrect : MeasurableSet ({m₀} ×ˢ ({0} ×ˢ T) : Set (ℝ × ℕ × ℕ)) :=
    (measurableSet_singleton m₀).prod ((measurableSet_singleton 0).prod hT)
  rw [Measure.map_apply he hrect]
  have hpre :
      (fun p : ℝ × (Fin 2 → ℕ) ↦ (p.1, p.2 0, p.2 1)) ⁻¹' ({m₀} ×ˢ ({0} ×ˢ T)) =
        {m₀} ×ˢ Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then {0} else T) := by
    ext ⟨m, z⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two]
    simp
  have hpi_meas : MeasurableSet (Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then {0} else T)) :=
    MeasurableSet.of_discrete
  rw [hpre, hMZ, Measure.compProd_apply_prod (measurableSet_singleton m₀) hpi_meas]
  have hf_meas : Measurable (fun m : ℝ ↦
      Set.indicator ({m₀} : Set ℝ)
        (fun x ↦ poissonChannelKernel 2 1 (fun _ ↦ 1) x
          (Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then {0} else T))) m) :=
    (Kernel.measurable_coe _ hpi_meas).indicator (measurableSet_singleton m₀)
  rw [← lintegral_indicator (measurableSet_singleton m₀), lintegral_twoPointPrior hf_meas]
  have hchan : ∀ m : ℝ,
      poissonChannelKernel 2 1 (fun _ ↦ 1) m
          (Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then {0} else T)) =
        poissonMeasure (Real.toNNReal m) {0} * poissonMeasure (Real.toNNReal m) T := by
    intro m
    rw [poissonChannelKernel_apply, multivariatePoissonMeasure_one_eq_pi, Measure.pi_pi,
      Fin.prod_univ_two]
    simp [scaledGenRate_apply]
  rcases hm₀ with rfl | rfl
  · have h12 : (2 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by norm_num
    rw [Set.indicator_of_mem (Set.mem_singleton 1), Set.indicator_of_notMem h12, mul_zero, add_zero,
      hchan 1]
  · have h21 : (1 : ℝ) ∉ ({(2 : ℝ)} : Set ℝ) := by norm_num
    rw [Set.indicator_of_notMem h21, Set.indicator_of_mem (Set.mem_singleton 2), mul_zero, zero_add,
      hchan 2]

/-- **Counterexample to the literal `<` (`\myleq`) direction in `\label{cor:ui_indep_poisson}`**:
there exist dimensions $d_1 = 1, d_2 = 2$ ($d_1' = d_2' = 1$), a positive input distribution
$\mu_M$ with $\mu_M((-\infty, 0]) = 0$, strictly positive SNR vectors $\gamma^{\mathbf{Y}} \in
(\mathbb{R}^+)^{d_1}$ and $\gamma^{\mathbf{Z}} \in (\mathbb{R}^+)^{d_2}$ satisfying the literal
displayed inequality $\sum_{i=1}^{d_1} \gamma_i^{\mathbf{Y}} < \sum_{i=1}^{d_2}
\gamma_i^{\mathbf{Z}}$, and a valid Poisson broadcast distribution $P$ with finite mutual
information such that $0 < UI(M; \mathbf{Z} \setminus \mathbf{Y})$ (hence
$UI(M; \mathbf{Z} \setminus \mathbf{Y}) \ne 0$). -/
theorem counterexample_cor_indep_poisson_lt :
    ∃ (μM : Measure ℝ) (γY : GenIdx 1 1 → ℝ≥0) (γZ : GenIdx 2 1 → ℝ≥0)
      (P : Measure (ℝ × (Fin 1 → ℕ) × (Fin 2 → ℕ))),
      IsPoissonBroadcast P μM γY γZ ∧
      μM {m : ℝ | m ≤ 0} = 0 ∧
      (∀ α, 0 < γY α) ∧
      (∀ α, 0 < γZ α) ∧
      ∑ i : Fin 1, γY (singletonGenIdx le_rfl i) <
        ∑ i : Fin 2, γZ (singletonGenIdx le_rfl i) ∧
      InformationTheory.mutualInfo P ≠ ∞ ∧
      0 < uniqueInfoMZY P ∧
      uniqueInfoMZY P ≠ 0 := by
  let γY : GenIdx 1 1 → ℝ≥0 := fun _ ↦ 1
  let γZ : GenIdx 2 1 → ℝ≥0 := fun _ ↦ 1
  let P := poissonBroadcastMeasure twoPointPrior 1 1 2 1 γY γZ
  have hfinP : InformationTheory.mutualInfo P ≠ ∞ := by
    dsimp only [P]
    rw [poissonBroadcastMeasure_def]
    exact mutualInfo_twoPointPrior_compProd_ne_top
      ((poissonChannelKernel 1 1 γY).prod (poissonChannelKernel 2 1 γZ))
  have hpos : 0 < uniqueInfoMZY P := by
    refine pos_uniqueInfoMZY_of_mutualInfo_lt hfinP ?_
    let e₂ : (Fin 2 → ℕ) → ℕ × ℕ := fun z ↦ (z 0, z 1)
    let e₂' : ℕ × ℕ → (Fin 2 → ℕ) := fun q i ↦ if i = 0 then q.1 else q.2
    let P_MZZ : Measure (ℝ × ℕ × ℕ) := (marginalMZ P).map (Prod.map id e₂)
    have : IsProbabilityMeasure P_MZZ :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hMZ_eq : InformationTheory.mutualInfo (marginalMZ P) =
        InformationTheory.mutualInfo P_MZZ := by
      refine le_antisymm ?_ (InformationTheory.mutualInfo_map_prodMap_le _ measurable_id
        Measurable.of_discrete)
      have hinv : P_MZZ.map (Prod.map id e₂') = marginalMZ P := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        have hid : (Prod.map (id : ℝ → ℝ) e₂' ∘ Prod.map id e₂) = id := by
          ext ⟨m, z⟩ : 1
          refine Prod.ext rfl ?_
          ext i
          fin_cases i <;> rfl
        rw [hid, Measure.map_id]
      simpa [hinv] using InformationTheory.mutualInfo_map_prodMap_le (f := id) (g := e₂')
        P_MZZ measurable_id Measurable.of_discrete
    let e₁ : (Fin 1 → ℕ) → ℕ := fun y ↦ y 0
    let e₁' : ℕ → (Fin 1 → ℕ) := fun k _ ↦ k
    have hMY_map : (marginalMY P).map (Prod.map id e₁) = marginalMY P_MZZ := by
      have h1 : marginalMY P_MZZ = (marginalMZ P).map (Prod.map id (fun z : Fin 2 → ℕ ↦ z 0)) := by
        rw [marginalMY_def, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [h1, marginalMY_poissonBroadcastMeasure, marginalMZ_poissonBroadcastMeasure]
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs,
        Measure.compProd_apply (hs.preimage (by fun_prop)),
        Measure.compProd_apply (hs.preimage (by fun_prop))]
      refine lintegral_congr fun m ↦ ?_
      have hslice : MeasurableSet (Prod.mk m ⁻¹' s) := hs.preimage measurable_prodMk_left
      have hl :
          poissonChannelKernel 1 1 γY m (Prod.mk m ⁻¹' (Prod.map id e₁ ⁻¹' s)) =
            ((poissonChannelKernel 1 1 γY m).map e₁) (Prod.mk m ⁻¹' s) := by
        rw [Measure.map_apply Measurable.of_discrete hslice]
        rfl
      have hr :
          poissonChannelKernel 2 1 γZ m
              (Prod.mk m ⁻¹' (Prod.map id (fun z : Fin 2 → ℕ ↦ z 0) ⁻¹' s)) =
            ((poissonChannelKernel 2 1 γZ m).map (fun z : Fin 2 → ℕ ↦ z 0)) (Prod.mk m ⁻¹' s) := by
        rw [Measure.map_apply Measurable.of_discrete hslice]
        rfl
      rw [hl, hr, poissonChannelKernel_apply, poissonChannelKernel_apply,
        multivariatePoissonMeasure_one_eq_pi, multivariatePoissonMeasure_one_eq_pi]
      have hpi1 :
          (fun i : Fin 1 ↦ poissonMeasure (scaledGenRate γY m (singletonGenIdx le_rfl i))) =
            fun _ : Fin 1 ↦ poissonMeasure (Real.toNNReal m) :=
        funext fun i ↦ by
          rw [scaledGenRate_apply, singletonGenIdx_coe, Finset.card_singleton]
          simp [γY]
      have hpi2 :
          (fun i : Fin 2 ↦ poissonMeasure (scaledGenRate γZ m (singletonGenIdx le_rfl i))) =
            fun _ : Fin 2 ↦ poissonMeasure (Real.toNNReal m) :=
        funext fun i ↦ by
          rw [scaledGenRate_apply, singletonGenIdx_coe, Finset.card_singleton]
          simp [γZ]
      rw [hpi1, hpi2, map_eval_zero_fin_one, map_eval_zero_fin_two]
    have hMY_eq : InformationTheory.mutualInfo (marginalMY P) =
        InformationTheory.mutualInfo (marginalMY P_MZZ) := by
      rw [← hMY_map]
      refine le_antisymm ?_ (InformationTheory.mutualInfo_map_prodMap_le _ measurable_id
        Measurable.of_discrete)
      have : IsProbabilityMeasure ((marginalMY P).map (Prod.map id e₁)) :=
        ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      have hinv : ((marginalMY P).map (Prod.map id e₁)).map (Prod.map id e₁') = marginalMY P := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        have hid : (Prod.map (id : ℝ → ℝ) e₁' ∘ Prod.map id e₁) = id := by
          ext ⟨m, y⟩ : 1
          refine Prod.ext rfl ?_
          ext i
          fin_cases i
          rfl
        rw [hid, Measure.map_id]
      simpa [hinv] using InformationTheory.mutualInfo_map_prodMap_le (f := id) (g := e₁')
        ((marginalMY P).map (Prod.map id e₁)) measurable_id Measurable.of_discrete
    have hMY_fin : InformationTheory.mutualInfo (marginalMY P) ≠ ∞ := by
      have hchain := mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ P
      rw [hchain] at hfinP
      exact (ENNReal.add_ne_top.mp hfinP).1
    rw [hMZ_eq, mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ P_MZZ, ← hMY_eq]
    refine ENNReal.lt_add_right hMY_fin ?_
    intro hcond0
    let S₀ : Set (ℝ × ℕ × ℕ) := {w | w.2.1 = 0}
    have hS₀_meas : MeasurableSet S₀ :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton 0)
    have h1_univ : P_MZZ ({(1 : ℝ)} ×ˢ ({0} ×ˢ Set.univ)) =
        (2 : ℝ≥0∞)⁻¹ *
          (poissonMeasure (Real.toNNReal 1) {0} * poissonMeasure (Real.toNNReal 1) Set.univ) :=
      counterexample_slice_rect P
        (marginalMZ_poissonBroadcastMeasure _ _ _ _ _ _ _) 1 (Or.inl rfl) Set.univ
    have h1_zero : P_MZZ ({(1 : ℝ)} ×ˢ ({0} ×ˢ ({0} : Set ℕ))) =
        (2 : ℝ≥0∞)⁻¹ *
          (poissonMeasure (Real.toNNReal 1) {0} * poissonMeasure (Real.toNNReal 1) {0}) :=
      counterexample_slice_rect P
        (marginalMZ_poissonBroadcastMeasure _ _ _ _ _ _ _) 1 (Or.inl rfl) {0}
    have h2_univ : P_MZZ ({(2 : ℝ)} ×ˢ ({0} ×ˢ Set.univ)) =
        (2 : ℝ≥0∞)⁻¹ *
          (poissonMeasure (Real.toNNReal 2) {0} * poissonMeasure (Real.toNNReal 2) Set.univ) :=
      counterexample_slice_rect P
        (marginalMZ_poissonBroadcastMeasure _ _ _ _ _ _ _) 2 (Or.inr rfl) Set.univ
    have h2_zero : P_MZZ ({(2 : ℝ)} ×ˢ ({0} ×ˢ ({0} : Set ℕ))) =
        (2 : ℝ≥0∞)⁻¹ *
          (poissonMeasure (Real.toNNReal 2) {0} * poissonMeasure (Real.toNNReal 2) {0}) :=
      counterexample_slice_rect P
        (marginalMZ_poissonBroadcastMeasure _ _ _ _ _ _ _) 2 (Or.inr rfl) {0}
    have hS₀_pos : 0 < P_MZZ S₀ := by
      have hsub : ({(1 : ℝ)} ×ˢ ({0} ×ˢ (Set.univ : Set ℕ))) ⊆ S₀ := by
        rintro ⟨m, z₀, z₁⟩ hm
        exact hm.2.1
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [h1_univ, Real.toNNReal_one, measure_univ, mul_one, poissonMeasure_singleton]
      have hexp_pos : 0 < Real.exp (-(1 : ℝ≥0)) * (1 : ℝ≥0) ^ 0 / (0 : ℕ).factorial := by
        positivity
      exact ENNReal.mul_pos (by simp) (ENNReal.ofReal_pos.mpr hexp_pos).ne'
    have hY0_ne : marginalY P_MZZ {0} ≠ 0 := by
      rw [marginalY_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
      exact hS₀_pos.ne'
    let ρ := condSliceMZ P_MZZ 0
    have hprob_cond : IsProbabilityMeasure (ProbabilityTheory.cond P_MZZ S₀) :=
      ProbabilityTheory.cond_isProbabilityMeasure hS₀_pos.ne'
    have hprob_ρ : IsProbabilityMeasure ρ := by
      dsimp only [ρ]
      rw [condSliceMZ_def]
      exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hmi_ρ_zero : InformationTheory.mutualInfo ρ = 0 := by
      rw [condMutualInfoMZ_def, lintegral_countable'] at hcond0
      have h0 : InformationTheory.mutualInfo ρ * marginalY P_MZZ {0} = 0 :=
        tsum_eq_zero_iff.mp hcond0 0
      exact (mul_eq_zero.mp h0).resolve_right hY0_ne
    have hρ_prod : ρ = ρ.fst.prod ρ.snd :=
      InformationTheory.mutualInfo_eq_zero_iff.mp hmi_ρ_zero
    have hcross_enn :
        ρ ({(1 : ℝ)} ×ˢ ({0} : Set ℕ)) * ρ ({(2 : ℝ)} ×ˢ Set.univ) =
          ρ ({(2 : ℝ)} ×ˢ ({0} : Set ℕ)) * ρ ({(1 : ℝ)} ×ˢ Set.univ) := by
      conv_lhs => rw [hρ_prod, Measure.prod_prod, hρ_prod, Measure.prod_prod]
      conv_rhs => rw [hρ_prod, Measure.prod_prod, hρ_prod, Measure.prod_prod]
      ring
    have hρ_eval : ∀ (m₀ : ℝ) (T : Set ℕ),
        ρ ({m₀} ×ˢ T) = (P_MZZ S₀)⁻¹ * P_MZZ ({m₀} ×ˢ ({0} ×ˢ T)) := by
      intro m₀ T
      have hrect : MeasurableSet ({m₀} ×ˢ T : Set (ℝ × ℕ)) :=
        (measurableSet_singleton m₀).prod MeasurableSet.of_discrete
      dsimp only [ρ]
      rw [condSliceMZ_def, Measure.map_apply (by fun_prop) hrect,
        ProbabilityTheory.cond_apply hS₀_meas]
      congr 2
      ext ⟨m, z₀, z₁⟩
      simp [S₀, and_left_comm]
    let c : ℝ := ((P_MZZ S₀)⁻¹).toReal
    have hc_pos : 0 < c :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top P_MZZ S₀))
        (ENNReal.inv_ne_top.mpr hS₀_pos.ne')
    have htoReal := congrArg ENNReal.toReal hcross_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      hρ_eval 1 {0}, hρ_eval 2 Set.univ, hρ_eval 2 {0}, hρ_eval 1 Set.univ,
      h1_zero, h2_univ, h2_zero, h1_univ] at htoReal
    have h1_nn : Real.toNNReal (1 : ℝ) = 1 := Real.toNNReal_one
    have h2_nn : Real.toNNReal (2 : ℝ) = 2 := by
      apply NNReal.eq
      simp
    simp only [h1_nn, h2_nn, measure_univ, mul_one, poissonMeasure_singleton, Nat.factorial_zero,
      Nat.cast_one, pow_zero, div_one, NNReal.coe_one, NNReal.coe_ofNat] at htoReal
    repeat rw [ENNReal.toReal_mul] at htoReal
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htoReal
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
    simp only [h2inv] at htoReal
    change (c * ((2 : ℝ)⁻¹ * (Real.exp (-1) * Real.exp (-1)))) *
        (c * ((2 : ℝ)⁻¹ * Real.exp (-2))) =
      (c * ((2 : ℝ)⁻¹ * (Real.exp (-2) * Real.exp (-2)))) *
        (c * ((2 : ℝ)⁻¹ * Real.exp (-1))) at htoReal
    have hfactor :
        (c ^ 2 / 4) * (Real.exp (-1) * Real.exp (-1) * Real.exp (-2)) =
          (c ^ 2 / 4) * (Real.exp (-2) * Real.exp (-2) * Real.exp (-1)) := by
      linarith
    have hc4 : c ^ 2 / 4 ≠ 0 := by positivity
    have hcancel := mul_left_cancel₀ hc4 hfactor
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hcancel
    norm_num at hcancel
  refine ⟨twoPointPrior, γY, γZ, P,
    isPoissonBroadcast_poissonBroadcastMeasure twoPointPrior_lt_zero 1 1 2 1 γY γZ,
    twoPointPrior_le_zero,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, hfinP, hpos, hpos.ne'⟩
  simp [γY, γZ]

/-! ### 3. Intended-domain joint non-vacuity witness for the dependent Poisson system -/

/-- **Intended-domain joint non-vacuity witness for `\label{theorem:1:poisson_depend}`** on
genuinely dependent bivariate Poisson channels ($d_1 = d_1' = d_2 = d_2' = 2$): both channels have
strictly positive main-effect SNRs and strictly positive shared-pair covariance SNRs
($\gamma_{1,2}^{\mathbf{Y}} = 2 > 0$, $\gamma_{1,2}^{\mathbf{Z}} = 1 > 0$), positive scalar input
$M \in \{1, 2\}$, finite joint mutual information $I(M; \mathbf{Y}, \mathbf{Z}) < \infty$, orderwise
SNR dominance at both $j = 1$ and $j = 2$, a Markov chain coupling in $\Delta_P$,
`Nonempty (BivariatePID P)`, vanishing unique information $UI(M; \mathbf{Z} \setminus \mathbf{Y})
= 0$, closed-form BROJA PID atoms, and strictly positive redundant information $0 < RI(M;
\mathbf{Y}, \mathbf{Z})$. -/
theorem dependentBivariatePoissonWitness :
    let γY : GenIdx 2 2 → ℝ≥0 := fun _ ↦ 2
    let γZ : GenIdx 2 2 → ℝ≥0 := fun _ ↦ 1
    let P := poissonBroadcastMeasure twoPointPrior 2 2 2 2 γY γZ
    IsPoissonBroadcast P twoPointPrior γY γZ ∧
      twoPointPrior {m : ℝ | m ≤ 0} = 0 ∧
      0 < γY pairGenIdx ∧
      0 < γZ pairGenIdx ∧
      (∀ j, 1 ≤ j → j ≤ 2 → orderSNRSum γZ j ≤ orderSNRSum γY j) ∧
      InformationTheory.mutualInfo P ≠ ∞ ∧
      (∃ Q ∈ deltaP P, IsMarkovChainMYZ Q) ∧
      Nonempty (BivariatePID P) ∧
      uniqueInfoMZY P = 0 ∧
      redundantInfo P = mutualInfoMZReal P ∧
      uniqueInfoMYZ P = mutualInfoMYReal P - mutualInfoMZReal P ∧
      synergisticInfo P = mutualInfoMYZReal P - mutualInfoMYReal P ∧
      0 < redundantInfo P := by
  dsimp only
  let γY : GenIdx 2 2 → ℝ≥0 := fun _ ↦ 2
  let γZ : GenIdx 2 2 → ℝ≥0 := fun _ ↦ 1
  let P := poissonBroadcastMeasure twoPointPrior 2 2 2 2 γY γZ
  have hBroadcast : IsPoissonBroadcast P twoPointPrior γY γZ :=
    isPoissonBroadcast_poissonBroadcastMeasure twoPointPrior_lt_zero 2 2 2 2 γY γZ
  have hSNR : ∀ j, 1 ≤ j → j ≤ 2 → orderSNRSum γZ j ≤ orderSNRSum γY j := by
    intro j _ _
    rw [orderSNRSum_def, orderSNRSum_def]
    exact Finset.sum_le_sum fun _ _ ↦ by norm_num [γY, γZ]
  have hfin : InformationTheory.mutualInfo P ≠ ∞ := by
    dsimp only [P]
    rw [poissonBroadcastMeasure_def]
    exact mutualInfo_twoPointPrior_compProd_ne_top
      ((poissonChannelKernel 2 2 γY).prod (poissonChannelKernel 2 2 γZ))
  obtain ⟨hmc, _, hu0⟩ := uniqueInfoMZY_eq_zero_of_isPoissonBroadcast hBroadcast le_rfl hSNR
  obtain ⟨_, hri, huiYZ, hsi⟩ := pid_atoms_of_isPoissonBroadcast hBroadcast le_rfl hSNR hfin
  have hposRI : 0 < redundantInfo P := by
    rw [hri, mutualInfoMZReal_def]
    have hMZ_eq : marginalMZ P = twoPointPrior.compProd (poissonChannelKernel 2 2 γZ) :=
      marginalMZ_poissonBroadcastMeasure twoPointPrior 2 2 2 2 γY γZ
    have hMZ_fin : InformationTheory.mutualInfo (marginalMZ P) ≠ ∞ := by
      rw [hMZ_eq]
      exact mutualInfo_twoPointPrior_compProd_ne_top (poissonChannelKernel 2 2 γZ)
    have hMZ_ne0 : InformationTheory.mutualInfo (marginalMZ P) ≠ 0 := by
      rw [ne_eq, InformationTheory.mutualInfo_eq_zero_iff]
      intro hprod
      have heval_rect : ∀ (m₀ : ℝ) (hm₀ : m₀ = 1 ∨ m₀ = 2) (S : Set (Fin 2 → ℕ)),
          MeasurableSet S →
            marginalMZ P ({m₀} ×ˢ S) = (2 : ℝ≥0∞)⁻¹ * poissonChannelKernel 2 2 γZ m₀ S := by
        intro m₀ hm₀ S hS
        rw [hMZ_eq, Measure.compProd_apply_prod (measurableSet_singleton m₀) hS]
        have hf : Measurable (fun m : ℝ ↦
            Set.indicator ({m₀} : Set ℝ) (fun x ↦ poissonChannelKernel 2 2 γZ x S) m) :=
          (Kernel.measurable_coe _ hS).indicator (measurableSet_singleton m₀)
        rw [← lintegral_indicator (measurableSet_singleton m₀), lintegral_twoPointPrior hf]
        rcases hm₀ with rfl | rfl
        · have h12 : (2 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by norm_num
          rw [Set.indicator_of_mem (Set.mem_singleton 1), Set.indicator_of_notMem h12,
            mul_zero, add_zero]
        · have h21 : (1 : ℝ) ∉ ({(2 : ℝ)} : Set ℝ) := by norm_num
          rw [Set.indicator_of_notMem h21, Set.indicator_of_mem (Set.mem_singleton 2),
            mul_zero, zero_add]
      have hcross :
          marginalMZ P ({(1 : ℝ)} ×ˢ ({(0 : Fin 2 → ℕ)})) *
              marginalMZ P ({(2 : ℝ)} ×ˢ Set.univ) =
            marginalMZ P ({(2 : ℝ)} ×ˢ ({(0 : Fin 2 → ℕ)})) *
              marginalMZ P ({(1 : ℝ)} ×ˢ Set.univ) := by
        conv_lhs => rw [hprod, Measure.prod_prod, hprod, Measure.prod_prod]
        conv_rhs => rw [hprod, Measure.prod_prod, hprod, Measure.prod_prod]
        ring
      have hzero_eval : ∀ m : ℝ, 0 ≤ m →
          poissonChannelKernel 2 2 γZ m {(0 : Fin 2 → ℕ)} =
            ENNReal.ofReal (Real.exp (- ∑ α : GenIdx 2 2, (scaledGenRate γZ m α : ℝ))) := by
        intro m hm
        rw [poissonChannelKernel_eq_map, Kernel.map_apply _ Measurable.of_discrete,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton (0 : Fin 2 → ℕ))]
        have hpre : applyIncidenceMatrix 2 2 ⁻¹' {(0 : Fin 2 → ℕ)} = {(0 : GenIdx 2 2 → ℕ)} := by
          ext yg
          simp
        rw [hpre, poissonGenKernel_apply,
          ← ENNReal.ofReal_toReal (measure_ne_top _ {(0 : GenIdx 2 2 → ℕ)}),
          ← measureReal_def, generatorPoissonMeasure_real_singleton]
        simp
      have h10 := heval_rect 1 (Or.inl rfl) {(0 : Fin 2 → ℕ)} MeasurableSet.of_discrete
      have h20 := heval_rect 2 (Or.inr rfl) {(0 : Fin 2 → ℕ)} MeasurableSet.of_discrete
      have h1u := heval_rect 1 (Or.inl rfl) Set.univ MeasurableSet.univ
      have h2u := heval_rect 2 (Or.inr rfl) Set.univ MeasurableSet.univ
      rw [h10, h20, h1u, h2u, measure_univ, measure_univ,
        hzero_eval 1 zero_le_one, hzero_eval 2 (by norm_num)] at hcross
      have htoReal := congrArg ENNReal.toReal hcross
      simp only [ENNReal.toReal_mul, mul_one,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htoReal
      have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
      simp only [h2inv] at htoReal
      have hfactor :
          ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) *
              Real.exp (- ∑ α : GenIdx 2 2, (scaledGenRate γZ 1 α : ℝ)) =
            ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) *
              Real.exp (- ∑ α : GenIdx 2 2, (scaledGenRate γZ 2 α : ℝ)) := by
        linarith
      have hne4 : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ≠ 0 := by norm_num
      have hexp := Real.exp_injective (mul_left_cancel₀ hne4 hfactor)
      have hsum_eq : ∑ α : GenIdx 2 2, (scaledGenRate γZ 1 α : ℝ) =
          ∑ α : GenIdx 2 2, (scaledGenRate γZ 2 α : ℝ) := neg_inj.mp hexp
      have hsum_lt :
          ∑ α : GenIdx 2 2, (scaledGenRate γZ 1 α : ℝ) <
            ∑ α : GenIdx 2 2, (scaledGenRate γZ 2 α : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨pairGenIdx, Finset.mem_univ _⟩ fun α _ ↦ ?_
        rw [coe_scaledGenRate_of_nonneg γZ zero_le_one α,
          coe_scaledGenRate_of_nonneg γZ (by norm_num) α]
        have h1card : 1 ≤ α.1.card := α.one_le_card
        have h2pow : (1 : ℝ) < (2 : ℝ) ^ α.1.card :=
          one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.pos_iff_ne_zero.mp h1card)
        simpa [γZ] using h2pow
      exact hsum_lt.ne hsum_eq
    exact ENNReal.toReal_pos hMZ_ne0 hMZ_fin
  exact ⟨hBroadcast, twoPointPrior_le_zero, by norm_num [γY], by norm_num [γZ], hSNR, hfin,
    hmc, ⟨brojaPID P hfin⟩, hu0, hri, huiYZ, hsi, hposRI⟩

end Papers.arxiv_2305_07013
