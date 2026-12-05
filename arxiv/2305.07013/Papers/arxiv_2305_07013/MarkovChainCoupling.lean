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

public import PaperLib.Probability.Decision.BlackwellComparison
public import Papers.arxiv_2305_07013.BivariatePID

/-!
# Markov Chain Couplings in $\Delta_P$, Lemma 1, and Blackwell Sufficiency

This module formalizes 3-stage Markov chain couplings $M \to Y \to Z$ (and reverse couplings
$M \to Z \to Y$) on $M \times Y \times Z$, their marginal-matching criteria in $\Delta_P$, the
conditional independence vanishing of $I_Q(M; Z \mid Y)$, Lemma 1 establishing
$UI(M; Z \setminus Y) = I_{Q^*}(M; Z \mid Y) = 0$ when $\Delta_P$ contains a Markov chain, and the
consequence for Blackwell-sufficient channel pairs (`ProbabilityTheory.IsBlackwellSufficient`),
from Section II-B, Section III-B, and Appendix A-A of Chaitanya Goswami, Amanda Merkley, and
Pulkit Grover, *Computing Unique Information for Poisson and Multinomial Systems*
(`arXiv:2305.07013v1`).

## Main declarations

* `Papers.arxiv_2305_07013.markovChainCoupling`: the 3-stage Markov chain coupling $M \to Y \to Z$
  built from an $(M, Y)$-marginal measure $P_{M, Y}$ and a transition kernel $\kappa_{Z \mid Y}$.
* `Papers.arxiv_2305_07013.marginalMY_markovChainCoupling`,
  `Papers.arxiv_2305_07013.marginalMZ_markovChainCoupling_compProd`,
  `Papers.arxiv_2305_07013.markovChainCoupling_mem_deltaP`,
  `Papers.arxiv_2305_07013.markovChainCoupling_mem_deltaP_of_comp_eq`:
  marginal preservation and membership in $\Delta_P$ via kernel composition
  $\kappa_{Z \mid Y} \circ_k \kappa_Y = \kappa_Z$.
* `Papers.arxiv_2305_07013.IsMarkovChainMYZ`, `Papers.arxiv_2305_07013.IsMarkovChainMZY`:
  predicates characterizing Markov chain couplings $M \to Y \to Z$ and $M \to Z \to Y$.
* `Papers.arxiv_2305_07013.condSliceMZ_markovChainCoupling`,
  `Papers.arxiv_2305_07013.condMutualInfoMZ_eq_zero_of_isMarkovChainMYZ`,
  `Papers.arxiv_2305_07013.condMutualInfoMZReal_eq_zero_of_isMarkovChainMYZ`:
  conditional product factorization on $\{Y = y\}$ and vanishing of $I_Q(M; Z \mid Y)$.
* `Papers.arxiv_2305_07013.uniqueInfoMZY_eq_zero_of_markovChain_in_deltaP`,
  `Papers.arxiv_2305_07013.uniqueInfoMYZ_eq_zero_of_markovChain_in_deltaP`:
  Lemma 1 and its symmetric $M \to Z \to Y$ counterpart.
* `Papers.arxiv_2305_07013.uniqueInfoMZY_eq_zero_of_isBlackwellSufficient`,
  `Papers.arxiv_2305_07013.uniqueInfoMYZ_eq_zero_of_isBlackwellSufficient`:
  vanishing of BROJA unique information under `ProbabilityTheory.IsBlackwellSufficient`.

## Source correspondence

* `\label{sec:PID_background}` (Section II-B, lines 386–401): Blackwell sufficiency and Markov
  chains in $\Delta_P$ ->
  `Papers.arxiv_2305_07013.uniqueInfoMZY_eq_zero_of_isBlackwellSufficient`,
  `Papers.arxiv_2305_07013.uniqueInfoMYZ_eq_zero_of_isBlackwellSufficient`.
* `\label{lemma:poisson_indep:1}` and `\label{appx:proof of lemma 1}` (Section III-B, lines
  475–480; Appendix A-A, lines 895–909; equation `\label{eq:poisson:lemma2:finaleq4}`, line 1072):
  `Papers.arxiv_2305_07013.markovChainCoupling`,
  `Papers.arxiv_2305_07013.marginalMY_markovChainCoupling`,
  `Papers.arxiv_2305_07013.marginalMZ_markovChainCoupling_compProd`,
  `Papers.arxiv_2305_07013.markovChainCoupling_mem_deltaP`,
  `Papers.arxiv_2305_07013.condSliceMZ_markovChainCoupling`,
  `Papers.arxiv_2305_07013.IsMarkovChainMYZ`,
  `Papers.arxiv_2305_07013.condMutualInfoMZ_eq_zero_of_isMarkovChainMYZ`,
  `Papers.arxiv_2305_07013.condMutualInfoMZReal_eq_zero_of_isMarkovChainMYZ`,
  `Papers.arxiv_2305_07013.uniqueInfoMZY_eq_zero_of_markovChain_in_deltaP`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_07013

section MarkovChainCouplingAndLemma1

variable {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The **3-stage Markov chain coupling** $M \to Y \to Z$ on $M \times Y \times Z$ built from an
$(M, Y)$-joint measure $P_{M, Y}$ and a transition kernel
$\kappa_{Z \mid Y} : \mathrm{Kernel}\, Y\, Z$ depending only on $Y$. -/
noncomputable def markovChainCoupling (PMY : Measure (M × Y)) (κZY : Kernel Y Z) :
    Measure (M × Y × Z) :=
  (PMY.compProd (κZY.comap Prod.snd measurable_snd)).map (fun w ↦ (w.1.1, w.1.2, w.2))

/-- Definitional unfolding of `markovChainCoupling`. -/
theorem markovChainCoupling_def (PMY : Measure (M × Y)) (κZY : Kernel Y Z) :
    markovChainCoupling PMY κZY =
      (PMY.compProd (κZY.comap Prod.snd measurable_snd)).map (fun w ↦ (w.1.1, w.1.2, w.2)) := by
  rfl

/-- The Markov chain coupling of a finite measure $P_{M, Y}$ with a Markov transition kernel
$\kappa_{Z \mid Y}$ is a finite measure. -/
instance isFiniteMeasure_markovChainCoupling (PMY : Measure (M × Y)) (κZY : Kernel Y Z)
    [IsFiniteMeasure PMY] [IsMarkovKernel κZY] :
    IsFiniteMeasure (markovChainCoupling PMY κZY) := by
  rw [markovChainCoupling_def]
  infer_instance

/-- The Markov chain coupling of a probability measure $P_{M, Y}$ with a Markov transition kernel
$\kappa_{Z \mid Y}$ is a probability measure. -/
instance isProbabilityMeasure_markovChainCoupling (PMY : Measure (M × Y)) (κZY : Kernel Y Z)
    [IsProbabilityMeasure PMY] [IsMarkovKernel κZY] :
    IsProbabilityMeasure (markovChainCoupling PMY κZY) := by
  rw [markovChainCoupling_def]
  infer_instance

/-- The $(M, Y)$-marginal of the Markov chain coupling `markovChainCoupling PMY κZY` recovers
`PMY`. -/
@[simp]
theorem marginalMY_markovChainCoupling (PMY : Measure (M × Y)) (κZY : Kernel Y Z)
    [SFinite PMY] [IsMarkovKernel κZY] :
    marginalMY (markovChainCoupling PMY κZY) = PMY := by
  rw [marginalMY_def, markovChainCoupling_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd PMY (κZY.comap Prod.snd measurable_snd)

/-- When $P_{M, Y} = \mu_M \otimes_k \kappa_Y$, the $(M, Z)$-marginal of the 3-stage Markov chain
coupling `markovChainCoupling (μM.compProd κY) κZY` equals the composition product
$\mu_M \otimes_k (\kappa_{Z \mid Y} \circ_k \kappa_Y)$. -/
theorem marginalMZ_markovChainCoupling_compProd (μM : Measure M) (κY : Kernel M Y)
    (κZY : Kernel Y Z) [SFinite μM] [IsSFiniteKernel κY] [IsSFiniteKernel κZY] :
    marginalMZ (markovChainCoupling (μM.compProd κY) κZY) = μM.compProd (κZY ∘ₖ κY) := by
  ext s hs
  rw [marginalMZ_def, markovChainCoupling_def,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hs.preimage (by fun_prop))),
    Measure.compProd_apply hs]
  refine lintegral_congr fun m ↦ ?_
  rw [Kernel.comp_apply' _ _ _ (hs.preimage (by fun_prop))]
  rfl

/-- If the $(M, Y)$ and $(M, Z)$ marginals of a probability measure $P$ are given by composition
products $\mu_M \otimes_k \kappa_Y$ and $\mu_M \otimes_k \kappa_Z$, and $\kappa_{Z \mid Y}$ is a
Markov kernel satisfying $(\kappa_{Z \mid Y} \circ_k \kappa_Y)(m) = \kappa_Z(m)$ for
$\mu_M$-almost every $m$, then `markovChainCoupling (marginalMY P) κZY` belongs to $\Delta_P$. -/
theorem markovChainCoupling_mem_deltaP {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    {μM : Measure M} {κY : Kernel M Y} {κZ : Kernel M Z} {κZY : Kernel Y Z}
    [SFinite μM] [IsSFiniteKernel κY] [IsSFiniteKernel κZ] [IsMarkovKernel κZY]
    (hMY : marginalMY P = μM.compProd κY) (hMZ : marginalMZ P = μM.compProd κZ)
    (hcomp : ∀ᵐ m ∂μM, (κZY ∘ₖ κY) m = κZ m) :
    markovChainCoupling (marginalMY P) κZY ∈ deltaP P := by
  rw [mem_deltaP_iff]
  refine ⟨inferInstance, marginalMY_markovChainCoupling (marginalMY P) κZY, ?_⟩
  rw [hMY, marginalMZ_markovChainCoupling_compProd, hMZ, Measure.compProd_congr hcomp]

/-- Exact kernel-equality specialization of `markovChainCoupling_mem_deltaP`: if
$\kappa_{Z \mid Y} \circ_k \kappa_Y = \kappa_Z$, then
`markovChainCoupling (marginalMY P) κZY ∈ deltaP P`. -/
theorem markovChainCoupling_mem_deltaP_of_comp_eq {P : Measure (M × Y × Z)}
    [IsProbabilityMeasure P] {μM : Measure M} {κY : Kernel M Y} {κZ : Kernel M Z}
    {κZY : Kernel Y Z} [SFinite μM] [IsSFiniteKernel κY] [IsSFiniteKernel κZ]
    [IsMarkovKernel κZY] (hMY : marginalMY P = μM.compProd κY)
    (hMZ : marginalMZ P = μM.compProd κZ) (hcomp : κZY ∘ₖ κY = κZ) :
    markovChainCoupling (marginalMY P) κZY ∈ deltaP P :=
  markovChainCoupling_mem_deltaP hMY hMZ (Filter.Eventually.of_forall fun m ↦ by rw [hcomp])

/-- A joint distribution $Q$ on $M \times Y \times Z$ forms a **Markov chain** $M \to Y \to Z$ if
it is generated from its $(M, Y)$-marginal by a Markov transition kernel
$\kappa_{Z \mid Y} : \mathrm{Kernel}\, Y\, Z$. -/
def IsMarkovChainMYZ (Q : Measure (M × Y × Z)) : Prop :=
  ∃ κZY : Kernel Y Z, IsMarkovKernel κZY ∧ Q = markovChainCoupling (marginalMY Q) κZY

/-- Definitional unfolding of `IsMarkovChainMYZ`. -/
theorem isMarkovChainMYZ_def (Q : Measure (M × Y × Z)) :
    IsMarkovChainMYZ Q =
      (∃ κZY : Kernel Y Z, IsMarkovKernel κZY ∧ Q = markovChainCoupling (marginalMY Q) κZY) := by
  rfl

@[simp, grind =]
theorem isMarkovChainMYZ_iff {Q : Measure (M × Y × Z)} :
    IsMarkovChainMYZ Q ↔
      ∃ κZY : Kernel Y Z, IsMarkovKernel κZY ∧ Q = markovChainCoupling (marginalMY Q) κZY := by
  rfl

/-- Every coupling `markovChainCoupling PMY κZY` built from an `SFinite` measure `PMY` and a Markov
kernel `κZY` satisfies `IsMarkovChainMYZ`. -/
theorem isMarkovChainMYZ_markovChainCoupling (PMY : Measure (M × Y)) (κZY : Kernel Y Z)
    [SFinite PMY] [IsMarkovKernel κZY] :
    IsMarkovChainMYZ (markovChainCoupling PMY κZY) := by
  rw [isMarkovChainMYZ_iff]
  exact ⟨κZY, inferInstance, by rw [marginalMY_markovChainCoupling]⟩

/-- A joint distribution $Q$ on $M \times Y \times Z$ forms a **reverse Markov chain**
$M \to Z \to Y$ if $Q.\mathrm{map}\, \mathrm{swapYZ}$ forms a Markov chain $M \to Z \to Y$. -/
def IsMarkovChainMZY (Q : Measure (M × Y × Z)) : Prop :=
  IsMarkovChainMYZ (Q.map swapYZ)

/-- Definitional unfolding of `IsMarkovChainMZY`. -/
theorem isMarkovChainMZY_def (Q : Measure (M × Y × Z)) :
    IsMarkovChainMZY Q = IsMarkovChainMYZ (Q.map swapYZ) := by
  rfl

@[simp, grind =]
theorem isMarkovChainMZY_iff {Q : Measure (M × Y × Z)} :
    IsMarkovChainMZY Q ↔
      ∃ κYZ : Kernel Z Y, IsMarkovKernel κYZ ∧
        Q.map swapYZ = markovChainCoupling (marginalMZ Q) κYZ := by
  rw [isMarkovChainMZY_def, isMarkovChainMYZ_iff, marginalMY_map_swapYZ]

private lemma restrict_compProd_comap_snd_eq_prod [MeasurableSingletonClass Y]
    (PMY : Measure (M × Y)) (κZY : Kernel Y Z) [IsFiniteMeasure PMY] [IsMarkovKernel κZY]
    (y : Y) :
    (PMY.compProd (κZY.comap Prod.snd measurable_snd)).restrict
        ({u : M × Y | u.2 = y} ×ˢ Set.univ) =
      (PMY.restrict {u : M × Y | u.2 = y}).prod (κZY y) := by
  have hA : MeasurableSet {u : M × Y | u.2 = y} := measurable_snd (measurableSet_singleton y)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.restrict_apply (hs.prod ht),
    Set.prod_inter_prod, Set.inter_univ,
    Measure.compProd_apply_prod (hs.inter hA) ht]
  refine (setLIntegral_congr_fun (g := fun _ ↦ κZY y t) (hs.inter hA) fun u hu ↦ ?_).trans ?_
  · simp [Kernel.comap_apply, hu.2.out]
  · rw [setLIntegral_const, ← Measure.restrict_apply hs, mul_comm]

/-- For a measurable singleton space $Y$, conditioning the 3-stage Markov chain coupling
`markovChainCoupling PMY κZY` on $\{Y = y\}$ yields the independent product measure of the
conditioned $M$-marginal and the transition distribution $\kappa_{Z \mid Y}(y)$. -/
theorem condSliceMZ_markovChainCoupling [MeasurableSingletonClass Y]
    (PMY : Measure (M × Y)) (κZY : Kernel Y Z) [IsFiniteMeasure PMY] [IsMarkovKernel κZY]
    (y : Y) :
    condSliceMZ (markovChainCoupling PMY κZY) y =
      ((ProbabilityTheory.cond PMY {u | u.2 = y}).map Prod.fst).prod (κZY y) := by
  let A : Set (M × Y) := {u | u.2 = y}
  let S : Set (M × Y × Z) := {w | w.2.1 = y}
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton y)
  have hS : MeasurableSet S := (measurable_fst.comp measurable_snd) (measurableSet_singleton y)
  let e : (M × Y) × Z → M × Y × Z := fun w ↦ (w.1.1, w.1.2, w.2)
  have he : Measurable e := by fun_prop
  have hpre : e ⁻¹' S = A ×ˢ Set.univ := by
    ext ⟨⟨m, y'⟩, z⟩
    simp [e, S, A]
  have hQS : (markovChainCoupling PMY κZY) S = PMY A := by
    rw [markovChainCoupling_def, Measure.map_apply he hS, hpre,
      Measure.compProd_apply_prod hA MeasurableSet.univ]
    simp
  rw [condSliceMZ_def, ProbabilityTheory.cond, ProbabilityTheory.cond, hQS,
    markovChainCoupling_def, Measure.restrict_map he hS, hpre,
    restrict_compProd_comap_snd_eq_prod PMY κZY y,
    Measure.map_smul, Measure.map_map (by fun_prop) he]
  · have hmap_prod :
        ((PMY.restrict A).prod (κZY y)).map ((fun w : M × Y × Z ↦ (w.1, w.2.2)) ∘ e) =
          ((PMY.restrict A).map Prod.fst).prod (κZY y) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
      have hpre_rect :
          ((fun w : M × Y × Z ↦ (w.1, w.2.2)) ∘ e) ⁻¹' (s ×ˢ t) = (Prod.fst ⁻¹' s) ×ˢ t := by
        ext ⟨⟨m, y'⟩, z⟩
        simp [e]
      rw [hpre_rect, Measure.prod_prod, Measure.map_apply measurable_fst hs]
    change (PMY A)⁻¹ •
        Measure.map ((fun w : M × Y × Z ↦ (w.1, w.2.2)) ∘ e) ((PMY.restrict A).prod (κZY y)) =
      (Measure.map Prod.fst ((PMY A)⁻¹ • PMY.restrict A)).prod (κZY y)
    rw [hmap_prod, Measure.map_smul, Measure.prod_smul_left]
    fun_prop
  · fun_prop

/-- The conditional slice of `markovChainCoupling PMY κZY` at any fiber $y \in Y$ has zero mutual
information between $M$ and $Z$. -/
@[simp]
theorem mutualInfo_condSliceMZ_markovChainCoupling [MeasurableSingletonClass Y]
    (PMY : Measure (M × Y)) (κZY : Kernel Y Z) [IsFiniteMeasure PMY] [IsMarkovKernel κZY]
    (y : Y) :
    InformationTheory.mutualInfo (condSliceMZ (markovChainCoupling PMY κZY) y) = 0 := by
  rw [condSliceMZ_markovChainCoupling]
  by_cases h0 : PMY {u | u.2 = y} = 0
  · have hcond0 : ProbabilityTheory.cond PMY {u | u.2 = y} = 0 :=
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0
    simp [hcond0]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond PMY {u | u.2 = y}) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    have : IsProbabilityMeasure
        ((ProbabilityTheory.cond PMY {u | u.2 = y}).map Prod.fst) :=
      ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    exact InformationTheory.mutualInfo_prod _ _

/-- **Conditional independence vanishing of $I_Q(M; Z \mid Y)$ in `ℝ≥0∞`**: for any finite measure
$Q$ on $M \times Y \times Z$ forming a Markov chain $M \to Y \to Z$, the conditional mutual
information $I_Q(M; Z \mid Y)$ vanishes. -/
theorem condMutualInfoMZ_eq_zero_of_isMarkovChainMYZ [MeasurableSingletonClass Y]
    {Q : Measure (M × Y × Z)} [IsFiniteMeasure Q] (hQ : IsMarkovChainMYZ Q) :
    condMutualInfoMZ Q = 0 := by
  rcases isMarkovChainMYZ_iff.mp hQ with ⟨κZY, hκ, hQ_eq⟩
  rw [condMutualInfoMZ_def]
  have hzero : ∀ y : Y, InformationTheory.mutualInfo (condSliceMZ Q y) = 0 := by
    intro y
    rw [hQ_eq]
    exact mutualInfo_condSliceMZ_markovChainCoupling (marginalMY Q) κZY y
  simp [hzero]

/-- **Conditional independence vanishing of $I_Q(M; Z \mid Y)$ in `ℝ`**: for any finite measure
$Q$ on $M \times Y \times Z$ forming a Markov chain $M \to Y \to Z$, the real-valued conditional
mutual information $I_Q(M; Z \mid Y)$ vanishes. -/
theorem condMutualInfoMZReal_eq_zero_of_isMarkovChainMYZ [MeasurableSingletonClass Y]
    {Q : Measure (M × Y × Z)} [IsFiniteMeasure Q] (hQ : IsMarkovChainMYZ Q) :
    condMutualInfoMZReal Q = 0 := by
  rw [condMutualInfoMZReal_def, condMutualInfoMZ_eq_zero_of_isMarkovChainMYZ hQ,
    ENNReal.toReal_zero]

/-- **Markov chain optimality and vanishing unique information**:
if $\Delta_P$ contains a Markov chain $Q^*$ of the form $M \to Y \to Z$, then $Q^*$ minimizes
$I_Q(M; Z \mid Y)$ over all $Q \in \Delta_P$, and
$UI_{\mathrm{ext}}(M; Z \setminus Y) = 0$ and $UI(M; Z \setminus Y) = I_{Q^*}(M; Z \mid Y) = 0$. -/
theorem uniqueInfoMZY_eq_zero_of_markovChain_in_deltaP [MeasurableSingletonClass Y]
    {P Q : Measure (M × Y × Z)} (hQ_mem : Q ∈ deltaP P) (hQ_mc : IsMarkovChainMYZ Q) :
    (∀ Q' ∈ deltaP P, condMutualInfoMZ Q ≤ condMutualInfoMZ Q') ∧
      (∀ Q' ∈ deltaP P, condMutualInfoMZReal Q ≤ condMutualInfoMZReal Q') ∧
      eUniqueInfoMZY P = 0 ∧ uniqueInfoMZY P = 0 ∧ condMutualInfoMZReal Q = 0 := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_deltaP hQ_mem
  have hQ_zero : condMutualInfoMZ Q = 0 := condMutualInfoMZ_eq_zero_of_isMarkovChainMYZ hQ_mc
  have hQ_rzero : condMutualInfoMZReal Q = 0 :=
    condMutualInfoMZReal_eq_zero_of_isMarkovChainMYZ hQ_mc
  have he_zero : eUniqueInfoMZY P = 0 :=
    le_antisymm (hQ_zero ▸ eUniqueInfoMZY_le_of_mem_deltaP hQ_mem) bot_le
  refine ⟨fun Q' _ ↦ by rw [hQ_zero]; exact bot_le,
    fun Q' _ ↦ by rw [hQ_rzero]; exact condMutualInfoMZReal_nonneg Q',
    he_zero, ?_, hQ_rzero⟩
  rw [uniqueInfoMZY_def, he_zero, ENNReal.toReal_zero]

/-- **Reverse Markov chain optimality**: if $\Delta_P$ contains a Markov chain $Q^*$ of the form
$M \to Z \to Y$, then $UI_{\mathrm{ext}}(M; Y \setminus Z) = 0$ and
$UI(M; Y \setminus Z) = I_{Q^*}(M; Y \mid Z) = 0$. -/
theorem uniqueInfoMYZ_eq_zero_of_markovChain_in_deltaP [MeasurableSingletonClass Z]
    {P Q : Measure (M × Y × Z)} (hQ_mem : Q ∈ deltaP P) (hQ_mc : IsMarkovChainMZY Q) :
    (∀ Q' ∈ deltaP P, condMutualInfoMY Q ≤ condMutualInfoMY Q') ∧
      (∀ Q' ∈ deltaP P, condMutualInfoMYReal Q ≤ condMutualInfoMYReal Q') ∧
      eUniqueInfoMYZ P = 0 ∧ uniqueInfoMYZ P = 0 ∧ condMutualInfoMYReal Q = 0 := by
  have hmem' : Q.map swapYZ ∈ deltaP (P.map swapYZ) := map_swapYZ_mem_deltaP_iff.mpr hQ_mem
  obtain ⟨hmin1, hmin2, he0, hu0, hq0⟩ :=
    uniqueInfoMZY_eq_zero_of_markovChain_in_deltaP hmem' (isMarkovChainMZY_def Q ▸ hQ_mc)
  simp only [condMutualInfoMZ_map_swapYZ, condMutualInfoMZReal_map_swapYZ,
    eUniqueInfoMZY_map_swapYZ, uniqueInfoMZY_map_swapYZ] at hmin1 hmin2 he0 hu0 hq0
  refine ⟨fun Q' hQ' ↦ ?_, fun Q' hQ' ↦ ?_, he0, hu0, hq0⟩
  · simpa using hmin1 (Q'.map swapYZ) (map_swapYZ_mem_deltaP_iff.mpr hQ')
  · simpa using hmin2 (Q'.map swapYZ) (map_swapYZ_mem_deltaP_iff.mpr hQ')

/-- **Blackwell sufficiency implies vanishing BROJA unique information**: if the $(M, Y)$ and
$(M, Z)$ marginals of a probability measure $P$ are generated by Markov channels $\kappa_Y$ and
$\kappa_Z$ from a prior $\mu_M$, and $\kappa_Y$ is Blackwell sufficient for $\kappa_Z$
(`ProbabilityTheory.IsBlackwellSufficient κY κZ`), then $\Delta_P$ contains a Markov chain
$M \to Y \to Z$ and $UI(M; Z \setminus Y) = 0$. -/
theorem uniqueInfoMZY_eq_zero_of_isBlackwellSufficient [MeasurableSingletonClass Y]
    {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    {μM : Measure M} {κY : Kernel M Y} {κZ : Kernel M Z}
    [SFinite μM] [IsSFiniteKernel κY] [IsSFiniteKernel κZ]
    (hMY : marginalMY P = μM.compProd κY) (hMZ : marginalMZ P = μM.compProd κZ)
    (hBS : ProbabilityTheory.IsBlackwellSufficient κY κZ) :
    ∃ Q ∈ deltaP P, IsMarkovChainMYZ Q ∧ eUniqueInfoMZY P = 0 ∧ uniqueInfoMZY P = 0 := by
  rw [ProbabilityTheory.isBlackwellSufficient_def] at hBS
  rcases hBS with ⟨κZY, hκZY, hcomp⟩
  let Q := markovChainCoupling (marginalMY P) κZY
  have hQ_mem : Q ∈ deltaP P :=
    markovChainCoupling_mem_deltaP_of_comp_eq hMY hMZ hcomp.symm
  have hQ_mc : IsMarkovChainMYZ Q :=
    isMarkovChainMYZ_markovChainCoupling (marginalMY P) κZY
  obtain ⟨_, _, he0, hu0, _⟩ := uniqueInfoMZY_eq_zero_of_markovChain_in_deltaP hQ_mem hQ_mc
  exact ⟨Q, hQ_mem, hQ_mc, he0, hu0⟩

/-- **Reverse Blackwell sufficiency implies vanishing complementary BROJA unique information**: if
$\kappa_Z$ is Blackwell sufficient for $\kappa_Y$, then $\Delta_P$ contains a reverse Markov chain
$M \to Z \to Y$ and $UI(M; Y \setminus Z) = 0$. -/
theorem uniqueInfoMYZ_eq_zero_of_isBlackwellSufficient [MeasurableSingletonClass Z]
    {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    {μM : Measure M} {κY : Kernel M Y} {κZ : Kernel M Z}
    [SFinite μM] [IsSFiniteKernel κY] [IsSFiniteKernel κZ]
    (hMY : marginalMY P = μM.compProd κY) (hMZ : marginalMZ P = μM.compProd κZ)
    (hBS : ProbabilityTheory.IsBlackwellSufficient κZ κY) :
    ∃ Q ∈ deltaP P, IsMarkovChainMZY Q ∧ eUniqueInfoMYZ P = 0 ∧ uniqueInfoMYZ P = 0 := by
  have : IsProbabilityMeasure (P.map swapYZ) :=
    ⟨by rw [Measure.map_apply measurable_swapYZ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  obtain ⟨Q', hQ'_mem, hQ'_mc, he0, hu0⟩ :=
    uniqueInfoMZY_eq_zero_of_isBlackwellSufficient (P := P.map swapYZ) (μM := μM)
      (κY := κZ) (κZ := κY) (by simp [hMZ]) (by simp [hMY]) hBS
  let Q := Q'.map swapYZ
  have hQ'_eq : Q.map swapYZ = Q' := by
    simp [Q, Measure.map_map measurable_swapYZ measurable_swapYZ, Function.comp_def]
  have hQ_mem : Q ∈ deltaP P := by
    have hP_eq : (P.map swapYZ).map swapYZ = P := by
      simp [Measure.map_map measurable_swapYZ measurable_swapYZ, Function.comp_def]
    have := map_swapYZ_mem_deltaP_iff.mpr hQ'_mem
    rwa [hP_eq] at this
  have hQ_mc : IsMarkovChainMZY Q := by
    rw [isMarkovChainMZY_def, hQ'_eq]
    exact hQ'_mc
  simp only [eUniqueInfoMZY_map_swapYZ, uniqueInfoMZY_map_swapYZ] at he0 hu0
  exact ⟨Q, hQ_mem, hQ_mc, he0, hu0⟩

end MarkovChainCouplingAndLemma1

end Papers.arxiv_2305_07013
