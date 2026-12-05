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
public import Papers.arxiv_2305_13116.Defs

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.MetricSpace.Basic

/-!
# Converse for Rate-Distortion-Perception with Side Information

This module formalizes the converse inclusion $\mathcal{A}_{D,\infty,\mathrm{perf}} \subseteq
\overline{\mathcal{S}}_{D,\infty}$ (and hence $\overline{\mathcal{A}}_{D,\infty,\mathrm{perf}}
\subseteq \overline{\mathcal{S}}_{D,\infty}$) for `arXiv:2305.13116v1` using standard Lean axioms.

Given an $(n, R, \infty)$ D-code with $n \ge 1$ inducing joint distribution $P$ with perfect
realism $P_{Y^n} = p_X^{\otimes n}$, we introduce an independent uniform time-sharing index
$T \sim \mathrm{Unif}(\mathrm{Fin}\,n)$ and define the auxiliary random variable
$V = (M, J, X_{>T}, Z_{<T}, T)$ in the Polish alphabet
$\mathrm{Fin}(\lfloor 2^{nR} \rfloor) \times \mathcal{J} \times \mathcal{X}^n \times
\mathcal{Z}^n \times \mathrm{Fin}\,n$. We establish the single-letter marginals, both Markov
chains $Z_T - X_T - V$ and $X_T - (Z_T, V) - Y_T$, finiteness $I_p(Z_T; V) < \infty$, the
distortion identity $\mathbb{E}_p[d(X_T, Y_T)] = \mathbb{E}_P[d(X^n, Y^n)]$, and the rate bound
$I_p(X_T; V \mid Z_T) \le R \log 2$.

## Main declarations

* `mem_singleLetterRegionDInf_of_dCodeInf`: any $(n, R, \infty)$ D-code ($n \ge 1$) with perfect
  realism and expected distortion $\le \Delta$ yields $(R, \Delta) \in \mathcal{S}_{D,\infty}$.
* `achievableSetDInfPerfect_subset_closure_singleLetterRegionDInf`:
  $\mathcal{A}_{D,\infty,\mathrm{perf}} \subseteq \overline{\mathcal{S}}_{D,\infty}$.
* `closure_achievableSetDInfPerfect_subset_closure_singleLetterRegionDInf`:
  $\overline{\mathcal{A}}_{D,\infty,\mathrm{perf}} \subseteq \overline{\mathcal{S}}_{D,\infty}$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u

section PiAndEquivHelpers

private def finMask {α : Type*} {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (a₀ : α) (w : Fin n → α) (i : Fin n) : α :=
  if p i then w i else a₀

@[fun_prop]
private lemma measurable_finMask {α : Type*} [MeasurableSpace α] {n : ℕ}
    (p : Fin n → Prop) [DecidablePred p] (a₀ : α) : Measurable (finMask p a₀) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [finMask]; split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

private lemma finMask_finMask {α : Type*} {n : ℕ} (p q : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] (a₀ : α) (w : Fin n → α) (hpq : ∀ i, p i → q i) :
    finMask p a₀ (finMask q a₀ w) = finMask p a₀ w := by
  funext i; dsimp [finMask]; split_ifs with h1 h2
  · rfl
  · exact absurd (hpq i h1) h2
  · rfl

private def finPatch {α : Type*} {n : ℕ} (t : Fin n) (aw : α × (Fin n → α)) (i : Fin n) : α :=
  if i = t then aw.1 else aw.2 i

@[fun_prop]
private lemma measurable_finPatch {α : Type*} [MeasurableSpace α] {n : ℕ} (t : Fin n) :
    Measurable (finPatch (α := α) t) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [finPatch]; split_ifs
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

private lemma finPatch_finMask_ne {α : Type*} {n : ℕ} (t : Fin n) (a₀ : α) (w : Fin n → α) :
    finPatch t (w t, finMask (· ≠ t) a₀ w) = w := by
  funext i; dsimp [finPatch, finMask]; split_ifs with h <;> simp [h]

private def finSplit {α : Type*} {n : ℕ} (t : Fin n)
    (q : (Fin n → α) × α × (Fin n → α)) (i : Fin n) : α :=
  if i < t then q.1 i else if i = t then q.2.1 else q.2.2 i

@[fun_prop]
private lemma measurable_finSplit {α : Type*} [MeasurableSpace α] {n : ℕ} (t : Fin n) :
    Measurable (finSplit (α := α) t) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [finSplit]; split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact measurable_snd.fst
  · exact (measurable_pi_apply i).comp measurable_snd.snd

private lemma finSplit_finMask {α : Type*} {n : ℕ} (t : Fin n) (a₀ : α) (w : Fin n → α) :
    finSplit t (finMask (· < t) a₀ w, w t, finMask (t < ·) a₀ w) = w := by
  funext i; rcases lt_trichotomy i t with h | rfl | h
  · simp [finSplit, finMask, h]
  · simp [finSplit]
  · simp [finSplit, finMask, h, h.ne', h.not_gt]

private lemma finSplit_finMask_le {α : Type*} {n : ℕ} (t : Fin n) (a₀ : α) (w : Fin n → α) :
    finSplit t (finMask (· < t) a₀ w, w t, fun _ ↦ a₀) = finMask (· ≤ t) a₀ w := by
  funext i; rcases lt_trichotomy i t with h | rfl | h
  · simp [finSplit, finMask, h, h.le]
  · simp [finSplit, finMask]
  · simp [finSplit, finMask, h.ne', h.not_gt, h.not_ge]

private def extendFinset {α : Type*} {n : ℕ} (S : Finset (Fin n)) (a₀ : α)
    (w : S → α) (i : Fin n) : α :=
  if hi : i ∈ S then w ⟨i, hi⟩ else a₀

private lemma measurable_extendFinset {α : Type*} [MeasurableSpace α] {n : ℕ}
    (S : Finset (Fin n)) (a₀ : α) : Measurable (extendFinset S a₀) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [extendFinset]; split_ifs with hi
  · exact measurable_pi_apply (⟨i, hi⟩ : S)
  · exact measurable_const

end PiAndEquivHelpers

section TimeSharingAndInfoHelpers

private lemma measurable_eval_snd {Ω₀ δ : Type*} {n : ℕ}
    [MeasurableSpace Ω₀] [MeasurableSpace δ] {f : Fin n → Ω₀ → δ} (hf : ∀ t, Measurable (f t)) :
    Measurable fun q : Ω₀ × Fin n ↦ f q.2 q.1 := by
  intro s hs
  have heq : (fun q : Ω₀ × Fin n ↦ f q.2 q.1) ⁻¹' s = ⋃ t : Fin n, (f t ⁻¹' s) ×ˢ {t} := by
    ext ⟨ω, i⟩; simp
  rw [heq]; exact MeasurableSet.iUnion fun t ↦ (hf t hs).prod (measurableSet_singleton t)

private lemma mutualInfoRV_right_congr {Ω α β β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β']
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Y' : Ω → β'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P)
    {φ : β → β'} {ψ : β' → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h1 : ∀ ω, Y' ω = φ (Y ω)) (h2 : ∀ ω, Y ω = ψ (Y' ω)) :
    mutualInfoRV X Y' P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · rw [show X = id ∘ X from rfl, show Y' = φ ∘ Y from funext h1]
    exact mutualInfoRV_comp_le hX hY measurable_id hφ
  · rw [show X = id ∘ X from rfl, show Y = ψ ∘ Y' from funext h2]
    exact mutualInfoRV_comp_le hX hY' measurable_id hψ

private lemma condMutualInfoRV_right_congr {Ω α β β' γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Y' : Ω → β'} {U : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P)
    (hU : AEMeasurable U P) {φ : β → β'} {ψ : β' → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h1 : ∀ ω, Y' ω = φ (Y ω)) (h2 : ∀ ω, Y ω = ψ (Y' ω)) :
    condMutualInfoRV X Y' U P = condMutualInfoRV X Y U P := by
  refine le_antisymm ?_ ?_
  · rw [show X = id ∘ X from rfl, show Y' = φ ∘ Y from funext h1]
    exact condMutualInfoRV_comp_le hX hY hU measurable_id hφ
  · rw [show X = id ∘ X from rfl, show Y = ψ ∘ Y' from funext h2]
    exact condMutualInfoRV_comp_le hX hY' hU measurable_id hψ

private lemma condMutualInfoRV_map {Ω Ω' α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {φ : Ω → Ω'} (hφ : Measurable φ)
    {X : Ω' → α} {Y : Ω' → β} {U : Ω' → γ}
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) :
    condMutualInfoRV X Y U (μ.map φ) = condMutualInfoRV (X ∘ φ) (Y ∘ φ) (U ∘ φ) μ := by
  have hmap : (μ.map φ).map (fun ω' ↦ (U ω', (X ω', Y ω'))) =
      μ.map (fun ω ↦ ((U ∘ φ) ω, ((X ∘ φ) ω, (Y ∘ φ) ω))) := by
    rw [Measure.map_map (hU.prodMk (hX.prodMk hY)) hφ]; rfl
  have hcongr : ∀ (ρ₁ ρ₂ : Measure (γ × α × β)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      ρ₁ = ρ₂ → ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst =
        ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
    intro ρ₁ ρ₂ _ _ h; subst h; rfl
  rw [condMutualInfoRV_def, condMutualInfoRV_def]; exact hcongr _ _ hmap

private lemma condMutualInfoRV_cond_congr {Ω α β γ γ' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace γ'] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {U' : Ω → γ'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : Measurable U) (hU' : Measurable U')
    {φ : γ → γ'} {ψ : γ' → γ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h1 : ∀ ω, U' ω = φ (U ω)) (h2 : ∀ ω, U ω = ψ (U' ω)) :
    condMutualInfoRV X Y U' P = condMutualInfoRV X Y U P := by
  let κ : Kernel γ (α × β) := condDistrib (fun ω ↦ (X ω, Y ω)) U P
  let κ' : Kernel γ' (α × β) := κ.comap ψ hψ
  have hcomp : P.map (fun ω ↦ (U' ω, (X ω, Y ω))) = (P.map U') ⊗ₘ κ' := by
    have hmapU : P.map U' = (P.map U).map φ := by
      rw [Measure.map_map hφ hU]; exact Measure.map_congr (ae_of_all _ h1)
    have hmapProd : P.map (fun ω ↦ (U' ω, (X ω, Y ω))) =
        (P.map (fun ω ↦ (U ω, (X ω, Y ω)))).map (Prod.map φ id) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (hφ.prodMap measurable_id).aemeasurable (hU.aemeasurable.prodMk (hX.prodMk hY))]
      exact Measure.map_congr (ae_of_all _ fun ω ↦ Prod.ext (h1 ω) rfl)
    rw [hmapProd, ← compProd_map_condDistrib hU.aemeasurable (hX.prodMk hY)]
    ext s hs
    rw [Measure.map_apply (hφ.prodMap measurable_id) hs,
      Measure.compProd_apply ((hφ.prodMap measurable_id) hs), Measure.compProd_apply hs]
    have hmeasL : Measurable fun u : γ ↦ κ u {xy | (φ u, xy) ∈ s} :=
      (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hs)).comp
        (measurable_id.prodMk hφ)
    have hmeasR : Measurable fun u' : γ' ↦ κ' u' {xy | (u', xy) ∈ s} :=
      Kernel.measurable_kernel_prodMk_left hs
    change ∫⁻ u, (fun u₀ ↦ κ u₀ {xy | (φ u₀, xy) ∈ s}) u ∂(P.map U) =
      ∫⁻ u', (fun v' ↦ κ' v' {xy | (v', xy) ∈ s}) u' ∂(P.map U')
    rw [lintegral_map hmeasL hU, hmapU, Measure.map_map hφ hU, lintegral_map hmeasR (hφ.comp hU)]
    exact lintegral_congr fun ω ↦ by rw [Kernel.comap_apply, Function.comp_apply, ← h1 ω, ← h2 ω]
  have hae : condDistrib (fun ω ↦ (X ω, Y ω)) U' P =ᵐ[P.map U'] κ' :=
    condDistrib_ae_eq_of_measure_eq_compProd hU'.aemeasurable (hX.prodMk hY) hcomp
  have hmeas_mi : Measurable fun u : γ ↦ mutualInfo (κ u) := by
    rw [show (fun u : γ ↦ mutualInfo (κ u)) = sampleCondMutualInfo X Y U P from
      funext fun u ↦ (sampleCondMutualInfo_def X Y U P u).symm]
    exact measurable_sampleCondMutualInfo
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU'.aemeasurable,
    condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU.aemeasurable,
    lintegral_congr_ae (hae.mono fun u' hu' ↦ by rw [sampleCondMutualInfo_def, hu'])]
  have hmeas_mi_ψ : Measurable fun u' : γ' ↦ mutualInfo (κ (ψ u')) := hmeas_mi.comp hψ
  change ∫⁻ u', (fun v' ↦ mutualInfo (κ (ψ v'))) u' ∂(P.map U') =
    ∫⁻ u, sampleCondMutualInfo X Y U P u ∂(P.map U)
  rw [lintegral_map hmeas_mi_ψ hU', lintegral_map measurable_sampleCondMutualInfo hU]
  exact lintegral_congr fun ω ↦ by rw [sampleCondMutualInfo_def, ← h2 ω]

private lemma lintegral_prod_uniformFin {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {n : ℕ}
    {f : Ω₀ × Fin n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(P.prod (uniformFinMeasure n)) =
      (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, ∫⁻ ω, f (ω, t) ∂P := by
  rw [lintegral_prod_symm _ hf.aemeasurable, lintegral_fintype]
  simp_rw [uniformFinMeasure_singleton, mul_comm _ ((n : ℝ≥0∞)⁻¹), ← Finset.mul_sum]

private lemma map_prod_uniformFin {Ω₀ α : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {n : ℕ}
    {f : Ω₀ × Fin n → α} (hf : Measurable f) {s : Set α} (hs : MeasurableSet s) :
    ((P.prod (uniformFinMeasure n)).map f) s =
      (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, P.map (fun ω ↦ f (ω, t)) s := by
  have hf_t : ∀ t : Fin n, Measurable fun ω ↦ f (ω, t) :=
    fun t ↦ hf.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hf hs, ← lintegral_indicator_one (hs.preimage hf)]
  change ∫⁻ q, s.indicator (1 : α → ℝ≥0∞) (f q) ∂(P.prod (uniformFinMeasure n)) = _
  rw [lintegral_prod_uniformFin P (f := fun q ↦ s.indicator 1 (f q))
    ((measurable_const.indicator hs).comp hf)]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.map_apply (hf_t t) hs, ← lintegral_indicator_one (hs.preimage (hf_t t))]; rfl

private lemma condMutualInfoRV_timeSharing {Ω₀ α' β' γ' : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    (P : Measure Ω₀) [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin n → Ω₀ → α'} {G : Fin n → Ω₀ → β'} {C : Fin n → Ω₀ → γ'}
    (hF : ∀ t, Measurable (F t)) (hG : ∀ t, Measurable (G t)) (hC : ∀ t, Measurable (C t)) :
    condMutualInfoRV (fun q : Ω₀ × Fin n ↦ F q.2 q.1)
        (fun q : Ω₀ × Fin n ↦ G q.2 q.1) (fun q : Ω₀ × Fin n ↦ (C q.2 q.1, q.2))
        (P.prod (uniformFinMeasure n)) =
      (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, condMutualInfoRV (F t) (G t) (C t) P := by
  let Q := P.prod (uniformFinMeasure n)
  let F' : Ω₀ × Fin n → α' := fun q ↦ F q.2 q.1
  let G' : Ω₀ × Fin n → β' := fun q ↦ G q.2 q.1
  let C' : Ω₀ × Fin n → γ' × Fin n := fun q ↦ (C q.2 q.1, q.2)
  have hF' : Measurable F' := measurable_eval_snd hF
  have hG' : Measurable G' := measurable_eval_snd hG
  have hC' : Measurable C' := (measurable_eval_snd hC).prodMk measurable_snd
  let κ : Kernel (γ' × Fin n) (α' × β') :=
    { toFun := fun ⟨z, t⟩ ↦ condDistrib (fun ω ↦ (F t ω, G t ω)) (C t) P z
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs u hu ↦ ?_
        have heq : (fun p : γ' × Fin n ↦
              condDistrib (fun ω ↦ (F p.2 ω, G p.2 ω)) (C p.2) P p.1 s) ⁻¹' u =
            ⋃ t : Fin n,
              ((fun z ↦ condDistrib (fun ω ↦ (F t ω, G t ω)) (C t) P z s) ⁻¹' u) ×ˢ {t} := by
          ext ⟨z, t⟩; simp
        rw [heq]; exact MeasurableSet.iUnion fun t ↦
          (Kernel.measurable_coe _ hs hu).prod (measurableSet_singleton t) }
  have hκ : IsMarkovKernel κ := ⟨fun ⟨z, t⟩ ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : Q.map (fun q ↦ (C' q, (F' q, G' q))) = (Q.map C') ⊗ₘ κ := by
    ext s hs
    have hms1 : Measurable fun q : Ω₀ × Fin n ↦
        s.indicator (1 : (γ' × Fin n) × α' × β' → ℝ≥0∞) (C' q, (F' q, G' q)) :=
      (measurable_const.indicator hs).comp (hC'.prodMk (hF'.prodMk hG'))
    rw [Measure.map_apply (hC'.prodMk (hF'.prodMk hG')) hs, Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hC',
      ← lintegral_indicator_one (hs.preimage (hC'.prodMk (hF'.prodMk hG')))]
    change ∫⁻ q, s.indicator 1 (C' q, (F' q, G' q)) ∂(P.prod (uniformFinMeasure n)) =
      ∫⁻ q, κ (C' q) (Prod.mk (C' q) ⁻¹' s) ∂(P.prod (uniformFinMeasure n))
    rw [lintegral_prod_uniformFin P (f := fun q ↦ s.indicator 1 (C' q, (F' q, G' q))) hms1,
      lintegral_prod_uniformFin P (f := fun q ↦ κ (C' q) (Prod.mk (C' q) ⁻¹' s))
        ((Kernel.measurable_kernel_prodMk_left hs).comp hC')]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hset : MeasurableSet {p : γ' × (α' × β') | ((p.1, t), p.2) ∈ s} :=
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hs
    have hdis_s := congrArg (fun m : Measure (γ' × (α' × β')) ↦
      m {p : γ' × (α' × β') | ((p.1, t), p.2) ∈ s})
      (compProd_map_condDistrib (μ := P) (hC t).aemeasurable ((hF t).prodMk (hG t)).aemeasurable)
    rw [Measure.map_apply ((hC t).prodMk ((hF t).prodMk (hG t))) hset, Measure.compProd_apply hset,
      ← lintegral_indicator_one (hset.preimage ((hC t).prodMk ((hF t).prodMk (hG t))))] at hdis_s
    have hR : ∫⁻ ω, κ (C' (ω, t)) (Prod.mk (C' (ω, t)) ⁻¹' s) ∂P =
        ∫⁻ z, condDistrib (fun ω ↦ (F t ω, G t ω)) (C t) P z
          (Prod.mk z ⁻¹' {p | ((p.1, t), p.2) ∈ s}) ∂(P.map (C t)) := by
      rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hset) (hC t)]; rfl
    exact (hR.trans hdis_s).symm
  have hae : condDistrib (fun q ↦ (F' q, G' q)) C' Q =ᵐ[Q.map C'] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hC'.aemeasurable (hF'.prodMk hG').aemeasurable hcomp
  have hmeas_mi : Measurable fun p : γ' × Fin n ↦ mutualInfo (κ p) := by
    intro u hu
    have heq : (fun p : γ' × Fin n ↦ mutualInfo (κ p)) ⁻¹' u =
        ⋃ t : Fin n, (sampleCondMutualInfo (F t) (G t) (C t) P ⁻¹' u) ×ˢ {t} := by
      ext ⟨z, t⟩; simp [κ, sampleCondMutualInfo_def]
    rw [heq]; exact MeasurableSet.iUnion fun t ↦
      (measurable_sampleCondMutualInfo hu).prod (measurableSet_singleton t)
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hF'.aemeasurable hG'.aemeasurable
    hC'.aemeasurable, lintegral_congr_ae (hae.mono fun p hp ↦ by rw [sampleCondMutualInfo_def, hp]),
    lintegral_map hmeas_mi hC']
  have hprod := lintegral_prod_uniformFin P
    (show Measurable fun q ↦ mutualInfo (κ (C' q)) from hmeas_mi.comp hC')
  dsimp only [Q]; rw [hprod]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (hF t).aemeasurable (hG t).aemeasurable
    (hC t).aemeasurable, lintegral_map measurable_sampleCondMutualInfo (hC t)]
  exact lintegral_congr fun ω ↦ by rw [sampleCondMutualInfo_def]; rfl

private lemma condMutualInfoRV_timeSharing_indep {Ω₀ α' β' γ' : Type*}
    [MeasurableSpace Ω₀]
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
    [MeasurableSpace γ'] (P : Measure Ω₀) [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {F : Fin n → Ω₀ → α'} {G : Fin n → Ω₀ → β'} {C : Fin n → Ω₀ → γ'}
    (hF : ∀ t, Measurable (F t)) (hG : ∀ t, Measurable (G t)) (hC : ∀ t, Measurable (C t))
    (hind : (fun q : Ω₀ × Fin n ↦ (F q.2 q.1, C q.2 q.1)) ⟂ᵢ[P.prod (uniformFinMeasure n)]
      Prod.snd) :
    condMutualInfoRV (fun q : Ω₀ × Fin n ↦ F q.2 q.1)
        (fun q : Ω₀ × Fin n ↦ (q.2, G q.2 q.1)) (fun q : Ω₀ × Fin n ↦ C q.2 q.1)
        (P.prod (uniformFinMeasure n)) =
      (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, condMutualInfoRV (F t) (G t) (C t) P := by
  let Q := P.prod (uniformFinMeasure n)
  let F' : Ω₀ × Fin n → α' := fun q ↦ F q.2 q.1
  let G' : Ω₀ × Fin n → β' := fun q ↦ G q.2 q.1
  let C' : Ω₀ × Fin n → γ' := fun q ↦ C q.2 q.1
  have h1 : condMutualInfoRV F' Prod.snd C' Q = 0 := by
    rw [condMutualInfoRV_comm (measurable_eval_snd hF).aemeasurable measurable_snd.aemeasurable
      (measurable_eval_snd hC).aemeasurable]
    exact condMutualInfoRV_eq_zero_of_indepFun measurable_snd.aemeasurable
      (measurable_eval_snd hF).aemeasurable (measurable_eval_snd hC).aemeasurable hind.symm
  rw [condMutualInfoRV_prod_right_eq_add (P := Q) (measurable_eval_snd hF).aemeasurable
      measurable_snd.aemeasurable (measurable_eval_snd hG).aemeasurable
      (measurable_eval_snd hC).aemeasurable, h1, zero_add,
    ← condMutualInfoRV_comp_cond_equiv (MeasurableEquiv.prodComm (α := Fin n) (β := γ'))
      (P := Q) (measurable_eval_snd hF).aemeasurable (measurable_eval_snd hG).aemeasurable
      (measurable_snd.prodMk (measurable_eval_snd hC)).aemeasurable]
  exact condMutualInfoRV_timeSharing P hF hG hC

end TimeSharingAndInfoHelpers

section IndependenceAndMarkovHelpers

private lemma indepFun_prod_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hAB : A ⟂ᵢ[P] B) (hABC : (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C) :
    A ⟂ᵢ[P] (fun ω ↦ (C ω, B ω)) := by
  have hBC : B ⟂ᵢ[P] C := hABC.comp measurable_snd measurable_id
  have hCB : P.map (fun ω ↦ (C ω, B ω)) = (P.map C).prod (P.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hC.aemeasurable hB.aemeasurable).1 hBC.symm
  have hAB_map : P.map (fun ω ↦ (A ω, B ω)) = (P.map A).prod (P.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB
  have hABC_map : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
      ((P.map A).prod (P.map B)).prod (P.map C) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable
      hC.aemeasurable).1 hABC, hAB_map]
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable (hC.prodMk hB).aemeasurable, hCB,
    show (fun ω ↦ (A ω, (C ω, B ω))) = (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc) ∘
      fun ω ↦ ((A ω, B ω), C ω) from rfl,
    ← Measure.map_map ((measurable_id.prodMap measurable_swap).comp
      MeasurableEquiv.prodAssoc.measurable) ((hA.prodMk hB).prodMk hC),
    ← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
    hABC_map, Measure.prodAssoc_prod,
    ← Measure.map_prod_map (P.map A) ((P.map B).prod (P.map C)) measurable_id measurable_swap,
    Measure.map_id, Measure.prod_swap]

private lemma condMutualInfoRV_eq_zero_of_indepFun_prod {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {U : Ω → γ} {W : Ω → δ}
    (hA : Measurable A) (hB : Measurable B) (hU : Measurable U) (hW : Measurable W)
    (hind : (fun ω ↦ (A ω, U ω)) ⟂ᵢ[P] (fun ω ↦ (B ω, W ω))) :
    condMutualInfoRV A B (fun ω ↦ (U ω, W ω)) P = 0 := by
  have h0 : mutualInfoRV (fun ω ↦ (A ω, U ω)) (fun ω ↦ (B ω, W ω)) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (hA.prodMk hU).aemeasurable
      (hB.prodMk hW).aemeasurable).mpr hind
  rw [mutualInfoRV_prod_left_eq_add hA.aemeasurable (hB.prodMk hW).aemeasurable hU.aemeasurable,
    add_eq_zero] at h0
  have h1 := condMutualInfoRV_comp_equiv (MeasurableEquiv.refl α)
    (MeasurableEquiv.prodComm (α := β) (β := δ)) (P := P)
    hA.aemeasurable (hB.prodMk hW).aemeasurable hU.aemeasurable
  rw [show (MeasurableEquiv.refl α ∘ A) = A from rfl,
    show (MeasurableEquiv.prodComm ∘ fun ω ↦ (B ω, W ω)) = fun ω ↦ (W ω, B ω) from rfl,
    h0.2, condMutualInfoRV_prod_right_eq_add hA.aemeasurable hW.aemeasurable hB.aemeasurable
      hU.aemeasurable, add_eq_zero] at h1
  have h2 := condMutualInfoRV_comp_cond_equiv (MeasurableEquiv.prodComm (α := γ) (β := δ))
    (P := P) hA.aemeasurable hB.aemeasurable (hU.prodMk hW).aemeasurable
  rw [show (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, W ω)) = fun ω ↦ (W ω, U ω) from rfl,
    h1.2] at h2
  exact h2.symm

private def restrictXZ {𝓧 𝓩 𝓙 M : Type*} (x₀ : 𝓧) (z₀ : 𝓩) {n : ℕ}
    (S : Finset (Fin n)) (ω : CodeSample 𝓧 𝓩 𝓙 n M) : (Fin n → 𝓧) × (Fin n → 𝓩) :=
  (finMask (· ∈ S) x₀ (codeX ω), finMask (· ∈ S) z₀ (codeZ ω))

@[fun_prop]
private lemma measurable_restrictXZ {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    (x₀ : 𝓧) (z₀ : 𝓩) {n : ℕ} (S : Finset (Fin n)) :
    Measurable (restrictXZ (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) x₀ z₀ S) :=
  ((measurable_finMask _ _).comp measurable_codeX).prodMk
    ((measurable_finMask _ _).comp measurable_codeZ)

private lemma iIndepFun_codeXZ {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec] :
    iIndepFun (fun (i : Fin n) (ω : CodeSample 𝓧 𝓩 𝓙 n M) ↦ (codeX ω i, codeZ ω i))
      (codeJointLaw pXZ pJ n enc dec) := by
  have hmeas : ∀ i : Fin n, Measurable fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ (codeX ω i, codeZ ω i) :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_codeX).prodMk
      ((measurable_pi_apply i).comp measurable_codeZ)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)]
  have hpi : (srcProdLaw pXZ n).map (fun p : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun _ : Fin n ↦ pXZ := by
    have hsub := (iIndepFun_iff_map_fun_eq_pi_map (μ := srcProdLaw pXZ n)
      (fun i ↦ (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)).aemeasurable)).1
      (iIndepFun_srcProdLaw pXZ n)
    change (srcProdLaw pXZ n).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i ↦ (srcProdLaw pXZ n).map (fun p ↦ (p.1 i, p.2 i)) at hsub
    rw [hsub]; congr 1; funext i; exact srcProdLaw_map_eval pXZ n i
  have hjoint : (codeJointLaw pXZ pJ n enc dec).map (fun ω i ↦ (codeX ω i, codeZ ω i)) =
      Measure.pi fun _ : Fin n ↦ pXZ := by
    rw [show (fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ fun i ↦ (codeX ω i, codeZ ω i)) =
        (fun p : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ fun i ↦ (p.1 i, p.2 i)) ∘
          fun ω ↦ (codeX ω, codeZ ω) from rfl,
      ← Measure.map_map (by fun_prop) (measurable_codeX.prodMk measurable_codeZ),
      codeJointLaw_map_XZ, hpi]
  rw [hjoint]; congr 1; funext i; exact (codeJointLaw_map_coord_XZ pXZ pJ n enc dec i).symm

private lemma indepFun_restrictXZ {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec]
    (x₀ : 𝓧) (z₀ : 𝓩) (S : Finset (Fin n)) :
    restrictXZ (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) x₀ z₀ S ⟂ᵢ[codeJointLaw pXZ pJ n enc dec]
      fun ω ↦ (codeJ ω, restrictXZ x₀ z₀ Sᶜ ω) := by
  let P := codeJointLaw pXZ pJ n enc dec
  have hind_fin := (iIndepFun_codeXZ pXZ pJ n enc dec).indepFun_finset S Sᶜ disjoint_compl_right
    (fun i ↦ ((measurable_pi_apply i).comp measurable_codeX).prodMk
      ((measurable_pi_apply i).comp measurable_codeZ))
  let g (T : Finset (Fin n)) : (T → 𝓧 × 𝓩) → (Fin n → 𝓧) × (Fin n → 𝓩) := fun w ↦
    (extendFinset T x₀ (fun i ↦ (w i).1), extendFinset T z₀ (fun i ↦ (w i).2))
  have hg : ∀ T : Finset (Fin n), Measurable (g T) := fun T ↦
    ((measurable_extendFinset T x₀).comp (measurable_pi_iff.mpr fun i ↦
      measurable_fst.comp (measurable_pi_apply i))).prodMk
      ((measurable_extendFinset T z₀).comp (measurable_pi_iff.mpr fun i ↦
        measurable_snd.comp (measurable_pi_apply i)))
  have hS_Sc : restrictXZ (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) x₀ z₀ S ⟂ᵢ[P]
      restrictXZ x₀ z₀ Sᶜ := by
    convert hind_fin.comp (hg S) (hg Sᶜ) using 1
    · funext ω; ext1 <;> funext i <;>
        by_cases hi : i ∈ S <;> simp [g, restrictXZ, extendFinset, finMask, hi]
    · funext ω; ext1 <;> funext i <;>
        by_cases hi : i ∈ Sᶜ <;> simp [g, restrictXZ, extendFinset, finMask, hi]
  have hXZ_J : (fun ω ↦ (restrictXZ x₀ z₀ S ω, restrictXZ x₀ z₀ Sᶜ ω)) ⟂ᵢ[P] codeJ :=
    (indepFun_codeXZ_codeJ pXZ pJ n enc dec).comp
      (show Measurable fun p : (Fin n → 𝓧) × (Fin n → 𝓩) ↦
          ((finMask (· ∈ S) x₀ p.1, finMask (· ∈ S) z₀ p.2),
            (finMask (· ∈ Sᶜ) x₀ p.1, finMask (· ∈ Sᶜ) z₀ p.2)) by fun_prop)
      measurable_id
  exact indepFun_prod_of_indepFun (measurable_restrictXZ x₀ z₀ S)
    (measurable_restrictXZ x₀ z₀ Sᶜ) measurable_codeJ hS_Sc hXZ_J

private lemma dCodeInf_indepFun_restrictXZ {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) (x₀ : 𝓧) (z₀ : 𝓩) (S : Finset (Fin n)) :
    restrictXZ (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := c.𝓙) (M := Fin (msgCard n R)) x₀ z₀ S
      ⟂ᵢ[dCodeInfLaw pXZ c] fun ω ↦ (codeJ ω, restrictXZ x₀ z₀ Sᶜ ω) := by
  rw [dCodeInfLaw_eq_codeJointLaw]
  exact indepFun_restrictXZ pXZ c.pJ n _ c.dec x₀ z₀ S

private lemma dCodeInf_indepFun_coord_compl {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) (x₀ : 𝓧) (z₀ : 𝓩) (t : Fin n)
    {p₁ p₂ : Fin n → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hp₁ : ∀ i, p₁ i → i ≠ t) (hp₂ : ∀ i, p₂ i → i ≠ t) :
    (fun ω ↦ (codeZ ω t, codeX ω t)) ⟂ᵢ[dCodeInfLaw pXZ c]
      fun ω ↦ (codeJ ω, finMask p₁ x₀ (codeX ω), finMask p₂ z₀ (codeZ ω)) := by
  have hS := dCodeInf_indepFun_restrictXZ pXZ c x₀ z₀ {t}
  let gL : (Fin n → 𝓧) × (Fin n → 𝓩) → 𝓩 × 𝓧 := fun p ↦ (p.2 t, p.1 t)
  let gR : c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) → c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) :=
    fun q ↦ (q.1, finMask p₁ x₀ q.2.1, finMask p₂ z₀ q.2.2)
  convert hS.comp (by fun_prop : Measurable gL) (by fun_prop : Measurable gR) using 1
  · funext ω; ext1 <;> simp [gL, restrictXZ, finMask]
  · funext ω; dsimp [gR, restrictXZ]
    rw [finMask_finMask _ _ _ _ (fun i hi ↦ by simp [hp₁ i hi]),
      finMask_finMask _ _ _ _ (fun i hi ↦ by simp [hp₂ i hi])]

private lemma dCodeInf_indepFun_codeXZ_codeJ {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    (fun ω ↦ (codeX ω, codeZ ω)) ⟂ᵢ[dCodeInfLaw pXZ c] codeJ := by
  rw [dCodeInfLaw_eq_codeJointLaw]
  exact indepFun_codeXZ_codeJ pXZ c.pJ n _ c.dec

private lemma dCodeInf_condIndepFun_codeY_codeX_given_ZJM {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    codeY ⟂ᵢ[(fun ω ↦ (codeZ ω, codeJ ω, codeM ω)),
      (measurable_codeZ.prodMk (measurable_codeJ.prodMk measurable_codeM));
      dCodeInfLaw pXZ c] codeX := by
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure pXZ).some.1⟩
  let enc' : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × c.𝓙) (Fin (msgCard n R)) :=
    c.enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  have h := condIndepFun_codeY_codeX_given_ZJM pXZ c.pJ n enc' c.dec
  have hlaw : dCodeInfLaw pXZ c = codeJointLaw pXZ c.pJ n enc' c.dec :=
    dCodeInfLaw_eq_codeJointLaw pXZ c
  rw [condIndepFun_iff_condMutualInfoRV_eq_zero measurable_codeY measurable_codeX
    (measurable_codeZ.prodMk (measurable_codeJ.prodMk measurable_codeM))] at h ⊢
  simpa only [hlaw] using h

end IndependenceAndMarkovHelpers

section SingleLetterReduction

private def tsX {𝓧 𝓩 𝓙 M : Type*} {n : ℕ} (q : CodeSample 𝓧 𝓩 𝓙 n M × Fin n) : 𝓧 :=
  codeX q.1 q.2
private def tsZ {𝓧 𝓩 𝓙 M : Type*} {n : ℕ} (q : CodeSample 𝓧 𝓩 𝓙 n M × Fin n) : 𝓩 :=
  codeZ q.1 q.2
private def tsY {𝓧 𝓩 𝓙 M : Type*} {n : ℕ} (q : CodeSample 𝓧 𝓩 𝓙 n M × Fin n) : 𝓧 :=
  codeY q.1 q.2
private def xTail {𝓧 𝓩 𝓙 M : Type*} (x₀ : 𝓧) {n : ℕ} (t : Fin n)
    (ω : CodeSample 𝓧 𝓩 𝓙 n M) : Fin n → 𝓧 :=
  finMask (t < ·) x₀ (codeX ω)
private def zInit {𝓧 𝓩 𝓙 M : Type*} (z₀ : 𝓩) {n : ℕ} (t : Fin n)
    (ω : CodeSample 𝓧 𝓩 𝓙 n M) : Fin n → 𝓩 :=
  finMask (· < t) z₀ (codeZ ω)
private def tsV₀ {𝓧 𝓩 𝓙 M : Type*} (x₀ : 𝓧) (z₀ : 𝓩) {n : ℕ}
    (q : CodeSample 𝓧 𝓩 𝓙 n M × Fin n) : M × 𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) :=
  (codeM q.1, codeJ q.1, xTail x₀ q.2 q.1, zInit z₀ q.2 q.1)
private def tsV {𝓧 𝓩 𝓙 M : Type*} (x₀ : 𝓧) (z₀ : 𝓩) {n : ℕ}
    (q : CodeSample 𝓧 𝓩 𝓙 n M × Fin n) : M × 𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) × Fin n :=
  (codeM q.1, codeJ q.1, xTail x₀ q.2 q.1, zInit z₀ q.2 q.1, q.2)

section MeasHelpers
variable {𝓧 𝓩 𝓙 M : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
  [MeasurableSpace 𝓙] [MeasurableSpace M] {n : ℕ}

@[fun_prop] private lemma measurable_codeX_eval (t : Fin n) :
    Measurable fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ codeX ω t :=
  (measurable_pi_apply t).comp measurable_codeX
@[fun_prop] private lemma measurable_codeZ_eval (t : Fin n) :
    Measurable fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ codeZ ω t :=
  (measurable_pi_apply t).comp measurable_codeZ
@[fun_prop] private lemma measurable_codeY_eval (t : Fin n) :
    Measurable fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ codeY ω t :=
  (measurable_pi_apply t).comp measurable_codeY
@[fun_prop] private lemma measurable_xTail (x₀ : 𝓧) (t : Fin n) :
    Measurable (xTail (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) x₀ t) :=
  (measurable_finMask _ _).comp measurable_codeX
@[fun_prop] private lemma measurable_zInit (z₀ : 𝓩) (t : Fin n) :
    Measurable (zInit (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) z₀ t) :=
  (measurable_finMask _ _).comp measurable_codeZ
@[fun_prop] private lemma measurable_tsX :
    Measurable (tsX : CodeSample 𝓧 𝓩 𝓙 n M × Fin n → 𝓧) :=
  measurable_eval_snd measurable_codeX_eval
@[fun_prop] private lemma measurable_tsZ :
    Measurable (tsZ : CodeSample 𝓧 𝓩 𝓙 n M × Fin n → 𝓩) :=
  measurable_eval_snd measurable_codeZ_eval
@[fun_prop] private lemma measurable_tsY :
    Measurable (tsY : CodeSample 𝓧 𝓩 𝓙 n M × Fin n → 𝓧) :=
  measurable_eval_snd measurable_codeY_eval
@[fun_prop] private lemma measurable_tsV₀ (x₀ : 𝓧) (z₀ : 𝓩) :
    Measurable (tsV₀ (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) x₀ z₀ (n := n)) :=
  (measurable_codeM.comp measurable_fst).prodMk ((measurable_codeJ.comp measurable_fst).prodMk
    ((measurable_eval_snd (measurable_xTail x₀)).prodMk
      (measurable_eval_snd (measurable_zInit z₀))))
@[fun_prop] private lemma measurable_tsV (x₀ : 𝓧) (z₀ : 𝓩) :
    Measurable (tsV (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) x₀ z₀ (n := n)) :=
  (measurable_codeM.comp measurable_fst).prodMk ((measurable_codeJ.comp measurable_fst).prodMk
    ((measurable_eval_snd (measurable_xTail x₀)).prodMk
      ((measurable_eval_snd (measurable_zInit z₀)).prodMk measurable_snd)))

end MeasHelpers

private lemma tsXZ_map_eq {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} [NeZero n] {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    ((dCodeInfLaw pXZ c).prod (uniformFinMeasure n)).map (fun q ↦ (tsX q, tsZ q)) = pXZ := by
  rw [dCodeInfLaw_eq_codeJointLaw]; ext s hs
  rw [map_prod_uniformFin _ (measurable_tsX.prodMk measurable_tsZ) hs]
  simp_rw [show ∀ t : Fin n,
      (fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ (tsX (ω, t), tsZ (ω, t))) =
        fun ω ↦ (codeX ω t, codeZ ω t) from fun _ ↦ rfl,
    codeJointLaw_map_coord_XZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
    one_mul]

private lemma tsXZ_indepFun_snd {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} [NeZero n] {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) :
    (fun q ↦ (tsX q, tsZ q)) ⟂ᵢ[(dCodeInfLaw pXZ c).prod (uniformFinMeasure n)] Prod.snd := by
  let P := dCodeInfLaw pXZ c
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_tsX.prodMk measurable_tsZ).aemeasurable
    measurable_snd.aemeasurable,
    show (P.prod (uniformFinMeasure n)).map Prod.snd = uniformFinMeasure n by
      rw [Measure.map_snd_prod, measure_univ, one_smul],
    tsXZ_map_eq pXZ c]
  refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ ↦ ?_).symm
  rw [map_prod_uniformFin P ((measurable_tsX.prodMk measurable_tsZ).prodMk measurable_snd)
    (hs₁.prod hs₂)]
  have hterm : ∀ t : Fin n,
      P.map (fun ω ↦ ((codeX ω t, codeZ ω t), t)) (s₁ ×ˢ s₂) =
        pXZ s₁ * s₂.indicator (1 : Fin n → ℝ≥0∞) t := fun t ↦ by
    by_cases ht : t ∈ s₂
    · have hpre : (fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
          ((codeX ω t, codeZ ω t), t)) ⁻¹' (s₁ ×ˢ s₂) =
          (fun ω ↦ (codeX ω t, codeZ ω t)) ⁻¹' s₁ := by ext ω; simp [ht]
      rw [Set.indicator_of_mem ht, Pi.one_apply, mul_one,
        Measure.map_apply (by fun_prop) (hs₁.prod hs₂), hpre,
        ← Measure.map_apply (by fun_prop) hs₁]
      dsimp only [P]; rw [dCodeInfLaw_eq_codeJointLaw, codeJointLaw_map_coord_XZ]
    · have hpre : (fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
          ((codeX ω t, codeZ ω t), t)) ⁻¹' (s₁ ×ˢ s₂) = ∅ := by ext ω; simp [ht]
      rw [Set.indicator_of_notMem ht, mul_zero,
        Measure.map_apply (by fun_prop) (hs₁.prod hs₂), hpre, measure_empty]
  simp_rw [show ∀ t : Fin n,
      (fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ ((tsX (ω, t), tsZ (ω, t)), t)) =
        fun ω ↦ ((codeX ω t, codeZ ω t), t) from fun _ ↦ rfl, hterm, ← Finset.mul_sum]
  have hs₂_eq : (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, s₂.indicator (1 : Fin n → ℝ≥0∞) t =
      uniformFinMeasure n s₂ := by
    rw [← lintegral_indicator_one hs₂, lintegral_fintype]
    simp_rw [uniformFinMeasure_singleton, mul_comm _ ((n : ℝ≥0∞)⁻¹), ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm ((n : ℝ≥0∞)⁻¹) (pXZ s₁), mul_assoc, hs₂_eq]

private lemma tsY_map_eq {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} [NeZero n] {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R)
    (hperf : (dCodeInfLaw pXZ c).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst) :
    ((dCodeInfLaw pXZ c).prod (uniformFinMeasure n)).map tsY = pXZ.fst := by
  let P := dCodeInfLaw pXZ c
  ext s hs
  rw [map_prod_uniformFin P measurable_tsY hs]
  have hterm : ∀ t : Fin n, P.map (fun ω ↦ codeY ω t) s = pXZ.fst s := fun t ↦ by
    rw [show (fun ω ↦ codeY ω t) = Function.eval t ∘ codeY from rfl,
      ← Measure.map_map (measurable_pi_apply t) measurable_codeY, hperf,
      (measurePreserving_eval (fun _ : Fin n ↦ pXZ.fst) t).map_eq]
  simp_rw [show ∀ t : Fin n, (fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ tsY (ω, t)) =
      fun ω ↦ codeY ω t from fun _ ↦ rfl,
    hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
    one_mul]

end SingleLetterReduction

section MainStepLemmas

private lemma condMutualInfoRV_codeM_of_codeZ_proj {𝓧 𝓩 : Type u} {γ₁ γ₂ : Type*}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace γ₁] [StandardBorelSpace γ₁] [Nonempty γ₁]
    [MeasurableSpace γ₂] [StandardBorelSpace γ₂] [Nonempty γ₂]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) [Nonempty (Fin (msgCard n R))]
    {fA : (Fin n → 𝓩) → γ₁} {fB : (Fin n → 𝓩) → γ₂}
    (hfA : Measurable fA) (hfB : Measurable fB) :
    condMutualInfoRV (fun ω ↦ fB (codeZ ω)) codeM
      (fun ω ↦ (fA (codeZ ω), (codeX ω, codeJ ω))) (dCodeInfLaw pXZ c) = 0 := by
  let P := dCodeInfLaw pXZ c
  have hmA : Measurable fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ fA (codeZ ω) :=
    hfA.comp measurable_codeZ
  have hmB : Measurable fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ fB (codeZ ω) :=
    hfB.comp measurable_codeZ
  rw [condMutualInfoRV_comm hmB.aemeasurable measurable_codeM.aemeasurable
    (hmA.prodMk (measurable_codeX.prodMk measurable_codeJ)).aemeasurable]
  have hle1 : condMutualInfoRV codeM (fun ω ↦ fB (codeZ ω))
      (fun ω ↦ (fA (codeZ ω), (codeX ω, codeJ ω))) P ≤
      condMutualInfoRV codeM (fun ω ↦ (fA (codeZ ω), fB (codeZ ω)))
        (fun ω ↦ (codeX ω, codeJ ω)) P := by
    rw [condMutualInfoRV_prod_right_eq_add (P := P) measurable_codeM.aemeasurable hmA.aemeasurable
      hmB.aemeasurable (measurable_codeX.prodMk measurable_codeJ).aemeasurable]; exact le_add_self
  have hle2 := condMutualInfoRV_comp_le (P := P) measurable_codeM.aemeasurable
    measurable_codeZ.aemeasurable (measurable_codeX.prodMk measurable_codeJ).aemeasurable
    measurable_id (hfA.prodMk hfB)
  have h0 := (condIndepFun_iff_condMutualInfoRV_eq_zero measurable_codeM measurable_codeZ
    (measurable_codeX.prodMk measurable_codeJ) P).1 (condIndepFun_codeM_codeZ_of_dCodeInf pXZ c)
  exact le_antisymm ((hle1.trans hle2).trans h0.le) bot_le

private lemma condMutualInfoRV_tsV {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Nonempty 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] {n : ℕ} [NeZero n] {R : ℝ}
    (c : DCodeInf 𝓧 𝓩 n R) [Nonempty c.𝓙] [Nonempty (Fin (msgCard n R))]
    (x₀ : 𝓧) (z₀ : 𝓩)
    {F : Fin n → CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) → α}
    {C : Fin n → CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) → β}
    (hF : ∀ t, Measurable (F t)) (hC : ∀ t, Measurable (C t))
    (hind : (fun q ↦ (F q.2 q.1, C q.2 q.1)) ⟂ᵢ[(dCodeInfLaw pXZ c).prod
      (uniformFinMeasure n)] Prod.snd) :
    condMutualInfoRV (fun q ↦ F q.2 q.1) (tsV x₀ z₀) (fun q ↦ C q.2 q.1)
        ((dCodeInfLaw pXZ c).prod (uniformFinMeasure n)) =
      (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, condMutualInfoRV (F t)
        (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) (C t) (dCodeInfLaw pXZ c) := by
  let P := dCodeInfLaw pXZ c
  have hG : ∀ t : Fin n, Measurable fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
      (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω) := fun t ↦
    measurable_codeM.prodMk
      (measurable_codeJ.prodMk ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t)))
  rw [condMutualInfoRV_right_congr (measurable_eval_snd hF).aemeasurable
    (measurable_snd.prodMk (measurable_eval_snd hG)).aemeasurable
    (measurable_tsV x₀ z₀).aemeasurable (measurable_eval_snd hC).aemeasurable
    (φ := fun w ↦ (w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2, w.1))
    (ψ := fun v ↦ (v.2.2.2.2, (v.1, v.2.1, v.2.2.1, v.2.2.2.1)))
    (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  exact condMutualInfoRV_timeSharing_indep P hF hG hC hind

private lemma ts_markov_ZXV {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧] [Nonempty 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩] [Nonempty 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} [NeZero n] {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R)
    [Nonempty c.𝓙] [Nonempty (Fin (msgCard n R))] (x₀ : 𝓧) (z₀ : 𝓩) :
    let P := dCodeInfLaw pXZ c
    let Q := P.prod (uniformFinMeasure n)
    condMutualInfoRV (tsZ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓩)
      (tsV x₀ z₀) tsX Q = 0 := by
  intro P Q
  rw [show (tsZ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓩) =
      fun q ↦ codeZ q.1 q.2 from rfl,
    show (tsX : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧) =
      fun q ↦ codeX q.1 q.2 from rfl,
    condMutualInfoRV_tsV pXZ c x₀ z₀ measurable_codeZ_eval measurable_codeX_eval
      ((tsXZ_indepFun_snd pXZ c).comp measurable_swap measurable_id)]
  suffices hterm : ∀ t : Fin n, condMutualInfoRV (fun ω ↦ codeZ ω t)
      (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) (fun ω ↦ codeX ω t)
      (dCodeInfLaw pXZ c) = 0 by
    simp only [hterm, Finset.sum_const_zero, mul_zero]
  intro t
  let xNotT := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ finMask (· ≠ t) x₀ (codeX ω)
  have hxNotT : Measurable xNotT := (measurable_finMask _ _).comp measurable_codeX
  have hm_mid : Measurable fun ω ↦ (codeM ω, codeJ ω, xNotT ω, zInit z₀ t ω) :=
    measurable_codeM.prodMk (measurable_codeJ.prodMk (hxNotT.prodMk (measurable_zInit z₀ t)))
  have hle1 : condMutualInfoRV (fun ω ↦ codeZ ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) (fun ω ↦ codeX ω t) P ≤
      condMutualInfoRV (fun ω ↦ codeZ ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xNotT ω, zInit z₀ t ω)) (fun ω ↦ codeX ω t) P := by
    let proj : Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) →
        Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) :=
      fun v ↦ (v.1, v.2.1, finMask (t < ·) x₀ v.2.2.1, v.2.2.2)
    rw [show (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) =
        proj ∘ fun ω ↦ (codeM ω, codeJ ω, xNotT ω, zInit z₀ t ω) from
      funext fun ω ↦ by dsimp [proj, xTail, xNotT]; rw [finMask_finMask _ _ _ _ fun _ h ↦ h.ne']]
    exact condMutualInfoRV_comp_le (measurable_codeZ_eval t).aemeasurable hm_mid.aemeasurable
      (measurable_codeX_eval t).aemeasurable measurable_id (by fun_prop : Measurable proj)
  have hsplit2 : condMutualInfoRV (fun ω ↦ codeZ ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xNotT ω, zInit z₀ t ω)) (fun ω ↦ codeX ω t) P =
      condMutualInfoRV (fun ω ↦ codeZ ω t) (fun ω ↦ (codeJ ω, xNotT ω, zInit z₀ t ω))
        (fun ω ↦ codeX ω t) P +
      condMutualInfoRV (fun ω ↦ codeZ ω t) codeM
        (fun ω ↦ ((codeJ ω, xNotT ω, zInit z₀ t ω), codeX ω t)) P := by
    rw [condMutualInfoRV_right_congr (measurable_codeZ_eval t).aemeasurable
      ((measurable_codeJ.prodMk (hxNotT.prodMk (measurable_zInit z₀ t))).prodMk
        measurable_codeM).aemeasurable hm_mid.aemeasurable (measurable_codeX_eval t).aemeasurable
      (φ := fun w ↦ (w.2, w.1.1, w.1.2.1, w.1.2.2)) (ψ := fun v ↦ ((v.2.1, v.2.2.1, v.2.2.2), v.1))
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact condMutualInfoRV_prod_right_eq_add (P := P) (measurable_codeZ_eval t).aemeasurable
      (measurable_codeJ.prodMk (hxNotT.prodMk (measurable_zInit z₀ t))).aemeasurable
      measurable_codeM.aemeasurable (measurable_codeX_eval t).aemeasurable
  have ha : condMutualInfoRV (fun ω ↦ codeZ ω t)
      (fun ω ↦ (codeJ ω, xNotT ω, zInit z₀ t ω)) (fun ω ↦ codeX ω t) P = 0 := by
    rw [condMutualInfoRV_comm (measurable_codeZ_eval t).aemeasurable
      (measurable_codeJ.prodMk (hxNotT.prodMk (measurable_zInit z₀ t))).aemeasurable
      (measurable_codeX_eval t).aemeasurable]
    exact condMutualInfoRV_eq_zero_of_indepFun
      (measurable_codeJ.prodMk (hxNotT.prodMk (measurable_zInit z₀ t))).aemeasurable
      (measurable_codeZ_eval t).aemeasurable (measurable_codeX_eval t).aemeasurable
      (dCodeInf_indepFun_coord_compl pXZ c x₀ z₀ t (fun _ h ↦ h) (fun _ h ↦ h.ne)).symm
  have hb : condMutualInfoRV (fun ω ↦ codeZ ω t) codeM
      (fun ω ↦ ((codeJ ω, xNotT ω, zInit z₀ t ω), codeX ω t)) P = 0 := by
    let φ : (c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓧 → (Fin n → 𝓩) × ((Fin n → 𝓧) × c.𝓙) :=
      fun q ↦ (q.1.2.2, (finPatch t (q.2, q.1.2.1), q.1.1))
    let ψ : (Fin n → 𝓩) × ((Fin n → 𝓧) × c.𝓙) → (c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓧 :=
      fun r ↦ ((r.2.2, finMask (· ≠ t) x₀ r.2.1, r.1), r.2.1 t)
    have h1_eq : ∀ ω, (zInit z₀ t ω, (codeX ω, codeJ ω)) =
        φ ((codeJ ω, xNotT ω, zInit z₀ t ω), codeX ω t) := fun ω ↦ by
      dsimp [φ, xNotT]; rw [finPatch_finMask_ne]
    rw [← condMutualInfoRV_cond_congr (P := P) (φ := φ) (ψ := ψ)
      (measurable_codeZ_eval t).aemeasurable measurable_codeM.aemeasurable
      ((measurable_codeJ.prodMk (hxNotT.prodMk (measurable_zInit z₀ t))).prodMk
        (measurable_codeX_eval t))
      ((measurable_zInit z₀ t).prodMk (measurable_codeX.prodMk measurable_codeJ))
      (by fun_prop) (by fun_prop) h1_eq (fun _ ↦ rfl)]
    exact condMutualInfoRV_codeM_of_codeZ_proj pXZ c
      (measurable_finMask (· < t) z₀) (measurable_pi_apply t)
  rw [ha, hb, add_zero] at hsplit2; exact le_antisymm (hle1.trans hsplit2.le) bot_le

private lemma ts_markov_XZVY {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧] [Nonempty 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩] [Nonempty 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} [NeZero n] {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R)
    [Nonempty c.𝓙] [Nonempty (Fin (msgCard n R))] (x₀ : 𝓧) (z₀ : 𝓩) :
    let P := dCodeInfLaw pXZ c
    let Q := P.prod (uniformFinMeasure n)
    condMutualInfoRV (tsX : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧)
      tsY (fun q ↦ (tsZ q, tsV x₀ z₀ q)) Q = 0 := by
  intro P Q
  have hC_meas : ∀ t : Fin n, Measurable fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
      (codeZ ω t, codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω) := fun t ↦
    (measurable_codeZ_eval t).prodMk (measurable_codeM.prodMk
      (measurable_codeJ.prodMk ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t))))
  rw [condMutualInfoRV_cond_congr measurable_tsX.aemeasurable measurable_tsY.aemeasurable
    ((measurable_eval_snd hC_meas).prodMk measurable_snd)
    (measurable_tsZ.prodMk (measurable_tsV x₀ z₀))
    (φ := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2, p.2))
    (ψ := fun q ↦ ((q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1), q.2.2.2.2.2))
    (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl),
    show (tsX : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧) =
      fun q ↦ codeX q.1 q.2 from rfl,
    show (tsY : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧) =
      fun q ↦ codeY q.1 q.2 from rfl,
    condMutualInfoRV_timeSharing P measurable_codeX_eval measurable_codeY_eval hC_meas]
  suffices hterm : ∀ t : Fin n, condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ codeY ω t)
      (fun ω ↦ (codeZ ω t, codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) P = 0 by
    simp only [hterm, Finset.sum_const_zero, mul_zero]
  intro t
  let zGt := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ finMask (t < ·) z₀ (codeZ ω)
  let zLe := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ finMask (· ≤ t) z₀ (codeZ ω)
  let xLt := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ finMask (· < t) x₀ (codeX ω)
  have hzGt : Measurable zGt := (measurable_finMask _ _).comp measurable_codeZ
  have hzLe : Measurable zLe := (measurable_finMask _ _).comp measurable_codeZ
  have hxLt : Measurable xLt := (measurable_finMask _ _).comp measurable_codeX
  let U := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
    (codeZ ω t, codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)
  have hU : Measurable U := hC_meas t
  have hle1 := condMutualInfoRV_comp_le (P := P) (measurable_codeX_eval t).aemeasurable
    (hzGt.prodMk (measurable_codeY_eval t)).aemeasurable hU.aemeasurable
    measurable_id measurable_snd
  have hchain := condMutualInfoRV_prod_right_eq_add (P := P)
    (measurable_codeX_eval t).aemeasurable hzGt.aemeasurable
    (measurable_codeY_eval t).aemeasurable hU.aemeasurable
  have hterm2 : condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ codeY ω t)
      (fun ω ↦ (zGt ω, U ω)) P = 0 := by
    let ZJM := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ (codeZ ω, codeJ ω, codeM ω)
    have hZJM : Measurable ZJM := measurable_codeZ.prodMk (measurable_codeJ.prodMk measurable_codeM)
    let φ : (Fin n → 𝓩) × (𝓩 × Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩)) →
        (Fin n → 𝓧) × ((Fin n → 𝓩) × c.𝓙 × Fin (msgCard n R)) :=
      fun p ↦ (p.2.2.2.2.1, (finSplit t (p.2.2.2.2.2, p.2.1, p.1), p.2.2.2.1, p.2.2.1))
    let ψ : (Fin n → 𝓧) × ((Fin n → 𝓩) × c.𝓙 × Fin (msgCard n R)) →
        (Fin n → 𝓩) × (𝓩 × Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩)) :=
      fun r ↦ (finMask (t < ·) z₀ r.2.1,
        (r.2.1 t, r.2.2.2, r.2.2.1, r.1, finMask (· < t) z₀ r.2.1))
    have h1_eq : ∀ ω, (xTail x₀ t ω, ZJM ω) = φ (zGt ω, U ω) := fun ω ↦ by
      dsimp [φ, ZJM, U, zGt, zInit]; rw [finSplit_finMask]
    rw [← condMutualInfoRV_cond_congr (P := P) (φ := φ) (ψ := ψ)
      (measurable_codeX_eval t).aemeasurable (measurable_codeY_eval t).aemeasurable (hzGt.prodMk hU)
      ((measurable_xTail x₀ t).prodMk hZJM) (by fun_prop) (by fun_prop) h1_eq (fun _ ↦ rfl)]
    have hle_y := condMutualInfoRV_comp_le (P := P) (measurable_codeX_eval t).aemeasurable
      measurable_codeY.aemeasurable ((measurable_xTail x₀ t).prodMk hZJM).aemeasurable
      (measurable_id : Measurable (id : 𝓧 → 𝓧)) (measurable_pi_apply t)
    rw [condMutualInfoRV_comm (measurable_codeX_eval t).aemeasurable
      measurable_codeY.aemeasurable ((measurable_xTail x₀ t).prodMk hZJM).aemeasurable] at hle_y
    have hle_x : condMutualInfoRV codeY (fun ω ↦ codeX ω t) (fun ω ↦ (xTail x₀ t ω, ZJM ω)) P ≤
        condMutualInfoRV codeY (fun ω ↦ (xTail x₀ t ω, codeX ω t)) ZJM P := by
      rw [condMutualInfoRV_prod_right_eq_add (P := P) measurable_codeY.aemeasurable
        (measurable_xTail x₀ t).aemeasurable (measurable_codeX_eval t).aemeasurable
        hZJM.aemeasurable]; exact le_add_self
    have hle_codeX : condMutualInfoRV codeY (fun ω ↦ (xTail x₀ t ω, codeX ω t)) ZJM P ≤
        condMutualInfoRV codeY codeX ZJM P :=
      condMutualInfoRV_comp_le measurable_codeY.aemeasurable measurable_codeX.aemeasurable
        hZJM.aemeasurable (measurable_id : Measurable (id : (Fin n → 𝓧) → _))
        ((measurable_finMask (t < ·) x₀).prodMk (measurable_pi_apply t))
    have h0 : condMutualInfoRV codeY codeX ZJM P = 0 :=
      (condIndepFun_iff_condMutualInfoRV_eq_zero measurable_codeY measurable_codeX hZJM P).1
        (dCodeInf_condIndepFun_codeY_codeX_given_ZJM pXZ c)
    exact le_antisymm ((hle_y.trans hle_x).trans (hle_codeX.trans h0.le)) bot_le
  have hterm1 : condMutualInfoRV (fun ω ↦ codeX ω t) zGt U P = 0 := by
    let U₀ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) → _ :=
      fun ω ↦ (codeZ ω t, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)
    have hU₀ : Measurable U₀ := (measurable_codeZ_eval t).prodMk
      (measurable_codeJ.prodMk ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t)))
    rw [condMutualInfoRV_comm (measurable_codeX_eval t).aemeasurable hzGt.aemeasurable
        hU.aemeasurable,
      condMutualInfoRV_cond_congr hzGt.aemeasurable (measurable_codeX_eval t).aemeasurable
        (measurable_codeM.prodMk hU₀) hU (φ := fun p ↦ (p.2.1, p.1, p.2.2))
        (ψ := fun q ↦ (q.2.1, q.1, q.2.2)) (by fun_prop) (by fun_prop)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hle_m : condMutualInfoRV zGt (fun ω ↦ codeX ω t) (fun ω ↦ (codeM ω, U₀ ω)) P ≤
        condMutualInfoRV zGt (fun ω ↦ ((xLt ω, codeX ω t), codeM ω)) U₀ P := by
      have hm1 : condMutualInfoRV zGt (fun ω ↦ codeX ω t) (fun ω ↦ (codeM ω, U₀ ω)) P ≤
          condMutualInfoRV zGt (fun ω ↦ (codeM ω, codeX ω t)) U₀ P := by
        rw [condMutualInfoRV_prod_right_eq_add (P := P) hzGt.aemeasurable
          measurable_codeM.aemeasurable (measurable_codeX_eval t).aemeasurable hU₀.aemeasurable]
        exact le_add_self
      exact hm1.trans (condMutualInfoRV_comp_le hzGt.aemeasurable
        ((hxLt.prodMk (measurable_codeX_eval t)).prodMk measurable_codeM).aemeasurable
        hU₀.aemeasurable measurable_id (measurable_snd.prodMk measurable_fst.snd))
    have hsub1 : condMutualInfoRV zGt (fun ω ↦ (xLt ω, codeX ω t)) U₀ P = 0 := by
      let S : Finset (Fin n) := Finset.univ.filter (· ≤ t)
      rw [condMutualInfoRV_comm hzGt.aemeasurable
          (hxLt.prodMk (measurable_codeX_eval t)).aemeasurable hU₀.aemeasurable,
        condMutualInfoRV_cond_congr (hxLt.prodMk (measurable_codeX_eval t)).aemeasurable
          hzGt.aemeasurable
          (((measurable_codeZ_eval t).prodMk (measurable_zInit z₀ t)).prodMk
            (measurable_codeJ.prodMk (measurable_xTail x₀ t)))
          hU₀ (φ := fun p ↦ (p.1.1, p.2.1, p.2.2, p.1.2))
          (ψ := fun q ↦ ((q.1, q.2.2.2), (q.2.1, q.2.2.1)))
          (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      let fA : (Fin n → 𝓧) × (Fin n → 𝓩) → ((Fin n → 𝓧) × 𝓧) × (𝓩 × (Fin n → 𝓩)) :=
        fun p ↦ ((finMask (· < t) x₀ p.1, p.1 t), (p.2 t, finMask (· < t) z₀ p.2))
      let fB : c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) → (Fin n → 𝓩) × (c.𝓙 × (Fin n → 𝓧)) :=
        fun q ↦ (finMask (t < ·) z₀ q.2.2, (q.1, finMask (t < ·) x₀ q.2.1))
      have hind_AB : (fun ω ↦ ((xLt ω, codeX ω t), (codeZ ω t, zInit z₀ t ω))) ⟂ᵢ[P]
          (fun ω ↦ (zGt ω, (codeJ ω, xTail x₀ t ω))) := by
        convert (dCodeInf_indepFun_restrictXZ pXZ c x₀ z₀ S).comp
          (by fun_prop : Measurable fA) (by fun_prop : Measurable fB) using 1
        · funext ω; dsimp [fA, restrictXZ, xLt, zInit]
          rw [finMask_finMask _ _ _ _ (fun _ h ↦ by simp [S, h.le]),
            finMask_finMask _ _ _ _ (fun _ h ↦ by simp [S, h.le])]; simp [finMask, S]
        · funext ω; dsimp [fB, restrictXZ, zGt, xTail]
          rw [finMask_finMask _ _ _ _ (fun _ h ↦ by simp [S, h]),
            finMask_finMask _ _ _ _ (fun _ h ↦ by simp [S, h])]
      exact condMutualInfoRV_eq_zero_of_indepFun_prod (hxLt.prodMk (measurable_codeX_eval t)) hzGt
        ((measurable_codeZ_eval t).prodMk (measurable_zInit z₀ t))
        (measurable_codeJ.prodMk (measurable_xTail x₀ t)) hind_AB
    have hsub2 : condMutualInfoRV zGt codeM (fun ω ↦ ((xLt ω, codeX ω t), U₀ ω)) P = 0 := by
      let φ : ((Fin n → 𝓧) × 𝓧) × (𝓩 × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩)) →
          (Fin n → 𝓩) × ((Fin n → 𝓧) × c.𝓙) := fun q ↦
        (finSplit t (q.2.2.2.2, q.2.1, fun _ ↦ z₀), (finSplit t (q.1.1, q.1.2, q.2.2.2.1), q.2.2.1))
      let ψ : (Fin n → 𝓩) × ((Fin n → 𝓧) × c.𝓙) →
          ((Fin n → 𝓧) × 𝓧) × (𝓩 × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩)) := fun r ↦
        ((finMask (· < t) x₀ r.2.1, r.2.1 t),
          (r.1 t, r.2.2, finMask (t < ·) x₀ r.2.1, finMask (· < t) z₀ r.1))
      have h1_eq : ∀ ω, (zLe ω, (codeX ω, codeJ ω)) = φ ((xLt ω, codeX ω t), U₀ ω) := fun ω ↦ by
        dsimp [φ, U₀, zLe, zInit, xLt, xTail]; rw [finSplit_finMask_le, finSplit_finMask]
      have h2_eq : ∀ ω, ((xLt ω, codeX ω t), U₀ ω) = ψ (zLe ω, (codeX ω, codeJ ω)) := fun ω ↦ by
        dsimp [ψ, U₀, zLe, zInit, xLt, xTail]
        rw [finMask_finMask _ _ _ _ (fun _ h ↦ h.le)]; simp [finMask]
      rw [← condMutualInfoRV_cond_congr (P := P) (φ := φ) (ψ := ψ)
        hzGt.aemeasurable measurable_codeM.aemeasurable
        ((hxLt.prodMk (measurable_codeX_eval t)).prodMk hU₀)
        (hzLe.prodMk (measurable_codeX.prodMk measurable_codeJ))
        (by fun_prop) (by fun_prop) h1_eq h2_eq]
      exact condMutualInfoRV_codeM_of_codeZ_proj pXZ c
        (measurable_finMask (· ≤ t) z₀) (measurable_finMask (t < ·) z₀)
    rw [condMutualInfoRV_prod_right_eq_add (P := P) hzGt.aemeasurable
      (hxLt.prodMk (measurable_codeX_eval t)).aemeasurable
      measurable_codeM.aemeasurable hU₀.aemeasurable, hsub1, hsub2, add_zero] at hle_m
    exact le_antisymm hle_m bot_le
  rw [hchain, hterm1, hterm2, add_zero] at hle1; exact le_antisymm hle1 bot_le

private lemma ts_mutualInfo_ZV_ne_top {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧] [Nonempty 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩] [Nonempty 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} [NeZero n] {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R)
    [Nonempty c.𝓙] [Nonempty (Fin (msgCard n R))] (x₀ : 𝓧) (z₀ : 𝓩) :
    let P := dCodeInfLaw pXZ c
    let Q := P.prod (uniformFinMeasure n)
    mutualInfoRV (tsZ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓩)
      (tsV x₀ z₀) Q ≠ ∞ := by
  intro P Q
  rw [mutualInfoRV_right_congr measurable_tsZ.aemeasurable
      (measurable_snd.prodMk (measurable_tsV₀ x₀ z₀)).aemeasurable
      (measurable_tsV x₀ z₀).aemeasurable
      (φ := fun w ↦ (w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2, w.1))
      (ψ := fun v ↦ (v.2.2.2.2, (v.1, v.2.1, v.2.2.1, v.2.2.2.1)))
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl),
    mutualInfoRV_prod_right_eq_add_condMutualInfoRV (P := Q) measurable_tsZ.aemeasurable
      (measurable_tsV₀ x₀ z₀).aemeasurable measurable_snd.aemeasurable]
  have h1 : mutualInfoRV tsZ Prod.snd Q = 0 := by
    rw [mutualInfoRV_eq_zero_iff_indepFun measurable_tsZ.aemeasurable measurable_snd.aemeasurable]
    exact (tsXZ_indepFun_snd pXZ c).comp measurable_snd measurable_id
  have hG : ∀ t : Fin n, Measurable fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
      (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω) := fun t ↦
    measurable_codeM.prodMk
      (measurable_codeJ.prodMk ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t)))
  have hts' : condMutualInfoRV tsZ (tsV₀ x₀ z₀) Prod.snd Q = (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n,
      mutualInfoRV (fun ω ↦ codeZ ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) P := by
    rw [← condMutualInfoRV_cond_congr measurable_tsZ.aemeasurable
        (measurable_tsV₀ x₀ z₀).aemeasurable measurable_snd
        (measurable_const.prodMk measurable_snd : Measurable fun q : _ × Fin n ↦ ((), q.2))
        (φ := fun t ↦ ((), t)) (ψ := Prod.snd) (by fun_prop) (by fun_prop)
        (fun _ ↦ rfl) (fun _ ↦ rfl),
      show (tsZ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓩) =
        fun q ↦ codeZ q.1 q.2 from rfl,
      show (tsV₀ x₀ z₀ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → _) =
        fun q ↦ (codeM q.1, codeJ q.1, xTail x₀ q.2 q.1, zInit z₀ q.2 q.1) from rfl,
      condMutualInfoRV_timeSharing P measurable_codeZ_eval hG (C := fun _ _ ↦ ())
        (fun _ ↦ measurable_const)]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦
      condMutualInfoRV_const_cond () (measurable_codeZ_eval t).aemeasurable (hG t).aemeasurable
  rw [h1, zero_add, hts']
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))) ?_
  rw [ENNReal.sum_ne_top]; intro t _
  rw [mutualInfoRV_right_congr (measurable_codeZ_eval t).aemeasurable
      ((measurable_codeJ.prodMk ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t))).prodMk
        measurable_codeM).aemeasurable
      (hG t).aemeasurable (φ := fun w ↦ (w.2, w.1.1, w.1.2.1, w.1.2.2))
      (ψ := fun v ↦ ((v.2.1, v.2.2.1, v.2.2.2), v.1)) (by fun_prop) (by fun_prop)
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    mutualInfoRV_prod_right_eq_add_condMutualInfoRV (P := P)
      (measurable_codeZ_eval t).aemeasurable measurable_codeM.aemeasurable
      (measurable_codeJ.prodMk
        ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t))).aemeasurable]
  have hmi0 : mutualInfoRV (fun ω ↦ codeZ ω t)
      (fun ω ↦ (codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (measurable_codeZ_eval t).aemeasurable
      (measurable_codeJ.prodMk
        ((measurable_xTail x₀ t).prodMk (measurable_zInit z₀ t))).aemeasurable).mpr
      ((dCodeInf_indepFun_coord_compl pXZ c x₀ z₀ t (fun _ h ↦ h.ne')
        (fun _ h ↦ h.ne)).comp measurable_fst measurable_id)
  rw [hmi0, zero_add]; exact condMutualInfoRV_ne_top_of_finite_right _ _ _ P

private lemma ts_rate_coord_le {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧] [Nonempty 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩] [Nonempty 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R) [Nonempty c.𝓙] [Nonempty (Fin (msgCard n R))]
    (x₀ : 𝓧) (z₀ : 𝓩) (t : Fin n) :
    let P := dCodeInfLaw pXZ c
    condMutualInfoRV (fun ω ↦ codeX ω t)
      (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) (fun ω ↦ codeZ ω t) P ≤
    condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ (codeM ω, codeJ ω))
      (fun ω ↦ (xTail x₀ t ω, codeZ ω)) P := by
  intro P
  let zNeT := fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦ finMask (· ≠ t) z₀ (codeZ ω)
  have hzNeT : Measurable zNeT := (measurable_finMask _ _).comp measurable_codeZ
  have hm_ne : Measurable fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zNeT ω) :=
    measurable_codeM.prodMk (measurable_codeJ.prodMk ((measurable_xTail x₀ t).prodMk hzNeT))
  have hle1 : condMutualInfoRV (fun ω ↦ codeX ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) (fun ω ↦ codeZ ω t) P ≤
      condMutualInfoRV (fun ω ↦ codeX ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zNeT ω)) (fun ω ↦ codeZ ω t) P := by
    let projZ : Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) →
        Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) :=
      fun v ↦ (v.1, v.2.1, v.2.2.1, finMask (· < t) z₀ v.2.2.2)
    rw [show (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) =
        projZ ∘ fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zNeT ω) from
      funext fun ω ↦ by dsimp [projZ, zInit, zNeT]; rw [finMask_finMask _ _ _ _ fun _ h ↦ h.ne]]
    exact condMutualInfoRV_comp_le (measurable_codeX_eval t).aemeasurable hm_ne.aemeasurable
      (measurable_codeZ_eval t).aemeasurable measurable_id (by fun_prop : Measurable projZ)
  have hsplit_t : condMutualInfoRV (fun ω ↦ codeX ω t)
        (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zNeT ω)) (fun ω ↦ codeZ ω t) P =
      condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ (xTail x₀ t ω, zNeT ω))
        (fun ω ↦ codeZ ω t) P +
      condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ (codeM ω, codeJ ω))
        (fun ω ↦ ((xTail x₀ t ω, zNeT ω), codeZ ω t)) P := by
    rw [condMutualInfoRV_right_congr (measurable_codeX_eval t).aemeasurable
      (((measurable_xTail x₀ t).prodMk hzNeT).prodMk (measurable_codeM.prodMk
        measurable_codeJ)).aemeasurable hm_ne.aemeasurable (measurable_codeZ_eval t).aemeasurable
      (φ := fun w ↦ (w.2.1, w.2.2, w.1.1, w.1.2)) (ψ := fun v ↦ ((v.2.2.1, v.2.2.2), (v.1, v.2.1)))
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact condMutualInfoRV_prod_right_eq_add (P := P) (measurable_codeX_eval t).aemeasurable
      ((measurable_xTail x₀ t).prodMk hzNeT).aemeasurable
      (measurable_codeM.prodMk measurable_codeJ).aemeasurable (measurable_codeZ_eval t).aemeasurable
  have h0_t : condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ (xTail x₀ t ω, zNeT ω))
      (fun ω ↦ codeZ ω t) P = 0 := by
    have hmi0 := (mutualInfoRV_eq_zero_iff_indepFun
      ((measurable_codeZ_eval t).prodMk (measurable_codeX_eval t)).aemeasurable
      ((measurable_xTail x₀ t).prodMk hzNeT).aemeasurable).mpr
      ((dCodeInf_indepFun_coord_compl pXZ c x₀ z₀ t (fun _ h ↦ h.ne')
        (fun _ h ↦ h)).comp measurable_id measurable_snd)
    rw [mutualInfoRV_prod_left_eq_add_condMutualInfoRV (P := P)
      (measurable_codeX_eval t).aemeasurable ((measurable_xTail x₀ t).prodMk hzNeT).aemeasurable
      (measurable_codeZ_eval t).aemeasurable, add_eq_zero] at hmi0
    exact hmi0.2
  let φ : ((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓩 → (Fin n → 𝓧) × (Fin n → 𝓩) :=
    fun q ↦ (q.1.1, finPatch t (q.2, q.1.2))
  let ψ : (Fin n → 𝓧) × (Fin n → 𝓩) → ((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓩 :=
    fun r ↦ ((r.1, finMask (· ≠ t) z₀ r.2), r.2 t)
  have h1_eq : ∀ ω, (xTail x₀ t ω, codeZ ω) = φ ((xTail x₀ t ω, zNeT ω), codeZ ω t) := fun ω ↦ by
    dsimp [φ, zNeT]; rw [finPatch_finMask_ne]
  rw [h0_t, zero_add] at hsplit_t
  rw [condMutualInfoRV_cond_congr (P := P) (φ := φ) (ψ := ψ)
    (measurable_codeX_eval t).aemeasurable (measurable_codeM.prodMk measurable_codeJ).aemeasurable
    (((measurable_xTail x₀ t).prodMk hzNeT).prodMk (measurable_codeZ_eval t))
    ((measurable_xTail x₀ t).prodMk measurable_codeZ)
    (by fun_prop) (by fun_prop) h1_eq (fun _ ↦ rfl)]
  exact hle1.trans hsplit_t.le

private lemma ts_rate_bound {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧] [Nonempty 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩] [Nonempty 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} (hn : 1 ≤ n) [NeZero n] {R : ℝ} (hR : 0 ≤ R) (c : DCodeInf 𝓧 𝓩 n R)
    [Nonempty c.𝓙] [Nonempty (Fin (msgCard n R))] (x₀ : 𝓧) (z₀ : 𝓩) :
    let P := dCodeInfLaw pXZ c
    let Q := P.prod (uniformFinMeasure n)
    condMutualInfoRV (tsX : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧)
      (tsV x₀ z₀) tsZ Q ≤ ENNReal.ofReal (R * Real.log 2) := by
  intro P Q
  rw [show (tsX : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧) =
      fun q ↦ codeX q.1 q.2 from rfl,
    show (tsZ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓩) =
      fun q ↦ codeZ q.1 q.2 from rfl,
    condMutualInfoRV_tsV pXZ c x₀ z₀ measurable_codeX_eval measurable_codeZ_eval
      (tsXZ_indepFun_snd pXZ c)]
  let xFrom : ℕ → CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) → (Fin n → 𝓧) :=
    fun k ω ↦ finMask (k ≤ ·.val) x₀ (codeX ω)
  have hxFrom : ∀ k, Measurable (xFrom k) := fun k ↦ (measurable_finMask _ _).comp measurable_codeX
  have hstep : ∀ k (hk : k < n),
      condMutualInfoRV (xFrom k) (fun ω ↦ (codeM ω, codeJ ω)) codeZ P =
        condMutualInfoRV (fun ω ↦ codeX ω ⟨k, hk⟩) (fun ω ↦ (codeM ω, codeJ ω))
          (fun ω ↦ (xTail x₀ ⟨k, hk⟩ ω, codeZ ω)) P +
        condMutualInfoRV (xFrom (k + 1)) (fun ω ↦ (codeM ω, codeJ ω)) codeZ P := by
    intro k hk; let t : Fin n := ⟨k, hk⟩
    have hxNext_eq : xFrom (k + 1) = xTail x₀ t := by
      ext ω i; dsimp [xFrom, xTail, t, finMask]; simp [Fin.lt_def]
    have hm_eq : condMutualInfoRV (fun ω ↦ (codeM ω, codeJ ω)) (xFrom k) codeZ P =
        condMutualInfoRV (fun ω ↦ (codeM ω, codeJ ω))
          (fun ω ↦ (xFrom (k + 1) ω, codeX ω t)) codeZ P := by
      refine condMutualInfoRV_right_congr (measurable_codeM.prodMk measurable_codeJ).aemeasurable
        ((hxFrom (k + 1)).prodMk (measurable_codeX_eval t)).aemeasurable (hxFrom k).aemeasurable
        measurable_codeZ.aemeasurable (φ := fun p ↦ finPatch t (p.2, p.1))
        (ψ := fun p ↦ (finMask (t < ·) x₀ p, p t)) (by fun_prop) (by fun_prop) ?_ ?_
      · intro ω; funext i; dsimp [xFrom, t, finPatch, finMask]
        rcases eq_or_ne i t with rfl | hne
        · simp [t]
        · have hne' : i.val ≠ k := fun h ↦ hne (Fin.ext h)
          split_ifs <;> first | rfl | (exfalso; omega)
      · intro ω; ext1
        · funext i; dsimp [xFrom, t, finMask]
          rcases eq_or_ne i t with rfl | hne
          · simp [t]
          · have hne' : i.val ≠ k := fun h ↦ hne (Fin.ext h)
            simp only [Fin.lt_def]; split_ifs <;> first | rfl | (exfalso; omega)
        · simp [xFrom, t, finMask]
    rw [condMutualInfoRV_comm (hxFrom k).aemeasurable
        (measurable_codeM.prodMk measurable_codeJ).aemeasurable measurable_codeZ.aemeasurable,
      hm_eq, condMutualInfoRV_prod_right_eq_add (P := P)
        (measurable_codeM.prodMk measurable_codeJ).aemeasurable (hxFrom (k + 1)).aemeasurable
        (measurable_codeX_eval t).aemeasurable measurable_codeZ.aemeasurable,
      condMutualInfoRV_comm (measurable_codeM.prodMk measurable_codeJ).aemeasurable
        (hxFrom (k + 1)).aemeasurable measurable_codeZ.aemeasurable,
      condMutualInfoRV_comm (measurable_codeM.prodMk measurable_codeJ).aemeasurable
        (measurable_codeX_eval t).aemeasurable
        ((hxFrom (k + 1)).prodMk measurable_codeZ).aemeasurable, hxNext_eq, add_comm]
  let fTerm : ℕ → ℝ≥0∞ := fun k ↦ if hk : k < n then
    condMutualInfoRV (fun ω ↦ codeX ω ⟨k, hk⟩) (fun ω ↦ (codeM ω, codeJ ω))
      (fun ω ↦ (xTail x₀ ⟨k, hk⟩ ω, codeZ ω)) P else 0
  have hind_sum : ∀ m, m ≤ n → (∑ k ∈ Finset.range m, fTerm k) +
      condMutualInfoRV (xFrom m) (fun ω ↦ (codeM ω, codeJ ω)) codeZ P =
      condMutualInfoRV codeX (fun ω ↦ (codeM ω, codeJ ω)) codeZ P := by
    intro m hm; induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show xFrom 0 = codeX from funext fun ω ↦ funext fun i ↦ by simp [xFrom, finMask]]
    | succ m ih =>
      have hfm : fTerm m = condMutualInfoRV (fun ω ↦ codeX ω ⟨m, hm⟩)
          (fun ω ↦ (codeM ω, codeJ ω)) (fun ω ↦ (xTail x₀ ⟨m, hm⟩ ω, codeZ ω)) P := by
        simp [fTerm, Nat.lt_of_succ_le hm]
      rw [Finset.sum_range_succ, add_assoc, hfm, ← hstep m hm, ih (Nat.le_of_lt hm)]
  have hsum_all : ∑ t : Fin n, condMutualInfoRV (fun ω ↦ codeX ω t) (fun ω ↦ (codeM ω, codeJ ω))
        (fun ω ↦ (xTail x₀ t ω, codeZ ω)) P =
      condMutualInfoRV codeX (fun ω ↦ (codeM ω, codeJ ω)) codeZ P := by
    have hfin := hind_sum n le_rfl
    have hrange_eq : ∑ t : Fin n, condMutualInfoRV (fun ω ↦ codeX ω t)
        (fun ω ↦ (codeM ω, codeJ ω)) (fun ω ↦ (xTail x₀ t ω, codeZ ω)) P =
        ∑ k ∈ Finset.range n, fTerm k := by
      rw [← Fin.sum_univ_eq_sum_range fTerm]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [fTerm, t.isLt]
    rw [show xFrom n = fun _ ↦ (fun _ ↦ x₀) from
        funext fun ω ↦ funext fun i ↦ by simp [xFrom, finMask, not_le.mpr i.isLt],
      condMutualInfoRV_const_left _ (measurable_codeM.prodMk measurable_codeJ).aemeasurable
        measurable_codeZ.aemeasurable, add_zero, ← hrange_eq] at hfin
    exact hfin
  have hrate_MJ : condMutualInfoRV codeX (fun ω ↦ (codeM ω, codeJ ω)) codeZ P ≤
      ENNReal.ofReal ((n : ℝ) * R * Real.log 2) := by
    rw [condMutualInfoRV_right_congr measurable_codeX.aemeasurable
        (measurable_codeJ.prodMk measurable_codeM).aemeasurable
        (measurable_codeM.prodMk measurable_codeJ).aemeasurable measurable_codeZ.aemeasurable
        measurable_swap measurable_swap (fun _ ↦ rfl) (fun _ ↦ rfl),
      condMutualInfoRV_prod_right_eq_add (P := P) measurable_codeX.aemeasurable
        measurable_codeJ.aemeasurable measurable_codeM.aemeasurable measurable_codeZ.aemeasurable]
    have hXJ : condMutualInfoRV codeX codeJ codeZ P = 0 := by
      rw [condMutualInfoRV_comm measurable_codeX.aemeasurable measurable_codeJ.aemeasurable
        measurable_codeZ.aemeasurable]
      exact condMutualInfoRV_eq_zero_of_indepFun measurable_codeJ.aemeasurable
        measurable_codeX.aemeasurable measurable_codeZ.aemeasurable
        (dCodeInf_indepFun_codeXZ_codeJ pXZ c).symm
    rw [hXJ, zero_add]
    have hcard := condMutualInfoRV_le_log_card codeX codeM (fun ω ↦ (codeJ ω, codeZ ω)) P
    rw [Fintype.card_fin] at hcard
    refine hcard.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpos_card : (0 : ℝ) < (msgCard n R : ℝ) := Nat.cast_pos.mpr (pos_msgCard n hR)
    have hle_pow : (msgCard n R : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      rw [msgCard_def]; exact Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
    calc Real.log (msgCard n R)
        ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * R)) := Real.log_le_log hpos_card hle_pow
      _ = (n : ℝ) * R * Real.log 2 := Real.log_rpow zero_lt_two _
  calc (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, condMutualInfoRV (fun ω ↦ codeX ω t)
          (fun ω ↦ (codeM ω, codeJ ω, xTail x₀ t ω, zInit z₀ t ω)) (fun ω ↦ codeZ ω t) P
    _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, condMutualInfoRV (fun ω ↦ codeX ω t)
          (fun ω ↦ (codeM ω, codeJ ω)) (fun ω ↦ (xTail x₀ t ω, codeZ ω)) P := by
        gcongr; exact ts_rate_coord_le pXZ c x₀ z₀ _
    _ = (n : ℝ≥0∞)⁻¹ * condMutualInfoRV codeX (fun ω ↦ (codeM ω, codeJ ω)) codeZ P := by
        rw [hsum_all]
    _ ≤ (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((n : ℝ) * R * Real.log 2) := by gcongr
    _ = ENNReal.ofReal (R * Real.log 2) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show (n : ℝ≥0∞) = ENNReal.ofReal n from (ENNReal.ofReal_natCast n).symm,
          ← ENNReal.ofReal_inv_of_pos hn_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))]
        congr 1; field_simp [hn_pos.ne']

private lemma ts_distortion_eq {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (c : DCodeInf 𝓧 𝓩 n R)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    let P := dCodeInfLaw pXZ c
    let Q := P.prod (uniformFinMeasure n)
    ∫⁻ q : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n,
        ENNReal.ofReal (d (tsX q) (tsY q)) ∂Q =
      ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) ∂P := by
  intro P Q
  have hmeas_q : Measurable fun q : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n ↦
      ENNReal.ofReal (d (tsX q) (tsY q)) :=
    ENNReal.measurable_ofReal.comp (hd.measurable.comp (measurable_tsX.prodMk measurable_tsY))
  have hmeas_t : ∀ t : Fin n, Measurable fun ω : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) ↦
      ENNReal.ofReal (d (codeX ω t) (codeY ω t)) := fun t ↦
    ENNReal.measurable_ofReal.comp (hd.measurable.comp
      ((measurable_codeX_eval t).prodMk (measurable_codeY_eval t)))
  rw [show Q = P.prod (uniformFinMeasure n) from rfl, lintegral_prod_uniformFin P hmeas_q]
  change (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, ∫⁻ ω, ENNReal.ofReal (d (codeX ω t) (codeY ω t)) ∂P = _
  rw [← lintegral_finsetSum Finset.univ (fun t _ ↦ hmeas_t t),
    ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun t _ ↦ hmeas_t t)]
  refine lintegral_congr fun ω ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hd.nonneg (codeX ω t) (codeY ω t)),
    show (n : ℝ≥0∞) = ENNReal.ofReal n from (ENNReal.ofReal_natCast n).symm,
    ← ENNReal.ofReal_inv_of_pos hn_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)), seqDistortion_apply]

end MainStepLemmas

section PublicTheorems

/-- Any $(n, R, \infty)$ D-code ($n \ge 1$, $R \ge 0$) with perfect realism and $n$-letter
expected distortion at most $\Delta$ produces a single-letter witness proving
$(R, \Delta) \in \mathcal{S}_{D,\infty}(p_{X,Z}, d)$. -/
theorem mem_singleLetterRegionDInf_of_dCodeInf {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d)
    {n : ℕ} (hn : 1 ≤ n) {R Δ : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ)
    (c : DCodeInf 𝓧 𝓩 n R)
    (hdist : ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(dCodeInfLaw pXZ c) ≤ ENNReal.ofReal Δ)
    (hperf : (dCodeInfLaw pXZ c).map codeY = Measure.pi fun _ : Fin n ↦ pXZ.fst) :
    (R, Δ) ∈ singleLetterRegionDInf pXZ d := by
  have : NeZero n := ⟨by omega⟩
  let x₀ : 𝓧 := (nonempty_of_isProbabilityMeasure pXZ).some.1
  let z₀ : 𝓩 := (nonempty_of_isProbabilityMeasure pXZ).some.2
  have : Nonempty 𝓧 := ⟨x₀⟩; have : Nonempty 𝓩 := ⟨z₀⟩
  have : Nonempty c.𝓙 := ⟨(nonempty_of_isProbabilityMeasure c.pJ).some⟩
  have : Nonempty (Fin (msgCard n R)) := ⟨⟨0, pos_msgCard n hR⟩⟩
  let 𝒱 : Type u := Fin (msgCard n R) × c.𝓙 × (Fin n → 𝓧) × (Fin n → 𝓩) × Fin n
  let φ : CodeSample 𝓧 𝓩 c.𝓙 n (Fin (msgCard n R)) × Fin n → 𝓧 × 𝓩 × 𝒱 × 𝓧 :=
    fun q ↦ (tsX q, tsZ q, tsV x₀ z₀ q, tsY q)
  have hφ : Measurable φ :=
    measurable_tsX.prodMk (measurable_tsZ.prodMk ((measurable_tsV x₀ z₀).prodMk measurable_tsY))
  let p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧) := ((dCodeInfLaw pXZ c).prod (uniformFinMeasure n)).map φ
  have hp_prob : IsProbabilityMeasure p :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_XZ : p.map (fun q ↦ (slX q, slZ q)) = pXZ := by
    rw [Measure.map_map (measurable_slX.prodMk measurable_slZ) hφ]
    simp only [Function.comp_def, φ, slX_apply, slZ_apply]; exact tsXZ_map_eq pXZ c
  have hmap_Y : p.map slY = pXZ.fst := by
    rw [Measure.map_map measurable_slY hφ]
    simp only [Function.comp_def, φ, slY_apply]; exact tsY_map_eq pXZ c hperf
  have hmarkov_ZXV : slZ ⟂ᵢ[slX, measurable_slX; p] slV := by
    refine (condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero p).mpr ?_
    rw [condMutualInfoRV_map hφ measurable_slZ measurable_slV measurable_slX]
    simp only [Function.comp_def, φ, slZ_apply, slV_apply, slX_apply]
    exact ts_markov_ZXV pXZ c x₀ z₀
  have hmarkov_XZVY :
      slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY := by
    refine (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p).mpr ?_
    rw [condMutualInfoRV_map hφ measurable_slX measurable_slY
      (measurable_slZ.prodMk measurable_slV)]
    simp only [Function.comp_def, φ, slX_apply, slY_apply, slZ_apply, slV_apply]
    exact ts_markov_XZVY pXZ c x₀ z₀
  have hmi_ZV : mutualInfoRV slZ slV p ≠ ∞ := by
    rw [mutualInfoRV_def, Measure.map_map (measurable_slZ.prodMk measurable_slV) hφ]
    simp only [Function.comp_def, φ, slZ_apply, slV_apply, ← mutualInfoRV_def]
    exact ts_mutualInfo_ZV_ne_top pXZ c x₀ z₀
  have hrate : condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (R * Real.log 2) := by
    rw [condMutualInfoRV_map hφ measurable_slX measurable_slV measurable_slZ]
    simp only [Function.comp_def, φ, slX_apply, slV_apply, slZ_apply]
    exact ts_rate_bound pXZ hn hR c x₀ z₀
  have hdist_p : ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ := by
    have hmg : Measurable fun q : 𝓧 × 𝓩 × 𝒱 × 𝓧 ↦ ENNReal.ofReal (d (slX q) (slY q)) :=
      ENNReal.measurable_ofReal.comp (hd.measurable.comp (measurable_slX.prodMk measurable_slY))
    rw [lintegral_map hmg hφ]; simp only [φ, slX_apply, slY_apply]
    exact (ts_distortion_eq pXZ hn c hd).trans_le hdist
  rw [mem_singleLetterRegionDInf_iff]
  exact ⟨hR, hΔ, 𝒱, inferInstance, inferInstance, inferInstance, inferInstance, p,
    (inSingleLetterDomainD_iff).mpr ⟨hp_prob, hmap_XZ, hmap_Y, hmarkov_ZXV, hmarkov_XZVY, hmi_ZV⟩,
    hrate, hdist_p⟩

/-- Converse inclusion for perfect realism with infinite common randomness:
$\mathcal{A}_{D,\infty,\mathrm{perf}}(p_{X,Z}, d) \subseteq
\overline{\mathcal{S}_{D,\infty}(p_{X,Z}, d)}$. -/
theorem achievableSetDInfPerfect_subset_closure_singleLetterRegionDInf {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    achievableSetDInfPerfect pXZ d ⊆ closure (singleLetterRegionDInf pXZ d) := by
  rintro ⟨R, Δ⟩ hr
  rw [mem_achievableSetDInfPerfect_iff, isDInfAchievablePerfect_iff] at hr
  rcases hr with ⟨hR, hΔ, c, hdist, N, hperf⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hlt : Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(dCodeInfLaw pXZ (c n))) Filter.atTop < ENNReal.ofReal (Δ + δ / 2) :=
    hdist.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  obtain ⟨n, hn1, hnN, hdn⟩ := ((Filter.eventually_ge_atTop 1).and
    ((Filter.eventually_ge_atTop N).and (Filter.eventually_lt_of_limsup_lt hlt))).exists
  refine ⟨(R, Δ + δ / 2), mem_singleLetterRegionDInf_of_dCodeInf pXZ hd hn1 hR (by linarith)
    (c n) hdn.le (hperf n hnN), ?_⟩
  rw [Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, abs_of_neg (by linarith : Δ - (Δ + δ / 2) < 0)]
  simp only [max_eq_right (by linarith : (0 : ℝ) ≤ -(Δ - (Δ + δ / 2)))]; linarith

/-- Closure converse inclusion for perfect realism with infinite common randomness:
$\overline{\mathcal{A}_{D,\infty,\mathrm{perf}}(p_{X,Z}, d)} \subseteq
\overline{\mathcal{S}_{D,\infty}(p_{X,Z}, d)}$. -/
theorem closure_achievableSetDInfPerfect_subset_closure_singleLetterRegionDInf {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    closure (achievableSetDInfPerfect pXZ d) ⊆ closure (singleLetterRegionDInf pXZ d) :=
  closure_minimal (achievableSetDInfPerfect_subset_closure_singleLetterRegionDInf pXZ hd)
    isClosed_closure

end PublicTheorems

end Papers.arxiv_2305_13116
