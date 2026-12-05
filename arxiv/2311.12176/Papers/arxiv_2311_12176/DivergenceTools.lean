module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.InformationTheory.KullbackLeibler.SubSigma
public import Papers.arxiv_2311_12176.Model

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Bretagnolle–Huber and Stopped Relative Entropy Decomposition

This module formalizes the Bretagnolle–Huber testing bounds, the finite-horizon relative entropy
chain rule for causal policies, the general cylinder supremum identity for `klDiv` on sequence
spaces (requiring zero topological or countability assumptions on the step space), and the
stopped relative entropy decomposition lemma (Lattimore Lemma 15.1, eq. `(464)`).

## Main declarations

* `Papers.«arxiv-2311.12176».bretagnolle_huber`,
  `Papers.«arxiv-2311.12176».bretagnolle_huber_uncond`,
  `Papers.«arxiv-2311.12176».ofReal_neg_log_two_mul_le_klDiv`: two-point hypothesis testing lower
  bounds for `InformationTheory.klDiv`.
* `Papers.«arxiv-2311.12176».klDiv_eq_sum_restrict_of_partition`: finite measurable partition
  additivity for `klDiv`.
* `Papers.«arxiv-2311.12176».klDiv_trajLaw_frestrictLe`: finite-horizon relative entropy
  decomposition along causal trajectories `trajLaw`.
* `Papers.«arxiv-2311.12176».klDiv_eq_iSup_map_frestrictLe`: cylinder supremum identity
  `klDiv P Q = ⨆ n, klDiv (P.map (frestrictLe n)) (Q.map (frestrictLe n))` on `ℕ → α`.
* `Papers.«arxiv-2311.12176».klDiv_trajLaw_eq_sum_stoppedArmPulls`,
  `Papers.«arxiv-2311.12176».toReal_klDiv_trajLaw_eq_sum_stoppedArmPulls`: exact stopped
  relative entropy decomposition `(464)` under `ν 0 = ν' 0`.

## Source correspondence

* `\label{sec:math_tool}` (`(453)–(466)`): Bretagnolle–Huber inequality (`Lemma 1`, `(456)`) and
  relative entropy decomposition lemma (`(464)`).
-/

@[expose] public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section BretagnolleHuber

/-- **Bretagnolle–Huber inequality** (`(456)`): for probability measures `P, Q` with finite
`klDiv P Q` and any measurable event `E`,
`2⁻¹ * Real.exp (-(klDiv P Q).toReal) ≤ P.real Eᶜ + Q.real E`. -/
theorem bretagnolle_huber {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set α}
    (hE : MeasurableSet E) (hfin : klDiv P Q ≠ ∞) :
    2⁻¹ * Real.exp (-(klDiv P Q).toReal) ≤ P.real Eᶜ + Q.real E :=
  half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add hfin hE

/-- Unconditional form of Bretagnolle–Huber handling `klDiv P Q = ∞` as `0`. -/
theorem bretagnolle_huber_uncond {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set α}
    (hE : MeasurableSet E) :
    (if klDiv P Q = ∞ then (0 : ℝ) else 2⁻¹ * Real.exp (-(klDiv P Q).toReal)) ≤
      P.real Eᶜ + Q.real E := by
  by_cases hfin : klDiv P Q = ∞
  · simp [hfin, add_nonneg measureReal_nonneg measureReal_nonneg]
  · simp [hfin, bretagnolle_huber hE hfin]

/-- Logarithmic Bretagnolle–Huber corollary: if `P.real Eᶜ + Q.real E ≤ c` for `0 < c`, then
`ENNReal.ofReal (-Real.log (2 * c)) ≤ klDiv P Q`. Used in `(1267)` with `c = 2 * δ`. -/
theorem ofReal_neg_log_two_mul_le_klDiv {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set α}
    (hE : MeasurableSet E) {c : ℝ} (hc : 0 < c) (hle : P.real Eᶜ + Q.real E ≤ c) :
    ENNReal.ofReal (-Real.log (2 * c)) ≤ klDiv P Q := by
  by_cases hfin : klDiv P Q = ∞
  · simp [hfin]
  · have hbh : 2⁻¹ * Real.exp (-(klDiv P Q).toReal) ≤ c :=
      (bretagnolle_huber hE hfin).trans hle
    have hexp : Real.exp (-(klDiv P Q).toReal) ≤ 2 * c := by linarith
    have hlog : -(klDiv P Q).toReal ≤ Real.log (2 * c) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr hexp
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr (by linarith)

end BretagnolleHuber

section RelativeEntropyDecomposition

private lemma rnDeriv_restrict_both {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {S : Set α} (hS : MeasurableSet S) :
    (μ.restrict S).rnDeriv (ν.restrict S) =ᵐ[ν.restrict S] μ.rnDeriv ν := by
  have hwd : (ν.restrict S).withDensity (μ.rnDeriv ν) = μ.restrict S := by
    ext A hA
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA,
      ← withDensity_apply _ (hA.inter hS), Measure.withDensity_rnDeriv_eq μ ν hμν,
      Measure.restrict_apply hA]
  have hrn := Measure.rnDeriv_withDensity (ν.restrict S) (Measure.measurable_rnDeriv μ ν)
  rwa [hwd] at hrn

/-- Exact finite-partition additivity of `klDiv`: for any finite measurable partition `E`,
`klDiv μ ν = ∑ i, klDiv (μ.restrict (E i)) (ν.restrict (E i))`. -/
theorem klDiv_eq_sum_restrict_of_partition {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (E : ι → Set α) (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ∑ i : ι, klDiv (μ.restrict (E i)) (ν.restrict (E i)) := by
  classical
  by_cases hμν : μ ≪ ν
  · have h_ac : ∀ i, μ.restrict (E i) ≪ ν.restrict (E i) := fun i ↦ hμν.restrict (E i)
    rw [klDiv_eq_lintegral_klFun_of_ac hμν]
    have hterm : ∀ i : ι,
        klDiv (μ.restrict (E i)) (ν.restrict (E i)) =
          ∫⁻ a in E i, ENNReal.ofReal (klFun (μ.rnDeriv ν a).toReal) ∂ν := fun i ↦ by
      rw [klDiv_eq_lintegral_klFun_of_ac (h_ac i)]
      refine lintegral_congr_ae ?_
      filter_upwards [rnDeriv_restrict_both hμν (hEm i)] with a ha
      rw [ha]
    simp_rw [hterm]
    calc (∫⁻ a, ENNReal.ofReal (klFun (μ.rnDeriv ν a).toReal) ∂ν)
        = ∫⁻ a in ⋃ i, E i, ENNReal.ofReal (klFun (μ.rnDeriv ν a).toReal) ∂ν := by
            rw [hEu, setLIntegral_univ]
      _ = ∑' i : ι, ∫⁻ a in E i, ENNReal.ofReal (klFun (μ.rnDeriv ν a).toReal) ∂ν :=
            lintegral_iUnion hEm hEd _
      _ = ∑ i : ι, ∫⁻ a in E i, ENNReal.ofReal (klFun (μ.rnDeriv ν a).toReal) ∂ν :=
            tsum_fintype _
  · rw [klDiv_of_not_ac hμν, eq_comm]
    by_contra hne
    have h_all : ∀ i : ι, klDiv (μ.restrict (E i)) (ν.restrict (E i)) ≠ ∞ := by
      intro i hi
      apply hne
      exact ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, hi⟩
    have h_ac : ∀ i : ι, μ.restrict (E i) ≪ ν.restrict (E i) :=
      fun i ↦ (klDiv_ne_top_iff.mp (h_all i)).1
    apply hμν
    intro s hs_null
    have h_parts : ∀ i : ι, μ (s ∩ E i) = 0 := fun i ↦ by
      obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hs_null
      have hν_res : (ν.restrict (E i)) t = 0 := by
        rw [Measure.restrict_apply ht_meas]
        exact measure_mono_null Set.inter_subset_left ht_null
      have hμ_res : (μ.restrict (E i)) t = 0 := h_ac i hν_res
      rw [Measure.restrict_apply ht_meas] at hμ_res
      exact measure_mono_null (Set.inter_subset_inter_left (E i) hst) hμ_res
    have hs_eq : s = ⋃ i : ι, (s ∩ E i) := by
      rw [← Set.inter_iUnion, hEu, Set.inter_univ]
    have h_le : μ s ≤ ∑ i : ι, μ (s ∩ E i) := by
      conv_lhs => rw [hs_eq]
      exact (measure_iUnion_le _).trans (by rw [tsum_fintype])
    simp only [h_parts, Finset.sum_const_zero, nonpos_iff_eq_zero] at h_le
    exact h_le

private def mkArmKernel {β : Type*} [MeasurableSpace β] {K : ℕ}
    (κ : Fin (K + 1) → Measure β) : Kernel (Fin (K + 1)) β where
  toFun := κ
  measurable' := measurable_of_finite κ

private lemma mkArmKernel_apply {β : Type*} [MeasurableSpace β] {K : ℕ}
    (κ : Fin (K + 1) → Measure β) (x : Fin (K + 1)) :
    mkArmKernel κ x = κ x :=
  rfl

private instance instIsMarkovKernelMkArmKernel {β : Type*} [MeasurableSpace β] {K : ℕ}
    (κ : Fin (K + 1) → Measure β) [∀ x, IsProbabilityMeasure (κ x)] :
    IsMarkovKernel (mkArmKernel κ) :=
  ⟨fun x ↦ by rw [mkArmKernel_apply]; infer_instance⟩

private lemma compProd_comap_snd_restrict_eq_prod {γ β : Type*} {K : ℕ}
    [MeasurableSpace γ] [MeasurableSpace β]
    (ρ : Measure (γ × Fin (K + 1))) [IsFiniteMeasure ρ]
    (κ : Fin (K + 1) → Measure β) [∀ x, IsProbabilityMeasure (κ x)] (x : Fin (K + 1)) :
    (ρ ⊗ₘ ((mkArmKernel κ).comap Prod.snd measurable_snd)).restrict
        {p : (γ × Fin (K + 1)) × β | p.1.2 = x} =
      (ρ.restrict {q : γ × Fin (K + 1) | q.2 = x}).prod (κ x) := by
  let E : Set ((γ × Fin (K + 1)) × β) := {p | p.1.2 = x}
  let Ex : Set (γ × Fin (K + 1)) := {q | q.2 = x}
  have hE : MeasurableSet E := (measurable_snd.comp measurable_fst) (measurableSet_singleton x)
  have hEx : MeasurableSet Ex := measurable_snd (measurableSet_singleton x)
  ext s hs
  rw [Measure.restrict_apply hs, Measure.compProd_apply (hs.inter hE), Measure.prod_apply hs]
  trans ∫⁻ q : γ × Fin (K + 1), Ex.indicator (fun q ↦ (κ x) (Prod.mk q ⁻¹' s)) q ∂ρ
  · refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_)
    change (κ q.2) (Prod.mk q ⁻¹' (s ∩ E)) = Ex.indicator (fun q ↦ (κ x) (Prod.mk q ⁻¹' s)) q
    by_cases hq : q ∈ Ex
    · have hqx : q.2 = x := hq
      have hpre : Prod.mk q ⁻¹' (s ∩ E) = Prod.mk q ⁻¹' s := by
        ext b
        simp [E, hqx]
      rw [Set.indicator_of_mem hq, hqx, hpre]
    · have hqx : q.2 ≠ x := hq
      have hemp : Prod.mk q ⁻¹' (s ∩ E) = ∅ := by
        ext b
        simp [E, hqx]
      rw [Set.indicator_of_notMem hq, hemp, measure_empty]
  · exact lintegral_indicator hEx (fun q ↦ (κ x) (Prod.mk q ⁻¹' s))

private lemma klDiv_compProd_snd_kernel {γ β : Type*} {K : ℕ}
    [MeasurableSpace γ] [MeasurableSpace β]
    (ρ : Measure (γ × Fin (K + 1))) [IsFiniteMeasure ρ]
    (κ η : Fin (K + 1) → Measure β)
    [∀ x, IsProbabilityMeasure (κ x)] [∀ x, IsProbabilityMeasure (η x)] :
    klDiv
        (ρ ⊗ₘ ((mkArmKernel κ).comap Prod.snd measurable_snd))
        (ρ ⊗ₘ ((mkArmKernel η).comap Prod.snd measurable_snd)) =
      ∑ x : Fin (K + 1), ρ {q | q.2 = x} * klDiv (κ x) (η x) := by
  let E : Fin (K + 1) → Set ((γ × Fin (K + 1)) × β) := fun x ↦ {p | p.1.2 = x}
  have hEm : ∀ x, MeasurableSet (E x) := fun x ↦
    (measurable_snd.comp measurable_fst) (measurableSet_singleton x)
  have hEd : Pairwise (Disjoint on E) := fun x y hxy ↦ Set.disjoint_left.mpr fun p hx hy ↦
    hxy (hx.symm.trans hy)
  have hEu : (⋃ x : Fin (K + 1), E x) = Set.univ := by
    ext p; simp [E]
  rw [klDiv_eq_sum_restrict_of_partition E hEm hEd hEu]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [compProd_comap_snd_restrict_eq_prod ρ κ x,
    compProd_comap_snd_restrict_eq_prod ρ η x,
    TauCeti.klDiv_prod_prod_eq_add (by simp), measure_univ, one_mul]
  have hzero : ∀ b, (ρ.restrict {q : γ × Fin (K + 1) | q.2 = x}) Set.univ * b =
      ρ {q : γ × Fin (K + 1) | q.2 = x} * b := fun b ↦ by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hself : klDiv (ρ.restrict {q : γ × Fin (K + 1) | q.2 = x})
      (ρ.restrict {q : γ × Fin (K + 1) | q.2 = x}) = 0 := klDiv_self _
  rw [hself, zero_add, hzero]

private lemma map_prodAssoc_compProd_stepKernel {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (r : ℕ) :
    (((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ stepKernel π ν q r).map
        (MeasurableEquiv.prodAssoc
          (α := Iic r → StepCoord K 𝒴 𝒵) (β := Fin (K + 1)) (γ := 𝒴 × 𝒵)).symm =
      ((((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ
          ((π.effectiveCtrl r).comap (alicePrefix r) (measurable_alicePrefix r))) ⊗ₘ
        ((obsKernel ν q).comap Prod.snd measurable_snd)) := by
  let e := MeasurableEquiv.prodAssoc
    (α := Iic r → StepCoord K 𝒴 𝒵) (β := Fin (K + 1)) (γ := 𝒴 × 𝒵)
  let ctrl : Kernel (Iic r → StepCoord K 𝒴 𝒵) (Fin (K + 1)) :=
    (π.effectiveCtrl r).comap (alicePrefix r) (measurable_alicePrefix r)
  let obs : Kernel ((Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1)) (𝒴 × 𝒵) :=
    (obsKernel ν q).comap Prod.snd measurable_snd
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs,
    Measure.compProd_apply (e.symm.measurable hs),
    Measure.compProd_apply hs, Measure.lintegral_compProd]
  · refine lintegral_congr_ae (ae_of_all _ fun h ↦ ?_)
    change (stepKernel π ν q r h) (Prod.mk h ⁻¹' (e.symm ⁻¹' s)) =
      ∫⁻ x : Fin (K + 1), obs (h, x) (Prod.mk (h, x) ⁻¹' s) ∂(ctrl h)
    rw [stepKernel_def]
    change (ctrl ⊗ₖ obs) h (Prod.mk h ⁻¹' (e.symm ⁻¹' s)) = _
    rw [Kernel.compProd_apply (measurable_prodMk_left (e.symm.measurable hs))]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    congr 1
  · exact Kernel.measurable_kernel_prodMk_left hs

/-- Initial-round action marginal `(trajLaw π ν q) {ω | (ω 0).1 = x} = π.initCtrl {x}`. -/
lemma trajLaw_action_prob_eq_init {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (x : Fin (K + 1)) :
    (trajLaw π ν q) {ω | (ω 0).1 = x} = π.initCtrl {x} := by
  let S : Set (Iic 0 → StepCoord K 𝒴 𝒵) :=
    {h | (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = x}
  have hS_meas : MeasurableSet S :=
    (measurable_fst.comp (measurable_pi_apply _)) (measurableSet_singleton x)
  have hpre : {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω 0).1 = x} = frestrictLe 0 ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (measurable_frestrictLe 0) hS_meas, trajLaw_map_frestrictLe_zero,
    Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable hS_meas,
    initStepMeasure_def, Measure.compProd_apply]
  · have h_ind : (fun a : Fin (K + 1) ↦
        (obsKernel ν q a) (Prod.mk a ⁻¹'
          ((MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm ⁻¹' S))) =
        Set.indicator {x} (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext a
      by_cases ha : a = x
      · subst ha
        have huniv : Prod.mk a ⁻¹'
            ((MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm ⁻¹' S) =
            Set.univ := by ext yz; simp [S]
        rw [huniv, measure_univ, Set.indicator_of_mem (Set.mem_singleton _)]
      · have hemp : Prod.mk a ⁻¹'
            ((MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm ⁻¹' S) =
            ∅ := by ext yz; simp [S, ha]
        rw [hemp, measure_empty, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ha)]
    rw [h_ind, lintegral_indicator (measurableSet_singleton x), setLIntegral_const, one_mul]
  · exact (MeasurableEquiv.piUnique _).symm.measurable hS_meas

/-- Action marginal at round `r + 1` expressed via the prefix control kernel. -/
lemma trajLaw_action_prob_eq_step {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    (r : ℕ) (x : Fin (K + 1)) :
    (trajLaw π ν q) {ω | (ω (r + 1)).1 = x} =
      (((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ
          ((π.effectiveCtrl r).comap (alicePrefix r) (measurable_alicePrefix r)))
        {p | p.2 = x} := by
  let S : Set (StepCoord K 𝒴 𝒵) := {s | s.1 = x}
  have hS : MeasurableSet S := measurable_fst (measurableSet_singleton x)
  let e := MeasurableEquiv.prodAssoc
    (α := Iic r → StepCoord K 𝒴 𝒵) (β := Fin (K + 1)) (γ := 𝒴 × 𝒵)
  let T : Set (((Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1)) × (𝒴 × 𝒵)) :=
    {p | p.1.2 = x}
  have hT : MeasurableSet T := (measurable_snd.comp measurable_fst) (measurableSet_singleton x)
  have hpre1 : {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω (r + 1)).1 = x} =
      (fun ω ↦ (frestrictLe r ω, ω (r + 1))) ⁻¹' (Set.univ ×ˢ S) := by
    ext ω; simp [S]
  have hmeas1 : Measurable (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe r ω, ω (r + 1))) :=
    (measurable_frestrictLe r).prodMk (measurable_pi_apply (r + 1))
  have hT_pre : e.symm ⁻¹' T = Set.univ ×ˢ S := by
    ext ⟨h, s⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    rfl
  rw [hpre1, ← Measure.map_apply hmeas1 (MeasurableSet.univ.prod hS), trajLaw_def,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, ← trajLaw_def,
    ← hT_pre, ← Measure.map_apply e.symm.measurable hT, map_prodAssoc_compProd_stepKernel]
  rw [Measure.compProd_apply hT]
  trans ∫⁻ p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1),
      ({p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p ∂(((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ
          ((π.effectiveCtrl r).comap (alicePrefix r) (measurable_alicePrefix r)))
  · refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change (obsKernel ν q p.2) (Prod.mk p ⁻¹' T) =
      ({p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x}).indicator (fun _ ↦ 1) p
    by_cases hp : p.2 = x
    · have hp' : p ∈ {p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x} := hp
      have huniv : Prod.mk p ⁻¹' T = Set.univ := by ext yz; simp [T, hp]
      rw [Set.indicator_of_mem hp', huniv, measure_univ]
    · have hp' : p ∉ {p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x} := hp
      have hemp : Prod.mk p ⁻¹' T = ∅ := by ext yz; simp [T, hp]
      rw [Set.indicator_of_notMem hp', hemp, measure_empty]
  · have hset : MeasurableSet {p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x} :=
      measurable_snd (measurableSet_singleton x)
    rw [lintegral_indicator hset, setLIntegral_const, one_mul]

/-- Measurability of `armCount x t`. -/
@[fun_prop]
lemma measurable_armCount {K : ℕ} {𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] (x : Fin (K + 1)) (t : ℕ) :
    Measurable (armCount (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) x t) := by
  have heq : armCount (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) x t =
      fun ω ↦ ∑ i ∈ Finset.range t, if (ω i).1 = x then 1 else 0 :=
    funext fun ω ↦ armCount_def x t ω
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact Measurable.ite ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x))
    measurable_const measurable_const

/-- Invariance of `klDiv` under a measurable equivalence. -/
lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  have hle := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id, Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id] at hle

/-- **Finite-horizon relative entropy decomposition lemma**: for any causal policy `π`, any
horizon `n : ℕ`, and any arm distributions `(ν, q)` and `(ν', q')`,
`klDiv ((trajLaw π ν q).map (frestrictLe n)) ((trajLaw π ν' q').map (frestrictLe n))` equals
`∑ x, (∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q) *`
`(klDiv (ν x) (ν' x) + klDiv (q x) (q' x))`. -/
theorem klDiv_trajLaw_frestrictLe {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν ν' : Fin (K + 1) → Measure 𝒴)
    (q q' : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (ν' x)]
    [∀ x, IsProbabilityMeasure (q x)] [∀ x, IsProbabilityMeasure (q' x)] (n : ℕ) :
    klDiv ((trajLaw π ν q).map (frestrictLe n)) ((trajLaw π ν' q').map (frestrictLe n)) =
      ∑ x : Fin (K + 1),
        (∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q) *
          (klDiv (ν x) (ν' x) + klDiv (q x) (q' x)) := by
  induction n with
  | zero =>
    rw [trajLaw_map_frestrictLe_zero, trajLaw_map_frestrictLe_zero, klDiv_map_equiv]
    rw [initStepMeasure_def, initStepMeasure_def]
    have hkl : klDiv (π.initCtrl ⊗ₘ obsKernel ν q) (π.initCtrl ⊗ₘ obsKernel ν' q') =
        ∑ x : Fin (K + 1), π.initCtrl {x} * (klDiv (ν x) (ν' x) + klDiv (q x) (q' x)) := by
      rw [TauCeti.klDiv_compProd_right, lintegral_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_comm, obsKernel_apply, obsKernel_apply, TauCeti.klDiv_prod_prod]
    rw [hkl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    have harm1 : (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (armCount x 1 ω : ℝ≥0∞)) =
        ({ω : ℕ → StepCoord K 𝒴 𝒵 | (ω 0).1 = x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω
      by_cases hω : (ω 0).1 = x
      · rw [Set.indicator_of_mem hω, armCount_def, Finset.sum_range_one]
        simp only [hω, ↓reduceIte, Nat.cast_one]
      · rw [Set.indicator_of_notMem hω, armCount_def, Finset.sum_range_one]
        simp only [hω, ↓reduceIte, Nat.cast_zero]
    have hset : MeasurableSet {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω 0).1 = x} :=
      (measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton x)
    rw [harm1, lintegral_indicator hset, setLIntegral_const, one_mul, trajLaw_action_prob_eq_init]
  | succ r ih =>
    let e₂ := (MeasurableEquiv.prodAssoc
      (α := Iic r → StepCoord K 𝒴 𝒵) (β := Fin (K + 1)) (γ := 𝒴 × 𝒵)).symm
    let ctrl : Kernel (Iic r → StepCoord K 𝒴 𝒵) (Fin (K + 1)) :=
      (π.effectiveCtrl r).comap (alicePrefix r) (measurable_alicePrefix r)
    rw [trajLaw_map_frestrictLe_succ, trajLaw_map_frestrictLe_succ, klDiv_map_equiv,
      ← klDiv_map_equiv _ _ e₂, map_prodAssoc_compProd_stepKernel,
      map_prodAssoc_compProd_stepKernel]
    have hchain :
        klDiv
            ((((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ ctrl) ⊗ₘ
              ((obsKernel ν q).comap Prod.snd measurable_snd))
            ((((trajLaw π ν' q').map (frestrictLe r)) ⊗ₘ ctrl) ⊗ₘ
              ((obsKernel ν' q').comap Prod.snd measurable_snd)) =
          klDiv (((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ ctrl)
              (((trajLaw π ν' q').map (frestrictLe r)) ⊗ₘ ctrl) +
            klDiv
              ((((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ ctrl) ⊗ₘ
                ((obsKernel ν q).comap Prod.snd measurable_snd))
              ((((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ ctrl) ⊗ₘ
                ((obsKernel ν' q').comap Prod.snd measurable_snd)) :=
      klDiv_compProd_eq_add _ _ _ _
    rw [hchain, klDiv_compProd_left]
    have hobs :
        klDiv
            ((((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ ctrl) ⊗ₘ
              ((obsKernel ν q).comap Prod.snd measurable_snd))
            ((((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ ctrl) ⊗ₘ
              ((obsKernel ν' q').comap Prod.snd measurable_snd)) =
          ∑ x : Fin (K + 1), (trajLaw π ν q) {ω | (ω (r + 1)).1 = x} *
            (klDiv (ν x) (ν' x) + klDiv (q x) (q' x)) := by
      have hobs1 : obsKernel ν q = mkArmKernel (fun x ↦ (ν x).prod (q x)) := by
        ext1 x; rfl
      have hobs2 : obsKernel ν' q' = mkArmKernel (fun x ↦ (ν' x).prod (q' x)) := by
        ext1 x; rfl
      rw [hobs1, hobs2, klDiv_compProd_snd_kernel]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [trajLaw_action_prob_eq_step π ν q r x, TauCeti.klDiv_prod_prod]
    rw [ih, hobs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← add_mul]
    congr 1
    have harm_succ :
        (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (armCount x (r + 2) ω : ℝ≥0∞)) =
          fun ω ↦ (armCount x (r + 1) ω : ℝ≥0∞) +
            ({ω : ℕ → StepCoord K 𝒴 𝒵 | (ω (r + 1)).1 = x}).indicator (fun _ ↦ 1) ω := by
      ext ω
      rw [armCount_def, armCount_def, Finset.sum_range_succ, Nat.cast_add]
      congr 1
      by_cases hω : (ω (r + 1)).1 = x <;> simp [hω]
    have hm_succ : Measurable fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (armCount x (r + 1) ω : ℝ≥0∞) :=
      measurable_from_top.comp (measurable_armCount x (r + 1))
    rw [harm_succ, lintegral_add_left hm_succ]
    congr 1
    have hset : MeasurableSet {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω (r + 1)).1 = x} :=
      (measurable_fst.comp (measurable_pi_apply (r + 1))) (measurableSet_singleton x)
    rw [lintegral_indicator hset, setLIntegral_const, one_mul]

section CylinderLimit

private lemma pi_eq_iSup_comap_frestrictLe {α : Type*} (mα : MeasurableSpace α) :
    (@MeasurableSpace.pi ℕ (fun _ : ℕ ↦ α) (fun _ ↦ mα)) =
      ⨆ n : ℕ, MeasurableSpace.comap (frestrictLe (π := fun _ : ℕ ↦ α) n)
        (@MeasurableSpace.pi (Iic n) (fun _ : Iic n ↦ α) (fun _ ↦ mα)) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ ?_
    have heval : (fun b : ℕ → α ↦ b k) =
        (fun h : Iic k → α ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) ∘
          frestrictLe (π := fun _ : ℕ ↦ α) k := rfl
    rw [heval, ← MeasurableSpace.comap_comp]
    refine le_trans (MeasurableSpace.comap_mono ?_) (le_iSup (fun n : ℕ ↦
      MeasurableSpace.comap (frestrictLe (π := fun _ : ℕ ↦ α) n)
        (@MeasurableSpace.pi (Iic n) (fun _ : Iic n ↦ α) (fun _ ↦ mα))) k)
    exact le_iSup (fun i : Iic k ↦ MeasurableSpace.comap (fun h : Iic k → α ↦ h i) mα)
      ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  · exact iSup_le fun n ↦ (measurable_frestrictLe (X := fun _ : ℕ ↦ α) n).comap_le

private lemma exists_cylinder_symmDiff_le {α : Type*} [MeasurableSpace α]
    (ρ : Measure (ℕ → α)) [IsFiniteMeasure ρ] {s : Set (ℕ → α)} (hs : MeasurableSet s)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (n : ℕ) (A : Set (Iic n → α)), MeasurableSet A ∧
      ρ (symmDiff s (frestrictLe n ⁻¹' A)) ≤ ε := by
  let m : ℕ → MeasurableSpace (ℕ → α) := fun n ↦
    MeasurableSpace.comap (frestrictLe (π := fun _ : ℕ ↦ α) n) inferInstance
  have hm_mono : Monotone m := fun i j hij ↦ by
    have hfac : frestrictLe (π := fun _ : ℕ ↦ α) i =
        frestrictLe₂ (π := fun _ ↦ α) hij ∘ frestrictLe (π := fun _ : ℕ ↦ α) j := by
      funext ω ⟨k, hk⟩
      rfl
    dsimp only [m]
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_frestrictLe₂ hij).comap_le
  let 𝒜 : Set (Set (ℕ → α)) := ⋃ n : ℕ, {t | MeasurableSet[m n] t}
  have hgen : MeasurableSpace.pi = MeasurableSpace.generateFrom 𝒜 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [pi_eq_iSup_comap_frestrictLe]
      refine iSup_le fun n t ht ↦ MeasurableSpace.measurableSet_generateFrom ?_
      exact Set.mem_iUnion.mpr ⟨n, ht⟩
    · intro t ht
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
      exact (measurable_frestrictLe n).comap_le t hn
  have hpi : IsPiSystem 𝒜 := by
    intro s₁ hs₁ s₂ hs₂ _
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hs₁
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hs₂
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact (hm_mono (le_max_left _ _) _ hn₁).inter (hm_mono (le_max_right _ _) _ hn₂)
  let P : (t : Set (ℕ → α)) → MeasurableSet t → Prop := fun t _ ↦
    ∀ δ : ℝ≥0, 0 < δ → ∃ n : ℕ, ∃ B : Set (ℕ → α), MeasurableSet[m n] B ∧
      ρ (symmDiff t B) ≤ δ
  have h_res : P s hs := by
    refine MeasurableSpace.induction_on_inter (C := P) hgen hpi ?_ ?_ ?_ ?_ s hs
    · intro δ _
      exact ⟨0, ∅, @MeasurableSet.empty _ (m 0), by simp⟩
    · intro t ht δ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
      exact ⟨n, t, hn, by simp⟩
    · intro t ht ih δ hδ
      obtain ⟨n, B, hBm, hB⟩ := ih δ hδ
      refine ⟨n, Bᶜ, MeasurableSet.compl (m := m n) hBm, ?_⟩
      have hsymm : symmDiff tᶜ Bᶜ = symmDiff t B := by
        ext ω; simp [Set.mem_symmDiff]
      rwa [hsymm]
    · intro f hf_disj hf_meas ih δ hδ
      let T : ℕ → Set (ℕ → α) := fun N ↦ ⋃ i : {i : ℕ // N ≤ i}, f i.1
      have hT_meas : ∀ N, MeasurableSet (T N) := fun N ↦
        MeasurableSet.iUnion fun i ↦ hf_meas i.1
      have hT_anti : Antitone T := fun m n hmn ↦
        Set.iUnion_subset fun ⟨i, hi⟩ ↦
          Set.subset_iUnion (fun j : {j : ℕ // m ≤ j} ↦ f j.1) ⟨i, hmn.trans hi⟩
      have hT_inter : (⋂ N, T N) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        by_contra h
        push Not at h
        obtain ⟨⟨i₀, _⟩, hi₀⟩ := Set.mem_iUnion.mp (h 0)
        obtain ⟨⟨i₁, hi₁_ge⟩, hi₁⟩ := Set.mem_iUnion.mp (h (i₀ + 1))
        have hne : i₀ ≠ i₁ := by omega
        exact (hf_disj hne).le_bot ⟨hi₀, hi₁⟩
      have htend : Tendsto (fun N : ℕ ↦ ρ (T N)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (fun N ↦ (hT_meas N).nullMeasurableSet) hT_anti
          ⟨0, measure_ne_top ρ _⟩
        rwa [hT_inter, measure_empty] at h
      have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 :=
        ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hδ.ne') ENNReal.ofNat_ne_top
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ2)).exists
      let εᵢ : ℝ≥0 := δ / (2 * (N + 1))
      have hεᵢ : 0 < εᵢ := by positivity
      choose nᵢ Bᵢ hBᵢm hBᵢ using fun i : Fin N ↦ ih i.1 εᵢ hεᵢ
      let n₀ : ℕ := Finset.univ.sup nᵢ
      let B : Set (ℕ → α) := ⋃ i : Fin N, Bᵢ i
      have hBm : MeasurableSet[m n₀] B :=
        @MeasurableSet.iUnion _ _ (m n₀) _ _ fun i ↦
          hm_mono (Finset.le_sup (f := nᵢ) (Finset.mem_univ i)) _ (hBᵢm i)
      refine ⟨n₀, B, hBm, ?_⟩
      have hsub : symmDiff (⋃ i : ℕ, f i) B ⊆
          (⋃ i : {i : ℕ // N ≤ i}, f i.1) ∪ ⋃ i : Fin N, symmDiff (f i.1) (Bᵢ i) := by
        intro ω hω
        rw [Set.mem_symmDiff, Set.mem_iUnion, Set.mem_iUnion] at hω
        rcases hω with ⟨⟨i, hi⟩, hnot⟩ | ⟨⟨i, hi⟩, hnot⟩
        · by_cases hiN : i < N
          · exact Or.inr (Set.mem_iUnion.mpr ⟨(⟨i, hiN⟩ : Fin N),
              Or.inl ⟨hi, fun hBi ↦ hnot ⟨(⟨i, hiN⟩ : Fin N), hBi⟩⟩⟩)
          · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, Nat.le_of_not_lt hiN⟩, hi⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨hi, fun hfi ↦ hnot ⟨i.1, hfi⟩⟩⟩)
      have htail_le : ρ (⋃ i : {i : ℕ // N ≤ i}, f i.1) ≤ (δ : ℝ≥0∞) / 2 := hN.le
      have hfin_le : ρ (⋃ i : Fin N, symmDiff (f i.1) (Bᵢ i)) ≤ (δ : ℝ≥0∞) / 2 := by
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        calc ∑ i : Fin N, ρ (symmDiff (f i.1) (Bᵢ i))
            ≤ ∑ _i : Fin N, (εᵢ : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ hBᵢ i
          _ = (N : ℝ≥0∞) * (δ / (2 * (N + 1))) := by
              simp [εᵢ, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_div, ENNReal.coe_mul]
          _ ≤ (δ : ℝ≥0∞) / 2 := by
              rw [← ENNReal.coe_natCast, ← ENNReal.coe_ofNat, ← ENNReal.coe_one,
                ← ENNReal.coe_add, ← ENNReal.coe_mul, ← ENNReal.coe_div (by positivity),
                ← ENNReal.coe_mul, ← ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
                ENNReal.coe_le_coe]
              have hdiv : (N : ℝ≥0) / (N + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
              calc (N : ℝ≥0) * (δ / (2 * ((N : ℝ≥0) + 1)))
                  = ((N : ℝ≥0) / ((N : ℝ≥0) + 1)) * (δ / 2) := by
                    apply NNReal.coe_injective; push_cast; field_simp
                _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
                _ = δ / 2 := one_mul _
      calc ρ (symmDiff (⋃ i : ℕ, f i) B)
          ≤ ρ ((⋃ i : {i : ℕ // N ≤ i}, f i.1) ∪ ⋃ i : Fin N, symmDiff (f i.1) (Bᵢ i)) :=
            measure_mono hsub
        _ ≤ ρ (⋃ i : {i : ℕ // N ≤ i}, f i.1) + ρ (⋃ i : Fin N, symmDiff (f i.1) (Bᵢ i)) :=
            measure_union_le _ _
        _ ≤ (δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2 := add_le_add htail_le hfin_le
        _ = δ := ENNReal.add_halves _
  obtain ⟨n, B, ⟨A, hAm, rfl⟩, hle⟩ := h_res ε hε
  exact ⟨n, A, hAm, hle⟩

private lemma exists_cylinder_l1_approx {α : Type*} [MeasurableSpace α]
    (ρ : Measure (ℕ → α)) [IsFiniteMeasure ρ] (s : SimpleFunc (ℕ → α) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : (Iic n → α) → ℝ), Measurable g ∧
      (∀ h, |g h| ≤ ∑ y ∈ s.range, |y|) ∧
      ∫ ω, |s ω - g (frestrictLe n ω)| ∂ρ ≤ ε := by
  classical
  let C : ℝ := ∑ y ∈ s.range, |y|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun y _ ↦ abs_nonneg y
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hs0 : ∀ ω, s ω = 0 := fun ω ↦ by
      have hmem : s ω ∈ s.range := s.mem_range_self ω
      have hle := Finset.single_le_sum (fun y _ ↦ abs_nonneg y) hmem
      have : |s ω| ≤ 0 := hle.trans hC0.symm.le
      exact abs_nonpos_iff.mp this
    refine ⟨0, 0, measurable_const, fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; exact hC_nn,
      ?_⟩
    simp [hs0, hε.le]
  · let δ_real : ℝ := ε / (2 * C)
    have hδ_pos : 0 < δ_real := div_pos hε (by positivity)
    let δ : ℝ≥0 := ⟨δ_real, hδ_pos.le⟩
    have hδ : 0 < δ := hδ_pos
    choose nᵢ Aᵢ hAᵢm hAᵢ using fun y : s.range ↦
      exists_cylinder_symmDiff_le ρ (s.measurableSet_fiber y.1) hδ
    let n₀ : ℕ := Finset.univ.sup nᵢ
    let g_dom : (ℕ → α) → ℝ := fun ω ↦
      ∑ y : s.range, (frestrictLe (nᵢ y) ⁻¹' Aᵢ y).indicator (fun _ ↦ y.1) ω
    let g_proj : (y : s.range) → (Iic n₀ → α) → Iic (nᵢ y) → α := fun y h ↦
      frestrictLe₂ (π := fun _ ↦ α) (Finset.le_sup (f := nᵢ) (Finset.mem_univ y)) h
    let g : (Iic n₀ → α) → ℝ := fun h ↦
      ∑ y : s.range, (Aᵢ y).indicator (fun _ ↦ y.1) (g_proj y h)
    have hg_meas : Measurable g := by
      refine Finset.measurable_sum _ fun y _ ↦ ?_
      exact (measurable_const.indicator (hAᵢm y)).comp (measurable_frestrictLe₂ (X := fun _ ↦ α) _)
    have hg_eq : ∀ ω, g (frestrictLe n₀ ω) = g_dom ω := fun ω ↦ by
      dsimp only [g, g_dom, g_proj]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rfl
    have hpt_s : ∀ ω, s ω = ∑ y : s.range, (s ⁻¹' {y.1}).indicator (fun _ ↦ y.1) ω := fun ω ↦ by
      have hmem : (⟨s ω, s.mem_range_self ω⟩ : s.range) ∈ (Finset.univ : Finset s.range) :=
        Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨s ω, s.mem_range_self ω⟩]
      · simp
      · intro z _ hne
        have : s ω ≠ z.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        simp [this]
      · intro hn; exact (hn hmem).elim
    have hg_bdd : ∀ h, |g h| ≤ C := fun h ↦ by
      calc |g h| ≤ ∑ y : s.range, |(Aᵢ y).indicator (fun _ ↦ y.1) (g_proj y h)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : s.range, |y.1| := Finset.sum_le_sum fun y _ ↦ by
            by_cases hy : g_proj y h ∈ Aᵢ y <;> simp [Set.indicator, hy]
        _ = C := Finset.sum_coe_sort s.range (fun y ↦ |y|)
    have hdiff_bdd : ∀ ω, |s ω - g (frestrictLe n₀ ω)| ≤
        ∑ y : s.range, |y.1| * (symmDiff (s ⁻¹' {y.1}) (frestrictLe (nᵢ y) ⁻¹' Aᵢ y)).indicator
          (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      rw [hg_eq, hpt_s, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      by_cases h1 : ω ∈ s ⁻¹' {y.1} <;> by_cases h2 : ω ∈ frestrictLe (nᵢ y) ⁻¹' Aᵢ y <;>
        simp [Set.indicator, Set.mem_symmDiff, h1, h2]
    have hsymm_meas : ∀ y : s.range,
        MeasurableSet (symmDiff (s ⁻¹' {y.1}) (frestrictLe (nᵢ y) ⁻¹' Aᵢ y)) := fun y ↦
      (s.measurableSet_fiber y.1).symmDiff ((measurable_frestrictLe (nᵢ y)) (hAᵢm y))
    have h_int_bound : Integrable (fun ω ↦ |s ω - g (frestrictLe n₀ ω)|) ρ :=
      (s.integrable_of_isFiniteMeasure.sub
        (Integrable.of_bound (hg_meas.comp (measurable_frestrictLe n₀)).aestronglyMeasurable
          C (ae_of_all _ fun ω ↦ by simp [hg_bdd]))).abs
    have hrhs_int : Integrable (fun ω ↦
        ∑ y : s.range, |y.1| * (symmDiff (s ⁻¹' {y.1}) (frestrictLe (nᵢ y) ⁻¹' Aᵢ y)).indicator
          (fun _ ↦ (1 : ℝ)) ω) ρ :=
      integrable_finsetSum _ fun y _ ↦
        ((integrable_const (1 : ℝ)).indicator (hsymm_meas y)).const_mul |y.1|
    refine ⟨n₀, g, hg_meas, hg_bdd, ?_⟩
    calc ∫ ω, |s ω - g (frestrictLe n₀ ω)| ∂ρ
        ≤ ∫ ω, ∑ y : s.range, |y.1| *
            (symmDiff (s ⁻¹' {y.1}) (frestrictLe (nᵢ y) ⁻¹' Aᵢ y)).indicator
              (fun _ ↦ (1 : ℝ)) ω ∂ρ :=
          integral_mono h_int_bound hrhs_int hdiff_bdd
      _ = ∑ y : s.range, |y.1| *
            ρ.real (symmDiff (s ⁻¹' {y.1}) (frestrictLe (nᵢ y) ⁻¹' Aᵢ y)) := by
          rw [integral_finsetSum _ fun y _ ↦
            ((integrable_const (1 : ℝ)).indicator (hsymm_meas y)).const_mul |y.1|]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [integral_const_mul, integral_indicator (hsymm_meas y), setIntegral_const,
            smul_eq_mul, mul_one, Measure.real]
      _ ≤ ∑ y : s.range, |y.1| * δ_real := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top (hAᵢ y)
          exact hreal.trans_eq rfl
      _ = C * δ_real := by
          rw [← Finset.sum_mul, Finset.sum_coe_sort s.range (fun y ↦ |y|)]
      _ = ε / 2 := by
          dsimp only [δ_real]; field_simp [hC_pos.ne']
      _ ≤ ε := by linarith

private lemma variational_obj_diff_le_of_l1 {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (hgC : ∀ x, |g x| ≤ C) :
    (∫ x, f x ∂ν - ∫ x, (Real.exp (f x) - 1) ∂μ) -
        (∫ x, g x ∂ν - ∫ x, (Real.exp (g x) - 1) ∂μ) ≤
      (1 + Real.exp C) * ∫ x, |f x - g x| ∂(ν + μ) := by
  have hint_bnd (ρ : Measure α) [IsFiniteMeasure ρ] {h : α → ℝ} (hh : Measurable h)
      (hhC : ∀ x, |h x| ≤ C) :
      Integrable h ρ ∧ Integrable (fun x ↦ Real.exp (h x)) ρ :=
    ⟨Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ hhC),
      Integrable.of_bound hh.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hhC x)))⟩
  have hfν := (hint_bnd ν hf hfC).1
  have hgν := (hint_bnd ν hg hgC).1
  have hefμ := (hint_bnd μ hf hfC).2
  have hegμ := (hint_bnd μ hg hgC).2
  have hD : Integrable (fun x ↦ |f x - g x|) (ν + μ) :=
    ((hint_bnd (ν + μ) hf hfC).1.sub (hint_bnd (ν + μ) hg hgC).1).abs
  obtain ⟨hDν, hDμ⟩ := integrable_add_measure.mp hD
  rw [integral_add_measure hDν hDμ]
  have h1 : ∫ x, f x ∂ν - ∫ x, g x ∂ν ≤ ∫ x, |f x - g x| ∂ν := by
    rw [← integral_sub hfν hgν]
    exact integral_mono (hfν.sub hgν) hDν fun x ↦ le_abs_self _
  have h2 : ∫ x, (Real.exp (g x) - 1) ∂μ - ∫ x, (Real.exp (f x) - 1) ∂μ ≤
      Real.exp C * ∫ x, |f x - g x| ∂μ := by
    have hg1 : Integrable (fun x ↦ Real.exp (g x) - 1) μ := hegμ.sub (integrable_const 1)
    have hf1 : Integrable (fun x ↦ Real.exp (f x) - 1) μ := hefμ.sub (integrable_const 1)
    rw [← integral_sub hg1 hf1, ← integral_const_mul]
    refine integral_mono (hg1.sub hf1) (hDμ.const_mul (Real.exp C)) fun x ↦ ?_
    have hstep := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x - g x))
      (Real.exp_pos (g x)).le
    rw [Real.exp_sub, mul_div_cancel₀ _ (Real.exp_pos (g x)).ne'] at hstep
    have heC : Real.exp (g x) ≤ Real.exp C := Real.exp_le_exp.mpr ((le_abs_self _).trans (hgC x))
    have hle_abs : g x - f x ≤ |f x - g x| := by
      simpa [abs_sub_comm] using le_abs_self (g x - f x)
    simp only [sub_sub_sub_cancel_right]
    nlinarith [Real.exp_pos (g x), abs_nonneg (f x - g x)]
  nlinarith [Real.exp_pos C, integral_nonneg (μ := ν) fun x ↦ abs_nonneg (f x - g x),
    integral_nonneg (μ := μ) fun x ↦ abs_nonneg (f x - g x)]

/-- **Cylinder supremum theorem for relative entropy on sequence spaces**: for any finite measures
`P, Q` on `ℕ → α` (with zero topological or countability assumptions on `α`),
`klDiv P Q = ⨆ n : ℕ, klDiv (P.map (frestrictLe n)) (Q.map (frestrictLe n))`. -/
theorem klDiv_eq_iSup_map_frestrictLe {α : Type*} [MeasurableSpace α]
    (P Q : Measure (ℕ → α)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv P Q = ⨆ n : ℕ, klDiv (P.map (frestrictLe n)) (Q.map (frestrictLe n)) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ klDiv_map_le P Q (measurable_frestrictLe n))
  rw [klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one]
  refine iSup_le fun s ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let C : ℝ := ∑ y ∈ s.range, |y|
  have hs_bdd : ∀ ω, |s ω| ≤ C := fun ω ↦ by
    have hmem : s ω ∈ s.range := s.mem_range_self ω
    exact Finset.single_le_sum (fun y _ ↦ abs_nonneg y) hmem
  have hden : 0 < 1 + Real.exp C := by positivity
  obtain ⟨n, g, hg_meas, hg_bdd, hl1⟩ :=
    exists_cylinder_l1_approx (P + Q) s (div_pos (NNReal.coe_pos.mpr hε) hden)
  have hcomp_bdd : ∀ ω, |g (frestrictLe (π := fun _ ↦ α) n ω)| ≤ C := fun ω ↦ hg_bdd _
  have hvar := variational_obj_diff_le_of_l1 (ν := P) (μ := Q) s.measurable
    (hg_meas.comp (measurable_frestrictLe n)) hs_bdd hcomp_bdd
  dsimp only [Function.comp_apply] at hvar
  have hbound : (1 + Real.exp C) * ∫ ω, |s ω - g (frestrictLe n ω)| ∂(P + Q) ≤ ε :=
    (mul_le_mul_of_nonneg_left hl1 hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
  have hmap_P : ∫ ω, g (frestrictLe (π := fun _ ↦ α) n ω) ∂P =
      ∫ h, g h ∂(P.map (frestrictLe (π := fun _ ↦ α) n)) :=
    (integral_map (measurable_frestrictLe (X := fun _ ↦ α) n).aemeasurable
      hg_meas.aestronglyMeasurable).symm
  have hmap_Q : ∫ ω, (Real.exp (g (frestrictLe (π := fun _ ↦ α) n ω)) - 1) ∂Q =
      ∫ h, (Real.exp (g h) - 1) ∂(Q.map (frestrictLe (π := fun _ ↦ α) n)) :=
    (integral_map (measurable_frestrictLe (X := fun _ ↦ α) n).aemeasurable
      (hg_meas.exp.sub_const 1).aestronglyMeasurable).symm
  have hdv : ENNReal.ofReal
      (∫ h, g h ∂(P.map (frestrictLe n)) - ∫ h, (Real.exp (g h) - 1) ∂(Q.map (frestrictLe n))) ≤
      klDiv (P.map (frestrictLe n)) (Q.map (frestrictLe n)) :=
    TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
      (Integrable.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ hg_bdd))
      (Integrable.of_bound hg_meas.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_bdd h))))
  calc ENNReal.ofReal (∫ ω, s ω ∂P - ∫ ω, (Real.exp (s ω) - 1) ∂Q)
      ≤ ENNReal.ofReal
          ((∫ ω, g (frestrictLe n ω) ∂P - ∫ ω, (Real.exp (g (frestrictLe n ω)) - 1) ∂Q) + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal
          (∫ h, g h ∂(P.map (frestrictLe n)) -
            ∫ h, (Real.exp (g h) - 1) ∂(Q.map (frestrictLe n))) + ε := by
        rw [hmap_P, hmap_Q, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le
    _ ≤ klDiv (P.map (frestrictLe n)) (Q.map (frestrictLe n)) + ε := by gcongr
    _ ≤ (⨆ k : ℕ, klDiv (P.map (frestrictLe k)) (Q.map (frestrictLe k))) + ε := by
        gcongr; exact le_iSup (fun k ↦ klDiv (P.map (frestrictLe k)) (Q.map (frestrictLe k))) n

end CylinderLimit

private lemma lintegral_armCount_monotone {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (x : Fin (K + 1)) :
    Monotone fun n : ℕ ↦ ∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q := by
  intro m n hmn
  refine lintegral_mono fun ω ↦ Nat.cast_le.mpr ?_
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private lemma iSup_lintegral_armCount_eq_stoppedArmPulls {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {x : Fin (K + 1)} (hx : x ≠ 0) :
    (⨆ n : ℕ, ∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q) =
      ∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π ν q := by
  have hmono : Monotone fun n (ω : ℕ → StepCoord K 𝒴 𝒵) ↦ (armCount x (n + 1) ω : ℝ≥0∞) :=
    fun m n hmn ω ↦ Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have hm_cast : ∀ n, Measurable fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (armCount x (n + 1) ω : ℝ≥0∞) :=
    fun n ↦ measurable_from_top.comp (measurable_armCount x (n + 1))
  rw [← lintegral_iSup hm_cast hmono]
  refine lintegral_congr_ae ?_
  filter_upwards [trajLaw_ae_stopped_eq_zero π ν q] with ω hω
  rw [Policy.stoppedArmPulls_def]
  have hterm : ∀ i : ℕ,
      (if (ω i).1 = x ∧ (i : WithTop ℕ) ≤ π.stopIdx ω then (1 : ℝ≥0∞) else 0) =
        if (ω i).1 = x then (1 : ℝ≥0∞) else 0 := fun i ↦ by
    rcases le_or_gt (i : WithTop ℕ) (π.stopIdx ω) with hle | hgt
    · simp [hle]
    · have hzero := hω i hgt
      simp [hzero, hx.symm]
  simp_rw [hterm]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
    rw [armCount_def, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> simp
  · refine iSup_le fun k ↦ ?_
    cases k with
    | zero => simp
    | succ r =>
      refine le_iSup_of_le r ?_
      rw [armCount_def, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs <;> simp

private lemma iSup_sum_of_monotone {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i, Monotone (f i)) :
    (⨆ n : ℕ, ∑ i : ι, f i n) = ∑ i : ι, ⨆ n : ℕ, f i n := by
  classical
  have hind : ∀ s : Finset ι, (⨆ n : ℕ, ∑ i ∈ s, f i n) = ∑ i ∈ s, ⨆ n : ℕ, f i n := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [← ih]
      have hs_mono : Monotone fun n ↦ ∑ i ∈ s, f i n := fun m n hmn ↦
        Finset.sum_le_sum fun i _ ↦ hf i hmn
      refine le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup (f a) n)
        (le_iSup (fun k ↦ ∑ i ∈ s, f i k) n)) ?_
      have h_swap : (⨆ m : ℕ, f a m) + ⨆ n : ℕ, ∑ i ∈ s, f i n =
          ⨆ m : ℕ, ⨆ n : ℕ, (f a m + ∑ i ∈ s, f i n) := by
        rw [ENNReal.iSup_add]
        refine iSup_congr fun m ↦ ?_
        rw [ENNReal.add_iSup]
      rw [h_swap]
      refine iSup₂_le fun m n ↦ le_trans
        (add_le_add ((hf a) (le_max_left m n)) (hs_mono (le_max_right m n))) ?_
      exact le_iSup (fun k ↦ f a k + ∑ i ∈ s, f i k) (max m n)
  exact hind Finset.univ

/-- **Relative entropy decomposition lemma** (Lattimore Lemma 15.1, `(464)`): for any causal policy
`π`, fixed Willie distribution `q`, and Alice distributions `ν, ν'` agreeing on the null arm
(`ν 0 = ν' 0`),
`klDiv (trajLaw π ν q) (trajLaw π ν' q) =`
`∑ x ∈ Finset.univ.erase 0, (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π ν q) * klDiv (ν x) (ν' x)`. -/
theorem klDiv_trajLaw_eq_sum_stoppedArmPulls {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν ν' : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (ν' x)]
    [∀ x, IsProbabilityMeasure (q x)] (hnull : ν 0 = ν' 0) :
    klDiv (trajLaw π ν q) (trajLaw π ν' q) =
      ∑ x ∈ Finset.univ.erase 0,
        (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π ν q) * klDiv (ν x) (ν' x) := by
  rw [klDiv_eq_iSup_map_frestrictLe]
  have hfin : ∀ n : ℕ,
      klDiv ((trajLaw π ν q).map (frestrictLe n)) ((trajLaw π ν' q).map (frestrictLe n)) =
        ∑ x : Fin (K + 1),
          (if x = 0 then (0 : ℝ≥0∞) else
            (∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q) * klDiv (ν x) (ν' x)) := by
    intro n
    rw [klDiv_trajLaw_frestrictLe]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp [hnull]
    · simp [hx]
  simp_rw [hfin]
  rw [iSup_sum_of_monotone _ fun x ↦ by
    by_cases hx : x = 0
    · intro m n _; simp [hx]
    · intro m n hmn; simp only [hx, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right ((lintegral_armCount_monotone π ν q x) hmn) bot_le]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (K + 1)))]
  simp only [↓reduceIte, ciSup_const, zero_add]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
  simp_rw [show ∀ a b : ℝ≥0∞, (if x = 0 then a else b) = b from fun a b ↦ by simp [hx0]]
  have hpull_sup :
      (⨆ n : ℕ, (∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q) * klDiv (ν x) (ν' x)) =
        (⨆ n : ℕ, ∫⁻ ω, (armCount x (n + 1) ω : ℝ≥0∞) ∂trajLaw π ν q) * klDiv (ν x) (ν' x) := by
    rw [ENNReal.iSup_mul]
  rw [hpull_sup, iSup_lintegral_armCount_eq_stoppedArmPulls π ν q hx0]

/-- Real-valued version of `klDiv_trajLaw_eq_sum_stoppedArmPulls` when all active-arm divergences
and expected pull counts are finite (`≠ ∞`). -/
theorem toReal_klDiv_trajLaw_eq_sum_stoppedArmPulls {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν ν' : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (ν' x)]
    [∀ x, IsProbabilityMeasure (q x)] (hnull : ν 0 = ν' 0)
    (hkl_fin : ∀ x ≠ 0, klDiv (ν x) (ν' x) ≠ ∞)
    (hpull_fin : ∀ x ≠ 0, (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π ν q) ≠ ∞) :
    (klDiv (trajLaw π ν q) (trajLaw π ν' q)).toReal =
      ∑ x ∈ Finset.univ.erase 0,
        (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π ν q).toReal * (klDiv (ν x) (ν' x)).toReal := by
  rw [klDiv_trajLaw_eq_sum_stoppedArmPulls π ν ν' q hnull, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ENNReal.toReal_mul]
  · intro x hx
    exact ENNReal.mul_ne_top (hpull_fin x (Finset.ne_of_mem_erase hx))
      (hkl_fin x (Finset.ne_of_mem_erase hx))

end RelativeEntropyDecomposition

end Papers.arxiv_2311_12176
