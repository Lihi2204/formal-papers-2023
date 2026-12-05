module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2301_00032.Defs
public import Papers.arxiv_2301_00032.MarkovChainConditioning

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Offline Dynamic Inference: Conditional Independence, Reduced Loss, and Controlled Markov Chain

This module formalizes the MDP reformulation foundations for Bayesian offline learning in dynamic
inference from Section 3.1 and Appendices A–B of `arXiv:2301.00032v1` (*Bayesian Learning for
Dynamic Inference*, Aolin Xu and Peng Guan):

* Structural observation-estimate rollout kernel `offlineObsEstKernel`, factoring the joint law of
  `(W, Z^m, (X_i, YHat_i)_{i < n})` so that observations and estimates depend on `(W, Y^n)` only
  through `Z^m` (`map_wz_obsEst_offlineMeasure`, `map_z_w_obsEst_offlineMeasure`).
* **Lemma 1 (`lm:cond_ind_W_LDI`)**: conditional independence of $W$ and $(X^n, \widehat{Y}^n)$
  given the training dataset $Z^m$ (`offline_condIndepFun_W_obs_est`).
* **Theorem 1 (`th:loss_LDI`)**: conditional expectation identity, round-wise expectation identity,
  and equivalence between the original inference loss and the posterior-reduced loss $J(\psi_m^n)$
  (`offline_condExp_roundLoss_ae_eq`, `integral_offline_roundLoss_eq`,
  `offlineInferenceLoss_eq_offlineReducedLoss`,
  `offlineInferenceLoss_eq_offlineReducedLoss_of_bdd`).
* **Lemma 2 (`lm:controlled_MC_LDI`)**: controlled Markov property of $(\pi_m, X_i)_{i=1}^n$ driven
  by $\widehat{Y}^n$ in kernel, semidirect-product, and conditional-probability forms
  (`compProd_offline_stateAction_nextObs`, `offline_controlled_markov_kernel_ae_eq`,
  `offline_controlled_markov_condExp_ae_eq`).

## Source correspondence

* `BL_DI_v1.tex`, Section 3 (`BL_DI_v1.tex:266-345`), Lemma 1 (`lm:cond_ind_W_LDI`),
  Theorem 1 (`th:loss_LDI`), Lemma 2 (`lm:controlled_MC_LDI`), Appendix A (`BL_DI_v1.tex:912-928`),
  and Appendix B (`BL_DI_v1.tex:930-939`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### Measure-theoretic disintegration and conditional-independence helpers -/

section MeasureHelpers

private lemma norm_measureReal_le_one' {VSpace : Type*} [MeasurableSpace VSpace]
    (μ : Measure VSpace) [IsProbabilityMeasure μ] (A : Set VSpace) : ‖μ.real A‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma comap_le_of_eq_comp {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {f₁ : Ω → α} {f₂ : Ω → β} {g : β → α} (hg : Measurable g) (h : f₁ = g ∘ f₂) :
    mα.comap f₁ ≤ mβ.comap f₂ := by
  rw [h]; exact (hg.comp (Measurable.of_comap_le le_rfl)).comap_le

private lemma map_prodMap_compProd {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A C) [IsMarkovKernel κ] (η : Kernel B D) [IsMarkovKernel η]
    {f : A → B} {g : C → D} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ a, (κ a).map g = η (f a)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ η := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  ext s hs
  rw [Measure.map_apply (hf.prodMap hg) hs, Measure.compProd_apply (hs.preimage (hf.prodMap hg)),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [← hfg a, Measure.map_apply hg (hs.preimage measurable_prodMk_left)]; rfl

private lemma condExp_indicator_eq_of_compProd_comap {Ω MSpace USpace BSpace VSpace : Type*}
    [mΩ : MeasurableSpace Ω] [mM : MeasurableSpace MSpace] [mU : MeasurableSpace USpace]
    [mB : MeasurableSpace BSpace] [MeasurableSpace VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → MSpace} {U : Ω → USpace} {V : Ω → VSpace} {φ : USpace → BSpace}
    (hU : Measurable U) (hV : Measurable V) (hφ : Measurable φ)
    (κ : Kernel BSpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ.comap φ hφ = P.map (fun ω ↦ (U ω, V ω)))
    (hm_low : mB.comap (φ ∘ U) ≤ mM.comap M) (hm_high : mM.comap M ≤ mU.comap U)
    {S : Set VSpace} (hS : MeasurableSet S) :
    P⟦V ⁻¹' S | mM.comap M⟧ =ᵐ[P] fun ω ↦ (κ (φ (U ω))).real S := by
  have hmU : mU.comap U ≤ mΩ := hU.comap_le
  have hmM : mM.comap M ≤ mΩ := hm_high.trans hmU
  let g : Ω → ℝ := fun ω ↦ (κ (φ (U ω))).real S
  have hg_low : StronglyMeasurable[mB.comap (φ ∘ U)] g :=
    (((Kernel.measurable_coe κ hS).comp
      (Measurable.of_comap_le le_rfl)).ennreal_toReal).stronglyMeasurable
  have hg_mM : StronglyMeasurable[mM.comap M] g := hg_low.mono hm_low
  have hg_mU : StronglyMeasurable[mU.comap U] g := hg_mM.mono hm_high
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_mM.mono hmM).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ norm_measureReal_le_one' (κ (φ (U ω))) S)
  have hce_U : g =ᵐ[P] P⟦V ⁻¹' S | mU.comap U⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmU
      ((integrable_const (1 : ℝ)).indicator (hV hS))
      (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_mU.aestronglyMeasurable
    rintro s ⟨C, hC, rfl⟩ _
    have hlin : ∫⁻ ω in U ⁻¹' C, (κ.comap φ hφ) (U ω) S ∂P =
        (P.map (fun ω ↦ (U ω, V ω))) (C ×ˢ S) := by
      rw [← hκ, Measure.compProd_apply_prod hC hS, Measure.restrict_map hU hC,
        lintegral_map (Kernel.measurable_coe (κ.comap φ hφ) hS) hU]
    have h1 : ∫ ω in U ⁻¹' C, g ω ∂P = (P.map (fun ω ↦ (U ω, V ω))).real (C ×ˢ S) := by
      rw [measureReal_def, ← hlin]
      exact integral_toReal
        (Measurable.aemeasurable ((Kernel.measurable_coe κ hS).comp (hφ.comp hU)))
        (Eventually.of_forall fun ω ↦ measure_lt_top (κ (φ (U ω))) S)
    rw [h1, integral_indicator_const _ (hV hS), smul_eq_mul, mul_one,
      measureReal_restrict_apply (hV hS), measureReal_def,
      Measure.map_apply (hU.prodMk hV) (hC.prod hS), mk_preimage_prod, inter_comm]; rfl
  exact (condExp_condExp_of_le hm_high hmU).symm.trans
    ((condExp_congr_ae hce_U.symm).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmM hg_mM hg_int)))

private lemma condIndepFun_of_compProd_snd {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (κ : Kernel β γ) [IsMarkovKernel κ]
    (hκ : (P.map (fun ω ↦ (A ω, B ω))) ⊗ₘ κ.comap Prod.snd measurable_snd =
      P.map (fun ω ↦ ((A ω, B ω), C ω))) :
    CondIndepFun (mβ.comap B) hB.comap_le A C P := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hA hC]
  intro s t hs ht
  let AB : Ω → α × β := fun ω ↦ (A ω, B ω)
  have hAB : Measurable AB := hA.prodMk hB
  have hmB_AB : mβ.comap B ≤ MeasurableSpace.comap AB inferInstance :=
    comap_le_of_eq_comp measurable_snd rfl
  have hC_AB := condExp_indicator_eq_of_compProd_comap (M := AB) hAB hC measurable_snd κ hκ
    hmB_AB le_rfl ht
  have hC_B : P⟦C ⁻¹' t | mβ.comap B⟧ =ᵐ[P] fun ω ↦ (κ (B ω)).real t :=
    condExp_indicator_eq_of_compProd_comap (M := B) hAB hC measurable_snd κ hκ le_rfl hmB_AB ht
  let g : Ω → ℝ := fun ω ↦ (κ (B ω)).real t
  have hg_mB : StronglyMeasurable[mβ.comap B] g :=
    (((Kernel.measurable_coe κ ht).comp
      (Measurable.of_comap_le le_rfl)).ennreal_toReal).stronglyMeasurable
  have hfA_mAB : StronglyMeasurable[MeasurableSpace.comap AB inferInstance]
      ((A ⁻¹' s).indicator fun _ : Ω ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator
      ((measurable_fst.comp (Measurable.of_comap_le (f := AB) le_rfl)) hs)
  have hind_prod : (A ⁻¹' s ∩ C ⁻¹' t).indicator (fun _ : Ω ↦ (1 : ℝ)) =
      ((A ⁻¹' s).indicator fun _ : Ω ↦ (1 : ℝ)) * ((C ⁻¹' t).indicator fun _ : Ω ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : ω ∈ A ⁻¹' s <;> by_cases h2 : ω ∈ C ⁻¹' t <;> simp [h1, h2]
  have hpull1 := condExp_stronglyMeasurable_mul_of_bound (μ := P) hAB.comap_le hfA_mAB
    ((integrable_const (1 : ℝ)).indicator (hC ht)) 1
    (Eventually.of_forall fun ω ↦ by by_cases h1 : ω ∈ A ⁻¹' s <;> simp [h1])
  have hstep1 : P⟦A ⁻¹' s ∩ C ⁻¹' t | MeasurableSpace.comap AB inferInstance⟧ =ᵐ[P]
      g * ((A ⁻¹' s).indicator fun _ ↦ (1 : ℝ)) := by
    change P[(A ⁻¹' s ∩ C ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | _] =ᵐ[P] _
    rw [hind_prod]
    filter_upwards [hpull1, hC_AB] with ω h1 h2
    simp only [Pi.mul_apply] at h1 ⊢; rw [h1, h2, mul_comm]
  have hpull2 := condExp_stronglyMeasurable_mul_of_bound (μ := P) hB.comap_le hg_mB
    ((integrable_const (1 : ℝ)).indicator (hA hs)) 1
    (Eventually.of_forall fun ω ↦ norm_measureReal_le_one' (κ (B ω)) t)
  have hchain : P⟦A ⁻¹' s ∩ C ⁻¹' t | mβ.comap B⟧ =ᵐ[P] g * P⟦A ⁻¹' s | mβ.comap B⟧ :=
    (condExp_condExp_of_le hmB_AB hAB.comap_le).symm.trans
      ((condExp_congr_ae hstep1).trans hpull2)
  filter_upwards [hchain, hC_B] with ω h1 h2
  simp only [Pi.mul_apply] at h1; rw [h1, h2, mul_comm]

private lemma compProd_comap_fst_eq_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (η : Kernel α β) [IsSFiniteKernel η]
    (κ : Kernel α γ) [IsSFiniteKernel κ] :
    η ⊗ₖ κ.comap (Prod.fst : α × β → α) measurable_fst = η ×ₖ κ := by
  ext a s hs; rw [Kernel.compProd_apply hs, Kernel.prod_apply, Measure.prod_apply hs]; rfl

private lemma map_z_w_compProd_snd {W Z₀ U₀ : Type*}
    [MeasurableSpace W] [MeasurableSpace Z₀] [MeasurableSpace U₀]
    [StandardBorelSpace W] [Nonempty W] (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_Z : Kernel W Z₀) [IsMarkovKernel P_Z] (κ : Kernel Z₀ U₀) [IsMarkovKernel κ] :
    ((P_W ⊗ₘ P_Z) ⊗ₘ κ.comap Prod.snd measurable_snd).map
        (fun p : (W × Z₀) × U₀ ↦ (p.1.2, (p.1.1, p.2))) =
      (P_Z ∘ₘ P_W) ⊗ₘ ((P_Z†P_W) ×ₖ κ) := by
  have hswap := map_prodMap_compProd ((P_Z ∘ₘ P_W) ⊗ₘ (P_Z†P_W))
    (κ.comap Prod.fst measurable_fst) (κ.comap Prod.snd measurable_snd)
    measurable_swap measurable_id (fun _ ↦ Measure.map_id)
  have hpost : ((P_Z ∘ₘ P_W) ⊗ₘ (P_Z†P_W)).map Prod.swap = P_W ⊗ₘ P_Z := by
    rw [compProd_posterior_eq_map_swap, Measure.map_map measurable_swap measurable_swap]; simp
  rw [hpost] at hswap
  rw [← hswap, Measure.map_map (by fun_prop) (measurable_swap.prodMap measurable_id),
    show ((fun p : (W × Z₀) × U₀ ↦ (p.1.2, (p.1.1, p.2))) ∘ Prod.map Prod.swap id) =
      (MeasurableEquiv.prodAssoc : (Z₀ × W) × U₀ → Z₀ × (W × U₀)) from rfl,
    Measure.compProd_assoc', compProd_comap_fst_eq_prod]

private lemma compProd_posterior_swap_comm {W Z₀ U₀ : Type*}
    [MeasurableSpace W] [MeasurableSpace Z₀] [MeasurableSpace U₀]
    [StandardBorelSpace W] [Nonempty W] (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_Z : Kernel W Z₀) [IsMarkovKernel P_Z] (κ : Kernel Z₀ U₀) [IsMarkovKernel κ] :
    ((P_W ⊗ₘ P_Z) ⊗ₘ κ.comap Prod.snd measurable_snd).map
        (fun p : (W × Z₀) × U₀ ↦ ((p.1.2, p.2), p.1.1)) =
      ((P_Z ∘ₘ P_W) ⊗ₘ κ) ⊗ₘ (P_Z†P_W).comap Prod.fst measurable_fst := by
  have hfac : (fun p : (W × Z₀) × U₀ ↦ ((p.1.2, p.2), p.1.1)) =
      (MeasurableEquiv.prodAssoc.symm : Z₀ × (U₀ × W) → (Z₀ × U₀) × W) ∘
        (Prod.map id Prod.swap ∘ (fun p : (W × Z₀) × U₀ ↦ (p.1.2, (p.1.1, p.2)))) := rfl
  rw [hfac, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      ((measurable_id.prodMap measurable_swap).comp (by fun_prop)),
    ← Measure.map_map (measurable_id.prodMap measurable_swap) (by fun_prop),
    map_z_w_compProd_snd P_W P_Z κ]
  have hprod_swap := map_prodMap_compProd (P_Z ∘ₘ P_W) ((P_Z†P_W) ×ₖ κ) (κ ×ₖ (P_Z†P_W))
    measurable_id measurable_swap
    (fun z ↦ by rw [Kernel.prod_apply, Kernel.prod_apply, Measure.prod_swap]; rfl)
  rw [Measure.map_id] at hprod_swap
  rw [hprod_swap, ← compProd_comap_fst_eq_prod, Measure.compProd_assoc]

end MeasureHelpers

/-! ### Observation-estimate trajectory projection and rollout kernel -/

section ObsEstProjections

variable {W Z X Y YHat : Type*}

/-- Combined observation-estimate trajectory `(X_i, YHat_i)_{i < n}` on `OfflineSample`. -/
def offlineObsEst {m n : ℕ} (ω : OfflineSample W Z X Y YHat m n) : Fin n → X × YHat :=
  fun i ↦ (offlineX i ω, offlineYHat i ω)

@[simp]
lemma offlineObsEst_apply {m n : ℕ} (ω : OfflineSample W Z X Y YHat m n) (i : Fin n) :
    offlineObsEst ω i = (offlineX i ω, offlineYHat i ω) := by rfl

/-- Pre-decision history `(Z^m, X^{i+1}, YHat^i)` available to `ψ.estimator i` in round `i`. -/
def offlinePreDecisionHist {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) :
    (Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat) :=
  (offlineZ ω,
    fun j ↦ offlineX ⟨j.1, Nat.lt_of_lt_of_le j.2 i.isLt⟩ ω,
    fun j ↦ offlineYHat ⟨j.1, Nat.lt_trans j.2 i.isLt⟩ ω)

@[simp]
lemma offlinePreDecisionHist_fst {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) :
    (offlinePreDecisionHist i ω).1 = offlineZ ω := by rfl

@[simp]
lemma offlinePreDecisionHist_obs_apply {m n : ℕ} (i : Fin n)
    (ω : OfflineSample W Z X Y YHat m n) (j : Fin (i.1 + 1)) :
    (offlinePreDecisionHist i ω).2.1 j = offlineX ⟨j.1, Nat.lt_of_lt_of_le j.2 i.isLt⟩ ω := by rfl

lemma offlinePreDecisionHist_obs_last {m n : ℕ} (i : Fin n)
    (ω : OfflineSample W Z X Y YHat m n) :
    (offlinePreDecisionHist i ω).2.1 (Fin.last i.1) = offlineX i ω := by rfl

@[simp]
lemma offlinePreDecisionHist_est_apply {m n : ℕ} (i : Fin n)
    (ω : OfflineSample W Z X Y YHat m n) (j : Fin i.1) :
    (offlinePreDecisionHist i ω).2.2 j = offlineYHat ⟨j.1, Nat.lt_trans j.2 i.isLt⟩ ω := by rfl

end ObsEstProjections

section ObsEstFactorization

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

@[fun_prop]
lemma measurable_offlineObsEst {m n : ℕ} :
    Measurable
      (offlineObsEst (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) (n := n)) :=
  Measurable.of_eval fun i ↦ (measurable_offlineX i).prodMk (measurable_offlineYHat i)

@[fun_prop]
lemma measurable_offlinePreDecisionHist {m n : ℕ} (i : Fin n) :
    Measurable (offlinePreDecisionHist (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat)
      (m := m) i) :=
  measurable_offlineZ.prodMk
    ((Measurable.of_eval fun j : Fin (i.1 + 1) ↦
        measurable_offlineX ⟨j.1, Nat.lt_of_lt_of_le j.2 i.isLt⟩).prodMk
      (Measurable.of_eval fun j : Fin i.1 ↦
        measurable_offlineYHat ⟨j.1, Nat.lt_trans j.2 i.isLt⟩))

private def offlineObsNextXKernel {m : ℕ} (P_X1 : Measure X) :
    ∀ {k : ℕ}, (Fin k → Kernel (X × YHat) X) → Kernel ((Fin m → Z) × (Fin k → X × YHat)) X
  | 0, _ => Kernel.const _ P_X1
  | r + 1, K_X =>
      (K_X (Fin.last r)).comap (fun p ↦ p.2 (Fin.last r))
        ((measurable_pi_apply (Fin.last r)).comp measurable_snd)

private instance instIsMarkovKernelOfflineObsNextXKernel {m k : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin k → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    IsMarkovKernel (offlineObsNextXKernel (Z := Z) (m := m) P_X1 K_X) := by
  cases k <;> { dsimp [offlineObsNextXKernel]; infer_instance }

private lemma offlineObsNextXKernel_eq_offlineNextObsKernel {m k : ℕ} (P_X1 : Measure X)
    (K_X : Fin k → Kernel (X × YHat) X) (ω : OfflineSample W Z X Y YHat m k) :
    offlineObsNextXKernel P_X1 K_X (offlineZ ω, offlineObsEst ω) =
      offlineNextObsKernel P_X1 K_X ω := by
  cases k <;> simp [offlineObsNextXKernel]

private lemma measurable_snoc_pair {k : ℕ} :
    Measurable (fun p : (Fin k → X × YHat) × (X × YHat) ↦
      Fin.snoc (α := fun _ ↦ X × YHat) p.1 p.2) :=
  Measurable.of_eval (Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
    simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst)

private lemma measurable_snoc_fst {k : ℕ} :
    Measurable (fun p : (Fin k → X × YHat) × X ↦
      Fin.snoc (α := fun _ ↦ X) (fun j : Fin k ↦ (p.1 j).1) p.2) :=
  Measurable.of_eval (Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
    simp only [Fin.snoc_castSucc]
    exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))

private def offlineObsEstStepKernel {m k : ℕ} (P_X1 : Measure X)
    (K_X : Fin k → Kernel (X × YHat) X)
    (ψ_last : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) → YHat)
    (hψ : Measurable ψ_last) :
    Kernel ((Fin m → Z) × (Fin k → X × YHat)) (X × YHat) :=
  have hyhat : Measurable (fun q : ((Fin m → Z) × (Fin k → X × YHat)) × X ↦
      ψ_last (q.1.1, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (q.1.2 j).1) q.2,
        fun j ↦ (q.1.2 j).2)) :=
    hψ.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snoc_fst.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        ).prodMk (Measurable.of_eval fun j ↦
          measurable_snd.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))))
  offlineObsNextXKernel P_X1 K_X ⊗ₖ Kernel.deterministic _ hyhat

private instance instIsMarkovKernelOfflineObsEstStepKernel {m k : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin k → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (ψ_last : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) → YHat)
    (hψ : Measurable ψ_last) :
    IsMarkovKernel (offlineObsEstStepKernel P_X1 K_X ψ_last hψ) := by
  unfold offlineObsEstStepKernel; infer_instance

private lemma map_offlineStepKernel_obsEst {m k : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin k → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) → YHat)
    (hψ : Measurable ψ_last) (ω : OfflineSample W Z X Y YHat m k) :
    (offlineStepKernel P_X1 K_X P_YXW ψ_last hψ ω).map (fun t : X × Y × YHat ↦ (t.1, t.2.2)) =
      offlineObsEstStepKernel P_X1 K_X ψ_last hψ (offlineZ ω, offlineObsEst ω) := by
  let g : X × Y × YHat → X × YHat := fun t ↦ (t.1, t.2.2)
  have hg : Measurable g := by fun_prop
  ext s hs
  rw [Measure.map_apply hg hs, offlineStepKernel_apply, Measure.compProd_apply (hs.preimage hg)]
  unfold offlineObsEstStepKernel
  rw [Kernel.compProd_apply hs, ← offlineObsNextXKernel_eq_offlineNextObsKernel (W := W) (Y := Y)]
  refine lintegral_congr fun x ↦ ?_
  rw [offlineYZKernel_apply, Kernel.deterministic_apply]
  have hpre : Prod.mk x ⁻¹' (g ⁻¹' s) = univ ×ˢ (Prod.mk x ⁻¹' s) := by ext; simp [g]
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  simp only [offlineZ_apply, offlineObsEst_apply, offlineX_apply, offlineYHat_apply]

/-- Markov kernel from `Z^m` to `(X_i, YHat_i)_{i < n}` rolling out the observations and estimates
under an offline strategy `ψ` without referencing `W` or `Y^n`. -/
def offlineObsEstKernel {m : ℕ} (P_X1 : Measure X) :
    ∀ {n : ℕ}, OfflineStrategy Z X YHat m n →
      (Fin (n - 1) → Kernel (X × YHat) X) → Kernel (Fin m → Z) (Fin n → X × YHat)
  | 0, _, _ =>
      Kernel.deterministic (fun _ : Fin m → Z ↦ (Fin.elim0 : Fin 0 → X × YHat))
        (Measurable.of_eval fun i ↦ Fin.elim0 i)
  | k + 1, ψ, K_X =>
      let κ_prev := offlineObsEstKernel P_X1 ψ.init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
      let κ_step := offlineObsEstStepKernel P_X1 K_X (ψ.estimator (Fin.last k))
        (ψ.measurable_estimator (Fin.last k))
      (κ_prev ⊗ₖ κ_step).map (fun p ↦ Fin.snoc (α := fun _ ↦ X × YHat) p.1 p.2)

lemma offlineObsEstKernel_zero {m : ℕ} (P_X1 : Measure X)
    (ψ : OfflineStrategy Z X YHat m 0) (K_X : Fin 0 → Kernel (X × YHat) X) :
    offlineObsEstKernel P_X1 ψ K_X =
      Kernel.deterministic (fun _ : Fin m → Z ↦ (Fin.elim0 : Fin 0 → X × YHat))
        (Measurable.of_eval fun i ↦ Fin.elim0 i) := by rfl

instance instIsMarkovKernelOfflineObsEstKernel {m n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    IsMarkovKernel (offlineObsEstKernel P_X1 ψ K_X) := by
  induction n with
  | zero => rw [offlineObsEstKernel_zero]; infer_instance
  | succ k ih =>
    have _ : IsMarkovKernel (offlineObsEstKernel P_X1 ψ.init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)) :=
      ih ψ.init (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
    dsimp [offlineObsEstKernel]
    exact Kernel.IsMarkovKernel.map _ measurable_snoc_pair

private lemma measurable_snoc_triple_local {m k : ℕ} :
    Measurable (fun p : OfflineSample W Z X Y YHat m k × (X × Y × YHat) ↦
      (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) :=
  (measurable_fst.comp measurable_fst).prodMk <|
    ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk <|
      Measurable.of_eval (Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp
          ((measurable_snd.comp measurable_snd).comp measurable_fst))

/-- Pushing `offlineMeasure` forward to `((W, Z^m), (X_i, YHat_i)_{i < n})` factors into
`P_W ⊗ₘ P_ZW` composed with `offlineObsEstKernel` depending only on `Z^m`. -/
theorem map_wz_obsEst_offlineMeasure {m n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ ((offlineW ω, offlineZ ω), offlineObsEst ω)) =
      (P_W ⊗ₘ P_ZW) ⊗ₘ (offlineObsEstKernel P_X1 ψ K_X).comap Prod.snd measurable_snd := by
  induction n with
  | zero =>
    have hmeas0 : Measurable (fun wz : W × (Fin m → Z) ↦
        (wz.1, wz.2, (Fin.elim0 : Fin 0 → X × Y × YHat))) :=
      measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun i ↦ Fin.elim0 i))
    rw [offlineMeasure_zero, Measure.map_map (by fun_prop) hmeas0, offlineObsEstKernel_zero]
    let e0 : W × (Fin m → Z) → (W × (Fin m → Z)) × (Fin 0 → X × YHat) := fun wz ↦ (wz, Fin.elim0)
    have he0 : Measurable e0 := measurable_id.prodMk (Measurable.of_eval fun i ↦ Fin.elim0 i)
    have hcomp0 : (fun ω : OfflineSample W Z X Y YHat m 0 ↦
        ((offlineW ω, offlineZ ω), offlineObsEst ω)) ∘
        (fun wz : W × (Fin m → Z) ↦ (wz.1, wz.2, Fin.elim0)) = e0 := by
      funext wz; ext : 1
      · simp [e0]
      · exact funext fun i ↦ Fin.elim0 i
    rw [hcomp0]; ext s hs
    rw [Measure.map_apply he0 hs, Measure.compProd_apply hs,
      ← lintegral_indicator_one (hs.preimage he0)]
    refine lintegral_congr fun wz ↦ ?_
    rw [Kernel.comap_apply, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]; rfl
  | succ k ih =>
    let K_init : Fin (k - 1) → Kernel (X × YHat) X :=
      fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩
    let μ_prev := offlineMeasure P_W P_ZW P_X1 P_YXW ψ.init K_init
    let κ_prev := offlineObsEstKernel P_X1 ψ.init K_init
    let κ_obsStep := offlineObsEstStepKernel P_X1 K_X (ψ.estimator (Fin.last k))
      (ψ.measurable_estimator (Fin.last k))
    have _ : IsMarkovKernel κ_prev := instIsMarkovKernelOfflineObsEstKernel P_X1 ψ.init K_init
    have hproj_prev : Measurable (fun ω : OfflineSample W Z X Y YHat m k ↦
        ((offlineW ω, offlineZ ω), offlineObsEst ω)) := by fun_prop
    have hg : Measurable (fun t : X × Y × YHat ↦ (t.1, t.2.2)) := by fun_prop
    have hsnoc_wrap : Measurable
        (fun q : ((W × (Fin m → Z)) × (Fin k → X × YHat)) × (X × YHat) ↦
          (q.1.1, Fin.snoc (α := fun _ ↦ X × YHat) q.1.2 q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snoc_pair.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [offlineMeasure_succ, Measure.map_map (by fun_prop) measurable_snoc_triple_local]
    have hfactor : (fun ω : OfflineSample W Z X Y YHat m (k + 1) ↦
          ((offlineW ω, offlineZ ω), offlineObsEst ω)) ∘
        (fun p : OfflineSample W Z X Y YHat m k × (X × Y × YHat) ↦
          (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
        (fun q : ((W × (Fin m → Z)) × (Fin k → X × YHat)) × (X × YHat) ↦
          (q.1.1, Fin.snoc (α := fun _ ↦ X × YHat) q.1.2 q.2)) ∘
        Prod.map (fun ω : OfflineSample W Z X Y YHat m k ↦
          ((offlineW ω, offlineZ ω), offlineObsEst ω)) (fun t : X × Y × YHat ↦ (t.1, t.2.2)) := by
      funext ⟨ω, t⟩; ext : 1
      · simp
      · exact funext (Fin.lastCases (by simp) fun j ↦ by simp)
    rw [hfactor, ← Measure.map_map hsnoc_wrap (hproj_prev.prodMap hg)]
    have hstep_map : (μ_prev ⊗ₘ offlineStepKernel P_X1 K_X P_YXW (ψ.estimator (Fin.last k))
          (ψ.measurable_estimator (Fin.last k))).map
          (Prod.map (fun ω : OfflineSample W Z X Y YHat m k ↦
            ((offlineW ω, offlineZ ω), offlineObsEst ω)) (fun t : X × Y × YHat ↦ (t.1, t.2.2))) =
        ((P_W ⊗ₘ P_ZW) ⊗ₘ κ_prev.comap Prod.snd measurable_snd) ⊗ₘ
          κ_obsStep.comap (fun p : (W × (Fin m → Z)) × (Fin k → X × YHat) ↦ (p.1.2, p.2))
            (by fun_prop) := by
      rw [← ih ψ.init K_init]
      exact map_prodMap_compProd μ_prev _ _ hproj_prev hg
        (map_offlineStepKernel_obsEst P_X1 K_X P_YXW _ _)
    rw [hstep_map, show (fun q : ((W × (Fin m → Z)) × (Fin k → X × YHat)) × (X × YHat) ↦
          (q.1.1, Fin.snoc (α := fun _ ↦ X × YHat) q.1.2 q.2)) =
        Prod.map id (fun p ↦ Fin.snoc (α := fun _ ↦ X × YHat) p.1 p.2) ∘
          MeasurableEquiv.prodAssoc from rfl,
      ← Measure.map_map (measurable_id.prodMap measurable_snoc_pair)
        MeasurableEquiv.prodAssoc.measurable,
      Measure.compProd_assoc']
    simpa [Measure.map_id] using map_prodMap_compProd (P_W ⊗ₘ P_ZW) _
      ((offlineObsEstKernel P_X1 ψ K_X).comap Prod.snd measurable_snd)
      measurable_id measurable_snoc_pair (fun wz ↦ by
        change ((κ_prev.comap Prod.snd measurable_snd ⊗ₖ
          κ_obsStep.comap (fun p : (W × (Fin m → Z)) × (Fin k → X × YHat) ↦ (p.1.2, p.2)) _) wz).map
          (fun p ↦ Fin.snoc (α := fun _ ↦ X × YHat) p.1 p.2) =
          ((κ_prev ⊗ₖ κ_obsStep).map (fun p ↦ Fin.snoc (α := fun _ ↦ X × YHat) p.1 p.2)) wz.2
        rw [Kernel.map_apply _ measurable_snoc_pair]
        congr 1; ext s hs; rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs]; rfl)

/-- Conditional product disintegration of `(W, (X_i, YHat_i)_{i < n})` given `Z^m`. -/
theorem map_z_w_obsEst_offlineMeasure {m n : ℕ} (P_W : Measure W) [StandardBorelSpace W]
    [Nonempty W] [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (offlineZ ω, (offlineW ω, offlineObsEst ω))) =
      (P_ZW ∘ₘ P_W) ⊗ₘ ((P_ZW†P_W) ×ₖ offlineObsEstKernel P_X1 ψ K_X) := by
  have hcomp : (fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlineZ ω, (offlineW ω, offlineObsEst ω))) =
      (fun p : (W × (Fin m → Z)) × (Fin n → X × YHat) ↦ (p.1.2, (p.1.1, p.2))) ∘
        (fun ω ↦ ((offlineW ω, offlineZ ω), offlineObsEst ω)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_wz_obsEst_offlineMeasure, map_z_w_compProd_snd]

end ObsEstFactorization

/-! ### Lemma 1: Conditional independence of $W$ and $(X^n, \widehat{Y}^n)$ given $Z^m$ -/

section Lemma1CondIndep

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]
  [StandardBorelSpace W] [StandardBorelSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace YHat]

/-- Combined `(X_i, YHat_i)_{i < n}` form of **Lemma 1 (`lm:cond_ind_W_LDI`)**. -/
theorem offline_condIndepFun_W_obsEst {m n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    CondIndepFun (MeasurableSpace.comap offlineZ inferInstance) measurable_offlineZ.comap_le
      offlineW offlineObsEst (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) := by
  refine condIndepFun_of_compProd_snd measurable_offlineW measurable_offlineZ
    measurable_offlineObsEst (offlineObsEstKernel P_X1 ψ K_X) ?_
  have hwz : (fun ω : OfflineSample W Z X Y YHat m n ↦ (offlineW ω, offlineZ ω)) =
      fun ω ↦ (ω.1, ω.2.1) := by funext ω; simp
  rw [hwz, map_wz_offlineMeasure, map_wz_obsEst_offlineMeasure]

/-- **Lemma 1 (`lm:cond_ind_W_LDI`, `BL_DI_v1.tex:269-271`)**: In Bayesian offline learning for
dynamic inference, the parameter $W$ is conditionally independent of $(X^n, \widehat{Y}^n)$ during
inference given the training dataset $Z^m$. -/
theorem offline_condIndepFun_W_obs_est {m n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    CondIndepFun (MeasurableSpace.comap offlineZ inferInstance) measurable_offlineZ.comap_le
      offlineW (fun ω ↦ (fun i : Fin n ↦ offlineX i ω, fun i : Fin n ↦ offlineYHat i ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) :=
  (offline_condIndepFun_W_obsEst P_W P_ZW P_X1 P_YXW ψ K_X).comp measurable_id
    ((Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)))

end Lemma1CondIndep

/-! ### Prefix invariance and Theorem 1: Posterior-reduced inference loss -/

section Theorem1ReducedLoss

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private abbrev takeOfflineSample {m n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ω : OfflineSample W Z X Y YHat m n) : OfflineSample W Z X Y YHat m k :=
  (ω.1, ω.2.1, fun j : Fin k ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)

private lemma measurable_takeOfflineSample {m n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Measurable (takeOfflineSample (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat)
      (m := m) k hk) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun j : Fin k ↦
      (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin n)).comp
        (measurable_snd.comp measurable_snd)))

private def mkPreDecisionHist {m k : ℕ} (z : Fin m → Z) (u : Fin k → X × YHat) (x : X) :
    (Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat) :=
  (z, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (u j).1) x, fun j ↦ (u j).2)

private lemma measurable_mkPreDecisionHist {m k : ℕ} :
    Measurable (fun p : ((Fin m → Z) × (Fin k → X × YHat)) × X ↦
      mkPreDecisionHist p.1.1 p.1.2 p.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snoc_fst.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
      (Measurable.of_eval fun j ↦
        measurable_snd.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))))

omit [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace YHat] in
private lemma offlinePreDecisionHist_snoc_last {m k : ℕ}
    (ω : OfflineSample W Z X Y YHat m k) (t : X × Y × YHat) :
    offlinePreDecisionHist (Fin.last k)
        (ω.1, ω.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) ω.2.2 t) =
      mkPreDecisionHist (offlineZ ω) (offlineObsEst ω) t.1 := by
  refine Prod.ext (by simp [mkPreDecisionHist]) (Prod.ext ?_ ?_)
  · exact funext (Fin.lastCases (by simp [mkPreDecisionHist, Fin.snoc])
      fun r ↦ by simp [mkPreDecisionHist, Fin.snoc])
  · exact funext fun j ↦ by simp [mkPreDecisionHist, Fin.snoc]

private lemma map_round_replace_yhat {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    (F : ((Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) × W × Y × YHat → α)
    (hF : Measurable F) :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ F (offlinePreDecisionHist i ω, offlineW ω, offlineY i ω, offlineYHat i ω)) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ F (offlinePreDecisionHist i ω, offlineW ω, offlineY i ω,
          ψ.estimator i (offlinePreDecisionHist i ω))) := by
  let k := i.1
  have hk_take : ∀ g : OfflineSample W Z X Y YHat m (k + 1) → α, Measurable g →
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
          (g ∘ takeOfflineSample (k + 1) i.isLt) =
        (offlineMeasure P_W P_ZW P_X1 P_YXW (ψ.take (k + 1) i.isLt)
          (fun j : Fin k ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right i.isLt 1)⟩)).map
          g := fun g hg ↦ by
    rw [← Measure.map_map hg (measurable_takeOfflineSample (k + 1) i.isLt)]
    congr 1; exact map_take_offlineMeasure (k + 1) i.isLt P_W P_ZW P_X1 P_YXW ψ K_X
  let g1 : OfflineSample W Z X Y YHat m (k + 1) → α := fun ω ↦
    F (offlinePreDecisionHist (Fin.last k) ω, offlineW ω,
      offlineY (Fin.last k) ω, offlineYHat (Fin.last k) ω)
  let g2 : OfflineSample W Z X Y YHat m (k + 1) → α := fun ω ↦
    F (offlinePreDecisionHist (Fin.last k) ω, offlineW ω, offlineY (Fin.last k) ω,
      (ψ.take (k + 1) i.isLt).estimator (Fin.last k) (offlinePreDecisionHist (Fin.last k) ω))
  have hg1 : Measurable g1 := hF.comp ((measurable_offlinePreDecisionHist _).prodMk
    (measurable_offlineW.prodMk ((measurable_offlineY _).prodMk (measurable_offlineYHat _))))
  have hg2 : Measurable g2 := hF.comp ((measurable_offlinePreDecisionHist _).prodMk
    (measurable_offlineW.prodMk ((measurable_offlineY _).prodMk
      (((ψ.take (k + 1) i.isLt).measurable_estimator _).comp
        (measurable_offlinePreDecisionHist _)))))
  have h1 : (fun ω ↦ F (offlinePreDecisionHist i ω, offlineW ω, offlineY i ω, offlineYHat i ω)) =
      g1 ∘ takeOfflineSample (k + 1) i.isLt := by
    funext ω; congr 1; ext : 1
    · ext : 1; · simp [takeOfflineSample]
      ext : 1 <;> { funext j; simp [takeOfflineSample] }
    · simp [takeOfflineSample, k]
  have h2 : (fun ω ↦ F (offlinePreDecisionHist i ω, offlineW ω, offlineY i ω,
        ψ.estimator i (offlinePreDecisionHist i ω))) =
      g2 ∘ takeOfflineSample (k + 1) i.isLt := by
    funext ω; congr 1; ext : 1
    · ext : 1; · simp [takeOfflineSample]
      ext : 1 <;> { funext j; simp [takeOfflineSample] }
    · ext : 1; · simp [takeOfflineSample]
      ext : 1; · simp [takeOfflineSample, k]
      simp only [OfflineStrategy.take_estimator]
      congr 1; ext : 1; · simp [takeOfflineSample]
      ext : 1 <;> { funext j; simp [takeOfflineSample] }
  rw [h1, h2, hk_take g1 hg1, hk_take g2 hg2, offlineMeasure_succ,
    Measure.map_map hg1 measurable_snoc_triple_local,
    Measure.map_map hg2 measurable_snoc_triple_local]
  let snocT : OfflineSample W Z X Y YHat m k × (X × Y × YHat) →
      OfflineSample W Z X Y YHat m (k + 1) :=
    fun p ↦ (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)
  have hf1m : Measurable (g1 ∘ snocT) := hg1.comp measurable_snoc_triple_local
  have hf2m : Measurable (g2 ∘ snocT) := hg2.comp measurable_snoc_triple_local
  ext s hs
  rw [Measure.map_apply hf1m hs, Measure.map_apply hf2m hs,
    Measure.compProd_apply (hs.preimage hf1m), Measure.compProd_apply (hs.preimage hf2m)]
  refine lintegral_congr fun ω_prev ↦ ?_
  rw [offlineStepKernel_apply,
    Measure.compProd_apply ((hs.preimage hf1m).preimage measurable_prodMk_left),
    Measure.compProd_apply ((hs.preimage hf2m).preimage measurable_prodMk_left)]
  refine lintegral_congr fun x ↦ ?_
  rw [offlineYZKernel_apply]
  let ψ_last := (ψ.take (k + 1) i.isLt).estimator (Fin.last k)
  let h0 := mkPreDecisionHist (offlineZ ω_prev) (offlineObsEst ω_prev) x
  have hs1 : Prod.mk x ⁻¹' (Prod.mk ω_prev ⁻¹' ((g1 ∘ snocT) ⁻¹' s)) =
      {yyhat : Y × YHat | F (h0, ω_prev.1, yyhat.1, yyhat.2) ∈ s} := by
    ext ⟨y, yhat⟩; simp [g1, snocT, h0, offlinePreDecisionHist_snoc_last]
  have hs2 : Prod.mk x ⁻¹' (Prod.mk ω_prev ⁻¹' ((g2 ∘ snocT) ⁻¹' s)) =
      {y : Y | F (h0, ω_prev.1, y, ψ_last h0) ∈ s} ×ˢ univ := by
    ext ⟨y, yhat⟩; simp [g2, snocT, h0, ψ_last, offlinePreDecisionHist_snoc_last]
  have hs1m : MeasurableSet {yyhat : Y × YHat | F (h0, ω_prev.1, yyhat.1, yyhat.2) ∈ s} :=
    hs.preimage (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hy_set : MeasurableSet {y : Y | F (h0, ω_prev.1, y, ψ_last h0) ∈ s} :=
    hs.preimage (hF.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))))
  rw [hs1, hs2, Measure.prod_prod, Measure.dirac_apply' (ψ_last _) MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one, Measure.prod_apply hs1m,
    ← lintegral_indicator_one hy_set]
  refine lintegral_congr fun y ↦ ?_
  have hym : MeasurableSet {yhat : YHat | F (h0, ω_prev.1, y, yhat) ∈ s} :=
    hs.preimage (hF.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have hdir_eq : (ψ.take (k + 1) i.isLt).estimator (Fin.last k) (ω_prev.2.1,
      Fin.snoc (α := fun _ ↦ X) (fun j ↦ (ω_prev.2.2 j).1) x, fun j ↦ (ω_prev.2.2 j).2.2) =
      ψ_last h0 := by
    dsimp only [ψ_last]; congr 1; simp [h0, mkPreDecisionHist]
  rw [show Prod.mk y ⁻¹' {yyhat : Y × YHat | F (h0, ω_prev.1, yyhat.1, yyhat.2) ∈ s} =
      {yhat : YHat | F (h0, ω_prev.1, y, yhat) ∈ s} from rfl, Measure.dirac_apply' _ hym]
  refine (congr_arg ({yhat : YHat | F (h0, ω_prev.1, y, yhat) ∈ s}.indicator 1) hdir_eq).trans ?_
  by_cases h : F (h0, ω_prev.1, y, ψ_last h0) ∈ s <;> simp [h]

/-- Pushing `offlineMeasure` forward to `(offlinePreDecisionHist i ω, offlineYHat i ω)` agrees with
applying `h ↦ (h, ψ.estimator i h)` to `offlinePreDecisionHist i`. -/
theorem map_offlinePreDecisionHist_roundYHat {m n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n) :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (offlinePreDecisionHist i ω, offlineYHat i ω)) =
      ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (offlinePreDecisionHist i)).map
        (fun h ↦ (h, ψ.estimator i h)) := by
  have hm : Measurable (fun h : (Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat) ↦
      (h, ψ.estimator i h)) :=
    measurable_id.prodMk (ψ.measurable_estimator i)
  rw [Measure.map_map hm (measurable_offlinePreDecisionHist i)]
  exact map_round_replace_yhat P_W P_ZW P_X1 P_YXW ψ K_X i (fun q ↦ (q.1, q.2.2.2))
    (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).comp measurable_snd))

/-- Real-valued almost-everywhere evaluation identity for `offlineYHat i ω = ψ.estimator i (...)`
without requiring measurable singletons on `YHat`. -/
theorem ae_eq_real_of_roundYHat {m n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    {Φ : ((Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) × YHat → ℝ} (hΦ : Measurable Φ) :
    (fun ω ↦ Φ (offlinePreDecisionHist i ω, offlineYHat i ω)) =ᵐ[
        offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X]
      fun ω ↦ Φ (offlinePreDecisionHist i ω, ψ.estimator i (offlinePreDecisionHist i ω)) := by
  let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
  let D := {p : ((Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) × YHat |
    Φ p ≠ Φ (p.1, ψ.estimator i p.1)}
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun hΦ
      (hΦ.comp (measurable_fst.prodMk ((ψ.measurable_estimator i).comp measurable_fst)))).compl
  have hpair : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlinePreDecisionHist i ω, offlineYHat i ω)) := by fun_prop
  rw [EventuallyEq, ae_iff]
  change μ ((fun ω ↦ (offlinePreDecisionHist i ω, offlineYHat i ω)) ⁻¹' D) = 0
  rw [← Measure.map_apply hpair hD, map_offlinePreDecisionHist_roundYHat]
  have hdet_m : Measurable (fun h ↦ (h, ψ.estimator i h)) :=
    measurable_id.prodMk (ψ.measurable_estimator i)
  rw [Measure.map_apply hdet_m hD]
  have hempty : (fun h ↦ (h, ψ.estimator i h)) ⁻¹' D = ∅ := by ext h; simp [D]
  simp [hempty]

/-- Prefix invariance of `offlinePreDecisionHist i` when two strategies agree on all rounds
strictly prior to `i`. -/
theorem map_offlinePreDecisionHist_eq_of_eq_lt {m n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ψ₁ ψ₂ : OfflineStrategy Z X YHat m n}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) (heq : ∀ j : Fin n, j.1 < i.1 → ψ₁.estimator j = ψ₂.estimator j) :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ₁ K_X).map (offlinePreDecisionHist i) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ₂ K_X).map (offlinePreDecisionHist i) := by
  let K_X' : Fin i.1 → Kernel (X × YHat) X :=
    fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right i.isLt 1)⟩
  have hred : ∀ ψ : OfflineStrategy Z X YHat m n,
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (offlinePreDecisionHist i) =
        ((offlineMeasure P_W P_ZW P_X1 P_YXW (ψ.take (i.1 + 1) i.isLt).init
            (fun j : Fin (i.1 - 1) ↦ K_X' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le i.1 1)⟩)) ⊗ₘ
          offlineNextObsKernel P_X1 K_X').map
          (fun q : OfflineSample W Z X Y YHat m i.1 × X ↦
            mkPreDecisionHist (offlineZ q.1) (offlineObsEst q.1) q.2) := fun ψ ↦ by
    have hmk : Measurable (fun q : OfflineSample W Z X Y YHat m i.1 × X ↦
        mkPreDecisionHist (offlineZ q.1) (offlineObsEst q.1) q.2) :=
      measurable_mkPreDecisionHist.comp
        (((measurable_offlineZ.prodMk measurable_offlineObsEst).comp measurable_fst).prodMk
          measurable_snd)
    have hcomp_take : (offlinePreDecisionHist i : OfflineSample W Z X Y YHat m n → _) =
        offlinePreDecisionHist (Fin.last i.1) ∘ takeOfflineSample (i.1 + 1) i.isLt := by
      funext ω; ext : 1
      · simp [takeOfflineSample]
      · ext : 1 <;> { funext j; simp [takeOfflineSample] }
    rw [hcomp_take,
      ← Measure.map_map (by fun_prop) (measurable_takeOfflineSample (i.1 + 1) i.isLt),
      map_take_offlineMeasure (i.1 + 1) i.isLt, offlineMeasure_succ,
      Measure.map_map (by fun_prop) measurable_snoc_triple_local,
      show (offlinePreDecisionHist (Fin.last i.1) ∘
          fun p : OfflineSample W Z X Y YHat m i.1 × (X × Y × YHat) ↦
            (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
        (fun q : OfflineSample W Z X Y YHat m i.1 × X ↦
          mkPreDecisionHist (offlineZ q.1) (offlineObsEst q.1) q.2) ∘ Prod.map id Prod.fst by
        funext ⟨ω, t⟩; simp [offlinePreDecisionHist_snoc_last],
      ← Measure.map_map hmk (measurable_id.prodMap measurable_fst)]
    congr 1
    simpa [Measure.map_id] using map_prodMap_compProd _
      (offlineStepKernel P_X1 K_X' P_YXW ((ψ.take (i.1 + 1) i.isLt).estimator (Fin.last i.1))
        ((ψ.take (i.1 + 1) i.isLt).measurable_estimator (Fin.last i.1)))
      (offlineNextObsKernel P_X1 K_X')
      measurable_id measurable_fst (fun ω ↦ by
        rw [offlineStepKernel_apply]; exact Measure.fst_compProd _ _)
  have hinit_eq : (ψ₁.take (i.1 + 1) i.isLt).init = (ψ₂.take (i.1 + 1) i.isLt).init := by
    ext j p
    simp only [OfflineStrategy.init_estimator, OfflineStrategy.take_estimator]
    exact congr_fun (heq ⟨j.1, Nat.lt_trans j.2 i.isLt⟩ j.2) p
  rw [hred ψ₁, hred ψ₂, hinit_eq]

/-- Prefix invariance for single-round projections `(offlineZ ω, offlineX j ω, offlineYHat j ω)`
for `j.1 < r.1` when two strategies agree on all rounds `< r.1`. -/
theorem map_offline_roundTuple_eq_of_eq_lt {m n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ψ₁ ψ₂ : OfflineStrategy Z X YHat m n}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ k, IsMarkovKernel (K_X k)]
    {j r : Fin n} (hjr : j.1 < r.1)
    (heq : ∀ k : Fin n, k.1 < r.1 → ψ₁.estimator k = ψ₂.estimator k) :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ₁ K_X).map
        (fun ω ↦ (offlineZ ω, offlineX j ω, offlineYHat j ω)) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ₂ K_X).map
        (fun ω ↦ (offlineZ ω, offlineX j ω, offlineYHat j ω)) := by
  let extTuple : ((Fin m → Z) × (Fin (j.1 + 1) → X) × (Fin j.1 → YHat)) × YHat →
      (Fin m → Z) × X × YHat := fun p ↦ (p.1.1, p.1.2.1 (Fin.last j.1), p.2)
  have hext : Measurable extTuple :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply (Fin.last j.1)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  have hfac : ∀ ψ : OfflineStrategy Z X YHat m n,
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
          (fun ω ↦ (offlineZ ω, offlineX j ω, offlineYHat j ω)) =
        (((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (offlinePreDecisionHist j)).map
          (fun h ↦ (h, ψ.estimator j h))).map extTuple := fun ψ ↦ by
    rw [← map_offlinePreDecisionHist_roundYHat, Measure.map_map hext (by fun_prop)]
    rfl
  rw [hfac ψ₁, hfac ψ₂,
    map_offlinePreDecisionHist_eq_of_eq_lt P_W P_ZW P_X1 P_YXW K_X j
      (fun k hk ↦ heq k (Nat.lt_trans hk hjr)),
    heq j hjr]

private def roundWYKernel {m : ℕ} (P_W : Measure W) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_YXW : Kernel (X × W) Y) (k : ℕ) :
    Kernel ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) (W × Y) :=
  ((P_ZW†P_W).comap Prod.fst measurable_fst) ⊗ₖ
    (P_YXW.comap
      (fun p : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) × W ↦
        (p.1.2.1 (Fin.last k), p.2))
      (((measurable_pi_apply (Fin.last k)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd))

private instance instIsMarkovKernelRoundWYKernel {m : ℕ} (P_W : Measure W)
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (k : ℕ) :
    IsMarkovKernel (roundWYKernel (YHat := YHat) P_W P_ZW P_YXW k) := by
  unfold roundWYKernel; infer_instance

private lemma roundWYKernel_apply {m : ℕ} (P_W : Measure W) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (k : ℕ)
    (h : (Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) :
    roundWYKernel P_W P_ZW P_YXW k h =
      (offlinePosterior P_W P_ZW h.1 : Measure W) ⊗ₘ
        P_YXW.comap (fun w : W ↦ (h.2.1 (Fin.last k), w))
          (measurable_const.prodMk measurable_id) := by
  unfold roundWYKernel
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs, offlinePosterior_toMeasure]
  rfl

private lemma map_offlinePreDecisionHist_wy {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n) :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (offlinePreDecisionHist i ω, (offlineW ω, offlineY i ω))) =
      ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (offlinePreDecisionHist i)) ⊗ₘ
        roundWYKernel P_W P_ZW P_YXW i.1 := by
  let k := i.1
  let ψ' := ψ.take (k + 1) i.isLt
  let K_X' : Fin k → Kernel (X × YHat) X :=
    fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right i.isLt 1)⟩
  have hL : (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
      (fun ω ↦ (offlinePreDecisionHist i ω, (offlineW ω, offlineY i ω))) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ' K_X').map (fun ω ↦
        (offlinePreDecisionHist (Fin.last k) ω, (offlineW ω, offlineY (Fin.last k) ω))) := by
    have hc : (fun ω : OfflineSample W Z X Y YHat m n ↦
          (offlinePreDecisionHist i ω, (offlineW ω, offlineY i ω))) =
        (fun ω : OfflineSample W Z X Y YHat m (k + 1) ↦ (offlinePreDecisionHist (Fin.last k) ω,
          (offlineW ω, offlineY (Fin.last k) ω))) ∘ takeOfflineSample (k + 1) i.isLt := by
      funext ω; refine Prod.ext (Prod.ext (by simp [takeOfflineSample]) (Prod.ext
        (funext fun j ↦ by simp [takeOfflineSample])
        (funext fun j ↦ by simp [takeOfflineSample]))) (by simp [takeOfflineSample, k])
    rw [hc, ← Measure.map_map (by fun_prop) (measurable_takeOfflineSample (k + 1) i.isLt),
      map_take_offlineMeasure (k + 1) i.isLt]; rfl
  have hR : (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (offlinePreDecisionHist i) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ' K_X').map (offlinePreDecisionHist (Fin.last k)) := by
    have hc : (offlinePreDecisionHist i : OfflineSample W Z X Y YHat m n → _) =
        offlinePreDecisionHist (Fin.last k) ∘ takeOfflineSample (k + 1) i.isLt := by
      funext ω; exact Prod.ext (by simp [takeOfflineSample]) (Prod.ext
        (funext fun j ↦ by simp [takeOfflineSample]) (funext fun j ↦ by simp [takeOfflineSample]))
    rw [hc, ← Measure.map_map (by fun_prop) (measurable_takeOfflineSample (k + 1) i.isLt),
      map_take_offlineMeasure (k + 1) i.isLt]; rfl
  rw [hL, hR]
  let H := (Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)
  let K_init : Fin (k - 1) → Kernel (X × YHat) X :=
    fun j ↦ K_X' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩
  let μ_prev := offlineMeasure P_W P_ZW P_X1 P_YXW ψ'.init K_init
  let κ_prev := offlineObsEstKernel P_X1 ψ'.init K_init
  let κ_nextX := offlineObsNextXKernel (Z := Z) (m := m) P_X1 K_X'
  let κ_UX : Kernel (Fin m → Z) ((Fin k → X × YHat) × X) := κ_prev ⊗ₖ κ_nextX
  let μ_succ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ' K_X'
  have _ : IsMarkovKernel κ_prev := instIsMarkovKernelOfflineObsEstKernel P_X1 ψ'.init K_init
  let toHW_prev : OfflineSample W Z X Y YHat m k × X → H × W :=
    fun q ↦ (mkPreDecisionHist (offlineZ q.1) (offlineObsEst q.1) q.2, offlineW q.1)
  have htoHW_prev : Measurable toHW_prev :=
    (measurable_mkPreDecisionHist.comp
      (((measurable_offlineZ.prodMk measurable_offlineObsEst).comp measurable_fst).prodMk
        measurable_snd)).prodMk (measurable_offlineW.comp measurable_fst)
  have hHW_prev : (μ_prev ⊗ₘ offlineNextObsKernel P_X1 K_X').map toHW_prev =
      μ_succ.map (fun ω ↦ (offlinePreDecisionHist (Fin.last k) ω, offlineW ω)) := by
    dsimp [μ_succ]
    rw [offlineMeasure_succ, Measure.map_map (by fun_prop) measurable_snoc_triple_local,
      show ((fun ω ↦ (offlinePreDecisionHist (Fin.last k) ω, offlineW ω)) ∘
          fun p : OfflineSample W Z X Y YHat m k × (X × Y × YHat) ↦
            (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
        toHW_prev ∘ Prod.map id Prod.fst by
        funext ⟨ω, t⟩; simp [toHW_prev, offlinePreDecisionHist_snoc_last],
      ← Measure.map_map htoHW_prev (measurable_id.prodMap measurable_fst)]
    congr 1
    simpa [Measure.map_id] using (map_prodMap_compProd μ_prev
      (offlineStepKernel P_X1 K_X' P_YXW (ψ'.estimator (Fin.last k))
        (ψ'.measurable_estimator (Fin.last k)))
      (offlineNextObsKernel P_X1 K_X') measurable_id measurable_fst (fun ω ↦ by
        rw [offlineStepKernel_apply]; exact Measure.fst_compProd _ _)).symm
  have hHW : μ_succ.map (fun ω ↦ (offlinePreDecisionHist (Fin.last k) ω, offlineW ω)) =
      (μ_succ.map (offlinePreDecisionHist (Fin.last k))) ⊗ₘ
        (P_ZW†P_W).comap Prod.fst measurable_fst := by
    let projWZU : OfflineSample W Z X Y YHat m k → (W × (Fin m → Z)) × (Fin k → X × YHat) :=
      fun ω ↦ ((offlineW ω, offlineZ ω), offlineObsEst ω)
    have hprojWZU : Measurable projWZU := by fun_prop
    have hmap_WZU_X :
        (μ_prev ⊗ₘ offlineNextObsKernel P_X1 K_X').map (Prod.map projWZU id) =
          ((P_W ⊗ₘ P_ZW) ⊗ₘ κ_prev.comap Prod.snd measurable_snd) ⊗ₘ
            κ_nextX.comap (fun p : (W × (Fin m → Z)) × (Fin k → X × YHat) ↦ (p.1.2, p.2))
              (by fun_prop) := by
      rw [← map_wz_obsEst_offlineMeasure P_W P_ZW P_X1 P_YXW ψ'.init K_init]
      exact map_prodMap_compProd μ_prev _ _ hprojWZU measurable_id fun ω ↦ by
        rw [Measure.map_id]; exact (offlineObsNextXKernel_eq_offlineNextObsKernel P_X1 K_X' ω).symm
    have hassoc_UX :
        (((P_W ⊗ₘ P_ZW) ⊗ₘ κ_prev.comap Prod.snd measurable_snd) ⊗ₘ
            κ_nextX.comap (fun p : (W × (Fin m → Z)) × (Fin k → X × YHat) ↦ (p.1.2, p.2))
              (by fun_prop)).map MeasurableEquiv.prodAssoc =
          (P_W ⊗ₘ P_ZW) ⊗ₘ κ_UX.comap Prod.snd measurable_snd := by
      rw [Measure.compProd_assoc']; congr 1; ext wz s hs; dsimp only [κ_UX]
      rw [Kernel.comap_apply, Kernel.compProd_apply hs, Kernel.compProd_apply hs]; rfl
    have hmk_q : Measurable (fun q : (Fin m → Z) × ((Fin k → X × YHat) × X) ↦
        mkPreDecisionHist q.1 q.2.1 q.2.2) :=
      measurable_mkPreDecisionHist.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    let reord_UX : (W × (Fin m → Z)) × ((Fin k → X × YHat) × X) →
        ((Fin m → Z) × ((Fin k → X × YHat) × X)) × W := fun p ↦ ((p.1.2, p.2), p.1.1)
    have hreord_UX : Measurable reord_UX := by fun_prop
    have hLHS_chain : μ_succ.map (fun ω ↦ (offlinePreDecisionHist (Fin.last k) ω, offlineW ω)) =
        (((P_ZW ∘ₘ P_W) ⊗ₘ κ_UX) ⊗ₘ (P_ZW†P_W).comap Prod.fst measurable_fst).map
          (Prod.map (fun q ↦ mkPreDecisionHist q.1 q.2.1 q.2.2) id) := by
      rw [← hHW_prev, ← compProd_posterior_swap_comm P_W P_ZW κ_UX, ← hassoc_UX, ← hmap_WZU_X,
        Measure.map_map hreord_UX MeasurableEquiv.prodAssoc.measurable,
        Measure.map_map (hreord_UX.comp MeasurableEquiv.prodAssoc.measurable)
          (hprojWZU.prodMap measurable_id),
        Measure.map_map (hmk_q.prodMap measurable_id)
          ((hreord_UX.comp MeasurableEquiv.prodAssoc.measurable).comp
            (hprojWZU.prodMap measurable_id))]
      rfl
    have hcomm := map_prodMap_compProd ((P_ZW ∘ₘ P_W) ⊗ₘ κ_UX)
      ((P_ZW†P_W).comap Prod.fst measurable_fst) ((P_ZW†P_W).comap Prod.fst measurable_fst)
      hmk_q measurable_id (fun q ↦ by simp [mkPreDecisionHist])
    have hH_marg : ((P_ZW ∘ₘ P_W) ⊗ₘ κ_UX).map (fun q ↦ mkPreDecisionHist q.1 q.2.1 q.2.2) =
        μ_succ.map (offlinePreDecisionHist (Fin.last k)) := by
      rw [← Measure.fst_map_prodMk (measurable_offlinePreDecisionHist (Fin.last k))
        measurable_offlineW, hLHS_chain, hcomm, Measure.fst_compProd]
    rw [hLHS_chain, hcomm, hH_marg]; rfl
  let η_Y : Kernel (H × W) Y := P_YXW.comap
    (fun hw : H × W ↦ (hw.1.2.1 (Fin.last k), hw.2))
    (((measurable_pi_apply (Fin.last k)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  let κ_XY_prev : Kernel (OfflineSample W Z X Y YHat m k) (X × Y) :=
    offlineNextObsKernel P_X1 K_X' ⊗ₖ
      P_YXW.comap (fun p : OfflineSample W Z X Y YHat m k × X ↦ (p.2, p.1.1)) (by fun_prop)
  have hg_xy : Measurable (Prod.map (id : X → X) (Prod.fst : Y × YHat → Y)) :=
    measurable_id.prodMap measurable_fst
  have hstep_XY :
      (μ_prev ⊗ₘ offlineStepKernel P_X1 K_X' P_YXW (ψ'.estimator (Fin.last k))
          (ψ'.measurable_estimator (Fin.last k))).map
          (Prod.map id (Prod.map (id : X → X) (Prod.fst : Y × YHat → Y))) =
        μ_prev ⊗ₘ κ_XY_prev := by
    simpa [Measure.map_id] using map_prodMap_compProd μ_prev _ κ_XY_prev measurable_id hg_xy
      fun ω ↦ by
        rw [offlineStepKernel_apply]
        have hm2 := map_prodMap_compProd (offlineNextObsKernel P_X1 K_X' ω)
          (offlineYZKernel P_YXW (ψ'.estimator (Fin.last k))
            (ψ'.measurable_estimator (Fin.last k)) ω)
          (P_YXW.comap (fun x : X ↦ (x, ω.1)) (measurable_id.prodMk measurable_const))
          measurable_id (measurable_fst (β := YHat))
          (fun x ↦ by rw [offlineYZKernel_apply, Kernel.comap_apply]; exact Measure.fst_prod)
        have hker : (offlineNextObsKernel P_X1 K_X' ω) ⊗ₘ
            P_YXW.comap (fun x : X ↦ (x, ω.1)) (measurable_id.prodMk measurable_const) =
            κ_XY_prev ω := by
          ext s hs; rw [Measure.compProd_apply hs, Kernel.compProd_apply hs]; rfl
        simpa [Measure.map_id, hker] using hm2
  have hHWY : ((μ_prev ⊗ₘ κ_XY_prev).map MeasurableEquiv.prodAssoc.symm).map
      (Prod.map toHW_prev id) =
      (μ_succ.map (fun ω ↦ (offlinePreDecisionHist (Fin.last k) ω, offlineW ω))) ⊗ₘ η_Y := by
    rw [Measure.compProd_assoc, ← hHW_prev]
    exact map_prodMap_compProd _ _ η_Y htoHW_prev measurable_id
      (fun q ↦ by simp [η_Y, toHW_prev, mkPreDecisionHist])
  have hfinal_assoc :
      (((μ_succ.map (fun ω ↦ (offlinePreDecisionHist (Fin.last k) ω, offlineW ω))) ⊗ₘ η_Y).map
        MeasurableEquiv.prodAssoc) =
      (μ_succ.map (offlinePreDecisionHist (Fin.last k))) ⊗ₘ roundWYKernel P_W P_ZW P_YXW k := by
    rw [hHW, Measure.compProd_assoc']; rfl
  rw [← hfinal_assoc, ← hHWY]; dsimp [μ_succ]
  rw [offlineMeasure_succ, Measure.map_map (by fun_prop) measurable_snoc_triple_local, ← hstep_XY,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hg_xy),
    Measure.map_map (htoHW_prev.prodMap measurable_id)
      (MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap hg_xy)),
    Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((htoHW_prev.prodMap measurable_id).comp
        (MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap hg_xy)))]
  congr 1; funext ⟨ω, t⟩
  simp [toHW_prev, offlinePreDecisionHist_snoc_last, MeasurableEquiv.prodAssoc]

private lemma roundLoss_setIntegral_and_integrable {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    (hInt : Integrable (fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X)) :
    let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
    let G := fun h : (Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat) ↦
      posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW h.1)
        (h.2.1 (Fin.last i.1)) (ψ.estimator i h)
    Integrable (fun ω ↦ G (offlinePreDecisionHist i ω)) μ ∧
      ∀ E : Set ((Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)), MeasurableSet E →
        ∫ ω in offlinePreDecisionHist i ⁻¹' E,
            ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω) ∂μ =
          ∫ ω in offlinePreDecisionHist i ⁻¹' E, G (offlinePreDecisionHist i ω) ∂μ := by
  let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
  let H := (Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)
  let ν_H := μ.map (offlinePreDecisionHist i)
  let κ_i := roundWYKernel (YHat := YHat) P_W P_ZW P_YXW i.1
  let F : H × (W × Y) → ℝ := fun p ↦ ℓ (p.1.2.1 (Fin.last i.1), p.2.2, ψ.estimator i p.1)
  let G : H → ℝ := fun h ↦ posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW h.1)
    (h.2.1 (Fin.last i.1)) (ψ.estimator i h)
  have _ : IsProbabilityMeasure ν_H :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_offlinePreDecisionHist i).aemeasurable).mpr inferInstance
  have hF_meas : Measurable F :=
    hℓ.comp ((((measurable_pi_apply (Fin.last i.1)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_snd.comp measurable_snd).prodMk
          ((ψ.measurable_estimator i).comp measurable_fst)))
  have hG_meas : Measurable G :=
    (measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk
        (((measurable_pi_apply (Fin.last i.1)).comp (measurable_fst.comp measurable_snd)).prodMk
          (ψ.measurable_estimator i)))
  have hℓ_ω : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)) :=
    hℓ.comp
      ((measurable_offlineX i).prodMk ((measurable_offlineY i).prodMk (measurable_offlineYHat i)))
  have hpair_ω : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlinePreDecisionHist i ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))) :=
    (measurable_offlinePreDecisionHist i).prodMk hℓ_ω
  have hpair_law : μ.map (fun ω ↦
        (offlinePreDecisionHist i ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))) =
      (ν_H ⊗ₘ κ_i).map (fun p : H × (W × Y) ↦ (p.1, F p)) := by
    have hdet := map_round_replace_yhat P_W P_ZW P_X1 P_YXW ψ K_X i
      (fun q ↦ (q.1, ℓ (q.1.2.1 (Fin.last i.1), q.2.2.1, q.2.2.2)))
      (measurable_fst.prodMk (hℓ.comp
        ((((measurable_pi_apply (Fin.last i.1)).comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
          (((measurable_fst.comp measurable_snd).comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).comp measurable_snd)))))
    have hLHS : (fun ω : OfflineSample W Z X Y YHat m n ↦ (offlinePreDecisionHist i ω,
          ℓ ((offlinePreDecisionHist i ω).2.1 (Fin.last i.1), offlineY i ω, offlineYHat i ω))) =
        fun ω : OfflineSample W Z X Y YHat m n ↦
          (offlinePreDecisionHist i ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)) := by
      funext ω; simp
    rw [← hLHS, hdet, ← map_offlinePreDecisionHist_wy P_W P_ZW P_X1 P_YXW ψ K_X i,
      Measure.map_map (measurable_fst.prodMk hF_meas) (by fun_prop)]
    rfl
  have hF_int : Integrable F (ν_H ⊗ₘ κ_i) := by
    have h2 : μ.map (fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)) =
        (ν_H ⊗ₘ κ_i).map F := by
      have hsnd := congr_arg (fun m ↦ m.map Prod.snd) hpair_law
      rw [Measure.map_map measurable_snd hpair_ω,
        Measure.map_map measurable_snd (measurable_fst.prodMk hF_meas)] at hsnd
      exact hsnd
    have hmap_int : Integrable id (μ.map fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)) :=
      (integrable_map_measure aestronglyMeasurable_id hℓ_ω.aemeasurable).mpr hInt
    rw [h2, integrable_map_measure aestronglyMeasurable_id hF_meas.aemeasurable] at hmap_int
    exact hmap_int
  obtain ⟨hae_F, hnorm_F⟩ := (Measure.integrable_compProd_iff hF_int.aestronglyMeasurable).mp hF_int
  have hae_G : G =ᵐ[ν_H] fun h ↦ ∫ wy, F (h, wy) ∂(κ_i h) := by
    filter_upwards [hae_F] with h hh
    change Integrable (fun wy ↦ F (h, wy)) (roundWYKernel P_W P_ZW P_YXW i.1 h) at hh
    rw [roundWYKernel_apply] at hh
    dsimp [κ_i]
    rw [roundWYKernel_apply]
    exact posteriorExpectedLoss_eq_integral_compProd P_YXW (offlinePosterior P_W P_ZW h.1)
      (h.2.1 (Fin.last i.1)) (ψ.estimator i h) hh
  have hG_int_ν : Integrable G ν_H :=
    Integrable.mono' hnorm_F hG_meas.aestronglyMeasurable
      (hae_G.mono fun h hh ↦ by rw [hh]; exact norm_integral_le_integral_norm _)
  have hG_int_μ : Integrable (fun ω ↦ G (offlinePreDecisionHist i ω)) μ :=
    (integrable_map_measure hG_meas.aestronglyMeasurable
      (measurable_offlinePreDecisionHist i).aemeasurable).mp hG_int_ν
  refine ⟨hG_int_μ, fun E hE ↦ ?_⟩
  have hsetL :
      ∫ ω in offlinePreDecisionHist i ⁻¹' E, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω) ∂μ =
        ∫ p in E ×ˢ univ, F p ∂(ν_H ⊗ₘ κ_i) := by
    have hpre1 : offlinePreDecisionHist (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat)
          (m := m) i ⁻¹' E =
        (fun ω : OfflineSample W Z X Y YHat m n ↦
          (offlinePreDecisionHist i ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))) ⁻¹'
          (E ×ˢ univ) := by ext ω; simp
    have hsnd : AEStronglyMeasurable ((E ×ˢ (univ : Set ℝ)).indicator (Prod.snd : H × ℝ → ℝ))
        (μ.map fun ω ↦
          (offlinePreDecisionHist i ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))) :=
      (measurable_snd.indicator (hE.prod MeasurableSet.univ)).aestronglyMeasurable
    rw [hpre1, ← integral_indicator (hpair_ω (hE.prod MeasurableSet.univ)),
      show (fun ω ↦ ((fun ω ↦ (offlinePreDecisionHist i ω,
            ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))) ⁻¹' (E ×ˢ univ)).indicator
          (fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)) ω) =
        fun ω ↦ (E ×ˢ (univ : Set ℝ)).indicator Prod.snd
          (offlinePreDecisionHist i ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)) by rfl,
      ← integral_map hpair_ω.aemeasurable hsnd, hpair_law,
      integral_map (measurable_fst.prodMk hF_meas).aemeasurable
        (measurable_snd.indicator (hE.prod MeasurableSet.univ)).aestronglyMeasurable,
      show (fun p : H × (W × Y) ↦ (E ×ˢ (univ : Set ℝ)).indicator Prod.snd (p.1, F p)) =
        (E ×ˢ (univ : Set (W × Y))).indicator F by
        ext p; by_cases hp : p.1 ∈ E <;> simp [hp],
      integral_indicator (hE.prod MeasurableSet.univ)]
  rw [hsetL, Measure.setIntegral_compProd hE MeasurableSet.univ hF_int.integrableOn]
  simp only [Measure.restrict_univ]
  rw [setIntegral_congr_ae hE (hae_G.symm.mono fun h hh _ ↦ hh),
    setIntegral_map hE hG_meas.aestronglyMeasurable
      (measurable_offlinePreDecisionHist i).aemeasurable]

private lemma measurable_roundPosteriorLoss {m : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (k : ℕ) :
    Measurable (fun q : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) × YHat ↦
      posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW q.1.1)
        (q.1.2.1 (Fin.last k)) q.2) := by
  have hq1 : Measurable (fun q : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) × YHat ↦
      offlinePosterior P_W P_ZW q.1.1) :=
    (measurable_offlinePosterior P_W P_ZW).comp (measurable_fst.comp measurable_fst)
  have hq2 : Measurable (fun q : ((Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat)) × YHat ↦
      (q.1.2.1 (Fin.last k), q.2)) :=
    ((measurable_pi_apply (Fin.last k)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  exact (measurable_posteriorExpectedLoss P_YXW hℓ).comp (hq1.prodMk hq2)

/-- Round-wise expectation and integrability identity for **Theorem 1 (`th:loss_LDI`)**:
$\mathbb{E}[\ell(X_i, Y_i, \widehat{Y}_i)] =
\mathbb{E}[\tilde{\ell}(\pi_m, X_i, \widehat{Y}_i)]$. -/
theorem integral_offline_roundLoss_eq {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    (hInt : Integrable (fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X)) :
    Integrable (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX i ω) (offlineYHat i ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) ∧
    ∫ ω, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω)
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X =
      ∫ ω, posteriorExpectedLoss P_YXW ℓ
          (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX i ω) (offlineYHat i ω)
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X := by
  obtain ⟨hG_int, hset⟩ :=
    roundLoss_setIntegral_and_integrable P_W P_ZW P_X1 P_YXW hℓ ψ K_X i hInt
  have hae : (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
      (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX i ω) (offlineYHat i ω)) =ᵐ[
        offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X]
      fun ω ↦ posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX i ω) (ψ.estimator i (offlinePreDecisionHist i ω)) := by
    simpa using ae_eq_real_of_roundYHat P_W P_ZW P_X1 P_YXW ψ K_X i
      (measurable_roundPosteriorLoss P_W P_ZW P_YXW hℓ i.1)
  have huniv := hset univ MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ, offlinePreDecisionHist_fst,
    offlinePreDecisionHist_obs_last] at huniv hG_int
  exact ⟨hG_int.congr hae.symm, huniv.trans (integral_congr_ae hae.symm)⟩

/-- Conditional expectation identity from Appendix A Eqs. `eq:pf_LDI_loss_1`–`eq:pf_LDI_loss_2`
(`BL_DI_v1.tex:915-921`): conditioning $\ell(X_i, Y_i, \widehat{Y}_i)$ on
$\sigma(Z^m, X^{i+1}, \widehat{Y}^i)$ yields $\tilde{\ell}(\pi_m, X_i, \widehat{Y}_i)$ a.e. -/
theorem offline_condExp_roundLoss_ae_eq {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    (hInt : Integrable (fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X)) :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X)[
        fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω) |
        MeasurableSpace.comap (offlinePreDecisionHist i) inferInstance] =ᵐ[
      offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X]
      fun ω ↦ posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX i ω) (offlineYHat i ω) := by
  obtain ⟨hG_int, hset⟩ :=
    roundLoss_setIntegral_and_integrable P_W P_ZW P_X1 P_YXW hℓ ψ K_X i hInt
  let G := fun h : (Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat) ↦
    posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW h.1)
      (h.2.1 (Fin.last i.1)) (ψ.estimator i h)
  have hG_meas : Measurable G :=
    (measurable_roundPosteriorLoss P_W P_ZW P_YXW hℓ i.1).comp
      (measurable_id.prodMk (ψ.measurable_estimator i))
  have hG_sm : StronglyMeasurable[MeasurableSpace.comap (offlinePreDecisionHist i) inferInstance]
      (fun ω : OfflineSample W Z X Y YHat m n ↦ G (offlinePreDecisionHist i ω)) :=
    (hG_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hce : (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X)[
      fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω) |
      MeasurableSpace.comap (offlinePreDecisionHist i) inferInstance] =ᵐ[
      offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X]
      fun ω ↦ G (offlinePreDecisionHist i ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq
      (measurable_offlinePreDecisionHist i).comap_le hInt
      (fun _ _ _ ↦ hG_int.integrableOn) ?_ hG_sm.aestronglyMeasurable).symm
    rintro s ⟨E, hE, rfl⟩ _
    exact (hset E hE).symm
  have hae : (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
      (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX i ω) (offlineYHat i ω)) =ᵐ[
        offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X]
      fun ω ↦ G (offlinePreDecisionHist i ω) := by
    simpa [G] using ae_eq_real_of_roundYHat P_W P_ZW P_X1 P_YXW ψ K_X i
      (measurable_roundPosteriorLoss P_W P_ZW P_YXW hℓ i.1)
  exact hce.trans hae.symm

/-- **Theorem 1 (`th:loss_LDI`, `BL_DI_v1.tex:285-294`, integrable form)**: For any offline-learned
estimation strategy $\psi_m^n$ whose per-round losses are integrable, its expected inference loss
equals the posterior-reduced inference loss $J(\psi_m^n)$. -/
theorem offlineInferenceLoss_eq_offlineReducedLoss {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (hInt : ∀ i : Fin n, Integrable (fun ω ↦ ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X)) :
    offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X =
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  have hround := fun i : Fin n ↦
    integral_offline_roundLoss_eq P_W P_ZW P_X1 P_YXW hℓ ψ K_X i (hInt i)
  rw [offlineInferenceLoss_def, offlineReducedLoss_def,
    integral_finsetSum _ (fun i _ ↦ hInt i),
    integral_finsetSum _ (fun i _ ↦ (hround i).1)]
  exact Finset.sum_congr rfl fun i _ ↦ (hround i).2

/-- **Theorem 1 (`th:loss_LDI`, `BL_DI_v1.tex:285-294`, bounded-loss form)**: Under a uniform bound
$|\ell(x, y, \hat y)| \le M$, `offlineInferenceLoss` equals `offlineReducedLoss` for every offline
strategy $\psi_m^n$. -/
theorem offlineInferenceLoss_eq_offlineReducedLoss_of_bdd {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X =
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  obtain ⟨M, hM⟩ := hbdd
  refine offlineInferenceLoss_eq_offlineReducedLoss P_W P_ZW P_X1 P_YXW hℓ ψ K_X fun i ↦ ?_
  exact Integrable.of_bound
    (hℓ.comp ((measurable_offlineX i).prodMk
      ((measurable_offlineY i).prodMk (measurable_offlineYHat i)))).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM _)

end Theorem1ReducedLoss

/-! ### Lemma 2: $(\pi_m, X_i)_{i=1}^n$ as a controlled Markov chain -/

section Lemma2ControlledMarkov

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma compProd_prefix_nextObs {m n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    let U := takeOfflineSample (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m)
      (i + 1) (Nat.le_of_lt hi)
    let φ : OfflineSample W Z X Y YHat m (i + 1) → X × YHat :=
      fun u ↦ (offlineX (Fin.last i) u, offlineYHat (Fin.last i) u)
    ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map U) ⊗ₘ
        (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap φ (by fun_prop) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (fun ω ↦ (U ω, offlineX ⟨i + 1, hi⟩ ω)) := by
  intro U φ
  let K_X2 : Fin (i + 1) → Kernel (X × YHat) X :=
    fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hi 1)⟩
  have hU_eq : (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map U =
      offlineMeasure P_W P_ZW P_X1 P_YXW (ψ.take (i + 2) hi).init
        (fun j : Fin i ↦ K_X2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le (i + 1) 1)⟩) := by
    dsimp [U, takeOfflineSample]
    rw [map_take_offlineMeasure (i + 1) (Nat.le_of_lt hi) P_W P_ZW P_X1 P_YXW ψ K_X]
    congr 1; ext j p; simp
  have hproj : Measurable (fun ω : OfflineSample W Z X Y YHat m (i + 2) ↦
      ((ω.1, ω.2.1, Fin.init ω.2.2), offlineX (Fin.last (i + 1)) ω)) :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j : Fin (i + 1) ↦
        (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_offlineX (Fin.last (i + 1)))
  have hUV_eq : (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
      (fun ω ↦ (U ω, offlineX ⟨i + 1, hi⟩ ω)) =
      (offlineMeasure P_W P_ZW P_X1 P_YXW (ψ.take (i + 2) hi) K_X2).map
        (fun ω ↦ ((ω.1, ω.2.1, Fin.init ω.2.2), offlineX (Fin.last (i + 1)) ω)) := by
    have hc : (fun ω ↦ (U ω, offlineX ⟨i + 1, hi⟩ ω)) =
        (fun ω : OfflineSample W Z X Y YHat m (i + 2) ↦
          ((ω.1, ω.2.1, Fin.init ω.2.2), offlineX (Fin.last (i + 1)) ω)) ∘
          takeOfflineSample (i + 2) hi := by
      funext ω; simp [U, takeOfflineSample, Fin.init_def]
    rw [hc, ← Measure.map_map hproj (measurable_takeOfflineSample (i + 2) hi),
      map_take_offlineMeasure (i + 2) hi]; rfl
  rw [hU_eq, hUV_eq]; symm
  rw [offlineMeasure_succ, Measure.map_map hproj measurable_snoc_triple_local,
    show ((fun ω : OfflineSample W Z X Y YHat m (i + 2) ↦
        ((ω.1, ω.2.1, Fin.init ω.2.2), offlineX (Fin.last (i + 1)) ω)) ∘
      fun p : OfflineSample W Z X Y YHat m (i + 1) × (X × Y × YHat) ↦
        (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
      Prod.map id Prod.fst by funext ⟨u, t⟩; simp [Fin.init_def]]
  simpa [Measure.map_id] using map_prodMap_compProd _
    (offlineStepKernel P_X1 K_X2 P_YXW ((ψ.take (i + 2) hi).estimator (Fin.last (i + 1)))
      ((ψ.take (i + 2) hi).measurable_estimator (Fin.last (i + 1))))
    ((K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap φ (by fun_prop))
    measurable_id measurable_fst fun u ↦ by
      rw [offlineStepKernel_apply, ← Measure.fst, Measure.fst_compProd,
        offlineNextObsKernel_succ_apply]; simp [φ, K_X2]

/-- Semidirect-product transition law of `((\pi_m, (X_i, \widehat{Y}_i)), X_{i+1})` under
`offlineMeasure`: given $(\pi_m, X_i, \widehat{Y}_i)$, $X_{i+1}$ is distributed according to
$K_{X_{i+1}|X_i,\widehat{Y}_i}(X_i, \widehat{Y}_i)$ independently of $\pi_m$. -/
theorem compProd_offline_stateAction_nextObs {m n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω),
          (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω)))) ⊗ₘ
        (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap Prod.snd measurable_snd =
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ ((offlinePosterior P_W P_ZW (offlineZ ω),
          (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω)), offlineX ⟨i + 1, hi⟩ ω)) := by
  let U := takeOfflineSample (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m)
    (i + 1) (Nat.le_of_lt hi)
  let sa : OfflineSample W Z X Y YHat m (i + 1) → ProbabilityMeasure W × (X × YHat) :=
    fun u ↦ (offlinePosterior P_W P_ZW (offlineZ u),
      (offlineX (Fin.last i) u, offlineYHat (Fin.last i) u))
  have hsa : Measurable sa :=
    ((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
      ((measurable_offlineX _).prodMk (measurable_offlineYHat _))
  have hstep := map_prodMap_compProd ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map U)
    ((K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap
      (fun u ↦ (offlineX (Fin.last i) u, offlineYHat (Fin.last i) u)) (by fun_prop))
    ((K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap Prod.snd measurable_snd)
    hsa measurable_id (fun u ↦ by simp [sa])
  rw [compProd_prefix_nextObs hi P_W P_ZW P_X1 P_YXW ψ K_X,
    Measure.map_map hsa (measurable_takeOfflineSample _ _),
    Measure.map_map (hsa.prodMap measurable_id)
      ((measurable_takeOfflineSample _ _).prodMk (measurable_offlineX _))] at hstep
  have hL : sa ∘ U = fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω),
      (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω)) := by funext ω; simp [sa, U]
  have hR : Prod.map sa id ∘ (fun ω ↦ (U ω, offlineX ⟨i + 1, hi⟩ ω)) = fun ω ↦
      ((offlinePosterior P_W P_ZW (offlineZ ω),
        (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω)), offlineX ⟨i + 1, hi⟩ ω) := by
    funext ω; simp [sa, U]
  rw [hL, hR] at hstep; exact hstep.symm

/-- **Lemma 2 (`lm:controlled_MC_LDI`, `BL_DI_v1.tex:327-333`, kernel form)**: Conditioning the
event $(\pi_m, X_{i+1}) \in A \times B$ on $(\pi_m, X^{i+1}, \widehat{Y}^{i+1})$ yields
$\mathbb{I}\{\pi_m \in A\}\, K_{X_{i+1}|X_i,\widehat{Y}_i}(B \mid X_i, \widehat{Y}_i)$ a.e. -/
theorem offline_controlled_markov_kernel_ae_eq {m n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {A : Set (ProbabilityMeasure W)} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
    let hist_i := fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlinePosterior P_W P_ZW (offlineZ ω),
        fun j : Fin (i + 1) ↦ offlineX ⟨j.1, by omega⟩ ω,
        fun j : Fin (i + 1) ↦ offlineYHat ⟨j.1, by omega⟩ ω)
    μ⟦(fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω), offlineX ⟨i + 1, hi⟩ ω)) ⁻¹' (A ×ˢ B) |
        MeasurableSpace.comap hist_i inferInstance⟧ =ᵐ[μ]
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (offlinePosterior P_W P_ZW (offlineZ ω)) *
        (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩
          (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω)).real B := by
  intro μ hist_i
  let U := takeOfflineSample (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m)
    (i + 1) (Nat.le_of_lt hi)
  let φ : OfflineSample W Z X Y YHat m (i + 1) → X × YHat :=
    fun u ↦ (offlineX (Fin.last i) u, offlineYHat (Fin.last i) u)
  have hhist_meas : Measurable hist_i :=
    ((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
      ((Measurable.of_eval fun j : Fin (i + 1) ↦ measurable_offlineX ⟨j.1, by omega⟩).prodMk
        (Measurable.of_eval fun j : Fin (i + 1) ↦ measurable_offlineYHat ⟨j.1, by omega⟩))
  have hm_low : MeasurableSpace.comap (φ ∘ U) inferInstance ≤
      MeasurableSpace.comap hist_i inferInstance :=
    comap_le_of_eq_comp
      ((((measurable_pi_apply (Fin.last i)).comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_pi_apply (Fin.last i)).comp (measurable_snd.comp measurable_snd)))
      (by funext ω; simp [φ, U, hist_i])
  have hm_high : MeasurableSpace.comap hist_i inferInstance ≤
      MeasurableSpace.comap U inferInstance :=
    comap_le_of_eq_comp
      (((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
        ((Measurable.of_eval fun j : Fin (i + 1) ↦ measurable_offlineX j).prodMk
          (Measurable.of_eval fun j : Fin (i + 1) ↦ measurable_offlineYHat j)))
      (by funext ω; ext : 1; · simp [hist_i, U]
          ext : 1 <;> { funext j; simp [hist_i, U] })
  have hX_ce := condExp_indicator_eq_of_compProd_comap (measurable_takeOfflineSample _ _)
    (measurable_offlineX ⟨i + 1, hi⟩) (by fun_prop) (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
    (compProd_prefix_nextObs hi P_W P_ZW P_X1 P_YXW ψ K_X) hm_low hm_high hB
  let indA : OfflineSample W Z X Y YHat m n → ℝ :=
    fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (offlinePosterior P_W P_ZW (offlineZ ω))
  have hindA_sm : StronglyMeasurable[MeasurableSpace.comap hist_i inferInstance] indA :=
    stronglyMeasurable_const.indicator
      ((measurable_fst.comp (Measurable.of_comap_le (f := hist_i) le_rfl)) hA)
  have hprod_ind :
      ((fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω), offlineX ⟨i + 1, hi⟩ ω)) ⁻¹'
          (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) =
        indA * ((offlineX ⟨i + 1, hi⟩ ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : offlinePosterior P_W P_ZW ω.2.1 ∈ A <;>
      by_cases h2 : (ω.2.2 ⟨i + 1, hi⟩).1 ∈ B <;> simp [indA, h1, h2]
  have hpull := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hhist_meas.comap_le hindA_sm
    ((integrable_const (1 : ℝ)).indicator (measurable_offlineX ⟨i + 1, hi⟩ hB)) 1
    (Eventually.of_forall fun ω ↦ by
      by_cases h1 : offlinePosterior P_W P_ZW ω.2.1 ∈ A <;> simp [indA, h1])
  change μ[((fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω), offlineX ⟨i + 1, hi⟩ ω)) ⁻¹'
      (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap hist_i inferInstance] =ᵐ[μ] _
  rw [hprod_ind]
  filter_upwards [hpull, hX_ce] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  have hxy : φ (U ω) = (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω) := by simp [φ, U]
  rw [h1, h2]; exact congr_arg (fun p ↦ indA ω * (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ p).real B) hxy

/-- **Lemma 2 (`lm:controlled_MC_LDI`, `BL_DI_v1.tex:327-333`, Eq. `eq:pf_controlled_MC_LDI`)**:
$\mathbb{P}[(\pi_m, X_{i+1}) \in A \times B \mid \pi_m, X^i, \widehat{Y}^i] =
\mathbb{I}\{\pi_m \in A\}\, \mathbb{P}[X_{i+1} \in B \mid X_i, \widehat{Y}_i]$ a.e. -/
theorem offline_controlled_markov_condExp_ae_eq {m n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {A : Set (ProbabilityMeasure W)} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
    let hist_i := fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlinePosterior P_W P_ZW (offlineZ ω),
        fun j : Fin (i + 1) ↦ offlineX ⟨j.1, by omega⟩ ω,
        fun j : Fin (i + 1) ↦ offlineYHat ⟨j.1, by omega⟩ ω)
    μ⟦(fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω), offlineX ⟨i + 1, hi⟩ ω)) ⁻¹' (A ×ˢ B) |
        MeasurableSpace.comap hist_i inferInstance⟧ =ᵐ[μ]
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (offlinePosterior P_W P_ZW (offlineZ ω)) *
        (μ⟦offlineX ⟨i + 1, hi⟩ ⁻¹' B |
          MeasurableSpace.comap
            (fun ω ↦ (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω))
            inferInstance⟧) ω := by
  intro μ hist_i
  let U := takeOfflineSample (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m)
    (i + 1) (Nat.le_of_lt hi)
  let φ : OfflineSample W Z X Y YHat m (i + 1) → X × YHat :=
    fun u ↦ (offlineX (Fin.last i) u, offlineYHat (Fin.last i) u)
  let pair_i : OfflineSample W Z X Y YHat m n → X × YHat :=
    fun ω ↦ (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω)
  have hpair_eq : φ ∘ U = pair_i := by funext ω; simp [φ, U, pair_i]
  have hm_high :
      MeasurableSpace.comap pair_i inferInstance ≤ MeasurableSpace.comap U inferInstance :=
    comap_le_of_eq_comp ((measurable_offlineX _).prodMk (measurable_offlineYHat _)) hpair_eq.symm
  have hX_pair := condExp_indicator_eq_of_compProd_comap (measurable_takeOfflineSample _ _)
    (measurable_offlineX ⟨i + 1, hi⟩) (by fun_prop) (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
    (compProd_prefix_nextObs hi P_W P_ZW P_X1 P_YXW ψ K_X) (by rw [hpair_eq]) hm_high hB
  filter_upwards [offline_controlled_markov_kernel_ae_eq hi P_W P_ZW P_X1 P_YXW ψ K_X hA hB,
    hX_pair] with ω h1 h2
  rw [h1]
  change _ = _ * (μ⟦offlineX ⟨i + 1, hi⟩ ⁻¹' B | MeasurableSpace.comap pair_i inferInstance⟧) ω
  rw [h2]
  exact congr_arg (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) (offlinePosterior P_W P_ZW (offlineZ ω)) *
    (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ p).real B) (congr_fun hpair_eq ω).symm

end Lemma2ControlledMarkov

end Papers.arxiv_2301_00032
