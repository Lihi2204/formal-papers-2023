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

public import Papers.arxiv_2305_13116.Defs
public import PaperLib.Probability.Coupling.KernelTotalVariation

import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Equivalence of Near-Perfect and Perfect Realism

This module formalizes Remark 6 (`remark:existence_of_prop_to_perfect_realism`) and Theorem 5
(`theorem:equivalence_perfect_realism`) of `arXiv:2305.13116v1` (Hamdi–Gündüz, *The
Rate-Distortion-Perception Trade-off with Side Information*) using standard Lean axioms.

## Main declarations

* `codeJointLaw_dobrushinResample_map_codeY`, `probTvDist_codeJointLaw_dobrushinResample_le`:
  resampling the decoder output through Dobrushin's optimal kernel enforces exact marginal
  realism while perturbing the `(X^n, Y^n)` law by at most the original realism gap.
* `remark_existence_of_prop_to_perfect_realism_dCode`,
  `remark_existence_of_prop_to_perfect_realism_edCode`,
  `remark_existence_of_prop_to_perfect_realism_dCodeInf`,
  `remark_existence_of_prop_to_perfect_realism_edCodeInf`: Remark 6 across all code models.
* `isDAchievableNearPerfect_iff_isDAchievablePerfect`,
  `isEDAchievableNearPerfect_iff_isEDAchievablePerfect`,
  `isDInfAchievableNearPerfect_iff_isDInfAchievablePerfect`,
  `isEDInfAchievableNearPerfect_iff_isEDInfAchievablePerfect`, and
  `achievableSet*Perfect_eq_achievableSet*`: Theorem 5 across all code models.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u v

section Resampling

variable {𝓧 𝓩 𝓙 M : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙]
  [MeasurableSpace M]

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩

private lemma comap_comp_kernel {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (η : Kernel γ δ) (κ : Kernel β γ) {φ : α → β}
    (hφ : Measurable φ) : (η ∘ₖ κ).comap φ hφ = η ∘ₖ κ.comap φ hφ := by
  ext a
  rw [Kernel.comap_apply, Kernel.comp_apply, Kernel.comp_apply, Kernel.comap_apply]

private lemma map_prodMap_compProd_comap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    {φ : α → β} (hφ : Measurable φ) :
    (μ ⊗ₘ (κ.comap φ hφ)).map (Prod.map φ id) = (μ.map φ) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply ((hφ.prodMap measurable_id) hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.comap_apply]
  rfl

private def codeBaseMeasure (pXZ : Measure (𝓧 × 𝓩)) (pJ : Measure 𝓙) (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) :
    Measure ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) :=
  ((srcProdLaw pXZ n).prod pJ) ⊗ₘ
    enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

private def codeDecComap {n : ℕ}
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) :
    Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) (Fin n → 𝓧) :=
  dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
    (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))

private lemma isProbabilityMeasure_codeBaseMeasure (pXZ : Measure (𝓧 × 𝓩))
    [IsProbabilityMeasure pXZ] (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc] :
    IsProbabilityMeasure (codeBaseMeasure pXZ pJ n enc) := by
  have : IsProbabilityMeasure (srcProdLaw pXZ n) := isProbabilityMeasure_srcProdLaw pXZ n
  dsimp only [codeBaseMeasure]
  infer_instance

private lemma isMarkovKernel_codeDecComap {n : ℕ}
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec] :
    IsMarkovKernel (codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec) := by
  dsimp only [codeDecComap]
  infer_instance

private lemma codeDecComap_comp {n : ℕ} (ρ : Kernel (Fin n → 𝓧) (Fin n → 𝓧))
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) :
    codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) (ρ ∘ₖ dec) =
      ρ ∘ₖ codeDecComap dec :=
  comap_comp_kernel ρ dec _

private lemma codeJointLaw_map_codeY_eq_comp (pXZ : Measure (𝓧 × 𝓩))
    [IsProbabilityMeasure pXZ] (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec] :
    (codeJointLaw pXZ pJ n enc dec).map codeY =
      codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec ∘ₘ
        codeBaseMeasure pXZ pJ n enc := by
  have hB : IsProbabilityMeasure (codeBaseMeasure pXZ pJ n enc) :=
    isProbabilityMeasure_codeBaseMeasure pXZ pJ n enc
  have hκ : IsMarkovKernel (codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec) :=
    isMarkovKernel_codeDecComap dec
  rw [codeJointLaw_def, codeY_def]
  change (codeBaseMeasure pXZ pJ n enc ⊗ₘ
    codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec).snd = _
  exact Measure.snd_compProd _ _

/-- Post-composing a decoder with Dobrushin's resampling kernel `dobrushinResampleKernel`
targeting the i.i.d. product marginal `pXZ.fst^{\otimes n}` produces an output marginal exactly
equal to `pXZ.fst^{\otimes n}`. -/
theorem codeJointLaw_dobrushinResample_map_codeY
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec] :
    (codeJointLaw pXZ pJ n enc
      (dobrushinResampleKernel
        ((codeJointLaw pXZ pJ n enc dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ dec)).map codeY =
      Measure.pi fun _ : Fin n ↦ pXZ.fst := by
  let νn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ pXZ.fst
  let P1 := codeJointLaw pXZ pJ n enc dec
  let ρ := dobrushinResampleKernel (P1.map codeY) νn
  have hνn : IsProbabilityMeasure νn := inferInstance
  have hP1 : IsProbabilityMeasure P1 := isProbabilityMeasure_codeJointLaw pXZ pJ n enc dec
  have hP1Y : IsProbabilityMeasure (P1.map codeY) :=
    isProbabilityMeasure_map_of_measurable measurable_codeY
  have hρ : IsMarkovKernel ρ := isMarkovKernel_dobrushinResampleKernel (P1.map codeY) νn
  have h1 : P1.map codeY =
      codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec ∘ₘ
        codeBaseMeasure pXZ pJ n enc :=
    codeJointLaw_map_codeY_eq_comp pXZ pJ n enc dec
  have h2 : (codeJointLaw pXZ pJ n enc (ρ ∘ₖ dec)).map codeY =
      (ρ ∘ₖ codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec) ∘ₘ
        codeBaseMeasure pXZ pJ n enc := by
    rw [codeJointLaw_map_codeY_eq_comp pXZ pJ n enc (ρ ∘ₖ dec), codeDecComap_comp]
  rw [h2, ← Measure.comp_assoc, ← h1]
  exact comp_dobrushinResampleKernel (P1.map codeY) νn

/-- Post-composing a decoder with Dobrushin's resampling kernel perturbs the induced `(X^n, Y^n)`
distribution in total variation by at most the original realism gap `probTvDist P1_{Y^n} νn`. -/
theorem probTvDist_codeJointLaw_dobrushinResample_le
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ] (n : ℕ) [MeasurableEq (Fin n → 𝓧)]
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) M) [IsMarkovKernel enc]
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × M) (Fin n → 𝓧)) [IsMarkovKernel dec] :
    probTvDist
      ((codeJointLaw pXZ pJ n enc
        (dobrushinResampleKernel
          ((codeJointLaw pXZ pJ n enc dec).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ dec)).map
        fun ω ↦ (codeX ω, codeY ω))
      ((codeJointLaw pXZ pJ n enc dec).map fun ω ↦ (codeX ω, codeY ω)) ≤
      probTvDist ((codeJointLaw pXZ pJ n enc dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) := by
  let νn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ pXZ.fst
  let P1 := codeJointLaw pXZ pJ n enc dec
  let ρ := dobrushinResampleKernel (P1.map codeY) νn
  let P2 := codeJointLaw pXZ pJ n enc (ρ ∘ₖ dec)
  let P1_XY := P1.map fun ω ↦ (codeX ω, codeY ω)
  let P2_XY := P2.map fun ω ↦ (codeX ω, codeY ω)
  have hνn : IsProbabilityMeasure νn := inferInstance
  have hP1 : IsProbabilityMeasure P1 := isProbabilityMeasure_codeJointLaw pXZ pJ n enc dec
  have hP1Y : IsProbabilityMeasure (P1.map codeY) :=
    isProbabilityMeasure_map_of_measurable measurable_codeY
  have hρ : IsMarkovKernel ρ := isMarkovKernel_dobrushinResampleKernel (P1.map codeY) νn
  have hP1_XY : IsProbabilityMeasure P1_XY :=
    isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  let ρ_snd : Kernel ((Fin n → 𝓧) × (Fin n → 𝓧)) (Fin n → 𝓧) :=
    ρ.comap Prod.snd measurable_snd
  let γ : Measure (((Fin n → 𝓧) × (Fin n → 𝓧)) × (Fin n → 𝓧)) := P1_XY ⊗ₘ ρ_snd
  have hγ_prob : IsProbabilityMeasure γ := inferInstance
  have hγ_P2 : γ.map (fun q ↦ (q.1.1, q.2)) = P2_XY := by
    let B := codeBaseMeasure pXZ pJ n enc
    let κ := codeDecComap (𝓧 := 𝓧) (𝓩 := 𝓩) (𝓙 := 𝓙) (M := M) dec
    let xOf : ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) → Fin n → 𝓧 := fun q ↦ q.1.1.1
    have hxOf : Measurable xOf := measurable_fst.fst.fst
    have hB_prob : IsProbabilityMeasure B := isProbabilityMeasure_codeBaseMeasure pXZ pJ n enc
    have hκ_mk : IsMarkovKernel κ := isMarkovKernel_codeDecComap dec
    have hP1_eq : P1 = B ⊗ₘ κ := codeJointLaw_def pXZ pJ n enc dec
    have hP2_eq : P2 = B ⊗ₘ (ρ ∘ₖ κ) := by
      rw [show P2 = codeJointLaw pXZ pJ n enc (ρ ∘ₖ dec) from rfl, codeJointLaw_def]
      change B ⊗ₘ codeDecComap (ρ ∘ₖ dec) = B ⊗ₘ (ρ ∘ₖ κ)
      rw [codeDecComap_comp]
    ext E hE
    let F : Set (((Fin n → 𝓧) × (Fin n → 𝓧)) × (Fin n → 𝓧)) :=
      (fun q ↦ (q.1.1, q.2)) ⁻¹' E
    have hF : MeasurableSet F := (measurable_fst.fst.prodMk measurable_snd) hE
    have hκ_tilde : Measurable fun p : (Fin n → 𝓧) × (Fin n → 𝓧) ↦
        ρ_snd p (Prod.mk p ⁻¹' F) :=
      Kernel.measurable_kernel_prodMk_left hF
    rw [Measure.map_apply (measurable_fst.fst.prodMk measurable_snd) hE,
      Measure.compProd_apply hF,
      lintegral_map hκ_tilde (measurable_codeX.prodMk measurable_codeY)]
    have hLHS : ∫⁻ ω, ρ_snd (codeX ω, codeY ω)
          (Prod.mk (codeX ω, codeY ω) ⁻¹' F) ∂P1 =
        ∫⁻ b, ∫⁻ y, ρ y (Prod.mk (xOf b) ⁻¹' E) ∂(κ b) ∂B := by
      have hfn : (fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦
            ρ_snd (codeX ω, codeY ω) (Prod.mk (codeX ω, codeY ω) ⁻¹' F)) =
          fun ω ↦ ρ ω.2 (Prod.mk (xOf ω.1) ⁻¹' E) := by
        funext ω
        simp only [ρ_snd, Kernel.comap_apply, codeX_apply, codeY_apply]
        rfl
      have hmeas_int : Measurable fun ω : ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × M) ×
            (Fin n → 𝓧) ↦ ρ ω.2 (Prod.mk (xOf ω.1) ⁻¹' E) := by
        rw [← hfn]
        exact hκ_tilde.comp (measurable_codeX.prodMk measurable_codeY)
      rw [hfn, hP1_eq, Measure.lintegral_compProd hmeas_int]
    have hRHS : P2_XY E = ∫⁻ b, ∫⁻ y, ρ y (Prod.mk (xOf b) ⁻¹' E) ∂(κ b) ∂B := by
      have hpre : (fun ω : CodeSample 𝓧 𝓩 𝓙 n M ↦ (codeX ω, codeY ω)) ⁻¹' E =
          {ω | (xOf ω.1, ω.2) ∈ E} := by
        ext ω; simp [xOf, codeX_apply, codeY_apply]
      have hpre_meas : MeasurableSet {ω : CodeSample 𝓧 𝓩 𝓙 n M | (xOf ω.1, ω.2) ∈ E} :=
        (hxOf.comp measurable_fst).prodMk measurable_snd hE
      rw [show P2_XY = P2.map fun ω ↦ (codeX ω, codeY ω) from rfl,
        Measure.map_apply (measurable_codeX.prodMk measurable_codeY) hE, hpre, hP2_eq,
        Measure.compProd_apply hpre_meas]
      refine lintegral_congr fun b ↦ ?_
      have hs : MeasurableSet (Prod.mk (xOf b) ⁻¹' E) := measurable_prodMk_left hE
      rw [Kernel.comp_apply]
      change (ρ ∘ₘ κ b) (Prod.mk (xOf b) ⁻¹' E) = _
      exact Measure.bind_apply hs ρ.aemeasurable
    exact hLHS.trans hRHS.symm
  have hγ_P1 : γ.map (fun q ↦ (q.1.1, q.1.2)) = P1_XY := by
    have hfst : (fun q : ((Fin n → 𝓧) × (Fin n → 𝓧)) × (Fin n → 𝓧) ↦ (q.1.1, q.1.2)) =
        Prod.fst := by ext q <;> rfl
    rw [hfst]
    exact Measure.fst_compProd P1_XY ρ_snd
  have hswap1 : (γ.map fun q ↦ (q.2, q.1.1)).map Prod.swap = P2_XY := by
    rw [Measure.map_map measurable_swap (measurable_snd.prodMk measurable_fst.fst)]
    exact hγ_P2
  have hswap2 : (γ.map fun q ↦ (q.1.2, q.1.1)).map Prod.swap = P1_XY := by
    rw [Measure.map_map measurable_swap (measurable_fst.snd.prodMk measurable_fst.fst)]
    exact hγ_P1
  have hne : γ.real {q | q.2 ≠ q.1.2} ≤ probTvDist (P1.map codeY) νn := by
    have hmap_snd : γ.map (Prod.map Prod.snd id) = (P1.map codeY) ⊗ₘ ρ := by
      have hcomp : P1_XY.map Prod.snd = P1.map codeY := by
        rw [show P1_XY = P1.map fun ω ↦ (codeX ω, codeY ω) from rfl,
          Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY)]
        rfl
      rw [show γ = P1_XY ⊗ₘ ρ_snd from rfl,
        map_prodMap_compProd_comap P1_XY ρ measurable_snd, hcomp]
    have hset : {q : ((Fin n → 𝓧) × (Fin n → 𝓧)) × (Fin n → 𝓧) | q.2 ≠ q.1.2} =
        Prod.map Prod.snd id ⁻¹' {p : (Fin n → 𝓧) × (Fin n → 𝓧) | p.1 ≠ p.2} := by
      ext q; simp [ne_comm]
    have hdiag_compl : MeasurableSet {p : (Fin n → 𝓧) × (Fin n → 𝓧) | p.1 ≠ p.2} :=
      measurableSet_diagonal.compl
    have hreal_eq : γ.real {q | q.2 ≠ q.1.2} =
        ((P1.map codeY) ⊗ₘ ρ).real {p | p.1 ≠ p.2} := by
      rw [hset, measureReal_def, measureReal_def, ← hmap_snd,
        Measure.map_apply (measurable_snd.prodMap measurable_id) hdiag_compl]
    rw [hreal_eq]
    exact dobrushinResampleKernel_ne_le (P1.map codeY) νn
  calc
    probTvDist P2_XY P1_XY
        = probTvDist ((γ.map fun q ↦ (q.2, q.1.1)).map Prod.swap)
            ((γ.map fun q ↦ (q.1.2, q.1.1)).map Prod.swap) := by rw [hswap1, hswap2]
    _ ≤ probTvDist (γ.map fun q ↦ (q.2, q.1.1)) (γ.map fun q ↦ (q.1.2, q.1.1)) :=
        probTvDist_map_le measurable_swap _ _
    _ ≤ γ.real {q | q.2 ≠ q.1.2} :=
        probTvDist_map_pair_le_measureReal_ne measurable_snd measurable_fst.snd
          measurable_fst.fst
    _ ≤ probTvDist (P1.map codeY) νn := hne

end Resampling

section UniformIntegrabilityTransfer

private lemma lintegral_map_seqDistortion_pair {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {n : ℕ}
    (P : Measure (CodeSample 𝓧 𝓩 𝓙 n M)) :
    ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(P.map fun ω ↦ (codeX ω, codeY ω)) =
      ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) ∂P := by
  have hm : Measurable fun q : (Fin n → 𝓧) × (Fin n → 𝓧) ↦
      ENNReal.ofReal (seqDistortion d n q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (measurable_seqDistortion hd n)
  exact lintegral_map hm (measurable_codeX.prodMk measurable_codeY)

private theorem limsup_lintegral_seqDistortion_le_of_tendsto_probTvDist
    {𝓧 : Type u} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    (p : Measure 𝓧) [IsProbabilityMeasure p]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d p)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (P Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hPfst : ∀ n, (P n).fst = Measure.pi fun _ : Fin n ↦ p)
    (hPsnd : ∀ n, (P n).snd = Measure.pi fun _ : Fin n ↦ p)
    (hQ_dist : Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n))
      Filter.atTop ≤ ENNReal.ofReal Δ)
    (htv : Filter.Tendsto (fun n ↦ probTvDist (P n) (Q n)) Filter.atTop (nhds 0)) :
    Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(P n))
      Filter.atTop ≤ ENNReal.ofReal Δ := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  let ε : ℝ := (η : ℝ) / 2
  have hε : 0 < ε := half_pos (NNReal.coe_pos.mpr hη)
  obtain ⟨τ, hτ, hui_bound⟩ := IsUniformlyIntegrable.setLIntegral_le hui hd.measurable hε
  have h_ev_tv : ∀ᶠ n in Filter.atTop, probTvDist (P n) (Q n) < τ :=
    htv.eventually (Iio_mem_nhds hτ)
  have hlt_Δ : ENNReal.ofReal Δ < ENNReal.ofReal (Δ + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have h_ev_Q : ∀ᶠ n in Filter.atTop,
      ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n) < ENNReal.ofReal (Δ + ε) :=
    Filter.eventually_lt_of_limsup_lt (hQ_dist.trans_lt hlt_Δ)
  have h_ev_ge1 : ∀ᶠ n in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have h_ev_bound : ∀ᶠ n in Filter.atTop,
      ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(P n) ≤
        ENNReal.ofReal Δ + (η : ℝ≥0∞) := by
    filter_upwards [h_ev_tv, h_ev_Q, h_ev_ge1] with n htv_n hQ_n hn
    let ρ := dobrushinResampleKernel (P n) (Q n)
    let Γ : Measure (((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧))) :=
      (P n) ⊗ₘ ρ
    let B : Set (((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧))) :=
      {q | q.1 ≠ q.2}
    have hρ : IsMarkovKernel ρ := isMarkovKernel_dobrushinResampleKernel (P n) (Q n)
    have hΓ : IsProbabilityMeasure Γ := inferInstance
    have hΓ_fst : Γ.map Prod.fst = P n := Measure.fst_compProd (P n) ρ
    have hΓ_snd : Γ.map Prod.snd = Q n := by
      change Γ.snd = Q n
      rw [show Γ = (P n) ⊗ₘ ρ from rfl, Measure.snd_compProd]
      exact comp_dobrushinResampleKernel (P n) (Q n)
    have hB_meas : MeasurableSet B := measurableSet_diagonal.compl
    have hΓB : Γ B ≤ ENNReal.ofReal τ := by
      have hne : Γ.real B ≤ probTvDist (P n) (Q n) := dobrushinResampleKernel_ne_le (P n) (Q n)
      rw [← ENNReal.ofReal_toReal (measure_ne_top Γ B), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hne.trans htv_n.le)
    have hui_coord : ∀ t : Fin n,
        ∫⁻ q in B, ENNReal.ofReal (d (q.1.1 t) (q.1.2 t)) ∂Γ ≤ ENNReal.ofReal ε := by
      intro t
      let Xt : (((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧))) → 𝓧 :=
        fun q ↦ q.1.1 t
      let Yt : (((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧))) → 𝓧 :=
        fun q ↦ q.1.2 t
      have hXt : Measurable Xt := (measurable_pi_apply t).comp measurable_fst.fst
      have hYt : Measurable Yt := (measurable_pi_apply t).comp measurable_fst.snd
      have hm2 : Measurable fun x : Fin n → 𝓧 ↦ x t := measurable_pi_apply t
      have hΓXt : Γ.map Xt = p := by
        have hm1 : Measurable fun x : (Fin n → 𝓧) × (Fin n → 𝓧) ↦ x.1 t :=
          hm2.comp measurable_fst
        have h1 : Γ.map Xt = (Γ.map Prod.fst).map (fun x ↦ x.1 t) :=
          (Measure.map_map hm1 measurable_fst).symm
        have h2 : (P n).map (fun x : (Fin n → 𝓧) × (Fin n → 𝓧) ↦ x.1 t) =
            (P n).fst.map (fun x ↦ x t) := by
          rw [Measure.fst]
          exact (Measure.map_map hm2 measurable_fst).symm
        rw [h1, hΓ_fst, h2, hPfst n]
        exact (measurePreserving_eval (fun _ : Fin n ↦ p) t).map_eq
      have hΓYt : Γ.map Yt = p := by
        have hm1 : Measurable fun y : (Fin n → 𝓧) × (Fin n → 𝓧) ↦ y.2 t :=
          hm2.comp measurable_snd
        have h1 : Γ.map Yt = (Γ.map Prod.fst).map (fun y ↦ y.2 t) :=
          (Measure.map_map hm1 measurable_fst).symm
        have h2 : (P n).map (fun y : (Fin n → 𝓧) × (Fin n → 𝓧) ↦ y.2 t) =
            (P n).snd.map (fun y ↦ y t) := by
          rw [Measure.snd]
          exact (Measure.map_map hm2 measurable_snd).symm
        rw [h1, hΓ_fst, h2, hPsnd n]
        exact (measurePreserving_eval (fun _ : Fin n ↦ p) t).map_eq
      exact hui_bound Γ hXt.aemeasurable hYt.aemeasurable hΓXt hΓYt hB_meas hΓB
    let f : (Fin n → 𝓧) × (Fin n → 𝓧) → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (seqDistortion d n q.1 q.2)
    have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp (measurable_seqDistortion hd n)
    have hsplit : ∫⁻ q, f q ∂(P n) = (∫⁻ q in B, f q.1 ∂Γ) + (∫⁻ q in Bᶜ, f q.1 ∂Γ) := by
      rw [← hΓ_fst, lintegral_map hf_meas measurable_fst]
      exact (lintegral_add_compl (fun q ↦ f q.1) hB_meas).symm
    have hcompl_le : ∫⁻ q in Bᶜ, f q.1 ∂Γ ≤ ENNReal.ofReal (Δ + ε) := by
      have hcongr : ∫⁻ q in Bᶜ, f q.1 ∂Γ = ∫⁻ q in Bᶜ, f q.2 ∂Γ := by
        refine setLIntegral_congr_fun hB_meas.compl fun q hq ↦ ?_
        have heq : q.1 = q.2 := by simpa [B] using hq
        rw [heq]
      calc
        ∫⁻ q in Bᶜ, f q.1 ∂Γ = ∫⁻ q in Bᶜ, f q.2 ∂Γ := hcongr
        _ ≤ ∫⁻ q, f q.2 ∂Γ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ q, f q ∂(Q n) := by rw [← hΓ_snd, lintegral_map hf_meas measurable_snd]
        _ ≤ ENNReal.ofReal (Δ + ε) := hQ_n.le
    have hB_le : ∫⁻ q in B, f q.1 ∂Γ ≤ ENNReal.ofReal ε := by
      have hpw : (fun q : ((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧)) ↦
            f q.1) =
          fun q ↦ ENNReal.ofReal (n : ℝ)⁻¹ *
            ∑ t : Fin n, ENNReal.ofReal (d (q.1.1 t) (q.1.2 t)) := by
        ext q
        simp only [f, seqDistortion_apply]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hd.nonneg _ _]
      have hmeas_term : ∀ t : Fin n, Measurable
          (fun q : ((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧)) ↦
            ENNReal.ofReal (d (q.1.1 t) (q.1.2 t))) := fun t ↦ by
        let g : ((Fin n → 𝓧) × (Fin n → 𝓧)) × ((Fin n → 𝓧) × (Fin n → 𝓧)) → 𝓧 × 𝓧 :=
          fun q ↦ (q.1.1 t, q.1.2 t)
        have hg : Measurable g :=
          ((measurable_pi_apply t).comp measurable_fst.fst).prodMk
            ((measurable_pi_apply t).comp measurable_fst.snd)
        exact ENNReal.measurable_ofReal.comp (hd.measurable.comp hg)
      have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      calc
        ∫⁻ q in B, f q.1 ∂Γ
            = ∫⁻ q in B, ENNReal.ofReal (n : ℝ)⁻¹ *
                ∑ t : Fin n, ENNReal.ofReal (d (q.1.1 t) (q.1.2 t)) ∂Γ := by rw [hpw]
        _ = ENNReal.ofReal (n : ℝ)⁻¹ *
              ∫⁻ q in B, ∑ t : Fin n, ENNReal.ofReal (d (q.1.1 t) (q.1.2 t)) ∂Γ :=
            lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun t _ ↦ hmeas_term t)
        _ = ENNReal.ofReal (n : ℝ)⁻¹ *
              ∑ t : Fin n, ∫⁻ q in B, ENNReal.ofReal (d (q.1.1 t) (q.1.2 t)) ∂Γ := by
            rw [lintegral_finsetSum Finset.univ fun t _ ↦ hmeas_term t]
        _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _t : Fin n, ENNReal.ofReal ε := by
            gcongr with t _
            exact hui_coord t
        _ = ENNReal.ofReal (n : ℝ)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal ε) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (n : ℝ)) * ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_natCast, mul_assoc]
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
              inv_mul_cancel₀ hn_real, ENNReal.ofReal_one, one_mul]
    have hsum_eq : ENNReal.ofReal ε + ENNReal.ofReal (Δ + ε) =
        ENNReal.ofReal Δ + (η : ℝ≥0∞) := by
      have hη_eq : (η : ℝ≥0∞) = ENNReal.ofReal (η : ℝ) := by simp
      rw [hη_eq, ← ENNReal.ofReal_add hε.le (by linarith),
        ← ENNReal.ofReal_add hΔ (NNReal.coe_nonneg η)]
      congr 1
      dsimp only [ε]
      ring
    calc
      ∫⁻ q, f q ∂(P n) = (∫⁻ q in B, f q.1 ∂Γ) + (∫⁻ q in Bᶜ, f q.1 ∂Γ) := hsplit
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (Δ + ε) := add_le_add hB_le hcompl_le
      _ = ENNReal.ofReal Δ + (η : ℝ≥0∞) := hsum_eq
  exact Filter.limsup_le_of_le (by isBoundedDefault) h_ev_bound

private theorem codeJointLaw_perfect_realism_of_tendsto_Q
    {𝓧 : Type u} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    {𝓩 : Type*} [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {𝓙 : ℕ → Type*} {M : ℕ → Type*}
    [∀ n, MeasurableSpace (𝓙 n)] [∀ n, MeasurableSpace (M n)]
    (pJ : ∀ n, Measure (𝓙 n)) [∀ n, IsProbabilityMeasure (pJ n)]
    (enc : ∀ n, Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙 n) (M n))
    [∀ n, IsMarkovKernel (enc n)]
    (dec : ∀ n, Kernel ((Fin n → 𝓩) × 𝓙 n × M n) (Fin n → 𝓧))
    [∀ n, IsMarkovKernel (dec n)]
    (Q : ∀ n, Measure ((Fin n → 𝓧) × (Fin n → 𝓧))) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ_dist : Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n))
      Filter.atTop ≤ ENNReal.ofReal Δ)
    (hQ_tv : Filter.Tendsto (fun n ↦ probTvDist
      ((codeJointLaw pXZ (pJ n) n (enc n) (dec n)).map fun ω ↦ (codeX ω, codeY ω)) (Q n))
      Filter.atTop (nhds 0))
    (h_real : Filter.Tendsto (fun n ↦ probTvDist
      ((codeJointLaw pXZ (pJ n) n (enc n) (dec n)).map codeY)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)) Filter.atTop (nhds 0)) :
    let dec' : ∀ n, Kernel ((Fin n → 𝓩) × 𝓙 n × M n) (Fin n → 𝓧) := fun n ↦
      dobrushinResampleKernel
        ((codeJointLaw pXZ (pJ n) n (enc n) (dec n)).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ dec n
    (Filter.limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
      ∂(codeJointLaw pXZ (pJ n) n (enc n) (dec' n))) Filter.atTop ≤ ENNReal.ofReal Δ) ∧
    (∀ n, (codeJointLaw pXZ (pJ n) n (enc n) (dec' n)).map codeY =
      Measure.pi fun _ : Fin n ↦ pXZ.fst) := by
  intro dec'
  let νn : ∀ n, Measure (Fin n → 𝓧) := fun n ↦ Measure.pi fun _ : Fin n ↦ pXZ.fst
  let P1 : ∀ n, Measure (CodeSample 𝓧 𝓩 (𝓙 n) n (M n)) :=
    fun n ↦ codeJointLaw pXZ (pJ n) n (enc n) (dec n)
  let P2 : ∀ n, Measure (CodeSample 𝓧 𝓩 (𝓙 n) n (M n)) :=
    fun n ↦ codeJointLaw pXZ (pJ n) n (enc n) (dec' n)
  let P1_XY : ∀ n, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    fun n ↦ (P1 n).map fun ω ↦ (codeX ω, codeY ω)
  let P2_XY : ∀ n, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    fun n ↦ (P2 n).map fun ω ↦ (codeX ω, codeY ω)
  have hP2_Y : ∀ n, (P2 n).map codeY = νn n := fun n ↦
    codeJointLaw_dobrushinResample_map_codeY pXZ (pJ n) n (enc n) (dec n)
  have hP2_prob : ∀ n, IsProbabilityMeasure (P2 n) := fun n ↦ by
    have : IsProbabilityMeasure (νn n) := inferInstance
    have : IsMarkovKernel (dobrushinResampleKernel ((P1 n).map codeY) (νn n)) :=
      isMarkovKernel_dobrushinResampleKernel ((P1 n).map codeY) (νn n)
    exact isProbabilityMeasure_codeJointLaw pXZ (pJ n) n (enc n) (dec' n)
  have hP1_prob : ∀ n, IsProbabilityMeasure (P1 n) :=
    fun n ↦ isProbabilityMeasure_codeJointLaw pXZ (pJ n) n (enc n) (dec n)
  have hP2_XY_prob : ∀ n, IsProbabilityMeasure (P2_XY n) := fun n ↦
    isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  have hP1_XY_prob : ∀ n, IsProbabilityMeasure (P1_XY n) := fun n ↦
    isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  have hP2_fst : ∀ n, (P2_XY n).fst = νn n := fun n ↦ by
    have h1 : (P2_XY n).fst = (P2 n).map codeX := by
      rw [show P2_XY n = (P2 n).map fun ω ↦ (codeX ω, codeY ω) from rfl,
        Measure.fst, Measure.map_map measurable_fst (measurable_codeX.prodMk measurable_codeY)]
      rfl
    have h2 : (P2 n).map codeX = ((P2 n).map fun ω ↦ (codeX ω, codeZ ω)).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_codeX.prodMk measurable_codeZ)]
      rfl
    rw [h1, h2, codeJointLaw_map_XZ, srcProdLaw_fst]
  have hP2_snd : ∀ n, (P2_XY n).snd = νn n := fun n ↦ by
    have h1 : (P2_XY n).snd = (P2 n).map codeY := by
      rw [show P2_XY n = (P2 n).map fun ω ↦ (codeX ω, codeY ω) from rfl,
        Measure.snd, Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY)]
      rfl
    rw [h1, hP2_Y n]
  have hP2_tv : Filter.Tendsto (fun n ↦ probTvDist (P2_XY n) (Q n)) Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun n ↦ probTvDist ((P1 n).map codeY) (νn n) + probTvDist (P1_XY n) (Q n))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using h_real.add hQ_tv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n ↦ probTvDist_nonneg _ _) (fun n ↦ ?_)
    have htri : probTvDist (P2_XY n) (Q n) ≤
        probTvDist (P2_XY n) (P1_XY n) + probTvDist (P1_XY n) (Q n) :=
      probTvDist_triangle (P2_XY n) (P1_XY n) (Q n)
    have hres : probTvDist (P2_XY n) (P1_XY n) ≤ probTvDist ((P1 n).map codeY) (νn n) :=
      probTvDist_codeJointLaw_dobrushinResample_le pXZ (pJ n) n (enc n) (dec n)
    linarith
  have hdist : Filter.limsup (fun n ↦
      ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) ∂(P2 n))
      Filter.atTop ≤ ENNReal.ofReal Δ := by
    have heq : (fun n ↦ ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) ∂(P2 n)) =
        fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(P2_XY n) := by
      ext n
      exact (lintegral_map_seqDistortion_pair hd (P2 n)).symm
    rw [heq]
    exact limsup_lintegral_seqDistortion_le_of_tendsto_probTvDist pXZ.fst d hd hui hΔ
      P2_XY Q hP2_fst hP2_snd hQ_dist hP2_tv
  exact ⟨hdist, hP2_Y⟩

end UniformIntegrabilityTransfer

section Remark6AndTheorem5

private lemma isMarkovKernel_dobrushinResample_comp
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure α) [IsProbabilityMeasure P] (f : α → β) (hf : Measurable f)
    (ν : Measure β) [IsProbabilityMeasure ν]
    (dec : Kernel γ β) [IsMarkovKernel dec] :
    IsMarkovKernel (dobrushinResampleKernel (P.map f) ν ∘ₖ dec) := by
  have := isProbabilityMeasure_map_of_measurable (μ := P) hf
  have := isMarkovKernel_dobrushinResampleKernel (P.map f) ν
  infer_instance

section FinCodes

variable {𝓧 : Type u} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
  {𝓩 : Type*} [MeasurableSpace 𝓩]

/-- **Remark 6 (D-code variant)**: any sequence of D-codes achieving vanishing realism gap and
vanishing total-variation distance on `(X^n, Y^n)` to a sequence of probability distributions
`Q n` satisfying the distortion constraint can be modified via Dobrushin resampling at the decoder
to witness perfect-realism D-achievability. -/
theorem remark_existence_of_prop_to_perfect_realism_dCode
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Rc Δ : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δ)
    (c : ∀ n : ℕ, DCode 𝓧 𝓩 n R Rc)
    (Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)))
    [∀ n, IsProbabilityMeasure (Q n)]
    (hQ_dist : Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n))
      Filter.atTop ≤ ENNReal.ofReal Δ)
    (hQ_tv : Filter.Tendsto (fun n ↦
      probTvDist ((dCodeLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)) (Q n))
      Filter.atTop (nhds 0))
    (h_real : Filter.Tendsto (fun n ↦
      probTvDist ((dCodeLaw pXZ (c n)).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst))
      Filter.atTop (nhds 0)) :
    IsDAchievablePerfect pXZ d R Rc Δ := by
  have hpJ : ∀ n, IsProbabilityMeasure (uniformFinMeasure (msgCard n Rc)) :=
    fun n ↦ isProbabilityMeasure_uniformFinMeasure (pos_msgCard n hRc)
  have hlaw : ∀ n, dCodeLaw pXZ (c n) = codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n
      (c n).toEDCode.enc (c n).toEDCode.dec := fun n ↦ by
    rw [dCodeLaw_def, edCodeLaw_def]
  have hcore := codeJointLaw_perfect_realism_of_tendsto_Q pXZ d hd hui hΔ
    (fun n ↦ uniformFinMeasure (msgCard n Rc)) (fun n ↦ (c n).toEDCode.enc)
    (fun n ↦ (c n).toEDCode.dec) Q hQ_dist (by simpa only [← hlaw] using hQ_tv)
    (by simpa only [← hlaw] using h_real)
  dsimp only at hcore
  let c' : ∀ n : ℕ, DCode 𝓧 𝓩 n R Rc := fun n ↦
    { enc := (c n).enc
      dec := dobrushinResampleKernel
        ((codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n
          (c n).toEDCode.enc (c n).toEDCode.dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec
      isMarkov_enc := (c n).isMarkov_enc
      isMarkov_dec := isMarkovKernel_dobrushinResample_comp _ codeY measurable_codeY _ _ }
  have hlaw' : ∀ n, dCodeLaw pXZ (c' n) = codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n
      (c n).toEDCode.enc
      (dobrushinResampleKernel
        ((codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n
          (c n).toEDCode.enc (c n).toEDCode.dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).toEDCode.dec) := fun n ↦ by
    rw [dCodeLaw_def, edCodeLaw_def]; rfl
  refine isDAchievablePerfect_iff.mpr ⟨hR, hRc, hΔ, c', ?_, 0, fun n _ ↦ ?_⟩
  · simpa only [hlaw'] using hcore.1
  · rw [hlaw']; exact hcore.2 n

/-- **Remark 6 (E-D-code variant)**: any sequence of E-D-codes achieving vanishing realism gap and
vanishing total-variation distance on `(X^n, Y^n)` to a sequence of probability distributions
`Q n` satisfying the distortion constraint can be modified via Dobrushin resampling at the decoder
to witness perfect-realism E-D-achievability. -/
theorem remark_existence_of_prop_to_perfect_realism_edCode
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Rc Δ : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δ)
    (c : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc)
    (Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)))
    [∀ n, IsProbabilityMeasure (Q n)]
    (hQ_dist : Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n))
      Filter.atTop ≤ ENNReal.ofReal Δ)
    (hQ_tv : Filter.Tendsto (fun n ↦
      probTvDist ((edCodeLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)) (Q n))
      Filter.atTop (nhds 0))
    (h_real : Filter.Tendsto (fun n ↦
      probTvDist ((edCodeLaw pXZ (c n)).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst))
      Filter.atTop (nhds 0)) :
    IsEDAchievablePerfect pXZ d R Rc Δ := by
  have hpJ : ∀ n, IsProbabilityMeasure (uniformFinMeasure (msgCard n Rc)) :=
    fun n ↦ isProbabilityMeasure_uniformFinMeasure (pos_msgCard n hRc)
  have hlaw : ∀ n, edCodeLaw pXZ (c n) =
      codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n (c n).enc (c n).dec := fun n ↦ by
    rw [edCodeLaw_def]
  have hcore := codeJointLaw_perfect_realism_of_tendsto_Q pXZ d hd hui hΔ
    (fun n ↦ uniformFinMeasure (msgCard n Rc)) (fun n ↦ (c n).enc) (fun n ↦ (c n).dec)
    Q hQ_dist (by simpa only [← hlaw] using hQ_tv) (by simpa only [← hlaw] using h_real)
  dsimp only at hcore
  let c' : ∀ n : ℕ, EDCode 𝓧 𝓩 n R Rc := fun n ↦
    { enc := (c n).enc
      dec := dobrushinResampleKernel
        ((codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n
          (c n).enc (c n).dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec
      isMarkov_enc := (c n).isMarkov_enc
      isMarkov_dec := isMarkovKernel_dobrushinResample_comp _ codeY measurable_codeY _ _ }
  have hlaw' : ∀ n, edCodeLaw pXZ (c' n) =
      codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n (c n).enc
        (dobrushinResampleKernel
          ((codeJointLaw pXZ (uniformFinMeasure (msgCard n Rc)) n
            (c n).enc (c n).dec).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec) := fun n ↦ by
    rw [edCodeLaw_def]
  refine isEDAchievablePerfect_iff.mpr ⟨hR, hRc, hΔ, c', ?_, 0, fun n _ ↦ ?_⟩
  · simpa only [hlaw'] using hcore.1
  · rw [hlaw']; exact hcore.2 n

/-- **Theorem 5 (D-code equivalence)**: under uniform integrability of `(d, p_X)`, near-perfect
and perfect realism D-achievability coincide. -/
theorem isDAchievableNearPerfect_iff_isDAchievablePerfect
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Rc Δ : ℝ} :
    IsDAchievableNearPerfect pXZ d R Rc Δ ↔ IsDAchievablePerfect pXZ d R Rc Δ := by
  refine ⟨fun h ↦ ?_, IsDAchievablePerfect.nearPerfect⟩
  rcases isDAchievableNearPerfect_iff.mp h with ⟨hR, hRc, hΔ, c, hdist, htv⟩
  let Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    fun n ↦ (dCodeLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by
    have := isProbabilityMeasure_dCodeLaw pXZ hRc (c n)
    exact isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  exact remark_existence_of_prop_to_perfect_realism_dCode pXZ d hd hui hR hRc hΔ c Q
    (by dsimp only [Q]; simpa only [lintegral_map_seqDistortion_pair hd] using hdist)
    (tendsto_const_nhds.congr fun n ↦ (probTvDist_self (Q n)).symm) htv

/-- **Theorem 5 (E-D-code equivalence)**: under uniform integrability of `(d, p_X)`, near-perfect
and perfect realism E-D-achievability coincide. -/
theorem isEDAchievableNearPerfect_iff_isEDAchievablePerfect
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Rc Δ : ℝ} :
    IsEDAchievableNearPerfect pXZ d R Rc Δ ↔ IsEDAchievablePerfect pXZ d R Rc Δ := by
  refine ⟨fun h ↦ ?_, IsEDAchievablePerfect.nearPerfect⟩
  rcases isEDAchievableNearPerfect_iff.mp h with ⟨hR, hRc, hΔ, c, hdist, htv⟩
  let Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    fun n ↦ (edCodeLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by
    have := isProbabilityMeasure_edCodeLaw pXZ hRc (c n)
    exact isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  exact remark_existence_of_prop_to_perfect_realism_edCode pXZ d hd hui hR hRc hΔ c Q
    (by dsimp only [Q]; simpa only [lintegral_map_seqDistortion_pair hd] using hdist)
    (tendsto_const_nhds.congr fun n ↦ (probTvDist_self (Q n)).symm) htv

/-- **Theorem 5 (D-code achievable region equality)**: $\mathcal{A}_{D,\mathrm{perf}} =
\mathcal{A}_D$. -/
theorem achievableSetDPerfect_eq_achievableSetD
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    achievableSetDPerfect pXZ d = achievableSetD pXZ d := by
  ext ⟨R, Rc, Δ⟩
  simp only [mem_achievableSetDPerfect_iff, mem_achievableSetD_iff]
  exact (isDAchievableNearPerfect_iff_isDAchievablePerfect pXZ d hd hui).symm

/-- **Theorem 5 (E-D-code achievable region equality)**: $\mathcal{A}_{E\text{-}D,\mathrm{perf}}
= \mathcal{A}_{E\text{-}D}$. -/
theorem achievableSetEDPerfect_eq_achievableSetED
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    achievableSetEDPerfect pXZ d = achievableSetED pXZ d := by
  ext ⟨R, Rc, Δ⟩
  simp only [mem_achievableSetEDPerfect_iff, mem_achievableSetED_iff]
  exact (isEDAchievableNearPerfect_iff_isEDAchievablePerfect pXZ d hd hui).symm

end FinCodes

section InfCodes

variable {𝓧 𝓩 : Type u} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [PolishSpace 𝓧] [MeasurableSpace 𝓩]

/-- **Remark 6 (infinite common-randomness D-code variant)**: any sequence of infinite-CR
D-codes achieving vanishing realism gap and vanishing total-variation distance on `(X^n, Y^n)` to
distributions `Q n` satisfying the distortion constraint yields perfect-realism
D-achievability. -/
theorem remark_existence_of_prop_to_perfect_realism_dCodeInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Δ : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ)
    (c : ∀ n : ℕ, DCodeInf 𝓧 𝓩 n R)
    (Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)))
    [∀ n, IsProbabilityMeasure (Q n)]
    (hQ_dist : Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n))
      Filter.atTop ≤ ENNReal.ofReal Δ)
    (hQ_tv : Filter.Tendsto (fun n ↦
      probTvDist ((dCodeInfLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)) (Q n))
      Filter.atTop (nhds 0))
    (h_real : Filter.Tendsto (fun n ↦
      probTvDist ((dCodeInfLaw pXZ (c n)).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst))
      Filter.atTop (nhds 0)) :
    IsDInfAchievablePerfect pXZ d R Δ := by
  let enc' : ∀ n, Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × (c n).𝓙) (Fin (msgCard n R)) :=
    fun n ↦ (c n).enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  have hlaw : ∀ n, dCodeInfLaw pXZ (c n) =
      codeJointLaw pXZ (c n).pJ n (enc' n) (c n).dec :=
    fun n ↦ dCodeInfLaw_eq_codeJointLaw pXZ (c n)
  have hcore := codeJointLaw_perfect_realism_of_tendsto_Q pXZ d hd hui hΔ
    (fun n ↦ (c n).pJ) enc' (fun n ↦ (c n).dec) Q hQ_dist
    (by simpa only [← hlaw] using hQ_tv) (by simpa only [← hlaw] using h_real)
  dsimp only at hcore
  let c' : ∀ n : ℕ, DCodeInf 𝓧 𝓩 n R := fun n ↦
    { c n with
      dec := dobrushinResampleKernel
        ((codeJointLaw pXZ (c n).pJ n (enc' n) (c n).dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec
      isMarkov_dec := isMarkovKernel_dobrushinResample_comp _ codeY measurable_codeY _ _ }
  have hlaw' : ∀ n, dCodeInfLaw pXZ (c' n) =
      codeJointLaw pXZ (c n).pJ n (enc' n)
        (dobrushinResampleKernel
          ((codeJointLaw pXZ (c n).pJ n (enc' n) (c n).dec).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec) :=
    fun n ↦ dCodeInfLaw_eq_codeJointLaw pXZ (c' n)
  refine isDInfAchievablePerfect_iff.mpr ⟨hR, hΔ, c', ?_, 0, fun n _ ↦ ?_⟩
  · simpa only [hlaw'] using hcore.1
  · rw [hlaw']; exact hcore.2 n

/-- **Remark 6 (infinite common-randomness E-D-code variant)**: any sequence of infinite-CR
E-D-codes achieving vanishing realism gap and vanishing total-variation distance on
`(X^n, Y^n)` to distributions `Q n` satisfying the distortion constraint yields perfect-realism
E-D-achievability. -/
theorem remark_existence_of_prop_to_perfect_realism_edCodeInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Δ : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ)
    (c : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R)
    (Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)))
    [∀ n, IsProbabilityMeasure (Q n)]
    (hQ_dist : Filter.limsup (fun n ↦ ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂(Q n))
      Filter.atTop ≤ ENNReal.ofReal Δ)
    (hQ_tv : Filter.Tendsto (fun n ↦
      probTvDist ((edCodeInfLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)) (Q n))
      Filter.atTop (nhds 0))
    (h_real : Filter.Tendsto (fun n ↦
      probTvDist ((edCodeInfLaw pXZ (c n)).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst))
      Filter.atTop (nhds 0)) :
    IsEDInfAchievablePerfect pXZ d R Δ := by
  have hlaw : ∀ n, edCodeInfLaw pXZ (c n) =
      codeJointLaw pXZ (c n).pJ n (c n).enc (c n).dec := fun n ↦ by
    rw [edCodeInfLaw_def]
  have hcore := codeJointLaw_perfect_realism_of_tendsto_Q pXZ d hd hui hΔ
    (fun n ↦ (c n).pJ) (fun n ↦ (c n).enc) (fun n ↦ (c n).dec)
    Q hQ_dist (by simpa only [← hlaw] using hQ_tv) (by simpa only [← hlaw] using h_real)
  dsimp only at hcore
  let c' : ∀ n : ℕ, EDCodeInf 𝓧 𝓩 n R := fun n ↦
    { c n with
      dec := dobrushinResampleKernel
        ((codeJointLaw pXZ (c n).pJ n (c n).enc (c n).dec).map codeY)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec
      isMarkov_dec := isMarkovKernel_dobrushinResample_comp _ codeY measurable_codeY _ _ }
  have hlaw' : ∀ n, edCodeInfLaw pXZ (c' n) =
      codeJointLaw pXZ (c n).pJ n (c n).enc
        (dobrushinResampleKernel
          ((codeJointLaw pXZ (c n).pJ n (c n).enc (c n).dec).map codeY)
          (Measure.pi fun _ : Fin n ↦ pXZ.fst) ∘ₖ (c n).dec) := fun n ↦ by
    rw [edCodeInfLaw_def]
  refine isEDInfAchievablePerfect_iff.mpr ⟨hR, hΔ, c', ?_, 0, fun n _ ↦ ?_⟩
  · simpa only [hlaw'] using hcore.1
  · rw [hlaw']; exact hcore.2 n

/-- **Theorem 5 (infinite-CR D-code equivalence)**: under uniform integrability of `(d, p_X)`,
near-perfect and perfect realism infinite-CR D-achievability coincide. -/
theorem isDInfAchievableNearPerfect_iff_isDInfAchievablePerfect
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Δ : ℝ} :
    IsDInfAchievableNearPerfect pXZ d R Δ ↔ IsDInfAchievablePerfect pXZ d R Δ := by
  refine ⟨fun h ↦ ?_, IsDInfAchievablePerfect.nearPerfect⟩
  rcases isDInfAchievableNearPerfect_iff.mp h with ⟨hR, hΔ, c, hdist, htv⟩
  let Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    fun n ↦ (dCodeInfLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  exact remark_existence_of_prop_to_perfect_realism_dCodeInf pXZ d hd hui hR hΔ c Q
    (by dsimp only [Q]; simpa only [lintegral_map_seqDistortion_pair hd] using hdist)
    (tendsto_const_nhds.congr fun n ↦ (probTvDist_self (Q n)).symm) htv

/-- **Theorem 5 (infinite-CR E-D-code equivalence)**: under uniform integrability of `(d, p_X)`,
near-perfect and perfect realism infinite-CR E-D-achievability coincide. -/
theorem isEDInfAchievableNearPerfect_iff_isEDInfAchievablePerfect
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst)
    {R Δ : ℝ} :
    IsEDInfAchievableNearPerfect pXZ d R Δ ↔ IsEDInfAchievablePerfect pXZ d R Δ := by
  refine ⟨fun h ↦ ?_, IsEDInfAchievablePerfect.nearPerfect⟩
  rcases isEDInfAchievableNearPerfect_iff.mp h with ⟨hR, hΔ, c, hdist, htv⟩
  let Q : ∀ n : ℕ, Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    fun n ↦ (edCodeInfLaw pXZ (c n)).map fun ω ↦ (codeX ω, codeY ω)
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    isProbabilityMeasure_map_of_measurable (measurable_codeX.prodMk measurable_codeY)
  exact remark_existence_of_prop_to_perfect_realism_edCodeInf pXZ d hd hui hR hΔ c Q
    (by dsimp only [Q]; simpa only [lintegral_map_seqDistortion_pair hd] using hdist)
    (tendsto_const_nhds.congr fun n ↦ (probTvDist_self (Q n)).symm) htv

/-- **Theorem 5 (infinite-CR D-code achievable region equality)**:
$\mathcal{A}_{D,\infty,\mathrm{perf}} = \mathcal{A}_{D,\infty}$. -/
theorem achievableSetDInfPerfect_eq_achievableSetDInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    achievableSetDInfPerfect pXZ d = achievableSetDInf pXZ d := by
  ext ⟨R, Δ⟩
  simp only [mem_achievableSetDInfPerfect_iff, mem_achievableSetDInf_iff]
  exact (isDInfAchievableNearPerfect_iff_isDInfAchievablePerfect pXZ d hd hui).symm

/-- **Theorem 5 (infinite-CR E-D-code achievable region equality)**:
$\mathcal{A}_{E\text{-}D,\infty,\mathrm{perf}} = \mathcal{A}_{E\text{-}D,\infty}$. -/
theorem achievableSetEDInfPerfect_eq_achievableSetEDInf
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (d : 𝓧 → 𝓧 → ℝ) (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    achievableSetEDInfPerfect pXZ d = achievableSetEDInf pXZ d := by
  ext ⟨R, Δ⟩
  simp only [mem_achievableSetEDInfPerfect_iff, mem_achievableSetEDInf_iff]
  exact (isEDInfAchievableNearPerfect_iff_isEDInfAchievablePerfect pXZ d hd hui).symm

end InfCodes

end Remark6AndTheorem5

end Papers.arxiv_2305_13116
