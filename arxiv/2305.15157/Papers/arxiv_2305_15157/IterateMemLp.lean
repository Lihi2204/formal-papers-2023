/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Yingqi Liu, Yan Sun, Zihao Lin,
   Li Shen, Xueqian Wang, Dacheng Tao, "Towards More Suitable Personalization in Federated
   Learning via Decentralized Partial Model Training", arXiv:2305.15157 (v1),
   https://arxiv.org/abs/2305.15157v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15157.Measurability

/-!
# Iterate Measurability and Square Integrability

Proves causal `blockSigma` measurability and `MemLp _ 2 P` for all local and round-level iterates
(`dfedVLocal`, `dfedULocal`, `dfedV`, `dfedU`, `dfedUBar`); stochastic-gradient `MemLp _ 2 P` and
the space-time noise variance bound live in `NoiseVariance.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section IterateMeasurability

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*}

omit [NormedSpace ℝ U] in
theorem vLocalIter_stronglyMeasurable {S0 : Set (ℕ × Bool × ℕ × Fin m)}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    {ηv : ℝ} {uInit : Fin m → Ω → U} {vInit : (i : Fin m) → Ω → V i}
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    {t : ℕ} (hu : ∀ i, StronglyMeasurable[blockSigma ξ S0] (uInit i))
    (hv : ∀ i, StronglyMeasurable[blockSigma ξ S0] (vInit i))
    (hsub0 : S0 ⊆ beforeRound m t) (k : ℕ) (i : Fin m) :
    StronglyMeasurable[blockSigma ξ (beforeVStep m t k)]
      (vLocalIter stocGradV ηv uInit vInit (fun s j ω ↦ ξ (t, false, s, j) ω) k i) := by
  induction k generalizing i with
  | zero =>
    rw [vLocalIter_zero]
    exact (hv i).mono (blockSigma_mono (hsub0.trans (beforeRound_subset_beforeVStep m t 0)))
  | succ k ih =>
    have hprev := (ih i).mono (blockSigma_mono (beforeVStep_subset_succ m t k))
    have hu_k := (hu i).mono (blockSigma_mono
      (hsub0.trans (beforeRound_subset_beforeVStep m t (k + 1))))
    have hxi : Measurable[blockSigma ξ (beforeVStep m t (k + 1))] (ξ (t, false, k, i)) :=
      measurable_blockSigma_of_mem (mem_beforeVStep_succ_of_vStep m t k i)
    have htriple : Measurable[blockSigma ξ (beforeVStep m t (k + 1))]
        (fun ω ↦ ((uInit i ω,
          vLocalIter stocGradV ηv uInit vInit (fun s j ω ↦ ξ (t, false, s, j) ω) k i ω),
          ξ (t, false, k, i) ω)) :=
      (hu_k.measurable.prodMk hprev.measurable).prodMk hxi
    rw [vLocalIter_succ_fun]
    exact hprev.sub (((hGV_sm i).comp_measurable htriple).const_smul ηv)

omit [∀ i, NormedSpace ℝ (V i)] in
theorem uLocalIter_stronglyMeasurable {S0 : Set (ℕ × Bool × ℕ × Fin m)}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    {useSAM : Bool} {ρ ηu : ℝ} {uInit : Fin m → Ω → U} {vFixed : (i : Fin m) → Ω → V i}
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    {t : ℕ} (hu : ∀ i, StronglyMeasurable[blockSigma ξ S0] (uInit i))
    (hv : ∀ i, StronglyMeasurable[blockSigma ξ (afterVPhase m t)] (vFixed i))
    (hsub0 : S0 ⊆ beforeRound m t) (k : ℕ) (i : Fin m) :
    StronglyMeasurable[blockSigma ξ (beforeUStep m t k)]
      (uLocalIter useSAM ρ ηu stocGradU uInit vFixed
        (fun s j ω ↦ ξ (t, true, s, j) ω) k i) := by
  induction k generalizing i with
  | zero =>
    rw [uLocalIter_zero]
    exact (hu i).mono (blockSigma_mono
      (hsub0.trans ((beforeRound_subset_beforeVStep m t 0).trans
        ((beforeVStep_subset_afterVPhase m t 0).trans (afterVPhase_subset_beforeUStep m t 0)))))
  | succ k ih =>
    have hprev := (ih i).mono (blockSigma_mono (beforeUStep_subset_succ m t k))
    have hv_k := (hv i).mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t (k + 1)))
    have hxi : Measurable[blockSigma ξ (beforeUStep m t (k + 1))] (ξ (t, true, k, i)) :=
      measurable_blockSigma_of_mem (mem_beforeUStep_succ_of_uStep m t k i)
    have htriple1 : Measurable[blockSigma ξ (beforeUStep m t (k + 1))]
        (fun ω ↦ ((uLocalIter useSAM ρ ηu stocGradU uInit vFixed
          (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω, vFixed i ω), ξ (t, true, k, i) ω)) :=
      (hprev.measurable.prodMk hv_k.measurable).prodMk hxi
    have hg1 : StronglyMeasurable[blockSigma ξ (beforeUStep m t (k + 1))]
        (fun ω ↦ stocGradU i
          (uLocalIter useSAM ρ ηu stocGradU uInit vFixed
            (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
          (vFixed i ω) (ξ (t, true, k, i) ω)) :=
      (hGU_sm i).comp_measurable htriple1
    cases useSAM
    · rw [uLocalIter_succ_false]
      exact hprev.sub (hg1.const_smul ηu)
    · have hpert : StronglyMeasurable[blockSigma ξ (beforeUStep m t (k + 1))]
          (fun ω ↦ samPerturb ρ (stocGradU i
            (uLocalIter true ρ ηu stocGradU uInit vFixed
              (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
            (vFixed i ω) (ξ (t, true, k, i) ω))) :=
        stronglyMeasurable_samPerturb hg1 ρ
      have htriple2 : Measurable[blockSigma ξ (beforeUStep m t (k + 1))]
          (fun ω ↦ ((uLocalIter true ρ ηu stocGradU uInit vFixed
              (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω +
            samPerturb ρ (stocGradU i
              (uLocalIter true ρ ηu stocGradU uInit vFixed
                (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
              (vFixed i ω) (ξ (t, true, k, i) ω)), vFixed i ω), ξ (t, true, k, i) ω)) :=
        ((hprev.add hpert).measurable.prodMk hv_k.measurable).prodMk hxi
      rw [uLocalIter_succ_true]
      exact hprev.sub (((hGU_sm i).comp_measurable htriple2).const_smul ηu)

theorem dfedRound_stronglyMeasurable {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) :
    (∀ i, StronglyMeasurable[blockSigma ξ (beforeRound m t)]
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i)) ∧
    (∀ i, StronglyMeasurable[blockSigma ξ (beforeRound m t)]
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i)) := by
  induction t with
  | zero =>
    exact ⟨fun i ↦ by rw [dfedU_zero_fun]; exact stronglyMeasurable_const,
           fun i ↦ by rw [dfedV_zero_fun]; exact stronglyMeasurable_const⟩
  | succ t ih =>
    have hv_local : ∀ k i, StronglyMeasurable[blockSigma ξ (beforeVStep m t k)]
        (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) :=
      fun k i ↦ by
        rw [dfedVLocal_def]
        exact vLocalIter_stronglyMeasurable hGV_sm ih.1 ih.2
          (S0 := beforeRound m t) (t := t) (fun _ h ↦ h) k i
    have hv_next : ∀ i, StronglyMeasurable[blockSigma ξ (afterVPhase m t)]
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i) := fun i ↦ by
      rw [dfedV_succ]
      exact (hv_local Kv i).mono (blockSigma_mono (beforeVStep_subset_afterVPhase m t Kv))
    have hu_local : ∀ k i, StronglyMeasurable[blockSigma ξ (beforeUStep m t k)]
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) :=
      fun k i ↦ by
        rw [dfedULocal_def]
        exact uLocalIter_stronglyMeasurable hGU_sm ih.1 hv_next
          (S0 := beforeRound m t) (t := t) (fun _ h ↦ h) k i
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [dfedU_succ_fun]
      have hj : ∀ j : Fin m, StronglyMeasurable[blockSigma ξ (beforeRound m (t + 1))]
          (fun ω ↦ W i j •
            dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω) := fun j ↦
        ((hu_local Ku j).mono (blockSigma_mono
          (beforeUStep_subset_beforeRound_succ m t Ku))).const_smul (W i j)
      have hsum := Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ hj j
      convert hsum using 1
      ext ω
      simp
    · exact (hv_next i).mono (blockSigma_mono
        ((afterVPhase_subset_beforeUStep m t 0).trans (beforeUStep_subset_beforeRound_succ m t 0)))

theorem dfedVLocal_stronglyMeasurable {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t k : ℕ) (i : Fin m) :
    StronglyMeasurable[blockSigma ξ (beforeVStep m t k)]
      (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) := by
  rw [dfedVLocal_def]
  exact vLocalIter_stronglyMeasurable hGV_sm
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).2
    (S0 := beforeRound m t) (t := t) (fun _ h ↦ h) k i

theorem dfedV_succ_stronglyMeasurable_afterVPhase {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) (i : Fin m) :
    StronglyMeasurable[blockSigma ξ (afterVPhase m t)]
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i) := by
  rw [dfedV_succ]
  exact (dfedVLocal_stronglyMeasurable hGU_sm hGV_sm u0 v0 ξ t Kv i).mono
    (blockSigma_mono (beforeVStep_subset_afterVPhase m t Kv))

theorem dfedULocal_stronglyMeasurable {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t k : ℕ) (i : Fin m) :
    StronglyMeasurable[blockSigma ξ (beforeUStep m t k)]
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) := by
  rw [dfedULocal_def]
  exact uLocalIter_stronglyMeasurable hGU_sm
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1
    (dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t)
    (S0 := beforeRound m t) (t := t) (fun _ h ↦ h) k i

theorem dfedUBar_stronglyMeasurable {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) :
    StronglyMeasurable[blockSigma ξ (beforeRound m t)]
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t) := by
  rw [dfedUBar_fun]
  have hsum := Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1 i
  convert hsum.const_smul (m : ℝ)⁻¹ using 1
  ext ω
  simp

end IterateMeasurability

section IterateMemLp

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

omit [CompleteSpace U] in
private lemma vLocalIter_memLp {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    {ηv : ℝ} {uInit : Fin m → Ω → U} {vInit : (i : Fin m) → Ω → V i}
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) {t : ℕ}
    (hu_sm : ∀ i, StronglyMeasurable[blockSigma ξ (beforeRound m t)] (uInit i))
    (hv_sm : ∀ i, StronglyMeasurable[blockSigma ξ (beforeRound m t)] (vInit i))
    (hu_L2 : ∀ i, MemLp (uInit i) 2 P) (hv_L2 : ∀ i, MemLp (vInit i) 2 P)
    (k : ℕ) (i : Fin m) :
    MemLp (vLocalIter stocGradV ηv uInit vInit (fun s j ω ↦ ξ (t, false, s, j) ω) k i) 2 P := by
  induction k with
  | zero =>
    rw [vLocalIter_zero]
    exact hv_L2 i
  | succ k ihk =>
    have hvk_sm := vLocalIter_stronglyMeasurable (ηv := ηv) hGV_sm hu_sm hv_sm
      (S0 := beforeRound m t) (t := t) (fun _ h ↦ h) k i
    have hA_blk : Measurable[blockSigma ξ (beforeVStep m t k)] (fun ω ↦
        (uInit i ω,
         vLocalIter stocGradV ηv uInit vInit (fun s j ω ↦ ξ (t, false, s, j) ω) k i ω)) :=
      ((hu_sm i).mono (blockSigma_mono (beforeRound_subset_beforeVStep m t k))).measurable.prodMk
        hvk_sm.measurable
    have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
    have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeVStep_singleton m t k i)
      hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have hu_sm' : StronglyMeasurable (uInit i) :=
      stronglyMeasurable_of_blockSigma hξ_meas (hu_sm i)
    have hvk_sm' : StronglyMeasurable
        (vLocalIter stocGradV ηv uInit vInit (fun s j ω ↦ ξ (t, false, s, j) ω) k i) :=
      stronglyMeasurable_of_blockSigma hξ_meas hvk_sm
    have hgV : MemLp (fun ω ↦ stocGradV i (uInit i ω)
        (vLocalIter stocGradV ηv uInit vInit (fun s j ω ↦ ξ (t, false, s, j) ω) k i ω)
        (ξ (t, false, k, i) ω)) 2 P :=
      memLp_comp_of_indepFun (hGV_sm i)
        (fun a ↦ hVar.memLp_v i a.1 a.2) (fun a ↦ hVar.unbiased_v i a.1 a.2)
        (fun a ↦ hVar.var_v i a.1 a.2) hA_meas
        (continuous_aestronglyMeasurable_map_prod hu_sm' hvk_sm' (hSmooth.continuous_gradV i))
        (hξ_meas _) (hξ_map _) hInd
        (hSmooth.memLp_gradV i (hu_L2 i) ihk)
    rw [vLocalIter_succ_fun]
    exact ihk.sub (hgV.const_smul ηv)

omit [∀ i, CompleteSpace (V i)] in
private lemma uLocalIter_memLp {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    {useSAM : Bool} (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    {ρ ηu : ℝ} {uInit : Fin m → Ω → U} {vFixed : (i : Fin m) → Ω → V i}
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) {t : ℕ}
    (hu_sm : ∀ i, StronglyMeasurable[blockSigma ξ (beforeRound m t)] (uInit i))
    (hv_sm : ∀ i, StronglyMeasurable[blockSigma ξ (afterVPhase m t)] (vFixed i))
    (hu_L2 : ∀ i, MemLp (uInit i) 2 P) (hv_L2 : ∀ i, MemLp (vFixed i) 2 P)
    (k : ℕ) (i : Fin m) :
    MemLp (uLocalIter useSAM ρ ηu stocGradU uInit vFixed
      (fun s j ω ↦ ξ (t, true, s, j) ω) k i) 2 P := by
  induction k with
  | zero =>
    rw [uLocalIter_zero]
    exact hu_L2 i
  | succ k ihk =>
    have huk_sm := uLocalIter_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      hGU_sm hu_sm hv_sm (S0 := beforeRound m t) (t := t) (fun _ h ↦ h) k i
    have hA_blk : Measurable[blockSigma ξ (beforeUStep m t k)] (fun ω ↦
        (uLocalIter useSAM ρ ηu stocGradU uInit vFixed
          (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω, vFixed i ω)) :=
      huk_sm.measurable.prodMk
        ((hv_sm i).mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t k))).measurable
    have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
    have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeUStep_singleton m t k i)
      hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have huk_sm' : StronglyMeasurable (uLocalIter useSAM ρ ηu stocGradU uInit vFixed
        (fun s j ω ↦ ξ (t, true, s, j) ω) k i) :=
      stronglyMeasurable_of_blockSigma hξ_meas huk_sm
    have hv_sm' : StronglyMeasurable (vFixed i) :=
      stronglyMeasurable_of_blockSigma hξ_meas (hv_sm i)
    have hgU : MemLp (fun ω ↦ stocGradU i
        (uLocalIter useSAM ρ ηu stocGradU uInit vFixed
          (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
        (vFixed i ω) (ξ (t, true, k, i) ω)) 2 P :=
      memLp_comp_of_indepFun (hGU_sm i)
        (fun a ↦ hVar.memLp_u i a.1 a.2) (fun a ↦ hVar.unbiased_u i a.1 a.2)
        (fun a ↦ hVar.var_u i a.1 a.2) hA_meas
        (continuous_aestronglyMeasurable_map_prod huk_sm' hv_sm' (hSmooth.continuous_gradU i))
        (hξ_meas _) (hξ_map _) hInd
        (hSmooth.memLp_gradU i ihk (hv_L2 i))
    cases useSAM
    · rw [uLocalIter_succ_false]
      exact ihk.sub (hgU.const_smul ηu)
    · have hPer' := hPer rfl
      have hstep_sm : StronglyMeasurable (fun ω ↦ stocGradU i
          (uLocalIter true ρ ηu stocGradU uInit vFixed
              (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω +
            samPerturb ρ (stocGradU i
              (uLocalIter true ρ ηu stocGradU uInit vFixed
                (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
              (vFixed i ω) (ξ (t, true, k, i) ω)))
          (vFixed i ω) (ξ (t, true, k, i) ω)) := by
        have hxi_k : Measurable[blockSigma ξ (beforeUStep m t (k + 1))] (ξ (t, true, k, i)) :=
          measurable_blockSigma_of_mem (mem_beforeUStep_succ_of_uStep m t k i)
        have hA_succ := hA_blk.mono (blockSigma_mono (beforeUStep_subset_succ m t k)) le_rfl
        have hg_succ := (hGU_sm i).comp_measurable (hA_succ.prodMk hxi_k)
        have hu_pert :=
          (huk_sm.mono (blockSigma_mono (beforeUStep_subset_succ m t k))).add
            (stronglyMeasurable_samPerturb hg_succ ρ)
        have hv_succ :=
          (hv_sm i).mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t (k + 1)))
        exact stronglyMeasurable_of_blockSigma hξ_meas
          ((hGU_sm i).comp_measurable ((hu_pert.measurable.prodMk hv_succ.measurable).prodMk hxi_k))
      have hbd : MemLp (fun ω ↦ ‖stocGradU i
          (uLocalIter true ρ ηu stocGradU uInit vFixed
            (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
          (vFixed i ω) (ξ (t, true, k, i) ω)‖ + Lu * |ρ|) 2 P :=
        hgU.norm.add (memLp_const (Lu * |ρ|))
      have hgU_pert : MemLp (fun ω ↦ stocGradU i
          (uLocalIter true ρ ηu stocGradU uInit vFixed
              (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω +
            samPerturb ρ (stocGradU i
              (uLocalIter true ρ ηu stocGradU uInit vFixed
                (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω)
              (vFixed i ω) (ξ (t, true, k, i) ω)))
          (vFixed i ω) (ξ (t, true, k, i) ω)) 2 P := by
        refine hbd.mono' hstep_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        set uCur := uLocalIter true ρ ηu stocGradU uInit vFixed
          (fun s j ω ↦ ξ (t, true, s, j) ω) k i ω
        set g := stocGradU i uCur (vFixed i ω) (ξ (t, true, k, i) ω)
        have hPer_un := isPerSampleUSmooth_iff.mp hPer'
        have hlip := hPer_un.2 i (uCur + samPerturb ρ g) uCur (vFixed i ω) (ξ (t, true, k, i) ω)
        rw [add_sub_cancel_left] at hlip
        have hnorm_p : ‖samPerturb ρ g‖ ≤ |ρ| := by
          rw [samPerturb_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg g)]
          by_cases hg : ‖g‖ = 0
          · simp [hg]
          · rw [div_mul_cancel₀ _ hg]
        have hm := mul_le_mul_of_nonneg_left hnorm_p hPer_un.1
        linarith [norm_le_insert' (stocGradU i (uCur + samPerturb ρ g) (vFixed i ω)
          (ξ (t, true, k, i) ω)) g]
      rw [uLocalIter_succ_true]
      exact ihk.sub (hgU_pert.const_smul ηu)

theorem dfedRound_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t : ℕ) :
    (∀ i, MemLp (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i) 2 P) ∧
    (∀ i, MemLp (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i) 2 P) := by
  induction t with
  | zero =>
    exact ⟨fun i ↦ by rw [dfedU_zero_fun]; exact memLp_const _,
           fun i ↦ by rw [dfedV_zero_fun]; exact memLp_const _⟩
  | succ t ih =>
    have hround_sm := dfedRound_stronglyMeasurable hGU_sm hGV_sm u0 v0 ξ t
      (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)
    have hv_next_mem : ∀ i, MemLp
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i) 2 P := fun i ↦ by
      rw [dfedV_succ, dfedVLocal_def]
      exact vLocalIter_memLp hSmooth hVar hGV_sm hξ_meas hξ_map hξ_indep hround_sm.1 hround_sm.2
        ih.1 ih.2 Kv i
    have hv_next_sm : ∀ i, StronglyMeasurable[blockSigma ξ (afterVPhase m t)]
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i) :=
      dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
        (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t
    have hu_local_mem : ∀ i, MemLp
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku i) 2 P := fun i ↦ by
      rw [dfedULocal_def]
      exact uLocalIter_memLp hSmooth hVar hPer hGU_sm hξ_meas hξ_map hξ_indep hround_sm.1 hv_next_sm
        ih.1 hv_next_mem Ku i
    refine ⟨fun i ↦ ?_, hv_next_mem⟩
    rw [dfedU_succ_fun]
    have hfn : (fun ω ↦ ∑ j : Fin m, W i j •
        dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω) =
        ∑ j ∈ Finset.univ, fun ω ↦ W i j •
          dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω :=
      funext fun _ ↦ by simp
    rw [hfn]
    exact memLp_finsetSum' Finset.univ fun j _ ↦ (hu_local_mem j).const_smul (W i j)

theorem dfedU_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t : ℕ) (i : Fin m) :
    MemLp (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i) 2 P :=
  (dfedRound_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t).1 i

theorem dfedV_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t : ℕ) (i : Fin m) :
    MemLp (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i) 2 P :=
  (dfedRound_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t).2 i

theorem dfedVLocal_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t k : ℕ) (i : Fin m) :
    MemLp (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) 2 P := by
  rw [dfedVLocal_def]
  exact vLocalIter_memLp hSmooth hVar hGV_sm hξ_meas hξ_map hξ_indep
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).2
    (dfedRound_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
      (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)).1
    (dfedRound_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
      (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)).2 k i

theorem dfedULocal_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t k : ℕ) (i : Fin m) :
    MemLp (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) 2 P := by
  rw [dfedULocal_def]
  exact uLocalIter_memLp hSmooth hVar hPer hGU_sm hξ_meas hξ_map hξ_indep
    (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1
    (dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t)
    (dfedRound_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
      (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)).1
    (dfedRound_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep (t + 1)
      (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)).2 k i

theorem dfedUBar_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t : ℕ) :
    MemLp (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t) 2 P := by
  have hfn :
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t =
        fun ω ↦ (m : ℝ)⁻¹ •
          (∑ i ∈ Finset.univ, fun ω' ↦
            dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω') ω := by
    ext ω
    simp [dfedUBar_def]
  rw [hfn]
  exact (memLp_finsetSum' Finset.univ fun i _ ↦
    dfedU_memLp hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t i).const_smul
    (m : ℝ)⁻¹

end IterateMemLp

end Papers.arxiv_2305_15157
