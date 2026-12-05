module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.LogBounds
public import Papers.arxiv_2303_12522.WeakExistence

import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
import PaperLib.Analysis.Sobolev.BanachAubinLions
import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.GelfandTriple
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Strict Lower Temperature Bound for Weak/Strong Solutions (`arXiv:2303.12522`)

This module proves the compactness and positivity passage-to-the-limit argument of Section 4.3
(proof of Theorem 4.6, `\label{positivity+}`) of Bies and Cieślak (`arXiv:2303.12522`), producing
a global-in-time `IsWeakSolution1D` solution `(u, u_t, u_tt, θ, θ_t)` together with an explicit
uniform strict lower temperature bound `θ(t, x) ≥ θ_hat > 0` for all `(t, x) ∈ [0, T] × [a, b]`.
Combined with Section 5 uniqueness (`Uniqueness.lean`), this immediately yields positivity for every
`IsWeakSolution1D` solution.

## Main declarations

* `Papers.«arxiv-2303.12522».exists_positive_weak_solution_1d`: existence of a global
  `IsWeakSolution1D` solution satisfying `θ_hat ≤ W1p.intervalRepresentativeL hab (θ t) x` for
  all `t ∈ [0, T]` and `x ∈ [a, b]` with `θ_hat > 0`.

## Source correspondence

* `main.tex`:
  * Section 4.3, proof of Theorem 4.6 (`\label{positivity+}`): Aubin--Lions compactness on
    `τ_n = log θ_n`, identification `e^τ = θ`, and `L^∞(0, T; H¹)` lower bound.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_pos (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma isClosed_setOf_ae_ge_Lp {α : Type*} [MeasurableSpace α] (μ : Measure α) (m : ℝ) :
    IsClosed {f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, m ≤ (f : α → ℝ) x} := by
  refine isSeqClosed_iff_isClosed.mp fun u f hu h_tendsto ↦ ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun n ↦ hu (φ n), hφ] with x hx hφx
  exact ge_of_tendsto hφx (Eventually.of_forall hx)

private lemma norm_toLp_le_mul_sqrt_pos {E : Type*} [NormedAddCommGroup E]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {f : ℝ → E}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C) :
    ‖hf_mem.toLp f‖ ≤ Real.sqrt T * C := by
  have := isFiniteMeasure_Ioo_pos 0 T
  have hsq : ‖hf_mem.toLp f‖ ^ 2 ≤ (Real.sqrt T * C) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hT.le]
    have hi_le : ∫ t in Ioo 0 T, ‖(hf_mem.toLp f : ℝ → E) t‖ ^ 2 ≤ ∫ _t in Ioo 0 T, C ^ 2 := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (integrableOn_const (by simp)) ?_
      filter_upwards [hf_mem.coeFn_toLp, hf_bdd] with t ht hb
      rw [ht]
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le] at hi_le
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hC)

private lemma eq_compLp_of_weak_of_compLp_pos {α X₀ X₁ : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X₀] [InnerProductSpace ℝ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
    {ι : X₀ →L[ℝ] X₁} {g : ℕ → Lp X₀ 2 μ} {g₀ : Lp X₀ 2 μ} {z : Lp X₁ 2 μ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X₀ 2 μ) (g k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp X₀ 2 μ) g₀)))
    (hstrong : Tendsto (fun k ↦ ι.compLp (g k)) atTop (𝓝 z)) :
    z = ι.compLp g₀ := by
  let Cι : Lp X₀ 2 μ →L[ℝ] Lp X₁ 2 μ := ι.compLpL 2 μ
  have hw1 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X₁ 2 μ) (Cι (g k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X₁ 2 μ) (Cι g₀))) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    simpa only [ContinuousLinearMap.comp_apply] using
      tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (f.comp Cι)
  have hw2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X₁ 2 μ) (Cι (g k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X₁ 2 μ) z)) :=
    (toWeakSpaceCLM ℝ (Lp X₁ 2 μ)).continuous.continuousAt.tendsto.comp hstrong
  exact (toWeakSpace ℝ (Lp X₁ 2 μ)).injective (tendsto_nhds_unique hw2 hw1)

private lemma integral_norm_sq_compLp_sub_pos {α X Y : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (u v : Lp X 2 μ) {f g : α → X}
    (hf : (u : α → X) =ᵐ[μ] f) (hg : (v : α → X) =ᵐ[μ] g) :
    ‖L.compLp u - L.compLp v‖ ^ 2 = ∫ t, ‖L (f t) - L (g t)‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  have h1 : (L.compLp u : α → Y) =ᵐ[μ] fun t ↦ L (f t) :=
    (L.coeFn_compLp' u).trans (hf.mono fun t ht ↦ by dsimp only; rw [ht])
  have h2 : (L.compLp v : α → Y) =ᵐ[μ] fun t ↦ L (g t) :=
    (L.coeFn_compLp' v).trans (hg.mono fun t ht ↦ by dsimp only; rw [ht])
  filter_upwards [Lp.coeFn_sub (L.compLp u) (L.compLp v), h1, h2] with t hsub ha hb
  rw [hsub, Pi.sub_apply, ha, hb]

private lemma extract_tau_compactness_subseq {a b T C_log : ℝ} (hab : a < b) (hT : 0 < T)
    (hC_nn : 0 ≤ C_log)
    (τ_seq : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (τt_seq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hcont : ∀ m, ContinuousOn (τ_seq m) (Icc 0 T))
    (ht_mem : ∀ m, MemLp (τt_seq m) 2 (volume.restrict (Ioo 0 T)))
    (hftc : ∀ m, ∀ t ∈ Icc 0 T,
      W1p.value (τ_seq m t) = W1p.value (τ_seq m 0) + ∫ s in (0 : ℝ)..t, τt_seq m s)
    (hτ_bd : ∀ m, ∀ t ∈ Icc 0 T, ‖τ_seq m t‖ ≤ C_log)
    (hτt_dual_bd : ∀ m, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖(W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).gelfandDual
        (τt_seq m s)‖ ≤ C_log) :
    ∃ (φ : ℕ → ℕ) (τ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      StrictMono φ ∧
      AEStronglyMeasurable τ_raw (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖τ_raw t‖ ≤ C_log) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ‖W1p.value (τ_seq (φ k) t) - W1p.value (τ_raw t)‖ ^ 2) atTop (𝓝 0) := by
  have := isFiniteMeasure_Ioo_pos a b
  have := isFiniteMeasure_Ioo_pos 0 T
  have := secondCountableTopologyEither_of_left ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have hτ_meas : ∀ m, AEStronglyMeasurable (τ_seq m) (volume.restrict (Ioo 0 T)) := fun m ↦
    ((hcont m).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
  have hτ_bdd : ∀ m, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖τ_seq m t‖ ≤ C_log := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hτ_bd m t (Ioo_subset_Icc_self ht)
  obtain ⟨τ_raw, hτ_raw_meas, hτ_raw_bdd, φ₁, hφ₁, ⟨hτ_mem, hτ_raw_mem, hτ_weak⟩, _⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hτ_meas hτ_bdd
  let ι₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  have hι₁ : IsCompactOperator ι₁ :=
    TauCeti.W1p.isCompactOperator_valueL_interval (by simp) hab
  let ι₂ : Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ]
      StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    ι₁.gelfandDual
  have hι₂ : Function.Injective ι₂ :=
    ι₁.gelfandDual_injective (TauCeti.PDE.denseRange_valueL_two ⟨Ioo a b, isOpen_Ioo⟩)
  let u_aubin : ℕ → Lp (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) 2 (volume.restrict (Ioo 0 T)) :=
    fun k ↦ (hτ_mem (φ₁ k)).toLp (τ_seq (φ₁ k))
  let v_aubin : ℕ → Lp (StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) 2
      (volume.restrict (Ioo 0 T)) :=
    fun k ↦ (ι₂.comp_memLp' (ht_mem (φ₁ k))).toLp (fun s ↦ ι₂ (τt_seq (φ₁ k) s))
  have hu_aubin_bdd : ∀ k, ‖u_aubin k‖ ≤ Real.sqrt T * C_log := fun k ↦
    norm_toLp_le_mul_sqrt_pos hT hC_nn (hτ_mem (φ₁ k)) (hτ_bdd (φ₁ k))
  have hv_aubin_bdd : ∀ k, ‖v_aubin k‖ ≤ Real.sqrt T * C_log := fun k ↦
    norm_toLp_le_mul_sqrt_pos hT hC_nn (ι₂.comp_memLp' (ht_mem (φ₁ k))) (hτt_dual_bd (φ₁ k))
  have hanti : ∀ k, ∃ c₀ : StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (fun t ↦ ι₂ (ι₁ (u_aubin k t))) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, v_aubin k s := fun k ↦ by
    refine ⟨ι₂ (W1p.value (τ_seq (φ₁ k) 0)), ?_⟩
    have hcoe_u := (hτ_mem (φ₁ k)).coeFn_toLp
    have hcoe_v : (v_aubin k : ℝ → StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
        =ᵐ[volume.restrict (Ioo 0 T)] fun s ↦ ι₂ (τt_seq (φ₁ k) s) :=
      (ι₂.comp_memLp' (ht_mem (φ₁ k))).coeFn_toLp
    filter_upwards [hcoe_u, ae_restrict_mem measurableSet_Ioo] with t htu htI
    dsimp only [u_aubin] at htu ⊢
    rw [htu]
    have hftc_k := hftc (φ₁ k) t (Ioo_subset_Icc_self htI)
    have hval_eq : ι₁ (τ_seq (φ₁ k) t) = W1p.value (τ_seq (φ₁ k) t) := W1p.valueL_apply _
    rw [hval_eq, hftc_k, map_add]
    congr 1
    have hi_nt : IntervalIntegrable (τt_seq (φ₁ k)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
        (((ht_mem (φ₁ k)).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right htI.2.le) le_rfl))
    have hcomm := ι₂.intervalIntegral_comp_comm hi_nt
    have hint_ae : ∫ s in (0 : ℝ)..t, ι₂ (τt_seq (φ₁ k) s) = ∫ s in (0 : ℝ)..t, v_aubin k s := by
      rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htI.2.le) hcoe_v).mono
          fun s hs ↦ hs.symm)
    exact hcomm.symm.trans hint_ae
  obtain ⟨φ₂, τ_L2_lim, hφ₂, hτ_L2_lim⟩ :=
    exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral (by simp) (by norm_num) hι₁ hι₂ hT
      hu_aubin_bdd hv_aubin_bdd hanti
  have hτ_L2_eq : τ_L2_lim = ι₁.compLp (hτ_raw_mem.toLp τ_raw) :=
    eq_compLp_of_weak_of_compLp_pos (hτ_weak.comp hφ₂.tendsto_atTop) hτ_L2_lim
  refine ⟨φ₁ ∘ φ₂, τ_raw, hφ₁.comp hφ₂, hτ_raw_meas, hτ_raw_bdd, ?_⟩
  have hnorm_zero : Tendsto (fun k ↦ ‖ι₁.compLp (u_aubin (φ₂ k)) - τ_L2_lim‖ ^ 2) atTop (𝓝 0) := by
    have hsub := (tendsto_iff_norm_sub_tendsto_zero.mp hτ_L2_lim).pow 2
    simpa only [Function.comp_def, zero_pow two_ne_zero] using hsub
  refine hnorm_zero.congr fun k ↦ ?_
  rw [hτ_L2_eq]
  refine (integral_norm_sq_compLp_sub_pos ι₁ (u_aubin (φ₂ k)) (hτ_raw_mem.toLp τ_raw)
    (hτ_mem (φ₁ (φ₂ k))).coeFn_toLp hτ_raw_mem.coeFn_toLp).trans ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [ι₁]
  rw [W1p.valueL_apply, W1p.valueL_apply]
  rfl

private lemma tendsto_value_seq_of_integral_sq_zero {a b T C : ℝ}
    (f : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hf_cont : ∀ k, ContinuousOn (f k) (Icc 0 T))
    (hf_bd : ∀ k, ∀ t ∈ Icc 0 T, ‖f k t‖ ≤ C)
    {g : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖g t‖ ≤ C)
    (hL2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ‖W1p.value (f k t) - W1p.value (g t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Tendsto (fun k ↦ W1p.value (f (ρ k) t)) atTop (𝓝 (W1p.value (g t))) := by
  have := isFiniteMeasure_Ioo_pos 0 T
  let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  have hdiff_meas : ∀ k, AEStronglyMeasurable
      (fun t ↦ W1p.value (f k t) - W1p.value (g t)) (volume.restrict (Ioo 0 T)) := fun k ↦
    ((valL.continuous.comp_continuousOn (hf_cont k)).aestronglyMeasurable
      measurableSet_Icc |>.mono_set Ioo_subset_Icc_self).congr
      (.of_forall fun _ ↦ W1p.valueL_apply _) |>.sub
      ((valL.continuous.comp_aestronglyMeasurable hg_meas).congr
        (.of_forall fun _ ↦ W1p.valueL_apply _))
  have hdiff_mem : ∀ k, MemLp (fun t ↦ W1p.value (f k t) - W1p.value (g t)) 2
      (volume.restrict (Ioo 0 T)) := fun k ↦ by
    refine MemLp.of_bound (hdiff_meas k) (2 * C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_bd] with t ht htg
    have h1 : ‖W1p.value (f k t)‖ ≤ C :=
      (W1p.norm_value_le _).trans (hf_bd k t (Ioo_subset_Icc_self ht))
    have h2 : ‖W1p.value (g t)‖ ≤ C := (W1p.norm_value_le _).trans htg
    exact (norm_sub_le _ _).trans (by linarith)
  have hf_meas : ∀ k, AEStronglyMeasurable (fun t ↦ W1p.value (f k t))
      (volume.restrict (Ioo 0 T)) := fun k ↦
    ((valL.continuous.comp_continuousOn (hf_cont k)).aestronglyMeasurable
      measurableSet_Icc |>.mono_set Ioo_subset_Icc_self).congr
      (.of_forall fun _ ↦ W1p.valueL_apply _)
  have hg_val_meas : AEStronglyMeasurable (fun t ↦ W1p.value (g t))
      (volume.restrict (Ioo 0 T)) :=
    (valL.continuous.comp_aestronglyMeasurable hg_meas).congr
      (.of_forall fun _ ↦ W1p.valueL_apply _)
  have hd_lp : Tendsto (fun k ↦ (hdiff_mem k).toLp (fun t ↦ W1p.value (f k t) - W1p.value (g t)))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero]
    have hsq : Tendsto (fun k ↦ ‖(hdiff_mem k).toLp
        (fun t ↦ W1p.value (f k t) - W1p.value (g t))‖ ^ 2) atTop (𝓝 0) := by
      refine hL2.congr fun k ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(hdiff_mem k).coeFn_toLp] with t ht
      rw [ht]
    have hrt : Tendsto (fun k ↦ Real.sqrt (‖(hdiff_mem k).toLp
        (fun t ↦ W1p.value (f k t) - W1p.value (g t))‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hf_lp_mem : ∀ k, MemLp (fun t ↦ W1p.value (f k t)) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    MemLp.of_bound (hf_meas k) C ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (W1p.norm_value_le _).trans (hf_bd k t (Ioo_subset_Icc_self ht)))
  have hg_lp_mem : MemLp (fun t ↦ W1p.value (g t)) 2 (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound hg_val_meas C (hg_bd.mono fun _ ht ↦ (W1p.norm_value_le _).trans ht)
  let g_lp : Lp (Lp ℝ 2 (volume.restrict (Ioo a b))) 2 (volume.restrict (Ioo 0 T)) :=
    hg_lp_mem.toLp (fun t ↦ W1p.value (g t))
  have hsub_lp : Tendsto (fun k ↦ (hf_lp_mem k).toLp (fun t ↦ W1p.value (f k t))) atTop
      (𝓝 g_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hd_lp ⊢
    refine hd_lp.congr fun k ↦ ?_
    rw [sub_zero]
    have heq : (hdiff_mem k).toLp (fun t ↦ W1p.value (f k t) - W1p.value (g t)) =
        (hf_lp_mem k).toLp (fun t ↦ W1p.value (f k t)) - g_lp := by
      apply Lp.ext
      filter_upwards [(hf_lp_mem k).coeFn_toLp, hg_lp_mem.coeFn_toLp, (hdiff_mem k).coeFn_toLp,
        Lp.coeFn_sub ((hf_lp_mem k).toLp (fun t ↦ W1p.value (f k t))) g_lp] with t h1 h2 h3 h4
      rw [h3, h4, Pi.sub_apply, h1, h2]
    rw [heq]
  obtain ⟨ρ, hρ, hρ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hsub_lp).exists_seq_tendsto_ae
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hρ_ae, ae_all_iff.mpr fun k ↦ (hf_lp_mem (ρ k)).coeFn_toLp,
    hg_lp_mem.coeFn_toLp] with t ht hfk hg_t
  refine (ht.congr fun k ↦ hfk k).trans_eq ?_
  rw [hg_t]

private lemma ae_exp_eq_of_approx_limits {a b T : ℝ} (hab : a < b)
    (θ_seq τ_seq : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_lim τ_lim : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hθ_pos : ∀ k, ∀ s ∈ Icc 0 T, ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (θ_seq k s) x)
    (hτ_rep : ∀ k, ∀ s ∈ Icc 0 T, ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab (τ_seq k s) x =
        Real.log (W1p.intervalRepresentativeL hab (θ_seq k s) x))
    (hθ_tend : Tendsto (fun k ↦ W1p.value (θ_seq k t)) atTop (𝓝 (W1p.value θ_lim)))
    (hτ_tend : Tendsto (fun k ↦ W1p.value (τ_seq k t)) atTop (𝓝 (W1p.value τ_lim))) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Real.exp ((W1p.value τ_lim : ℝ → ℝ) x) = (W1p.value θ_lim : ℝ → ℝ) x := by
  have := isFiniteMeasure_Ioo_pos a b
  obtain ⟨σ₁, hσ₁, hθ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hθ_tend).exists_seq_tendsto_ae
  obtain ⟨σ₂, hσ₂, hτ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hτ_tend.comp hσ₁.tendsto_atTop)).exists_seq_tendsto_ae
  let ι : ℕ → ℕ := σ₁ ∘ σ₂
  have hθ_ae' : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun j ↦ (W1p.value (θ_seq (ι j) t) : ℝ → ℝ) x) atTop
        (𝓝 ((W1p.value θ_lim : ℝ → ℝ) x)) :=
    hθ_ae.mono fun x hx ↦ hx.comp hσ₂.tendsto_atTop
  have hexp_eq : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (Ioo a b),
      Real.exp ((W1p.value (τ_seq (ι j) t) : ℝ → ℝ) x) =
        (W1p.value (θ_seq (ι j) t) : ℝ → ℝ) x := fun j ↦ by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (τ_seq (ι j) t),
      W1p.value_ae_eq_intervalRepresentativeL hab (θ_seq (ι j) t)] with x hτx hθx
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    rw [hτx, hθx, hτ_rep (ι j) t htIcc (projIcc a b hab.le x),
      Real.exp_log (hθ_pos (ι j) t htIcc (projIcc a b hab.le x))]
  filter_upwards [hθ_ae', hτ_ae, ae_all_iff.mpr hexp_eq] with x hxθ hxτ hxexp
  have h1 : Tendsto (fun j ↦ (W1p.value (θ_seq (ι j) t) : ℝ → ℝ) x) atTop
      (𝓝 (Real.exp ((W1p.value τ_lim : ℝ → ℝ) x))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hxτ).congr (fun j ↦ hxexp j)
  exact tendsto_nhds_unique h1 hxθ

/-- **Section 4.3 Positivity Construction (`\label{positivity+}`):**
Given regular strictly positive initial data `(u₀, v₀, θ₀)`, there exists a global-in-time
`IsWeakSolution1D` solution `(u, u_t, u_tt, θ, θ_t)` and a constant `θ_hat > 0` such that
`θ(t, x) ≥ θ_hat` everywhere on `[0, T] × [a, b]`. -/
theorem exists_positive_weak_solution_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ_hat : ℝ),
      IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t ∧
      0 < θ_hat ∧
      ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ t) x := by
  have := isFiniteMeasure_Ioo_pos a b
  have := isFiniteMeasure_Ioo_pos 0 T
  obtain ⟨C, hC_nn, hC_bd⟩ := uniform_bounds_approx_1d (μ := μ) hab hT hdata
  obtain ⟨C_log, hClog_nn, hClog_bd⟩ := log_approx_uniform_bounds (μ := μ) hab hT hdata
  let ord : ℕ → ℕ := fun n ↦ n + 1
  have hex : ∀ n : ℕ, ∃ (c : ℝ → Fin (ord n) → ℝ)
      (θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ c θ_n θ_nt := fun n ↦ by
    obtain ⟨c, θ_n, θ_nt, _, _, hapx, _⟩ := exists_approx_solution_1d hab hT hdata (ord n)
    exact ⟨c, θ_n, θ_nt, hapx⟩
  choose c θ_n θ_nt happrox using hex
  have hex_log : ∀ n : ℕ, ∃ (τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      ContinuousOn τ_n (Icc 0 T) ∧
      MemLp τ_nt 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Icc a b,
        W1p.intervalRepresentativeL hab (τ_n t) x =
          Real.log (W1p.intervalRepresentativeL hab (θ_n n t) x)) ∧
      (∀ t ∈ Icc 0 T, ‖τ_n t‖ ≤ C_log) ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T),
        ‖(W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).gelfandDual
          (τ_nt s)‖ ≤ C_log) := fun n ↦ hClog_bd (happrox n)
  choose τ_n τ_nt hτ_cont hτnt_mem hτ_ftc hτ_rep hτ_bd hτnt_bd using hex_log
  obtain ⟨φ_τ, τ_raw, hφ_τ, hτ_raw_meas, hτ_raw_bdd, hτ_L2⟩ :=
    extract_tau_compactness_subseq hab hT hClog_nn τ_n τ_nt hτ_cont hτnt_mem hτ_ftc hτ_bd hτnt_bd
  let ord' : ℕ → ℕ := fun k ↦ ord (φ_τ k)
  let c' : ∀ k, ℝ → Fin (ord' k) → ℝ := fun k ↦ c (φ_τ k)
  let θ_n' : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k ↦ θ_n (φ_τ k)
  let θ_nt' : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun k ↦ θ_nt (φ_τ k)
  let τ_n' : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k ↦ τ_n (φ_τ k)
  have happrox' : ∀ k, IsApproxSolution1D a b T μ hab (ord' k) u₀ v₀ θ₀ (c' k) (θ_n' k) (θ_nt' k) :=
    fun k ↦ happrox (φ_τ k)
  have hbd' : ∀ k,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c' k t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c' k s j) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c' k t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c' k s j) t))‖ ≤ C ∧
        ‖θ_n' k t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt' k s‖ ^ 2 ≤ C ^ 2 := fun k ↦
    ⟨fun t ht ↦
      let h := (hC_bd (happrox' k)).1 t ht
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
     (hC_bd (happrox' k)).2⟩
  obtain ⟨ψ, u_raw, u_t_raw, u_tt, θ_raw, θ_t, hψ, hu_raw, hu_t_raw, hu_tt, hθ_raw, hθt_pair,
      hz_ws, hut_ws, hutt_ws, hθ_ws, hθt_ws, hθ_L2⟩ :=
    exists_weak_compactness_subseq_of_approx hab hT ord' c' θ_n' θ_nt' happrox' hC_nn hbd'
  have hord : Tendsto (fun k ↦ ord' (ψ k)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ_τ (ψ k))) (hφ_τ.comp hψ).tendsto_atTop
  obtain ⟨u, u_t, θ, hsol, _, hθ_ae⟩ := weak_solution_of_compactness_limits_1d hab hT hdata ord' ψ
    hord c' θ_n' θ_nt' happrox' hbd' hu_raw hu_t_raw hu_tt hθ_raw hθt_pair.1
    hz_ws hut_ws hutt_ws hθ_ws hθt_ws hθ_L2
  let θ_seq : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k ↦ θ_n' (ψ k)
  let τ_seq : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k ↦ τ_n' (ψ k)
  obtain ⟨ρ₁, hρ₁, hθ_pt_t⟩ := tendsto_value_seq_of_integral_sq_zero θ_seq
    (fun k ↦ (happrox' (ψ k)).2.2.2.1) (fun k t ht ↦ (hbd' (ψ k)).1 t ht |>.2.2.2.2)
    hθ_raw.1 hθ_raw.2 hθ_L2
  have hτ_L2_sub : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ‖W1p.value (τ_seq (ρ₁ k) t) - W1p.value (τ_raw t)‖ ^ 2) atTop (𝓝 0) :=
    (hτ_L2.comp hψ.tendsto_atTop).comp hρ₁.tendsto_atTop
  obtain ⟨ρ₂, hρ₂, hτ_pt_t⟩ := tendsto_value_seq_of_integral_sq_zero
    (fun k ↦ τ_seq (ρ₁ k)) (fun k ↦ hτ_cont (φ_τ (ψ (ρ₁ k))))
    (fun k t ht ↦ hτ_bd (φ_τ (ψ (ρ₁ k))) t ht) hτ_raw_meas hτ_raw_bdd hτ_L2_sub
  have hθ_pos_sub : ∀ k, ∀ s ∈ Icc 0 T, ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (θ_seq (ρ₁ (ρ₂ k)) s) x := fun k s hs x ↦ by
    obtain ⟨m_pos, hm_pos, hm_bd⟩ :=
      approx_positivity_of_isApproxSolution1D hab hT hdata (happrox (φ_τ (ψ (ρ₁ (ρ₂ k)))))
    exact hm_pos.trans_le (hm_bd s hs x)
  have hτ_rep_sub : ∀ k, ∀ s ∈ Icc 0 T, ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab (τ_seq (ρ₁ (ρ₂ k)) s) x =
        Real.log (W1p.intervalRepresentativeL hab (θ_seq (ρ₁ (ρ₂ k)) s) x) :=
    fun k s hs x ↦ hτ_rep (φ_τ (ψ (ρ₁ (ρ₂ k)))) s hs x
  let θ_hat : ℝ := Real.exp (-(sobolevIntervalConst (b - a) * C_log))
  have hae_t_ge : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
      θ_hat ≤ (W1p.value (θ t) : ℝ → ℝ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ_pt_t, hτ_pt_t, hθ_ae, hτ_raw_bdd]
      with t ht ht_θ ht_τ ht_eq ht_bd
    have hexp := ae_exp_eq_of_approx_limits (hab := hab)
      (fun k ↦ θ_seq (ρ₁ (ρ₂ k))) (fun k ↦ τ_seq (ρ₁ (ρ₂ k))) (θ t) (τ_raw t) ht hθ_pos_sub
      hτ_rep_sub (by rw [ht_eq]; exact ht_θ.comp hρ₂.tendsto_atTop) ht_τ
    filter_upwards [hexp, W1p.value_ae_eq_intervalRepresentativeL hab (τ_raw t)] with x hxe hrx
    have hτ_le : |(W1p.value (τ_raw t) : ℝ → ℝ) x| ≤ sobolevIntervalConst (b - a) * C_log := by
      rw [hrx]
      exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab (τ_raw t)
        (projIcc a b hab.le x)).trans
        (mul_le_mul_of_nonneg_left ht_bd (sobolevIntervalConst_nonneg _))
    have hneg_le : -(sobolevIntervalConst (b - a) * C_log) ≤ (W1p.value (τ_raw t) : ℝ → ℝ) x :=
      (abs_le.mp hτ_le).1
    rw [← hxe]
    exact Real.exp_le_exp.mpr hneg_le
  have hθ_cont := hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hclosed := isClosed_setOf_ae_ge_Lp (volume.restrict (Ioo a b)) θ_hat
  have hall_t := continuousOn_mem_closed_of_ae_mem hT hclosed hθ_cont hae_t_ge
  refine ⟨u, u_t, u_tt, θ, θ_t, θ_hat, hsol, Real.exp_pos _, fun t ht ↦ ?_⟩
  exact rep_ge_of_value_ae_ge hab (θ t) θ_hat (hall_t t ht)

end Papers.arxiv_2303_12522
