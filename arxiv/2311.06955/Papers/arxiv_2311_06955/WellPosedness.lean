module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Rybalko, D. M. Semenov, A. L. Fradkov,
   "Synchronization of Morris-Lecar mathematical models of neural activity", arXiv:2311.06955 (v1),
   https://arxiv.org/abs/2311.06955. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06955.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Forward Well-Posedness, Invariant Gating Slab, and Absorbing Bounds

Global forward existence, uniqueness, gating-variable invariance, and explicit global and absorbing
a priori bounds for both the single-neuron Morris–Lecar model and the 5D closed-loop
speed-gradient adaptive coupled Morris–Lecar system.

## Main declarations

* **Gating invariance and exponential attraction to `[0, 1]`**:
  * `ODE.MorrisLecarParams.gate_sub_one_le_exp_of_hasDerivWithinAt_Icc`,
    `ODE.MorrisLecarParams.neg_gate_le_exp_of_hasDerivWithinAt_Icc`,
    `ODE.MorrisLecarParams.gate_mem_Icc_of_hasDerivWithinAt_Icc`,
    `ODE.MorrisLecarParams.gate_mem_Icc_zero_one_of_hasDerivWithinAt_Icc`,
    `ODE.MorrisLecarParams.gate_mem_Ioo_zero_one_of_hasDerivWithinAt_Icc`,
    `ODE.MorrisLecarParams.gate_mem_Ioo_zero_one_of_pos_of_hasDerivWithinAt_Icc`
  * `ODE.MorrisLecarParams.IsSingleNeuronSolOn.gate_exp_bounds`,
    `ODE.MorrisLecarParams.IsSingleNeuronSolOn.gate_mem_Icc_zero_one`,
    `ODE.MorrisLecarParams.IsSingleNeuronSolOn.gate_mem_Ioo_zero_one`
  * `ODE.MorrisLecarParams.IsCoupledSolOn.gate_exp_bounds`,
    `ODE.MorrisLecarParams.IsCoupledSolOn.gate_mem_Icc_zero_one`,
    `ODE.MorrisLecarParams.IsCoupledSolOn.gate_mem_Ioo_zero_one`
  * `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn.gate_exp_bounds`,
    `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn.gate_mem_Icc_zero_one`,
    `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn.gate_mem_Ioo_zero_one`
* **Voltage drift and absorbing radii**:
  * `ODE.MorrisLecarParams.voltageForcingBound`, `ODE.MorrisLecarParams.absorbingVoltageBound`,
    `ODE.MorrisLecarParams.singleVoltageBound`
  * `ODE.MorrisLecarParams.mul_voltageRate_le_linear`,
    `ODE.MorrisLecarParams.mul_voltageRate_le_of_nonneg`,
    `ODE.MorrisLecarParams.mul_voltageRate_le_of_ge_neg`
* **Single-neuron well-posedness and absorbing ball**:
  * `ODE.MorrisLecarParams.singleNeuronSol_voltage_le_of_gate_nonneg`,
    `ODE.MorrisLecarParams.singleNeuronSol_voltage_le`,
    `ODE.MorrisLecarParams.existsUnique_singleNeuronSol`,
    `ODE.MorrisLecarParams.existsUnique_singleNeuron_globalForwardODESol`,
    `ODE.MorrisLecarParams.singleNeuronSol_absorbing`
* **5D adaptive coupled system well-posedness and global/absorbing bounds**:
  * `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn.monotoneOn_sigma`,
    `ODE.MorrisLecarParams.existsUnique_adaptiveSyncSol`,
    `ODE.MorrisLecarParams.existsUnique_adaptiveField_globalForwardODESol`,
    `ODE.MorrisLecarParams.adaptiveSyncSol_bounded`,
    `ODE.MorrisLecarParams.adaptiveSyncSol_eventually_bounded`
* **Benchmark simulation instantiations**:
  * `ODE.existsUnique_benchmark_singleNeuronSol`,
    `ODE.existsUnique_benchmark_adaptiveSyncSol`

## Source correspondence

* Single Morris–Lecar model (`main.tex`, lines 33–60,
  `\label{ML}`) -> `ODE.MorrisLecarParams.existsUnique_singleNeuronSol`,
  `ODE.MorrisLecarParams.singleNeuronSol_absorbing`,
  `ODE.MorrisLecarParams.IsSingleNeuronSolOn.gate_mem_Icc_zero_one`.
* Biological boundedness assumption (`main.tex`, lines 117–118) ->
  `ODE.MorrisLecarParams.adaptiveSyncSol_bounded`,
  `ODE.MorrisLecarParams.adaptiveSyncSol_eventually_bounded`.
* Closed-loop 5D adaptive synchronization system (`main.tex`, lines 140–148,
  `\label{fin_syst}`) -> `ODE.MorrisLecarParams.existsUnique_adaptiveSyncSol`,
  `ODE.MorrisLecarParams.existsUnique_adaptiveField_globalForwardODESol`.
* Benchmark simulation configurations (`main.tex`, lines 154–166,
  `\label{init1}`, `\label{init2}`) -> `ODE.existsUnique_benchmark_singleNeuronSol`,
  `ODE.existsUnique_benchmark_adaptiveSyncSol`.

-/

@[expose] public section

open Filter Metric ODE Set
open scoped Topology

namespace Papers.arxiv_2311_06955

namespace MorrisLecarParams

/-! ## 1. Biophysical Gating Invariance and Exponential Attraction to `[0, 1]` -/

section GatingInvariance

private lemma gateRate_le_neg_lam_sub_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    (V : ℝ) {N : ℝ} (hN : 1 ≤ N) : p.gateRate V N ≤ -p.lam * (N - 1) := by
  rw [gateRate_def, div_eq_mul_inv]
  have hinv : 1 ≤ (p.tauN V)⁻¹ := (one_le_inv₀ (p.tauN_pos V)).mpr (p.tauN_le_one V)
  have hdiv : (p.nInf V - N) * (p.tauN V)⁻¹ ≤ p.nInf V - N := by nlinarith [p.nInf_lt_one V]
  nlinarith [p.nInf_lt_one V, hp.lam_pos]

private lemma neg_gateRate_le_neg_lam_neg {p : MorrisLecarParams} (hp : p.IsPhysical)
    (V : ℝ) {N : ℝ} (hN : N ≤ 0) : -p.gateRate V N ≤ -p.lam * (-N) := by
  rw [gateRate_def, div_eq_mul_inv]
  have hinv : 1 ≤ (p.tauN V)⁻¹ := (one_le_inv₀ (p.tauN_pos V)).mpr (p.tauN_le_one V)
  have hdiv : p.nInf V - N ≤ (p.nInf V - N) * (p.tauN V)⁻¹ := by nlinarith [p.nInf_pos V]
  nlinarith [p.nInf_pos V, hp.lam_pos]

private lemma gateRate_neg_of_nInf_lt {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ} (hlt : p.nInf V < N) : p.gateRate V N < 0 := by
  rw [gateRate_def]
  exact mul_neg_of_pos_of_neg hp.lam_pos (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (p.tauN_pos V))

private lemma gateRate_pos_of_lt_nInf {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ} (hlt : N < p.nInf V) : 0 < p.gateRate V N := by
  rw [gateRate_def]
  exact mul_pos hp.lam_pos (div_pos (sub_pos.mpr hlt) (p.tauN_pos V))

private lemma exists_last_le_of_continuousOn {g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ B) (hgb : B < g b) :
    ∃ tstar ∈ Ico a b, g tstar = B ∧ ∀ s ∈ Icc tstar b, B ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ B}
  have hS_closed : IsClosed S :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hge_Ioc : ∀ s ∈ Ioc tstar b, B ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge_star : B ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hge_Ioc s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge_star, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge_star) fun hgt ↦ hge_Ioc s ⟨hgt, hs.2⟩

private lemma le_max_zero_mul_exp_of_hasDerivWithinAt {g g' : ℝ → ℝ} {T lam : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T))
    (hgd : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici s) s)
    (hle : ∀ s ∈ Ico 0 T, 0 ≤ g s → g' s ≤ -lam * g s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    g t ≤ max (g 0) 0 * Real.exp (-lam * t) := by
  by_contra hnot
  have hgt : max (g 0) 0 * Real.exp (-lam * t) < g t := lt_of_not_ge hnot
  have hpos_rhs : 0 ≤ max (g 0) 0 * Real.exp (-lam * t) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hgt0 : 0 < g t := by linarith
  have hcross : ∀ {a : ℝ}, a ∈ Icc 0 t → g a ≤ 0 → False := fun {a} ha hga ↦ by
    have hsub_a : Icc a t ⊆ Icc 0 T := fun _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans ht.2⟩
    obtain ⟨tstar, htstar, hgstar, hge⟩ :=
      exists_last_le_of_continuousOn ha.2 (hg_cont.mono hsub_a) hga hgt0
    have hsub : Icc tstar t ⊆ Icc 0 T :=
      fun _ hs ↦ ⟨ha.1.trans (htstar.1.trans hs.1), hs.2.trans ht.2⟩
    have hW_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (hg_cont.mono hsub)
      (fun s hs ↦ hgd s ⟨ha.1.trans (htstar.1.trans hs.1), hs.2.trans_le ht.2⟩)
      (fun s hs ↦ hle s ⟨ha.1.trans (htstar.1.trans hs.1), hs.2.trans_le ht.2⟩
        (hge s (Ico_subset_Icc_self hs))) ⟨htstar.2.le, le_rfl⟩
    rw [hgstar, zero_mul] at hW_le
    linarith
  by_cases hge_all : ∀ s ∈ Icc 0 t, 0 ≤ g s
  · have hW_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hgd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs ↦ hle s ⟨hs.1, hs.2.trans_le ht.2⟩ (hge_all s (Ico_subset_Icc_self hs)))
      ⟨ht.1, le_rfl⟩
    rw [sub_zero, ← neg_mul] at hW_le
    linarith [mul_le_mul_of_nonneg_right (le_max_left (g 0) 0) (Real.exp_pos (-lam * t)).le]
  · push Not at hge_all
    obtain ⟨a, ha, hga⟩ := hge_all
    exact hcross ha hga.le

/-- Exponential decay of excess gating activation above `1` on `[0, T]`: if `N` is continuous on
`[0, T]` and has right derivative `p.gateRate (V s) (N s)` on `[0, T)`, then
`N t - 1 ≤ max (N 0 - 1) 0 * Real.exp (-p.lam * t)` for every `t ∈ [0, T]`. -/
theorem gate_sub_one_le_exp_of_hasDerivWithinAt_Icc {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} {T : ℝ} (hN_cont : ContinuousOn N (Icc 0 T))
    (hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    N t - 1 ≤ max (N 0 - 1) 0 * Real.exp (-p.lam * t) :=
  le_max_zero_mul_exp_of_hasDerivWithinAt (g := fun s ↦ N s - 1) (hN_cont.sub continuousOn_const)
    (fun s hs ↦ (hNd s hs).sub_const 1)
    (fun s _ hge ↦ p.gateRate_le_neg_lam_sub_one hp (V s) (by linarith)) ht

/-- Exponential decay of negative gating activation below `0` on `[0, T]`: if `N` is continuous on
`[0, T]` and has right derivative `p.gateRate (V s) (N s)` on `[0, T)`, then
`-N t ≤ max (-N 0) 0 * Real.exp (-p.lam * t)` for every `t ∈ [0, T]`. -/
theorem neg_gate_le_exp_of_hasDerivWithinAt_Icc {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} {T : ℝ} (hN_cont : ContinuousOn N (Icc 0 T))
    (hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    -N t ≤ max (-N 0) 0 * Real.exp (-p.lam * t) :=
  le_max_zero_mul_exp_of_hasDerivWithinAt (g := fun s ↦ -N s) hN_cont.neg
    (fun s hs ↦ (hNd s hs).neg)
    (fun s _ hge ↦ p.neg_gateRate_le_neg_lam_neg hp (V s) (by linarith)) ht

/-- On `[0, T]`, `N t` stays trapped inside `[min (N 0) 0, max (N 0) 1]` and satisfies
`|N t| ≤ max |N 0| 1`. -/
theorem gate_mem_Icc_of_hasDerivWithinAt_Icc {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} {T : ℝ} (hN_cont : ContinuousOn N (Icc 0 T))
    (hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    N t ∈ Icc (min (N 0) 0) (max (N 0) 1) ∧ |N t| ≤ max |N 0| 1 := by
  have hup := p.gate_sub_one_le_exp_of_hasDerivWithinAt_Icc hp hN_cont hNd ht
  have hlo := p.neg_gate_le_exp_of_hasDerivWithinAt_Icc hp hN_cont hNd ht
  have hexp_le : Real.exp (-p.lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.lam_pos.le) ht.1)
  have hN_le : N t ≤ max (N 0) 1 := by
    have h1 : max (N 0 - 1) 0 * Real.exp (-p.lam * t) ≤ max (N 0 - 1) 0 * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (le_max_right _ _)
    have hmax1 : max (N 0 - 1) 0 = max (N 0) 1 - 1 := by
      rcases le_total (N 0) 1 with h | h
      · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    linarith
  have hN_ge : min (N 0) 0 ≤ N t := by
    have h1 : max (-N 0) 0 * Real.exp (-p.lam * t) ≤ max (-N 0) 0 * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (le_max_right _ _)
    have hmax : max (-N 0) 0 = -min (N 0) 0 := by
      rcases le_total (N 0) 0 with h | h
      · simp [min_eq_left h, max_eq_left (neg_nonneg.mpr h)]
      · simp [min_eq_right h, max_eq_right (neg_nonpos.mpr h)]
    linarith
  refine ⟨⟨hN_ge, hN_le⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : -max |N 0| 1 ≤ min (N 0) 0 := by
      rw [le_min_iff]
      exact ⟨by linarith [neg_abs_le (N 0), le_max_left |N 0| 1],
        by linarith [le_max_right |N 0| 1]⟩
    linarith
  · have : max (N 0) 1 ≤ max |N 0| 1 := max_le_max (le_abs_self _) le_rfl
    linarith

/-- Biophysical `[0, 1]` slab invariance on `[0, T]`: if `N 0 ∈ Icc 0 1`, then `N t ∈ Icc 0 1` for
all `t ∈ Icc 0 T`. -/
theorem gate_mem_Icc_zero_one_of_hasDerivWithinAt_Icc {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} {T : ℝ} (hN_cont : ContinuousOn N (Icc 0 T))
    (hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s)
    (h0 : N 0 ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    N t ∈ Icc 0 1 := by
  have hmem := (p.gate_mem_Icc_of_hasDerivWithinAt_Icc hp hN_cont hNd ht).1
  rw [min_eq_right h0.1, max_eq_right h0.2] at hmem
  exact hmem

private lemma pos_of_continuousOn_of_deriv_pos_near_zero {g g' φ : ℝ → ℝ} {T : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T)) (hφ_cont : ContinuousOn φ (Icc 0 T))
    (hgd : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici s) s)
    (hg_nn : ∀ s ∈ Icc 0 T, 0 ≤ g s) (hg0 : 0 < g 0)
    (hφ_zero : ∀ s ∈ Icc 0 T, g s = 0 → 0 < φ s)
    (hd_pos : ∀ s ∈ Ico 0 T, 0 < φ s → 0 < g' s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < g t := by
  by_contra hnot
  have hgt0 : g t = 0 := le_antisymm (not_lt.mp hnot) (hg_nn t ht)
  let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
  have hS_closed : IsClosed S :=
    (hg_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  let t₁ : ℝ := sInf S
  have hmem : t₁ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hgt0.le⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne hmem.1.1 fun h ↦ by
    have hm := hmem.2; rw [← h] at hm; linarith
  have hg_pos_lt : ∀ s ∈ Ico 0 t₁, 0 < g s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle⟩)
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨hmem.1.1, hmem.1.2.trans ht.2⟩
  have hgt₁ : g t₁ = 0 := le_antisymm hmem.2 (hg_nn t₁ ht₁_mem)
  have hφ_at : ContinuousWithinAt φ (Icc 0 t₁) t₁ :=
    (hφ_cont.mono (Icc_subset_Icc_right ht₁_mem.2)) t₁ ⟨hmem.1.1, le_rfl⟩
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hφ_at (φ t₁) (hφ_zero t₁ ht₁_mem hgt₁)
  let c : ℝ := max 0 (t₁ - δ / 2)
  have hct₁ : c < t₁ := max_lt ht₁_pos (by linarith)
  have hsub_c : Icc c t₁ ⊆ Icc 0 T :=
    fun _ hs ↦ ⟨(le_max_left 0 _).trans hs.1, hs.2.trans ht₁_mem.2⟩
  have hmono := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -g s) (lam := 0)
    (hg_cont.mono hsub_c).neg
    (fun s hs ↦ (hgd s ⟨(le_max_left 0 _).trans hs.1, hs.2.trans_le ht₁_mem.2⟩).neg)
    (fun s hs ↦ by
      simp only [neg_zero, zero_mul]
      have hs_mem : s ∈ Icc 0 t₁ := ⟨(le_max_left 0 _).trans hs.1, hs.2.le⟩
      have hdist : dist s t₁ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le)]
        linarith [hs.1, le_max_right 0 (t₁ - δ / 2)]
      have hclose := hδ_prop hs_mem hdist
      rw [Real.dist_eq] at hclose
      linarith [hd_pos s ⟨hs_mem.1, hs.2.trans_le ht₁_mem.2⟩ (by linarith [(abs_lt.mp hclose).1])])
    ⟨hct₁.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hmono
  linarith [hg_pos_lt c ⟨le_max_left _ _, hct₁⟩]

/-- Open `(0, 1)` gating slab invariance on `[0, T]`: if `V` and `N` are continuous on `[0, T]` and
`N 0 ∈ Ioo 0 1`, then `N t ∈ Ioo 0 1` for all `t ∈ Icc 0 T`. -/
theorem gate_mem_Ioo_zero_one_of_hasDerivWithinAt_Icc {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} {T : ℝ} (hV_cont : ContinuousOn V (Icc 0 T))
    (hN_cont : ContinuousOn N (Icc 0 T))
    (hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s)
    (h0 : N 0 ∈ Ioo 0 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    N t ∈ Ioo 0 1 := by
  have hIcc : ∀ s ∈ Icc 0 T, N s ∈ Icc 0 1 := fun _ hs ↦
    p.gate_mem_Icc_zero_one_of_hasDerivWithinAt_Icc hp hN_cont hNd (Ioo_subset_Icc_self h0) hs
  have hnInf_c : ContinuousOn (fun s ↦ p.nInf (V s)) (Icc 0 T) :=
    p.contDiff_nInf.continuous.comp_continuousOn hV_cont
  refine ⟨pos_of_continuousOn_of_deriv_pos_near_zero (g := N) (φ := fun s ↦ p.nInf (V s) - N s)
      hN_cont (hnInf_c.sub hN_cont) hNd (fun s hs ↦ (hIcc s hs).1) h0.1
      (fun s _ h0s ↦ by linarith [p.nInf_pos (V s)])
      (fun s _ hlt ↦ p.gateRate_pos_of_lt_nInf hp (by linarith)) ht, ?_⟩
  have hpos_sub := pos_of_continuousOn_of_deriv_pos_near_zero (g := fun s ↦ 1 - N s)
    (φ := fun s ↦ N s - p.nInf (V s)) (continuousOn_const.sub hN_cont) (hN_cont.sub hnInf_c)
    (fun s hs ↦ ((hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt.sub (hNd s hs)).congr_deriv
      (zero_sub _))
    (fun s hs ↦ sub_nonneg.mpr (hIcc s hs).2) (sub_pos.mpr h0.2)
    (fun s _ h0s ↦ by linarith [p.nInf_lt_one (V s)])
    (fun s _ hlt ↦ neg_pos.mpr (p.gateRate_neg_of_nInf_lt hp (by linarith))) ht
  linarith

private lemma exists_step_mem_Ioo_of_deriv_pos {g : ℝ → ℝ} {d T t : ℝ}
    (hgc : ContinuousOn g (Icc 0 T)) (hgd : HasDerivWithinAt g d (Ici 0) 0)
    (hg0 : g 0 = 0) (hd : 0 < d) (ht : t ∈ Ioc 0 T) :
    ∃ δ ∈ Ioo 0 t, g δ ∈ Ioo 0 1 := by
  have hT_nn : 0 ≤ T := ht.1.le.trans ht.2
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hgd).mono_left
      (nhdsWithin_mono 0 fun _ hs ↦ ⟨(Set.mem_Ioi.mp hs).le, (Set.mem_Ioi.mp hs).ne'⟩)
  have hIoo_mem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
  have hsub_nhds : Ioo 0 t ⊆ Icc 0 T := fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hcont0 : Tendsto g (𝓝[Ioo 0 t] 0) (𝓝 0) := by
    simpa [hg0] using (hgc 0 ⟨le_rfl, hT_nn⟩).tendsto.mono_left (nhdsWithin_mono 0 hsub_nhds)
  rw [nhdsWithin_Ioo_eq_nhdsGT ht.1] at hcont0
  obtain ⟨δ, hδ_mem, hδ_slope, hδ_lt1⟩ := (hIoo_mem.and
    ((hslope.eventually (Ioi_mem_nhds (show d / 2 < d by linarith))).and
      (hcont0.eventually (Iio_mem_nhds zero_lt_one)))).exists
  have hs0 : 0 < (g δ - g 0) / (δ - 0) := by
    simpa [slope_def_field] using (half_pos hd).trans hδ_slope
  have hgδ_pos : 0 < g δ := by
    have := (div_pos_iff.mp hs0).resolve_right (fun h ↦ by linarith [hδ_mem.1, h.2])
    linarith [this.1]
  exact ⟨δ, hδ_mem, hgδ_pos, hδ_lt1⟩

/-- Even starting on the boundary `N 0 ∈ [0, 1]`, at every strictly positive time `t ∈ (0, T]` the
gating variable enters the strict interior `(0, 1)`. -/
theorem gate_mem_Ioo_zero_one_of_pos_of_hasDerivWithinAt_Icc {p : MorrisLecarParams}
    (hp : p.IsPhysical) {V N : ℝ → ℝ} {T : ℝ} (hV_cont : ContinuousOn V (Icc 0 T))
    (hN_cont : ContinuousOn N (Icc 0 T))
    (hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s)
    (h0 : N 0 ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    N t ∈ Ioo 0 1 := by
  by_cases h0_in : N 0 ∈ Ioo 0 1
  · exact p.gate_mem_Ioo_zero_one_of_hasDerivWithinAt_Icc hp hV_cont hN_cont hNd h0_in
      ⟨ht.1.le, ht.2⟩
  · have hd0 := hNd 0 ⟨le_rfl, ht.1.trans_le ht.2⟩
    have hex_step : ∃ δ ∈ Ioo 0 t, N δ ∈ Ioo 0 1 := by
      rcases h0.1.eq_or_lt with hN0 | hN0_pos
      · exact exists_step_mem_Ioo_of_deriv_pos hN_cont hd0 hN0.symm
          (p.gateRate_pos_of_lt_nInf hp (by rw [← hN0]; exact p.nInf_pos (V 0))) ht
      · have hN1 : N 0 = 1 := le_antisymm h0.2 (not_lt.mp fun hlt ↦ h0_in ⟨hN0_pos, hlt⟩)
        obtain ⟨δ, hδ, h1sub⟩ := exists_step_mem_Ioo_of_deriv_pos (g := fun s ↦ 1 - N s)
          (continuousOn_const.sub hN_cont)
          (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.sub hd0).congr_deriv (zero_sub _))
          (by linarith)
          (neg_pos.mpr (p.gateRate_neg_of_nInf_lt hp (by rw [hN1]; exact p.nInf_lt_one (V 0)))) ht
        exact ⟨δ, hδ, by linarith [h1sub.2], by linarith [h1sub.1]⟩
    obtain ⟨δ, hδ, hNδ⟩ := hex_step
    have hmaps : MapsTo (fun u : ℝ ↦ u + δ) (Icc 0 (T - δ)) (Icc 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.1, hδ.1], by linarith [hu.2]⟩
    have hmaps_co : MapsTo (fun u : ℝ ↦ u + δ) (Ico 0 (T - δ)) (Ico 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.1, hδ.1], by linarith [hu.2]⟩
    have hV_shift : ContinuousOn (fun u ↦ V (u + δ)) (Icc 0 (T - δ)) :=
      hV_cont.comp (continuous_id.add continuous_const).continuousOn hmaps
    have hN_shift : ContinuousOn (fun u ↦ N (u + δ)) (Icc 0 (T - δ)) :=
      hN_cont.comp (continuous_id.add continuous_const).continuousOn hmaps
    have hNd_shift : ∀ s ∈ Ico 0 (T - δ),
        HasDerivWithinAt (fun u ↦ N (u + δ)) (p.gateRate (V (s + δ)) (N (s + δ))) (Ici s) s :=
      fun s hs ↦ by
        have hmaps_s : MapsTo (fun u : ℝ ↦ u + δ) (Ici s) (Ici (s + δ)) :=
          fun u (hu : s ≤ u) ↦ add_le_add_left hu δ
        simpa only [one_smul, Function.comp_def] using
          (hNd (s + δ) (hmaps_co hs)).scomp s
            ((hasDerivAt_id' s).add_const δ).hasDerivWithinAt hmaps_s
    have hres := p.gate_mem_Ioo_zero_one_of_hasDerivWithinAt_Icc hp hV_shift hN_shift hNd_shift
      (by simpa only [zero_add] using hNδ) (t := t - δ) ⟨sub_nonneg.mpr hδ.2.le, by linarith [ht.2]⟩
    simpa only [sub_add_cancel] using hres

private lemma gate_bounds_of_Ici {p : MorrisLecarParams} (hp : p.IsPhysical) {V N : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hN_cont : ContinuousOn N (Ici 0))
    (hNd : ∀ s ∈ Ici 0, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici 0) s) :
    (∀ t ≥ 0, N t - 1 ≤ max (N 0 - 1) 0 * Real.exp (-p.lam * t) ∧
        -N t ≤ max (-N 0) 0 * Real.exp (-p.lam * t) ∧
        N t ∈ Icc (min (N 0) 0) (max (N 0) 1) ∧ |N t| ≤ max |N 0| 1) ∧
      (N 0 ∈ Icc 0 1 → ∀ t ≥ 0, N t ∈ Icc 0 1) ∧
      (N 0 ∈ Ioo 0 1 → ∀ t ≥ 0, N t ∈ Ioo 0 1) ∧
      (N 0 ∈ Icc 0 1 → ∀ t > 0, N t ∈ Ioo 0 1) := by
  have hNd_Ici : ∀ T : ℝ, ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s :=
    fun _ s hs ↦ (hNd s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  refine ⟨fun t ht ↦ ?_, fun h0 t ht ↦ ?_, fun h0 t ht ↦ ?_, fun h0 t ht ↦ ?_⟩
  · have hNc : ContinuousOn N (Icc 0 t) := hN_cont.mono Icc_subset_Ici_self
    exact ⟨p.gate_sub_one_le_exp_of_hasDerivWithinAt_Icc hp hNc (hNd_Ici t) ⟨ht, le_rfl⟩,
      p.neg_gate_le_exp_of_hasDerivWithinAt_Icc hp hNc (hNd_Ici t) ⟨ht, le_rfl⟩,
      p.gate_mem_Icc_of_hasDerivWithinAt_Icc hp hNc (hNd_Ici t) ⟨ht, le_rfl⟩⟩
  · exact p.gate_mem_Icc_zero_one_of_hasDerivWithinAt_Icc hp (hN_cont.mono Icc_subset_Ici_self)
      (hNd_Ici t) h0 ⟨ht, le_rfl⟩
  · exact p.gate_mem_Ioo_zero_one_of_hasDerivWithinAt_Icc hp (hV_cont.mono Icc_subset_Ici_self)
      (hN_cont.mono Icc_subset_Ici_self) (hNd_Ici t) h0 ⟨ht, le_rfl⟩
  · exact p.gate_mem_Ioo_zero_one_of_pos_of_hasDerivWithinAt_Icc hp
      (hV_cont.mono Icc_subset_Ici_self) (hN_cont.mono Icc_subset_Ici_self) (hNd_Ici t) h0
      ⟨ht, le_rfl⟩

/-- Exponential attraction to `[0, 1]` and uniform trapping bounds for the gating coordinate of any
global single-neuron Morris–Lecar solution on `[0, ∞)`. -/
theorem IsSingleNeuronSolOn.gate_exp_bounds {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} (hsol : p.IsSingleNeuronSolOn (Ici 0) V N) {t : ℝ} (ht : 0 ≤ t) :
    N t - 1 ≤ max (N 0 - 1) 0 * Real.exp (-p.lam * t) ∧
      -N t ≤ max (-N 0) 0 * Real.exp (-p.lam * t) ∧
      N t ∈ Icc (min (N 0) 0) (max (N 0) 1) ∧ |N t| ≤ max |N 0| 1 :=
  let hs := isSingleNeuronSolOn_iff.mp hsol
  (gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).1.continuousWithinAt)
    (fun s hs0 ↦ (hs s hs0).2.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2)).1 t ht

/-- Biophysical `[0, 1]` slab invariance for any global single-neuron Morris–Lecar solution. -/
theorem IsSingleNeuronSolOn.gate_mem_Icc_zero_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} (hsol : p.IsSingleNeuronSolOn (Ici 0) V N) (h0 : N 0 ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : N t ∈ Icc 0 1 :=
  let hs := isSingleNeuronSolOn_iff.mp hsol
  (gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).1.continuousWithinAt)
    (fun s hs0 ↦ (hs s hs0).2.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2)).2.1 h0 t ht

/-- Open `(0, 1)` slab invariance for any global single-neuron Morris–Lecar solution on `[0, ∞)`. -/
theorem IsSingleNeuronSolOn.gate_mem_Ioo_zero_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} (hsol : p.IsSingleNeuronSolOn (Ici 0) V N) (h0 : N 0 ∈ Ioo 0 1)
    {t : ℝ} (ht : 0 ≤ t) : N t ∈ Ioo 0 1 :=
  let hs := isSingleNeuronSolOn_iff.mp hsol
  (gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).1.continuousWithinAt)
    (fun s hs0 ↦ (hs s hs0).2.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2)).2.2.1 h0 t ht

/-- Exponential attraction to `[0, 1]` and uniform trapping bounds for both gating coordinates of
any coupled Morris–Lecar solution on `[0, ∞)`. -/
theorem IsCoupledSolOn.gate_exp_bounds {p : MorrisLecarParams} (hp : p.IsPhysical)
    {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} (hsol : p.IsCoupledSolOn (Ici 0) σ V₁ N₁ V₂ N₂)
    {t : ℝ} (ht : 0 ≤ t) :
    (N₁ t - 1 ≤ max (N₁ 0 - 1) 0 * Real.exp (-p.lam * t) ∧
      -N₁ t ≤ max (-N₁ 0) 0 * Real.exp (-p.lam * t) ∧
      N₁ t ∈ Icc (min (N₁ 0) 0) (max (N₁ 0) 1) ∧ |N₁ t| ≤ max |N₁ 0| 1) ∧
    (N₂ t - 1 ≤ max (N₂ 0 - 1) 0 * Real.exp (-p.lam * t) ∧
      -N₂ t ≤ max (-N₂ 0) 0 * Real.exp (-p.lam * t) ∧
      N₂ t ∈ Icc (min (N₂ 0) 0) (max (N₂ 0) 1) ∧ |N₂ t| ≤ max |N₂ 0| 1) :=
  let hs := isCoupledSolOn_iff.mp hsol
  ⟨(gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).1.continuousWithinAt)
      (fun s hs0 ↦ (hs s hs0).2.1.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2.1)).1 t ht,
    (gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).2.2.1.continuousWithinAt)
      (fun s hs0 ↦ (hs s hs0).2.2.2.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2.2.2)).1 t ht⟩

/-- Biophysical `[0, 1]` slab invariance for both gating coordinates of any coupled solution. -/
theorem IsCoupledSolOn.gate_mem_Icc_zero_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} (hsol : p.IsCoupledSolOn (Ici 0) σ V₁ N₁ V₂ N₂)
    (h1 : N₁ 0 ∈ Icc 0 1) (h2 : N₂ 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    N₁ t ∈ Icc 0 1 ∧ N₂ t ∈ Icc 0 1 :=
  let hs := isCoupledSolOn_iff.mp hsol
  ⟨(gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).1.continuousWithinAt)
      (fun s hs0 ↦ (hs s hs0).2.1.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2.1)).2.1 h1 t ht,
    (gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).2.2.1.continuousWithinAt)
      (fun s hs0 ↦ (hs s hs0).2.2.2.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2.2.2)).2.1 h2 t ht⟩

/-- Open `(0, 1)` slab invariance for both gating coordinates of any coupled solution. -/
theorem IsCoupledSolOn.gate_mem_Ioo_zero_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} (hsol : p.IsCoupledSolOn (Ici 0) σ V₁ N₁ V₂ N₂)
    (h1 : N₁ 0 ∈ Ioo 0 1) (h2 : N₂ 0 ∈ Ioo 0 1) {t : ℝ} (ht : 0 ≤ t) :
    N₁ t ∈ Ioo 0 1 ∧ N₂ t ∈ Ioo 0 1 :=
  let hs := isCoupledSolOn_iff.mp hsol
  ⟨(gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).1.continuousWithinAt)
      (fun s hs0 ↦ (hs s hs0).2.1.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2.1)).2.2.1 h1 t ht,
    (gate_bounds_of_Ici hp (fun s hs0 ↦ (hs s hs0).2.2.1.continuousWithinAt)
      (fun s hs0 ↦ (hs s hs0).2.2.2.continuousWithinAt) (fun s hs0 ↦ (hs s hs0).2.2.2)).2.2.1 h2
      t ht⟩

/-- Exponential attraction to `[0, 1]` and uniform trapping bounds for both gating coordinates of
any 5D adaptive synchronization trajectory on `[0, ∞)`. -/
theorem IsAdaptiveSyncSolOn.gate_exp_bounds {p : MorrisLecarParams} (hp : p.IsPhysical) {γ : ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ)
    {t : ℝ} (ht : 0 ≤ t) :
    (N₁ t - 1 ≤ max (N₁ 0 - 1) 0 * Real.exp (-p.lam * t) ∧
      -N₁ t ≤ max (-N₁ 0) 0 * Real.exp (-p.lam * t) ∧
      N₁ t ∈ Icc (min (N₁ 0) 0) (max (N₁ 0) 1) ∧ |N₁ t| ≤ max |N₁ 0| 1) ∧
    (N₂ t - 1 ≤ max (N₂ 0 - 1) 0 * Real.exp (-p.lam * t) ∧
      -N₂ t ≤ max (-N₂ 0) 0 * Real.exp (-p.lam * t) ∧
      N₂ t ∈ Icc (min (N₂ 0) 0) (max (N₂ 0) 1) ∧ |N₂ t| ≤ max |N₂ 0| 1) :=
  hsol.isCoupledSolOn.gate_exp_bounds hp ht

/-- Biophysical `[0, 1]` slab invariance for both gating coordinates of any 5D adaptive solution. -/
theorem IsAdaptiveSyncSolOn.gate_mem_Icc_zero_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ)
    (h1 : N₁ 0 ∈ Icc 0 1) (h2 : N₂ 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    N₁ t ∈ Icc 0 1 ∧ N₂ t ∈ Icc 0 1 :=
  hsol.isCoupledSolOn.gate_mem_Icc_zero_one hp h1 h2 ht

/-- Open `(0, 1)` slab invariance for both gating coordinates of any 5D adaptive solution. -/
theorem IsAdaptiveSyncSolOn.gate_mem_Ioo_zero_one {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ)
    (h1 : N₁ 0 ∈ Ioo 0 1) (h2 : N₂ 0 ∈ Ioo 0 1) {t : ℝ} (ht : 0 ≤ t) :
    N₁ t ∈ Ioo 0 1 ∧ N₂ t ∈ Ioo 0 1 :=
  hsol.isCoupledSolOn.gate_mem_Ioo_zero_one hp h1 h2 ht

end GatingInvariance

/-! ## 2. Voltage Drift Estimates, Trapping Radii, and Absorbing Bounds -/

section VoltageBounds

/-- Upper bound on the constant/bounded forcing coefficient
$g_L |V_L| + g_{Ca} |V_{Ca}| + g_K M_N |V_K| + |I|$ when $|N| \le M_N$. -/
noncomputable def voltageForcingBound (p : MorrisLecarParams) (M_N : ℝ) : ℝ :=
  p.gL * |p.vL| + p.gCa * |p.vCa| + p.gK * M_N * |p.vK| + |p.extCurrent|

/-- Defining equality for `ODE.MorrisLecarParams.voltageForcingBound`. -/
theorem voltageForcingBound_def (p : MorrisLecarParams) (M_N : ℝ) :
    p.voltageForcingBound M_N =
      p.gL * |p.vL| + p.gCa * |p.vCa| + p.gK * M_N * |p.vK| + |p.extCurrent| := rfl

/-- Under `IsPhysical` and `0 ≤ M_N`, `p.voltageForcingBound M_N` is nonnegative. -/
theorem voltageForcingBound_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {M_N : ℝ} (hM : 0 ≤ M_N) : 0 ≤ p.voltageForcingBound M_N := by
  rw [voltageForcingBound_def]
  have := hp.gL_pos.le; have := hp.gCa_nonneg; have := hp.gK_nonneg; positivity

/-- Parameter-dependent absorbing voltage radius valid for both single Morris–Lecar neurons and
5D adaptive coupled pairs once gating variables enter `[-1/2, 3/2]`. -/
noncomputable def absorbingVoltageBound (p : MorrisLecarParams) : ℝ :=
  3 * p.voltageForcingBound (3 / 2) / p.gL + 2

/-- Defining equality for `ODE.MorrisLecarParams.absorbingVoltageBound`. -/
theorem absorbingVoltageBound_def (p : MorrisLecarParams) :
    p.absorbingVoltageBound = 3 * p.voltageForcingBound (3 / 2) / p.gL + 2 := rfl

/-- Under `IsPhysical`, `p.absorbingVoltageBound` is strictly positive (`≥ 2`). -/
theorem absorbingVoltageBound_pos {p : MorrisLecarParams} (hp : p.IsPhysical) :
    0 < p.absorbingVoltageBound := by
  rw [absorbingVoltageBound_def]
  have h0 : 0 ≤ p.voltageForcingBound (3 / 2) := p.voltageForcingBound_nonneg hp (by norm_num)
  linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h0) hp.gL_pos.le]

/-- Explicit global trapping voltage radius for a single Morris–Lecar neuron starting at `(V₀, N₀)`,
uniformly valid for arbitrary initial gating values `N₀ ∈ ℝ` using the relaxation horizon
`2 * (p.gK + 1) * max (-N₀) 0 / (p.lam * p.gL)`. -/
noncomputable def singleVoltageBound (p : MorrisLecarParams) (V₀ N₀ : ℝ) : ℝ :=
  let M_N := max |N₀| 1
  let C₀ := p.voltageForcingBound M_N
  let K_V := (2 * p.gK * M_N + 1) / p.cap
  let C_V := C₀ ^ 2 / (2 * p.cap)
  let T_N := (2 * (p.gK + 1) * max (-N₀) 0) / (p.lam * p.gL)
  Real.sqrt (2 * max (((1 / 2) * V₀ ^ 2 + C_V / K_V) * Real.exp (K_V * T_N)) (2 * (C₀ / p.gL) ^ 2))

/-- Defining equality for `ODE.MorrisLecarParams.singleVoltageBound`. -/
theorem singleVoltageBound_def (p : MorrisLecarParams) (V₀ N₀ : ℝ) :
    p.singleVoltageBound V₀ N₀ =
      let M_N := max |N₀| 1
      let C₀ := p.voltageForcingBound M_N
      let K_V := (2 * p.gK * M_N + 1) / p.cap
      let C_V := C₀ ^ 2 / (2 * p.cap)
      let T_N := (2 * (p.gK + 1) * max (-N₀) 0) / (p.lam * p.gL)
      Real.sqrt (2 * max (((1 / 2) * V₀ ^ 2 + C_V / K_V) * Real.exp (K_V * T_N))
        (2 * (C₀ / p.gL) ^ 2)) := rfl

/-- `p.singleVoltageBound V₀ N₀` is nonnegative. -/
theorem singleVoltageBound_nonneg (p : MorrisLecarParams) (V₀ N₀ : ℝ) :
    0 ≤ p.singleVoltageBound V₀ N₀ := Real.sqrt_nonneg _

private lemma cap_mul_voltageRate_le {p : MorrisLecarParams} (hp : p.IsPhysical)
    {M_N V N : ℝ} (hN : |N| ≤ M_N) :
    p.cap * (V * p.voltageRate V N) ≤
      (-p.gL - p.gK * N) * V ^ 2 + p.voltageForcingBound M_N * |V| := by
  rw [voltageRate_def, voltageForcingBound_def]
  have hid : p.cap * (V * ((1 / p.cap) * (-p.gL * (V - p.vL) -
      p.gCa * p.mInf V * (V - p.vCa) - p.gK * N * (V - p.vK) + p.extCurrent))) =
      (-p.gL - p.gK * N) * V ^ 2 - p.gCa * p.mInf V * V ^ 2 +
        (p.gL * p.vL + p.gCa * p.mInf V * p.vCa + p.gK * N * p.vK + p.extCurrent) * V := by
    field_simp [hp.cap_ne_zero]; ring
  rw [hid]
  have hm_sq : 0 ≤ p.gCa * p.mInf V * V ^ 2 :=
    mul_nonneg (mul_nonneg hp.gCa_nonneg (p.mInf_nonneg V)) (sq_nonneg V)
  have hlin : (p.gL * p.vL + p.gCa * p.mInf V * p.vCa + p.gK * N * p.vK + p.extCurrent) * V ≤
      (p.gL * |p.vL| + p.gCa * |p.vCa| + p.gK * M_N * |p.vK| + |p.extCurrent|) * |V| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hca : |p.gCa * p.mInf V * p.vCa| ≤ p.gCa * |p.vCa| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp.gCa_nonneg, abs_of_nonneg (p.mInf_nonneg V)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hp.gCa_nonneg (p.mInf_le_one V)) (abs_nonneg _)
    have hk : |p.gK * N * p.vK| ≤ p.gK * M_N * |p.vK| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp.gK_nonneg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hp.gK_nonneg) (abs_nonneg _)
    have hL : |p.gL * p.vL| = p.gL * |p.vL| := by rw [abs_mul, abs_of_nonneg hp.gL_pos.le]
    have h1 := abs_add_le (p.gL * p.vL + p.gCa * p.mInf V * p.vCa + p.gK * N * p.vK) p.extCurrent
    have h2 := abs_add_le (p.gL * p.vL + p.gCa * p.mInf V * p.vCa) (p.gK * N * p.vK)
    have h3 := abs_add_le (p.gL * p.vL) (p.gCa * p.mInf V * p.vCa)
    linarith
  linarith

/-- Linear-growth voltage energy drift bound valid for arbitrary gating values `|N| ≤ M_N`. -/
theorem mul_voltageRate_le_linear {p : MorrisLecarParams} (hp : p.IsPhysical)
    {M_N V N : ℝ} (hN : |N| ≤ M_N) :
    V * p.voltageRate V N ≤ ((2 * p.gK * M_N + 1) / p.cap) * ((1 / 2) * V ^ 2) +
        p.voltageForcingBound M_N ^ 2 / (2 * p.cap) := by
  have h1 := p.cap_mul_voltageRate_le hp (V := V) hN
  have hquad : (-p.gL - p.gK * N) * V ^ 2 ≤ p.gK * M_N * V ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by have := (abs_le.mp hN).1; nlinarith [hp.gK_nonneg, hp.gL_pos]) (sq_nonneg V)
  have hyoung : p.voltageForcingBound M_N * |V| ≤
      (1 / 2) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / 2 := by
    nlinarith [sq_nonneg (|V| - p.voltageForcingBound M_N), sq_abs V]
  have hdiv := div_le_div_of_nonneg_right (by linarith : p.cap * (V * p.voltageRate V N) ≤
    (p.gK * M_N + 1 / 2) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / 2) hp.cap_pos.le
  calc V * p.voltageRate V N = (p.cap * (V * p.voltageRate V N)) / p.cap := by
        field_simp [hp.cap_ne_zero]
    _ ≤ ((2 * p.gK * M_N + 1) / p.cap) * ((1 / 2) * V ^ 2) +
          p.voltageForcingBound M_N ^ 2 / (2 * p.cap) := hdiv.trans_eq (by ring)

/-- Dissipative voltage energy drift bound when `0 ≤ N ≤ M_N`. -/
theorem mul_voltageRate_le_of_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {M_N V N : ℝ} (hN0 : 0 ≤ N) (hNM : N ≤ M_N) :
    V * p.voltageRate V N ≤ -(p.gL / p.cap) * ((1 / 2) * V ^ 2) +
        p.voltageForcingBound M_N ^ 2 / (2 * p.cap * p.gL) := by
  have h1 := p.cap_mul_voltageRate_le hp (V := V) (abs_le.mpr ⟨by linarith, hNM⟩)
  have hquad : (-p.gL - p.gK * N) * V ^ 2 ≤ -p.gL * V ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hp.gK_nonneg hN0) (sq_nonneg V)]
  have hyoung : p.voltageForcingBound M_N * |V| ≤
      (p.gL / 2) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / (2 * p.gL) := by
    have hsq : 0 ≤ (p.gL * |V| - p.voltageForcingBound M_N) ^ 2 / (2 * p.gL) :=
      div_nonneg (sq_nonneg _) (by linarith [hp.gL_pos])
    have hexp : (p.gL * |V| - p.voltageForcingBound M_N) ^ 2 / (2 * p.gL) =
        (p.gL / 2) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / (2 * p.gL) -
          p.voltageForcingBound M_N * |V| := by
      field_simp [hp.gL_pos.ne']; linear_combination p.gL ^ 2 * sq_abs V
    linarith
  have hdiv := div_le_div_of_nonneg_right (by linarith : p.cap * (V * p.voltageRate V N) ≤
    -(p.gL / 2) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / (2 * p.gL)) hp.cap_pos.le
  calc V * p.voltageRate V N = (p.cap * (V * p.voltageRate V N)) / p.cap := by
        field_simp [hp.cap_ne_zero]
    _ ≤ -(p.gL / p.cap) * ((1 / 2) * V ^ 2) +
          p.voltageForcingBound M_N ^ 2 / (2 * p.cap * p.gL) :=
        hdiv.trans_eq (by field_simp [hp.cap_ne_zero, hp.gL_pos.ne'])

/-- Dissipative voltage energy drift bound once `N` satisfies `-(p.gL / (2 * (p.gK + 1))) ≤ N`
and `|N| ≤ M_N`. -/
theorem mul_voltageRate_le_of_ge_neg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {M_N V N : ℝ} (hN_low : -(p.gL / (2 * (p.gK + 1))) ≤ N) (hN_abs : |N| ≤ M_N) :
    V * p.voltageRate V N ≤ -(p.gL / (2 * p.cap)) * ((1 / 2) * V ^ 2) +
        p.voltageForcingBound M_N ^ 2 / (p.cap * p.gL) := by
  have h1 := p.cap_mul_voltageRate_le hp (V := V) hN_abs
  have hgK1 : 0 < p.gK + 1 := by linarith [hp.gK_nonneg]
  have hquad : (-p.gL - p.gK * N) * V ^ 2 ≤ -(p.gL / 2) * V ^ 2 := by
    have hdiv_nn : 0 ≤ p.gL / (2 * (p.gK + 1)) := div_nonneg hp.gL_pos.le (by positivity)
    have hmul : p.gK * (-N) ≤ p.gL / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hp.gK_nonneg).trans
        ((mul_le_mul_of_nonneg_right (by linarith : p.gK ≤ p.gK + 1) hdiv_nn).trans_eq
          (by field_simp [hgK1.ne']))
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg V)
  have hyoung : p.voltageForcingBound M_N * |V| ≤
      (p.gL / 4) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / p.gL := by
    have hsq : 0 ≤ (p.gL * |V| - 2 * p.voltageForcingBound M_N) ^ 2 / (4 * p.gL) :=
      div_nonneg (sq_nonneg _) (by linarith [hp.gL_pos])
    have hexp : (p.gL * |V| - 2 * p.voltageForcingBound M_N) ^ 2 / (4 * p.gL) =
        (p.gL / 4) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / p.gL -
          p.voltageForcingBound M_N * |V| := by
      field_simp [hp.gL_pos.ne']; linear_combination p.gL ^ 2 * sq_abs V
    linarith
  have hdiv := div_le_div_of_nonneg_right (by linarith : p.cap * (V * p.voltageRate V N) ≤
    -(p.gL / 4) * V ^ 2 + p.voltageForcingBound M_N ^ 2 / p.gL) hp.cap_pos.le
  calc V * p.voltageRate V N = (p.cap * (V * p.voltageRate V N)) / p.cap := by
        field_simp [hp.cap_ne_zero]
    _ ≤ -(p.gL / (2 * p.cap)) * ((1 / 2) * V ^ 2) +
          p.voltageForcingBound M_N ^ 2 / (p.cap * p.gL) :=
        hdiv.trans_eq (by field_simp [hp.cap_ne_zero, hp.gL_pos.ne']; ring)

end VoltageBounds

/-! ## 3. Single-Neuron Global Forward Well-Posedness and Absorbing Bounds -/

section SingleNeuronWellPosedness

private lemma abs_le_of_half_sq_le {v R : ℝ} (hle : (1 / 2) * v ^ 2 ≤ R) :
    |v| ≤ Real.sqrt (2 * R) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma mul_exp_neg_le_of_div_le {A r B u : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hB : 0 < B) (hu : A / (r * B) ≤ u) :
    A * Real.exp (-r * u) ≤ B := by
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]; exact hB.le
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 : 1 + r * u ≤ Real.exp (r * u) := by linarith [Real.add_one_le_exp (r * u)]
    have hpos_l : 0 < 1 + r * u := by
      have : 0 ≤ u := (div_nonneg hA (mul_pos hr hB).le).trans hu
      positivity
    have hexp_inv : Real.exp (-r * u) ≤ 1 / (1 + r * u) := by
      rw [neg_mul, Real.exp_neg, one_div]; exact inv_anti₀ hpos_l h1
    have hru : A / B ≤ r * u := by
      have hmul := mul_le_mul_of_nonneg_left hu hr.le
      have hEq : A / B = r * (A / (r * B)) := by field_simp [hr.ne', hB.ne']
      linarith
    have hden : A / B ≤ 1 + r * u := by linarith
    have hAB_pos : 0 < A / B := div_pos hA_pos hB
    calc A * Real.exp (-r * u) ≤ A * (1 / (1 + r * u)) := mul_le_mul_of_nonneg_left hexp_inv hA
      _ ≤ A * (1 / (A / B)) := by gcongr
      _ = B := by field_simp [hA_pos.ne', hB.ne']

private lemma exp_neg_lam_le_of_T_N {p : MorrisLecarParams} (hp : p.IsPhysical)
    {N₀ t : ℝ} (ht : 2 * (p.gK + 1) * max (-N₀) 0 / (p.lam * p.gL) ≤ t) :
    max (-N₀) 0 * Real.exp (-p.lam * t) ≤ p.gL / (2 * (p.gK + 1)) := by
  have hgK1 : 0 < p.gK + 1 := by linarith [hp.gK_nonneg]
  have hB : 0 < p.gL / (2 * (p.gK + 1)) := div_pos hp.gL_pos (by positivity)
  refine mul_exp_neg_le_of_div_le (le_max_right _ _) hp.lam_pos hB (ht.trans' ?_)
  field_simp [hp.lam_pos.ne', hp.gL_pos.ne', hgK1.ne']
  exact le_rfl

private lemma half_sq_deriv_Ici {V : ℝ → ℝ} {d s : ℝ}
    (hd : HasDerivWithinAt V d (Ici s) s) :
    HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * V u ^ 2) (V s * d) (Ici s) s := by
  refine ((hd.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

private lemma local_singleNeuron_compact_trap {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V₀ N₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsLocalForwardODESol p.singleField univ (V₀, N₀) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |(x t).1| ≤ p.singleVoltageBound V₀ N₀ ∧ |(x t).2| ≤ max |N₀| 1 := by
  let V : ℝ → ℝ := fun s ↦ (x s).1
  let N : ℝ → ℝ := fun s ↦ (x s).2
  have hV0 : V 0 = V₀ := congrArg Prod.fst hx.apply_zero
  have hN0 : N 0 = N₀ := congrArg Prod.snd hx.apply_zero
  have hVc : ContinuousOn V (Icc 0 T) := continuous_fst.comp_continuousOn hx.continuousOn
  have hNc : ContinuousOn N (Icc 0 T) := continuous_snd.comp_continuousOn hx.continuousOn
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (p.voltageRate (V s) (N s)) (Ici s) s :=
    fun s hs ↦ by have hd := hx.hasDerivWithinAt_Ici hs; exact hd.fst
  have hNd : ∀ s ∈ Ico 0 T, HasDerivWithinAt N (p.gateRate (V s) (N s)) (Ici s) s :=
    fun s hs ↦ by have hd := hx.hasDerivWithinAt_Ici hs; exact hd.snd
  have hN_trap : ∀ s ∈ Icc 0 T, |N s| ≤ max |N₀| 1 := fun s hs ↦ by
    simpa [hN0] using (p.gate_mem_Icc_of_hasDerivWithinAt_Icc hp hNc hNd hs).2
  have hN_neg : ∀ s ∈ Icc 0 T, -N s ≤ max (-N₀) 0 * Real.exp (-p.lam * s) := fun s hs ↦ by
    simpa [hN0] using p.neg_gate_le_exp_of_hasDerivWithinAt_Icc hp hNc hNd hs
  let M_N : ℝ := max |N₀| 1
  have hM_N_pos : 0 < M_N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₀ : ℝ := p.voltageForcingBound M_N
  let K_V : ℝ := (2 * p.gK * M_N + 1) / p.cap
  let C_V : ℝ := C₀ ^ 2 / (2 * p.cap)
  let T_N : ℝ := (2 * (p.gK + 1) * max (-N₀) 0) / (p.lam * p.gL)
  let Q_TN : ℝ := ((1 / 2) * V₀ ^ 2 + C_V / K_V) * Real.exp (K_V * T_N)
  have hcap_pos : 0 < p.cap := hp.cap_pos
  have hgK_nn : 0 ≤ p.gK := hp.gK_nonneg
  have hgL_pos : 0 < p.gL := hp.gL_pos
  have hlam_pos : 0 < p.lam := hp.lam_pos
  have hKV_pos : 0 < K_V := div_pos (by positivity) hcap_pos
  have hCV_nn : 0 ≤ C_V := div_nonneg (sq_nonneg _) (by positivity)
  have hTN_nn : 0 ≤ T_N := div_nonneg (by positivity) (by positivity)
  let Q : ℝ → ℝ := fun s ↦ (1 / 2) * V s ^ 2
  have hQc : ContinuousOn Q (Icc 0 T) := continuousOn_const.mul (hVc.pow 2)
  have hQd : ∀ s ∈ Ico 0 T, HasDerivWithinAt Q (V s * p.voltageRate (V s) (N s)) (Ici s) s :=
    fun s hs ↦ half_sq_deriv_Ici (hVd s hs)
  have hQ_before : ∀ s ∈ Icc 0 (min T T_N), Q s ≤ Q_TN := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hsTN : s ≤ T_N := hs.2.trans (min_le_right _ _)
    let W : ℝ → ℝ := fun u ↦ Q u + C_V / K_V
    have hWc : ContinuousOn W (Icc 0 s) :=
      (hQc.mono (Icc_subset_Icc_right hsT.2)).add continuousOn_const
    have hWd : ∀ u ∈ Ico 0 s, HasDerivWithinAt W (V u * p.voltageRate (V u) (N u)) (Ici u) u :=
      fun u hu ↦ (hQd u ⟨hu.1, hu.2.trans_le hsT.2⟩).add_const _
    have hWle : ∀ u ∈ Ico 0 s, V u * p.voltageRate (V u) (N u) ≤ -(-K_V) * W u := fun u hu ↦ by
      have hlin := p.mul_voltageRate_le_linear hp (V := V u)
        (hN_trap u ⟨hu.1, hu.2.le.trans hsT.2⟩)
      have hid : -(-K_V) * W u = K_V * Q u + C_V := by
        dsimp only [W]; rw [neg_neg, mul_add, mul_div_cancel₀ _ hKV_pos.ne']
      rwa [hid]
    have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hWc hWd hWle ⟨hs.1, le_rfl⟩
    rw [sub_zero, neg_mul, neg_neg] at hgr
    have hW0 : W 0 = (1 / 2) * V₀ ^ 2 + C_V / K_V := by simp [W, Q, hV0]
    have hexp_mono : Real.exp (K_V * s) ≤ Real.exp (K_V * T_N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsTN hKV_pos.le)
    have hWu_le : W s ≤ Q_TN := by
      rw [hW0] at hgr; exact hgr.trans (mul_le_mul_of_nonneg_left hexp_mono (by positivity))
    have hCV_div : 0 ≤ C_V / K_V := div_nonneg hCV_nn hKV_pos.le
    dsimp [W] at hWu_le; linarith
  have hQ_bound : Q t ≤ max Q_TN (2 * (C₀ / p.gL) ^ 2) := by
    by_cases ht_le : t ≤ T_N
    · exact (hQ_before t ⟨ht.1, le_min ht.2 ht_le⟩).trans (le_max_left _ _)
    · have ht_gt : T_N < t := not_le.mp ht_le
      have hQTN_at : Q T_N ≤ Q_TN := hQ_before T_N ⟨hTN_nn, le_min (ht_gt.le.trans ht.2) le_rfl⟩
      let μ : ℝ := p.gL / (2 * p.cap)
      let c_d : ℝ := C₀ ^ 2 / (p.cap * p.gL)
      have hμ_pos : 0 < μ := div_pos hgL_pos (by positivity)
      have hcd_div : c_d / μ = 2 * (C₀ / p.gL) ^ 2 := by
        dsimp [c_d, μ]; field_simp [hcap_pos.ne', hgL_pos.ne']
      have hsub_cc : Icc T_N t ⊆ Icc 0 T := fun _ hs ↦ ⟨hTN_nn.trans hs.1, hs.2.trans ht.2⟩
      let Z : ℝ → ℝ := fun u ↦ Q u - c_d / μ
      have hZc : ContinuousOn Z (Icc T_N t) := (hQc.mono hsub_cc).sub continuousOn_const
      have hZd : ∀ s ∈ Ico T_N t, HasDerivWithinAt Z (V s * p.voltageRate (V s) (N s)) (Ici s) s :=
        fun s hs ↦ (hQd s ⟨hTN_nn.trans hs.1, hs.2.trans_le ht.2⟩).sub_const _
      have hZle : ∀ s ∈ Ico T_N t, V s * p.voltageRate (V s) (N s) ≤ -μ * Z s := fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hTN_nn.trans hs.1, hs.2.le.trans ht.2⟩
        have hN_low : -(p.gL / (2 * (p.gK + 1))) ≤ N s := by
          linarith [hN_neg s hsT, exp_neg_lam_le_of_T_N hp hs.1]
        have hdiss := p.mul_voltageRate_le_of_ge_neg hp (V := V s) hN_low (hN_trap s hsT)
        have hid : -μ * Z s = -μ * Q s + c_d := by
          dsimp only [Z]; field_simp [hμ_pos.ne']; ring
        rwa [hid]
      have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hZc hZd hZle ⟨ht_gt.le, le_rfl⟩
      let θ : ℝ := Real.exp (-(μ * (t - T_N)))
      have hθ_pos : 0 ≤ θ := (Real.exp_pos _).le
      have hθ_le : θ ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ_pos.le (sub_nonneg.mpr ht_gt.le)))
      have hQt_conv : Q t ≤ Q T_N * θ + (c_d / μ) * (1 - θ) := by dsimp [Z, θ] at hgr ⊢; linarith
      have h1 : Q T_N * θ ≤ max Q_TN (c_d / μ) * θ :=
        mul_le_mul_of_nonneg_right (hQTN_at.trans (le_max_left _ _)) hθ_pos
      have h2 : (c_d / μ) * (1 - θ) ≤ max Q_TN (c_d / μ) * (1 - θ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      calc Q t ≤ max Q_TN (c_d / μ) * θ + max Q_TN (c_d / μ) * (1 - θ) :=
            hQt_conv.trans (add_le_add h1 h2)
        _ = max Q_TN (2 * (C₀ / p.gL) ^ 2) := by rw [← hcd_div]; ring
  refine ⟨?_, hN_trap t ht⟩
  rw [singleVoltageBound_def]; exact abs_le_of_half_sq_le hQ_bound

/-- When the initial gating coordinate is nonnegative (`0 ≤ N 0`), the membrane potential along any
global single-neuron trajectory stays uniformly bounded by
`max |V 0| (p.voltageForcingBound (max (N 0) 1) / p.gL)`. -/
theorem singleNeuronSol_voltage_le_of_gate_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} (hsol : p.IsSingleNeuronSolOn (Ici 0) V N) (hN0 : 0 ≤ N 0)
    {t : ℝ} (ht : 0 ≤ t) :
    |V t| ≤ max |V 0| (p.voltageForcingBound (max (N 0) 1) / p.gL) := by
  have hs := isSingleNeuronSolOn_iff.mp hsol
  let M_N : ℝ := max (N 0) 1
  let μ : ℝ := p.gL / p.cap
  let c : ℝ := p.voltageForcingBound M_N ^ 2 / (2 * p.cap * p.gL)
  have hμ_pos : 0 < μ := div_pos hp.gL_pos hp.cap_pos
  have hc_div : c / μ = (1 / 2) * (p.voltageForcingBound M_N / p.gL) ^ 2 := by
    dsimp [c, μ]; field_simp [hp.cap_ne_zero, hp.gL_pos.ne']
  let Q : ℝ → ℝ := fun u ↦ (1 / 2) * V u ^ 2
  have hVc : ContinuousOn V (Ici 0) := fun u hu ↦ (hs u hu).1.continuousWithinAt
  have hQc : ContinuousOn Q (Ici 0) := continuousOn_const.mul (hVc.pow 2)
  have hQd : ∀ s ∈ Ici 0, HasDerivWithinAt Q (V s * p.voltageRate (V s) (N s)) (Ici s) s :=
    fun s hs0 ↦ half_sq_deriv_Ici ((hs s hs0).1.mono (Ici_subset_Ici.mpr hs0))
  have hQle : ∀ s ∈ Ici 0, V s * p.voltageRate (V s) (N s) ≤ -μ * Q s + c := fun s hs0 ↦ by
    have hgate := (hsol.gate_exp_bounds hp hs0).2.2.1
    rw [min_eq_right hN0] at hgate; exact p.mul_voltageRate_le_of_nonneg hp hgate.1 hgate.2
  have haff := le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ_pos hQc hQd hQle ht
  let R : ℝ := max ((1 / 2) * V 0 ^ 2) ((1 / 2) * (p.voltageForcingBound M_N / p.gL) ^ 2)
  let θ : ℝ := Real.exp (-μ * t)
  have hθ_nn : 0 ≤ θ := (Real.exp_pos _).le
  have hθ_le : θ ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_pos.le) ht)
  have hQt_le : Q t ≤ R := by
    rw [hc_div] at haff
    have h1 := mul_le_mul_of_nonneg_right (le_max_left ((1 / 2) * V 0 ^ 2)
      ((1 / 2) * (p.voltageForcingBound M_N / p.gL) ^ 2)) hθ_nn
    have h2 := mul_le_mul_of_nonneg_right (le_max_right ((1 / 2) * V 0 ^ 2)
      ((1 / 2) * (p.voltageForcingBound M_N / p.gL) ^ 2)) (by linarith : 0 ≤ 1 - θ)
    calc Q t ≤ R * θ + R * (1 - θ) := haff.trans (add_le_add h1 h2)
      _ = R := by ring
  have h2R : 2 * R = max (V 0 ^ 2) ((p.voltageForcingBound M_N / p.gL) ^ 2) := by
    dsimp [R]; rw [mul_max_of_nonneg _ _ two_pos.le]; ring_nf
  have hv_sq : V t ^ 2 ≤ max (V 0 ^ 2) ((p.voltageForcingBound M_N / p.gL) ^ 2) := by
    dsimp [Q] at hQt_le; linarith
  have hC_nn : 0 ≤ p.voltageForcingBound M_N / p.gL :=
    div_nonneg (p.voltageForcingBound_nonneg hp (by dsimp [M_N]; positivity)) hp.gL_pos.le
  have hmax_sq : max (V 0 ^ 2) ((p.voltageForcingBound M_N / p.gL) ^ 2) =
      (max |V 0| (p.voltageForcingBound M_N / p.gL)) ^ 2 := by
    rcases le_total |V 0| (p.voltageForcingBound M_N / p.gL) with h | h
    · rw [max_eq_right ((sq_abs (V 0)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)),
        max_eq_right h]
    · rw [max_eq_left ((sq_abs (V 0)) ▸ pow_le_pow_left₀ hC_nn h 2), max_eq_left h, sq_abs]
  rw [hmax_sq] at hv_sq
  have habs := Real.sqrt_le_sqrt hv_sq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_max_of_le_left (abs_nonneg _))] at habs

/-- Uniform global voltage and gating bound along any global single-neuron Morris–Lecar solution on
`[0, ∞)`. -/
theorem singleNeuronSol_voltage_le {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} (hsol : p.IsSingleNeuronSolOn (Ici 0) V N) {t : ℝ} (ht : 0 ≤ t) :
    |V t| ≤ p.singleVoltageBound (V 0) (N 0) ∧ |N t| ≤ max |N 0| 1 := by
  have hg := (p.isSingleNeuronSolOn_Ici_iff_isGlobalForwardODESol V N).mp hsol
  exact local_singleNeuron_compact_trap hp (hg.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- **Global forward existence, uniqueness, and uniform compact trapping for a single Morris–Lecar
neuron**: for any biophysically admissible parameter set `p.IsPhysical` and any initial state
`(V₀, N₀) : ℝ × ℝ`, there exists a global forward solution `(V, N)` on `[0, ∞)` with `V 0 = V₀`
and `N 0 = N₀`, unique on `[0, ∞)`, satisfying `|V t| ≤ p.singleVoltageBound V₀ N₀` and
`|N t| ≤ max |N₀| 1` for all `t ≥ 0`. -/
theorem existsUnique_singleNeuron_globalForwardODESol {p : MorrisLecarParams}
    (hp : p.IsPhysical) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol p.singleField univ x₀ x ∧
      (∀ t ∈ Ici 0, |(x t).1| ≤ p.singleVoltageBound x₀.1 x₀.2 ∧
        |(x t).2| ≤ max |x₀.2| 1) ∧
      ∀ y : ℝ → ℝ × ℝ, IsGlobalForwardODESol p.singleField univ x₀ y → EqOn y x (Ici 0) := by
  let R_V : ℝ := p.singleVoltageBound x₀.1 x₀.2
  let M_N : ℝ := max |x₀.2| 1
  let K : Set (ℝ × ℝ) := Icc (-R_V) R_V ×ˢ Icc (-M_N) M_N
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hx₀_K : x₀ ∈ K := by
    have h0 := local_singleNeuron_compact_trap hp
      (IsLocalForwardODESol.of_zero (v := p.singleField) (x := fun _ ↦ x₀) rfl trivial)
      ⟨le_rfl, le_rfl⟩
    exact ⟨abs_le.mp h0.1, abs_le.mp h0.2⟩
  obtain ⟨x, hx, hxK, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (p.locallyLipschitzOn_singleField univ) hK_comp (subset_univ K) hx₀_K
    (fun T _ x hloc t ht ↦ by
      have hb := local_singleNeuron_compact_trap hp hloc ht
      exact ⟨abs_le.mp hb.1, abs_le.mp hb.2⟩)
  exact ⟨x, hx, fun t ht ↦ ⟨abs_le.mpr (hxK t ht).1, abs_le.mpr (hxK t ht).2⟩, huniq⟩

/-- Componentwise global forward existence, uniqueness, and uniform bounds for a single
Morris–Lecar neuron starting at `(V₀, N₀)`. -/
theorem existsUnique_singleNeuronSol {p : MorrisLecarParams} (hp : p.IsPhysical)
    (V₀ N₀ : ℝ) :
    ∃ V N : ℝ → ℝ,
      V 0 = V₀ ∧ N 0 = N₀ ∧
      p.IsSingleNeuronSolOn (Ici 0) V N ∧
      (∀ t ≥ 0, |V t| ≤ p.singleVoltageBound V₀ N₀ ∧ |N t| ≤ max |N₀| 1) ∧
      ∀ V' N' : ℝ → ℝ, V' 0 = V₀ → N' 0 = N₀ → p.IsSingleNeuronSolOn (Ici 0) V' N' →
        EqOn V' V (Ici 0) ∧ EqOn N' N (Ici 0) := by
  obtain ⟨x, hx, hbd, huniq⟩ := p.existsUnique_singleNeuron_globalForwardODESol hp (V₀, N₀)
  obtain ⟨hx0, hsol⟩ := (p.isGlobalForwardODESol_singleField_iff (V₀, N₀) x).mp hx
  refine ⟨fun t ↦ (x t).1, fun t ↦ (x t).2, congrArg Prod.fst hx0, congrArg Prod.snd hx0,
    hsol, fun t ht ↦ hbd t ht, fun V' N' hV'0 hN'0 hsol' ↦ ?_⟩
  have hy : IsGlobalForwardODESol p.singleField univ (V₀, N₀) (fun t ↦ (V' t, N' t)) := by
    rw [p.isGlobalForwardODESol_singleField_iff]
    exact ⟨Prod.ext hV'0 hN'0, hsol'⟩
  have heq := huniq _ hy
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

private lemma gate_absorbing_of_exp_bounds {p : MorrisLecarParams} (hp : p.IsPhysical)
    {N : ℝ → ℝ}
    (hbd : ∀ t ≥ 0, N t - 1 ≤ max (N 0 - 1) 0 * Real.exp (-p.lam * t) ∧
      -N t ≤ max (-N 0) 0 * Real.exp (-p.lam * t)) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, -(p.gL / (2 * (p.gK + 1))) ≤ N t ∧ |N t| ≤ 3 / 2 := by
  let δ_N : ℝ := min (1 / 2) (p.gL / (2 * (p.gK + 1)))
  have hgK1 : 0 < p.gK + 1 := by linarith [hp.gK_nonneg]
  have hδ_pos : 0 < δ_N := lt_min (by norm_num) (div_pos hp.gL_pos (by positivity))
  let M₀ : ℝ := max (max (N 0 - 1) 0) (max (-N 0) 0)
  have hM₀_nn : 0 ≤ M₀ := le_max_of_le_left (le_max_right _ _)
  let T₁ : ℝ := M₀ / (p.lam * δ_N)
  have hT₁_nn : 0 ≤ T₁ := div_nonneg hM₀_nn (mul_pos hp.lam_pos hδ_pos).le
  refine ⟨T₁, hT₁_nn, fun t ht ↦ ?_⟩
  obtain ⟨hup, hlo⟩ := hbd t (hT₁_nn.trans ht)
  have hexp_M₀ : M₀ * Real.exp (-p.lam * t) ≤ δ_N :=
    mul_exp_neg_le_of_div_le hM₀_nn hp.lam_pos hδ_pos ht
  have hup' : N t - 1 ≤ δ_N :=
    hup.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans hexp_M₀)
  have hlo' : -N t ≤ δ_N :=
    hlo.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans hexp_M₀)
  have hδ_half : δ_N ≤ 1 / 2 := min_le_left _ _
  have hδ_gL : δ_N ≤ p.gL / (2 * (p.gK + 1)) := min_le_right _ _
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Ultimate boundedness (absorbing set) for single Morris–Lecar neurons**: along every global
forward solution `(V, N)` on `[0, ∞)`, there exists a finite entry horizon `T ≥ 0` such that
`|V t| ≤ p.absorbingVoltageBound` and `|N t| ≤ 3 / 2` for all `t ≥ T`, where
`p.absorbingVoltageBound` depends solely on the parameter vector `p`. -/
theorem singleNeuronSol_absorbing {p : MorrisLecarParams} (hp : p.IsPhysical)
    {V N : ℝ → ℝ} (hsol : p.IsSingleNeuronSolOn (Ici 0) V N) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, |V t| ≤ p.absorbingVoltageBound ∧ |N t| ≤ 3 / 2 := by
  have hs := isSingleNeuronSolOn_iff.mp hsol
  obtain ⟨T₁, hT₁_nn, hN_T₁⟩ := gate_absorbing_of_exp_bounds hp
    fun t ht ↦ ⟨(hsol.gate_exp_bounds hp ht).1, (hsol.gate_exp_bounds hp ht).2.1⟩
  let Q : ℝ → ℝ := fun u ↦ (1 / 2) * V u ^ 2
  let μ : ℝ := p.gL / (2 * p.cap)
  let c : ℝ := p.voltageForcingBound (3 / 2) ^ 2 / (p.cap * p.gL)
  have hμ_pos : 0 < μ := div_pos hp.gL_pos (by linarith [hp.cap_pos])
  have hc_div : c / μ = 2 * (p.voltageForcingBound (3 / 2) / p.gL) ^ 2 := by
    dsimp [c, μ]; field_simp [hp.cap_ne_zero, hp.gL_pos.ne']
  have hVc : ContinuousOn V (Ici 0) := fun u hu ↦ (hs u hu).1.continuousWithinAt
  have hQc : ContinuousOn Q (Ici T₁) :=
    continuousOn_const.mul ((hVc.mono (Ici_subset_Ici.mpr hT₁_nn)).pow 2)
  have hQd : ∀ s ∈ Ici T₁, HasDerivWithinAt Q (V s * p.voltageRate (V s) (N s)) (Ici s) s :=
    fun s (hsT₁ : T₁ ≤ s) ↦ half_sq_deriv_Ici
      ((hs s (hT₁_nn.trans hsT₁)).1.mono (Ici_subset_Ici.mpr (hT₁_nn.trans hsT₁)))
  have hQle : ∀ s ∈ Ici T₁, V s * p.voltageRate (V s) (N s) ≤ -μ * Q s + c := fun s hsT₁ ↦
    p.mul_voltageRate_le_of_ge_neg hp (hN_T₁ s hsT₁).1 (hN_T₁ s hsT₁).2
  let T₂ : ℝ := T₁ + Q T₁ / μ
  have hQT₁_nn : 0 ≤ Q T₁ := by dsimp [Q]; positivity
  have hT₂_ge : T₁ ≤ T₂ := le_add_of_nonneg_right (div_nonneg hQT₁_nn hμ_pos.le)
  refine ⟨T₂, hT₁_nn.trans hT₂_ge, fun t ht ↦ ?_⟩
  have htT₁ : T₁ ≤ t := hT₂_ge.trans ht
  have haff := le_affine_exp_of_hasDerivWithinAt_le hμ_pos hQc hQd hQle htT₁
  have hdecay : Q T₁ * Real.exp (-μ * (t - T₁)) ≤ 1 :=
    mul_exp_neg_le_of_div_le hQT₁_nn hμ_pos zero_lt_one
      (by rw [mul_one]; dsimp [T₂] at ht; linarith)
  have hc_div_nn : 0 ≤ c / μ := by rw [hc_div]; positivity
  have h1_sub_le : (c / μ) * (1 - Real.exp (-μ * (t - T₁))) ≤ c / μ := by
    nlinarith [Real.exp_pos (-μ * (t - T₁))]
  have hQt_le : Q t ≤ 1 + 2 * (p.voltageForcingBound (3 / 2) / p.gL) ^ 2 := by
    have hQt_cm : Q t ≤ 1 + c / μ := by linarith
    rwa [hc_div] at hQt_cm
  have hv_sq : V t ^ 2 ≤ p.absorbingVoltageBound ^ 2 := by
    have hVt2 : V t ^ 2 ≤ 2 + 4 * (p.voltageForcingBound (3 / 2) / p.gL) ^ 2 := by
      dsimp [Q] at hQt_le; linarith
    rw [absorbingVoltageBound_def, mul_div_assoc]
    have hF_nn : 0 ≤ p.voltageForcingBound (3 / 2) / p.gL :=
      div_nonneg (p.voltageForcingBound_nonneg hp (by norm_num)) hp.gL_pos.le
    nlinarith
  have habs := Real.sqrt_le_sqrt hv_sq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (p.absorbingVoltageBound_pos hp).le] at habs
  exact ⟨habs, (hN_T₁ t htT₁).2⟩

end SingleNeuronWellPosedness

/-! ## 4. Closed-Loop 5D Adaptive System Global Well-Posedness and Boundedness -/

section AdaptiveWellPosedness

/-- For nonnegative adaptation gain `0 ≤ γ`, the coupling strength `σ` along any closed-loop
adaptive synchronization trajectory on `[0, ∞)` is monotonically nondecreasing. -/
theorem IsAdaptiveSyncSolOn.monotoneOn_sigma {p : MorrisLecarParams} {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ) :
    MonotoneOn σ (Ici 0) := by
  have hσc : ContinuousOn (fun t ↦ -σ t) (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivWithinAt_sigma ht).neg.continuousWithinAt
  intro a ha b _ hab
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun t ↦ -σ t)
    (V' := fun t ↦ -(2 * γ * (V₁ t - V₂ t) ^ 2)) (a := a) (lam := 0)
    (hσc.mono (Ici_subset_Ici.mpr ha))
    (fun s hs ↦ ((hsol.hasDerivWithinAt_sigma (ha.trans hs)).neg).mono
      (Ici_subset_Ici.mpr (ha.trans hs)))
    (fun s _ ↦ by simp only [neg_zero, zero_mul, Left.neg_nonpos_iff]; positivity) hab
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
  linarith

private lemma local_adaptiveField_energy_bound {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} (hγ : 0 < γ) {z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ} {T : ℝ}
    {z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    (hz : IsLocalForwardODESol (p.adaptiveField γ) univ z₀ T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let M_N := max (max |z₀.1.2| |z₀.2.1.2|) 1
    let K_V := (2 * p.gK * M_N + 1) / p.cap
    let C_V := p.voltageForcingBound M_N ^ 2 / (2 * p.cap)
    let W₀ := (1 / 2) * (z₀.1.1 ^ 2 + z₀.2.1.1 ^ 2) + (1 / (4 * γ)) * z₀.2.2 ^ 2
    |(z t).1.2| ≤ M_N ∧ |(z t).2.1.2| ≤ M_N ∧
      (1 / 2) * ((z t).1.1 ^ 2 + (z t).2.1.1 ^ 2) + (1 / (4 * γ)) * (z t).2.2 ^ 2 ≤
        (W₀ + 2 * C_V / K_V) * Real.exp (K_V * T) := by
  intro M_N K_V C_V W₀
  let V₁ : ℝ → ℝ := fun s ↦ (z s).1.1; let N₁ : ℝ → ℝ := fun s ↦ (z s).1.2
  let V₂ : ℝ → ℝ := fun s ↦ (z s).2.1.1; let N₂ : ℝ → ℝ := fun s ↦ (z s).2.1.2
  let σ : ℝ → ℝ := fun s ↦ (z s).2.2
  have hz0 : z 0 = z₀ := hz.apply_zero
  have hzc : ContinuousOn z (Icc 0 T) := hz.continuousOn
  have hV₁c : ContinuousOn V₁ (Icc 0 T) :=
    (continuous_fst.comp continuous_fst).comp_continuousOn hzc
  have hN₁c : ContinuousOn N₁ (Icc 0 T) :=
    (continuous_snd.comp continuous_fst).comp_continuousOn hzc
  have hV₂c : ContinuousOn V₂ (Icc 0 T) :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd)).comp_continuousOn hzc
  have hN₂c : ContinuousOn N₂ (Icc 0 T) :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).comp_continuousOn hzc
  have hσc : ContinuousOn σ (Icc 0 T) := (continuous_snd.comp continuous_snd).comp_continuousOn hzc
  have hN₁d : ∀ s ∈ Ico 0 T, HasDerivWithinAt N₁ (p.gateRate (V₁ s) (N₁ s)) (Ici s) s :=
    fun s hs ↦ (hz.hasDerivWithinAt_Ici hs).fst.snd
  have hN₂d : ∀ s ∈ Ico 0 T, HasDerivWithinAt N₂ (p.gateRate (V₂ s) (N₂ s)) (Ici s) s :=
    fun s hs ↦ (hz.hasDerivWithinAt_Ici hs).snd.fst.snd
  have hN₁_bd : ∀ s ∈ Icc 0 T, |N₁ s| ≤ M_N := fun s hs ↦ by
    have h1 := (p.gate_mem_Icc_of_hasDerivWithinAt_Icc hp hN₁c hN₁d hs).2
    dsimp only [N₁] at h1; rw [congrArg (fun w ↦ w.1.2) hz0] at h1
    exact h1.trans (max_le_max (le_max_left _ _) le_rfl)
  have hN₂_bd : ∀ s ∈ Icc 0 T, |N₂ s| ≤ M_N := fun s hs ↦ by
    have h2 := (p.gate_mem_Icc_of_hasDerivWithinAt_Icc hp hN₂c hN₂d hs).2
    dsimp only [N₂] at h2; rw [congrArg (fun w ↦ w.2.1.2) hz0] at h2
    exact h2.trans (max_le_max (le_max_right _ _) le_rfl)
  have hM_pos : 0 < M_N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcap_pos : 0 < p.cap := hp.cap_pos; have hgK_nn : 0 ≤ p.gK := hp.gK_nonneg
  have hKV_pos : 0 < K_V := div_pos (by positivity) hcap_pos
  have hCV_nn : 0 ≤ C_V := div_nonneg (sq_nonneg _) (by positivity)
  let W : ℝ → ℝ :=
    fun s ↦ (1 / 2) * (V₁ s ^ 2 + V₂ s ^ 2) + (1 / (4 * γ)) * σ s ^ 2 + 2 * C_V / K_V
  have hWc : ContinuousOn W (Icc 0 t) :=
    (((continuousOn_const.mul ((hV₁c.pow 2).add (hV₂c.pow 2))).add
      (continuousOn_const.mul (hσc.pow 2))).add continuousOn_const).mono (Icc_subset_Icc_right ht.2)
  have hWd : ∀ s ∈ Ico 0 t, HasDerivWithinAt W
      (V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s))
      (Ici s) s := fun s hs ↦ by
    have hd := hz.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdV₁ : HasDerivWithinAt V₁ (p.voltageRate (V₁ s) (N₁ s) + σ s * (V₂ s - V₁ s)) (Ici s) s :=
      hd.fst.fst
    have hdV₂ : HasDerivWithinAt V₂ (p.voltageRate (V₂ s) (N₂ s) + σ s * (V₁ s - V₂ s)) (Ici s) s :=
      hd.snd.fst.fst
    have hdσ_raw : HasDerivWithinAt σ (morrisLecarSigmaRate γ (V₁ s - V₂ s)) (Ici s) s := hd.snd.snd
    have hdσ : HasDerivWithinAt σ (2 * γ * (V₁ s - V₂ s) ^ 2) (Ici s) s :=
      hdσ_raw.congr_deriv (morrisLecarSigmaRate_def γ (V₁ s - V₂ s))
    have hqσ : HasDerivWithinAt (fun u ↦ (1 / (4 * γ)) * σ u ^ 2)
        (σ s * (V₁ s - V₂ s) ^ 2) (Ici s) s :=
      (((hdσ.pow 2).const_mul (1 / (4 * γ))).congr_deriv (by field_simp [hγ.ne']; ring))
    have hsum : W = fun u ↦
        ((1 / 2) * V₁ u ^ 2 + (1 / 2) * V₂ u ^ 2) + (1 / (4 * γ)) * σ u ^ 2 + 2 * C_V / K_V := by
      ext u; dsimp [W]; ring
    rw [hsum]
    exact ((((half_sq_deriv_Ici hdV₁).add (half_sq_deriv_Ici hdV₂)).add hqσ).add_const
      _).congr_deriv (by ring)
  have hWle : ∀ s ∈ Ico 0 t,
      V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) ≤
        -(-K_V) * W s := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hl₁ := p.mul_voltageRate_le_linear hp (V := V₁ s) (hN₁_bd s hsT)
    have hl₂ := p.mul_voltageRate_le_linear hp (V := V₂ s) (hN₂_bd s hsT)
    have hσ_nn : 0 ≤ K_V * ((1 / (4 * γ)) * σ s ^ 2) := by positivity
    have hid : -(-K_V) * W s = K_V * ((1 / 2) * V₁ s ^ 2) + K_V * ((1 / 2) * V₂ s ^ 2) +
        K_V * ((1 / (4 * γ)) * σ s ^ 2) + 2 * C_V := by
      dsimp only [W]; rw [neg_neg, mul_add, mul_add, mul_div_cancel₀ _ hKV_pos.ne']; ring
    rw [hid]; linarith
  have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hWc hWd hWle ⟨ht.1, le_rfl⟩
  rw [sub_zero, neg_mul, neg_neg] at hgr
  have hW0 : W 0 = W₀ + 2 * C_V / K_V := by dsimp only [W, W₀, V₁, V₂, σ]; rw [hz0]
  have hexp_mono : Real.exp (K_V * t) ≤ Real.exp (K_V * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKV_pos.le)
  have hCV_div_nn : 0 ≤ 2 * C_V / K_V := div_nonneg (by positivity) hKV_pos.le
  have hW0_nn : 0 ≤ W₀ + 2 * C_V / K_V := add_nonneg (by dsimp [W₀]; positivity) hCV_div_nn
  have hWt_le : W t ≤ (W₀ + 2 * C_V / K_V) * Real.exp (K_V * T) := by
    rw [hW0] at hgr; exact hgr.trans (mul_le_mul_of_nonneg_left hexp_mono hW0_nn)
  refine ⟨hN₁_bd t ht, hN₂_bd t ht, ?_⟩
  dsimp only [W, V₁, V₂, σ] at hWt_le; linarith

/-- **Global forward existence and uniqueness for the 5D closed-loop adaptive Morris–Lecar vector
field** on `(ℝ × ℝ) × (ℝ × ℝ) × ℝ` for every biophysically admissible parameter set `p.IsPhysical`,
every positive gain `0 < γ`, and every initial state `z₀` (including negative initial coupling
`σ₀ < 0` and gating states outside `[0, 1]`). -/
theorem existsUnique_adaptiveField_globalForwardODESol {p : MorrisLecarParams}
    (hp : p.IsPhysical) {γ : ℝ} (hγ : 0 < γ) (z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    ∃ z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ,
      IsGlobalForwardODESol (p.adaptiveField γ) univ z₀ z ∧
      ∀ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ,
        IsGlobalForwardODESol (p.adaptiveField γ) univ z₀ y → EqOn y z (Ici 0) := by
  rcases exists_globalForwardODESol_or_compact_exit isOpen_univ
      (p.locallyLipschitzOn_adaptiveField γ univ) (mem_univ z₀) with
    hglob | ⟨T_max, hT_pos, z, _, hz, _, hexit⟩
  · exact hglob
  · exfalso
    have hblow : Tendsto (fun t ↦ ‖z t‖) (𝓝[<] T_max) atTop :=
      tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    let M_N : ℝ := max (max |z₀.1.2| |z₀.2.1.2|) 1
    let K_V : ℝ := (2 * p.gK * M_N + 1) / p.cap
    let C_V : ℝ := p.voltageForcingBound M_N ^ 2 / (2 * p.cap)
    let W₀ : ℝ := (1 / 2) * (z₀.1.1 ^ 2 + z₀.2.1.1 ^ 2) + (1 / (4 * γ)) * z₀.2.2 ^ 2
    let E_max : ℝ := (W₀ + 2 * C_V / K_V) * Real.exp (K_V * T_max)
    let R_all : ℝ := Real.sqrt (2 * E_max) + Real.sqrt (4 * γ * E_max) + M_N
    have hKV_pos : 0 < K_V := by
      have : 0 < M_N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have : 0 ≤ p.gK := hp.gK_nonneg
      exact div_pos (by positivity) hp.cap_pos
    have hW0_nn : 0 ≤ W₀ + 2 * C_V / K_V := by
      have h1 : 0 ≤ W₀ := by dsimp [W₀]; positivity
      have h2 : 0 ≤ C_V := div_nonneg (sq_nonneg _) (by linarith [hp.cap_pos])
      exact add_nonneg h1 (div_nonneg (by positivity) hKV_pos.le)
    have hnorm_le : ∀ t ∈ Ico 0 T_max, ‖z t‖ ≤ R_all := fun t ht ↦ by
      obtain ⟨hN₁, hN₂, hE⟩ :=
        local_adaptiveField_energy_bound hp hγ (hz.restrict_Icc ht.1 ht.2) ⟨ht.1, le_rfl⟩
      have hexp : Real.exp (K_V * t) ≤ Real.exp (K_V * T_max) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hKV_pos.le)
      have hE_max : (1 / 2) * ((z t).1.1 ^ 2 + (z t).2.1.1 ^ 2) +
          (1 / (4 * γ)) * (z t).2.2 ^ 2 ≤ E_max :=
        hE.trans (mul_le_mul_of_nonneg_left hexp hW0_nn)
      have hσ_term_nn : 0 ≤ (1 / (4 * γ)) * (z t).2.2 ^ 2 := by positivity
      have hV₁ : |(z t).1.1| ≤ Real.sqrt (2 * E_max) :=
        abs_le_of_half_sq_le (by linarith [sq_nonneg (z t).2.1.1])
      have hV₂ : |(z t).2.1.1| ≤ Real.sqrt (2 * E_max) :=
        abs_le_of_half_sq_le (by linarith [sq_nonneg (z t).1.1])
      have hσ_sq : (z t).2.2 ^ 2 ≤ 4 * γ * E_max := by
        have h1 : (1 / (4 * γ)) * (z t).2.2 ^ 2 ≤ E_max := by
          linarith [sq_nonneg (z t).1.1, sq_nonneg (z t).2.1.1]
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * γ)
        have hEq : (4 * γ) * ((1 / (4 * γ)) * (z t).2.2 ^ 2) = (z t).2.2 ^ 2 := by
          field_simp [hγ.ne']
        linarith
      have hσ : |(z t).2.2| ≤ Real.sqrt (4 * γ * E_max) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hσ_sq
      have hn : ‖z t‖ = max (max |(z t).1.1| |(z t).1.2|)
          (max (max |(z t).2.1.1| |(z t).2.1.2|) |(z t).2.2|) := rfl
      rw [hn]
      have hMN_nn : 0 ≤ M_N := le_trans zero_le_one (le_max_right _ _)
      have hs1_nn : 0 ≤ Real.sqrt (2 * E_max) := Real.sqrt_nonneg _
      have hs2_nn : 0 ≤ Real.sqrt (4 * γ * E_max) := Real.sqrt_nonneg _
      refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_) <;> (dsimp [R_all]; linarith)
    have : (𝓝[<] T_max).NeBot := inferInstance
    obtain ⟨t, ht_ge, ht_ico⟩ := ((hblow.eventually_ge_atTop (R_all + 1)).and
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos) Ioo_subset_Ico_self)).exists
    linarith [hnorm_le t ht_ico]

/-- **Componentwise global forward existence, uniqueness, and gating trapping** for the 5D adaptive
coupled Morris–Lecar system (`IsAdaptiveSyncSolOn`). -/
theorem existsUnique_adaptiveSyncSol {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} (hγ : 0 < γ) (V₁₀ N₁₀ V₂₀ N₂₀ σ₀ : ℝ) :
    ∃ V₁ N₁ V₂ N₂ σ : ℝ → ℝ,
      V₁ 0 = V₁₀ ∧ N₁ 0 = N₁₀ ∧ V₂ 0 = V₂₀ ∧ N₂ 0 = N₂₀ ∧ σ 0 = σ₀ ∧
      p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ ∧
      (∀ t ≥ 0, |N₁ t| ≤ max |N₁₀| 1 ∧ |N₂ t| ≤ max |N₂₀| 1) ∧
      MonotoneOn σ (Ici 0) ∧
      ∀ V₁' N₁' V₂' N₂' σ' : ℝ → ℝ,
        V₁' 0 = V₁₀ → N₁' 0 = N₁₀ → V₂' 0 = V₂₀ → N₂' 0 = N₂₀ → σ' 0 = σ₀ →
        p.IsAdaptiveSyncSolOn γ (Ici 0) V₁' N₁' V₂' N₂' σ' →
        EqOn V₁' V₁ (Ici 0) ∧ EqOn N₁' N₁ (Ici 0) ∧
          EqOn V₂' V₂ (Ici 0) ∧ EqOn N₂' N₂ (Ici 0) ∧ EqOn σ' σ (Ici 0) := by
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ := ((V₁₀, N₁₀), (V₂₀, N₂₀), σ₀)
  obtain ⟨z, hz, huniq⟩ := p.existsUnique_adaptiveField_globalForwardODESol hp hγ z₀
  obtain ⟨hz0, hsol⟩ := (p.isGlobalForwardODESol_adaptiveField_iff γ z₀ z).mp hz
  have hV₁0 : (z 0).1.1 = V₁₀ := congrArg (fun w ↦ w.1.1) hz0
  have hN₁0 : (z 0).1.2 = N₁₀ := congrArg (fun w ↦ w.1.2) hz0
  have hV₂0 : (z 0).2.1.1 = V₂₀ := congrArg (fun w ↦ w.2.1.1) hz0
  have hN₂0 : (z 0).2.1.2 = N₂₀ := congrArg (fun w ↦ w.2.1.2) hz0
  have hσ0 : (z 0).2.2 = σ₀ := congrArg (fun w ↦ w.2.2) hz0
  refine ⟨fun t ↦ (z t).1.1, fun t ↦ (z t).1.2, fun t ↦ (z t).2.1.1, fun t ↦ (z t).2.1.2,
    fun t ↦ (z t).2.2, hV₁0, hN₁0, hV₂0, hN₂0, hσ0, hsol, fun t ht ↦ ?_,
    hsol.monotoneOn_sigma hγ.le, fun V₁' N₁' V₂' N₂' σ' h1 h2 h3 h4 h5 hsol' ↦ ?_⟩
  · have hb := hsol.gate_exp_bounds hp ht
    rw [hN₁0, hN₂0] at hb; exact ⟨hb.1.2.2.2, hb.2.2.2.2⟩
  · have hy : IsGlobalForwardODESol (p.adaptiveField γ) univ z₀
        (fun t ↦ ((V₁' t, N₁' t), (V₂' t, N₂' t), σ' t)) := by
      rw [p.isGlobalForwardODESol_adaptiveField_iff]
      exact ⟨Prod.ext (Prod.ext h1 h2) (Prod.ext (Prod.ext h3 h4) h5), hsol'⟩
    have heq := huniq _ hy
    exact ⟨fun t ht ↦ congrArg (fun w ↦ w.1.1) (heq ht),
      fun t ht ↦ congrArg (fun w ↦ w.1.2) (heq ht),
      fun t ht ↦ congrArg (fun w ↦ w.2.1.1) (heq ht),
      fun t ht ↦ congrArg (fun w ↦ w.2.1.2) (heq ht),
      fun t ht ↦ congrArg (fun w ↦ w.2.2) (heq ht)⟩

private lemma adaptiveSyncSol_neg_sigma_tail_bound {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ T₁ : ℝ} (hγ : 0 < γ) (hT₁_nn : 0 ≤ T₁) {Q V₁ N₁ V₂ N₂ σ : ℝ → ℝ}
    (hQ_def : Q = fun u ↦ (1 / 2) * (V₁ u ^ 2 + V₂ u ^ 2))
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ) (hσ_mono : MonotoneOn σ (Ici 0))
    (hN_T₁ : ∀ t ≥ T₁, -(p.gL / (2 * (p.gK + 1))) ≤ N₁ t ∧ |N₁ t| ≤ 3 / 2 ∧
      -(p.gL / (2 * (p.gK + 1))) ≤ N₂ t ∧ |N₂ t| ≤ 3 / 2)
    (hQc : ContinuousOn Q (Ici 0))
    (hQd : ∀ s ∈ Ici 0, HasDerivWithinAt Q
      (V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) -
        σ s * (V₁ s - V₂ s) ^ 2) (Ici s) s) (hneg : ∀ T₂ ≥ T₁, σ T₂ < 0) :
    ∃ B_tail ≥ (0 : ℝ), ∀ t ≥ T₁, Q t ≤ B_tail := by
  let μ : ℝ := p.gL / (2 * p.cap); let c : ℝ := p.voltageForcingBound (3 / 2) ^ 2 / (p.cap * p.gL)
  have hμ_pos : 0 < μ := div_pos hp.gL_pos (by linarith [hp.cap_pos])
  have hc_nn : 0 ≤ c := div_nonneg (sq_nonneg _) (mul_pos hp.cap_pos hp.gL_pos).le
  have hc_div_nn : 0 ≤ 2 * c / μ := div_nonneg (by positivity) hμ_pos.le
  have hsol_d := isAdaptiveSyncSolOn_iff.mp hsol
  have hσc : ContinuousOn σ (Ici 0) := fun u hu ↦ (hsol_d u hu).2.2.2.2.continuousWithinAt
  let M_σ : ℝ := -σ T₁
  have hMσ_pos : 0 < M_σ := neg_pos.mpr (hneg T₁ le_rfl)
  have hQT₁_nn : 0 ≤ Q T₁ := by rw [hQ_def]; positivity
  refine ⟨Q T₁ + 2 * c / μ + M_σ ^ 2 / (2 * γ), by positivity, fun t ht ↦ ?_⟩
  let E_t : ℝ := Real.exp (μ * (t - T₁))
  let Ψ : ℝ → ℝ := fun s ↦
    Real.exp (μ * (s - T₁)) * (Q s - 2 * c / μ) - E_t * (M_σ / (2 * γ)) * (σ s - σ T₁)
  have hsub_cc : Icc T₁ t ⊆ Ici 0 := fun _ hs ↦ hT₁_nn.trans hs.1
  have hΨc : ContinuousOn Ψ (Icc T₁ t) :=
    (((Continuous.continuousOn (by fun_prop)).mul ((hQc.mono hsub_cc).sub continuousOn_const)).sub
      (continuousOn_const.mul ((hσc.mono hsub_cc).sub continuousOn_const)))
  let Ψ' : ℝ → ℝ := fun s ↦
    Real.exp (μ * (s - T₁)) * (μ * (Q s - 2 * c / μ) +
      (V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) -
        σ s * (V₁ s - V₂ s) ^ 2)) - E_t * M_σ * (V₁ s - V₂ s) ^ 2
  have hΨd : ∀ s ∈ Ico T₁ t, HasDerivWithinAt Ψ (Ψ' s) (Ici s) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hT₁_nn.trans hs.1
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (μ * (u - T₁)))
        (μ * Real.exp (μ * (s - T₁))) s := by
      simpa only [mul_one, one_mul, mul_comm] using
        (((hasDerivAt_id' s).sub_const T₁).const_mul μ).exp
    have hprod := hexp_d.hasDerivWithinAt.mul ((hQd s hs0).sub_const (2 * c / μ))
    have hσ_sub := ((hsol_d s hs0).2.2.2.2.mono (Ici_subset_Ici.mpr hs0)).sub_const (σ T₁)
    refine (hprod.sub (hσ_sub.const_mul (E_t * (M_σ / (2 * γ))))).congr_deriv ?_
    dsimp only [Ψ']; field_simp [hγ.ne']
  have hΨle : ∀ s ∈ Ico T₁ t, Ψ' s ≤ -0 * Ψ s := fun s hs ↦ by
    simp only [neg_zero, zero_mul]
    have hl₁ := p.mul_voltageRate_le_of_ge_neg hp (V := V₁ s) (hN_T₁ s hs.1).1 (hN_T₁ s hs.1).2.1
    have hl₂ :=
      p.mul_voltageRate_le_of_ge_neg hp (V := V₂ s) (hN_T₁ s hs.1).2.2.1 (hN_T₁ s hs.1).2.2.2
    have hneg_σ : -σ s ≤ M_σ := by
      have := hσ_mono hT₁_nn (hT₁_nn.trans hs.1) hs.1; dsimp [M_σ]; linarith
    have hquad_σ : -σ s * (V₁ s - V₂ s) ^ 2 ≤ M_σ * (V₁ s - V₂ s) ^ 2 :=
      mul_le_mul_of_nonneg_right hneg_σ (sq_nonneg _)
    have hμ_cancel : μ * (Q s - 2 * c / μ) = μ * Q s - 2 * c := by field_simp [hμ_pos.ne']
    have hinner : μ * (Q s - 2 * c / μ) +
        (V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) -
          σ s * (V₁ s - V₂ s) ^ 2) ≤ M_σ * (V₁ s - V₂ s) ^ 2 := by
      rw [hμ_cancel, hQ_def]; linarith
    have hexp_le : Real.exp (μ * (s - T₁)) ≤ E_t :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.le T₁) hμ_pos.le)
    have hstep1 : Real.exp (μ * (s - T₁)) * (μ * (Q s - 2 * c / μ) +
        (V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) -
          σ s * (V₁ s - V₂ s) ^ 2)) ≤ E_t * M_σ * (V₁ s - V₂ s) ^ 2 :=
      (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans_eq (mul_assoc _ _ _).symm)
    dsimp only [Ψ']; linarith
  have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hΨc hΨd hΨle ⟨ht, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgr
  have hΨT₁ : Ψ T₁ = Q T₁ - 2 * c / μ := by simp [Ψ]
  have hΨt : Ψ t = E_t * (Q t - 2 * c / μ - (M_σ / (2 * γ)) * (σ t - σ T₁)) := by
    dsimp only [Ψ, E_t]; ring
  rw [hΨT₁, hΨt] at hgr
  have hEt_pos : 0 < E_t := Real.exp_pos _
  have hEt_ge1 : 1 ≤ E_t := Real.one_le_exp (mul_nonneg hμ_pos.le (sub_nonneg.mpr ht))
  have hdiv : Q t - 2 * c / μ - (M_σ / (2 * γ)) * (σ t - σ T₁) ≤ Q T₁ :=
    le_of_mul_le_mul_left (hgr.trans (by linarith [le_mul_of_one_le_left hQT₁_nn hEt_ge1])) hEt_pos
  have hσ_diff : σ t - σ T₁ ≤ M_σ := by have := hneg t ht; dsimp [M_σ]; linarith
  have hσ_term : (M_σ / (2 * γ)) * (σ t - σ T₁) ≤ M_σ ^ 2 / (2 * γ) :=
    (mul_le_mul_of_nonneg_left hσ_diff (by positivity)).trans_eq (by ring)
  linarith

/-- **Global uniform boundedness of all four neural coordinates `V₁, V₂, N₁, N₂` along any 5D
adaptive closed-loop trajectory on `[0, ∞)`** (including negative initial coupling `σ 0 < 0` and
gating initial states outside `[0, 1]`). -/
theorem adaptiveSyncSol_bounded {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} (hγ : 0 < γ) {V₁ N₁ V₂ N₂ σ : ℝ → ℝ}
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ) :
    ∃ M₁ M₂ M₃ M₄ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ 0 < M₄ ∧
      ∀ t ≥ 0, |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄ := by
  have hsol_d := isAdaptiveSyncSolOn_iff.mp hsol
  have hσ_mono : MonotoneOn σ (Ici 0) := hsol.monotoneOn_sigma hγ.le
  obtain ⟨T₁₁, hT₁₁_nn, hN₁_T⟩ := gate_absorbing_of_exp_bounds hp
    fun t ht ↦ ⟨(hsol.gate_exp_bounds hp ht).1.1, (hsol.gate_exp_bounds hp ht).1.2.1⟩
  obtain ⟨T₁₂, hT₁₂_nn, hN₂_T⟩ := gate_absorbing_of_exp_bounds hp
    fun t ht ↦ ⟨(hsol.gate_exp_bounds hp ht).2.1, (hsol.gate_exp_bounds hp ht).2.2.1⟩
  let T₁ : ℝ := max T₁₁ T₁₂
  have hT₁_nn : 0 ≤ T₁ := le_max_of_le_left hT₁₁_nn
  have hN_T₁ : ∀ t ≥ T₁, -(p.gL / (2 * (p.gK + 1))) ≤ N₁ t ∧ |N₁ t| ≤ 3 / 2 ∧
      -(p.gL / (2 * (p.gK + 1))) ≤ N₂ t ∧ |N₂ t| ≤ 3 / 2 := fun t ht ↦
    ⟨(hN₁_T t ((le_max_left _ _).trans ht)).1, (hN₁_T t ((le_max_left _ _).trans ht)).2,
      (hN₂_T t ((le_max_right _ _).trans ht)).1, (hN₂_T t ((le_max_right _ _).trans ht)).2⟩
  let Q : ℝ → ℝ := fun u ↦ (1 / 2) * (V₁ u ^ 2 + V₂ u ^ 2)
  let μ : ℝ := p.gL / (2 * p.cap)
  let c : ℝ := p.voltageForcingBound (3 / 2) ^ 2 / (p.cap * p.gL)
  have hμ_pos : 0 < μ := div_pos hp.gL_pos (by linarith [hp.cap_pos])
  have hc_nn : 0 ≤ c := div_nonneg (sq_nonneg _) (mul_pos hp.cap_pos hp.gL_pos).le
  have hV₁c : ContinuousOn V₁ (Ici 0) := fun u hu ↦ (hsol_d u hu).1.continuousWithinAt
  have hV₂c : ContinuousOn V₂ (Ici 0) := fun u hu ↦ (hsol_d u hu).2.2.1.continuousWithinAt
  have hQc : ContinuousOn Q (Ici 0) := continuousOn_const.mul ((hV₁c.pow 2).add (hV₂c.pow 2))
  have hQd : ∀ s ∈ Ici 0, HasDerivWithinAt Q
      (V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) -
        σ s * (V₁ s - V₂ s) ^ 2) (Ici s) s := fun s hs0 ↦ by
    have hd₁ := half_sq_deriv_Ici ((hsol_d s hs0).1.mono (Ici_subset_Ici.mpr hs0))
    have hd₂ := half_sq_deriv_Ici ((hsol_d s hs0).2.2.1.mono (Ici_subset_Ici.mpr hs0))
    have hsum : Q = fun u ↦ (1 / 2) * V₁ u ^ 2 + (1 / 2) * V₂ u ^ 2 := by ext u; dsimp [Q]; ring
    rw [hsum]; exact (hd₁.add hd₂).congr_deriv (by ring)
  have hQ_tail_bdd : ∃ B_tail ≥ (0 : ℝ), ∀ t ≥ T₁, Q t ≤ B_tail := by
    by_cases hcross : ∃ T₂ ≥ T₁, 0 ≤ σ T₂
    · obtain ⟨T₂, hT₂_ge, hσT₂⟩ := hcross
      have hT₂_nn : 0 ≤ T₂ := hT₁_nn.trans hT₂_ge
      obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hQc.mono (Icc_subset_Ici_self : Icc 0 T₂ ⊆ Ici 0))
      have hQle : ∀ s ∈ Ici T₂,
          V₁ s * p.voltageRate (V₁ s) (N₁ s) + V₂ s * p.voltageRate (V₂ s) (N₂ s) -
            σ s * (V₁ s - V₂ s) ^ 2 ≤ -μ * Q s + 2 * c := fun s (hsT₂ : T₂ ≤ s) ↦ by
        have hsT₁ : T₁ ≤ s := hT₂_ge.trans hsT₂
        have hl₁ :=
          p.mul_voltageRate_le_of_ge_neg hp (V := V₁ s) (hN_T₁ s hsT₁).1 (hN_T₁ s hsT₁).2.1
        have hl₂ :=
          p.mul_voltageRate_le_of_ge_neg hp (V := V₂ s) (hN_T₁ s hsT₁).2.2.1 (hN_T₁ s hsT₁).2.2.2
        have hσ_nn : 0 ≤ σ s * (V₁ s - V₂ s) ^ 2 :=
          mul_nonneg (hσT₂.trans (hσ_mono hT₂_nn (hT₂_nn.trans hsT₂) hsT₂)) (sq_nonneg _)
        dsimp only [Q]; linarith
      have hQT₂_nn : 0 ≤ Q T₂ := by dsimp [Q]; positivity
      have hc_div_nn : 0 ≤ 2 * c / μ := div_nonneg (by positivity) hμ_pos.le
      refine ⟨max B₀ 0 + Q T₂ + 2 * c / μ, by positivity, fun t ht ↦ ?_⟩
      by_cases ht2 : t ≤ T₂
      · have hbt := hB₀ t ⟨hT₁_nn.trans ht, ht2⟩
        rw [Real.norm_eq_abs] at hbt
        linarith [(le_abs_self (Q t)).trans (hbt.trans (le_max_left B₀ 0))]
      · have ht_ge2 : T₂ ≤ t := (not_le.mp ht2).le
        have haff := le_affine_exp_of_hasDerivWithinAt_le hμ_pos
          (hQc.mono (Ici_subset_Ici.mpr hT₂_nn))
          (fun s (hsT₂ : T₂ ≤ s) ↦ hQd s (hT₂_nn.trans hsT₂)) hQle ht_ge2
        have hexp_le : Real.exp (-μ * (t - T₂)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_pos.le)
            (sub_nonneg.mpr ht_ge2))
        have h1 : Q T₂ * Real.exp (-μ * (t - T₂)) ≤ Q T₂ := by
          have := mul_le_mul_of_nonneg_left hexp_le hQT₂_nn; linarith
        have h2 : (2 * c / μ) * (1 - Real.exp (-μ * (t - T₂))) ≤ 2 * c / μ := by
          nlinarith [Real.exp_pos (-μ * (t - T₂))]
        linarith [le_max_right B₀ 0]
    · push Not at hcross
      exact adaptiveSyncSol_neg_sigma_tail_bound hp hγ hT₁_nn rfl hsol hσ_mono hN_T₁ hQc hQd hcross
  obtain ⟨B_tail, hB_tail_nn, hQ_tail⟩ := hQ_tail_bdd
  obtain ⟨B_init, hB_init⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQc.mono (Icc_subset_Ici_self : Icc 0 T₁ ⊆ Ici 0))
  let B_all : ℝ := max (max B_init 0) B_tail + 1
  have hB_all_pos : 0 < B_all := by
    have : 0 ≤ max (max B_init 0) B_tail := le_max_of_le_right hB_tail_nn
    dsimp [B_all]; positivity
  have hQ_all : ∀ t ≥ 0, Q t ≤ B_all := fun t ht ↦ by
    by_cases ht1 : t ≤ T₁
    · have hb := hB_init t ⟨ht, ht1⟩
      rw [Real.norm_eq_abs] at hb
      have h1 : Q t ≤ max B_init 0 := (le_abs_self _).trans (hb.trans (le_max_left _ _))
      linarith [le_max_left (max B_init 0) B_tail]
    · linarith [hQ_tail t (not_le.mp ht1).le, le_max_right (max B_init 0) B_tail]
  let M_V : ℝ := Real.sqrt (2 * B_all)
  have hMV_pos : 0 < M_V := Real.sqrt_pos.mpr (by positivity)
  refine ⟨M_V, M_V, max |N₁ 0| 1, max |N₂ 0| 1, hMV_pos, hMV_pos,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have hQt := hQ_all t ht
  have hgate := hsol.gate_exp_bounds hp ht
  exact ⟨abs_le_of_half_sq_le (by dsimp [Q] at hQt; linarith [sq_nonneg (V₂ t)]),
    abs_le_of_half_sq_le (by dsimp [Q] at hQt; linarith [sq_nonneg (V₁ t)]),
    hgate.1.2.2.2, hgate.2.2.2.2⟩

/-- **Eventual biological boundedness**: for any base time `t₀ ≥ 0` and any closed-loop 5D adaptive
trajectory on `[0, ∞)`, there exist `T ≥ 0` and positive constants `M₁, M₂, M₃, M₄ > 0` such that
`|V₁ t| ≤ M₁`, `|V₂ t| ≤ M₂`, `|N₁ t| ≤ M₃`, and `|N₂ t| ≤ M₄` for all `t ≥ t₀ + T`. -/
theorem adaptiveSyncSol_eventually_bounded {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} (hγ : 0 < γ) {V₁ N₁ V₂ N₂ σ : ℝ → ℝ}
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ T ≥ (0 : ℝ), ∃ M₁ M₂ M₃ M₄ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ 0 < M₄ ∧
      ∀ t ≥ t₀ + T, |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄ := by
  obtain ⟨M₁, M₂, M₃, M₄, h1, h2, h3, h4, hbd⟩ := p.adaptiveSyncSol_bounded hp hγ hsol
  exact ⟨0, le_rfl, M₁, M₂, M₃, M₄, h1, h2, h3, h4, fun t ht ↦ hbd t (by linarith)⟩

end AdaptiveWellPosedness

end MorrisLecarParams

/-! ## 5. Concrete Global Existence, Uniqueness, and Invariance on Benchmark Configurations -/

section Benchmarks

/-- **Single-neuron benchmark global well-posedness and open-slab invariance**: for
`benchmarkMorrisLecarParams` and initial state `init1SingleState = (-35, 0.9)`, there exists a
unique global forward solution `(V, N)` on `[0, ∞)` such that `N t ∈ Ioo 0 1` stays strictly inside
`(0, 1)` and `V t` stays uniformly bounded for all `t ≥ 0`. -/
theorem existsUnique_benchmark_singleNeuronSol :
    ∃ V N : ℝ → ℝ,
      (V 0, N 0) = init1SingleState ∧
      benchmarkMorrisLecarParams.IsSingleNeuronSolOn (Ici 0) V N ∧
      (∀ t ≥ 0, N t ∈ Ioo 0 1 ∧
        |V t| ≤ benchmarkMorrisLecarParams.singleVoltageBound
          init1SingleState.1 init1SingleState.2) ∧
      ∀ V' N' : ℝ → ℝ, (V' 0, N' 0) = init1SingleState →
        benchmarkMorrisLecarParams.IsSingleNeuronSolOn (Ici 0) V' N' →
        EqOn V' V (Ici 0) ∧ EqOn N' N (Ici 0) := by
  have hp := benchmarkMorrisLecarParams_isPhysical
  obtain ⟨V, N, hV0, hN0, hsol, hbd, huniq⟩ :=
    benchmarkMorrisLecarParams.existsUnique_singleNeuronSol hp
      init1SingleState.1 init1SingleState.2
  have hN0_Ioo : N 0 ∈ Ioo 0 1 := by rw [hN0, init1SingleState_def]; constructor <;> norm_num
  refine ⟨V, N, Prod.ext hV0 hN0, hsol,
    fun t ht ↦ ⟨hsol.gate_mem_Ioo_zero_one hp hN0_Ioo ht, (hbd t ht).1⟩,
    fun V' N' h0' hsol' ↦ huniq V' N' (congrArg Prod.fst h0') (congrArg Prod.snd h0') hsol'⟩

/-- **Coupled adaptive benchmark global well-posedness and boundedness**: for
`benchmarkMorrisLecarParams`, gain `init2Gamma = 0.5`, and initial state
`init2AdaptiveState = ((-35, 0.9), (10, 3), -1)` (where both `σ 0 = -1 < 0` and
`N₂ 0 = 3 ∉ [0, 1]`), there exists a unique global forward solution `(V₁, N₁, V₂, N₂, σ)` on
`[0, ∞)` such that `N₁ t ∈ Ioo 0 1`, `N₂ t ∈ Icc 0 3` decays exponentially toward `[0, 1]`, `σ` is
monotone nondecreasing on `[0, ∞)`, and all four neural coordinates `V₁, V₂, N₁, N₂` are globally
bounded on `[0, ∞)`. -/
theorem existsUnique_benchmark_adaptiveSyncSol :
    ∃ V₁ N₁ V₂ N₂ σ : ℝ → ℝ,
      ((V₁ 0, N₁ 0), (V₂ 0, N₂ 0), σ 0) = init2AdaptiveState ∧
      benchmarkMorrisLecarParams.IsAdaptiveSyncSolOn init2Gamma (Ici 0) V₁ N₁ V₂ N₂ σ ∧
      (∀ t ≥ 0, N₁ t ∈ Ioo 0 1 ∧ N₂ t ∈ Icc 0 3 ∧
        N₂ t - 1 ≤ 2 * Real.exp (-(1 / 10 : ℝ) * t)) ∧
      MonotoneOn σ (Ici 0) ∧
      (∃ M₁ M₂ M₃ M₄ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ 0 < M₄ ∧
        ∀ t ≥ 0, |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄) ∧
      ∀ V₁' N₁' V₂' N₂' σ' : ℝ → ℝ,
        ((V₁' 0, N₁' 0), (V₂' 0, N₂' 0), σ' 0) = init2AdaptiveState →
        benchmarkMorrisLecarParams.IsAdaptiveSyncSolOn init2Gamma (Ici 0) V₁' N₁' V₂' N₂' σ' →
        EqOn V₁' V₁ (Ici 0) ∧ EqOn N₁' N₁ (Ici 0) ∧
          EqOn V₂' V₂ (Ici 0) ∧ EqOn N₂' N₂ (Ici 0) ∧ EqOn σ' σ (Ici 0) := by
  have hp := benchmarkMorrisLecarParams_isPhysical
  have hγ := init2Gamma_pos
  obtain ⟨V₁, N₁, V₂, N₂, σ, hV₁0, hN₁0, hV₂0, hN₂0, hσ0, hsol, _, hmono, huniq⟩ :=
    benchmarkMorrisLecarParams.existsUnique_adaptiveSyncSol hp hγ
      init2AdaptiveState.1.1 init2AdaptiveState.1.2
      init2AdaptiveState.2.1.1 init2AdaptiveState.2.1.2 init2AdaptiveState.2.2
  have hinit : ((V₁ 0, N₁ 0), (V₂ 0, N₂ 0), σ 0) = init2AdaptiveState :=
    Prod.ext (Prod.ext hV₁0 hN₁0) (Prod.ext (Prod.ext hV₂0 hN₂0) hσ0)
  have hN₁_Ioo : ∀ t ≥ 0, N₁ t ∈ Ioo 0 1 := by
    have hs := MorrisLecarParams.isAdaptiveSyncSolOn_iff.mp hsol
    have hV₁c : ContinuousOn V₁ (Ici 0) := fun u hu ↦ (hs u hu).1.continuousWithinAt
    have hN₁c : ContinuousOn N₁ (Ici 0) := fun u hu ↦ (hs u hu).2.1.continuousWithinAt
    have h0 : N₁ 0 ∈ Ioo 0 1 := by rw [hN₁0, init2AdaptiveState_def]; constructor <;> norm_num
    exact fun t ht ↦ benchmarkMorrisLecarParams.gate_mem_Ioo_zero_one_of_hasDerivWithinAt_Icc hp
      (hV₁c.mono Icc_subset_Ici_self) (hN₁c.mono Icc_subset_Ici_self)
      (fun s hs0 ↦ (hs s hs0.1).2.1.mono (Ici_subset_Ici.mpr hs0.1)) h0 ⟨ht, le_rfl⟩
  refine ⟨V₁, N₁, V₂, N₂, σ, hinit, hsol, fun t ht ↦ ⟨hN₁_Ioo t ht, ?_, ?_⟩,
    hmono, benchmarkMorrisLecarParams.adaptiveSyncSol_bounded hp hγ hsol,
    fun V₁' N₁' V₂' N₂' σ' h0' hsol' ↦
      huniq V₁' N₁' V₂' N₂' σ'
        (congrArg (fun w ↦ w.1.1) h0') (congrArg (fun w ↦ w.1.2) h0')
        (congrArg (fun w ↦ w.2.1.1) h0') (congrArg (fun w ↦ w.2.1.2) h0')
        (congrArg (fun w ↦ w.2.2) h0') hsol'⟩
  · have hb := (hsol.gate_exp_bounds hp ht).2.2.2.1
    rw [hN₂0, init2AdaptiveState_def] at hb; norm_num at hb; exact hb
  · have hb := (hsol.gate_exp_bounds hp ht).2.1
    rw [hN₂0, init2AdaptiveState_def, benchmarkMorrisLecarParams_def] at hb
    have hmax : max ((3 : ℝ) - 1) 0 = 2 := by norm_num
    rwa [hmax] at hb

end Benchmarks

end Papers.arxiv_2311_06955
