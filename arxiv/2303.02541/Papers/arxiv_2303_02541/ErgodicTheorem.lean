module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihao Sheng, Yongsheng Song, "Continuous
   Ergodic Capacities", arXiv:2303.02541v1, https://arxiv.org/abs/2303.02541v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02541.Structure

import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Birkhoff's Ergodic Theorem for Continuous Ergodic Capacities (`arXiv:2303.02541`, Sections 1 & 3)

This module formalizes the Choquet upper integral, the asymptotic Birkhoff upper time average
$\xi^*(\omega) = \limsup_{n\to\infty} \frac{1}{n} \sum_{k=0}^{n-1} \xi(T^k \omega)$, Theorem 3.4
(`\label{improve}`) of Yihao Sheng and Yongsheng Song, *Continuous Ergodic Capacities*
(`arXiv:2303.02541`), and its exact relationship with the Cerreia-Vioglio–Maccheroni–Marinacci
Choquet-integral ergodic theorem (`\label{ergodicresult1}` in Section 1, Remark 3.5, and the
Abstract):

* Under continuity, $T$-invariance, and $T$-ergodicity of $\mathbb{V} = \sup_{P \in \Theta} P$,
  every bounded measurable $\xi$ satisfies `C_V[ξ^*] = 𝔼⁰[ξ]` (`upperExpectation Θ₀ ξ`) and
  `C_V[-ξ^*] = 𝔼⁰[-ξ]` (so `-C_V[-ξ^*] = -𝔼⁰[-ξ]`), while `𝔼⁰[ξ]` can still be strictly smaller
  than `𝔼[ξ]` and `C_V[ξ]`.

## Main declarations

* `Papers.«arxiv-2303.02541».limsupBirkhoffAvg`: asymptotic upper Birkhoff average `ξ^*`.
* `Papers.«arxiv-2303.02541».choquetIntegral`: asymmetric Choquet integral
  `C_V[ξ] = ∫_{t > 0} V(ξ ≥ t) dt + ∫_{t ≤ 0} (V(ξ ≥ t) - 1) dt`.
* `Papers.«arxiv-2303.02541».condExp_invariants_ae_eq_ergodicPartition`: conditional expectation
  representation `P[ξ | I_T] =ᵐ[P] ∑ i, E_{Pᵢ}[ξ] 1_{Dᵢ}` for `P ∈ Θ₀`.
* `Papers.«arxiv-2303.02541».ae_tendsto_birkhoffAverage_of_invariant`: Cerreia-Vioglio–
  Maccheroni–Marinacci a.e. Birkhoff convergence for continuous $T$-invariant upper
  probabilities (`main.tex:75–80`).
* `Papers.«arxiv-2303.02541».ae_tendsto_birkhoffAverage_bounds`: Theorem 3.4
  (`\label{improve}`): for every `P ∈ credalCore Pset` and bounded measurable `ξ`, the Birkhoff
  averages converge `P`-a.s. to a limit bounded between `-𝔼⁰[-ξ]` and `𝔼⁰[ξ]`.
* `Papers.«arxiv-2303.02541».choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation` and
  `Papers.«arxiv-2303.02541».choquetIntegral_neg_limsupBirkhoffAvg_eq_upperExpectation_neg`:
  exact identities `C_V[ξ^*] = 𝔼⁰[ξ]` and `C_V[-ξ^*] = 𝔼⁰[-ξ]` under continuous $T$-invariant
  $T$-ergodic capacities.
* `Papers.«arxiv-2303.02541».ae_tendsto_birkhoffAverage_choquetBounds`: Choquet-integral bounds
  (`\label{ergodicresult1}`), deduced from Theorem 3.4.

## Source correspondence

* `main.tex` (Sections 1 and 3):
  - Section 1 (`main.tex:75–80` and `\label{ergodicresult1}`): `limsupBirkhoffAvg`,
    `choquetIntegral`, `ae_tendsto_birkhoffAverage_of_invariant`,
    `ae_tendsto_birkhoffAverage_choquetBounds`.
  - Section 3 (`\label{improve}`, Theorem 3.4): `ae_tendsto_birkhoffAverage_bounds`,
    `condExp_invariants_ae_eq_ergodicPartition`.
  - Section 3 (Remark 3.5 & Abstract comparison):
    `choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation`,
    `choquetIntegral_neg_limsupBirkhoffAvg_eq_upperExpectation_neg`.

## Formalization Notes

Under the hypotheses of Theorem 3.4 (continuity, $T$-invariance, and $T$-ergodicity of
$\mathbb{V}$), `choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation` and
`choquetIntegral_neg_limsupBirkhoffAvg_eq_upperExpectation_neg` prove `C_V[ξ^*] = 𝔼⁰[ξ]` and
`-C_V[-ξ^*] = -𝔼⁰[-ξ]` identically (contrary to the remark in the Abstract and Remark 3.5
stating that the upper-expectation bound is generally strictly smaller than `C_V[ξ^*]`).
Moreover, the Abstract mentions $\sup_{P \in \Theta} E_P[\xi]$ ($\mathbb{E}[\xi]$) whereas
Theorem 3.4 and Section 1 state $\mathbb{E}^0[\xi] = \sup_{P \in \Theta_0} E_P[\xi]$. Explicit
finite counterexamples are provided in `Papers.«arxiv-2303.02541».Witnesses` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_02541

section ChoquetAndBirkhoffDefs

variable {Ω : Type*}

/-- The asymptotic upper Birkhoff average
`ξ^*(ω) = limsup_{n → ∞} (1 / n) ∑_{k=0}^{n-1} ξ(T^k ω)`, converted to `ℝ`.
Whenever `|ξ| ≤ M`, the Birkhoff averages stay in `[-M, M]`, so `.toReal` preserves the exact
extended-real `limsup`. -/
noncomputable def limsupBirkhoffAvg (T : Ω → Ω) (ξ : Ω → ℝ) (ω : Ω) : ℝ :=
  (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop).toReal

/-- Definitional unfolding of `limsupBirkhoffAvg`. -/
theorem limsupBirkhoffAvg_def (T : Ω → Ω) (ξ : Ω → ℝ) :
    limsupBirkhoffAvg T ξ = fun ω ↦
      (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop).toReal :=
  rfl

/-- Pointwise evaluation of `limsupBirkhoffAvg`. -/
@[simp, grind =]
theorem limsupBirkhoffAvg_apply (T : Ω → Ω) (ξ : Ω → ℝ) (ω : Ω) :
    limsupBirkhoffAvg T ξ ω =
      (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop).toReal :=
  rfl

/-- **Choquet integral** of a real-valued function `ξ : Ω → ℝ` with respect to a set function
`V : Set Ω → ℝ` (`C_V[ξ] = ∫ t > 0, V {ω | t ≤ ξ ω} dt + ∫ t ≤ 0, (V {ω | t ≤ ξ ω} - 1) dt`). -/
noncomputable def choquetIntegral (V : Set Ω → ℝ) (ξ : Ω → ℝ) : ℝ :=
  (∫ t : ℝ in Ioi 0, V {ω | t ≤ ξ ω}) + ∫ t : ℝ in Iic 0, (V {ω | t ≤ ξ ω} - 1)

/-- Definitional unfolding of `choquetIntegral`. -/
theorem choquetIntegral_def (V : Set Ω → ℝ) (ξ : Ω → ℝ) :
    choquetIntegral V ξ =
      (∫ t : ℝ in Ioi 0, V {ω | t ≤ ξ ω}) + ∫ t : ℝ in Iic 0, (V {ω | t ≤ ξ ω} - 1) :=
  rfl

/-- Pointwise evaluation of `choquetIntegral`. -/
@[simp, grind =]
theorem choquetIntegral_apply (V : Set Ω → ℝ) (ξ : Ω → ℝ) :
    choquetIntegral V ξ =
      (∫ t : ℝ in Ioi 0, V {ω | t ≤ ξ ω}) + ∫ t : ℝ in Iic 0, (V {ω | t ≤ ξ ω} - 1) :=
  rfl

end ChoquetAndBirkhoffDefs

section ChoquetProperties

variable {Ω : Type*}

/-- For a bounded observable `|ξ ω| ≤ M` (`0 ≤ M`) and any monotone capacity `V` normalized with
`V ∅ = 0` and `V Set.univ = 1`, the Choquet integral `choquetIntegral V ξ` reduces to the finite
interval integral `∫ t in (-M)..M, V {ω | t ≤ ξ ω} - M`. -/
theorem choquetIntegral_eq_intervalIntegral_sub {V : Set Ω → ℝ}
    (hV_empty : V ∅ = 0) (hV_univ : V Set.univ = 1) (hV_mono : Monotone V)
    {ξ : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    choquetIntegral V ξ = (∫ t in (-M)..M, V {ω | t ≤ ξ ω}) - M := by
  let g : ℝ → ℝ := fun t ↦ V {ω | t ≤ ξ ω}
  have hg_anti : Antitone g := fun s t hst ↦ hV_mono fun ω hω ↦ hst.trans hω
  have hg_pos_zero : ∀ t : ℝ, M < t → g t = 0 := fun t ht ↦ by
    have hempty : {ω : Ω | t ≤ ξ ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact ((le_abs_self (ξ ω)).trans (hξ_bdd ω)).trans_lt ht
    simp [g, hempty, hV_empty]
  have hg_neg_one : ∀ t : ℝ, t < -M → g t - 1 = 0 := fun t ht ↦ by
    have huniv : {ω : Ω | t ≤ ξ ω} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ht.le.trans (neg_le_of_abs_le (hξ_bdd ω))
    simp [g, huniv, hV_univ]
  have hpos_eq : ∫ t : ℝ in Ioi 0, g t = ∫ t in (0 : ℝ)..M, g t := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self]
    · rw [intervalIntegral.integral_of_le hM]
    · refine Eventually.of_forall fun t ht ↦ hg_pos_zero t ?_
      exact lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩
  have hneg_eq : ∫ t : ℝ in Iic 0, (g t - 1) = ∫ t in (-M)..0, (g t - 1) := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Iic Ioc_subset_Iic_self]
    · rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hM)]
    · rw [eventually_iff]
      have hsub : {t : ℝ | t = -M}ᶜ ⊆ {t : ℝ | t ∈ Iic 0 \ Ioc (-M) 0 → g t - 1 = 0} := by
        intro t ht hmem
        have ht_ne : t ≠ -M := ht
        have ht_lt : t < -M := lt_of_not_ge fun hle ↦
          hmem.2 ⟨lt_of_le_of_ne hle ht_ne.symm, hmem.1⟩
        exact hg_neg_one t ht_lt
      exact mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton (-M))) hsub
  have hint_g1 : IntervalIntegrable g volume (-M) 0 := (hg_anti.antitoneOn _).intervalIntegrable
  have hint_g2 : IntervalIntegrable g volume 0 M := (hg_anti.antitoneOn _).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-M) 0 := intervalIntegrable_const
  rw [choquetIntegral_apply]
  change (∫ t : ℝ in Ioi 0, g t) + ∫ t : ℝ in Iic 0, (g t - 1) = (∫ t in (-M)..M, g t) - M
  rw [hpos_eq, hneg_eq, intervalIntegral.integral_sub hint_g1 hint_c,
    intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul, mul_one,
    add_comm (∫ t in (0 : ℝ)..M, g t), sub_add_eq_add_sub,
    intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2]

/-- On a probability measure `P` and bounded measurable function `ξ`, `choquetIntegral P.real ξ`
coincides with the Bochner integral `∫ ω, ξ ω ∂P`. -/
theorem choquetIntegral_prob_eq_integral [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hM : 0 ≤ M)
    (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    choquetIntegral (fun A ↦ P.real A) ξ = ∫ ω, ξ ω ∂P := by
  have hV_empty : P.real ∅ = 0 := by simp
  have hV_univ : P.real univ = 1 := probReal_univ
  have hV_mono : Monotone (fun A : Set Ω ↦ P.real A) := fun _ _ h ↦ measureReal_mono h
  have hC := choquetIntegral_eq_intervalIntegral_sub hV_empty hV_univ hV_mono hM hξ_bdd
  have hξ_int : Integrable ξ P :=
    Integrable.of_bound hξ_meas.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hξ_bdd ω)
  let η : Ω → ℝ := fun ω ↦ ξ ω + M
  have hη_nn : ∀ ω, 0 ≤ η ω := fun ω ↦ by
    dsimp only [η]
    linarith [(abs_le.mp (hξ_bdd ω)).1]
  have hη_le : ∀ ω, η ω ≤ 2 * M := fun ω ↦ by
    dsimp only [η]
    linarith [(abs_le.mp (hξ_bdd ω)).2]
  have hη_int : Integrable η P := hξ_int.add (integrable_const M)
  have hlayer := Integrable.integral_eq_integral_Ioc_meas_le hη_int
    (Eventually.of_forall hη_nn) (Eventually.of_forall hη_le)
  have hlayer' : (∫ ω, ξ ω ∂P) + M = ∫ t in (0 : ℝ)..(2 * M), P.real {ω | t ≤ ξ ω + M} := by
    have hint_η : ∫ ω, η ω ∂P = (∫ ω, ξ ω ∂P) + M := by
      dsimp only [η]
      rw [integral_add hξ_int (integrable_const M), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    rw [← hint_η, hlayer, intervalIntegral.integral_of_le (by linarith)]
  have hshift : ∫ t in (0 : ℝ)..(2 * M), P.real {ω | t ≤ ξ ω + M} =
      ∫ u in (-M)..M, P.real {ω | u ≤ ξ ω} := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ P.real {ω | u ≤ ξ ω}) (-M) (a := 0) (b := 2 * M)
    have hset : ∀ t : ℝ, {ω : Ω | t ≤ ξ ω + M} = {ω : Ω | t + -M ≤ ξ ω} := fun t ↦ by
      ext ω
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    simp_rw [hset]
    rw [hcomp]
    congr 1 <;> ring
  rw [hC, ← hshift, ← hlayer']
  ring

/-- For any bounded observable `ξ`, Choquet integration is monotone in both the normalized monotone
capacity `V` and the observable `ξ`. -/
theorem choquetIntegral_mono {V₁ V₂ : Set Ω → ℝ}
    (hV₁_empty : V₁ ∅ = 0) (hV₁_univ : V₁ univ = 1) (hV₁_mono : Monotone V₁)
    (hV₂_empty : V₂ ∅ = 0) (hV₂_univ : V₂ univ = 1) (hV₂_mono : Monotone V₂)
    (hV_le : ∀ A : Set Ω, V₁ A ≤ V₂ A) {ξ₁ ξ₂ : Ω → ℝ} (hξ_le : ∀ ω, ξ₁ ω ≤ ξ₂ ω)
    {M : ℝ} (hM : 0 ≤ M) (hξ₁_bdd : ∀ ω, |ξ₁ ω| ≤ M) (hξ₂_bdd : ∀ ω, |ξ₂ ω| ≤ M) :
    choquetIntegral V₁ ξ₁ ≤ choquetIntegral V₂ ξ₂ := by
  rw [choquetIntegral_eq_intervalIntegral_sub hV₁_empty hV₁_univ hV₁_mono hM hξ₁_bdd,
    choquetIntegral_eq_intervalIntegral_sub hV₂_empty hV₂_univ hV₂_mono hM hξ₂_bdd]
  have hg₁ : Antitone (fun t : ℝ ↦ V₁ {ω | t ≤ ξ₁ ω}) := fun s t hst ↦
    hV₁_mono fun ω hω ↦ hst.trans hω
  have hg₂ : Antitone (fun t : ℝ ↦ V₂ {ω | t ≤ ξ₂ ω}) := fun s t hst ↦
    hV₂_mono fun ω hω ↦ hst.trans hω
  refine sub_le_sub_right (intervalIntegral.integral_mono (by linarith)
    (hg₁.antitoneOn _).intervalIntegrable (hg₂.antitoneOn _).intervalIntegrable fun t ↦ ?_) M
  exact (hV_le _).trans (hV₂_mono fun ω hω ↦ hω.trans (hξ_le ω))

end ChoquetProperties

section BoundedBirkhoff

variable {Ω : Type*}

private lemma birkhoffAverage_abs_le {T : Ω → Ω} {ξ : Ω → ℝ} {M : ℝ}
    (hξ_bdd : ∀ ω, |ξ ω| ≤ M) (n : ℕ) (ω : Ω) :
    |birkhoffAverage ℝ T ξ n ω| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (ξ ω)).trans (hξ_bdd ω)
  by_cases hn : n = 0
  · subst hn; rw [birkhoffAverage_zero_apply, abs_zero]; exact hM0
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    dsimp only [birkhoffAverage, birkhoffSum]
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, ξ (T^[k] ω)|
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |ξ (T^[k] ω)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, M := by
          gcongr with k _; exact hξ_bdd _
      _ = M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

private lemma limsupBirkhoffAvg_abs_le {T : Ω → Ω} {ξ : Ω → ℝ} {M : ℝ}
    (hξ_bdd : ∀ ω, |ξ ω| ≤ M) (ω : Ω) :
    |limsupBirkhoffAvg T ξ ω| ≤ M := by
  let L : EReal := limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop
  have hle : L ≤ (M : EReal) := limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
      (abs_le.mp (birkhoffAverage_abs_le hξ_bdd n ω)).2)
  have hge : (-M : EReal) ≤ L := le_limsup_of_frequently_le
    (Frequently.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
      (abs_le.mp (birkhoffAverage_abs_le hξ_bdd n ω)).1)
    (by isBoundedDefault)
  have hL_ne : L ≠ ⊤ ∧ L ≠ ⊥ :=
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M) hle,
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-M)) hge⟩
  rw [limsupBirkhoffAvg_apply]
  change |L.toReal| ≤ M
  rw [← EReal.coe_toReal hL_ne.1 hL_ne.2] at hle hge
  exact abs_le.mpr ⟨EReal.coe_le_coe_iff.mp hge, EReal.coe_le_coe_iff.mp hle⟩

private lemma measurable_birkhoffAverage [MeasurableSpace Ω] {T : Ω → Ω} (hT : Measurable T)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T ξ n) := by
  have hsum : ∀ k : ℕ, Measurable (birkhoffSum T ξ k) := fun k ↦ by
    induction k with
    | zero => rw [birkhoffSum_zero]; exact measurable_zero
    | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hξ.comp (hT.iterate k))
  change Measurable (fun ω ↦ (n : ℝ)⁻¹ • birkhoffSum T ξ n ω)
  exact (hsum n).const_smul ((n : ℝ)⁻¹)

private lemma measurable_limsupBirkhoffAvg [MeasurableSpace Ω] {T : Ω → Ω} (hT : Measurable T)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    Measurable (limsupBirkhoffAvg T ξ) :=
  measurable_ereal_toReal.comp
    (Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp (measurable_birkhoffAverage hT hξ n))

private lemma measurable_invariants_limsupBirkhoffAvg [MeasurableSpace Ω] {T : Ω → Ω}
    (hT : Measurable T) {ξ : Ω → ℝ} (hξ : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    Measurable[MeasurableSpace.invariants T] (limsupBirkhoffAvg T ξ) := by
  have hcomp : limsupBirkhoffAvg T ξ ∘ T = limsupBirkhoffAvg T ξ := by
    ext ω
    change (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n (T ω) : ℝ) : EReal)) atTop).toReal =
      (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop).toReal
    congr 1
    let L1 : EReal := limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n (T ω) : ℝ) : EReal)) atTop
    let L2 : EReal := limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop
    have h1_le : L1 ≤ (M : EReal) := limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
        (abs_le.mp (birkhoffAverage_abs_le hξ_bdd n (T ω))).2)
    have h1_ge : (-M : EReal) ≤ L1 := le_limsup_of_frequently_le
      (Frequently.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
        (abs_le.mp (birkhoffAverage_abs_le hξ_bdd n (T ω))).1)
      (by isBoundedDefault)
    have h2_le : L2 ≤ (M : EReal) := limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
        (abs_le.mp (birkhoffAverage_abs_le hξ_bdd n ω)).2)
    have h2_ge : (-M : EReal) ≤ L2 := le_limsup_of_frequently_le
      (Frequently.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
        (abs_le.mp (birkhoffAverage_abs_le hξ_bdd n ω)).1)
      (by isBoundedDefault)
    have hL1_ne : L1 ≠ ⊤ ∧ L1 ≠ ⊥ :=
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M) h1_le,
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-M)) h1_ge⟩
    have hL2_ne : L2 ≠ ⊤ ∧ L2 ≠ ⊥ :=
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M) h2_le,
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-M)) h2_ge⟩
    have hshift : Tendsto
        (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω) atTop (𝓝 0) := by
      have hM0 : 0 ≤ M := (abs_nonneg (ξ ω)).trans (hξ_bdd ω)
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 * M)) atTop (𝓝 0) := by
        simpa [zero_mul] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
            (tendsto_const_nhds (x := 2 * M))
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hN' : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hdiff : birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω =
          (n : ℝ)⁻¹ * (ξ (T^[n] ω) - ξ ω) := by
        rw [birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]
      have habs_diff : |birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω| ≤
          (n : ℝ)⁻¹ * (2 * M) := by
        rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        gcongr
        calc |ξ (T^[n] ω) - ξ ω| ≤ |ξ (T^[n] ω)| + |ξ ω| := abs_sub _ _
          _ ≤ M + M := add_le_add (hξ_bdd _) (hξ_bdd _)
          _ = 2 * M := by ring
      have hNn := hN n hN'
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (by linarith))] at hNn
      rw [Real.dist_eq, sub_zero]
      exact habs_diff.trans_lt hNn
    have hdiff_le : ∀ ε : ℝ, 0 < ε → L1.toReal ≤ L2.toReal + ε ∧ L2.toReal ≤ L1.toReal + ε := by
      intro ε hε
      have h12 : L1 ≤ ((L2.toReal + ε : ℝ) : EReal) := by
        have hlt2 : L2 < ((L2.toReal + ε / 2 : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal hL2_ne.1 hL2_ne.2]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hev2 := eventually_lt_of_limsup_lt hlt2 (by isBoundedDefault)
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hshift.eventually (Metric.ball_mem_nhds 0 (half_pos hε)), hev2]
          with n hdn hn2
        have hdn' : |birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω| < ε / 2 := by
          simpa [Real.dist_eq] using hdn
        have hn2' : birkhoffAverage ℝ T ξ n ω < L2.toReal + ε / 2 := EReal.coe_lt_coe_iff.mp hn2
        exact EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp hdn').2])
      have h21 : L2 ≤ ((L1.toReal + ε : ℝ) : EReal) := by
        have hlt1 : L1 < ((L1.toReal + ε / 2 : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal hL1_ne.1 hL1_ne.2]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hev1 := eventually_lt_of_limsup_lt hlt1 (by isBoundedDefault)
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hshift.eventually (Metric.ball_mem_nhds 0 (half_pos hε)), hev1]
          with n hdn hn1
        have hdn' : |birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω| < ε / 2 := by
          simpa [Real.dist_eq] using hdn
        have hn1' : birkhoffAverage ℝ T ξ n (T ω) < L1.toReal + ε / 2 := EReal.coe_lt_coe_iff.mp hn1
        exact EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp hdn').1])
      rw [← EReal.coe_toReal hL1_ne.1 hL1_ne.2, EReal.coe_le_coe_iff] at h12
      rw [← EReal.coe_toReal hL2_ne.1 hL2_ne.2, EReal.coe_le_coe_iff] at h21
      exact ⟨h12, h21⟩
    have htoReal : L1.toReal = L2.toReal := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ (hdiff_le ε hε).1)
      (le_of_forall_pos_le_add fun ε hε ↦ (hdiff_le ε hε).2)
    change L1 = L2
    rw [← EReal.coe_toReal hL1_ne.1 hL1_ne.2, ← EReal.coe_toReal hL2_ne.1 hL2_ne.2, htoReal]
  exact MeasurableSpace.measurable_invariants_dom.mpr
    ⟨measurable_limsupBirkhoffAvg hT hξ, fun s _ ↦ congrArg (fun g : Ω → ℝ ↦ g ⁻¹' s) hcomp⟩

end BoundedBirkhoff

section ErgodicTheoremAndComparison

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma convex_sum_measure_range {m : ℕ} (Q : Fin m → Measure Ω) :
    Convex ℝ≥0 {P : Measure Ω | ∃ w : Fin m → ℝ≥0, ∑ i, w i = 1 ∧ P = ∑ i, w i • Q i} := by
  rintro P₁ ⟨w₁, hw₁, rfl⟩ P₂ ⟨w₂, hw₂, rfl⟩ a b _ _ hab
  refine ⟨fun i ↦ a * w₁ i + b * w₂ i, ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₂, mul_one, hab]
  · simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.smul_sum] <;>
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _

private lemma convexHull_range_measure {m : ℕ} (Q : Fin m → Measure Ω) {P : Measure Ω}
    (hP : P ∈ convexHull ℝ≥0 (Set.range Q)) :
    ∃ w : Fin m → ℝ≥0, ∑ i, w i = 1 ∧ P = ∑ i, w i • Q i := by
  have hsub : convexHull ℝ≥0 (Set.range Q) ⊆
      {P : Measure Ω | ∃ w : Fin m → ℝ≥0, ∑ i, w i = 1 ∧ P = ∑ i, w i • Q i} := by
    refine convexHull_min ?_ (convex_sum_measure_range Q)
    rintro _ ⟨i, rfl⟩
    classical
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · simp
    · simp [Pi.single_apply]
  exact hsub hP

private lemma integrable_sum_nnreal_measure {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (Q : ι → Measure Ω) {f : Ω → ℝ} (hf_int : ∀ i ∈ s, Integrable f (Q i)) :
    Integrable f (∑ i ∈ s, w i • Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hf_int i (Finset.mem_insert_self i s)).smul_measure ENNReal.coe_ne_top).add_measure
      (ih fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_nnreal_measure {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (Q : ι → Measure Ω) {f : Ω → ℝ} (hf_int : ∀ i ∈ s, Integrable f (Q i)) :
    ∫ x, f x ∂(∑ i ∈ s, w i • Q i) = ∑ i ∈ s, (w i : ℝ) * ∫ x, f x ∂(Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hQi : Integrable f (w i • Q i) :=
      (hf_int i (Finset.mem_insert_self i s)).smul_measure ENNReal.coe_ne_top
    have hQs : Integrable f (∑ j ∈ s, w j • Q j) :=
      integrable_sum_nnreal_measure s w Q fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure hQi hQs,
      integral_smul_nnreal_measure, ih fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj)]
    rfl

private lemma ergodic_setIntegral_of_invariant {T : Ω → Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hQ : Ergodic T Q)
    {s : Set Ω} (hs_inv : MeasurableSet[MeasurableSpace.invariants T] s)
    {f : Ω → ℝ} (hf_int : Integrable f Q) :
    ∫ x in s, f x ∂Q = Q.real s * ∫ x, f x ∂Q := by
  have hs_meas : MeasurableSet s := MeasurableSpace.invariants_le T s hs_inv
  have hs_T : T ⁻¹' s = s := ((MeasurableSpace.measurableSet_invariants (f := T)).mp hs_inv).2
  rcases hQ.toPreErgodic.prob_eq_zero_or_one hs_meas.nullMeasurableSet (by rw [hs_T]) with h0 | h1
  · have hreal0 : Q.real s = 0 := by simp [measureReal_def, h0]
    rw [hreal0, zero_mul, setIntegral_measure_zero f h0]
  · have hreal1 : Q.real s = 1 := by simp [measureReal_def, h1]
    have hsc : Q sᶜ = 0 := (prob_compl_eq_zero_iff hs_meas).mpr h1
    rw [hreal1, one_mul, ← integral_add_compl hs_meas hf_int, setIntegral_measure_zero f hsc,
      add_zero]

private lemma integrable_of_bounded {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    Integrable ξ P :=
  Integrable.of_bound hξ_meas.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hξ_bdd ω)

private lemma abs_integral_le_bound {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ_int : Integrable ξ P) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    |∫ ω, ξ ω ∂P| ≤ M := by
  calc |∫ ω, ξ ω ∂P| ≤ ∫ ω, |ξ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, M ∂P := integral_mono hξ_int.abs (integrable_const M) hξ_bdd
    _ = M := by simp [probReal_univ]

private lemma invariants_compl_local {T : Ω → Ω} {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.invariants T] A) :
    MeasurableSet[MeasurableSpace.invariants T] Aᶜ := by
  obtain ⟨hm, hi⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hA
  exact (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨hm.compl, by rw [preimage_compl, hi]⟩

/-- For a continuous $T$-invariant $T$-ergodic capacity, let `(Qᵢ)` and `(Dᵢ)` be an ergodic
listing and invariant partition of `ergodicSubset T (credalCore Pset)`. For every
`P ∈ invariantSubset T (credalCore Pset)` and bounded measurable `ξ`,
`P[ξ | I_T] =ᵐ[P] ∑ i, (∫ x, ξ x ∂(Qᵢ)) * (Dᵢ).indicator 1`. -/
theorem condExp_invariants_ae_eq_ergodicPartition {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset)
    {m : ℕ} {Q : Fin m → Measure Ω} {D : Fin m → Set Ω}
    (hrange : ergodicSubset T (credalCore Pset) = Set.range Q)
    (hD_inv : ∀ i, MeasurableSet[MeasurableSpace.invariants T] (D i))
    (hD_disj : Pairwise (Function.onFun Disjoint D))
    (hD_univ : (⋃ i, D i) = univ)
    (hQ_one : ∀ i, Q i (D i) = 1)
    {P : Measure Ω} (hP : P ∈ invariantSubset T (credalCore Pset))
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    P[ξ | MeasurableSpace.invariants T] =ᵐ[P]
      fun ω ↦ ∑ i : Fin m, (∫ x, ξ x ∂(Q i)) * (D i).indicator 1 ω := by
  have hP_prob := hP.1.1
  have hQ_mem : ∀ i, Q i ∈ ergodicSubset T (credalCore Pset) := fun i ↦ by
    rw [hrange]
    exact ⟨i, rfl⟩
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (hQ_mem i).1.1
  have hQ_erg : ∀ i, Ergodic T (Q i) := fun i ↦ (hQ_mem i).2
  have hP_ch : P ∈ convexHull ℝ≥0 (Set.range Q) := by
    rw [← hrange, ← invariantSubset_eq_convexHull_ergodicSubset hne hprob hcont hinv herg]
    exact hP
  obtain ⟨w, _, hP_eq⟩ := convexHull_range_measure Q hP_ch
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i ↦ MeasurableSpace.invariants_le T _ (hD_inv i)
  have hQ_int : ∀ i, Integrable ξ (Q i) := fun i ↦ by
    have := hQ_prob i
    exact integrable_of_bounded hξ_meas hξ_bdd
  have hP_int : Integrable ξ P := integrable_of_bounded hξ_meas hξ_bdd
  let g : Ω → ℝ := fun ω ↦ ∑ i : Fin m, (∫ x, ξ x ∂(Q i)) * (D i).indicator 1 ω
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_const.indicator (hD_inv i))
  have hg_bdd : ∀ ω, |g ω| ≤ M := fun ω ↦ by
    have hx : ω ∈ ⋃ i, D i := by rw [hD_univ]; exact mem_univ ω
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
    have hg_eq : g ω = ∫ x, ξ x ∂(Q i₀) := by
      dsimp only [g]
      rw [Finset.sum_eq_single i₀]
      · simp [indicator_of_mem hi₀]
      · intro j _ hji
        have hnj : ω ∉ D j := fun hj ↦ (hD_disj hji).le_bot ⟨hj, hi₀⟩
        simp [indicator_of_notMem hnj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hg_eq]
    have := hQ_prob i₀
    exact abs_integral_le_bound (hQ_int i₀) hξ_bdd
  have hg_int_finite : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.invariants T] s → P s < ⊤ →
      IntegrableOn g s P := fun s _ _ ↦
    (integrable_of_bounded (hg_meas.mono (MeasurableSpace.invariants_le T) le_rfl)
      hg_bdd).integrableOn
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T) hP_int
    hg_int_finite (fun s hs _ ↦ ?_) hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  have hs_meas : MeasurableSet s := MeasurableSpace.invariants_le T s hs
  let gᵢ : Fin m → Ω → ℝ := fun i ω ↦ (∫ x, ξ x ∂(Q i)) * (D i).indicator 1 ω
  have hgᵢ_int : ∀ i ∈ Finset.univ, IntegrableOn (gᵢ i) s P := fun i _ ↦ by
    have hm : Measurable (gᵢ i) := measurable_const.mul (measurable_const.indicator (hD_meas i))
    have hbd : ∀ ω, |gᵢ i ω| ≤ |∫ x, ξ x ∂(Q i)| := fun ω ↦ by
      dsimp only [gᵢ]
      rw [abs_mul]
      by_cases hω : ω ∈ D i
      · simp [indicator_of_mem hω]
      · simp [indicator_of_notMem hω]
    exact (Integrable.of_bound hm.aestronglyMeasurable |∫ x, ξ x ∂(Q i)|
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hbd ω)).integrableOn
  have hP_sum_real : ∀ A : Set Ω, P.real A = ∑ j : Fin m, (w j : ℝ) * (Q j).real A := fun A ↦ by
    rw [hP_eq, measureReal_def]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
    change (∑ j : Fin m, (w j : ℝ≥0∞) * Q j A).toReal = _
    rw [ENNReal.toReal_sum fun j _ ↦ by
      have := hQ_prob j
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top (Q j) A)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]
  have hQ_inter_D : ∀ i j : Fin m, Q j (s ∩ D i) = if i = j then Q j s else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have := hQ_prob i
      have hDc : Q i (D i)ᶜ = 0 := (prob_compl_eq_zero_iff (hD_meas i)).mpr (hQ_one i)
      refine le_antisymm (measure_mono inter_subset_left) ?_
      have h_sub : s ⊆ (s ∩ D i) ∪ (D i)ᶜ := fun x hx ↦ by
        by_cases hxD : x ∈ D i <;> simp [hx, hxD]
      exact (measure_mono h_sub).trans ((measure_union_le _ _).trans (by rw [hDc, add_zero]))
    · rw [ite_eq_right hij]
      have hsub : D i ⊆ (D j)ᶜ := (hD_disj hij).subset_compl_right
      have := hQ_prob j
      have hDc : Q j (D j)ᶜ = 0 := (prob_compl_eq_zero_iff (hD_meas j)).mpr (hQ_one j)
      exact measure_mono_null (inter_subset_right.trans hsub) hDc
  have h_lhs_sum : ∫ ω in s, g ω ∂P =
      ∑ i : Fin m, (∫ x, ξ x ∂(Q i)) * P.real (s ∩ D i) := by
    change ∫ ω in s, (∑ i ∈ Finset.univ, gᵢ i ω) ∂P = _
    rw [integral_finsetSum Finset.univ hgᵢ_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∫ ω in s, (∫ x, ξ x ∂(Q i)) * (D i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
    rw [integral_const_mul, setIntegral_indicator (hD_meas i), setIntegral_const, smul_eq_mul,
      mul_one, mul_comm]
  have h_lhs_eval : ∫ ω in s, g ω ∂P =
      ∑ j : Fin m, (w j : ℝ) * ((Q j).real s * ∫ x, ξ x ∂(Q j)) := by
    rw [h_lhs_sum]
    simp_rw [hP_sum_real, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [measureReal_def, hQ_inter_D j j, ite_eq_left rfl, ← measureReal_def]
      ring
    · intro i _ hij
      have h0 : (Q j).real (s ∩ D i) = 0 := by
        rw [measureReal_def, hQ_inter_D i j, ite_eq_right hij, ENNReal.toReal_zero]
      rw [h0, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h_rhs_eval : ∫ ω in s, ξ ω ∂P =
      ∑ j : Fin m, (w j : ℝ) * ((Q j).real s * ∫ x, ξ x ∂(Q j)) := by
    rw [← integral_indicator hs_meas, hP_eq, integral_sum_nnreal_measure Finset.univ w Q
      fun j _ ↦ (hQ_int j).indicator hs_meas]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator hs_meas]
    have := hQ_prob j
    rw [ergodic_setIntegral_of_invariant (hQ_erg j) hs (hQ_int j)]
  exact h_lhs_eval.trans h_rhs_eval.symm

private lemma measurableSet_invariants_birkhoffConverges {T : Ω → Ω} (hT : Measurable T)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    MeasurableSet[MeasurableSpace.invariants T]
      {ω : Ω | ∃ l : ℝ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l)} := by
  let C : Set Ω :=
    {ω : Ω | ∃ l : ℝ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l)}
  have hC_meas : MeasurableSet C := by
    have hC_eq : C = {ω : Ω | ∀ k : ℕ, ∃ N : ℕ, ∀ n₁ ≥ N, ∀ n₂ ≥ N,
        |birkhoffAverage ℝ T ξ n₁ ω - birkhoffAverage ℝ T ξ n₂ ω| ≤ 1 / ((k : ℝ) + 1)} := by
      ext ω
      simp only [C, mem_ofPred_eq]
      constructor
      · rintro ⟨l, hl⟩ k
        rw [Metric.tendsto_atTop] at hl
        obtain ⟨N, hN⟩ := hl (1 / (2 * ((k : ℝ) + 1))) (by positivity)
        refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
        have h1 : |birkhoffAverage ℝ T ξ n₁ ω - l| < 1 / (2 * ((k : ℝ) + 1)) := by
          simpa [Real.dist_eq] using hN n₁ hn₁
        have h2 : |birkhoffAverage ℝ T ξ n₂ ω - l| < 1 / (2 * ((k : ℝ) + 1)) := by
          simpa [Real.dist_eq] using hN n₂ hn₂
        have h_sum_eq :
            1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        calc |birkhoffAverage ℝ T ξ n₁ ω - birkhoffAverage ℝ T ξ n₂ ω|
            ≤ |birkhoffAverage ℝ T ξ n₁ ω - l| + |l - birkhoffAverage ℝ T ξ n₂ ω| :=
              abs_sub_le _ _ _
          _ = |birkhoffAverage ℝ T ξ n₁ ω - l| + |birkhoffAverage ℝ T ξ n₂ ω - l| := by
              rw [abs_sub_comm l]
          _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := (add_lt_add h1 h2).le
          _ = 1 / ((k : ℝ) + 1) := h_sum_eq
      · intro hcauchy
        have hcauchy_seq : CauchySeq (fun n ↦ birkhoffAverage ℝ T ξ n ω) := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          obtain ⟨N, hN⟩ := hcauchy k
          refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
          rw [Real.dist_eq]
          exact (hN n₁ hn₁ n₂ hn₂).trans_lt hk
        exact cauchySeq_tendsto_of_complete hcauchy_seq
    rw [hC_eq]
    have hset : {ω : Ω | ∀ k : ℕ, ∃ N : ℕ, ∀ n₁ ≥ N, ∀ n₂ ≥ N,
        |birkhoffAverage ℝ T ξ n₁ ω - birkhoffAverage ℝ T ξ n₂ ω| ≤ 1 / ((k : ℝ) + 1)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n₁ ≥ N, ⋂ n₂ ≥ N,
          {ω : Ω | |birkhoffAverage ℝ T ξ n₁ ω - birkhoffAverage ℝ T ξ n₂ ω| ≤
            1 / ((k : ℝ) + 1)} := by
      ext ω; simp
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n₂ ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp ((measurable_birkhoffAverage hT hξ_meas n₁).sub
        (measurable_birkhoffAverage hT hξ_meas n₂)))
      measurable_const
  have hC_inv : T ⁻¹' C = C := by
    ext ω
    simp only [mem_preimage, C, mem_ofPred_eq]
    have hbdd_rng : Bornology.IsBounded (Set.range ξ) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M, Set.forall_mem_range.mpr fun x ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hξ_bdd x⟩
    have hshift := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbdd_rng T ω
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l, ?_⟩
      have h_eq : (fun n ↦ birkhoffAverage ℝ T ξ n ω) =
          (fun n ↦ birkhoffAverage ℝ T ξ n (T ω) -
            (birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω)) := by
        ext n; ring
      rw [h_eq]
      simpa only [sub_zero] using hl.sub hshift
    · rintro ⟨l, hl⟩
      refine ⟨l, ?_⟩
      have h_eq : (fun n ↦ birkhoffAverage ℝ T ξ n (T ω)) =
          (fun n ↦ (birkhoffAverage ℝ T ξ n (T ω) - birkhoffAverage ℝ T ξ n ω) +
            birkhoffAverage ℝ T ξ n ω) := by
        ext n; ring
      rw [h_eq]
      simpa only [zero_add] using hshift.add hl
  exact (MeasurableSpace.measurableSet_invariants (f := T)).mpr ⟨hC_meas, hC_inv⟩

/-- For a continuous $T$-invariant upper probability `upperProb Pset`, every probability measure
`P ∈ credalCore Pset`, and every bounded measurable random variable `ξ`, the Birkhoff averages
`(1 / n) ∑_{k=0}^{n-1} ξ(T^k ω)` converge `P`-almost everywhere. -/
theorem ae_tendsto_birkhoffAverage_of_invariant {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    {P : Measure Ω} (hP : P ∈ credalCore Pset)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l) := by
  have hP_prob := hP.1
  have hC_inv := measurableSet_invariants_birkhoffConverges hinv.1 hξ_meas hξ_bdd
  obtain ⟨P', hP', hP'_eq⟩ := exists_invariant_eq_on_invariants hcont hinv hP
  have hP'_prob := hP'.1.1
  have hae_P' : P' {ω : Ω | ∃ l : ℝ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l)}ᶜ = 0 := by
    have hae_birkhoff :=
      hP'.2.ae_tendsto_birkhoffAverage_condExp (integrable_of_bounded hξ_meas hξ_bdd)
    exact ae_iff.mp (hae_birkhoff.mono fun ω hω ↦ ⟨_, hω⟩)
  have hP_null : P {ω : Ω | ∃ l : ℝ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l)}ᶜ = 0 := by
    rw [← hP'_eq _ (invariants_compl_local hC_inv)]
    exact hae_P'
  exact ae_iff.mpr hP_null

/-- For a continuous $T$-invariant $T$-ergodic upper probability `upperProb Pset`, every
probability measure `P ∈ credalCore Pset`, and every bounded measurable random variable `ξ`, the
Birkhoff averages `(1 / n) ∑_{k=0}^{n-1} ξ(T^k ω)` converge `P`-almost everywhere to a limit `l`
satisfying
`-upperExpectation (invariantSubset T (credalCore Pset)) (-ξ) ≤ l ≤
upperExpectation (invariantSubset T (credalCore Pset)) ξ`. -/
theorem ae_tendsto_birkhoffAverage_bounds {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) {P : Measure Ω} (hP : P ∈ credalCore Pset)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l) ∧
        -upperExpectation (invariantSubset T (credalCore Pset)) (-ξ) ≤ l ∧
        l ≤ upperExpectation (invariantSubset T (credalCore Pset)) ξ := by
  have hP_prob := hP.1
  have hT := hinv.1
  obtain ⟨m, Q, D, hrange, _, hD_inv, hD_disj, hD_univ, hQ_one⟩ :=
    exists_invariant_partition_of_ergodicSubset hne hprob hcont hinv herg
  have hQ_mem : ∀ i, Q i ∈ ergodicSubset T (credalCore Pset) := fun i ↦ by
    rw [hrange]
    exact ⟨i, rfl⟩
  have hQ_inv : ∀ i, Q i ∈ invariantSubset T (credalCore Pset) := fun i ↦
    ergodicSubset_subset_invariantSubset T (credalCore Pset) (hQ_mem i)
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (hQ_mem i).1.1
  have hbdd_up : BddAbove ((fun R : Measure Ω ↦ ∫ ω, ξ ω ∂R) ''
      invariantSubset T (credalCore Pset)) := ⟨M, by
    rintro _ ⟨R, hR, rfl⟩
    have := hR.1.1
    exact (le_abs_self _).trans (abs_integral_le_bound (integrable_of_bounded hξ_meas hξ_bdd)
      hξ_bdd)⟩
  have hbdd_neg : BddAbove ((fun R : Measure Ω ↦ ∫ ω, -ξ ω ∂R) ''
      invariantSubset T (credalCore Pset)) := ⟨M, by
    rintro _ ⟨R, hR, rfl⟩
    have := hR.1.1
    exact (le_abs_self _).trans (abs_integral_le_bound
      (integrable_of_bounded hξ_meas.neg fun ω ↦ by simpa [abs_neg] using hξ_bdd ω)
      fun ω ↦ by simpa [abs_neg] using hξ_bdd ω)⟩
  let Θ₀ := invariantSubset T (credalCore Pset)
  let upperB : ℝ := upperExpectation Θ₀ ξ
  let lowerB : ℝ := -upperExpectation Θ₀ (-ξ)
  let g : Ω → ℝ := fun ω ↦ ∑ i : Fin m, (∫ x, ξ x ∂(Q i)) * (D i).indicator 1 ω
  have hg_bounds : ∀ ω, lowerB ≤ g ω ∧ g ω ≤ upperB := fun ω ↦ by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (by rw [hD_univ]; exact mem_univ ω : ω ∈ ⋃ i, D i)
    have hg_eq : g ω = ∫ x, ξ x ∂(Q i₀) := by
      dsimp only [g]
      rw [Finset.sum_eq_single i₀]
      · simp [indicator_of_mem hi₀]
      · intro j _ hji
        have hnj : ω ∉ D j := fun hj ↦ (hD_disj hji).le_bot ⟨hj, hi₀⟩
        simp [indicator_of_notMem hnj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hg_eq]
    have h_up : ∫ x, ξ x ∂(Q i₀) ≤ upperB := le_upperExpectation_of_mem hbdd_up (hQ_inv i₀)
    have h_low : lowerB ≤ ∫ x, ξ x ∂(Q i₀) := by
      have hneg : ∫ x, -ξ x ∂(Q i₀) ≤ upperExpectation Θ₀ (-ξ) :=
        le_upperExpectation_of_mem hbdd_neg (hQ_inv i₀)
      have hint_neg : ∫ x, -ξ x ∂(Q i₀) = -∫ x, ξ x ∂(Q i₀) := integral_neg ξ
      dsimp only [lowerB]
      rw [hint_neg] at hneg
      linarith
    exact ⟨h_low, h_up⟩
  let S : Set Ω := {ω : Ω | ∃ l : ℝ, Tendsto (fun n ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l) ∧
    lowerB ≤ l ∧ l ≤ upperB}
  have hS_eq : S =
      {ω : Ω | ∃ l : ℝ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l)} ∩
        ({ω : Ω | lowerB ≤ limsupBirkhoffAvg T ξ ω} ∩
          {ω : Ω | limsupBirkhoffAvg T ξ ω ≤ upperB}) := by
    ext ω
    simp only [S, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, hl_low, hl_up⟩
      have hE : Tendsto (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop
          (𝓝 (l : EReal)) := EReal.tendsto_coe.mpr hl
      have hlim_eq : limsupBirkhoffAvg T ξ ω = l := by
        simp only [limsupBirkhoffAvg_apply, hE.limsup_eq, EReal.toReal_coe]
      exact ⟨⟨l, hl⟩, hlim_eq ▸ hl_low, hlim_eq ▸ hl_up⟩
    · rintro ⟨⟨l, hl⟩, hlow, hup⟩
      have hE : Tendsto (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop
          (𝓝 (l : EReal)) := EReal.tendsto_coe.mpr hl
      have hlim_eq : limsupBirkhoffAvg T ξ ω = l := by
        simp only [limsupBirkhoffAvg_apply, hE.limsup_eq, EReal.toReal_coe]
      exact ⟨l, hl, hlim_eq ▸ hlow, hlim_eq ▸ hup⟩
  have hstar_inv : Measurable[MeasurableSpace.invariants T] (limsupBirkhoffAvg T ξ) :=
    measurable_invariants_limsupBirkhoffAvg hT hξ_meas hξ_bdd
  have hS_inv : MeasurableSet[MeasurableSpace.invariants T] S := by
    rw [hS_eq]
    exact (measurableSet_invariants_birkhoffConverges hT hξ_meas hξ_bdd).inter
      ((measurableSet_le (mδ := MeasurableSpace.invariants T) measurable_const hstar_inv).inter
        (measurableSet_le (mδ := MeasurableSpace.invariants T) hstar_inv measurable_const))
  obtain ⟨P', hP', hP'_eq⟩ := exists_invariant_eq_on_invariants hcont hinv hP
  have hP'_prob := hP'.1.1
  have hae_P' : P' Sᶜ = 0 := by
    have hae_birkhoff :=
      hP'.2.ae_tendsto_birkhoffAverage_condExp (integrable_of_bounded hξ_meas hξ_bdd)
    have hae_part := condExp_invariants_ae_eq_ergodicPartition hne hprob hcont hinv herg
      hrange hD_inv hD_disj hD_univ hQ_one hP' hξ_meas hξ_bdd
    have hae_sub : ∀ᵐ ω ∂P', ω ∈ S := by
      filter_upwards [hae_birkhoff, hae_part] with ω hlim hce
      rw [hce] at hlim
      exact ⟨g ω, hlim, (hg_bounds ω).1, (hg_bounds ω).2⟩
    exact ae_iff.mp hae_sub
  have hP_null : P Sᶜ = 0 := by
    rw [← hP'_eq Sᶜ (invariants_compl_local hS_inv)]
    exact hae_P'
  exact ae_iff.mpr hP_null

private lemma upperExpectation_eq_sup'_of_range {T : Ω → Ω}
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q) (hcont : IsContinuousCapacity Pset)
    (hinv : IsTInvariantCapacity T Pset) (herg : IsTErgodicCapacity T Pset)
    {m : ℕ} {Q : Fin m → Measure Ω}
    (hrange : ergodicSubset T (credalCore Pset) = Set.range Q)
    (hm_ne : (Finset.univ : Finset (Fin m)).Nonempty)
    {f : Ω → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ M) :
    upperExpectation (invariantSubset T (credalCore Pset)) f =
      Finset.univ.sup' hm_ne (fun i : Fin m ↦ ∫ x, f x ∂(Q i)) := by
  let Θ₀ : Set (Measure Ω) := invariantSubset T (credalCore Pset)
  have hQ_mem : ∀ i, Q i ∈ ergodicSubset T (credalCore Pset) := fun i ↦ by
    rw [hrange]
    exact ⟨i, rfl⟩
  have hQ_inv : ∀ i, Q i ∈ Θ₀ := fun i ↦
    ergodicSubset_subset_invariantSubset T (credalCore Pset) (hQ_mem i)
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (hQ_mem i).1.1
  have hQ_int : ∀ i, Integrable f (Q i) := fun i ↦ by
    have := hQ_prob i
    exact integrable_of_bounded hf_meas hf_bdd
  have hΘ₀_ne : Θ₀.Nonempty := ⟨Q hm_ne.choose, hQ_inv hm_ne.choose⟩
  have hbdd_up : BddAbove ((fun R : Measure Ω ↦ ∫ ω, f ω ∂R) '' Θ₀) := ⟨M, by
    rintro _ ⟨R, hR, rfl⟩
    have := hR.1.1
    exact (le_abs_self _).trans
      (abs_integral_le_bound (integrable_of_bounded hf_meas hf_bdd) hf_bdd)⟩
  let Smax : ℝ := Finset.univ.sup' hm_ne (fun i : Fin m ↦ ∫ x, f x ∂(Q i))
  refine le_antisymm ?_ ?_
  · rw [upperExpectation_apply]
    refine csSup_le (hΘ₀_ne.image (fun R : Measure Ω ↦ ∫ ω, f ω ∂R)) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hP_ch : P ∈ convexHull ℝ≥0 (Set.range Q) := by
      rw [← hrange, ← invariantSubset_eq_convexHull_ergodicSubset hne hprob hcont hinv herg]
      exact hP
    obtain ⟨w, hw_sum, rfl⟩ := convexHull_range_measure Q hP_ch
    dsimp only
    rw [integral_sum_nnreal_measure Finset.univ w Q fun i _ ↦ hQ_int i]
    calc ∑ i : Fin m, (w i : ℝ) * ∫ x, f x ∂(Q i)
        ≤ ∑ i : Fin m, (w i : ℝ) * Smax := by
          gcongr with i _
          exact Finset.le_sup' (fun j : Fin m ↦ ∫ x, f x ∂(Q j)) (Finset.mem_univ i)
      _ = (∑ i : Fin m, (w i : ℝ)) * Smax := by rw [← Finset.sum_mul]
      _ = Smax := by
          have hw_r : ∑ i : Fin m, (w i : ℝ) = 1 := by exact_mod_cast hw_sum
          rw [hw_r, one_mul]
  · refine Finset.sup'_le hm_ne (fun i : Fin m ↦ ∫ x, f x ∂(Q i)) fun i _ ↦ ?_
    exact le_upperExpectation_of_mem hbdd_up (hQ_inv i)

private lemma choquetIntegral_eq_upperExpectation_of_invariant_ae {T : Ω → Ω}
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q) (hcont : IsContinuousCapacity Pset)
    (hinv : IsTInvariantCapacity T Pset) (herg : IsTErgodicCapacity T Pset)
    {m : ℕ} {Q : Fin m → Measure Ω}
    (hrange : ergodicSubset T (credalCore Pset) = Set.range Q)
    {f g : Ω → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ M)
    (hg_inv : Measurable[MeasurableSpace.invariants T] g) (hg_bdd : ∀ ω, |g ω| ≤ M)
    (hg_ae : ∀ i : Fin m, ∀ᵐ ω ∂(Q i), g ω = ∫ x, f x ∂(Q i)) :
    choquetIntegral (upperProb Pset) g =
      upperExpectation (invariantSubset T (credalCore Pset)) f := by
  have hM0 : 0 ≤ M := by
    by_cases hne_ω : Nonempty Ω
    · obtain ⟨ω⟩ := hne_ω; exact (abs_nonneg (f ω)).trans (hf_bdd ω)
    · obtain ⟨Q₀, hQ₀⟩ := hne
      have := hprob Q₀ hQ₀
      exact absurd (Measure.nonempty_of_neZero (μ := Q₀)) hne_ω
  have hV_empty : upperProb Pset ∅ = 0 := upperProb_empty Pset
  have hV_univ : upperProb Pset univ = 1 := upperProb_univ hne hprob
  have hV_mono : Monotone (upperProb Pset) := fun _ _ h ↦ upperProb_mono_set hne hprob h
  have hg_meas : Measurable g := hg_inv.mono (MeasurableSpace.invariants_le T) le_rfl
  let Θ₀ : Set (Measure Ω) := invariantSubset T (credalCore Pset)
  let E0 : ℝ := upperExpectation Θ₀ f
  have hQ_mem : ∀ i, Q i ∈ ergodicSubset T (credalCore Pset) := fun i ↦ by
    rw [hrange]
    exact ⟨i, rfl⟩
  have hQ_inv : ∀ i, Q i ∈ Θ₀ := fun i ↦
    ergodicSubset_subset_invariantSubset T (credalCore Pset) (hQ_mem i)
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (hQ_mem i).1.1
  have hQ_int : ∀ i, Integrable f (Q i) := fun i ↦ by
    have := hQ_prob i
    exact integrable_of_bounded hf_meas hf_bdd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hV_univ_pos : 0 < upperProb Pset univ := by rw [hV_univ]; exact zero_lt_one
    obtain ⟨P0, hP0, _⟩ := exists_invariant_eq_one_of_upperProb_pos hne hprob hcont hinv herg
      (MeasurableSpace.measurableSet_invariants.mpr ⟨MeasurableSet.univ, by simp⟩) hV_univ_pos
    have hP0_ch :=
      (invariantSubset_eq_convexHull_ergodicSubset hne hprob hcont hinv herg).subset hP0
    have hQ_empty : Set.range Q = ∅ := by
      ext x
      simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro i
      rw [hm_zero] at i
      exact i.elim0
    rw [hrange, hQ_empty, convexHull_empty] at hP0_ch
    exact hP0_ch
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hbdd_up : BddAbove ((fun R : Measure Ω ↦ ∫ ω, f ω ∂R) '' Θ₀) := ⟨M, by
    rintro _ ⟨R, hR, rfl⟩
    have := hR.1.1
    exact (le_abs_self _).trans
      (abs_integral_le_bound (integrable_of_bounded hf_meas hf_bdd) hf_bdd)⟩
  have hE0_eq_max : E0 = Finset.univ.sup' hm_ne (fun i : Fin m ↦ ∫ x, f x ∂(Q i)) :=
    upperExpectation_eq_sup'_of_range hne hprob hcont hinv herg hrange hm_ne hf_meas hf_bdd
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_mem_eq_sup' hm_ne fun i : Fin m ↦ ∫ x, f x ∂(Q i)
  have hE0_val : E0 = ∫ x, f x ∂(Q i_max) := hE0_eq_max.trans hi_max
  have hE0_abs : |E0| ≤ M := by
    rw [hE0_val]
    have := hQ_prob i_max
    exact abs_integral_le_bound (hQ_int i_max) hf_bdd
  have h_below : ∀ t : ℝ, t < E0 → upperProb Pset {ω | t ≤ g ω} = 1 := fun t ht ↦ by
    have hQi : Q i_max ∈ credalCore Pset := (hQ_mem i_max).1
    have := hQ_prob i_max
    have hmeas : MeasurableSet {ω | t ≤ g ω} := measurableSet_le measurable_const hg_meas
    have h_ae_mem : ∀ᵐ ω ∂(Q i_max), ω ∈ {ω | t ≤ g ω} := by
      filter_upwards [hg_ae i_max] with ω hω
      rw [hω, ← hE0_val]
      exact ht.le
    have h_compl0 : Q i_max {ω | t ≤ g ω}ᶜ = 0 := ae_iff.mp h_ae_mem
    have h_real1 : (Q i_max).real {ω | t ≤ g ω} = 1 := by
      have h1 : Q i_max {ω | t ≤ g ω} = 1 := (prob_compl_eq_zero_iff hmeas).mp h_compl0
      simp [measureReal_def, h1]
    exact le_antisymm (upperProb_le_one hne hprob _)
      (h_real1 ▸ hQi.2 {ω | t ≤ g ω} hmeas)
  have h_above : ∀ t : ℝ, E0 < t → upperProb Pset {ω | t ≤ g ω} = 0 := fun t ht ↦ by
    let A : Set Ω := {ω | t ≤ g ω}
    have hA_inv : MeasurableSet[MeasurableSpace.invariants T] A :=
      measurableSet_le measurable_const hg_inv
    have hQi_zero : ∀ i : Fin m, Q i A = 0 := fun i ↦ by
      have := hQ_prob i
      have hi_le : ∫ x, f x ∂(Q i) ≤ E0 := le_upperExpectation_of_mem hbdd_up (hQ_inv i)
      have hae_not : ∀ᵐ ω ∂(Q i), ω ∉ A := by
        filter_upwards [hg_ae i] with ω hω
        simp only [A, mem_ofPred_eq, not_le, hω]
        exact hi_le.trans_lt ht
      exact measure_eq_zero_iff_ae_notMem.mpr hae_not
    have h_inv_zero : ∀ P ∈ Θ₀, P A = 0 := fun P hP ↦ by
      have hP_ch : P ∈ convexHull ℝ≥0 (Set.range Q) := by
        rw [← hrange, ← invariantSubset_eq_convexHull_ergodicSubset hne hprob hcont hinv herg]
        exact hP
      obtain ⟨w, _, rfl⟩ := convexHull_range_measure Q hP_ch
      simp [smul_apply, hQi_zero]
    have h_all_zero : ∀ P ∈ Pset, P.real A = 0 := fun P hP ↦ by
      have hP_core : P ∈ credalCore Pset := subset_credalCore hprob hP
      obtain ⟨P', hP', hP'_eq⟩ := exists_invariant_eq_on_invariants hcont hinv hP_core
      have hPA : P A = 0 := (hP'_eq A hA_inv).symm.trans (h_inv_zero P' hP')
      simp [measureReal_def, hPA]
    refine le_antisymm ?_ (upperProb_nonneg hne hprob A)
    rw [upperProb_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (h_all_zero P hP).le
  have hC := choquetIntegral_eq_intervalIntegral_sub hV_empty hV_univ hV_mono hM0 hg_bdd
  have h1 : -M ≤ E0 := (abs_le.mp hE0_abs).1
  have h2 : E0 ≤ M := (abs_le.mp hE0_abs).2
  have h_le : -M ≤ M := h1.trans h2
  have h_ae_ind : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-M) M),
      upperProb Pset {ω | t ≤ g ω} = (Ioc (-M) E0).indicator (fun _ ↦ (1 : ℝ)) t := by
    have hsub : {t : ℝ | t = E0}ᶜ ⊆
        {t : ℝ | t ∈ Ioc (-M) M →
          upperProb Pset {ω | t ≤ g ω} = (Ioc (-M) E0).indicator (fun _ ↦ (1 : ℝ)) t} := by
      intro t ht htm
      have ht_ne : t ≠ E0 := ht
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · have hmem : t ∈ Ioc (-M) E0 := ⟨htm.1, hlt.le⟩
        rw [h_below t hlt, indicator_of_mem hmem]
      · have hnmem : t ∉ Ioc (-M) E0 := fun h ↦ hgt.not_ge h.2
        rw [h_above t hgt, indicator_of_notMem hnmem]
    have hae_all : ∀ᵐ t : ℝ, t ∈ Ioc (-M) M →
        upperProb Pset {ω | t ≤ g ω} = (Ioc (-M) E0).indicator (fun _ ↦ (1 : ℝ)) t :=
      mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton E0)) hsub
    exact (ae_restrict_iff' measurableSet_Ioc).mpr hae_all
  have hint_eq : ∫ t in (-M)..M, upperProb Pset {ω | t ≤ g ω} = E0 + M := by
    rw [intervalIntegral.integral_of_le h_le]
    have hcongr : ∫ t in Ioc (-M) M, upperProb Pset {ω | t ≤ g ω} =
        ∫ t in Ioc (-M) M, (Ioc (-M) E0).indicator (fun _ ↦ (1 : ℝ)) t :=
      integral_congr_ae h_ae_ind
    rw [hcongr, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_right h2,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le h1]
    ring
  rw [hC, hint_eq]
  ring

/-- For any continuous, $T$-invariant, $T$-ergodic upper probability `upperProb Pset` and bounded
measurable `ξ`, the Choquet integral of `ξ^* = limsupBirkhoffAvg T ξ` equals
`upperExpectation (invariantSubset T (credalCore Pset)) ξ` identically. -/
theorem choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    choquetIntegral (upperProb Pset) (limsupBirkhoffAvg T ξ) =
      upperExpectation (invariantSubset T (credalCore Pset)) ξ := by
  have hT := hinv.1
  obtain ⟨m, Q, _, hrange, _, _, _, _, _⟩ :=
    exists_invariant_partition_of_ergodicSubset hne hprob hcont hinv herg
  have hQ_mem : ∀ i, Q i ∈ ergodicSubset T (credalCore Pset) := fun i ↦ by
    rw [hrange]
    exact ⟨i, rfl⟩
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (hQ_mem i).1.1
  have hQ_erg : ∀ i, Ergodic T (Q i) := fun i ↦ (hQ_mem i).2
  have hQ_int : ∀ i, Integrable ξ (Q i) := fun i ↦ by
    have := hQ_prob i
    exact integrable_of_bounded hξ_meas hξ_bdd
  have hQ_ae_star : ∀ i : Fin m, ∀ᵐ ω ∂(Q i), limsupBirkhoffAvg T ξ ω = ∫ x, ξ x ∂(Q i) :=
    fun i ↦ by
      have := hQ_prob i
      filter_upwards [(hQ_erg i).ae_tendsto_birkhoffAverage_integral (hQ_int i)] with ω hω
      have hE : Tendsto (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop
          (𝓝 ((∫ x, ξ x ∂(Q i) : ℝ) : EReal)) := EReal.tendsto_coe.mpr hω
      simp only [limsupBirkhoffAvg_apply, hE.limsup_eq, EReal.toReal_coe]
  exact choquetIntegral_eq_upperExpectation_of_invariant_ae hne hprob hcont hinv herg hrange
    hξ_meas hξ_bdd (measurable_invariants_limsupBirkhoffAvg hT hξ_meas hξ_bdd)
    (limsupBirkhoffAvg_abs_le hξ_bdd) hQ_ae_star

/-- For any continuous, $T$-invariant, $T$-ergodic upper probability `upperProb Pset` and bounded
measurable `ξ`, the Choquet integral of `-ξ^*` equals `upperExpectation Θ₀ (-ξ)` identically (so
`-C_V[-ξ^*] = -𝔼⁰[-ξ]`). -/
theorem choquetIntegral_neg_limsupBirkhoffAvg_eq_upperExpectation_neg
    {T : Ω → Ω} {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q) (hcont : IsContinuousCapacity Pset)
    (hinv : IsTInvariantCapacity T Pset) (herg : IsTErgodicCapacity T Pset)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    choquetIntegral (upperProb Pset) (fun ω ↦ -limsupBirkhoffAvg T ξ ω) =
      upperExpectation (invariantSubset T (credalCore Pset)) (-ξ) := by
  have hT := hinv.1
  obtain ⟨m, Q, _, hrange, _, _, _, _, _⟩ :=
    exists_invariant_partition_of_ergodicSubset hne hprob hcont hinv herg
  have hQ_mem : ∀ i, Q i ∈ ergodicSubset T (credalCore Pset) := fun i ↦ by
    rw [hrange]
    exact ⟨i, rfl⟩
  have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ (hQ_mem i).1.1
  have hQ_erg : ∀ i, Ergodic T (Q i) := fun i ↦ (hQ_mem i).2
  have hQ_int : ∀ i, Integrable ξ (Q i) := fun i ↦ by
    have := hQ_prob i
    exact integrable_of_bounded hξ_meas hξ_bdd
  have hQ_ae_neg_star : ∀ i : Fin m,
      ∀ᵐ ω ∂(Q i), -limsupBirkhoffAvg T ξ ω = ∫ x, (-ξ) x ∂(Q i) := fun i ↦ by
    have := hQ_prob i
    filter_upwards [(hQ_erg i).ae_tendsto_birkhoffAverage_integral (hQ_int i)] with ω hω
    have hE : Tendsto (fun n : ℕ ↦ ((birkhoffAverage ℝ T ξ n ω : ℝ) : EReal)) atTop
        (𝓝 ((∫ x, ξ x ∂(Q i) : ℝ) : EReal)) := EReal.tendsto_coe.mpr hω
    have hstar : limsupBirkhoffAvg T ξ ω = ∫ x, ξ x ∂(Q i) := by
      simp only [limsupBirkhoffAvg_apply, hE.limsup_eq, EReal.toReal_coe]
    rw [hstar, Pi.neg_def, integral_neg ξ]
  exact choquetIntegral_eq_upperExpectation_of_invariant_ae hne hprob hcont hinv herg hrange
    hξ_meas.neg (fun ω ↦ by simpa [abs_neg] using hξ_bdd ω)
    (measurable_invariants_limsupBirkhoffAvg hT hξ_meas hξ_bdd).neg
    (fun ω ↦ by simpa [abs_neg] using limsupBirkhoffAvg_abs_le hξ_bdd ω)
    hQ_ae_neg_star

/-- For a continuous $T$-invariant $T$-ergodic upper probability `upperProb Pset`, every
probability measure `P ∈ credalCore Pset`, and every bounded measurable random variable `ξ`, the
Birkhoff averages converge `P`-a.s. to a limit bounded between the Choquet integrals
`-choquetIntegral (upperProb Pset) (-ξ^*)` and `choquetIntegral (upperProb Pset) ξ^*`. -/
theorem ae_tendsto_birkhoffAverage_choquetBounds {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) {P : Measure Ω} (hP : P ∈ credalCore Pset)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) {M : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ M) :
    ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ξ n ω) atTop (𝓝 l) ∧
        -choquetIntegral (upperProb Pset) (fun ω' ↦ -limsupBirkhoffAvg T ξ ω') ≤ l ∧
        l ≤ choquetIntegral (upperProb Pset) (limsupBirkhoffAvg T ξ) := by
  have hlow := choquetIntegral_neg_limsupBirkhoffAvg_eq_upperExpectation_neg
    hne hprob hcont hinv herg hξ_meas hξ_bdd
  have hup := choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation
    hne hprob hcont hinv herg hξ_meas hξ_bdd
  filter_upwards [ae_tendsto_birkhoffAverage_bounds hne hprob hcont hinv herg hP hξ_meas hξ_bdd]
    with ω ⟨l, hlim, h1, h2⟩
  exact ⟨l, hlim, (congrArg Neg.neg hlow).trans_le h1, h2.trans_eq hup.symm⟩

end ErgodicTheoremAndComparison

end Papers.arxiv_2303_02541
