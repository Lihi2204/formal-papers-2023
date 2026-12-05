/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Mohammad Taha Toghani,
   César A. Uribe, Anastasios Kyrillidis, "Adaptive Federated Learning with Auto-Tuned Clients",
   arXiv:2306.11201 (v1), https://arxiv.org/abs/2306.11201. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11201.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Pointwise One-Round Decomposition and Uniform Client Sampling for DELTA-SGD

This module formalizes the client-subset sampling identities and pointwise one-round drift,
heterogeneity, and curvature bounds underlying the nonconvex convergence analysis of $\Delta$-SGD
in Kim, Toghani, Uribe, and Kyrillidis, *"Adaptive Federated Learning with Auto-Tuned Clients"*
(`arXiv:2306.11201v1`), under standard Lean axioms.

## Main declarations

* `avgClientSteps`, `mul_le_avgClientSteps`, `avgClientSteps_le_mul`,
  `le_avgClientSteps_of_zero_le`: average effective step-size sum across clients and inner steps.
* `avg_powersetCard_avg_eq`, `avg_powersetCard_norm_avg_sq_le`, `integral_powersetCard_avg_eq`,
  `integral_powersetCard_norm_avg_sq_le`: combinatorial and measure-theoretic expectation and
  second-moment inequalities for uniform sampling of `s`-element client subsets.
* `norm_sum_range_smul_sq_le`, `norm_localDrift_sq_le`, `norm_clientUpdate_sq_le`,
  `inner_avgClientSteps_decomp`, `sum_eta_mul_gradDiff_sq_le`: pointwise bounds for local drift,
  client updates, and the inner-product decomposition under `ρ < 1` avoiding division by random
  effective step sums.

## Source correspondence

From `adaptive-FL-ICLR2024.tex` (`arXiv:2306.11201v1`):
* `\label{alg:dist-adap-gd}` (client subset sampling and local inner steps):
  `avgClientSteps`, `avg_powersetCard_avg_eq`, `avg_powersetCard_norm_avg_sq_le`,
  `integral_powersetCard_avg_eq`, `integral_powersetCard_norm_avg_sq_le`.
* `\label{sec:proof-alg1}`, `\label{eq:nonconvex-2}`–`\label{eq:nonconvex-16}`:
  `norm_localDrift_sq_le`, `norm_clientUpdate_sq_le`, `inner_avgClientSteps_decomp`,
  `sum_eta_mul_gradDiff_sq_le`.

## Formalization Notes

In `\label{sec:proof-alg1}` (`\label{eq:nonconvex-4}`–`\label{eq:nonconvex-7}`), the random
quantity $D_t = \frac{1}{m}\sum_{i=1}^m \sum_{k=0}^{K-1} \eta_{t,k}^i$ is pulled out of
expectation, and `\label{eq:nonconvex-18}` requires $\rho < 1$ rather than $\rho = \mathcal{O}(1)$.
Here `inner_avgClientSteps_decomp` decomposes the inner product pointwise using Cauchy–Schwarz and
scaled Young's inequality with parameter $1 - \sqrt{\rho} > 0$, keeping $D_t$ un-divided inside the
expectation (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_11201

/-! ### Average effective step-size sum -/

section AvgClientSteps

variable {ι : Type*} [Fintype ι]

/-- Average across all clients of the cumulative local step size over `K` inner steps. -/
def avgClientSteps (η : ι → ℕ → ℝ) (K : ℕ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ k ∈ Finset.range K, η i k

/-- Definitional unfolding of `avgClientSteps`. -/
theorem avgClientSteps_def (η : ι → ℕ → ℝ) (K : ℕ) :
    avgClientSteps η K = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ k ∈ Finset.range K, η i k := by
  unfold avgClientSteps; rfl

/-- Evaluation of `avgClientSteps`. -/
@[simp, grind =]
theorem avgClientSteps_apply (η : ι → ℕ → ℝ) (K : ℕ) :
    avgClientSteps η K = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ k ∈ Finset.range K, η i k := by
  unfold avgClientSteps; rfl

/-- Nonnegativity of `avgClientSteps` when all local step sizes are nonnegative. -/
theorem avgClientSteps_nonneg {η : ι → ℕ → ℝ} {K : ℕ}
    (hη : ∀ i, ∀ k ∈ Finset.range K, 0 ≤ η i k) : 0 ≤ avgClientSteps η K := by
  rw [avgClientSteps_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k hk ↦ hη i k hk)

/-- Uniform lower bound `ηmin * K ≤ avgClientSteps η K`. -/
theorem mul_le_avgClientSteps [Nonempty ι] {η : ι → ℕ → ℝ} {K : ℕ} {ηmin : ℝ}
    (hη : ∀ i, ∀ k ∈ Finset.range K, ηmin ≤ η i k) : ηmin * (K : ℝ) ≤ avgClientSteps η K := by
  rw [avgClientSteps_apply]
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := (by simp [Finset.sum_const, Finset.card_range]; ring :
      (Fintype.card ι : ℝ) * (ηmin * (K : ℝ)) = ∑ _i : ι, ∑ _k ∈ Finset.range K, ηmin).trans_le
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k hk ↦ hη i k hk)
  exact (by field_simp [hm.ne'] :
    ηmin * (K : ℝ) = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (ηmin * (K : ℝ)))).trans_le
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm.le))

/-- Uniform upper bound `avgClientSteps η K ≤ ηmax * K`. -/
theorem avgClientSteps_le_mul [Nonempty ι] {η : ι → ℕ → ℝ} {K : ℕ} {ηmax : ℝ}
    (hη : ∀ i, ∀ k ∈ Finset.range K, η i k ≤ ηmax) : avgClientSteps η K ≤ ηmax * (K : ℝ) := by
  rw [avgClientSteps_apply]
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k hk ↦ hη i k hk).trans_eq
    (by simp [Finset.sum_const, Finset.card_range]; ring :
      ∑ _i : ι, ∑ _k ∈ Finset.range K, ηmax = (Fintype.card ι : ℝ) * (ηmax * (K : ℝ)))
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm.le)).trans_eq (by field_simp [hm.ne'])

/-- Initial-step lower bound `η₀ ≤ avgClientSteps η K` when `0 < K`. -/
theorem le_avgClientSteps_of_zero_le [Nonempty ι] {η : ι → ℕ → ℝ} {K : ℕ} {η₀ : ℝ}
    (hK : 0 < K) (h0 : ∀ i, η₀ ≤ η i 0) (hnn : ∀ i, ∀ k ∈ Finset.range K, 0 ≤ η i k) :
    η₀ ≤ avgClientSteps η K := by
  rw [avgClientSteps_apply]
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := (by simp : (Fintype.card ι : ℝ) * η₀ = ∑ _i : ι, η₀).trans_le
    ((Finset.sum_le_sum fun i _ ↦ h0 i).trans (Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun k hk ↦ hnn i k hk) (Finset.mem_range.mpr hK)))
  exact (by field_simp [hm.ne'] :
    η₀ = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * η₀)).trans_le
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm.le))

end AvgClientSteps

/-! ### Uniform client-subset sampling (`Finset.powersetCard`) -/

section ClientSampling

private lemma card_powersetCard_filter_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 0 < s) (i : ι) :
    (((Finset.univ : Finset ι).powersetCard s).filter (i ∈ ·)).card =
      (Fintype.card ι - 1).choose (s - 1) := by
  have hbij : (((Finset.univ : Finset ι).powersetCard s).filter (i ∈ ·)).card =
      (((Finset.univ : Finset ι).erase i).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
        by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq; rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT; rw [Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hT.1 hi)).1 rfl
      refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiT, hT.2,
        Nat.sub_add_cancel hs]⟩, Finset.mem_insert_self i T⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- Uniform subset-average identity over all `s`-element subsets. -/
theorem avg_powersetCard_avg_eq {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι) (v : ι → E) :
    (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹ •
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, (s : ℝ)⁻¹ • ∑ i ∈ S, v i =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i := by
  classical
  have hm : 0 < Fintype.card ι := lt_of_lt_of_le hs hsc
  have hchoose_eq : Fintype.card ι * (Fintype.card ι - 1).choose (s - 1) =
      (Fintype.card ι).choose s * s := by
    simpa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hs] using
      Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (s - 1)
  have hswap : ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, ∑ i ∈ S, v i =
      ∑ i : ι, ((Fintype.card ι - 1).choose (s - 1) : ℝ) • v i := by
    calc ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, ∑ i ∈ S, v i
        = ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, ∑ i : ι, (if i ∈ S then v i else 0) :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [← Finset.sum_filter,
              show (Finset.univ : Finset ι).filter (· ∈ S) = S by ext; simp]
      _ = ∑ i : ι, ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, (if i ∈ S then v i else 0) :=
          Finset.sum_comm
      _ = ∑ i : ι, ((Fintype.card ι - 1).choose (s - 1) : ℝ) • v i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter (p := fun S ↦ i ∈ S), Finset.sum_const,
              ← Nat.cast_smul_eq_nsmul ℝ, card_powersetCard_filter_mem hs i]
  rw [← Finset.smul_sum, hswap, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1
  have hm0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hc0 : ((Fintype.card ι).choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsc).ne'
  have hchooseR : (Fintype.card ι : ℝ) * ((Fintype.card ι - 1).choose (s - 1) : ℝ) =
      ((Fintype.card ι).choose s : ℝ) * (s : ℝ) := by exact_mod_cast hchoose_eq
  rw [Finset.card_powersetCard, Finset.card_univ]; field_simp [hm0, hs0, hc0]; linarith [hchooseR]

/-- Subset-sampling second-moment inequality over all `s`-element subsets. -/
theorem avg_powersetCard_norm_avg_sq_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [Module ℝ E] [NormSMulClass ℝ E] {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι) (v : ι → E) :
    (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, ‖(s : ℝ)⁻¹ • ∑ i ∈ S, v i‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2 := by
  have havg := avg_powersetCard_avg_eq (E := ℝ) hs hsc (fun i ↦ ‖v i‖ ^ 2)
  simp only [smul_eq_mul] at havg
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ by
    simpa [(Finset.mem_powersetCard.mp hS).2] using norm_avg_sq_le_avg_norm_sq S v)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq havg

private lemma comap_top_le_of_singleton {Ω α : Type*} [Finite α] [m0 : MeasurableSpace Ω]
    {f : Ω → α} (hf : ∀ a : α, MeasurableSet (f ⁻¹' {a})) :
    MeasurableSpace.comap f (⊤ : MeasurableSpace α) ≤ m0 := by
  rintro s ⟨U, _, rfl⟩
  rw [show f ⁻¹' U = ⋃ a ∈ U, f ⁻¹' {a} by ext ω; simp]
  exact (Set.toFinite U).measurableSet_biUnion fun a _ ↦ hf a

private lemma setIntegral_eq_measureReal_smul_of_indep {Ω F : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hm₁ : m₁ ≤ m0) (hm₂ : m₂ ≤ m0) (hind : Indep m₁ m₂ μ)
    {s : Set Ω} (hs : MeasurableSet[m₁] s) {f : Ω → F} (hf : AEStronglyMeasurable[m₂] f μ)
    (hfint : Integrable f μ) : ∫ ω in s, f ω ∂μ = μ.real s • ∫ ω, f ω ∂μ := by
  have hfg : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  have hcond : μ[hf.mk f | m₁] =ᵐ[μ] fun _ ↦ ∫ ω, hf.mk f ω ∂μ :=
    MeasureTheory.condExp_indep_eq hm₂ hm₁ hf.stronglyMeasurable_mk hind.symm
  rw [setIntegral_congr_ae (hm₁ _ hs) (hfg.mono fun _ h _ ↦ h),
    ← setIntegral_condExp hm₁ (hfint.congr hfg) hs,
    setIntegral_congr_ae (hm₁ _ hs) (hcond.mono fun _ h _ ↦ h), setIntegral_const,
    integral_congr_ae hfg.symm]

private lemma integral_powersetCard_sum {ι Ω F : Type*} [Fintype ι] {ℋ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {s : ℕ} {act : Ω → Finset ι}
    (hact_mem : ∀ ω, act ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ S : Finset ι, MeasurableSet (act ⁻¹' {S}))
    (hact_unif : ∀ S ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act ⁻¹' {S}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℋ : ℋ ≤ m0) (hind : Indep (MeasurableSpace.comap act (⊤ : MeasurableSpace (Finset ι))) ℋ μ)
    {φ : Ω → Finset ι → F} (hφ_meas : ∀ S : Finset ι, AEStronglyMeasurable[ℋ] (φ · S) μ)
    (hφ_int : ∀ S ∈ (Finset.univ : Finset ι).powersetCard s, Integrable (φ · S) μ) :
    ∫ ω, φ ω (act ω) ∂μ = ∫ ω, (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹ •
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard s, φ ω S ∂μ := by
  let P := (Finset.univ : Finset ι).powersetCard s
  have hmAct := comap_top_le_of_singleton hact_meas
  have hdecomp : ∀ ω, φ ω (act ω) = ∑ S ∈ P, (act ⁻¹' {S}).indicator (φ · S) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (act ω)
      (fun S _ hne ↦ by rw [Set.indicator_of_notMem]; simp [hne.symm])
      (fun habs ↦ absurd (hact_mem ω) habs), Set.indicator_of_mem rfl]
  simp_rw [hdecomp]
  rw [integral_finsetSum P fun S hS ↦ (hφ_int S hS).indicator (hact_meas S),
    Finset.sum_congr rfl fun S hS ↦ by
      rw [integral_indicator (hact_meas S), setIntegral_eq_measureReal_smul_of_indep hmAct hℋ hind
        ⟨{S}, trivial, rfl⟩ (hφ_meas S) (hφ_int S hS), hact_unif S hS],
    ← Finset.smul_sum, ← integral_finsetSum P hφ_int, ← integral_smul]

private lemma aestronglyMeasurable_sub_sum {α Ω F : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset α) {f : α → Ω → F}
    (hf : ∀ a ∈ s, AEStronglyMeasurable[m] (f a) μ) :
    AEStronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Expectation of a uniform random `s`-subset client average reduces to the full-client average
whenever `act` is uniformly distributed on `powersetCard s univ` and independent of `ℋ`. -/
theorem integral_powersetCard_avg_eq {ι Ω F : Type*} [Fintype ι] {ℋ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι)
    {act : Ω → Finset ι} (hact_mem : ∀ ω, act ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ S : Finset ι, MeasurableSet (act ⁻¹' {S}))
    (hact_unif : ∀ S ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act ⁻¹' {S}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℋ : ℋ ≤ m0) (hind : Indep (MeasurableSpace.comap act (⊤ : MeasurableSpace (Finset ι))) ℋ μ)
    {u : Ω → ι → F} (hu_meas : ∀ i, AEStronglyMeasurable[ℋ] (u · i) μ)
    (hu_int : ∀ i, Integrable (u · i) μ) :
    ∫ ω, ((act ω).card : ℝ)⁻¹ • ∑ i ∈ act ω, u ω i ∂μ =
      ∫ ω, (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, u ω i ∂μ := by
  rw [show (fun ω ↦ ((act ω).card : ℝ)⁻¹ • ∑ i ∈ act ω, u ω i) =
      fun ω ↦ (s : ℝ)⁻¹ • ∑ i ∈ act ω, u ω i by
      ext ω; rw [(Finset.mem_powersetCard.mp (hact_mem ω)).2],
    integral_powersetCard_sum (φ := fun ω S ↦ (s : ℝ)⁻¹ • ∑ i ∈ S, u ω i)
      hact_mem hact_meas hact_unif hℋ hind
      (fun S ↦ (aestronglyMeasurable_sub_sum S fun i _ ↦ hu_meas i).fun_const_smul (s : ℝ)⁻¹)
      (fun S _ ↦ (integrable_finsetSum S fun i _ ↦ hu_int i).smul _)]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun ω ↦ avg_powersetCard_avg_eq hs hsc (u ω))

/-- Second-moment inequality for a uniform random `s`-subset client average. -/
theorem integral_powersetCard_norm_avg_sq_le {ι Ω E : Type*} [Fintype ι] {ℋ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι) {act : Ω → Finset ι}
    (hact_mem : ∀ ω, act ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ S : Finset ι, MeasurableSet (act ⁻¹' {S}))
    (hact_unif : ∀ S ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act ⁻¹' {S}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℋ : ℋ ≤ m0) (hind : Indep (MeasurableSpace.comap act (⊤ : MeasurableSpace (Finset ι))) ℋ μ)
    {w : Ω → ι → E} (hw_meas : ∀ i, AEStronglyMeasurable[ℋ] (w · i) μ)
    (hw_sq_int : ∀ i, Integrable (fun ω ↦ ‖w ω i‖ ^ 2) μ) :
    ∫ ω, ‖((act ω).card : ℝ)⁻¹ • ∑ i ∈ act ω, w ω i‖ ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, ‖w ω i‖ ^ 2 ∂μ := by
  let P := (Finset.univ : Finset ι).powersetCard s
  let v : Ω → Finset ι → ℝ := fun ω S ↦ ‖(s : ℝ)⁻¹ • ∑ i ∈ S, w ω i‖ ^ 2
  have hv_meas : ∀ S : Finset ι, AEStronglyMeasurable[ℋ] (v · S) μ := fun S ↦
    (Continuous.pow continuous_norm 2).comp_aestronglyMeasurable
      ((aestronglyMeasurable_sub_sum S fun i _ ↦ hw_meas i).fun_const_smul (s : ℝ)⁻¹)
  have hv_int : ∀ S ∈ P, Integrable (v · S) μ := fun S hS ↦
    Integrable.mono' ((integrable_finsetSum S fun i _ ↦ hw_sq_int i).const_mul (s : ℝ)⁻¹)
      ((hv_meas S).mono hℋ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa [v, (Finset.mem_powersetCard.mp hS).2] using norm_avg_sq_le_avg_norm_sq S (w ω))
  rw [show (fun ω ↦ ‖((act ω).card : ℝ)⁻¹ • ∑ i ∈ act ω, w ω i‖ ^ 2) = fun ω ↦ v ω (act ω) by
      ext ω; simp [v, (Finset.mem_powersetCard.mp (hact_mem ω)).2],
    integral_powersetCard_sum hact_mem hact_meas hact_unif hℋ hind hv_meas hv_int]
  simp only [smul_eq_mul]
  exact (integral_mono ((integrable_finsetSum P hv_int).const_mul (P.card : ℝ)⁻¹)
    ((integrable_finsetSum Finset.univ fun i _ ↦ hw_sq_int i).const_mul (Fintype.card ι : ℝ)⁻¹)
    fun ω ↦ avg_powersetCard_norm_avg_sq_le hs hsc (w ω)).trans_eq
    (by rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hw_sq_int i])

end ClientSampling

/-! ### Pointwise one-round descent decomposition -/

section PointwiseDescent

private lemma norm_add2_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sum_sq_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 2))) (v := ![a, b])
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] at h; simpa [mul_add] using h

private lemma norm_add4_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := norm_add2_sq_le (a + b) (c + d); have h2 := norm_add2_sq_le a b
  have h3 := norm_add2_sq_le c d; rw [add_assoc]; linarith

/-- Squared norm bound for a step-size-weighted prefix sum over `Finset.range k` (`k ≤ K`). -/
theorem norm_sum_range_smul_sq_le {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [NormSMulClass ℝ E] {η : ℕ → ℝ} {v : ℕ → E} {k K : ℕ} (hk : k ≤ K) {ηmax : ℝ}
    (hη_nn : ∀ l ∈ Finset.range K, 0 ≤ η l) (hη_le : ∀ l ∈ Finset.range K, η l ≤ ηmax) :
    ‖∑ l ∈ Finset.range k, η l • v l‖ ^ 2 ≤
      (K : ℝ) * ηmax ^ 2 * ∑ l ∈ Finset.range K, ‖v l‖ ^ 2 := by
  have hcs := norm_sum_sq_le_card_mul_sum_sq (Finset.range k) (fun l ↦ η l • v l)
  rw [Finset.card_range] at hcs
  have hsub :
      ∑ l ∈ Finset.range k, ‖η l • v l‖ ^ 2 ≤ ηmax ^ 2 * ∑ l ∈ Finset.range K, ‖v l‖ ^ 2 :=
    ((Finset.sum_le_sum fun l hl ↦ by
      have hlK := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hl) hk)
      rw [norm_smul, Real.norm_of_nonneg (hη_nn l hlK), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hη_nn l hlK) (hη_le l hlK) 2) (sq_nonneg ‖v l‖) :
      ∑ l ∈ Finset.range k, ‖η l • v l‖ ^ 2 ≤ ∑ l ∈ Finset.range k, ηmax ^ 2 * ‖v l‖ ^ 2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by rw [← Finset.mul_sum])
  exact hcs.trans ((mul_le_mul (Nat.cast_le.mpr hk) hsub
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Pointwise bound on squared local drift `‖xLoc i k - x‖ ^ 2` for `k ≤ K`. -/
theorem norm_localDrift_sq_le {ι E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [NormSMulClass ℝ E] {g : ι → E → E} {G : ℝ} (hg : HasBoundedGrad G g) {x : E}
    {xLoc gStoc : ι → ℕ → E} {η : ι → ℕ → ℝ} {K : ℕ} {ηmax : ℝ}
    (hstep : ∀ i, ∀ k < K, xLoc i (k + 1) = xLoc i k - η i k • gStoc i k)
    (hinit : ∀ i, xLoc i 0 = x) (hη_nn : ∀ i, ∀ k ∈ Finset.range K, 0 ≤ η i k)
    (hη_le : ∀ i, ∀ k ∈ Finset.range K, η i k ≤ ηmax) (i : ι) {k : ℕ} (hk : k ≤ K) :
    ‖xLoc i k - x‖ ^ 2 ≤ 2 * (K : ℝ) * ηmax ^ 2 *
      ∑ l ∈ Finset.range K, (‖gStoc i l - g i (xLoc i l)‖ ^ 2 + G ^ 2) := by
  have htel : xLoc i k - x = -∑ l ∈ Finset.range k, η i l • gStoc i l := by
    induction k with
    | zero => simp [hinit i]
    | succ m ih =>
      have hmK := lt_of_lt_of_le (Nat.lt_succ_self m) hk
      rw [hstep i m hmK, Finset.sum_range_succ, sub_right_comm, ih (Nat.le_of_lt hmK)]; abel
  have hsplit : ∑ l ∈ Finset.range k, η i l • gStoc i l =
      (∑ l ∈ Finset.range k, η i l • (gStoc i l - g i (xLoc i l))) +
        ∑ l ∈ Finset.range k, η i l • g i (xLoc i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← smul_add, sub_add_cancel]
  have hb1 := norm_sum_range_smul_sq_le (v := fun l ↦ gStoc i l - g i (xLoc i l))
    hk (hη_nn i) (hη_le i)
  have hb2 := (norm_sum_range_smul_sq_le (v := fun l ↦ g i (xLoc i l))
    hk (hη_nn i) (hη_le i)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
      pow_le_pow_left₀ (norm_nonneg _) ((hasBoundedGrad_iff G g).mp hg i (xLoc i l)) 2)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  rw [htel, norm_neg, hsplit]
  exact (norm_add2_sq_le _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left hb1 zero_le_two)
    (mul_le_mul_of_nonneg_left hb2 zero_le_two)).trans_eq (by rw [Finset.sum_add_distrib]; ring))

/-- Pointwise bound on the squared client update `‖∑ k < K, η i k • gStoc i k‖ ^ 2`. -/
theorem norm_clientUpdate_sq_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ι → E → ℝ} {g : ι → E → E} {S : Set E} {Ltilde G ρ : ℝ}
    (hsmooth : ∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde (f i) (g i) S)
    (hg : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) {x : E} (hx : x ∈ S) {xLoc gStoc : ι → ℕ → E}
    {η : ι → ℕ → ℝ} {K : ℕ} {ηmax : ℝ} (hxLoc : ∀ i, ∀ k ∈ Finset.range K, xLoc i k ∈ S)
    (hstep : ∀ i, ∀ k < K, xLoc i (k + 1) = xLoc i k - η i k • gStoc i k)
    (hinit : ∀ i, xLoc i 0 = x) (hη_nn : ∀ i, ∀ k ∈ Finset.range K, 0 ≤ η i k)
    (hη_le : ∀ i, ∀ k ∈ Finset.range K, η i k ≤ ηmax) (i : ι) :
    ‖∑ k ∈ Finset.range K, η i k • gStoc i k‖ ^ 2 ≤
      4 * (K : ℝ) * ηmax ^ 2 * ∑ k ∈ Finset.range K, ‖gStoc i k - g i (xLoc i k)‖ ^ 2 +
        8 * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 4 *
          ∑ l ∈ Finset.range K, (‖gStoc i l - g i (xLoc i l)‖ ^ 2 + G ^ 2) +
        4 * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 * ‖avgGrad g x‖ ^ 2 := by
  have hsplit : ∑ k ∈ Finset.range K, η i k • gStoc i k =
      (∑ k ∈ Finset.range K, η i k • (gStoc i k - g i (xLoc i k))) +
        (∑ k ∈ Finset.range K, η i k • (g i (xLoc i k) - g i x)) +
        (∑ k ∈ Finset.range K, η i k • (g i x - avgGrad g x)) +
        ∑ k ∈ Finset.range K, η i k • avgGrad g x := by
    simp only [← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; abel
  have hA3 := norm_sum_range_smul_sq_le (v := fun k ↦ gStoc i k - g i (xLoc i k))
    le_rfl (hη_nn i) (hη_le i)
  have hA4 : ‖∑ k ∈ Finset.range K, η i k • (g i (xLoc i k) - g i x)‖ ^ 2 ≤
      2 * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 4 *
        ∑ l ∈ Finset.range K, (‖gStoc i l - g i (xLoc i l)‖ ^ 2 + G ^ 2) := by
    have hsum : ∑ k ∈ Finset.range K, ‖g i (xLoc i k) - g i x‖ ^ 2 ≤
        2 * Ltilde ^ 2 * (K : ℝ) ^ 2 * ηmax ^ 2 *
          ∑ l ∈ Finset.range K, (‖gStoc i l - g i (xLoc i l)‖ ^ 2 + G ^ 2) :=
      (Finset.sum_le_sum fun k hk ↦ ((pow_le_pow_left₀ (norm_nonneg _)
        ((hsmooth i).lipschitz (hxLoc i k hk) hx) 2).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (norm_localDrift_sq_le hg hstep hinit hη_nn hη_le i
          (Finset.mem_range.mp hk).le) (sq_nonneg _))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    exact (norm_sum_range_smul_sq_le (v := fun k ↦ g i (xLoc i k) - g i x) le_rfl
      (hη_nn i) (hη_le i)).trans ((mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans_eq (by ring))
  have hA5 : ‖∑ k ∈ Finset.range K, η i k • (g i x - avgGrad g x)‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ηmax ^ 2 * ρ * ‖avgGrad g x‖ ^ 2 :=
    (norm_sum_range_smul_sq_le (v := fun _ ↦ g i x - avgGrad g x) le_rfl
      (hη_nn i) (hη_le i)).trans ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ ↦
        (hasBoundedHeterogeneity_iff ρ g).mp hhet i x).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans_eq (by ring))
  have hA6 : ‖∑ k ∈ Finset.range K, η i k • avgGrad g x‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ηmax ^ 2 * ‖avgGrad g x‖ ^ 2 := by
    have h := norm_sum_range_smul_sq_le (v := fun _ ↦ avgGrad g x) le_rfl (hη_nn i) (hη_le i)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h; exact h.trans_eq (by ring)
  rw [hsplit]
  exact (norm_add4_sq_le _ _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hA3 hA4) hA5) hA6) (by norm_num)).trans_eq (by ring))

/-- Pointwise inner-product decomposition for heterogeneous local gradients under `ρ < 1`,
avoiding division by the effective step sum `avgClientSteps η K`. -/
theorem inner_avgClientSteps_decomp {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ι → E → E} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hhet : HasBoundedHeterogeneity ρ g) (x : E) (xLoc : ι → ℕ → E) (η : ι → ℕ → ℝ) (K : ℕ)
    (hη : ∀ i, ∀ k ∈ Finset.range K, 0 ≤ η i k) :
    -⟪avgGrad g x, (Fintype.card ι : ℝ)⁻¹ • ∑ i, ∑ k ∈ Finset.range K, η i k • g i (xLoc i k)⟫ ≤
      -avgClientSteps η K * ((1 - Real.sqrt ρ) / 2) * ‖avgGrad g x‖ ^ 2 +
        (2 * (1 - Real.sqrt ρ))⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ∑ k ∈ Finset.range K, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2 := by
  have hc : 0 < 1 - Real.sqrt ρ := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hρ0 hρ1)
  let D := avgClientSteps η K; have hD_def : D = _ := avgClientSteps_apply η K
  have hlin : -⟪avgGrad g x, (Fintype.card ι : ℝ)⁻¹ •
        ∑ i, ∑ k ∈ Finset.range K, η i k • g i (xLoc i k)⟫ =
      -D * ‖avgGrad g x‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ k ∈ Finset.range K,
        η i k * (-⟪avgGrad g x, g i x - avgGrad g x⟫ +
          ⟪-avgGrad g x, g i (xLoc i k) - g i x⟫) := by
    rw [inner_smul_right, inner_sum]; simp_rw [inner_sum, real_inner_smul_right]
    have hsplit : ∀ i k, η i k * ⟪avgGrad g x, g i (xLoc i k)⟫ = η i k * ‖avgGrad g x‖ ^ 2 -
        η i k * (-⟪avgGrad g x, g i x - avgGrad g x⟫ + ⟪-avgGrad g x, g i (xLoc i k) - g i x⟫) :=
      fun i k ↦ by rw [inner_neg_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [hD_def]; ring
  have hhet_t : ∀ i, -⟪avgGrad g x, g i x - avgGrad g x⟫ ≤ Real.sqrt ρ * ‖avgGrad g x‖ ^ 2 :=
    fun i ↦ by
      have hcs := real_inner_le_norm (avgGrad g x) (-(g i x - avgGrad g x))
      rw [inner_neg_right, norm_neg] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left (hhet.norm_sub_le hρ0 i x)
        (norm_nonneg _)).trans_eq (by ring))
  have hyoung : ∀ i k, ⟪-avgGrad g x, g i (xLoc i k) - g i x⟫ ≤
      ((1 - Real.sqrt ρ) / 2) * ‖avgGrad g x‖ ^ 2 +
        (2 * (1 - Real.sqrt ρ))⁻¹ * ‖g i (xLoc i k) - g i x‖ ^ 2 := fun i k ↦ by
    simpa [norm_neg] using
      inner_le_half_mul_norm_sq_add hc (-avgGrad g x) (g i (xLoc i k) - g i x)
  have hinner : ∑ i, ∑ k ∈ Finset.range K,
        η i k * (-⟪avgGrad g x, g i x - avgGrad g x⟫ + ⟪-avgGrad g x, g i (xLoc i k) - g i x⟫) ≤
      (∑ i, ∑ k ∈ Finset.range K, η i k) *
          ((Real.sqrt ρ + (1 - Real.sqrt ρ) / 2) * ‖avgGrad g x‖ ^ 2) +
        (2 * (1 - Real.sqrt ρ))⁻¹ *
          ∑ i, ∑ k ∈ Finset.range K, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2 := by
    have hpt : ∀ i, ∀ k ∈ Finset.range K,
        η i k * (-⟪avgGrad g x, g i x - avgGrad g x⟫ + ⟪-avgGrad g x, g i (xLoc i k) - g i x⟫) ≤
          η i k * ((Real.sqrt ρ + (1 - Real.sqrt ρ) / 2) * ‖avgGrad g x‖ ^ 2 +
            (2 * (1 - Real.sqrt ρ))⁻¹ * ‖g i (xLoc i k) - g i x‖ ^ 2) := fun i k hk ↦
      mul_le_mul_of_nonneg_left (by linarith [hhet_t i, hyoung i k]) (hη i k hk)
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k hk ↦ hpt i k hk).trans_eq
      (by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        mul_left_comm (η _ _), ← Finset.mul_sum])
  have hsum_le := (mul_le_mul_of_nonneg_left hinner
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by rw [hD_def]; ring :
      (Fintype.card ι : ℝ)⁻¹ * ((∑ i, ∑ k ∈ Finset.range K, η i k) *
        ((Real.sqrt ρ + (1 - Real.sqrt ρ) / 2) * ‖avgGrad g x‖ ^ 2) +
        (2 * (1 - Real.sqrt ρ))⁻¹ *
          ∑ i, ∑ k ∈ Finset.range K, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2) =
      D * ((Real.sqrt ρ + (1 - Real.sqrt ρ) / 2) * ‖avgGrad g x‖ ^ 2) +
        (2 * (1 - Real.sqrt ρ))⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ∑ k ∈ Finset.range K, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2)
  linarith

/-- Pointwise bound on the drift remainder
`(2 * (1 - √ρ))⁻¹ * m⁻¹ * ∑ i, ∑ k, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2`. -/
theorem sum_eta_mul_gradDiff_sq_le {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ι → E → ℝ} {g : ι → E → E} {S : Set E} {Ltilde G ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsmooth : ∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde (f i) (g i) S)
    (hg : HasBoundedGrad G g) {x : E} (hx : x ∈ S) {xLoc gStoc : ι → ℕ → E} {η : ι → ℕ → ℝ}
    {K : ℕ} {ηmax : ℝ} (hxLoc : ∀ i, ∀ k ∈ Finset.range K, xLoc i k ∈ S)
    (hstep : ∀ i, ∀ k < K, xLoc i (k + 1) = xLoc i k - η i k • gStoc i k)
    (hinit : ∀ i, xLoc i 0 = x) (hη_nn : ∀ i, ∀ k ∈ Finset.range K, 0 ≤ η i k)
    (hη_le : ∀ i, ∀ k ∈ Finset.range K, η i k ≤ ηmax) :
    (2 * (1 - Real.sqrt ρ))⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, ∑ k ∈ Finset.range K, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2 ≤
      (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 2 * ηmax ^ 3 * (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, ∑ l ∈ Finset.range K, (‖gStoc i l - g i (xLoc i l)‖ ^ 2 + G ^ 2) := by
  by_cases hK : K = 0
  · subst hK; simp
  have hc : 0 < 1 - Real.sqrt ρ := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hρ0 hρ1)
  have hηmax_nn : 0 ≤ ηmax :=
    (hη_nn (Classical.arbitrary ι) 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK))).trans
      (hη_le (Classical.arbitrary ι) 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)))
  have hterm : ∀ i, ∑ k ∈ Finset.range K, η i k * ‖g i (xLoc i k) - g i x‖ ^ 2 ≤
      2 * Ltilde ^ 2 * (K : ℝ) ^ 2 * ηmax ^ 3 *
        ∑ l ∈ Finset.range K, (‖gStoc i l - g i (xLoc i l)‖ ^ 2 + G ^ 2) := fun i ↦
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul (hη_le i k hk)
      (((pow_le_pow_left₀ (norm_nonneg _) ((hsmooth i).lipschitz (hxLoc i k hk) hx) 2).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left (norm_localDrift_sq_le hg hstep hinit
        hη_nn hη_le i (Finset.mem_range.mp hk).le) (sq_nonneg _)))
      (sq_nonneg _) hηmax_nn).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
    (mul_nonneg (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans_eq
    (by rw [← Finset.mul_sum]; field_simp [hc.ne'])

end PointwiseDescent

end Papers.arxiv_2306_11201
