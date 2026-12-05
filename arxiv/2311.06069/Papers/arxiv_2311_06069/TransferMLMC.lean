module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Hilbert
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2311_06069.WeightedSpaces

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Transferred Multilevel Monte Carlo on Hilbert Spaces

Formalization of Sections 2.1–2.3 of Briant et al. (`arXiv:2311.06069`): consistent-space
Hilbert MLMC (`sec:MLMC_consistent`), structural grid transfer for general measurable
$L^2$-preserving and continuous linear step operators (`sec:MLMC_inconsistent`), and matrix-induced
step transfer operators on `WeightedVec` (`sec:discrete_representation`).

## Source correspondence

- `body-final.tex`, Section 2:
  - `\label{sec:MLMC_consistent}`: `l2HilbertInner`, `l2HilbertInner_self_eq_norm_sq`,
    `integrable_of_memLp_two`, `memLp_two_iff_integrable_norm_sq`, `consistentLevelDiff`,
    `mlmcConsistentEstimator`, `mlmcConsistentEstimator_eq_split`,
    `memLp_mlmcConsistentEstimator`, `integral_mlmcConsistentEstimator_eq`,
    `hilbertVariance_mlmcConsistentEstimator_eq`, `hilbertMSE_mlmcConsistentEstimator_eq`,
    `hilbertMSE_mlmcConsistentEstimator_unbiased`, `hilbertVariance_eq_second_moment_sub`.
  - `\label{sec:MLMC_inconsistent}`: `composedProlongation`, `composedRestriction`,
    `transferredSimulator`, `transferredLevelSimulator`, `mlmcTransferredEstimator`,
    `mlmcTransferredEstimator_eq_split`, `measurable_composedProlongation`,
    `measurable_composedRestriction`, `measurable_transferredSimulator`,
    `memLp_composedRestriction`, `memLp_composedProlongation`,
    `memLp_transferredSimulator_of_memLp_step`, `memLp_transferredSimulator_of_clm`,
    `memLp_mlmcTransferredEstimator_of_step`, `memLp_mlmcTransferredEstimator_of_clm`,
    `integral_mlmcTransferredEstimator_eq_of_step`, `integral_mlmcTransferredEstimator_eq`,
    `hilbertVariance_mlmcTransferredEstimator_eq_of_step`,
    `hilbertVariance_mlmcTransferredEstimator_eq`,
    `hilbertMSE_mlmcTransferredEstimator_unbiased_of_step`,
    `hilbertMSE_mlmcTransferredEstimator_unbiased`.
  - `\label{sec:discrete_representation}`: `WeightedVec.stepProlongationCLM`,
    `WeightedVec.stepRestrictionCLM`,
    `WeightedVec.hilbertVariance_mlmcTransferredEstimator_weightedVec_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Section 2.1: MLMC with consistent input and output space -/

section ConsistentMLMC

/-- The $L^2(\Omega, H)$ inner product $\int_\Omega \langle \xi(\omega), \eta(\omega) \rangle_H
\,\mathrm{d}\mu(\omega)$ of two $H$-valued random variables. -/
noncomputable def l2HilbertInner {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ξ η : Ω → H) (μ : Measure Ω) : ℝ := ∫ ω, ⟪ξ ω, η ω⟫_ℝ ∂μ
lemma l2HilbertInner_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ξ η : Ω → H) (μ : Measure Ω) :
    l2HilbertInner ξ η μ = ∫ ω, ⟪ξ ω, η ω⟫_ℝ ∂μ := rfl
@[simp, grind =] lemma l2HilbertInner_apply {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ξ η : Ω → H) (μ : Measure Ω) :
    l2HilbertInner ξ η μ = ∫ ω, ⟪ξ ω, η ω⟫_ℝ ∂μ := rfl

/-- Squared $L^2(\Omega, H)$ norm identity $\langle \xi, \xi \rangle_{L^2} = \|\xi\|_{L^2}^2$. -/
theorem l2HilbertInner_self_eq_norm_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ξ : Ω → H} (hξ : MemLp ξ 2 μ) :
    l2HilbertInner ξ ξ μ = ‖MemLp.toLp ξ hξ‖ ^ 2 := by
  rw [l2HilbertInner_apply, ← real_inner_self_eq_norm_sq (MemLp.toLp ξ hξ), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hξ] with ω hω
  rw [hω, real_inner_self_eq_norm_sq]

/-- Every variable in $L^2(\mu; H)$ on a probability space is Bochner integrable. -/
theorem integrable_of_memLp_two {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] {ξ : Ω → H} (hξ : MemLp ξ 2 μ) :
    Integrable ξ μ := hξ.integrable one_le_two

/-- Characterization of $L^2(\mu; H)$ membership by integrability of $\|\xi(\omega)\|_H^2$. -/
theorem memLp_two_iff_integrable_norm_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] {ξ : Ω → H} (hξ : AEStronglyMeasurable ξ μ) :
    MemLp ξ 2 μ ↔ Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ := memLp_two_iff_integrable_sq_norm hξ

/-- Level-$\ell$ Monte Carlo difference term $f_0(X^{(0,i)})$ for $\ell = 0$ and
$f_\ell(X^{(\ell,i)}) - f_{\ell-1}(X^{(\ell,i)})$ for $\ell \ge 1$. -/
def consistentLevelDiff {Ω H : Type*} [Sub H] (f : ℕ → H → H) (X : ℕ → ℕ → Ω → H)
    (ℓ i : ℕ) (ω : Ω) : H :=
  if ℓ = 0 then f 0 (X 0 i ω) else f ℓ (X ℓ i ω) - f (ℓ - 1) (X ℓ i ω)
lemma consistentLevelDiff_def {Ω H : Type*} [Sub H] (f : ℕ → H → H) (X : ℕ → ℕ → Ω → H)
    (ℓ i : ℕ) (ω : Ω) : consistentLevelDiff f X ℓ i ω =
      if ℓ = 0 then f 0 (X 0 i ω) else f ℓ (X ℓ i ω) - f (ℓ - 1) (X ℓ i ω) := rfl
@[simp, grind =] lemma consistentLevelDiff_zero {Ω H : Type*} [Sub H] (f : ℕ → H → H)
    (X : ℕ → ℕ → Ω → H) (i : ℕ) (ω : Ω) : consistentLevelDiff f X 0 i ω = f 0 (X 0 i ω) := rfl
@[simp, grind =] lemma consistentLevelDiff_succ {Ω H : Type*} [Sub H] (f : ℕ → H → H)
    (X : ℕ → ℕ → Ω → H) (ℓ i : ℕ) (ω : Ω) :
    consistentLevelDiff f X (ℓ + 1) i ω = f (ℓ + 1) (X (ℓ + 1) i ω) - f ℓ (X (ℓ + 1) i ω) := rfl
lemma consistentLevelDiff_of_pos {Ω H : Type*} [Sub H] (f : ℕ → H → H) (X : ℕ → ℕ → Ω → H)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) (ω : Ω) :
    consistentLevelDiff f X ℓ i ω = f ℓ (X ℓ i ω) - f (ℓ - 1) (X ℓ i ω) := by
  simp [consistentLevelDiff_def, hℓ.ne']

/-- Consistent-space MLMC estimator $\hat{\mu}^{\mathrm{MLMC}}_L$ over levels $0, \dots, L$. -/
noncomputable def mlmcConsistentEstimator {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (L : ℕ) (M : ℕ → ℕ) (f : ℕ → H → H) (X : ℕ → ℕ → Ω → H) : Ω → H :=
  hilbertRandomMLMCEstimator (L + 1) M (consistentLevelDiff f X)
lemma mlmcConsistentEstimator_def {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (L : ℕ) (M : ℕ → ℕ) (f : ℕ → H → H) (X : ℕ → ℕ → Ω → H) :
    mlmcConsistentEstimator L M f X =
      hilbertRandomMLMCEstimator (L + 1) M (consistentLevelDiff f X) := rfl

/-- Split expansion of `mlmcConsistentEstimator` separating level $0$ from $1 \le \ell \le L$. -/
theorem mlmcConsistentEstimator_eq_split {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (L : ℕ) (M : ℕ → ℕ) (f : ℕ → H → H) (X : ℕ → ℕ → Ω → H) (ω : Ω) :
    mlmcConsistentEstimator L M f X ω =
      (M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0), f 0 (X 0 i ω) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ •
          ∑ i ∈ Finset.range (M ℓ), (f ℓ (X ℓ i ω) - f (ℓ - 1) (X ℓ i ω)) := by
  rw [mlmcConsistentEstimator_def, hilbertRandomMLMCEstimator_succ_eq_split]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  rw [Finset.mem_Ico] at hℓ
  exact congrArg ((M ℓ : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦
    consistentLevelDiff_of_pos f X (by omega) i ω)

/-- $L^2(\mu; H)$ membership of `mlmcConsistentEstimator` from level-wise $L^2$ evaluations. -/
theorem memLp_mlmcConsistentEstimator {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {L : ℕ} {M : ℕ → ℕ} {f : ℕ → H → H}
    {X : ℕ → ℕ → Ω → H} (hf0 : ∀ i < M 0, MemLp (fun ω ↦ f 0 (X 0 i ω)) 2 μ)
    (hfℓ : ∀ ℓ ∈ Finset.Ico 1 (L + 1), ∀ i < M ℓ, MemLp (fun ω ↦ f ℓ (X ℓ i ω)) 2 μ)
    (hfprev : ∀ ℓ ∈ Finset.Ico 1 (L + 1), ∀ i < M ℓ, MemLp (fun ω ↦ f (ℓ - 1) (X ℓ i ω)) 2 μ) :
    MemLp (mlmcConsistentEstimator L M f X) 2 μ := by
  refine memLp_hilbertRandomMLMCEstimator fun ℓ hℓ i hi ↦ ?_
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · exact hf0 i hi
  · have hmem : ℓ ∈ Finset.Ico 1 (L + 1) := Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hℓ0, hℓ⟩
    have hdiff : consistentLevelDiff f X ℓ i = fun ω ↦ f ℓ (X ℓ i ω) - f (ℓ - 1) (X ℓ i ω) := by
      ext ω; exact consistentLevelDiff_of_pos f X (Nat.pos_of_ne_zero hℓ0) i ω
    rw [hdiff]; exact (hfℓ ℓ hmem i hi).sub (hfprev ℓ hmem i hi)

private lemma measurable_consistentLevelMap {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {f : ℕ → H → H} {L : ℕ}
    (hf_meas : ∀ k ≤ L, Measurable (f k)) {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    Measurable (fun x : H ↦ if ℓ = 0 then f 0 x else f ℓ x - f (ℓ - 1) x) := by
  by_cases hℓ0 : ℓ = 0
  · simp [hℓ0, hf_meas 0 (by omega)]
  · simp only [hℓ0, ↓reduceIte]; exact (hf_meas ℓ hℓ).sub (hf_meas (ℓ - 1) (by omega))

private lemma identDistrib_consistentLevelDiff {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : ℕ → H → H} {X_ref : Ω → H} {X : ℕ → ℕ → Ω → H} {L : ℕ}
    (hf_meas : ∀ k ≤ L, Measurable (f k)) {ℓ i : ℕ} (hℓ : ℓ ≤ L)
    (hX_id : IdentDistrib (X ℓ i) X_ref μ μ) : IdentDistrib (consistentLevelDiff f X ℓ i)
      (hilbertMLMCLevelDiff (fun k ω ↦ f k (X_ref ω)) ℓ) μ μ := by
  let g : H → H := fun x ↦ if ℓ = 0 then f 0 x else f ℓ x - f (ℓ - 1) x
  have h1 : consistentLevelDiff f X ℓ i = g ∘ X ℓ i := by
    ext ω; by_cases h0 : ℓ = 0 <;> simp [g, consistentLevelDiff_def, h0]
  have h2 : hilbertMLMCLevelDiff (fun k ω ↦ f k (X_ref ω)) ℓ = g ∘ X_ref := by
    ext ω; by_cases h0 : ℓ = 0 <;> simp [g, hilbertMLMCLevelDiff_def, h0]
  rw [h1, h2]; exact hX_id.comp (measurable_consistentLevelMap hf_meas hℓ)

private lemma memLp_consistentLevelDiff_of_identDistrib {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {L : ℕ} {M : ℕ → ℕ} {f : ℕ → H → H} {X_ref : Ω → H}
    {X : ℕ → ℕ → Ω → H} (hf_meas : ∀ k ≤ L, Measurable (f k))
    (hf_mem : ∀ k ≤ L, MemLp (fun ω ↦ f k (X_ref ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) {ℓ i : ℕ} (hℓ : ℓ ≤ L)
    (hi : i < M ℓ) : MemLp (consistentLevelDiff f X ℓ i) 2 μ :=
  (identDistrib_consistentLevelDiff hf_meas hℓ (hX_id ℓ hℓ i hi)).symm.memLp_snd
    (memLp_hilbertMLMCLevelDiff (L := L + 1) (fun k hk ↦ hf_mem k (Nat.lt_succ_iff.mp hk))
      (Nat.lt_succ_of_le hℓ))

private lemma hilbertVariance_eq_of_identDistrib {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {Y Z : Ω → H} (hYZ : IdentDistrib Y Z μ μ) : hilbertVariance Y μ = hilbertVariance Z μ := by
  have hm : ∫ ω', Y ω' ∂μ = ∫ ω', Z ω' ∂μ := hYZ.integral_eq
  rw [hilbertVariance_apply, hilbertVariance_apply, hm]
  exact ((hYZ.comp (continuous_sub_right _).measurable).norm).pow.integral_eq

section ConsistentBorel

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {L : ℕ} {M : ℕ → ℕ}
  {f : ℕ → H → H} {X_ref : Ω → H} {X : ℕ → ℕ → Ω → H}

/-- Unbiasedness of `mlmcConsistentEstimator` for the finest-level expectation $\mathbb{E}[f_L]$. -/
theorem integral_mlmcConsistentEstimator_eq [NormedSpace ℝ H] [IsProbabilityMeasure μ]
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (f k))
    (hf_mem : ∀ k ≤ L, MemLp (fun ω ↦ f k (X_ref ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    ∫ ω, mlmcConsistentEstimator L M f X ω ∂μ = ∫ ω, f L (X_ref ω) ∂μ :=
  integral_hilbertRandomMLMCEstimator_succ_eq hM (fun ℓ hℓ ↦ (hf_mem ℓ hℓ).integrable one_le_two)
    (fun _ℓ hℓ _i hi ↦
      (memLp_consistentLevelDiff_of_identDistrib hf_meas hf_mem hX_id hℓ hi).integrable one_le_two)
    (fun ℓ hℓ i hi ↦ (identDistrib_consistentLevelDiff hf_meas hℓ (hX_id ℓ hℓ i hi)).integral_eq)

/-- Level-wise variance decomposition of `mlmcConsistentEstimator` under sample independence. -/
theorem hilbertVariance_mlmcConsistentEstimator_eq [InnerProductSpace ℝ H] [CompleteSpace H]
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (f k))
    (hf_mem : ∀ k ≤ L, MemLp (fun ω ↦ f k (X_ref ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    hilbertVariance (mlmcConsistentEstimator L M f X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦ f 0 (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1),
          (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦ f ℓ (X_ref ω) - f (ℓ - 1) (X_ref ω)) μ := by
  have hindepY : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun
        (consistentLevelDiff f X p.1 p.2) (consistentLevelDiff f X q.1 q.2) μ) := by
    intro p hp q hq hpq
    have hp_mem := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).1
    have hq_mem := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).1
    let gp : H → H := fun x ↦ if p.1 = 0 then f 0 x else f p.1 x - f (p.1 - 1) x
    let gq : H → H := fun x ↦ if q.1 = 0 then f 0 x else f q.1 x - f (q.1 - 1) x
    have hp_eq : consistentLevelDiff f X p.1 p.2 = gp ∘ X p.1 p.2 := by
      ext ω; by_cases h0 : p.1 = 0 <;> simp [gp, consistentLevelDiff_def, h0]
    have hq_eq : consistentLevelDiff f X q.1 q.2 = gq ∘ X q.1 q.2 := by
      ext ω; by_cases h0 : q.1 = 0 <;> simp [gq, consistentLevelDiff_def, h0]
    rw [hp_eq, hq_eq]
    exact (hindep hp hq hpq).comp
      (measurable_consistentLevelMap hf_meas (Nat.lt_succ_iff.mp hp_mem))
      (measurable_consistentLevelMap hf_meas (Nat.lt_succ_iff.mp hq_mem))
  rw [mlmcConsistentEstimator_def, hilbertVariance_hilbertRandomMLMCEstimator_succ_eq_split hM
    (fun ℓ hℓ i hi ↦ memLp_consistentLevelDiff_of_identDistrib hf_meas hf_mem hX_id hℓ hi)
    hindepY (fun ℓ hℓ i hi ↦ hilbertVariance_eq_of_identDistrib
      (identDistrib_consistentLevelDiff hf_meas hℓ (hX_id ℓ hℓ i hi)))]
  simp only [div_eq_inv_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  rw [Finset.mem_Ico] at hℓ
  have hdiff : hilbertMLMCLevelDiff (fun k ω ↦ f k (X_ref ω)) ℓ =
      fun ω ↦ f ℓ (X_ref ω) - f (ℓ - 1) (X_ref ω) := by
    ext ω; exact hilbertMLMCLevelDiff_of_pos (fun k ω' ↦ f k (X_ref ω')) (by omega) ω
  rw [hdiff]

/-- Bias--variance MSE decomposition of `mlmcConsistentEstimator` with respect to $q \in H$. -/
theorem hilbertMSE_mlmcConsistentEstimator_eq [InnerProductSpace ℝ H] [CompleteSpace H]
    [IsProbabilityMeasure μ] (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (f k))
    (hf_mem : ∀ k ≤ L, MemLp (fun ω ↦ f k (X_ref ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) (q : H) :
    hilbertMSE (mlmcConsistentEstimator L M f X) q μ =
      hilbertVariance (mlmcConsistentEstimator L M f X) μ +
        ‖(∫ ω, f L (X_ref ω) ∂μ) - q‖ ^ 2 := by
  have hmemEst : MemLp (mlmcConsistentEstimator L M f X) 2 μ :=
    memLp_hilbertRandomMLMCEstimator fun ℓ hℓ i hi ↦
      memLp_consistentLevelDiff_of_identDistrib hf_meas hf_mem hX_id (Nat.lt_succ_iff.mp hℓ) hi
  rw [hilbertMSE_eq_hilbertVariance_add_norm_sq_bias hmemEst q, hilbertBias_apply,
    integral_mlmcConsistentEstimator_eq hM hf_meas hf_mem hX_id]

/-- Unbiasedness specialization: the MSE of `mlmcConsistentEstimator` about $\mathbb{E}[f_L(X)]$
coincides with its total variance. -/
theorem hilbertMSE_mlmcConsistentEstimator_unbiased [InnerProductSpace ℝ H] [CompleteSpace H]
    [IsProbabilityMeasure μ] (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (f k))
    (hf_mem : ∀ k ≤ L, MemLp (fun ω ↦ f k (X_ref ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    hilbertMSE (mlmcConsistentEstimator L M f X) (∫ ω, f L (X_ref ω) ∂μ) μ =
      hilbertVariance (mlmcConsistentEstimator L M f X) μ := by
  rw [hilbertMSE_mlmcConsistentEstimator_eq hM hf_meas hf_mem hX_id, sub_self, norm_zero, sq,
    mul_zero, add_zero]

end ConsistentBorel

/-- Second-moment decomposition $\mathcal{V}(Y) = \mathbb{E}[\|Y\|_H^2] - \|\mathbb{E}[Y]\|_H^2$. -/
theorem hilbertVariance_eq_second_moment_sub {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Ω → H} (hY : MemLp Y 2 μ) :
    hilbertVariance Y μ = (∫ ω, ‖Y ω‖ ^ 2 ∂μ) - ‖∫ ω, Y ω ∂μ‖ ^ 2 :=
  hilbertVariance_eq_integral_norm_sq_sub hY

end ConsistentMLMC

/-! ### Section 2.2: MLMC with inconsistent input and output spaces -/

section InconsistentMLMC

/-- Composed prolongation operator $P_\ell^{\ell'} : H_\ell \to H_{\ell'}$ from successive steps. -/
def composedProlongation {H : ℕ → Type*} (P_step : ∀ m, H m → H (m + 1)) (ℓ : ℕ) :
    ∀ ℓ', ℓ ≤ ℓ' → H ℓ → H ℓ'
  | 0, h, x => (Nat.le_zero.mp h) ▸ x
  | m + 1, h, x =>
    if heq : ℓ = m + 1 then heq ▸ x else P_step m (composedProlongation P_step ℓ m (by omega) x)

/-- Composed restriction operator $R_{\ell'}^\ell : H_{\ell'} \to H_\ell$ from successive steps. -/
def composedRestriction {H : ℕ → Type*} (R_step : ∀ m, H (m + 1) → H m) (ℓ : ℕ) :
    ∀ ℓ', ℓ ≤ ℓ' → H ℓ' → H ℓ
  | 0, h, x => (Nat.le_zero.mp h).symm ▸ x
  | m + 1, h, x =>
    if heq : ℓ = m + 1 then heq.symm ▸ x
    else composedRestriction R_step ℓ m (by omega) (R_step m x)

section ComposedProps
variable {H : ℕ → Type*} (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m)

@[simp, grind =] theorem composedProlongation_self (ℓ : ℕ) (h : ℓ ≤ ℓ) (x : H ℓ) :
    composedProlongation P_step ℓ ℓ h x = x := by cases ℓ <;> simp [composedProlongation]
@[simp, grind =] theorem composedProlongation_succ (ℓ : ℕ) (h : ℓ ≤ ℓ + 1) (x : H ℓ) :
    composedProlongation P_step ℓ (ℓ + 1) h x = P_step ℓ x := by simp [composedProlongation]
theorem composedProlongation_step_right {ℓ m : ℕ} (h : ℓ ≤ m) (h' : ℓ ≤ m + 1) (x : H ℓ) :
    composedProlongation P_step ℓ (m + 1) h' x =
      P_step m (composedProlongation P_step ℓ m h x) := by
  simp [composedProlongation, Nat.ne_of_lt (Nat.lt_succ_of_le h)]
theorem composedProlongation_comp {ℓ ℓ' ℓ'' : ℕ} (h₁ : ℓ ≤ ℓ') (h₂ : ℓ' ≤ ℓ'') (x : H ℓ) :
    composedProlongation P_step ℓ' ℓ'' h₂ (composedProlongation P_step ℓ ℓ' h₁ x) =
      composedProlongation P_step ℓ ℓ'' (h₁.trans h₂) x := by
  induction ℓ'', h₂ using Nat.le_induction with
  | base => exact composedProlongation_self P_step ℓ' le_rfl _
  | succ k hk ih =>
    rw [composedProlongation_step_right P_step hk (Nat.le_succ_of_le hk), ih,
      ← composedProlongation_step_right P_step (h₁.trans hk) (h₁.trans (Nat.le_succ_of_le hk))]
theorem composedProlongation_step_left {ℓ ℓ' : ℕ} (h : ℓ + 1 ≤ ℓ') (h' : ℓ ≤ ℓ') (x : H ℓ) :
    composedProlongation P_step ℓ ℓ' h' x =
      composedProlongation P_step (ℓ + 1) ℓ' h (P_step ℓ x) := by
  have hc := composedProlongation_comp P_step (Nat.le_succ ℓ) h x
  rw [composedProlongation_succ] at hc; exact hc.symm

@[simp, grind =] theorem composedRestriction_self (ℓ : ℕ) (h : ℓ ≤ ℓ) (x : H ℓ) :
    composedRestriction R_step ℓ ℓ h x = x := by cases ℓ <;> simp [composedRestriction]
@[simp, grind =] theorem composedRestriction_succ (ℓ : ℕ) (h : ℓ ≤ ℓ + 1) (x : H (ℓ + 1)) :
    composedRestriction R_step ℓ (ℓ + 1) h x = R_step ℓ x := by simp [composedRestriction]
theorem composedRestriction_step_right {ℓ m : ℕ} (h : ℓ ≤ m) (h' : ℓ ≤ m + 1) (x : H (m + 1)) :
    composedRestriction R_step ℓ (m + 1) h' x =
      composedRestriction R_step ℓ m h (R_step m x) := by
  simp [composedRestriction, Nat.ne_of_lt (Nat.lt_succ_of_le h)]
theorem composedRestriction_comp {ℓ ℓ' ℓ'' : ℕ} (h₁ : ℓ ≤ ℓ') (h₂ : ℓ' ≤ ℓ'') (x : H ℓ'') :
    composedRestriction R_step ℓ ℓ' h₁ (composedRestriction R_step ℓ' ℓ'' h₂ x) =
      composedRestriction R_step ℓ ℓ'' (h₁.trans h₂) x := by
  induction ℓ'', h₂ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [composedRestriction_step_right R_step hk (Nat.le_succ_of_le hk), ih,
      ← composedRestriction_step_right R_step (h₁.trans hk) (h₁.trans (Nat.le_succ_of_le hk))]
theorem composedRestriction_step_left {ℓ ℓ' : ℕ} (h : ℓ + 1 ≤ ℓ') (h' : ℓ ≤ ℓ') (x : H ℓ') :
    composedRestriction R_step ℓ ℓ' h' x =
      R_step ℓ (composedRestriction R_step (ℓ + 1) ℓ' h x) := by
  have hc := composedRestriction_comp R_step (Nat.le_succ ℓ) h x
  rw [composedRestriction_succ] at hc; exact hc.symm
end ComposedProps

/-- Transferred simulator $f_\ell = P_\ell^L \circ \tilde{f}_\ell \circ R_L^\ell : H_L \to H_L$. -/
def transferredSimulator {H : ℕ → Type*} (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (L ℓ : ℕ) (hℓ : ℓ ≤ L) (fTilde : H ℓ → H ℓ) : H L → H L :=
  composedProlongation P_step ℓ L hℓ ∘ fTilde ∘ composedRestriction R_step ℓ L hℓ
lemma transferredSimulator_def {H : ℕ → Type*} (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (L ℓ : ℕ) (hℓ : ℓ ≤ L) (fTilde : H ℓ → H ℓ) (x : H L) :
    transferredSimulator P_step R_step L ℓ hℓ fTilde x =
      composedProlongation P_step ℓ L hℓ (fTilde (composedRestriction R_step ℓ L hℓ x)) := rfl
@[simp, grind =] theorem transferredSimulator_top {H : ℕ → Type*}
    (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m) (L : ℕ) (hL : L ≤ L)
    (fTilde : H L → H L) : transferredSimulator P_step R_step L L hL fTilde = fTilde := by
  ext x; simp [transferredSimulator_def]

/-- Totalized level-indexed transferred simulator $f_\ell : H_L \to H_L$ equal to
`transferredSimulator` for $\ell \le L$ and `id` otherwise. -/
def transferredLevelSimulator {H : ℕ → Type*} (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (L : ℕ) (fTilde : ∀ ℓ, H ℓ → H ℓ) (ℓ : ℕ) : H L → H L :=
  if h : ℓ ≤ L then transferredSimulator P_step R_step L ℓ h (fTilde ℓ) else id
lemma transferredLevelSimulator_def {H : ℕ → Type*} (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (L : ℕ) (fTilde : ∀ ℓ, H ℓ → H ℓ) (ℓ : ℕ) :
    transferredLevelSimulator P_step R_step L fTilde ℓ =
      if h : ℓ ≤ L then transferredSimulator P_step R_step L ℓ h (fTilde ℓ) else id := rfl
@[simp, grind =] lemma transferredLevelSimulator_of_le {H : ℕ → Type*}
    (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m) {L ℓ : ℕ} (hℓ : ℓ ≤ L)
    (fTilde : ∀ k, H k → H k) : transferredLevelSimulator P_step R_step L fTilde ℓ =
      transferredSimulator P_step R_step L ℓ hℓ (fTilde ℓ) := by
  simp [transferredLevelSimulator, hℓ]
theorem transferredLevelSimulator_top {H : ℕ → Type*}
    (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m) (L : ℕ)
    (fTilde : ∀ k, H k → H k) : transferredLevelSimulator P_step R_step L fTilde L = fTilde L := by
  simp

/-- $L^2(\mu)$-preservation under `composedRestriction` from step-wise $L^2$-preservation. -/
theorem memLp_composedRestriction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] {R_step : ∀ m, H (m + 1) → H m} {L : ℕ}
    (hR : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) {Y : Ω → H L} (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ composedRestriction R_step ℓ L hℓ (Y ω)) 2 μ := by
  induction L, hℓ using Nat.le_induction with
  | base => simpa only [composedRestriction_self] using hY
  | succ k hk ih =>
    simp_rw [composedRestriction_step_right R_step hk (Nat.le_succ_of_le hk)]
    exact ih (fun m hm Z hZ ↦ hR m (Nat.lt_succ_of_lt hm) Z hZ) (hR k (Nat.lt_succ_self k) Y hY)

/-- $L^2(\mu)$-preservation under `composedProlongation` from step-wise $L^2$-preservation. -/
theorem memLp_composedProlongation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] {P_step : ∀ m, H m → H (m + 1)} {L : ℕ}
    (hP : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) {Y : Ω → H ℓ} (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ composedProlongation P_step ℓ L hℓ (Y ω)) 2 μ := by
  induction L, hℓ using Nat.le_induction with
  | base => simpa only [composedProlongation_self] using hY
  | succ k hk ih =>
    simp_rw [composedProlongation_step_right P_step hk (Nat.le_succ_of_le hk)]
    exact hP k (Nat.lt_succ_self k) _ (ih (fun m hm Z hZ ↦ hP m (Nat.lt_succ_of_lt hm) Z hZ))

/-- $L^2(\mu)$ membership of `transferredSimulator` under general $L^2$-preserving steps. -/
theorem memLp_transferredSimulator_of_memLp_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] {P_step : ∀ m, H m → H (m + 1)}
    {R_step : ∀ m, H (m + 1) → H m} {L ℓ : ℕ} (hℓ : ℓ ≤ L) {fTilde : H ℓ → H ℓ} {X_L : Ω → H L}
    (hX : MemLp X_L 2 μ)
    (hR : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf : ∀ Y : Ω → H ℓ, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde (Y ω)) 2 μ)
    (hP : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ) :
    MemLp (fun ω ↦ transferredSimulator P_step R_step L ℓ hℓ fTilde (X_L ω)) 2 μ :=
  memLp_composedProlongation hP hℓ (hf _ (memLp_composedRestriction hR hℓ hX))

/-- $L^2(\mu)$ membership of `transferredSimulator` for continuous linear step operators. -/
theorem memLp_transferredSimulator_of_clm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →L[ℝ] H m)
    {L ℓ : ℕ} (hℓ : ℓ ≤ L) {fTilde : H ℓ → H ℓ} {X_L : Ω → H L} (hX : MemLp X_L 2 μ)
    (hf : ∀ Y : Ω → H ℓ, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde (Y ω)) 2 μ) :
    MemLp (fun ω ↦ transferredSimulator (fun m ↦ P_step m) (fun m ↦ R_step m)
      L ℓ hℓ fTilde (X_L ω)) 2 μ :=
  memLp_transferredSimulator_of_memLp_step hℓ hX
    (fun m _ _ hY ↦ (R_step m).comp_memLp' hY) hf (fun m _ _ hY ↦ (P_step m).comp_memLp' hY)

section TransferredMeasurable

/-- Measurability of `composedProlongation` for general measurable step prolongations. -/
theorem measurable_composedProlongation {H : ℕ → Type*} [∀ m, MeasurableSpace (H m)]
    {P_step : ∀ m, H m → H (m + 1)} {ℓ ℓ' : ℕ} (hP : ∀ m < ℓ', Measurable (P_step m))
    (h : ℓ ≤ ℓ') : Measurable (composedProlongation P_step ℓ ℓ' h) := by
  induction ℓ', h using Nat.le_induction with
  | base =>
    rw [show composedProlongation P_step ℓ ℓ le_rfl = id from
      funext (composedProlongation_self _ ℓ le_rfl)]
    exact measurable_id
  | succ k hk ih =>
    rw [show composedProlongation P_step ℓ (k + 1) (Nat.le_succ_of_le hk) =
        P_step k ∘ composedProlongation P_step ℓ k hk from
      funext (composedProlongation_step_right _ hk (Nat.le_succ_of_le hk))]
    exact (hP k (Nat.lt_succ_self k)).comp (ih fun m hm ↦ hP m (Nat.lt_succ_of_lt hm))

/-- Measurability of `composedRestriction` for general measurable step restrictions. -/
theorem measurable_composedRestriction {H : ℕ → Type*} [∀ m, MeasurableSpace (H m)]
    {R_step : ∀ m, H (m + 1) → H m} {ℓ ℓ' : ℕ} (hR : ∀ m < ℓ', Measurable (R_step m))
    (h : ℓ ≤ ℓ') : Measurable (composedRestriction R_step ℓ ℓ' h) := by
  induction ℓ', h using Nat.le_induction with
  | base =>
    rw [show composedRestriction R_step ℓ ℓ le_rfl = id from
      funext (composedRestriction_self _ ℓ le_rfl)]
    exact measurable_id
  | succ k hk ih =>
    rw [show composedRestriction R_step ℓ (k + 1) (Nat.le_succ_of_le hk) =
        composedRestriction R_step ℓ k hk ∘ R_step k from
      funext (composedRestriction_step_right _ hk (Nat.le_succ_of_le hk))]
    exact (ih fun m hm ↦ hR m (Nat.lt_succ_of_lt hm)).comp (hR k (Nat.lt_succ_self k))

/-- Measurability of `transferredSimulator` for general measurable step operators. -/
theorem measurable_transferredSimulator {H : ℕ → Type*} [∀ m, MeasurableSpace (H m)]
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m} {L ℓ : ℕ} (hℓ : ℓ ≤ L)
    {fTilde : H ℓ → H ℓ} (hP : ∀ m < L, Measurable (P_step m))
    (hR : ∀ m < L, Measurable (R_step m)) (hf : Measurable fTilde) :
    Measurable (transferredSimulator P_step R_step L ℓ hℓ fTilde) :=
  (measurable_composedProlongation hP hℓ).comp (hf.comp (measurable_composedRestriction hR hℓ))

theorem measurable_composedProlongation_of_clm {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, NormedSpace ℝ (H m)] [∀ m, MeasurableSpace (H m)] [∀ m, BorelSpace (H m)]
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    Measurable (composedProlongation (fun m ↦ P_step m) ℓ ℓ' h) :=
  measurable_composedProlongation (fun m _ ↦ (P_step m).continuous.measurable) h

theorem measurable_composedRestriction_of_clm {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, NormedSpace ℝ (H m)] [∀ m, MeasurableSpace (H m)] [∀ m, BorelSpace (H m)]
    (R_step : ∀ m, H (m + 1) →L[ℝ] H m) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    Measurable (composedRestriction (fun m ↦ R_step m) ℓ ℓ' h) :=
  measurable_composedRestriction (fun m _ ↦ (R_step m).continuous.measurable) h

theorem measurable_transferredSimulator_of_clm {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, NormedSpace ℝ (H m)] [∀ m, MeasurableSpace (H m)] [∀ m, BorelSpace (H m)]
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →L[ℝ] H m)
    {L ℓ : ℕ} (hℓ : ℓ ≤ L) {fTilde : H ℓ → H ℓ} (hf : Measurable fTilde) :
    Measurable (transferredSimulator (fun m ↦ P_step m) (fun m ↦ R_step m) L ℓ hℓ fTilde) :=
  measurable_transferredSimulator hℓ (fun m _ ↦ (P_step m).continuous.measurable)
    (fun m _ ↦ (R_step m).continuous.measurable) hf

private lemma measurable_transferredLevelSimulator {H : ℕ → Type*} [∀ m, MeasurableSpace (H m)]
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m} {L : ℕ}
    {fTilde : ∀ k, H k → H k} (hP : ∀ m < L, Measurable (P_step m))
    (hR : ∀ m < L, Measurable (R_step m)) (hf_meas : ∀ k ≤ L, Measurable (fTilde k))
    {k : ℕ} (hk : k ≤ L) :
    Measurable (transferredLevelSimulator P_step R_step L fTilde k) := by
  rw [transferredLevelSimulator_of_le _ _ hk]
  exact measurable_transferredSimulator hk hP hR (hf_meas k hk)

end TransferredMeasurable

private lemma memLp_transferredLevelSimulator_of_step {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m} {L : ℕ}
    {fTilde : ∀ k, H k → H k} {X_ref : Ω → H L} (hX_ref : MemLp X_ref 2 μ)
    (hP : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    {k : ℕ} (hk : k ≤ L) :
    MemLp (fun ω ↦ transferredLevelSimulator P_step R_step L fTilde k (X_ref ω)) 2 μ := by
  rw [transferredLevelSimulator_of_le _ _ hk]
  exact memLp_transferredSimulator_of_memLp_step hk hX_ref hR (hf_mem k hk) hP

/-- Transferred MLMC estimator $\hat{\mu}^{\mathrm{MLMC}}_L$ in $H_L$. -/
noncomputable def mlmcTransferredEstimator {Ω : Type*} {H : ℕ → Type*} (L : ℕ)
    [AddCommGroup (H L)] [Module ℝ (H L)] (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k)
    (X : ℕ → ℕ → Ω → H L) : Ω → H L :=
  mlmcConsistentEstimator L M (transferredLevelSimulator P_step R_step L fTilde) X
lemma mlmcTransferredEstimator_def {Ω : Type*} {H : ℕ → Type*} (L : ℕ) [AddCommGroup (H L)]
    [Module ℝ (H L)] (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m)
    (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k) (X : ℕ → ℕ → Ω → H L) :
    mlmcTransferredEstimator L P_step R_step M fTilde X =
      mlmcConsistentEstimator L M (transferredLevelSimulator P_step R_step L fTilde) X := rfl

/-- Split expansion of `mlmcTransferredEstimator` separating level $0$ from $1 \le \ell \le L$. -/
theorem mlmcTransferredEstimator_eq_split {Ω : Type*} {H : ℕ → Type*} (L : ℕ)
    [AddCommGroup (H L)] [Module ℝ (H L)] (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k)
    (X : ℕ → ℕ → Ω → H L) (ω : Ω) :
    mlmcTransferredEstimator L P_step R_step M fTilde X ω =
      (M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0),
          transferredSimulator P_step R_step L 0 (Nat.zero_le L) (fTilde 0) (X 0 i ω) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ),
          (transferredLevelSimulator P_step R_step L fTilde ℓ (X ℓ i ω) -
            transferredLevelSimulator P_step R_step L fTilde (ℓ - 1) (X ℓ i ω)) := by
  rw [mlmcTransferredEstimator_def, mlmcConsistentEstimator_eq_split,
    transferredLevelSimulator_of_le P_step R_step (Nat.zero_le L) fTilde]

/-- $L^2(\mu)$ membership of `mlmcTransferredEstimator` under general $L^2$-preserving steps. -/
theorem memLp_mlmcTransferredEstimator_of_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] {L : ℕ} [NormedSpace ℝ (H L)]
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m}
    {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k} {X : ℕ → ℕ → Ω → H L}
    (hX : ∀ ℓ ≤ L, ∀ i < M ℓ, MemLp (X ℓ i) 2 μ)
    (hP : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ) :
    MemLp (mlmcTransferredEstimator L P_step R_step M fTilde X) 2 μ :=
  memLp_mlmcConsistentEstimator
    (fun i hi ↦ memLp_transferredLevelSimulator_of_step (hX 0 (Nat.zero_le L) i hi)
      hP hR hf (Nat.zero_le L))
    (fun ℓ hℓ i hi ↦ have hle := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2
      memLp_transferredLevelSimulator_of_step (hX ℓ hle i hi) hP hR hf hle)
    (fun ℓ hℓ i hi ↦ have hle := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2
      memLp_transferredLevelSimulator_of_step (hX ℓ hle i hi) hP hR hf (by omega))

/-- $L^2(\mu)$ membership of `mlmcTransferredEstimator` for continuous linear step operators. -/
theorem memLp_mlmcTransferredEstimator_of_clm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →L[ℝ] H m)
    {L : ℕ} {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k} {X : ℕ → ℕ → Ω → H L}
    (hX : ∀ ℓ ≤ L, ∀ i < M ℓ, MemLp (X ℓ i) 2 μ)
    (hf : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ) :
    MemLp (mlmcTransferredEstimator L (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) 2 μ :=
  memLp_mlmcTransferredEstimator_of_step hX
    (fun m _ _ hY ↦ (P_step m).comp_memLp' hY) (fun m _ _ hY ↦ (R_step m).comp_memLp' hY) hf

section TransferredMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : ℕ → Type*}
  [∀ m, NormedAddCommGroup (H m)] [∀ m, MeasurableSpace (H m)] {L : ℕ}
  [BorelSpace (H L)] [SecondCountableTopology (H L)] {M : ℕ → ℕ}
  {fTilde : ∀ k, H k → H k} {X_ref : Ω → H L} {X : ℕ → ℕ → Ω → H L}

/-- Unbiasedness of `mlmcTransferredEstimator` for general measurable $L^2$-preserving steps. -/
theorem integral_mlmcTransferredEstimator_eq_of_step [NormedSpace ℝ (H L)]
    [IsProbabilityMeasure μ] {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m}
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hP_meas : ∀ m < L, Measurable (P_step m))
    (hR_meas : ∀ m < L, Measurable (R_step m)) (hf_meas : ∀ k ≤ L, Measurable (fTilde k))
    (hX_ref : MemLp X_ref 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    ∫ ω, mlmcTransferredEstimator L P_step R_step M fTilde X ω ∂μ =
      ∫ ω, fTilde L (X_ref ω) ∂μ := by
  rw [mlmcTransferredEstimator_def, integral_mlmcConsistentEstimator_eq hM
    (fun k hk ↦ measurable_transferredLevelSimulator hP_meas hR_meas hf_meas hk)
    (fun k hk ↦ memLp_transferredLevelSimulator_of_step hX_ref hP_mem hR_mem hf_mem hk) hX_id,
    transferredLevelSimulator_top]

/-- Variance decomposition of `mlmcTransferredEstimator` for general measurable $L^2$ steps. -/
theorem hilbertVariance_mlmcTransferredEstimator_eq_of_step [InnerProductSpace ℝ (H L)]
    [CompleteSpace (H L)] {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m}
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hP_meas : ∀ m < L, Measurable (P_step m))
    (hR_meas : ∀ m < L, Measurable (R_step m)) (hf_meas : ∀ k ≤ L, Measurable (fTilde k))
    (hX_ref : MemLp X_ref 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    hilbertVariance (mlmcTransferredEstimator L P_step R_step M fTilde X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦
        transferredSimulator P_step R_step L 0 (Nat.zero_le L) (fTilde 0) (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦
          transferredLevelSimulator P_step R_step L fTilde ℓ (X_ref ω) -
          transferredLevelSimulator P_step R_step L fTilde (ℓ - 1) (X_ref ω)) μ := by
  rw [mlmcTransferredEstimator_def, hilbertVariance_mlmcConsistentEstimator_eq hM
    (fun k hk ↦ measurable_transferredLevelSimulator hP_meas hR_meas hf_meas hk)
    (fun k hk ↦ memLp_transferredLevelSimulator_of_step hX_ref hP_mem hR_mem hf_mem hk)
    hX_id hindep, transferredLevelSimulator_of_le _ _ (Nat.zero_le L)]

/-- Unbiased MSE identity for `mlmcTransferredEstimator` with general measurable $L^2$ steps. -/
theorem hilbertMSE_mlmcTransferredEstimator_unbiased_of_step [InnerProductSpace ℝ (H L)]
    [CompleteSpace (H L)] [IsProbabilityMeasure μ] {P_step : ∀ m, H m → H (m + 1)}
    {R_step : ∀ m, H (m + 1) → H m} (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hP_meas : ∀ m < L, Measurable (P_step m)) (hR_meas : ∀ m < L, Measurable (R_step m))
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    hilbertMSE (mlmcTransferredEstimator L P_step R_step M fTilde X)
        (∫ ω, fTilde L (X_ref ω) ∂μ) μ =
      hilbertVariance (mlmcTransferredEstimator L P_step R_step M fTilde X) μ := by
  rw [mlmcTransferredEstimator_def]
  simpa only [transferredLevelSimulator_top] using hilbertMSE_mlmcConsistentEstimator_unbiased hM
    (fun k hk ↦ measurable_transferredLevelSimulator hP_meas hR_meas hf_meas hk)
    (fun k hk ↦ memLp_transferredLevelSimulator_of_step hX_ref hP_mem hR_mem hf_mem hk) hX_id

end TransferredMoments

section TransferredCLM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : ℕ → Type*}
  [∀ m, NormedAddCommGroup (H m)] [∀ m, MeasurableSpace (H m)] [∀ m, BorelSpace (H m)]
  {L : ℕ} [SecondCountableTopology (H L)] {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k}
  {X_ref : Ω → H L} {X : ℕ → ℕ → Ω → H L}

/-- Unbiasedness of `mlmcTransferredEstimator` for continuous linear step operators. -/
theorem integral_mlmcTransferredEstimator_eq [∀ m, NormedSpace ℝ (H m)] [IsProbabilityMeasure μ]
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →L[ℝ] H m)
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    ∫ ω, mlmcTransferredEstimator L (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X ω ∂μ =
      ∫ ω, fTilde L (X_ref ω) ∂μ :=
  integral_mlmcTransferredEstimator_eq_of_step hM
    (fun m _ ↦ (P_step m).continuous.measurable) (fun m _ ↦ (R_step m).continuous.measurable)
    hf_meas hX_ref (fun m _ _ hY ↦ (P_step m).comp_memLp' hY)
    (fun m _ _ hY ↦ (R_step m).comp_memLp' hY) hf_mem hX_id

/-- Level-wise variance decomposition of `mlmcTransferredEstimator` for CLM step operators. -/
theorem hilbertVariance_mlmcTransferredEstimator_eq [∀ m, InnerProductSpace ℝ (H m)]
    [∀ m, CompleteSpace (H m)] (P_step : ∀ m, H m →L[ℝ] H (m + 1))
    (R_step : ∀ m, H (m + 1) →L[ℝ] H m) (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    hilbertVariance
        (mlmcTransferredEstimator L (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦ transferredSimulator (fun m ↦ P_step m)
        (fun m ↦ R_step m) L 0 (Nat.zero_le L) (fTilde 0) (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦
          transferredLevelSimulator (fun m ↦ P_step m) (fun m ↦ R_step m) L fTilde ℓ (X_ref ω) -
          transferredLevelSimulator (fun m ↦ P_step m) (fun m ↦ R_step m) L fTilde (ℓ - 1)
            (X_ref ω)) μ :=
  hilbertVariance_mlmcTransferredEstimator_eq_of_step hM
    (fun m _ ↦ (P_step m).continuous.measurable) (fun m _ ↦ (R_step m).continuous.measurable)
    hf_meas hX_ref (fun m _ _ hY ↦ (P_step m).comp_memLp' hY)
    (fun m _ _ hY ↦ (R_step m).comp_memLp' hY) hf_mem hX_id hindep

/-- Unbiased MSE identity for `mlmcTransferredEstimator` with continuous linear step operators. -/
theorem hilbertMSE_mlmcTransferredEstimator_unbiased [∀ m, InnerProductSpace ℝ (H m)]
    [∀ m, CompleteSpace (H m)] [IsProbabilityMeasure μ] (P_step : ∀ m, H m →L[ℝ] H (m + 1))
    (R_step : ∀ m, H (m + 1) →L[ℝ] H m) (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    hilbertMSE
        (mlmcTransferredEstimator L (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X)
        (∫ ω, fTilde L (X_ref ω) ∂μ) μ =
      hilbertVariance
        (mlmcTransferredEstimator L (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) μ :=
  hilbertMSE_mlmcTransferredEstimator_unbiased_of_step hM
    (fun m _ ↦ (P_step m).continuous.measurable) (fun m _ ↦ (R_step m).continuous.measurable)
    hf_meas hX_ref (fun m _ _ hY ↦ (P_step m).comp_memLp' hY)
    (fun m _ _ hY ↦ (R_step m).comp_memLp' hY) hf_mem hX_id

end TransferredCLM

end InconsistentMLMC

/-! ### Section 2.3: Matrix transfer on weighted discrete Hilbert spaces -/

namespace WeightedVec

open Matrix

/-- Continuous linear prolongation step induced by `P_mat m` on weighted discrete spaces. -/
noncomputable def stepProlongationCLM {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    [∀ m, Fact (W m).PosDef] (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) (m : ℕ) :
    WeightedVec (W m) →L[ℝ] WeightedVec (W (m + 1)) :=
  matrixCLM (W₀ := W m) (W₁ := W (m + 1)) (P_mat m)
lemma stepProlongationCLM_def {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    [∀ m, Fact (W m).PosDef] (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) (m : ℕ) :
    stepProlongationCLM P_mat m = matrixCLM (W₀ := W m) (W₁ := W (m + 1)) (P_mat m) := rfl
@[simp, grind =] lemma stepProlongationCLM_apply {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) (m : ℕ) (u : WeightedVec (W m)) :
    (stepProlongationCLM P_mat m u).toEuclidean = (P_mat m).toEuclideanLin u.toEuclidean := rfl

/-- Continuous linear restriction step induced by `R_mat m` on weighted discrete spaces. -/
noncomputable def stepRestrictionCLM {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    [∀ m, Fact (W m).PosDef] (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (m : ℕ) :
    WeightedVec (W (m + 1)) →L[ℝ] WeightedVec (W m) :=
  matrixCLM (W₀ := W (m + 1)) (W₁ := W m) (R_mat m)
lemma stepRestrictionCLM_def {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    [∀ m, Fact (W m).PosDef] (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (m : ℕ) :
    stepRestrictionCLM R_mat m = matrixCLM (W₀ := W (m + 1)) (W₁ := W m) (R_mat m) := rfl
@[simp, grind =] lemma stepRestrictionCLM_apply {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (m : ℕ)
    (u : WeightedVec (W (m + 1))) :
    (stepRestrictionCLM R_mat m u).toEuclidean = (R_mat m).toEuclideanLin u.toEuclidean := rfl

/-- Level-wise variance decomposition of `mlmcTransferredEstimator` on weighted discrete spaces
`WeightedVec (W k)` with matrix-induced transfer operators. -/
theorem hilbertVariance_mlmcTransferredEstimator_weightedVec_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    [∀ m, Fact (W m).PosDef] (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {L : ℕ} {M : ℕ → ℕ}
    {fTilde : ∀ k, WeightedVec (W k) → WeightedVec (W k)} {X_ref : Ω → WeightedVec (W L)}
    {X : ℕ → ℕ → Ω → WeightedVec (W L)} (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → WeightedVec (W k),
      MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    let P_s := fun m ↦ (stepProlongationCLM P_mat m : WeightedVec (W m) → WeightedVec (W (m + 1)))
    let R_s := fun m ↦ (stepRestrictionCLM R_mat m : WeightedVec (W (m + 1)) → WeightedVec (W m))
    hilbertVariance (mlmcTransferredEstimator L P_s R_s M fTilde X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦ transferredSimulator P_s R_s L 0 (Nat.zero_le L)
        (fTilde 0) (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦
          transferredLevelSimulator P_s R_s L fTilde ℓ (X_ref ω) -
          transferredLevelSimulator P_s R_s L fTilde (ℓ - 1) (X_ref ω)) μ :=
  hilbertVariance_mlmcTransferredEstimator_eq
    (stepProlongationCLM P_mat) (stepRestrictionCLM R_mat) hM hf_meas hX_ref hf_mem hX_id hindep

end WeightedVec

end Papers.arxiv_2311_06069
