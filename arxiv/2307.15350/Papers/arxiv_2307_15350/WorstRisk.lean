module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2307_15350.RiskDecomp
public import Papers.arxiv_2307_15350.SEM

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Worst-Risk Envelope Decomposition and Proposition 2

Formalization of Proposition 2 (`\label{optimalsol}`, `\eqref{supw}`) in Section 3 of
Philip Kennerberg and Ernst C. Wit, *Optimal worst-risk minimization in structural equation models
with random coefficients* (`arXiv:2307.15350v1`), including:

1. The general worst-risk supremum equality over $C^{1+\tau}(B)$ without shift orthogonality
   (`worstRisk_sup_general`).
2. The exact active-environment characterization of maximizing sphere weights
   (`isMaxOn_riskCombo_iff`).
3. The repaired Proposition 2 decomposition under risk-orthogonality
   (`worstRisk_sup_eq_of_riskOrthogonal`) and conditional cross-moment orthogonality
   (`worstRisk_sup_eq_of_condOrthogonal`).
4. A non-degenerate counterexample refuting the unguarded Proposition 2 equality when shifts across
   environments are correlated (`prop2_correlated_shifts_counterexample`).

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`), Section 3
(lines 368–466):
- Proposition 2: `worstRisk_sup_general`, `isMaxOn_riskCombo_iff`,
  `worstRisk_sup_eq_of_riskOrthogonal`, `worstRisk_sup_eq_of_condOrthogonal`,
  `prop2_correlated_shifts_counterexample`.

## Formalization Notes

1. Section 3, Proposition 2 `\label{optimalsol}` (lines 369–466): equality `\eqref{supw}`
   requires cross-environment shift orthogonality (`worstRisk_sup_eq_of_condOrthogonal`,
   `worstRisk_sup_eq_of_riskOrthogonal`) and fails in general (`worstRisk_sup_general`,
   `prop2_correlated_shifts_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

section WorstRiskEnvelope

variable {Ω : Type*} {p k : ℕ}

/-- **General worst-risk supremum without cross-environment shift orthogonality**: for $k \ge 1$
and $\tau \ge -1/2$, $\sup_{A' \in C^{1+\tau}(B)} R_{A'}(\beta) = \sup_{w \in \mathcal{W}}
((1 + \tau) R_{A_w}(\beta) - \tau R_O(\beta))$, and the supremum is attained at some
$w^* \in \mathcal{W}$. -/
theorem worstRisk_sup_general [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hk : 0 < k) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {A_env : Fin k → Ω → Fin (p + 1) → ℝ} (β : Fin p → ℝ)
    (hε₀_comp : ∀ r, MemLp (fun ω ↦ ε₀ ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hvA : ∀ i, MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ A_env i ω) 2 μ)
    (hε₀A : ∀ i r s, μ[fun ω ↦ ε₀ ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0) :
    let R₀ := fun b ↦ predRisk μ (semTarget (semSolution B ε₀ 0))
      (semCovariate (semSolution B ε₀ 0)) b
    let Rw := fun w b ↦ predRisk μ (semTarget (semSolution B ε₀ (weightedShift A_env w)))
      (semCovariate (semSolution B ε₀ (weightedShift A_env w))) b
    ∃ w_star ∈ unitSphereWeights k,
      sSup (outOfSampleRisks μ B ε₀ A_env (1 + τ) β) =
        sSup ((fun w ↦ (1 + τ) * Rw w β - τ * R₀ β) '' unitSphereWeights k) ∧
      sSup (outOfSampleRisks μ B ε₀ A_env (1 + τ) β) =
        (1 + τ) * Rw w_star β - τ * R₀ β ∧
      IsMaxOn (fun w ↦ (1 + τ) * Rw w β - τ * R₀ β) (unitSphereWeights k) w_star := by
  intro R₀ Rw
  have hvε₀ := memLp_semRiskVec_dotProduct_eps₀ β hY₀ hX₀
  have hRw_eq (w : Fin k → ℝ) :
      Rw w β = R₀ β + ∫ ω, (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) ^ 2 ∂μ :=
    sem_predRisk_decomp hB β hε₀_comp (memLp_weightedShift_coord hA_comp w) hvε₀
      (memLp_semRiskVec_dotProduct_weightedShift hvA w) (IdentDistrib.refl hvε₀.aemeasurable)
      (condExp_eps_mul_weightedShift_ae_zero hε₀_comp hA_comp hε₀A w)
  have hobj_eq (w : Fin k → ℝ) :
      (1 + τ) * Rw w β - τ * R₀ β =
        R₀ β + (1 + τ) * ∫ ω, (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) ^ 2 ∂μ := by
    rw [hRw_eq w]; ring
  have hcont : Continuous (fun w : Fin k → ℝ ↦ (1 + τ) * Rw w β - τ * R₀ β) := by
    simp_rw [hobj_eq, integral_dotProduct_weightedShift_sq hvA]; fun_prop
  obtain ⟨w_star, hw_star, hmax⟩ := (isCompact_unitSphereWeights k).exists_isMaxOn
    ⟨Pi.single ⟨0, hk⟩ 1, single_one_mem_unitSphereWeights ⟨0, hk⟩⟩ hcont.continuousOn
  have hle_out : ∀ r ∈ outOfSampleRisks μ B ε₀ A_env (1 + τ) β,
      r ≤ (1 + τ) * Rw w_star β - τ * R₀ β := by
    rintro r ⟨A', ε', ⟨hA'_comp, hε'_comp, hlaw', hce', w, hw, hshift⟩, rfl⟩
    have hvε' := (identDistrib_semRiskVec_dotProduct β hlaw').symm.memLp_snd hvε₀
    obtain ⟨hvA', hint_le⟩ := memLp_and_integral_dotProduct_sq_le hB (measurable_semRiskVec B β)
      (by linarith) (memLp_weightedShift_coord hA_comp w) hA'_comp
      (memLp_semRiskVec_dotProduct_weightedShift hvA w) hshift
    rw [sem_predRisk_decomp hB β hε'_comp hA'_comp hvε' hvA'
      (identDistrib_semRiskVec_dotProduct β hlaw') hce']
    calc R₀ β + ∫ ω, (semRiskVec B β ω ⬝ᵥ A' ω) ^ 2 ∂μ
        ≤ R₀ β + (1 + τ) * ∫ ω, (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) ^ 2 ∂μ := by
          linarith
      _ = (1 + τ) * Rw w β - τ * R₀ β := (hobj_eq w).symm
      _ ≤ (1 + τ) * Rw w_star β - τ * R₀ β := hmax hw
  have hmem_out (w : Fin k → ℝ) (hw : w ∈ unitSphereWeights k) :
      (1 + τ) * Rw w β - τ * R₀ β ∈ outOfSampleRisks μ B ε₀ A_env (1 + τ) β := by
    let c : ℝ := Real.sqrt (1 + τ)
    let A' : Ω → Fin (p + 1) → ℝ := fun ω ↦ c • weightedShift A_env w ω
    have hc2 : c * c = 1 + τ := Real.mul_self_sqrt (by linarith)
    have hA'_comp : ∀ r, MemLp (fun ω ↦ A' ω r) 2 μ := fun r ↦
      (memLp_weightedShift_coord hA_comp w r).const_smul c
    have hce' : ∀ r s, μ[fun ω ↦ ε₀ ω r * A' ω s | sigmaMatrix B] =ᵐ[μ] 0 := fun r s ↦ by
      rw [show (fun ω ↦ ε₀ ω r * A' ω s) = c • (fun ω ↦ ε₀ ω r * weightedShift A_env w ω s) from
        funext fun ω ↦ by simp [A', smul_eq_mul]; ring]
      filter_upwards [condExp_smul (μ := μ) c (fun ω ↦ ε₀ ω r * weightedShift A_env w ω s)
        (sigmaMatrix B), condExp_eps_mul_weightedShift_ae_zero hε₀_comp hA_comp hε₀A w r s]
        with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have hshift : InShiftSpaceDir μ (sigmaMatrix B) (1 + τ) (weightedShift A_env w) A' := by
      have hce_eq (r s : Fin (p + 1)) : μ[fun ω ↦ A' ω r * A' ω s | sigmaMatrix B] =ᵐ[μ]
          (1 + τ) • μ[fun ω ↦ weightedShift A_env w ω r * weightedShift A_env w ω s |
            sigmaMatrix B] := by
        rw [show (fun ω ↦ A' ω r * A' ω s) =
            (1 + τ) • (fun ω ↦ weightedShift A_env w ω r * weightedShift A_env w ω s) from
          funext fun ω ↦ by simp only [A', Pi.smul_apply, smul_eq_mul]; rw [← hc2]; ring]
        exact condExp_smul (μ := μ) (1 + τ) _ (sigmaMatrix B)
      filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ hce_eq r s] with ω hω
      rw [show (1 + τ) • condSecondMoment μ (sigmaMatrix B) (weightedShift A_env w) ω -
          condSecondMoment μ (sigmaMatrix B) A' ω = 0 from by
        ext r s; simp [condSecondMoment_apply, hω r s]]
      exact Matrix.PosSemidef.zero
    have hvA' : MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ A' ω) 2 μ := by
      rw [show (fun ω ↦ semRiskVec B β ω ⬝ᵥ A' ω) =
          fun ω ↦ c * (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) from funext fun ω ↦ by
        simp only [A', dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _]
      exact (memLp_semRiskVec_dotProduct_weightedShift hvA w).const_mul c
    refine ⟨A', ε₀, ⟨hA'_comp, hε₀_comp, IdentDistrib.refl
      (hB.aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun i ↦
        (hε₀_comp i).aestronglyMeasurable.aemeasurable)), hce', ⟨w, hw, hshift⟩⟩, ?_⟩
    rw [sem_predRisk_decomp hB β hε₀_comp hA'_comp hvε₀ hvA'
      (IdentDistrib.refl hvε₀.aemeasurable) hce',
      show ∫ ω, (semRiskVec B β ω ⬝ᵥ A' ω) ^ 2 ∂μ =
        (1 + τ) * ∫ ω, (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) ^ 2 ∂μ from by
      simp_rw [show ∀ ω, (semRiskVec B β ω ⬝ᵥ A' ω) ^ 2 =
          (1 + τ) * (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) ^ 2 from fun ω ↦ by
        have hdot : semRiskVec B β ω ⬝ᵥ A' ω =
            c * (semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) := by
          simp only [A', dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
        rw [hdot, mul_pow, show c ^ 2 = c * c from sq c, hc2], integral_const_mul], hobj_eq w]
  have hmax_out : IsGreatest (outOfSampleRisks μ B ε₀ A_env (1 + τ) β)
      ((1 + τ) * Rw w_star β - τ * R₀ β) := ⟨hmem_out w_star hw_star, hle_out⟩
  have hmax_img : IsGreatest ((fun w ↦ (1 + τ) * Rw w β - τ * R₀ β) '' unitSphereWeights k)
      ((1 + τ) * Rw w_star β - τ * R₀ β) :=
    ⟨⟨w_star, hw_star, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩
  refine ⟨w_star, hw_star, ?_, hmax_out.csSup_eq, hmax⟩
  rw [hmax_out.csSup_eq, hmax_img.csSup_eq]

/-- Exact active-environment characterization of optimal sphere weights in Proposition 2: for $k
\ge 1$ and $\tau \ge -1/2$, $w^* \in \mathcal{W}$ maximizes
$\frac{1}{2} R_+^w(\beta) + \frac{1 + 2\tau}{2} R_\Delta^w(\beta)$ on $\mathcal{W}$ if and only
if $w^*_i = 0$ whenever $R_i(\beta) < \max_l R_l(\beta)$, with maximum value
$\mathrm{worstRiskSup}\,\tau\,R_0\,R\,\beta$. -/
theorem isMaxOn_riskCombo_iff (hk : 0 < k) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ) (β : Fin p → ℝ)
    {w : Fin k → ℝ} (hw : w ∈ unitSphereWeights k) :
    IsMaxOn (fun u ↦ (1 / 2) * riskPlus u R₀ R β + ((1 + 2 * τ) / 2) * riskDelta u R₀ R β)
        (unitSphereWeights k) w ↔
      ∀ i : Fin k, R i β < Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) →
        w i = 0 := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let M := Finset.univ.sup' hne (fun l ↦ R l β)
  have hcombo (u : Fin k → ℝ) (hu : u ∈ unitSphereWeights k) :
      (1 / 2) * riskPlus u R₀ R β + ((1 + 2 * τ) / 2) * riskDelta u R₀ R β =
        worstRiskSup τ R₀ R hk β - (1 + τ) * ∑ i : Fin k, u i ^ 2 * (M - R i β) := by
    have hsum1 : ∑ i : Fin k, u i ^ 2 * M = M := by rw [← Finset.sum_mul, hu, one_mul]
    rw [riskPlus_def, riskDelta_def, worstRiskSup_def]
    change (1 / 2) * ((∑ i, u i ^ 2 * R i β) + R₀ β) +
        ((1 + 2 * τ) / 2) * ((∑ i, u i ^ 2 * R i β) - R₀ β) =
      ((1 + τ) * M - τ * R₀ β) - (1 + τ) * ∑ i, u i ^ 2 * (M - R i β)
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1]; ring
  have hmax_val : ∀ u ∈ unitSphereWeights k,
      (1 / 2) * riskPlus u R₀ R β + ((1 + 2 * τ) / 2) * riskDelta u R₀ R β ≤
        worstRiskSup τ R₀ R hk β := fun u hu ↦ by
    rw [hcombo u hu]
    have hnn : 0 ≤ (1 + τ) * ∑ i : Fin k, u i ^ 2 * (M - R i β) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (Finset.le_sup' (fun l ↦ R l β) (Finset.mem_univ i))))
    linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun l ↦ R l β)
  let e0 : Fin k → ℝ := Pi.single i₀ 1
  have he0_mem : e0 ∈ unitSphereWeights k := single_one_mem_unitSphereWeights i₀
  have he0_val : (1 / 2) * riskPlus e0 R₀ R β + ((1 + 2 * τ) / 2) * riskDelta e0 R₀ R β =
      worstRiskSup τ R₀ R hk β := by
    rw [hcombo e0 he0_mem]
    have hsum0 : ∑ i : Fin k, e0 i ^ 2 * (M - R i β) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [M, hi₀]
        · simp [e0, hi]
    rw [hsum0, mul_zero, sub_zero]
  constructor
  · intro hmax i hi
    have hge : worstRiskSup τ R₀ R hk β ≤
        (1 / 2) * riskPlus w R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w R₀ R β :=
      he0_val ▸ hmax he0_mem
    rw [hcombo w hw] at hge
    have hsum_nonpos : ∑ j : Fin k, w j ^ 2 * (M - R j β) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (by linarith : 0 < 1 + τ)
    have hterm_nn (j : Fin k) : 0 ≤ w j ^ 2 * (M - R j β) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Finset.le_sup' (fun l ↦ R l β) (Finset.mem_univ j)))
    have hzero := le_antisymm hsum_nonpos (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hzero i
        (Finset.mem_univ i)) with hw2 | hMR
    · exact sq_eq_zero_iff.mp hw2
    · exact False.elim (hi.ne' (sub_eq_zero.mp hMR))
  · intro hzero u hu
    have hsum_eq : ∑ i : Fin k, w i ^ 2 * (M - R i β) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases lt_or_eq_of_le (Finset.le_sup' (fun l ↦ R l β) (Finset.mem_univ i)) with hlt | heq
        · simp [hzero i hlt]
        · simp [M, heq]
    have hw_val : (1 / 2) * riskPlus w R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w R₀ R β =
        worstRiskSup τ R₀ R hk β := by rw [hcombo w hw, hsum_eq, mul_zero, sub_zero]
    change (1 / 2) * riskPlus u R₀ R β + ((1 + 2 * τ) / 2) * riskDelta u R₀ R β ≤
      (1 / 2) * riskPlus w R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w R₀ R β
    rw [hw_val]; exact hmax_val u hu

/-- **Repaired Proposition 2 (`\label{optimalsol}`, risk-orthogonal form)**: when shifts across
distinct environments are risk-orthogonal ($\mathbb{E}[(v \cdot A_i)(v \cdot A_j)] = 0$ for
$i \neq j$), the worst-case risk over $C^{1+\tau}(B)$ equals $\frac{1}{2} R^{w^*}_+(\beta) +
\frac{1 + 2\tau}{2} R^{w^*}_\Delta(\beta) = \mathrm{worstRiskSup}\,\tau\,R_O\,R\,\beta$. -/
theorem worstRisk_sup_eq_of_riskOrthogonal [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hk : 0 < k) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin k → Ω → Fin (p + 1) → ℝ} (β : Fin p → ℝ)
    (hε₀_comp : ∀ r, MemLp (fun ω ↦ ε₀ ω r) 2 μ)
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hεA : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hε₀A : ∀ i r s, μ[fun ω ↦ ε₀ ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (horth : ∀ i j : Fin k, i ≠ j →
      ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) * (semRiskVec B β ω ⬝ᵥ A_env j ω) ∂μ = 0) :
    let R₀ := fun b ↦ predRisk μ (semTarget (semSolution B ε₀ 0))
      (semCovariate (semSolution B ε₀ 0)) b
    let R := fun i b ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
      (semCovariate (semSolution B (ε_env i) (A_env i))) b
    ∃ w_star ∈ unitSphereWeights k,
      sSup (outOfSampleRisks μ B ε₀ A_env (1 + τ) β) =
        (1 / 2) * riskPlus w_star R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w_star R₀ R β ∧
      sSup (outOfSampleRisks μ B ε₀ A_env (1 + τ) β) = worstRiskSup τ R₀ R hk β ∧
      (∀ i : Fin k, R i β < Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) →
        w_star i = 0) := by
  intro R₀ R
  have hvε₀ := memLp_semRiskVec_dotProduct_eps₀ β hY₀ hX₀
  have hmem (i : Fin k) := memLp_semRiskVec_dotProduct_env β hvε₀ (hY i) (hX i) (hlaw i)
  have hvA (i : Fin k) := (hmem i).2
  have hR_eq (i : Fin k) :
      R i β = R₀ β + ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) ^ 2 ∂μ :=
    sem_predRisk_decomp hB β (hε_comp i) (hA_comp i) (hmem i).1 (hvA i)
      (identDistrib_semRiskVec_dotProduct β (hlaw i)) (hεA i)
  have hRw_eq (w : Fin k → ℝ) (hw : w ∈ unitSphereWeights k) :
      predRisk μ (semTarget (semSolution B ε₀ (weightedShift A_env w)))
        (semCovariate (semSolution B ε₀ (weightedShift A_env w))) β =
        ∑ i : Fin k, w i ^ 2 * R i β := by
    rw [sem_predRisk_decomp hB β hε₀_comp (memLp_weightedShift_coord hA_comp w) hvε₀
      (memLp_semRiskVec_dotProduct_weightedShift hvA w) (IdentDistrib.refl hvε₀.aemeasurable)
      (condExp_eps_mul_weightedShift_ae_zero hε₀_comp hA_comp hε₀A w),
      integral_dotProduct_weightedShift_sq hvA w]
    have hdiag : ∑ i : Fin k, ∑ j : Fin k, (w i * w j) *
        ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) * (semRiskVec B β ω ⬝ᵥ A_env j ω) ∂μ =
        ∑ i : Fin k, w i ^ 2 * ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [horth i j hji.symm, mul_zero])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        simp_rw [sq]
    rw [hdiag]
    calc R₀ β + ∑ i : Fin k, w i ^ 2 * ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) ^ 2 ∂μ
        = (∑ i : Fin k, w i ^ 2 * R₀ β) +
            ∑ i : Fin k, w i ^ 2 * ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) ^ 2 ∂μ := by
          rw [← Finset.sum_mul, hw, one_mul]
      _ = ∑ i : Fin k, w i ^ 2 * R i β := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hR_eq i, mul_add]
  obtain ⟨w_star, hw_star, _, hsup_w, hmax_w⟩ :=
    worstRisk_sup_general hk hτ hB β hε₀_comp hA_comp hY₀ hX₀ hvA hε₀A
  have hcombo_w (w : Fin k → ℝ) (hw : w ∈ unitSphereWeights k) :
      (1 + τ) * predRisk μ (semTarget (semSolution B ε₀ (weightedShift A_env w)))
        (semCovariate (semSolution B ε₀ (weightedShift A_env w))) β - τ * R₀ β =
        (1 / 2) * riskPlus w R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w R₀ R β := by
    rw [hRw_eq w hw, riskPlus_def, riskDelta_def]; ring
  have hmax_combo :
      IsMaxOn (fun u ↦ (1 / 2) * riskPlus u R₀ R β + ((1 + 2 * τ) / 2) * riskDelta u R₀ R β)
        (unitSphereWeights k) w_star := fun w hw ↦ by
    change (1 / 2) * riskPlus w R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w R₀ R β ≤
      (1 / 2) * riskPlus w_star R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w_star R₀ R β
    rw [← hcombo_w w hw, ← hcombo_w w_star hw_star]; exact hmax_w hw
  have hchar := (isMaxOn_riskCombo_iff hk hτ R₀ R β hw_star).mp hmax_combo
  refine ⟨w_star, hw_star, ?_, ?_, hchar⟩
  · rw [hsup_w, hcombo_w w_star hw_star]
  · have hsum_eq : ∑ i : Fin k, w_star i ^ 2 *
        (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) - R i β) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases lt_or_eq_of_le (Finset.le_sup' (fun l ↦ R l β) (Finset.mem_univ i)) with hlt | heq
        · simp [hchar i hlt]
        · simp [heq]
    have h1 : ∑ i : Fin k, w_star i ^ 2 * R i β =
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) := by
      have h2 : ∑ i : Fin k, w_star i ^ 2 *
          Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) =
          Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) := by
        rw [← Finset.sum_mul, hw_star, one_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum_eq; linarith
    rw [hsup_w, hcombo_w w_star hw_star]; simp only [riskPlus_def, riskDelta_def, worstRiskSup_def,
      h1]; ring

/-- **Repaired Proposition 2 (`\label{optimalsol}`, conditional cross-moment form)**: when shifts
across distinct environments satisfy $\mathbb{E}[A_i A_j^\top \mid B] = 0$ a.s. for $i \neq j$,
the worst-case risk over $C^{1+\tau}(B)$ equals $\frac{1}{2} R^{w^*}_+(\beta) +
\frac{1 + 2\tau}{2} R^{w^*}_\Delta(\beta) = \mathrm{worstRiskSup}\,\tau\,R_O\,R\,\beta$. -/
theorem worstRisk_sup_eq_of_condOrthogonal [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hk : 0 < k) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin k → Ω → Fin (p + 1) → ℝ} (β : Fin p → ℝ)
    (hε₀_comp : ∀ r, MemLp (fun ω ↦ ε₀ ω r) 2 μ)
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hεA : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hε₀A : ∀ i r s, μ[fun ω ↦ ε₀ ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (horth : ∀ i j : Fin k, i ≠ j →
      ∀ᵐ ω ∂μ, condCrossMoment μ (sigmaMatrix B) (A_env i) (A_env j) ω = 0) :
    let R₀ := fun b ↦ predRisk μ (semTarget (semSolution B ε₀ 0))
      (semCovariate (semSolution B ε₀ 0)) b
    let R := fun i b ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
      (semCovariate (semSolution B (ε_env i) (A_env i))) b
    ∃ w_star ∈ unitSphereWeights k,
      sSup (outOfSampleRisks μ B ε₀ A_env (1 + τ) β) =
        (1 / 2) * riskPlus w_star R₀ R β + ((1 + 2 * τ) / 2) * riskDelta w_star R₀ R β ∧
      sSup (outOfSampleRisks μ B ε₀ A_env (1 + τ) β) = worstRiskSup τ R₀ R hk β ∧
      (∀ i : Fin k, R i β < Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun l ↦ R l β) →
        w_star i = 0) := by
  have hvε₀ := memLp_semRiskVec_dotProduct_eps₀ β hY₀ hX₀
  have hvA (i : Fin k) := (memLp_semRiskVec_dotProduct_env β hvε₀ (hY i) (hX i) (hlaw i)).2
  have horth_risk (i j : Fin k) (hij : i ≠ j) :
      ∫ ω, (semRiskVec B β ω ⬝ᵥ A_env i ω) * (semRiskVec B β ω ⬝ᵥ A_env j ω) ∂μ = 0 := by
    refine integral_dotProduct_mul_eq_zero_of_condExp hB (measurable_semRiskVec B β)
      (hA_comp i) (hA_comp j) (hvA i) (hvA j) fun r s ↦ ?_
    filter_upwards [horth i j hij] with ω hω
    have h0 := congrFun (congrFun hω r) s
    simpa only [condCrossMoment_apply, Matrix.zero_apply, Pi.zero_apply] using h0
  exact worstRisk_sup_eq_of_riskOrthogonal hk hτ hB β hε₀_comp hε_comp hA_comp hY₀ hX₀ hY hX hlaw
    hεA hε₀A horth_risk

/-- Concrete non-degenerate counterexample refuting unguarded Proposition 2 (`\label{optimalsol}`,
lines 369–466 of `arXiv:2307.15350v1`) when shifts across environments are correlated: on `Bool`
with uniform probability measure, $p = 1$, $k = 2$, $B \equiv \frac{1}{2} I_2$ ($B \neq 0$),
$\varepsilon(\mathrm{true}) = (1, 1)$, $\varepsilon(\mathrm{false}) = (-1, -1)$ (so $G^O = [[4]]$
is positive definite), $A_1 = A_2 = (1/2, 0)$, $\tau = 0$, and $\beta = 0$, the weight
$w = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathcal{W}$ yields $A_w = (\sqrt{2}/2, 0) \in C^1_w \subseteq
C^1$ with $R_{A_w}(0) = 6$, while $\frac{1}{2} R^{w^*}_+(0) + \frac{1}{2} R^{w^*}_\Delta(0) = 5
< 6$ for every $w^* \in \mathcal{W}$. -/
theorem prop2_correlated_shifts_counterexample :
    let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let B : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal fun _ ↦ (2⁻¹ : ℝ)
    let ε : Bool → Fin 2 → ℝ := fun b _ ↦ if b then 1 else -1
    let A_env : Fin 2 → Bool → Fin 2 → ℝ := fun _ _ r ↦ if r = 0 then (2⁻¹ : ℝ) else 0
    let β : Fin 1 → ℝ := 0
    let w : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
    let R₀ := fun b ↦ predRisk μ (semTarget (semSolution B ε 0))
      (semCovariate (semSolution B ε 0)) b
    let R := fun i b ↦ predRisk μ (semTarget (semSolution B ε (A_env i)))
      (semCovariate (semSolution B ε (A_env i))) b
    let A_w := weightedShift A_env w
    IsProbabilityMeasure μ ∧
      (∀ ω, B ω ≠ 0 ∧ IsUnit (1 - B ω).det) ∧
      (covSecondMoment μ (semCovariate (semSolution B ε 0))).PosDef ∧
      w ∈ unitSphereWeights 2 ∧
      IsOutOfSampleShift μ B ε A_env 1 A_w ε ∧
      predRisk μ (semTarget (semSolution B ε A_w)) (semCovariate (semSolution B ε A_w)) β = 6 ∧
      (∀ w_star ∈ unitSphereWeights 2,
        (1 / 2) * riskPlus w_star R₀ R β + (1 / 2) * riskDelta w_star R₀ R β = 5) ∧
      (∀ w_star ∈ unitSphereWeights 2,
        (1 / 2) * riskPlus w_star R₀ R β + (1 / 2) * riskDelta w_star R₀ R β <
          predRisk μ (semTarget (semSolution B ε A_w)) (semCovariate (semSolution B ε A_w)) β) ∧
      sSup (outOfSampleRisks μ B ε A_env 1 β) = 6 := by
  intro μ B ε A_env β w R₀ R A_w
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hB_ok : ∀ ω, B ω ≠ 0 ∧ IsUnit (1 - B ω).det := fun _ ↦ by
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h00 := congrFun (congrFun h0 0) 0; norm_num [B] at h00
    · have hsub : 1 - B true = Matrix.diagonal fun _ : Fin 2 ↦ (2⁻¹ : ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
      change IsUnit (1 - B true).det
      rw [hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
      exact Ne.isUnit (by norm_num)
  have hinv : ∀ b : Bool, (1 - B b)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun _ ↦ by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hint_bool (f : Bool → ℝ) : ∫ ω, f ω ∂μ = 2⁻¹ * f true + 2⁻¹ * f false := by
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    dsimp only [μ]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have hGO : covSecondMoment μ (semCovariate (semSolution B ε 0)) =
      Matrix.of fun _ _ : Fin 1 ↦ (4 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    rw [covSecondMoment_apply, hint_bool]
    simp only [semCovariate_apply, semSolution_apply, hinv, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul, ε]
    norm_num
  have hGO_pd : (covSecondMoment μ (semCovariate (semSolution B ε 0))).PosDef := by
    rw [hGO]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    nlinarith [sq_pos_of_ne_zero hx0]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw : w ∈ unitSphereWeights 2 := by
    simp only [mem_unitSphereWeights_iff, Fin.sum_univ_two, w, inv_pow, hsq2]; norm_num
  have hAw_val (b : Bool) : A_w b 0 = Real.sqrt 2 / 2 := by
    simp only [A_w, weightedShift_apply, Fin.sum_univ_two, A_env, ↓reduceIte, w]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  have hAw1 (b : Bool) : A_w b 1 = 0 := by
    simp [A_w, weightedShift_apply, A_env]
  have hR_Aw : predRisk μ (semTarget (semSolution B ε A_w))
      (semCovariate (semSolution B ε A_w)) β = 6 := by
    rw [predRisk_def, hint_bool]
    have hT (b : Bool) : semTarget (semSolution B ε A_w) b -
        β ⬝ᵥ semCovariate (semSolution B ε A_w) b =
        2 * (ε b 0 + A_w b 0) := by
      simp [β, semTarget_apply, semSolution_apply, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hT true, hT false, hAw_val true, hAw_val false]
    have hεt : ε true 0 = 1 := rfl
    have hεf : ε false 0 = -1 := rfl
    rw [hεt, hεf]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hR_i (i : Fin 2) : R i β = 5 := by
    dsimp only [R]; rw [predRisk_def, hint_bool]
    simp [β, semTarget_apply, semSolution_apply, hinv, ε, A_env, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    norm_num
  have hR₀ : R₀ β = 4 := by
    dsimp only [R₀]; rw [predRisk_def, hint_bool]
    simp [β, semTarget_apply, semSolution_apply, hinv, ε, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    norm_num
  have hcombo (w_star : Fin 2 → ℝ) (hw_star : w_star ∈ unitSphereWeights 2) :
      (1 / 2) * riskPlus w_star R₀ R β + (1 / 2) * riskDelta w_star R₀ R β = 5 := by
    have hsum : ∑ i : Fin 2, w_star i ^ 2 = 1 := hw_star
    simp only [riskPlus_def, riskDelta_def, hR_i, hR₀, ← Finset.sum_mul, hsum, one_mul]
    ring
  have hmB : sigmaMatrix B = ⊥ := by
    change MeasurableSpace.comap (fun _ : Bool ↦ Matrix.diagonal fun _ : Fin 2 ↦ (2⁻¹ : ℝ))
      inferInstance = ⊥
    exact MeasurableSpace.comap_const _
  have hce_eps_A (f : Bool → Fin 2 → ℝ) (hf_t : f true = f false) (r s : Fin 2) :
      μ[fun ω ↦ ε ω r * f ω s | sigmaMatrix B] =ᵐ[μ] 0 :=
    Eventually.of_forall fun ω ↦ by
      rw [hmB, condExp_bot]; simp only [Pi.zero_apply]; rw [hint_bool, hf_t]; simp [ε]
  have hmem (f : Bool → Fin 2 → ℝ) (i : Fin 2) : MemLp (fun ω ↦ f ω i) 2 μ :=
    MemLp.of_discrete (μ := μ)
  have hOOS : IsOutOfSampleShift μ B ε A_env 1 A_w ε :=
    ⟨hmem A_w, hmem ε, IdentDistrib.refl (by fun_prop),
      hce_eps_A A_w (by ext j; fin_cases j <;> simp [hAw_val, hAw1]),
      ⟨w, hw, Eventually.of_forall fun ω ↦ by
        rw [one_smul, show A_w = weightedShift A_env w from rfl, sub_self]
        exact Matrix.PosSemidef.zero⟩⟩
  have hsup : sSup (outOfSampleRisks μ B ε A_env 1 β) = 6 := by
    obtain ⟨w_best, hw_best, _, hsup_eq, hmax⟩ :=
      worstRisk_sup_general (μ := μ) (p := 1) (k := 2) (by norm_num) (τ := (0 : ℝ)) (by norm_num)
        (B := B) measurable_const (ε₀ := ε) (A_env := A_env) β (hmem ε)
        (fun i ↦ hmem (A_env i)) (MemLp.of_discrete (μ := μ))
        (fun _ ↦ MemLp.of_discrete (μ := μ)) (fun _ ↦ MemLp.of_discrete (μ := μ))
        (fun i ↦ hce_eps_A (A_env i) rfl)
    simp only [add_zero, one_mul, zero_mul, sub_zero] at hsup_eq hmax
    have h_best_le : predRisk μ (semTarget (semSolution B ε (weightedShift A_env w_best)))
        (semCovariate (semSolution B ε (weightedShift A_env w_best))) β ≤ 6 := by
      have hval : predRisk μ (semTarget (semSolution B ε (weightedShift A_env w_best)))
          (semCovariate (semSolution B ε (weightedShift A_env w_best))) β =
          4 + (w_best 0 + w_best 1) ^ 2 := by
        rw [predRisk_def, hint_bool]
        simp [β, semTarget_apply, semSolution_apply, hinv, ε, A_env, Matrix.smul_mulVec,
          Matrix.one_mulVec, Fin.sum_univ_two]
        ring
      have h1 : w_best 0 ^ 2 + w_best 1 ^ 2 = 1 := by
        simpa [mem_unitSphereWeights_iff, Fin.sum_univ_two] using hw_best
      rw [hval]; nlinarith [sq_nonneg (w_best 0 - w_best 1)]
    have h_ge : 6 ≤ predRisk μ (semTarget (semSolution B ε (weightedShift A_env w_best)))
        (semCovariate (semSolution B ε (weightedShift A_env w_best))) β := by
      rw [← hR_Aw]; exact hmax hw
    rw [hsup_eq]; exact le_antisymm h_best_le h_ge
  refine ⟨hprob, hB_ok, hGO_pd, hw, hOOS, hR_Aw, hcombo, fun w_star hw_star ↦ ?_, hsup⟩
  rw [hcombo w_star hw_star, hR_Aw]; norm_num

end WorstRiskEnvelope

end Papers.arxiv_2307_15350
