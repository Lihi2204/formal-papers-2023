module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16178.StabilityRadius
public import Papers.arxiv_2307_16178.GainUpdate
public import Papers.arxiv_2307_16178.AreaMetric
public import Papers.arxiv_2307_16178.AreaAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Guaranteed Stability Regions, Auxiliary Optimization, and Benchmark Verifications

This module integrates the stability-radius, optimal gain-update, and geometric area-metric
frameworks for perturbed static output feedback (SOF) linear systems from MirSaleh Bahavarnia and
Ahmad F. Taha, *"Quick Updates for the Perturbed Static Output Feedback Control Problem in Linear
Systems with Applications to Power Systems"* (`arXiv:2307.16178v5`), under standard Lean axioms:

1. **Updated SOF gain and closed-loop identity**: `updatedSofGain`, `updatedSofGain_zero`, and
   `updatedClosedLoopMatrix_eq_updatedSofGain`.
2. **Exact Frobenius-norm characterization of the guaranteed stability region**:
   `norm_lt_mdrp_of_lt` and `norm_optUpdateResidual_lt_mdrp_iff`.
3. **Guaranteed stability regions, area-metric monotonicity, and limiting behavior**:
   `proposition2_stability_of_rho_lt_mdrp`, `proposition2_param_mem_unitStabilitySquare`,
   `proposition2_stability_of_mem_guaranteedRegion`, `proposition2_areaMetric_monotonicity`, and
   `corollary2_areaMetric_derivatives_and_limits`.
4. **Auxiliary spectral-abscissa maximization problem**: `auxMaxSpectralAbscissa`,
   `exists_unit_vec_eq_auxMaxSpectralAbscissa`, `auxMaxSpectralAbscissa_lt_zero_iff`, and
   `zero_le_auxMaxSpectralAbscissa_iff`.
5. **Aircraft and multi-machine power system benchmarks and joint non-vacuity witnesses**:
   `ac3Fnominal`, `ac3Gopt`, `ac3Fupdated`, `ac3Fnominal_add_ac3Gopt`, `ac3_gainUpdate_eq`,
   `ndaeLinearizedStateMatrix`, `ndae_algebraic_elimination`, `lqrToSofGain`,
   `lqrToSofGain_of_mul`, `lqrToSofGain_ieeeOutputMatrix`, `updatedSofGain_lqrToSofGain`,
   `ieeeOutputMatrix`, `ieeeOutputMatrix_rank`, `ieee_dimensions_valid`, `ieee_benchmark_cases`,
   `relativePerturbationPercent`, `ac3_concrete_nonvacuity`, `ac3_end_to_end_pipeline`, and
   `concrete_nonvacuity_3x3`.

## Main declarations

- `Papers.arxiv_2307_16178.updatedSofGain`,
  `Papers.arxiv_2307_16178.updatedClosedLoopMatrix_eq_updatedSofGain`.
- `Papers.arxiv_2307_16178.norm_lt_mdrp_of_lt`,
  `Papers.arxiv_2307_16178.norm_optUpdateResidual_lt_mdrp_iff`.
- `Papers.arxiv_2307_16178.proposition2_stability_of_rho_lt_mdrp`,
  `Papers.arxiv_2307_16178.proposition2_param_mem_unitStabilitySquare`,
  `Papers.arxiv_2307_16178.proposition2_stability_of_mem_guaranteedRegion`,
  `Papers.arxiv_2307_16178.proposition2_areaMetric_monotonicity`,
  `Papers.arxiv_2307_16178.corollary2_areaMetric_derivatives_and_limits`.
- `Papers.arxiv_2307_16178.auxMaxSpectralAbscissa`,
  `Papers.arxiv_2307_16178.exists_unit_vec_eq_auxMaxSpectralAbscissa`,
  `Papers.arxiv_2307_16178.auxMaxSpectralAbscissa_lt_zero_iff`,
  `Papers.arxiv_2307_16178.zero_le_auxMaxSpectralAbscissa_iff`.
- `Papers.arxiv_2307_16178.ndaeLinearizedStateMatrix`,
  `Papers.arxiv_2307_16178.ndae_algebraic_elimination`,
  `Papers.arxiv_2307_16178.lqrToSofGain`, `Papers.arxiv_2307_16178.lqrToSofGain_of_mul`,
  `Papers.arxiv_2307_16178.lqrToSofGain_ieeeOutputMatrix`,
  `Papers.arxiv_2307_16178.updatedSofGain_lqrToSofGain`.
- `Papers.arxiv_2307_16178.ac3Fnominal`, `Papers.arxiv_2307_16178.ac3Gopt`,
  `Papers.arxiv_2307_16178.ac3Fupdated`, `Papers.arxiv_2307_16178.ac3Fnominal_add_ac3Gopt`,
  `Papers.arxiv_2307_16178.ac3_gainUpdate_eq`,
  `Papers.arxiv_2307_16178.ac3_concrete_nonvacuity`,
  `Papers.arxiv_2307_16178.ac3_end_to_end_pipeline`,
  `Papers.arxiv_2307_16178.concrete_nonvacuity_3x3`.
- `Papers.arxiv_2307_16178.ieeeOutputMatrix`, `Papers.arxiv_2307_16178.ieeeOutputMatrix_rank`,
  `Papers.arxiv_2307_16178.ieee_dimensions_valid`,
  `Papers.arxiv_2307_16178.ieee_benchmark_cases`,
  `Papers.arxiv_2307_16178.relativePerturbationPercent`.

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 4.2, Section 5, and Appendix C:
  - Proposition 2 (`root.tex:246-265`, Equations `(19a)`–`(20)`), Corollary 2
    (`root.tex:272-297`, Equations `(21)`–`(22)`), and Appendix C Equation `(29)`
    (`root.tex:722-741`): `norm_lt_mdrp_of_lt`, `norm_optUpdateResidual_lt_mdrp_iff`,
    `proposition2_stability_of_rho_lt_mdrp`, `proposition2_param_mem_unitStabilitySquare`,
    `proposition2_stability_of_mem_guaranteedRegion`, `proposition2_areaMetric_monotonicity`,
    `corollary2_areaMetric_derivatives_and_limits`.
  - Procedure 1 (`root.tex:319-328`): `updatedSofGain`, `updatedSofGain_zero`,
    `updatedClosedLoopMatrix_eq_updatedSofGain`.
  - Section 5.1 (`root.tex:330-359`), Equations `(23)`–`(24)`, and Section 5.2 (`AC3` benchmark,
    `root.tex:376-404`): `auxMaxSpectralAbscissa`,
    `exists_unit_vec_eq_auxMaxSpectralAbscissa`, `auxMaxSpectralAbscissa_lt_zero_iff`,
    `zero_le_auxMaxSpectralAbscissa_iff`, `ac3Fnominal`, `ac3Gopt`, `ac3Fupdated`,
    `ac3Fnominal_add_ac3Gopt`, `ac3_gainUpdate_eq`, `ac3_concrete_nonvacuity`,
    `ac3_end_to_end_pipeline`.
  - Section 5.3.1 (`root.tex:454-520`), Equations `(27a)`–`(27b)` and `(28)`, LQR-to-SOF gain
    conversion, and IEEE multi-machine power system benchmarks: `ndaeLinearizedStateMatrix`,
    `ndae_algebraic_elimination`, `lqrToSofGain`, `lqrToSofGain_of_mul`,
    `lqrToSofGain_ieeeOutputMatrix`, `updatedSofGain_lqrToSofGain`, `ieeeOutputMatrix`,
    `ieeeOutputMatrix_rank`, `ieee_dimensions_valid`, `ieee_benchmark_cases`,
    `relativePerturbationPercent`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_16178

open Filter Metric Polynomial Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Kronecker

/-! ### 1. Updated Static Output Feedback Gain -/

section UpdatedGain

/-- Updated static output feedback controller gain `F + gainUpdateOpt B C Δ`. -/
@[expose, nolint defsWithUnderscore]
def updatedSofGain {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  F + gainUpdateOpt B C Δ

/-- Definitional expansion of `updatedSofGain`. -/
theorem updatedSofGain_def {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) :
    updatedSofGain B C F Δ = F + gainUpdateOpt B C Δ :=
  rfl

/-- At zero plant perturbation, `updatedSofGain B C F 0` equals `F`. -/
@[simp, grind =]
theorem updatedSofGain_zero {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin m) (Fin p) ℝ) :
    updatedSofGain B C F 0 = F := by
  simp [updatedSofGain_def]

/-- Equivalence between `updatedClosedLoopMatrix` at `gainUpdateOpt B C Δ` and
`A + Δ + B * updatedSofGain B C F Δ * C`. -/
theorem updatedClosedLoopMatrix_eq_updatedSofGain {n m p : ℕ}
    (A Δ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin m) (Fin p) ℝ) :
    updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ) =
      A + Δ + B * updatedSofGain B C F Δ * C := by
  rw [updatedClosedLoopMatrix_def, updatedSofGain_def]

end UpdatedGain

/-! ### 2. Exact Frobenius-Norm Characterization of the Guaranteed Stability Region -/

section NormCharacterization

/-- Unrestricted residual bound: if `0 < n`, `closedLoopMatrix A B C F` is Hurwitz stable,
`‖Δ‖ ≤ ρ`, and `ρ < mdrp (closedLoopMatrix A B C F)`, then
`‖B * gainUpdateOpt B C Δ * C + Δ‖ < mdrp (closedLoopMatrix A B C F)` without rank or block-size
restrictions, because `gainUpdateOpt B C Δ` attains cost at most that of the zero gain update. -/
theorem norm_lt_mdrp_of_lt {n m p : ℕ} (hn : 0 < n)
    {A Δ : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F : Matrix (Fin m) (Fin p) ℝ} {ρ : ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable)
    (hΔ : ‖Δ‖ ≤ ρ) (hρ : ρ < mdrp (closedLoopMatrix A B C F)) :
    ‖B * gainUpdateOpt B C Δ * C + Δ‖ < mdrp (closedLoopMatrix A B C F) := by
  have hβ : 0 < mdrp (closedLoopMatrix A B C F) := mdrp_pos hn hnom
  have hopt : sofUpdateObjective B C Δ (gainUpdateOpt B C Δ) ≤ sofUpdateObjective B C Δ 0 :=
    isMinOn_sofUpdateObjective_gainUpdateOpt B C Δ 0
  rw [sofUpdateObjective_def, sofUpdateObjective_zero_gain] at hopt
  have hnorm_le : ‖B * gainUpdateOpt B C Δ * C + Δ‖ ≤ ‖Δ‖ := by
    have hsq := Real.sqrt_le_sqrt hopt
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
  linarith

private lemma sin_pi_div_two_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    0 < Real.sin (Real.pi * x / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity [Real.pi_pos, hx.1]
  · nlinarith [Real.pi_pos, hx.2]

private lemma sin_pi_div_two_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ Real.sin (Real.pi * x / 2) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity [Real.pi_pos, hx.1]
  · nlinarith [Real.pi_pos, hx.2]

private lemma sin_mul_sin_lt_div_iff {β ρ τ θ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hτ : τ ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Icc 0 1) :
    Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2) < β / ρ ↔
      (ρ < β ∨ (β ≤ ρ ∧ (τ, θ) ∈ guaranteedRegion (kappaRatio β ρ))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set sτ := Real.sin (Real.pi * τ / 2)
  set sθ := Real.sin (Real.pi * θ / 2)
  have hsτ_pos : 0 < sτ := sin_pi_div_two_pos_of_mem_Ioc hτ
  have hsτ_le : sτ ≤ 1 := Real.sin_le_one _
  have hsθ_nn : 0 ≤ sθ := sin_pi_div_two_nonneg_of_mem_Icc hθ
  have hsθ_le : sθ ≤ 1 := Real.sin_le_one _
  by_cases hρβ : ρ < β
  · have hone_lt : (1 : ℝ) < β / ρ := (one_lt_div hρ).mpr hρβ
    have hprod_le : sτ * sθ ≤ 1 := by
      calc
        sτ * sθ ≤ 1 * 1 := mul_le_mul hsτ_le hsθ_le hsθ_nn zero_le_one
        _ = 1 := one_mul 1
    exact ⟨fun _ ↦ Or.inl hρβ, fun _ ↦ hprod_le.trans_lt hone_lt⟩
  · have hβρ : β ≤ ρ := not_lt.mp hρβ
    let κ := kappaRatio β ρ
    have hκ_pos : 0 < κ := by
      dsimp only [κ]
      rw [kappaRatio_def]
      exact mul_pos (by positivity) (Real.arcsin_pos.mpr (div_pos hβ hρ))
    have hκ_le : κ ≤ 1 := by
      dsimp only [κ]
      rw [kappaRatio_def]
      calc
        (2 / Real.pi) * Real.arcsin (β / ρ) ≤ (2 / Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (by positivity)
        _ = 1 := by field_simp [hpi.ne']
    have hsκ : Real.sin (Real.pi * κ / 2) = β / ρ := by
      have harg : Real.pi * κ / 2 = Real.arcsin (β / ρ) := by
        dsimp only [κ]
        rw [kappaRatio_def]
        field_simp [hpi.ne']
      rw [harg, Real.sin_arcsin (by linarith [div_pos hβ hρ]) ((div_le_one hρ).mpr hβρ)]
    rw [mem_guaranteedRegion, mem_checkRegion, mem_tildeRegion]
    by_cases hτκ : τ < κ
    · have hmem : (τ, θ) ∈ Set.Ioo 0 κ ×ˢ Set.Icc 0 1 ∨
          (τ ∈ Set.Icc κ 1 ∧ θ ∈ Set.Ico 0 (regionAngleBound τ κ)) :=
        Or.inl ⟨⟨hτ.1, hτκ⟩, hθ⟩
      have hsτ_lt : sτ < β / ρ := by
        rw [← hsκ]
        apply Real.strictMonoOn_sin
        · exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
        · exact ⟨by nlinarith, by nlinarith⟩
        · nlinarith
      have hlt : sτ * sθ < β / ρ := by
        calc
          sτ * sθ ≤ sτ * 1 := mul_le_mul_of_nonneg_left hsθ_le hsτ_pos.le
          _ = sτ := mul_one sτ
          _ < β / ρ := hsτ_lt
      exact ⟨fun _ ↦ Or.inr ⟨hβρ, hmem⟩, fun _ ↦ hlt⟩
    · have hκτ : κ ≤ τ := not_lt.mp hτκ
      have hnot_check : ¬ (τ ∈ Set.Ioo 0 κ ∧ θ ∈ Set.Icc 0 1) :=
        fun ⟨h1, _⟩ ↦ hτκ h1.2
      have hmem_iff :
          ((τ ∈ Set.Ioo 0 κ ∧ θ ∈ Set.Icc 0 1) ∨
            (τ ∈ Set.Icc κ 1 ∧ θ ∈ Set.Ico 0 (regionAngleBound τ κ))) ↔
          θ < regionAngleBound τ κ := by
        refine ⟨?_, fun h ↦ Or.inr ⟨⟨hκτ, hτ.2⟩, ⟨hθ.1, h⟩⟩⟩
        rintro (hc | ⟨_, h2⟩)
        · exact absurd hc hnot_check
        · exact h2.2
      let α := regionAngleBound τ κ
      have hα_mem : α ∈ Set.Icc κ 1 := regionAngleBound_mem_Icc ⟨hκ_pos, hκ_le⟩ ⟨hκτ, hτ.2⟩
      have hα_nn : 0 ≤ α := le_trans hκ_pos.le hα_mem.1
      have hα_le : α ≤ 1 := hα_mem.2
      have hsκ_pos : 0 < Real.sin (Real.pi * κ / 2) :=
        sin_pi_div_two_pos_of_mem_Ioc ⟨hκ_pos, hκ_le⟩
      have hratio_le : Real.sin (Real.pi * κ / 2) / sτ ≤ 1 := by
        rw [div_le_one hsτ_pos]
        apply Real.strictMonoOn_sin.monotoneOn
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
        · nlinarith
      have hsα : Real.sin (Real.pi * α / 2) = (β / ρ) / sτ := by
        have harg : Real.pi * α / 2 = Real.arcsin (Real.sin (Real.pi * κ / 2) / sτ) := by
          dsimp only [α]
          rw [regionAngleBound_def]
          field_simp [hpi.ne']
          rfl
        rw [harg, Real.sin_arcsin (by linarith [div_pos hsκ_pos hsτ_pos]) hratio_le, hsκ]
      have hsin_lt_iff : sθ < (β / ρ) / sτ ↔ θ < α := by
        rw [← hsα]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_contra hnot_θα
          have hαθ : α ≤ θ := not_lt.mp hnot_θα
          have hle : Real.sin (Real.pi * α / 2) ≤ sθ := by
            apply Real.strictMonoOn_sin.monotoneOn
            · exact ⟨by nlinarith, by nlinarith⟩
            · exact ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
            · nlinarith
          linarith
        · apply Real.strictMonoOn_sin
          · exact ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
          · exact ⟨by nlinarith, by nlinarith⟩
          · nlinarith
      rw [lt_div_iff₀' hsτ_pos] at hsin_lt_iff
      refine ⟨fun h ↦ Or.inr ⟨hβρ, hmem_iff.mpr (hsin_lt_iff.mp h)⟩, ?_⟩
      rintro (h1 | ⟨_, h2⟩)
      · exact absurd h1 hρβ
      · exact hsin_lt_iff.mpr (hmem_iff.mp h2)

/-- Exact Frobenius-norm characterization of the guaranteed stability region: for an
SVD-parameterized perturbation `Δ` with `0 < β`, `0 < ρ`, `τ ∈ (0, 1]`, and `θ ∈ [0, 1]`, the
optimal residual norm `‖B * gainUpdateOpt B C Δ * C + Δ‖` is strictly less than `β` if and only
if either `ρ < β` or `β ≤ ρ` and `(τ, θ) ∈ guaranteedRegion (kappaRatio β ρ)`. -/
theorem norm_optUpdateResidual_lt_mdrp_iff {n m p : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p)
    {β ρ τ θ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hτ : τ ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Icc 0 1)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ)
    (hφ_c : ‖WithLp.toLp 2 φ_c‖ = 1) (hφ_s : ‖WithLp.toLp 2 φ_s‖ = 1) :
    let Δ := svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s
    ‖B * gainUpdateOpt B C Δ * C + Δ‖ < β ↔
      (ρ < β ∨ (β ≤ ρ ∧ (τ, θ) ∈ guaranteedRegion (kappaRatio β ρ))) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro Δ
  obtain ⟨_, hcost⟩ :=
    optUpdateCost_of_perturbation_param hSVD_B hSVD_C hSVD_Ω hB hC hρ hτ θ φ_c φ_s hφ_c hφ_s
  change optUpdateCost B C Δ =
    (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 at hcost
  have hsτ_nn : 0 ≤ Real.sin (Real.pi * τ / 2) :=
    (sin_pi_div_two_pos_of_mem_Ioc hτ).le
  have hsθ_nn : 0 ≤ Real.sin (Real.pi * θ / 2) :=
    sin_pi_div_two_nonneg_of_mem_Icc hθ
  have hrhs_nn : 0 ≤ ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2) := by
    positivity
  have hsq_iff : ‖B * gainUpdateOpt B C Δ * C + Δ‖ < β ↔
      ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2) < β := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hβ.le, ← sofUpdateObjective_def, ← optUpdateCost_def,
      hcost, sq_lt_sq₀ hrhs_nn hβ.le]
  rw [hsq_iff, mul_assoc, ← lt_div_iff₀' hρ]
  exact sin_mul_sin_lt_div_iff hβ hρ hτ hθ

end NormCharacterization

/-! ### 3. Guaranteed Stability Regions and Area-Metric Monotonicity -/

section GuaranteedStabilityRegions

/-- When the perturbation norm bound `ρ` is strictly smaller than `mdrp (closedLoopMatrix A B C F)`,
the updated closed-loop matrix `updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)` is Hurwitz
stable for every perturbation `Δ` with `‖Δ‖ ≤ ρ` (holding for arbitrary matrices `B` and `C`
without rank restrictions). -/
theorem proposition2_stability_of_rho_lt_mdrp {n m p : ℕ} (hn : 0 < n)
    {A Δ : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F : Matrix (Fin m) (Fin p) ℝ} {ρ : ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable)
    (hΔ_norm : ‖Δ‖ ≤ ρ) (hρ_lt : ρ < mdrp (closedLoopMatrix A B C F)) :
    (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable :=
  isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt hn hnom
    (norm_lt_mdrp_of_lt hn hnom hΔ_norm hρ_lt)

/-- For `τ ∈ (0, 1]` and `θ ∈ [0, 1]`, any perturbation `svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s`
lies in `unitStabilitySquare`, and when `ρ < mdrp (closedLoopMatrix A B C F)`, the updated
closed-loop matrix is Hurwitz stable. -/
theorem proposition2_param_mem_unitStabilitySquare {n m p : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F : Matrix (Fin m) (Fin p) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable)
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p)
    {ρ τ θ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < mdrp (closedLoopMatrix A B C F))
    (hτ : τ ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Icc 0 1)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ)
    (hφ_c : ‖WithLp.toLp 2 φ_c‖ = 1) (hφ_s : ‖WithLp.toLp 2 φ_s‖ = 1) :
    let Δ := svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s
    (τ, θ) ∈ unitStabilitySquare ∧
      (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable := by
  intro Δ
  have hβ : 0 < mdrp (closedLoopMatrix A B C F) := mdrp_pos hn hnom
  have hres : ‖B * gainUpdateOpt B C Δ * C + Δ‖ < mdrp (closedLoopMatrix A B C F) :=
    (norm_optUpdateResidual_lt_mdrp_iff hn hSVD_B hSVD_C hSVD_Ω hB hC hβ hρ hτ hθ φ_c φ_s
      hφ_c hφ_s).mpr (Or.inl hρ_lt)
  exact ⟨mem_unitStabilitySquare.mpr ⟨hτ, hθ⟩,
    isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt hn hnom hres⟩

/-- When `mdrp (closedLoopMatrix A B C F) ≤ ρ`, any SVD-parameterized perturbation `Δ` whose
angular parameters `(τ, θ)` lie in
`guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ)` yields a Hurwitz-stable
updated closed-loop matrix `updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)`. -/
theorem proposition2_stability_of_mem_guaranteedRegion {n m p : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F : Matrix (Fin m) (Fin p) ℝ}
    {U_B : Matrix.unitaryGroup (Fin n) ℝ} {σ_B : Fin (min n m) → ℝ}
    {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    {U_C : Matrix.unitaryGroup (Fin p) ℝ} {σ_C : Fin (min p n) → ℝ}
    {V_C : Matrix.unitaryGroup (Fin n) ℝ}
    {U_Ω : Matrix.unitaryGroup (Fin (n * n)) ℝ} {σ_Ω : Fin (min (n * n) (p * m)) → ℝ}
    {V_Ω : Matrix.unitaryGroup (Fin (p * m)) ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable)
    (hSVD_B : Matrix.IsUnitaryFullSVD B U_B σ_B V_B)
    (hSVD_C : Matrix.IsUnitaryFullSVD C U_C σ_C V_C)
    (hSVD_Ω : Matrix.IsUnitaryFullSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
      U_Ω σ_Ω V_Ω)
    (hB : B.rank = m) (hC : C.rank = p)
    {ρ τ θ : ℝ} (hρ : 0 < ρ)
    (hβ_le : mdrp (closedLoopMatrix A B C F) ≤ ρ)
    (hτ : τ ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Icc 0 1)
    (φ_c : Fin (p * m) → ℝ) (φ_s : Fin (n * n - p * m) → ℝ)
    (hφ_c : ‖WithLp.toLp 2 φ_c‖ = 1) (hφ_s : ‖WithLp.toLp 2 φ_s‖ = 1)
    (hmem : (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ)) :
    let Δ := svdPerturbation ρ τ θ U_B V_C U_Ω φ_c φ_s
    (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable := by
  intro Δ
  have hβ : 0 < mdrp (closedLoopMatrix A B C F) := mdrp_pos hn hnom
  have hres : ‖B * gainUpdateOpt B C Δ * C + Δ‖ < mdrp (closedLoopMatrix A B C F) :=
    (norm_optUpdateResidual_lt_mdrp_iff hn hSVD_B hSVD_C hSVD_Ω hB hC hβ hρ hτ hθ φ_c φ_s
      hφ_c hφ_s).mpr (Or.inr ⟨hβ_le, hmem⟩)
  exact isHurwitzStable_updatedClosedLoopMatrix_of_norm_lt hn hnom hres

/-- Monotonicity of the geometric area metric `areaPercent`, `areaMetricRho`, and `areaMetricBeta`
for a Hurwitz-stable nominal closed-loop system. -/
theorem proposition2_areaMetric_monotonicity {n m p : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F : Matrix (Fin m) (Fin p) ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn areaPercent (Set.Ioc 0 1) ∧
      StrictAntiOn (areaMetricRho (mdrp (closedLoopMatrix A B C F)))
        (Set.Ici (mdrp (closedLoopMatrix A B C F))) ∧
      StrictMonoOn (areaMetricBeta ρ) (Set.Ioc 0 ρ) :=
  ⟨strictMonoOn_areaPercent,
    strictAntiOn_areaMetricRho (mdrp_pos hn hnom),
    strictMonoOn_areaMetricBeta hρ⟩

/-- Explicit derivative formulas and boundary/asymptotic limits of `areaMetricRho` and
`areaMetricBeta` for a Hurwitz-stable nominal closed-loop system. -/
theorem corollary2_areaMetric_derivatives_and_limits {n m p : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {F : Matrix (Fin m) (Fin p) ℝ}
    (hnom : (closedLoopMatrix A B C F).IsHurwitzStable) {ρ : ℝ} (hρ : 0 < ρ) :
    let β : ℝ := mdrp (closedLoopMatrix A B C F)
    (∀ r : ℝ, β < r →
      HasDerivAt (areaMetricRho β)
        (-(2 / (Real.pi * r)) *
          ∫ τ in (kappaRatio β r)..1,
            (β / r) / Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / r) ^ 2)) r) ∧
      Filter.Tendsto (deriv (areaMetricRho β)) (𝓝[>] β) (𝓝 (-(2 / (Real.pi * β)))) ∧
      Filter.Tendsto (deriv (areaMetricRho β)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (areaMetricRho β) (𝓝[>] β) (𝓝 1) ∧
      Filter.Tendsto (areaMetricRho β) Filter.atTop (𝓝 0) ∧
      (∀ b : ℝ, 0 < b → b < ρ →
        HasDerivAt (areaMetricBeta ρ)
          ((2 / (Real.pi * ρ)) *
            ∫ τ in (kappaRatio b ρ)..1,
              (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (b / ρ) ^ 2))⁻¹) b) ∧
      Filter.Tendsto (deriv (areaMetricBeta ρ)) (𝓝[>] 0) Filter.atTop ∧
      Filter.Tendsto (deriv (areaMetricBeta ρ)) (𝓝[<] ρ) (𝓝 (2 / (Real.pi * ρ))) ∧
      Filter.Tendsto (areaMetricBeta ρ) (𝓝[>] 0) (𝓝 0) ∧
      Filter.Tendsto (areaMetricBeta ρ) (𝓝[<] ρ) (𝓝 1) := by
  intro β
  have hβ : 0 < β := mdrp_pos hn hnom
  exact ⟨fun r hr ↦ hasDerivAt_areaMetricRho hβ hr,
    tendsto_deriv_areaMetricRho_nhdsWithin_right hβ,
    tendsto_deriv_areaMetricRho_atTop hβ,
    tendsto_areaMetricRho_nhdsWithin_right hβ,
    tendsto_areaMetricRho_atTop hβ,
    fun b hb0 hbρ ↦ hasDerivAt_areaMetricBeta hb0 hbρ,
    tendsto_deriv_areaMetricBeta_nhdsWithin_zero hρ,
    tendsto_deriv_areaMetricBeta_nhdsWithin_left hρ,
    tendsto_areaMetricBeta_nhdsWithin_zero hρ,
    tendsto_areaMetricBeta_nhdsWithin_left hρ⟩

end GuaranteedStabilityRegions

/-! ### 4. Auxiliary Spectral-Abscissa Maximization Problem -/

section AuxiliaryOptimization

/-- Auxiliary optimization objective
`sSup { r | ∃ v ≠ 0, r = α(𝒜 + β • vecLinearEquiv.symm (‖v‖⁻¹ • v)) }` for estimating the minimum
destabilizing real perturbation of `𝒜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def auxMaxSpectralAbscissa {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    ℝ :=
  sSup { r : ℝ | ∃ v : Fin n × Fin n → ℝ,
    v ≠ 0 ∧
      r = (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
        ((‖WithLp.toLp 2 v‖)⁻¹ • v)).spectralAbscissa }

/-- Definitional expansion of `auxMaxSpectralAbscissa`. -/
theorem auxMaxSpectralAbscissa_def {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    auxMaxSpectralAbscissa 𝒜 β =
      sSup { r : ℝ | ∃ v : Fin n × Fin n → ℝ,
        v ≠ 0 ∧
          r = (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
            ((‖WithLp.toLp 2 v‖)⁻¹ • v)).spectralAbscissa } :=
  rfl

private lemma auxMaxSpectralAbscissa_set_eq_image {n : ℕ}
    (𝒜 : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    { r : ℝ | ∃ v : Fin n × Fin n → ℝ,
      v ≠ 0 ∧
        r = (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
          ((‖WithLp.toLp 2 v‖)⁻¹ • v)).spectralAbscissa } =
      (fun u : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm u.ofLp).spectralAbscissa) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin n)) 1 := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨v, hv, rfl⟩
    let nv : ℝ := ‖WithLp.toLp 2 v‖
    have hv_lp : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hnv_pos : 0 < nv := norm_pos_iff.mpr hv_lp
    let u : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (nv⁻¹ • v)
    have hu_eq : u = nv⁻¹ • WithLp.toLp 2 v := rfl
    have hu_norm : ‖u‖ = 1 := by
      rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos)]
      exact inv_mul_cancel₀ hnv_pos.ne'
    exact ⟨u, hu_norm, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hu_ne : u.ofLp ≠ 0 := by
      intro h0
      have hzero : u = 0 := (WithLp.ofLp_injective 2) h0
      rw [hzero, norm_zero] at hu
      norm_num at hu
    have hnorm1 : ‖WithLp.toLp 2 u.ofLp‖ = 1 := hu
    refine ⟨u.ofLp, hu_ne, ?_⟩
    rw [hnorm1, inv_one, one_smul]

private lemma continuous_auxMaxSpectralAbscissa_obj {n : ℕ}
    (𝒜 : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin n × Fin n) ↦
      (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm u.ofLp).spectralAbscissa) := by
  have hg : Continuous (fun u : EuclideanSpace ℝ (Fin n × Fin n) ↦
      (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm u.ofLp) := by
    refine continuous_matrix fun i j ↦ ?_
    simpa only [Matrix.vecLinearEquiv_symm_apply] using
      PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, i)
  have hlin : Continuous (fun u : EuclideanSpace ℝ (Fin n × Fin n) ↦
      𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm u.ofLp) :=
    continuous_const.add
      ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n × Fin n) ↦ β).smul hg)
  exact continuous_spectralAbscissa.comp hlin

/-- Attainment of `auxMaxSpectralAbscissa 𝒜 β` by a unit vector in `Fin n × Fin n → ℝ` when
`0 < n`. -/
theorem exists_unit_vec_eq_auxMaxSpectralAbscissa {n : ℕ} (hn : 0 < n)
    (𝒜 : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    ∃ v : Fin n × Fin n → ℝ,
      ‖WithLp.toLp 2 v‖ = 1 ∧
        (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v).spectralAbscissa =
          auxMaxSpectralAbscissa 𝒜 β := by
  let E := EuclideanSpace ℝ (Fin n × Fin n)
  let f : E → ℝ := fun u ↦
    (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm u.ofLp).spectralAbscissa
  have hf : Continuous f := continuous_auxMaxSpectralAbscissa_obj 𝒜 β
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  let i₀ : Fin n := ⟨0, hn⟩
  let u₀ : E := WithLp.toLp 2 (Pi.single (i₀, i₀) (1 : ℝ))
  have hu₀ : u₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq,
      Finset.sum_eq_single (i₀, i₀)]
    · simp [u₀]
    · intro x _ hx
      simp [u₀, hx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  obtain ⟨u, hu, hsup⟩ := (hcomp.image hf).sSup_mem ⟨f u₀, u₀, hu₀, rfl⟩
  rw [← auxMaxSpectralAbscissa_set_eq_image 𝒜 β, ← auxMaxSpectralAbscissa_def 𝒜 β] at hsup
  refine ⟨u.ofLp, ?_, hsup⟩
  simpa using hu

/-- For a Hurwitz-stable matrix `𝒜` in positive dimension and `0 < β`,
`auxMaxSpectralAbscissa 𝒜 β < 0` if and only if `β < mdrp 𝒜`. -/
theorem auxMaxSpectralAbscissa_lt_zero_iff {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) {β : ℝ} (hβ : 0 < β) :
    auxMaxSpectralAbscissa 𝒜 β < 0 ↔ β < mdrp 𝒜 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro hlt
    by_contra hnot
    have hmdrp_le : mdrp 𝒜 ≤ β := not_lt.mp hnot
    obtain ⟨X₀, hX₀_spec, hX₀_norm⟩ := exists_frobenius_norm_eq_mdrp hn 𝒜
    let g : ℝ → ℝ := fun t ↦ ‖X₀ + t • (1 : Matrix (Fin n) (Fin n) ℝ)‖
    have hg_cont : Continuous g :=
      continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    let T : ℝ := β + ‖X₀‖
    have hT_nn : 0 ≤ T := by positivity
    have h1_ge : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hT_norm : ‖T • (1 : Matrix (Fin n) (Fin n) ℝ)‖ = T * Real.sqrt n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT_nn]
      congr 1
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (Nat.cast_nonneg n), Matrix.frobenius_norm_def,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [Matrix.one_apply]
    have hT_le : T ≤ ‖T • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
      rw [hT_norm]
      exact le_mul_of_one_le_right hT_nn h1_ge
    have hgT : β ≤ g T := by
      dsimp only [g]
      have htri : ‖T • (1 : Matrix (Fin n) (Fin n) ℝ)‖ - ‖X₀‖ ≤
          ‖X₀ + T • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
        have h := norm_sub_le (X₀ + T • (1 : Matrix (Fin n) (Fin n) ℝ)) X₀
        have heq : X₀ + T • (1 : Matrix (Fin n) (Fin n) ℝ) - X₀ =
            T • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
        rw [heq] at h
        linarith
      linarith
    have hg0 : g 0 ≤ β := by simpa [g, hX₀_norm] using hmdrp_le
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc hT_nn hg_cont.continuousOn ⟨hg0, hgT⟩
    let X : Matrix (Fin n) (Fin n) ℝ := X₀ + t • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hX_norm : ‖X‖ = β := hgt
    let v : Fin n × Fin n → ℝ := X.vec
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hX0 : X = 0 := Matrix.vec_inj.mp hv0
      rw [hX0, norm_zero] at hX_norm
      linarith
    have hv_lp_norm : ‖WithLp.toLp 2 v‖ = β := by
      refine (sq_eq_sq₀ (norm_nonneg _) hβ.le).mp ?_
      rw [EuclideanSpace.norm_sq_eq, ← hX_norm, frobenius_norm_sq_eq_vec_dotProduct]
      simp [v, dotProduct, sq]
    have hX_eq : β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
        ((‖WithLp.toLp 2 v‖)⁻¹ • v) = X := by
      rw [hv_lp_norm, map_smul, Matrix.vecLinearEquiv_symm_vec, smul_smul,
        mul_inv_cancel₀ hβ.ne', one_smul]
    have hspec_t : (𝒜 + X).spectralAbscissa = t := by
      have hsp := Matrix.spectralAbscissa_add_ofReal_smul_one (𝒜 + X₀) t
      simpa [X, hX₀_spec, add_assoc] using hsp
    have hmem_S : t ∈ { r : ℝ | ∃ w : Fin n × Fin n → ℝ,
        w ≠ 0 ∧ r = (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
          ((‖WithLp.toLp 2 w‖)⁻¹ • w)).spectralAbscissa } := by
      refine ⟨v, hv_ne, ?_⟩
      rw [hX_eq, hspec_t]
    have hbdd : BddAbove { r : ℝ | ∃ w : Fin n × Fin n → ℝ,
        w ≠ 0 ∧ r = (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm
          ((‖WithLp.toLp 2 w‖)⁻¹ • w)).spectralAbscissa } := by
      rw [auxMaxSpectralAbscissa_set_eq_image]
      exact ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n × Fin n)) 1).image
        (continuous_auxMaxSpectralAbscissa_obj 𝒜 β)).bddAbove
    have hle_sup : t ≤ auxMaxSpectralAbscissa 𝒜 β := by
      rw [auxMaxSpectralAbscissa_def]
      exact le_csSup hbdd hmem_S
    linarith [ht_mem.1]
  · intro hβ_lt
    obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_vec_eq_auxMaxSpectralAbscissa hn 𝒜 β
    have hunvec_norm : ‖(Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hvec_eq : ((Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v).vec = v := by
        rw [← Matrix.coe_vecLinearEquiv]
        exact (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).apply_symm_apply v
      rw [frobenius_norm_sq_eq_vec_dotProduct, hvec_eq, one_pow]
      have hsq := congrArg (· ^ 2) hv_norm
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq] using hsq
    have hX_norm : ‖β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v‖ = β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ, hunvec_norm, mul_one]
    have hlt_mdrp : ‖β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v‖ < mdrp 𝒜 :=
      hX_norm.symm ▸ hβ_lt
    have hstab : (𝒜 + β • (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v).IsHurwitzStable :=
      isHurwitzStable_of_frobenius_norm_lt_mdrp hn h𝒜 hlt_mdrp
    rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, hv_eq] at hstab
    exact hstab

/-- For a Hurwitz-stable matrix `𝒜` in positive dimension and `0 < β`,
`0 ≤ auxMaxSpectralAbscissa 𝒜 β` if and only if `mdrp 𝒜 ≤ β`. -/
theorem zero_le_auxMaxSpectralAbscissa_iff {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) {β : ℝ} (hβ : 0 < β) :
    0 ≤ auxMaxSpectralAbscissa 𝒜 β ↔ mdrp 𝒜 ≤ β := by
  rw [← not_lt, auxMaxSpectralAbscissa_lt_zero_iff hn h𝒜 hβ, not_lt]

end AuxiliaryOptimization

/-! ### 5. Aircraft and Multi-Machine Power System Benchmarks and Joint Non-Vacuity -/

section BenchmarkVerifications

/-- Nominal static output feedback gain matrix `F` for the `L-1011` lateral-axis (`AC3`)
benchmark (`n = 5`, `m = 2`, `p = 4`). -/
@[expose, nolint defsWithUnderscore]
def ac3Fnominal : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, -0.5057], ![0.7521, 0, -3.0713, 1.1408]]

/-- Definitional expansion of `ac3Fnominal`. -/
theorem ac3Fnominal_def :
    ac3Fnominal = Matrix.of ![![0, 0, 0, -0.5057], ![0.7521, 0, -3.0713, 1.1408]] :=
  rfl

/-- Entrywise evaluation of `ac3Fnominal`. -/
@[simp, grind =]
theorem ac3Fnominal_apply (i : Fin 2) (j : Fin 4) :
    ac3Fnominal i j = ![![0, 0, 0, -0.5057], ![0.7521, 0, -3.0713, 1.1408]] i j :=
  rfl

/-- Optimal static output feedback gain update `G*` for the `AC3` benchmark at `(0.45, 0.45)`. -/
@[expose, nolint defsWithUnderscore]
def ac3Gopt : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0.0745, -0.2034, 0.0214, -0.0939], ![0.0115, -0.0302, 0.0018, -0.0169]]

/-- Definitional expansion of `ac3Gopt`. -/
theorem ac3Gopt_def :
    ac3Gopt =
      Matrix.of ![![0.0745, -0.2034, 0.0214, -0.0939], ![0.0115, -0.0302, 0.0018, -0.0169]] :=
  rfl

/-- Entrywise evaluation of `ac3Gopt`. -/
@[simp, grind =]
theorem ac3Gopt_apply (i : Fin 2) (j : Fin 4) :
    ac3Gopt i j =
      ![![0.0745, -0.2034, 0.0214, -0.0939], ![0.0115, -0.0302, 0.0018, -0.0169]] i j :=
  rfl

/-- Updated static output feedback gain matrix `F + G*` for the `AC3` benchmark. -/
@[expose, nolint defsWithUnderscore]
def ac3Fupdated : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0.0745, -0.2034, 0.0214, -0.5996], ![0.7636, -0.0302, -3.0695, 1.1239]]

/-- Definitional expansion of `ac3Fupdated`. -/
theorem ac3Fupdated_def :
    ac3Fupdated =
      Matrix.of ![![0.0745, -0.2034, 0.0214, -0.5996], ![0.7636, -0.0302, -3.0695, 1.1239]] :=
  rfl

/-- Entrywise evaluation of `ac3Fupdated`. -/
@[simp, grind =]
theorem ac3Fupdated_apply (i : Fin 2) (j : Fin 4) :
    ac3Fupdated i j =
      ![![0.0745, -0.2034, 0.0214, -0.5996], ![0.7636, -0.0302, -3.0695, 1.1239]] i j :=
  rfl

/-- Exact matrix sum identity `ac3Fnominal + ac3Gopt = ac3Fupdated` for the `AC3` benchmark. -/
theorem ac3Fnominal_add_ac3Gopt : ac3Fnominal + ac3Gopt = ac3Fupdated := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Verification that `updatedSofGain B C ac3Fnominal Δ = ac3Fupdated` whenever
`gainUpdateOpt B C Δ = ac3Gopt`. -/
theorem ac3_gainUpdate_eq (B : Matrix (Fin 5) (Fin 2) ℝ) (C : Matrix (Fin 4) (Fin 5) ℝ)
    (Δ : Matrix (Fin 5) (Fin 5) ℝ) (hG : gainUpdateOpt B C Δ = ac3Gopt) :
    updatedSofGain B C ac3Fnominal Δ = ac3Fupdated := by
  rw [updatedSofGain_def, hG, ac3Fnominal_add_ac3Gopt]

/-- Linearized power-network state matrix `g_x - g_a * h_a⁻¹ * h_x` obtained by eliminating the
algebraic variables from a linearized differential-algebraic equation. -/
@[expose, nolint defsWithUnderscore]
def ndaeLinearizedStateMatrix {n_x n_a : ℕ}
    (g_x : Matrix (Fin n_x) (Fin n_x) ℝ) (g_a : Matrix (Fin n_x) (Fin n_a) ℝ)
    (h_x : Matrix (Fin n_a) (Fin n_x) ℝ) (h_a : Matrix (Fin n_a) (Fin n_a) ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  g_x - g_a * h_a⁻¹ * h_x

/-- Definitional expansion of `ndaeLinearizedStateMatrix`. -/
theorem ndaeLinearizedStateMatrix_def {n_x n_a : ℕ}
    (g_x : Matrix (Fin n_x) (Fin n_x) ℝ) (g_a : Matrix (Fin n_x) (Fin n_a) ℝ)
    (h_x : Matrix (Fin n_a) (Fin n_x) ℝ) (h_a : Matrix (Fin n_a) (Fin n_a) ℝ) :
    ndaeLinearizedStateMatrix g_x g_a h_x h_a = g_x - g_a * h_a⁻¹ * h_x :=
  rfl

/-- At zero algebraic-to-differential coupling `g_a = 0`, `ndaeLinearizedStateMatrix` reduces to
`g_x`. -/
@[simp, grind =]
theorem ndaeLinearizedStateMatrix_zero_coupling {n_x n_a : ℕ}
    (g_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (h_x : Matrix (Fin n_a) (Fin n_x) ℝ) (h_a : Matrix (Fin n_a) (Fin n_a) ℝ) :
    ndaeLinearizedStateMatrix g_x 0 h_x h_a = g_x := by
  simp [ndaeLinearizedStateMatrix_def]

/-- Schur-complement elimination of the linearized algebraic constraint
`h_x *ᵥ dx + h_a *ᵥ da = 0` under `IsUnit h_a.det`: solves `da = -(h_a⁻¹ *ᵥ (h_x *ᵥ dx))` and
reduces `g_x *ᵥ dx + g_a *ᵥ da + g_u *ᵥ du` to
`ndaeLinearizedStateMatrix g_x g_a h_x h_a *ᵥ dx + g_u *ᵥ du`. -/
theorem ndae_algebraic_elimination {n_x n_a m : ℕ}
    (g_x : Matrix (Fin n_x) (Fin n_x) ℝ) (g_a : Matrix (Fin n_x) (Fin n_a) ℝ)
    (g_u : Matrix (Fin n_x) (Fin m) ℝ)
    (h_x : Matrix (Fin n_a) (Fin n_x) ℝ) (h_a : Matrix (Fin n_a) (Fin n_a) ℝ)
    (hh_a : IsUnit h_a.det)
    (dx : Fin n_x → ℝ) (da : Fin n_a → ℝ) (du : Fin m → ℝ)
    (halg : h_x *ᵥ dx + h_a *ᵥ da = 0) :
    da = -(h_a⁻¹ *ᵥ (h_x *ᵥ dx)) ∧
      g_x *ᵥ dx + g_a *ᵥ da + g_u *ᵥ du =
        ndaeLinearizedStateMatrix g_x g_a h_x h_a *ᵥ dx + g_u *ᵥ du := by
  have hda_eq : h_a *ᵥ da = -(h_x *ᵥ dx) := by
    rw [add_comm] at halg
    exact add_eq_zero_iff_eq_neg.mp halg
  have hda : da = -(h_a⁻¹ *ᵥ (h_x *ᵥ dx)) := by
    calc da = (h_a⁻¹ * h_a) *ᵥ da := by
          rw [Matrix.nonsing_inv_mul h_a hh_a, Matrix.one_mulVec]
      _ = h_a⁻¹ *ᵥ (h_a *ᵥ da) := (Matrix.mulVec_mulVec da h_a⁻¹ h_a).symm
      _ = -(h_a⁻¹ *ᵥ (h_x *ᵥ dx)) := by rw [hda_eq, Matrix.mulVec_neg]
  refine ⟨hda, ?_⟩
  rw [hda, Matrix.mulVec_neg, ndaeLinearizedStateMatrix_def, Matrix.sub_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- Nominal static output feedback gain `K * Cᵀ * (C * Cᵀ)⁻¹` extracted from a state-feedback
gain `K` and output matrix `C`. -/
@[expose, nolint defsWithUnderscore]
def lqrToSofGain {n m p : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  K * Cᵀ * (C * Cᵀ)⁻¹

/-- Definitional expansion of `lqrToSofGain`. -/
theorem lqrToSofGain_def {n m p : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    lqrToSofGain K C = K * Cᵀ * (C * Cᵀ)⁻¹ :=
  rfl

/-- At zero state-feedback gain, `lqrToSofGain 0 C = 0`. -/
@[simp, grind =]
theorem lqrToSofGain_zero_left {n m p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) :
    lqrToSofGain (0 : Matrix (Fin m) (Fin n) ℝ) C = 0 := by
  simp [lqrToSofGain_def]

/-- Exact recovery of a factored static output feedback gain `F₀` from `K = F₀ * C` when `C * Cᵀ`
is nonsingular. -/
theorem lqrToSofGain_of_mul {n m p : ℕ} (F₀ : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hCC : IsUnit (C * Cᵀ).det) :
    lqrToSofGain (F₀ * C) C = F₀ := by
  rw [lqrToSofGain_def, Matrix.mul_assoc F₀ C Cᵀ, Matrix.mul_assoc F₀ (C * Cᵀ),
    Matrix.mul_nonsing_inv (C * Cᵀ) hCC, Matrix.mul_one]

/-- Closed-form updated SOF gain starting from `lqrToSofGain K C`:
`K * Cᵀ * (C * Cᵀ)⁻¹ - B.pinv * Δ * (Cᵀ.pinv)ᵀ`. -/
theorem updatedSofGain_lqrToSofGain {n m p : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    updatedSofGain B C (lqrToSofGain K C) Δ =
      K * Cᵀ * (C * Cᵀ)⁻¹ - B.pinv * Δ * (Cᵀ.pinv)ᵀ := by
  rw [updatedSofGain_def, lqrToSofGain_def, gainUpdateOpt_def, Matrix.neg_mul, Matrix.neg_mul,
    sub_eq_add_neg]

/-- Rectangular identity output matrix `C ∈ ℝ^{p × n}` with `1` on the main diagonal and `0`
elsewhere. -/
@[expose, nolint defsWithUnderscore]
def ieeeOutputMatrix (n p : ℕ) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional expansion of `ieeeOutputMatrix`. -/
theorem ieeeOutputMatrix_def (n p : ℕ) :
    ieeeOutputMatrix n p =
      Matrix.of fun (i : Fin p) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `ieeeOutputMatrix`. -/
@[simp, grind =]
theorem ieeeOutputMatrix_apply (n p : ℕ) (i : Fin p) (j : Fin n) :
    ieeeOutputMatrix n p i j = if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  rfl

private lemma ieeeOutputMatrix_mul_transpose {n p : ℕ} (hpn : p ≤ n) :
    ieeeOutputMatrix n p * (ieeeOutputMatrix n p)ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hin : (i : ℕ) < n := Nat.lt_of_lt_of_le i.2 hpn
  rw [Finset.sum_eq_single ⟨(i : ℕ), hin⟩]
  · simp only [ieeeOutputMatrix_apply, Matrix.transpose_apply, ↓reduceIte, one_mul]
    by_cases hik : i = k
    · subst hik
      simp
    · have hne : (k : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne (Ne.symm hik)
      simp [hik, hne]
  · intro j _ hj
    have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
    simp [ieeeOutputMatrix_apply, hij]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- For `C = ieeeOutputMatrix n p` with `p ≤ n`, `lqrToSofGain K C` simplifies to `K * Cᵀ`. -/
theorem lqrToSofGain_ieeeOutputMatrix {n m p : ℕ} (hpn : p ≤ n)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    lqrToSofGain K (ieeeOutputMatrix n p) = K * (ieeeOutputMatrix n p)ᵀ := by
  simp [lqrToSofGain_def, ieeeOutputMatrix_mul_transpose hpn]

/-- Full row rank of `ieeeOutputMatrix n p` whenever `p ≤ n`. -/
theorem ieeeOutputMatrix_rank {n p : ℕ} (hpn : p ≤ n) :
    (ieeeOutputMatrix n p).rank = p := by
  refine le_antisymm ?_ ?_
  · simpa using (ieeeOutputMatrix n p).rank_le_card_height
  · calc
      p = (1 : Matrix (Fin p) (Fin p) ℝ).rank := by simp
      _ = (ieeeOutputMatrix n p * (ieeeOutputMatrix n p)ᵀ).rank := by
          rw [ieeeOutputMatrix_mul_transpose hpn]
      _ ≤ (ieeeOutputMatrix n p).rank := Matrix.rank_mul_le_left _ _

/-- Validity of the multi-machine power system state, input, and output dimensions
`n = 4 * G`, `m = 2 * G`, `p = n - 3` for any number of generators `G ≥ 1`. -/
theorem ieee_dimensions_valid (G : ℕ) (hG : 1 ≤ G) :
    let n : ℕ := 4 * G
    let m : ℕ := 2 * G
    let p : ℕ := n - 3
    0 < m ∧ 0 < p ∧ p * m < n * n := by
  intro n m p
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, G = k + 1 := ⟨G - 1, by omega⟩
  have hm : 0 < m := by dsimp only [m]; omega
  have hp : 0 < p := by dsimp only [p, n]; omega
  have hlt : p * m < n * n := by
    have hn_eq : n = 4 * k + 4 := by dsimp only [n]; omega
    have hm_eq : m = 2 * k + 2 := by dsimp only [m]; omega
    have hp_eq : p = 4 * k + 1 := by dsimp only [p, n]; omega
    rw [hn_eq, hm_eq, hp_eq]
    nlinarith
  exact ⟨hm, hp, hlt⟩

/-- Dimension validity and full output-matrix rank across the IEEE 9-bus (`G = 3`), 14-bus
(`G = 5`), 39-bus (`G = 10`), and 200-bus (`G = 49`) multi-machine power system benchmarks. -/
theorem ieee_benchmark_cases :
    (0 < (6 : ℕ) ∧ 0 < (9 : ℕ) ∧ 9 * 6 < 12 * 12 ∧ (ieeeOutputMatrix 12 9).rank = 9) ∧
      (0 < (10 : ℕ) ∧ 0 < (17 : ℕ) ∧ 17 * 10 < 20 * 20 ∧ (ieeeOutputMatrix 20 17).rank = 17) ∧
      (0 < (20 : ℕ) ∧ 0 < (37 : ℕ) ∧ 37 * 20 < 40 * 40 ∧ (ieeeOutputMatrix 40 37).rank = 37) ∧
      (0 < (98 : ℕ) ∧ 0 < (193 : ℕ) ∧ 193 * 98 < 196 * 196 ∧
        (ieeeOutputMatrix 196 193).rank = 193) := by
  have h3 := ieee_dimensions_valid 3 (by norm_num)
  have h5 := ieee_dimensions_valid 5 (by norm_num)
  have h10 := ieee_dimensions_valid 10 (by norm_num)
  have h49 := ieee_dimensions_valid 49 (by norm_num)
  refine ⟨⟨h3.1, h3.2.1, h3.2.2, ieeeOutputMatrix_rank (by norm_num)⟩,
    ⟨h5.1, h5.2.1, h5.2.2, ieeeOutputMatrix_rank (by norm_num)⟩,
    ⟨h10.1, h10.2.1, h10.2.2, ieeeOutputMatrix_rank (by norm_num)⟩,
    ⟨h49.1, h49.2.1, h49.2.2, ieeeOutputMatrix_rank (by norm_num)⟩⟩

/-- Relative Frobenius-norm perturbation percentage `100 * (‖Δ‖ / ‖A₀‖)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def relativePerturbationPercent {n : ℕ}
    (A₀ Δ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  100 * (‖Δ‖ / ‖A₀‖)

/-- Definitional expansion of `relativePerturbationPercent`. -/
theorem relativePerturbationPercent_def {n : ℕ} (A₀ Δ : Matrix (Fin n) (Fin n) ℝ) :
    relativePerturbationPercent A₀ Δ = 100 * (‖Δ‖ / ‖A₀‖) :=
  rfl

/-- At zero perturbation, `relativePerturbationPercent A₀ 0 = 0`. -/
@[simp, grind =]
theorem relativePerturbationPercent_zero_right {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) :
    relativePerturbationPercent A₀ 0 = 0 := by
  simp [relativePerturbationPercent_def]

/-- `relativePerturbationPercent A₀ Δ` is always nonnegative. -/
theorem relativePerturbationPercent_nonneg {n : ℕ} (A₀ Δ : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ relativePerturbationPercent A₀ Δ := by
  rw [relativePerturbationPercent_def]
  positivity

private lemma pinv_transpose_ieeeOutputMatrix {n k : ℕ} (hkn : k ≤ n) :
    (ieeeOutputMatrix n k)ᵀ.pinv = ieeeOutputMatrix n k := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hmul : ieeeOutputMatrix n k * (ieeeOutputMatrix n k)ᵀ = 1 :=
    ieeeOutputMatrix_mul_transpose hkn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  · rw [hmul, Matrix.one_mul]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hmul]
    exact Matrix.isHermitian_one

private lemma mem_spectrum_diagonal_iff {n : ℕ} (d : Fin n → ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (Matrix.diagonal d).toComplex ↔ ∃ i : Fin n, z = (d i : ℂ) := by
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, Matrix.charpoly_diagonal, map_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero]
  rfl

private lemma isHurwitzStable_diagonal_of_neg {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i : Fin n, d i < 0) : (Matrix.diagonal d).IsHurwitzStable := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
    Matrix.spectralAbscissa_lt_iff_forall_re_lt]
  intro z hz
  obtain ⟨i, rfl⟩ := (mem_spectrum_diagonal_iff d z).mp hz
  simpa using hd i

private lemma not_isHurwitzStable_diagonal_of_nonneg {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    (i : Fin n) (hi : 0 ≤ d i) : ¬ (Matrix.diagonal d).IsHurwitzStable := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, not_lt]
  have hspec : ((d i : ℝ) : ℂ) ∈ spectrum ℂ (Matrix.diagonal d).toComplex :=
    (mem_spectrum_diagonal_iff d (d i : ℂ)).mpr ⟨i, rfl⟩
  simpa using hi.trans (by simpa using Matrix.re_le_spectralAbscissa hspec)

private lemma frobenius_norm_sq_diagonal {n : ℕ} (d : Fin n → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ i : Fin n, d i ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma ieeeOutputMatrix_mul_left {n k : ℕ} {α : Type*} (hkn : k ≤ n)
    (M : Matrix (Fin n) α ℝ) (i : Fin k) (j : α) :
    (ieeeOutputMatrix n k * M) i j = M ⟨i, Nat.lt_of_lt_of_le i.2 hkn⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, Nat.lt_of_lt_of_le i.2 hkn⟩]
  · simp
  · intro l _ hl
    have hil : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm)
    simp [hil]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma mul_transpose_ieeeOutputMatrix_right {n k : ℕ} {α : Type*} (hkn : k ≤ n)
    (M : Matrix α (Fin n) ℝ) (i : α) (j : Fin k) :
    (M * (ieeeOutputMatrix n k)ᵀ) i j = M i ⟨j, Nat.lt_of_lt_of_le j.2 hkn⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, Nat.lt_of_lt_of_le j.2 hkn⟩]
  · simp
  · intro l _ hl
    have hjl : (j : ℕ) ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm)
    simp [hjl]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma transpose_ieeeOutputMatrix_mul {n k : ℕ} {α : Type*}
    (M : Matrix (Fin k) α ℝ) (i : Fin n) (j : α) :
    ((ieeeOutputMatrix n k)ᵀ * M) i j = if hi : (i : ℕ) < k then M ⟨i, hi⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < k
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro l _ hl
      have hli : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hl (Fin.ext h)
      simp [hli]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hli : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hi (h ▸ l.2)
    simp [hli]

private lemma mul_ieeeOutputMatrix {n k : ℕ} {α : Type*}
    (M : Matrix α (Fin k) ℝ) (i : Fin n) (j : α) :
    (M * ieeeOutputMatrix n k) j i = if hi : (i : ℕ) < k then M j ⟨i, hi⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < k
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro l _ hl
      have hli : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hl (Fin.ext h)
      simp [hli]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hli : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hi (h ▸ l.2)
    simp [hli]

private lemma sof_concrete_nonvacuity_of_dims {n m p : ℕ} (hm : 0 < m) (hmp : m ≤ p)
    (hpn : p < n) :
    ∃ (A Δ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
      (ρ τ θ : ℝ),
      B.rank = m ∧ C.rank = p ∧ 0 < m ∧ 0 < p ∧ p * m < n * n ∧
      (closedLoopMatrix A B C F).IsHurwitzStable ∧
      0 < ρ ∧ mdrp (closedLoopMatrix A B C F) ≤ ρ ∧
      0 < ‖Δ‖ ∧ ‖Δ‖ ≤ ρ ∧
      ¬ (closedLoopMatrix A B C F + Δ).IsHurwitzStable ∧
      (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable ∧
      τ ∈ Set.Ioc 0 1 ∧ θ ∈ Set.Icc 0 1 ∧
      ‖Δ‖ = ρ * Real.sin (Real.pi * τ / 2) ∧
      optUpdateCost B C Δ = (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 ∧
      (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ) := by
  have hn : 0 < n := by omega
  have hp : 0 < p := lt_of_lt_of_le hm hmp
  have hmn : m ≤ n := le_trans hmp hpn.le
  have hpn_le : p ≤ n := hpn.le
  have hmp_lt_nn : p * m < n * n := Nat.mul_lt_mul_of_lt_of_lt hpn (lt_of_le_of_lt hmp hpn)
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < m then (1 : ℝ) else -1
  let B : Matrix (Fin n) (Fin m) ℝ := (ieeeOutputMatrix n m)ᵀ
  let C : Matrix (Fin p) (Fin n) ℝ := ieeeOutputMatrix n p
  let F : Matrix (Fin m) (Fin p) ℝ :=
    Matrix.of fun (i : Fin m) (j : Fin p) ↦ if (i : ℕ) = (j : ℕ) then (-2 : ℝ) else 0
  have hB_rank : B.rank = m := by
    dsimp only [B]
    rw [Matrix.rank_transpose, ieeeOutputMatrix_rank hmn]
  have hC_rank : C.rank = p := ieeeOutputMatrix_rank hpn_le
  have hBFC : B * F * C =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < m then (-2 : ℝ) else 0 := by
    ext i k
    rw [Matrix.mul_assoc, transpose_ieeeOutputMatrix_mul]
    by_cases him : (i : ℕ) < m
    · rw [dite_eq_left him, mul_ieeeOutputMatrix]
      by_cases hik : i = k
      · subst hik
        have hip : (i : ℕ) < p := Nat.lt_of_lt_of_le him hmp
        rw [dite_eq_left hip]
        simp [F, him]
      · by_cases hkp : (k : ℕ) < p
        · rw [dite_eq_left hkp]
          have hik_val : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
          simp [F, hik, hik_val]
        · rw [dite_eq_right hkp]
          simp [hik]
    · rw [dite_eq_right him]
      by_cases hik : i = k
      · subst hik
        simp [him]
      · simp [hik]
  have hCL_eq : closedLoopMatrix A B C F = -(1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [closedLoopMatrix_def, hBFC]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases him : (i : ℕ) < m <;> simp [A, him]; norm_num
    · simp [A, hij]
  have hCL_diag : closedLoopMatrix A B C F = Matrix.diagonal (fun _ : Fin n ↦ (-1 : ℝ)) := by
    rw [hCL_eq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hnom : (closedLoopMatrix A B C F).IsHurwitzStable := by
    rw [hCL_diag]
    exact isHurwitzStable_diagonal_of_neg hn _ fun _ ↦ by norm_num
  have hsymm : (closedLoopMatrix A B C F).IsSymm := by
    rw [hCL_eq]
    simp
  have hspec_neg1 : (closedLoopMatrix A B C F).spectralAbscissa = -1 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsp := Matrix.spectralAbscissa_add_ofReal_smul_one (0 : Matrix (Fin n) (Fin n) ℝ) (-1)
    simpa [hCL_eq] using hsp
  have hmdrp_eq : mdrp (closedLoopMatrix A B C F) = 1 := by
    rw [mdrp_eq_neg_spectralAbscissa_of_isSymm hn hsymm hnom, hspec_neg1]
    norm_num
  let Δ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦
      if (i : ℕ) = 0 then (2 : ℝ) else if (i : ℕ) = n - 1 then 1 / 2 else 0
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv : (0 : ℕ) = n - 1 := congrArg Fin.val h
    omega
  have hΔ_sq : ‖Δ‖ ^ 2 = 17 / 4 := by
    dsimp only [Δ]
    rw [frobenius_norm_sq_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
        (if (x : ℕ) = 0 then (2 : ℝ) else if (x : ℕ) = n - 1 then 1 / 2 else 0) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
      have hk1 : (k : ℕ) ≠ n - 1 := fun h ↦ hk.1 (Fin.ext h)
      simp [hk0, hk1]
    have h0 : (i₀ : ℕ) = 0 := rfl
    have h1 : (i₁ : ℕ) = n - 1 := rfl
    have h10 : n - 1 ≠ 0 := by omega
    rw [hrest, add_zero, h0, h1]
    simp [h10]
    norm_num
  have hΔ_norm : ‖Δ‖ = Real.sqrt 17 / 2 := by
    have h17 : (17 / 4 : ℝ) = (Real.sqrt 17 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h17] at hΔ_sq
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hΔ_sq
  have hΔ_pos : 0 < ‖Δ‖ := by rw [hΔ_norm]; positivity
  have hΔ_le4 : ‖Δ‖ ≤ (4 : ℝ) := by
    rw [hΔ_norm]
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hCL_plus_Δ : (closedLoopMatrix A B C F + Δ) =
      Matrix.diagonal fun i : Fin n ↦
        -1 + (if (i : ℕ) = 0 then (2 : ℝ) else if (i : ℕ) = n - 1 then 1 / 2 else 0) := by
    dsimp only [Δ]
    rw [hCL_diag]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hunstab : ¬ (closedLoopMatrix A B C F + Δ).IsHurwitzStable := by
    rw [hCL_plus_Δ]
    refine not_isHurwitzStable_diagonal_of_nonneg hn _ i₀ ?_
    have h0 : (i₀ : ℕ) = 0 := rfl
    simp [h0]
  have hGopt : gainUpdateOpt B C Δ =
      Matrix.of fun (a : Fin m) (b : Fin p) ↦
        if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then (-2 : ℝ) else 0 := by
    rw [gainUpdateOpt_def, show B = (ieeeOutputMatrix n m)ᵀ from rfl,
      show C = ieeeOutputMatrix n p from rfl, pinv_transpose_ieeeOutputMatrix hmn,
      pinv_transpose_ieeeOutputMatrix hpn_le]
    ext a b
    simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.of_apply]
    rw [mul_transpose_ieeeOutputMatrix_right hpn_le, ieeeOutputMatrix_mul_left hmn]
    dsimp only [Δ]
    rw [Matrix.diagonal_apply]
    have ha_ne : (a : ℕ) ≠ n - 1 := by omega
    by_cases hab : (a : ℕ) = (b : ℕ)
    · have hfin : (⟨a, Nat.lt_of_lt_of_le a.2 hmn⟩ : Fin n) =
          ⟨b, Nat.lt_of_lt_of_le b.2 hpn_le⟩ := Fin.ext hab
      rw [ite_eq_left hfin]
      by_cases ha0 : (a : ℕ) = 0
      · have hb0 : (b : ℕ) = 0 := hab.symm.trans ha0
        simp [ha0, hb0]
      · simp [ha0, ha_ne]
    · have hfin : (⟨a, Nat.lt_of_lt_of_le a.2 hmn⟩ : Fin n) ≠
          ⟨b, Nat.lt_of_lt_of_le b.2 hpn_le⟩ := fun h ↦ hab (congrArg Fin.val h)
      rw [ite_eq_right hfin]
      have hnot : ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
      simp [hnot]
  have hBGC : B * gainUpdateOpt B C Δ * C =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) = 0 then (-2 : ℝ) else 0 := by
    rw [hGopt]
    ext i k
    rw [Matrix.mul_assoc, transpose_ieeeOutputMatrix_mul]
    by_cases him : (i : ℕ) < m
    · rw [dite_eq_left him, mul_ieeeOutputMatrix]
      by_cases hik : i = k
      · subst hik
        have hip : (i : ℕ) < p := Nat.lt_of_lt_of_le him hmp
        rw [dite_eq_left hip]
        by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0]
      · by_cases hkp : (k : ℕ) < p
        · rw [dite_eq_left hkp]
          have hnot : ¬ ((i : ℕ) = 0 ∧ (k : ℕ) = 0) := fun ⟨h1, h2⟩ ↦
            hik (Fin.ext (h1.trans h2.symm))
          simp [hik, hnot]
        · rw [dite_eq_right hkp]
          simp [hik]
    · rw [dite_eq_right him]
      have hi0 : (i : ℕ) ≠ 0 := by omega
      by_cases hik : i = k
      · subst hik
        simp [hi0]
      · simp [hik]
  have hres_mat : B * gainUpdateOpt B C Δ * C + Δ =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) = n - 1 then (1 / 2 : ℝ) else 0 := by
    rw [hBGC]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : (i : ℕ) = 0
      · have h01 : (0 : ℕ) ≠ n - 1 := by omega
        simp [Δ, hi0, h01]
      · by_cases hi1 : (i : ℕ) = n - 1
        · have h10 : n - 1 ≠ 0 := by omega
          simp [Δ, hi1, h10]
        · simp [Δ, hi0, hi1]
    · simp [Δ, hij]
  have hupd_diag : updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ) =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) = n - 1 then (-1 / 2 : ℝ) else -1 := by
    rw [updatedClosedLoopMatrix_eq_add, hCL_diag, hres_mat]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi1 : (i : ℕ) = n - 1 <;> simp [hi1]; norm_num
    · simp [hij]
  have hupd_stab : (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable := by
    rw [hupd_diag]
    refine isHurwitzStable_diagonal_of_neg hn _ fun i ↦ ?_
    by_cases hi1 : (i : ℕ) = n - 1 <;> simp [hi1]; norm_num
  have hcost_eq : optUpdateCost B C Δ = 1 / 4 := by
    rw [optUpdateCost_def, sofUpdateObjective_def, hres_mat, frobenius_norm_sq_diagonal,
      Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ i₁)]
    · have hi1 : (i₁ : ℕ) = n - 1 := rfl
      simp [hi1]
      norm_num
    · intro k _ hk
      have hk1 : (k : ℕ) ≠ n - 1 := fun h ↦ hk (Fin.ext h)
      simp [hk1]
  let τ : ℝ := (2 / Real.pi) * Real.arcsin (Real.sqrt 17 / 8)
  let θ : ℝ := (2 / Real.pi) * Real.arcsin (1 / Real.sqrt 17)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hs17_gt4 : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs17_lt5 : Real.sqrt 17 < (5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_nn : (0 : ℝ) ≤ 1 / Real.sqrt 17 := by positivity
  have hτ_arg : Real.pi * τ / 2 = Real.arcsin (Real.sqrt 17 / 8) := by
    dsimp only [τ]
    field_simp [hpi.ne']
  have hθ_arg : Real.pi * θ / 2 = Real.arcsin (1 / Real.sqrt 17) := by
    dsimp only [θ]
    field_simp [hpi.ne']
  have hsin_τ : Real.sin (Real.pi * τ / 2) = Real.sqrt 17 / 8 := by
    rw [hτ_arg, Real.sin_arcsin (by linarith) (by linarith)]
  have hsin_θ : Real.sin (Real.pi * θ / 2) = 1 / Real.sqrt 17 := by
    rw [hθ_arg, Real.sin_arcsin (by linarith) (div_le_one_of_le₀ (by linarith) hs17_pos.le)]
  have hτ_mem : τ ∈ Set.Ioc 0 1 := by
    dsimp only [τ]
    refine ⟨mul_pos (by positivity) (Real.arcsin_pos.mpr (by positivity)), ?_⟩
    calc
      (2 / Real.pi) * Real.arcsin (Real.sqrt 17 / 8) ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (by positivity)
      _ = 1 := by field_simp [hpi.ne']
  have hθ_mem : θ ∈ Set.Icc 0 1 := by
    dsimp only [θ]
    refine ⟨mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity)), ?_⟩
    calc
      (2 / Real.pi) * Real.arcsin (1 / Real.sqrt 17) ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (by positivity)
      _ = 1 := by field_simp [hpi.ne']
  have hnorm_param : ‖Δ‖ = 4 * Real.sin (Real.pi * τ / 2) := by
    rw [hΔ_norm, hsin_τ]
    ring
  have hcost_param : optUpdateCost B C Δ =
      (4 * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 := by
    rw [hcost_eq, hsin_τ, hsin_θ]
    have hs17_ne : Real.sqrt 17 ≠ 0 := hs17_pos.ne'
    field_simp [hs17_ne]
    norm_num
  have hmem_reg : (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) 4) := by
    rw [hmdrp_eq, mem_guaranteedRegion, mem_tildeRegion]
    refine Or.inr ⟨⟨?_, hτ_mem.2⟩, ⟨hθ_mem.1, ?_⟩⟩
    · dsimp only [τ]
      rw [kappaRatio_def]
      exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (by linarith)) (by positivity)
    · rw [regionAngleBound_def]
      have hκ_arg : Real.pi * kappaRatio 1 4 / 2 = Real.arcsin (1 / 4) := by
        rw [kappaRatio_def]
        field_simp [hpi.ne']
      rw [hκ_arg, Real.sin_arcsin (by norm_num) (by norm_num), hsin_τ]
      have hdiv_eq : (1 / 4 : ℝ) / (Real.sqrt 17 / 8) = 2 / Real.sqrt 17 := by ring
      rw [hdiv_eq]
      dsimp only [θ]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      refine Real.arcsin_lt_arcsin (by linarith) ?_ (div_le_one_of_le₀ (by linarith) hs17_pos.le)
      exact div_lt_div_of_pos_right (by norm_num) hs17_pos
  exact ⟨A, Δ, B, C, F, 4, τ, θ, hB_rank, hC_rank, hm, hp, hmp_lt_nn, hnom, by norm_num,
    by rw [hmdrp_eq]; norm_num, hΔ_pos, hΔ_le4, hunstab, hupd_stab, hτ_mem, hθ_mem,
    hnorm_param, hcost_param, hmem_reg⟩

/-- Concrete joint non-vacuity witness on the `AC3` dimensions `(n, m, p) = (5, 2, 4)`: exhibits
a Hurwitz-stable nominal closed-loop system `(A, B, C, F)` with full-rank `(B, C)`, a
perturbation `Δ` with `mdrp ≤ ρ` and `‖Δ‖ ≤ ρ` that destabilizes the nominal closed-loop
system while `updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)` remains Hurwitz stable and
`(τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ)`. -/
theorem ac3_concrete_nonvacuity :
    ∃ (A Δ : Matrix (Fin 5) (Fin 5) ℝ) (B : Matrix (Fin 5) (Fin 2) ℝ)
      (C : Matrix (Fin 4) (Fin 5) ℝ) (F : Matrix (Fin 2) (Fin 4) ℝ)
      (ρ τ θ : ℝ),
      B.rank = 2 ∧ C.rank = 4 ∧ 0 < (2 : ℕ) ∧ 0 < (4 : ℕ) ∧ 4 * 2 < 5 * 5 ∧
      (closedLoopMatrix A B C F).IsHurwitzStable ∧
      0 < ρ ∧ mdrp (closedLoopMatrix A B C F) ≤ ρ ∧
      0 < ‖Δ‖ ∧ ‖Δ‖ ≤ ρ ∧
      ¬ (closedLoopMatrix A B C F + Δ).IsHurwitzStable ∧
      (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable ∧
      τ ∈ Set.Ioc 0 1 ∧ θ ∈ Set.Icc 0 1 ∧
      ‖Δ‖ = ρ * Real.sin (Real.pi * τ / 2) ∧
      optUpdateCost B C Δ = (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 ∧
      (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ) :=
  sof_concrete_nonvacuity_of_dims (n := 5) (m := 2) (p := 4)
    (by norm_num) (by norm_num) (by norm_num)

/-- End-to-end compositional verification on `(n, m, p) = (5, 2, 4)` chaining
`Matrix.exists_unitary_full_svd`, `proposition1_perturbation_param`,
`norm_optUpdateResidual_lt_mdrp_iff`, and `proposition2_stability_of_mem_guaranteedRegion` on a
concrete Hurwitz-stable nominal system with a destabilizing perturbation. -/
theorem ac3_end_to_end_pipeline :
    ∃ (A Δ : Matrix (Fin 5) (Fin 5) ℝ) (B : Matrix (Fin 5) (Fin 2) ℝ)
      (C : Matrix (Fin 4) (Fin 5) ℝ) (F : Matrix (Fin 2) (Fin 4) ℝ)
      (U_B : Matrix.unitaryGroup (Fin 5) ℝ) (σ_B : Fin (min 5 2) → ℝ)
      (V_B : Matrix.unitaryGroup (Fin 2) ℝ)
      (U_C : Matrix.unitaryGroup (Fin 4) ℝ) (σ_C : Fin (min 4 5) → ℝ)
      (V_C : Matrix.unitaryGroup (Fin 5) ℝ)
      (U_Ω : Matrix.unitaryGroup (Fin 25) ℝ) (σ_Ω : Fin (min 25 8) → ℝ)
      (V_Ω : Matrix.unitaryGroup (Fin 8) ℝ)
      (ρ τ θ : ℝ) (φ_c : Fin 8 → ℝ) (φ_s : Fin 17 → ℝ),
      Matrix.IsUnitaryFullSVD B U_B σ_B V_B ∧
      Matrix.IsUnitaryFullSVD C U_C σ_C V_C ∧
      Matrix.IsUnitaryFullSVD
        (Matrix.reindex finProdFinEquiv finProdFinEquiv
          ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
        U_Ω σ_Ω V_Ω ∧
      B.rank = 2 ∧ C.rank = 4 ∧
      (closedLoopMatrix A B C F).IsHurwitzStable ∧
      ¬ (closedLoopMatrix A B C F + Δ).IsHurwitzStable ∧
      0 < ρ ∧ mdrp (closedLoopMatrix A B C F) ≤ ρ ∧
      τ ∈ Set.Ioc 0 1 ∧ θ ∈ Set.Icc 0 1 ∧
      ‖WithLp.toLp 2 φ_c‖ = 1 ∧ ‖WithLp.toLp 2 φ_s‖ = 1 ∧
      Δ = svdPerturbation (m := 2) (p := 4) ρ τ θ U_B V_C U_Ω φ_c φ_s ∧
      (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ) ∧
      (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable := by
  obtain ⟨A, Δ, B, C, F, ρ, τ, θ₀, hB, hC, hm, hp, hmp, hnom, hρ, hβ_le, hΔ_pos, hΔ_le,
    hunstab, _, hτ, hθ₀, hΔ_τ, hcost₀, hmem₀⟩ := ac3_concrete_nonvacuity
  obtain ⟨U_B, V_B, σ_B, hSVD_B, _⟩ := Matrix.exists_unitary_full_svd B
  obtain ⟨U_C, V_C, σ_C, hSVD_C, _⟩ := Matrix.exists_unitary_full_svd C
  obtain ⟨U_Ω, V_Ω, σ_Ω, hSVD_Ω, _⟩ :=
    Matrix.exists_unitary_full_svd
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.rectDiagMatrix σ_C)ᵀ ⊗ₖ Matrix.rectDiagMatrix σ_B))
  obtain ⟨φ_c, φ_s, θ, hθ, hφ_c, hφ_s, hΔ_eq, _⟩ :=
    proposition1_perturbation_param hSVD_B hSVD_C hSVD_Ω hB hC hm hp hmp rfl ⟨hΔ_pos, hΔ_le⟩ hΔ_τ
  have hβ : 0 < mdrp (closedLoopMatrix A B C F) := mdrp_pos (by norm_num) hnom
  have hsin_lt : Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ₀ / 2) <
      mdrp (closedLoopMatrix A B C F) / ρ :=
    (sin_mul_sin_lt_div_iff hβ hρ hτ hθ₀).mpr (Or.inr ⟨hβ_le, hmem₀⟩)
  have hmul_lt : ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ₀ / 2) <
      mdrp (closedLoopMatrix A B C F) := by
    rw [mul_assoc]
    exact (lt_div_iff₀' hρ).mp hsin_lt
  have hres_lt : ‖B * gainUpdateOpt B C Δ * C + Δ‖ < mdrp (closedLoopMatrix A B C F) := by
    have hrhs_nn : 0 ≤ ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ₀ / 2) :=
      mul_nonneg (mul_nonneg hρ.le (sin_pi_div_two_pos_of_mem_Ioc hτ).le)
        (sin_pi_div_two_nonneg_of_mem_Icc hθ₀)
    refine (sq_lt_sq₀ (norm_nonneg _) hβ.le).mp ?_
    rw [← sofUpdateObjective_def, ← optUpdateCost_def, hcost₀]
    exact (sq_lt_sq₀ hrhs_nn hβ.le).mpr hmul_lt
  have hmem : (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ) := by
    have hres_param := hΔ_eq ▸ hres_lt
    have hor := (norm_optUpdateResidual_lt_mdrp_iff (by norm_num) hSVD_B hSVD_C hSVD_Ω hB hC
      hβ hρ hτ hθ φ_c φ_s hφ_c hφ_s).mp hres_param
    exact (hor.resolve_left (not_lt.mpr hβ_le)).2
  have hupd : (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable := by
    rw [hΔ_eq]
    exact proposition2_stability_of_mem_guaranteedRegion (by norm_num) hnom hSVD_B hSVD_C hSVD_Ω
      hB hC hρ hβ_le hτ hθ φ_c φ_s hφ_c hφ_s hmem
  exact ⟨A, Δ, B, C, F, U_B, σ_B, V_B, U_C, σ_C, V_C, U_Ω, σ_Ω, V_Ω, ρ, τ, θ, φ_c, φ_s,
    hSVD_B, hSVD_C, hSVD_Ω, hB, hC, hnom, hunstab, hρ, hβ_le, hτ, hθ, hφ_c, hφ_s, hΔ_eq,
    hmem, hupd⟩

/-- Concrete joint non-vacuity witness on `(n, m, p) = (3, 1, 2)`: exhibits a `3 × 3`
Hurwitz-stable nominal closed-loop system `(A, B, C, F)` with full-rank `(B, C)`, a perturbation
`Δ` with `mdrp ≤ ρ` and `‖Δ‖ ≤ ρ` that destabilizes the nominal closed-loop system while
`updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)` remains Hurwitz stable and
`(τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ)`. -/
theorem concrete_nonvacuity_3x3 :
    ∃ (A Δ : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 3) ℝ) (F : Matrix (Fin 1) (Fin 2) ℝ)
      (ρ τ θ : ℝ),
      B.rank = 1 ∧ C.rank = 2 ∧ 0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ 2 * 1 < 3 * 3 ∧
      (closedLoopMatrix A B C F).IsHurwitzStable ∧
      0 < ρ ∧ mdrp (closedLoopMatrix A B C F) ≤ ρ ∧
      0 < ‖Δ‖ ∧ ‖Δ‖ ≤ ρ ∧
      ¬ (closedLoopMatrix A B C F + Δ).IsHurwitzStable ∧
      (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable ∧
      τ ∈ Set.Ioc 0 1 ∧ θ ∈ Set.Icc 0 1 ∧
      ‖Δ‖ = ρ * Real.sin (Real.pi * τ / 2) ∧
      optUpdateCost B C Δ = (ρ * Real.sin (Real.pi * τ / 2) * Real.sin (Real.pi * θ / 2)) ^ 2 ∧
      (τ, θ) ∈ guaranteedRegion (kappaRatio (mdrp (closedLoopMatrix A B C F)) ρ) :=
  sof_concrete_nonvacuity_of_dims (n := 3) (m := 1) (p := 2)
    (by norm_num) (by norm_num) (by norm_num)

end BenchmarkVerifications

end Papers.arxiv_2307_16178

end
