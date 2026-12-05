module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.DriftKeyLemma
public import Papers.arxiv_2308_11083.DriftTools

import Mathlib.Probability.Independence.Integration

/-!
# Hyperbolic Cosine Potential Drift Theorems and Markov Extraction

This module formalizes the main hyperbolic cosine potential drift theorems and Markov gap/tail
extraction inequalities of `arXiv:2308.11083`:

## Source correspondence

* `arXiv:2308.11083`, `\label{thm:hyperbolic_cosine_expectation}`: `driftMainConst`,
  `driftMainRealConst`, `condExp_coshPot_sub_le_keyConst`, `condExp_coshPot_sub_le`,
  `integral_coshPot_sub_le`, `condExp_coshPot_sub_le_of_isCondC1`, `coshPot_drift_and_integral_le`,
  `coshPot_drift_and_integral_le_of_zero`, `coshPot_drift_and_integral_le_of_isCondC1`.
* `arXiv:2308.11083`, `\label{sec:bounds_on_bins_with_load_at_least}`:
  `measureReal_coshPot_le_ge`, `measureReal_maxAbsNormLoad_le_of_integral_coshPot_le`,
  `measureReal_allocGap_le_of_integral_coshPot_le`,
  `measureReal_card_overload_le_of_integral_coshPot_le`,
  `measureReal_card_underload_le_of_integral_coshPot_le`.
* `arXiv:2308.11083`, `\label{rem:tie_breaking}`:
  `coshPot_drift_and_integral_le_of_weighted_step`,
  `integral_overloadPot_update_sub_le_of_tieBreakAvg`,
  `integral_underloadPot_update_sub_le_of_tieBreakAvg`,
  `condExp_overloadPot_iidFiltration_update_sub_le_of_tieBreakAvg`,
  `condExp_underloadPot_iidFiltration_update_sub_le_of_tieBreakAvg`,
  `coshPot_drift_and_integral_le_of_weighted_step_tieBreakAvg`.
* `arXiv:2308.11083`, `\label{thm:ptw_original}`: `ptwDriftConst`,
  `coshPot_drift_and_integral_le_ptw`, `coshPot_drift_and_integral_le_ptw_zeta`,
  `measureReal_allocGap_ptw_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset MeasureTheory ProbabilityTheory Filter TauCeti

/-! ### 1. Main Hyperbolic Cosine Potential Drift Theorem -/

/-- Explicit additive constant $c(\delta) = 2 \max(2, c_0(\delta))$ for the main hyperbolic cosine
drift theorem, ensuring the unconditional potential bound holds for all $R > 0$. -/
noncomputable def driftMainConst (δ : ℝ) : ℝ := 2 * max 2 (driftKeyConst δ)

lemma driftMainConst_def (δ : ℝ) : driftMainConst δ = 2 * max 2 (driftKeyConst δ) := by rfl

theorem four_le_driftMainConst (δ : ℝ) : 4 ≤ driftMainConst δ := by
  rw [driftMainConst_def]; linarith [le_max_left (2 : ℝ) (driftKeyConst δ)]

theorem driftMainConst_pos (δ : ℝ) : 0 < driftMainConst δ := by linarith [four_le_driftMainConst δ]

theorem driftMainConst_eq_two_mul_driftKeyConst {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    driftMainConst δ = 2 * driftKeyConst δ := by
  rw [driftMainConst_def, max_eq_right (by linarith [four_le_driftKeyConst hδ])]

/-- Explicit additive constant for the real-quantile main hyperbolic cosine drift theorem. -/
noncomputable def driftMainRealConst (δ : ℝ) : ℝ := 2 * max 2 (driftKeyRealConst δ)

lemma driftMainRealConst_def (δ : ℝ) :
    driftMainRealConst δ = 2 * max 2 (driftKeyRealConst δ) := by rfl

theorem four_le_driftMainRealConst (δ : ℝ) : 4 ≤ driftMainRealConst δ := by
  rw [driftMainRealConst_def]; linarith [le_max_left (2 : ℝ) (driftKeyRealConst δ)]

theorem driftMainRealConst_pos (δ : ℝ) : 0 < driftMainRealConst δ := by
  linarith [four_le_driftMainRealConst δ]

private lemma sum_precond_rhs_eq {n : ℕ} (γ K R : ℝ) (p x : Fin n → ℝ) :
    (∑ i, overloadPotBin γ x i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) +
      (∑ i, underloadPotBin γ x i * ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
      R * linearCoshDrift γ p x + coshPot γ x * R * (K * γ ^ 2 / (n : ℝ)) := by
  rw [linearCoshDrift_def, linearOverloadDrift_def, linearUnderloadDrift_def, coshPot_def,
    overloadPot_def, underloadPot_def, mul_add, mul_sum, mul_sum, add_mul, add_mul, sum_mul,
    sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma cosh_rhs_le_of_linear {n : ℕ} {δ ε K R γ d C C' : ℝ} (hn : 0 < n) (_hδ : 0 < δ)
    (hε : 0 < ε) (hK : 0 < K) (hR : 0 < R) (hd : 0 < d)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (2 * d * K))) (hCC' : C ≤ C') {p : Fin n → ℝ} (x : Fin n → ℝ)
    (hlin : linearCoshDrift γ p x ≤ -coshPot γ x * (γ * ε * δ / (d * (n : ℝ))) + C * γ * ε) :
    (∑ i, overloadPotBin γ x i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) +
      (∑ i, underloadPotBin γ x i *
        ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ≤
      -coshPot γ x * R * (γ * ε * δ / (2 * d * (n : ℝ))) + R * C' * γ * ε := by
  rw [sum_precond_rhs_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKγ : K * γ ≤ ε * δ / (2 * d) := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mpr
    (by nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d * K)).mp hγ.2])
  have hquad : coshPot γ x * R * (K * γ ^ 2 / (n : ℝ)) ≤
      coshPot γ x * R * (γ * ε * δ / (2 * d * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left ((show K * γ ^ 2 / (n : ℝ) = (K * γ) * (γ / (n : ℝ)) by ring) ▸
      (show γ * ε * δ / (2 * d * (n : ℝ)) = (ε * δ / (2 * d)) * (γ / (n : ℝ)) by ring) ▸
      mul_le_mul_of_nonneg_right hKγ (div_nonneg hγ.1.le hn_pos.le))
      (mul_nonneg (coshPot_nonneg γ x) hR.le)
  have hR_key := mul_le_mul_of_nonneg_left hlin hR.le
  have hR_C : R * C * γ * ε ≤ R * C' * γ * ε := by nlinarith [mul_pos hR (mul_pos hγ.1 hε)]
  have h2d : R * (-coshPot γ x * (γ * ε * δ / (d * (n : ℝ))) + C * γ * ε) =
      -2 * (coshPot γ x * R * (γ * ε * δ / (2 * d * (n : ℝ)))) + R * C * γ * ε := by
    field_simp [hd.ne', hn_pos.ne']
  linarith

private lemma cosh_rhs_le_of_isGridQuantile {n : ℕ} {δ ε K R γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hK : 0 < K) (hR : 0 < R) (hγ : γ ∈ Set.Ioc 0 (ε * δ / (8 * K))) {p : Fin n → ℝ}
    (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (x : Fin n → ℝ) :
    (∑ i, overloadPotBin γ x i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) +
      (∑ i, underloadPotBin γ x i *
        ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ≤
      -coshPot γ x * R * (γ * ε * δ / (8 * (n : ℝ))) + R * driftKeyConst δ * γ * ε := by
  simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using
    cosh_rhs_le_of_linear hp.pos_len hgrid.pos hc1.ε_mem_Ioo.1 hK hR (by norm_num : (0 : ℝ) < 4)
      (by simpa [show (2 : ℝ) * 4 * K = 8 * K by ring] using hγ) le_rfl x
      (linearCoshDrift_le_of_isGridQuantile hgrid hγ.1 hp hc1 x)

private lemma condExp_coshPot_add_ae {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) (γ : ℝ) (X X' : Ω → Fin n → ℝ)
    (hΦ_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hΦ'_int : Integrable (fun ω ↦ overloadPot γ (X' ω)) P)
    (hΨ_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    (hΨ'_int : Integrable (fun ω ↦ underloadPot γ (X' ω)) P) :
    P[fun ω ↦ coshPot γ (X' ω) - coshPot γ (X ω) | m] =ᵐ[P]
      P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] +
        P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] :=
  (show (fun ω ↦ coshPot γ (X' ω) - coshPot γ (X ω)) =
    (fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω)) +
      fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) from funext fun ω ↦ by
    dsimp only [Pi.add_apply]; rw [coshPot_def, coshPot_def]; ring) ▸
    condExp_add (hΦ'_int.sub hΦ_int) (hΨ'_int.sub hΨ_int) m

/-- Sharp one-round conditional hyperbolic cosine potential drift bound with `driftKeyConst δ`. -/
theorem condExp_coshPot_sub_le_keyConst {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) {δ ε K R γ : ℝ}
    (hgrid : IsGridQuantile n δ) (hK : 0 < K) (hR : 0 < R) (hγ : γ ∈ Set.Ioc 0 (ε * δ / (8 * K)))
    {X X' p : Ω → Fin n → ℝ} (hΦ_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hΦ'_int : Integrable (fun ω ↦ overloadPot γ (X' ω)) P)
    (hΨ_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    (hΨ'_int : Integrable (fun ω ↦ underloadPot γ (X' ω)) P)
    (hp : ∀ᵐ ω ∂P, IsProbVec (p ω) ∧ IsCondC1 δ ε (p ω))
    (hΦ_drift : P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      ∑ i, overloadPotBin γ (X ω) i *
        ((p ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hΨ_drift : P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      ∑ i, underloadPotBin γ (X ω) i *
        ((1 / (n : ℝ) - p ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    P[fun ω ↦ coshPot γ (X' ω) - coshPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      -coshPot γ (X ω) * R * (γ * ε * δ / (8 * (n : ℝ))) + R * driftKeyConst δ * γ * ε := by
  filter_upwards [condExp_coshPot_add_ae m γ X X' hΦ_int hΦ'_int hΨ_int hΨ'_int,
    hp, hΦ_drift, hΨ_drift] with ω hce ⟨hpω, hc1ω⟩ hΦω hΨω
  rw [hce, Pi.add_apply]
  exact (add_le_add hΦω hΨω).trans (cosh_rhs_le_of_isGridQuantile hgrid hK hR hγ hpω hc1ω (X ω))

/-- One-round conditional hyperbolic cosine potential drift bound with `driftMainConst δ`. -/
theorem condExp_coshPot_sub_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) {δ ε K R γ : ℝ}
    (hgrid : IsGridQuantile n δ) (hK : 0 < K) (hR : 0 < R) (hγ : γ ∈ Set.Ioc 0 (ε * δ / (8 * K)))
    {X X' p : Ω → Fin n → ℝ} (hΦ_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hΦ'_int : Integrable (fun ω ↦ overloadPot γ (X' ω)) P)
    (hΨ_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    (hΨ'_int : Integrable (fun ω ↦ underloadPot γ (X' ω)) P)
    (hp : ∀ᵐ ω ∂P, IsProbVec (p ω) ∧ IsCondC1 δ ε (p ω))
    (hΦ_drift : P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      ∑ i, overloadPotBin γ (X ω) i *
        ((p ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hΨ_drift : P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      ∑ i, underloadPotBin γ (X ω) i *
        ((1 / (n : ℝ) - p ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    P[fun ω ↦ coshPot γ (X' ω) - coshPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      -coshPot γ (X ω) * R * (γ * ε * δ / (8 * (n : ℝ))) + R * driftMainConst δ * γ * ε := by
  filter_upwards [condExp_coshPot_sub_le_keyConst m hgrid hK hR hγ hΦ_int hΦ'_int
    hΨ_int hΨ'_int hp hΦ_drift hΨ_drift, hp] with ω hω ⟨_, hc1ω⟩
  have hcle : driftKeyConst δ ≤ driftMainConst δ :=
    driftMainConst_eq_two_mul_driftKeyConst hgrid.mem_Ioo ▸
      by linarith [four_le_driftKeyConst hgrid.mem_Ioo]
  nlinarith [mul_pos hR (mul_pos hγ.1 hc1ω.ε_mem_Ioo.1)]

/-- Unconditional one-round hyperbolic cosine potential drift bound. -/
theorem integral_coshPot_sub_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {δ ε K R γ : ℝ} (hgrid : IsGridQuantile n δ) (hK : 0 < K) (hR : 0 < R)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (8 * K))) {X X' p : Ω → Fin n → ℝ}
    (hΦ_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hΦ'_int : Integrable (fun ω ↦ overloadPot γ (X' ω)) P)
    (hΨ_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    (hΨ'_int : Integrable (fun ω ↦ underloadPot γ (X' ω)) P)
    (hp : ∀ᵐ ω ∂P, IsProbVec (p ω) ∧ IsCondC1 δ ε (p ω))
    (hΦ_drift : ∫ ω, (overloadPot γ (X' ω) - overloadPot γ (X ω)) ∂P ≤ ∫ ω,
      (∑ i, overloadPotBin γ (X ω) i *
        ((p ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ∂P)
    (hΨ_drift : ∫ ω, (underloadPot γ (X' ω) - underloadPot γ (X ω)) ∂P ≤ ∫ ω,
      (∑ i, underloadPotBin γ (X ω) i *
        ((1 / (n : ℝ) - p ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ∂P)
    (hΦ_rhs_int : Integrable (fun ω ↦ ∑ i, overloadPotBin γ (X ω) i *
      ((p ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) P)
    (hΨ_rhs_int : Integrable (fun ω ↦ ∑ i, underloadPotBin γ (X ω) i *
      ((1 / (n : ℝ) - p ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) P) :
    ∫ ω, (coshPot γ (X' ω) - coshPot γ (X ω)) ∂P ≤
      -(∫ ω, coshPot γ (X ω) ∂P) * R * (γ * ε * δ / (8 * (n : ℝ))) +
        R * driftKeyConst δ * γ * ε := by
  have hcosh_int : Integrable (fun ω ↦ coshPot γ (X ω)) P :=
    (hΦ_int.add hΨ_int).congr (Eventually.of_forall fun ω ↦ (coshPot_def γ (X ω)).symm)
  let g1 : Ω → ℝ := fun ω ↦ -coshPot γ (X ω) * R * (γ * ε * δ / (8 * (n : ℝ)))
  have hg1_int : Integrable g1 P := ((hcosh_int.neg).mul_const R).mul_const _
  have hmono : (∫ ω, (∑ i, overloadPotBin γ (X ω) i *
      ((p ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ∂P) +
      (∫ ω, (∑ i, underloadPotBin γ (X ω) i *
        ((1 / (n : ℝ) - p ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ∂P) ≤
      (∫ ω, g1 ω ∂P) + ∫ _ω : Ω, R * driftKeyConst δ * γ * ε ∂P := by
    rw [← integral_add hΦ_rhs_int hΨ_rhs_int, ← integral_add hg1_int (integrable_const _)]
    exact integral_mono_ae (hΦ_rhs_int.add hΨ_rhs_int) (hg1_int.add (integrable_const _))
      (hp.mono fun ω ⟨hpω, hc1ω⟩ ↦ cosh_rhs_le_of_isGridQuantile hgrid hK hR hγ hpω hc1ω (X ω))
  have hg1_eval : ∫ ω, g1 ω ∂P = -(∫ ω, coshPot γ (X ω) ∂P) * R * (γ * ε * δ / (8 * (n : ℝ))) := by
    dsimp only [g1]; rw [integral_mul_const, integral_mul_const, integral_neg]
  let dΦ : Ω → ℝ := fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω)
  let dΨ : Ω → ℝ := fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω)
  have hsplit : ∫ ω, (coshPot γ (X' ω) - coshPot γ (X ω)) ∂P = (∫ ω, dΦ ω ∂P) + ∫ ω, dΨ ω ∂P := by
    rw [← integral_add (f := dΦ) (g := dΨ) (hΦ'_int.sub hΦ_int) (hΨ'_int.sub hΨ_int)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [dΦ, dΨ]; rw [coshPot_def, coshPot_def]; ring)
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  dsimp only [dΦ, dΨ] at hsplit; linarith

/-- Full-trajectory hyperbolic cosine potential drift theorem on a discrete grid quantile $\delta$
for arbitrary positive round-scaling parameter $R > 0$. -/
theorem coshPot_drift_and_integral_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {δ ε K R γ : ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) (hK : 0 < K) (hR : 0 < R)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (8 * K))) {X p : ℕ → Ω → Fin n → ℝ}
    (hΦ_int : ∀ t, Integrable (fun ω ↦ overloadPot γ (X t ω)) P)
    (hΨ_int : ∀ t, Integrable (fun ω ↦ underloadPot γ (X t ω)) P)
    (hp : ∀ t, ∀ᵐ ω ∂P, IsProbVec (p t ω) ∧ IsCondC1 δ ε (p t ω))
    (hΦ_drift : ∀ t, P[fun ω ↦ overloadPot γ (X (t + 1) ω) - overloadPot γ (X t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ ∑ i, overloadPotBin γ (X t ω) i *
        ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hΨ_drift : ∀ t, P[fun ω ↦ underloadPot γ (X (t + 1) ω) - underloadPot γ (X t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ ∑ i, underloadPotBin γ (X t ω) i *
        ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (h0 : ∫ ω, coshPot γ (X 0 ω) ∂P ≤ (8 * driftMainConst δ / δ) * (n : ℝ)) :
    (∀ t, P[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      -coshPot γ (X t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) + R * driftMainConst δ * γ * ε) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂P ≤ (8 * driftMainConst δ / δ) * (n : ℝ) := by
  refine ⟨fun t ↦ condExp_coshPot_sub_le (ℱ t) hgrid hK hR hγ (hΦ_int t)
    (hΦ_int (t + 1)) (hΨ_int t) (hΨ_int (t + 1)) (hp t) (hΦ_drift t) (hΨ_drift t), fun t ↦ ?_⟩
  have hcosh_int : ∀ k, Integrable (fun ω ↦ coshPot γ (X k ω)) P := fun k ↦
    ((hΦ_int k).add (hΨ_int k)).congr (Eventually.of_forall fun ω ↦ (coshPot_def γ (X k ω)).symm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith [hgrid.two_le_n])
  have hδ_pos : 0 < δ := hgrid.pos
  have hc_pos : 0 < driftKeyConst δ := driftKeyConst_pos hgrid.mem_Ioo
  let α : ℝ := R * (γ * ε * δ / (8 * (n : ℝ))); let M₀ : ℝ := (8 * driftKeyConst δ / δ) * (n : ℝ)
  have hα_pos : 0 < α := by have := hε.1; have := hγ.1; positivity
  have h2M₀ : 2 * M₀ = (8 * driftMainConst δ / δ) * (n : ℝ) := by
    dsimp only [M₀]; rw [driftMainConst_eq_two_mul_driftKeyConst hgrid.mem_Ioo]; ring
  rw [← h2M₀] at h0 ⊢
  refine integral_le_two_mul_of_nonneg_drift hcosh_int
    (fun k ↦ Eventually.of_forall fun ω ↦ coshPot_nonneg γ (X k ω)) hα_pos (by positivity) h0
    (fun k ↦ ?_) t
  let g1 : Ω → ℝ := fun ω ↦ -coshPot γ (X k ω) * R * (γ * ε * δ / (8 * (n : ℝ)))
  have hg1_int : Integrable g1 P := (((hcosh_int k).neg).mul_const R).mul_const _
  have hint_le : ∫ ω, (coshPot γ (X (k + 1) ω) - coshPot γ (X k ω)) ∂P ≤
      (∫ ω, g1 ω ∂P) + ∫ _ω : Ω, R * driftKeyConst δ * γ * ε ∂P := by
    rw [← integral_add hg1_int (integrable_const _)]
    exact (integral_condExp (ℱ.le k)).symm.trans_le (integral_mono_ae integrable_condExp
      (hg1_int.add (integrable_const _)) (condExp_coshPot_sub_le_keyConst (ℱ k) hgrid hK hR hγ
        (hΦ_int k) (hΦ_int (k + 1)) (hΨ_int k) (hΨ_int (k + 1)) (hp k) (hΦ_drift k)
        (hΨ_drift k)))
  have hg1_eval : ∫ ω, g1 ω ∂P = -α * ∫ ω, coshPot γ (X k ω) ∂P := by
    dsimp only [g1, α]; rw [integral_mul_const, integral_mul_const, integral_neg]; ring
  have hg2_eval : ∫ _ω : Ω, R * driftKeyConst δ * γ * ε ∂P = α * M₀ := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [α, M₀]; field_simp [hn_pos.ne', hδ_pos.ne']
  linarith

/-- Full-trajectory hyperbolic cosine potential drift theorem starting from $X_0 = 0$. -/
theorem coshPot_drift_and_integral_le_of_zero {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {δ ε K R γ : ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) (hK : 0 < K) (hR : 0 < R)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (8 * K))) {X p : ℕ → Ω → Fin n → ℝ} (hX0 : X 0 = fun _ ↦ 0)
    (hΦ_int : ∀ t, Integrable (fun ω ↦ overloadPot γ (X t ω)) P)
    (hΨ_int : ∀ t, Integrable (fun ω ↦ underloadPot γ (X t ω)) P)
    (hp : ∀ t, ∀ᵐ ω ∂P, IsProbVec (p t ω) ∧ IsCondC1 δ ε (p t ω))
    (hΦ_drift : ∀ t, P[fun ω ↦ overloadPot γ (X (t + 1) ω) - overloadPot γ (X t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ ∑ i, overloadPotBin γ (X t ω) i *
        ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hΨ_drift : ∀ t, P[fun ω ↦ underloadPot γ (X (t + 1) ω) - underloadPot γ (X t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ ∑ i, underloadPotBin γ (X t ω) i *
        ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    (∀ t, P[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      -coshPot γ (X t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) + R * driftMainConst δ * γ * ε) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂P ≤ (8 * driftMainConst δ / δ) * (n : ℝ) := by
  refine coshPot_drift_and_integral_le ℱ hgrid hε hK hR hγ hΦ_int hΨ_int hp hΦ_drift hΨ_drift ?_
  rw [hX0]; simp only [coshPot_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2_le : 2 ≤ 8 * driftMainConst δ / δ := by
    rw [le_div_iff₀ hgrid.pos]; linarith [four_le_driftMainConst δ, hgrid.lt_one]
  exact mul_le_mul_of_nonneg_right h2_le (Nat.cast_nonneg n)

/-- Real-quantile one-round conditional hyperbolic cosine potential drift bound for arbitrary
$\delta \in (0, 1)$ with $n \delta \ge 1$. -/
theorem condExp_coshPot_sub_le_of_isCondC1 {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) {δ ε K R γ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hnδ : 1 ≤ (n : ℝ) * δ) (hK : 0 < K) (hR : 0 < R)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * K))) {X X' p : Ω → Fin n → ℝ}
    (hΦ_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hΦ'_int : Integrable (fun ω ↦ overloadPot γ (X' ω)) P)
    (hΨ_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    (hΨ'_int : Integrable (fun ω ↦ underloadPot γ (X' ω)) P)
    (hp : ∀ᵐ ω ∂P, IsProbVec (p ω) ∧ IsCondC1 δ ε (p ω))
    (hΦ_drift : P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      ∑ i, overloadPotBin γ (X ω) i *
        ((p ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hΨ_drift : P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      ∑ i, underloadPotBin γ (X ω) i *
        ((1 / (n : ℝ) - p ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    P[fun ω ↦ coshPot γ (X' ω) - coshPot γ (X ω) | m] ≤ᵐ[P] fun ω ↦
      -coshPot γ (X ω) * R * (γ * ε * δ / (16 * (n : ℝ))) + R * driftMainRealConst δ * γ * ε := by
  filter_upwards [condExp_coshPot_add_ae m γ X X' hΦ_int hΦ'_int hΨ_int hΨ'_int,
    hp, hΦ_drift, hΨ_drift] with ω hce ⟨hpω, hc1ω⟩ hΦω hΨω
  rw [hce, Pi.add_apply]
  have hcle : driftKeyRealConst δ ≤ driftMainRealConst δ := by
    rw [driftMainRealConst_def]; linarith [le_max_right (2 : ℝ) (driftKeyRealConst δ),
      driftKeyRealConst_pos hδ]
  simpa only [show (2 : ℝ) * 8 = 16 by norm_num] using
    (add_le_add hΦω hΨω).trans (cosh_rhs_le_of_linear hpω.pos_len hδ.1 hc1ω.ε_mem_Ioo.1 hK hR
      (by norm_num : (0 : ℝ) < 8) (by simpa [show (2 : ℝ) * 8 * K = 16 * K by ring] using hγ)
      hcle (X ω) (linearCoshDrift_le_of_isCondC1 hγ.1 hpω hc1ω hnδ (X ω)))

/-- Real-quantile full-trajectory hyperbolic cosine potential drift theorem for arbitrary
$\delta \in (0, 1)$ with $n \delta \ge 1$ and $X_0 = 0$. -/
theorem coshPot_drift_and_integral_le_of_isCondC1 {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {δ ε K R γ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hnδ : 1 ≤ (n : ℝ) * δ) (hε : ε ∈ Set.Ioo 0 1) (hK : 0 < K)
    (hR : 0 < R) (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * K))) {X p : ℕ → Ω → Fin n → ℝ}
    (hX0 : X 0 = fun _ ↦ 0) (hΦ_int : ∀ t, Integrable (fun ω ↦ overloadPot γ (X t ω)) P)
    (hΨ_int : ∀ t, Integrable (fun ω ↦ underloadPot γ (X t ω)) P)
    (hp : ∀ t, ∀ᵐ ω ∂P, IsProbVec (p t ω) ∧ IsCondC1 δ ε (p t ω))
    (hΦ_drift : ∀ t, P[fun ω ↦ overloadPot γ (X (t + 1) ω) - overloadPot γ (X t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ ∑ i, overloadPotBin γ (X t ω) i *
        ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hΨ_drift : ∀ t, P[fun ω ↦ underloadPot γ (X (t + 1) ω) - underloadPot γ (X t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ ∑ i, underloadPotBin γ (X t ω) i *
        ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    (∀ t, P[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      -coshPot γ (X t ω) * R * (γ * ε * δ / (16 * (n : ℝ))) +
        R * driftMainRealConst δ * γ * ε) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂P ≤ (16 * driftMainRealConst δ / δ) * (n : ℝ) := by
  obtain ⟨hgrid, hgt, _⟩ := isGridQuantile_gridQuantileOf hδ.2 hnδ
  have hγ_grid : γ ∈ Set.Ioc 0 (ε * gridQuantileOf n δ / (8 * K)) := ⟨hγ.1, hγ.2.trans (by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 * K) (by positivity)]
    have : ε * (δ / 2) ≤ ε * gridQuantileOf n δ := mul_le_mul_of_nonneg_left hgt.le hε.1.le
    nlinarith [hK])⟩
  obtain ⟨_, hmain⟩ := coshPot_drift_and_integral_le_of_zero ℱ hgrid hε hK hR hγ_grid hX0 hΦ_int
    hΨ_int (fun t ↦ (hp t).mono fun ω ⟨hpω, hc1ω⟩ ↦ ⟨hpω, (hc1ω.to_gridQuantile hpω hnδ).2.2⟩)
    hΦ_drift hΨ_drift
  refine ⟨fun t ↦ condExp_coshPot_sub_le_of_isCondC1 (ℱ t) hδ hnδ hK hR hγ (hΦ_int t)
    (hΦ_int (t + 1)) (hΨ_int t) (hΨ_int (t + 1)) (hp t) (hΦ_drift t) (hΨ_drift t), fun t ↦ ?_⟩
  have hdiv_le : 8 * driftMainConst (gridQuantileOf n δ) / gridQuantileOf n δ ≤
      16 * driftMainRealConst δ / δ := by
    have hc_le : driftMainConst (gridQuantileOf n δ) ≤ driftMainRealConst δ :=
      driftMainConst_def _ ▸ driftMainRealConst_def δ ▸ by
        gcongr; exact driftKeyConst_gridQuantileOf_le hδ hnδ
    rw [div_le_div_iff₀ hgrid.pos hδ.1]; nlinarith [driftMainRealConst_pos δ]
  exact (hmain t).trans (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg n))

/-! ### 2. High-Probability Markov Gap and Tail-Count Extraction -/

/-- Markov lower-tail bound for `coshPot`: if $\mathbb{E}[\Gamma(\gamma, X)] \le M$ and $B > 0$,
then $\mathbb{P}(\Gamma(\gamma, X) \le B) \ge 1 - M / B$. -/
theorem measureReal_coshPot_le_ge {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {γ B M : ℝ} (hB : 0 < B) {X : Ω → Fin n → ℝ}
    (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P) (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ M) :
    1 - M / B ≤ P.real {ω | coshPot γ (X ω) ≤ B} := by
  let S : Set Ω := {ω | coshPot γ (X ω) ≤ B}
  have hS_null : NullMeasurableSet S P := hint.aemeasurable.nullMeasurable measurableSet_Iic
  have hmarkov : B * P.real Sᶜ ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
      le_of_lt (not_le.mp (show ¬ coshPot γ (X ω) ≤ B from hω))) hB.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦
        coshPot_nonneg γ (X ω)) hint B).trans hM)
  have hcompl_le : P.real Sᶜ ≤ M / B := (le_div_iff₀ hB).mpr (by linarith)
  have hadd : P.real S + P.real Sᶜ = 1 :=
    (measureReal_add_measureReal_compl₀ hS_null).trans probReal_univ
  linarith

/-- Markov extraction of a high-probability bound on `maxAbsNormLoad` from an expectation bound on
`coshPot`. -/
theorem measureReal_maxAbsNormLoad_le_of_integral_coshPot_le {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {γ B M : ℝ} (hγ : 0 < γ)
    (hB1 : 1 ≤ B) {X : Ω → Fin n → ℝ} (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P)
    (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ M) :
    1 - M / B ≤ P.real {ω | maxAbsNormLoad (X ω) ≤ Real.log B / γ} :=
  (measureReal_coshPot_le_ge (zero_lt_one.trans_le hB1) hint hM).trans
    (measureReal_mono fun _ hω ↦ maxAbsNormLoad_le_of_coshPot_le hγ hB1 hω)

/-- Markov extraction of a high-probability bound on `allocGap` from an expectation bound on
`coshPot`. -/
theorem measureReal_allocGap_le_of_integral_coshPot_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ B M : ℝ} (hγ : 0 < γ) (hB1 : 1 ≤ B)
    {X : Ω → Fin n → ℝ} (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P)
    (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ M) :
    1 - M / B ≤ P.real {ω | allocGap (X ω) ≤ Real.log B / γ} :=
  (measureReal_coshPot_le_ge (zero_lt_one.trans_le hB1) hint hM).trans
    (measureReal_mono fun _ hω ↦ allocGap_le_of_coshPot_le hγ hB1 hω)

/-- Markov extraction of a high-probability upper bound on the number of bins with normalized load
at least $z$. -/
theorem measureReal_card_overload_le_of_integral_coshPot_le {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {γ z B M : ℝ} (hγ : 0 ≤ γ)
    (hB : 0 < B) {X : Ω → Fin n → ℝ} (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P)
    (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ M) :
    1 - M / B ≤ P.real {ω | ((univ.filter fun i : Fin n ↦ z ≤ normLoad (X ω) i).card : ℝ) ≤
      B * Real.exp (-γ * z)} :=
  (measureReal_coshPot_le_ge hB hint hM).trans
    (measureReal_mono fun _ hω ↦ card_overload_le_of_coshPot_le hγ hω)

/-- Markov extraction of a high-probability upper bound on the number of bins with normalized load
at most $-z$. -/
theorem measureReal_card_underload_le_of_integral_coshPot_le {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {γ z B M : ℝ} (hγ : 0 ≤ γ)
    (hB : 0 < B) {X : Ω → Fin n → ℝ} (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P)
    (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ M) :
    1 - M / B ≤ P.real {ω | ((univ.filter fun i : Fin n ↦ normLoad (X ω) i ≤ -z).card : ℝ) ≤
      B * Real.exp (-γ * z)} :=
  (measureReal_coshPot_le_ge hB hint hM).trans
    (measureReal_mono fun _ hω ↦ card_underload_le_of_coshPot_le hγ hω)

/-! ### 3. Sequential Weighted Drift Corollary and Random Tie-Breaking Invariance -/

private lemma sum_tieBreakAvg_overload_rhs {n : ℕ} (γ C S : ℝ) (x p : Fin n → ℝ) :
    ∑ r, overloadPotBin γ x r *
        ((tieBreakAvgProbVec x p r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) =
      ∑ r, overloadPotBin γ x r * ((p r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := by
  have hdiff : ∀ q : Fin n → ℝ, ∑ r, overloadPotBin γ x r *
      ((q r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) =
      γ * (∑ r, q r * Real.exp (γ * sortedNormLoad x r)) +
        ∑ r, overloadPotBin γ x r * (-(1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := fun q ↦ by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ ↦ by
      rw [overloadPotBin_apply]; ring
  rw [hdiff, hdiff, sum_tieBreakAvgProbVec_mul_comp x p (fun y ↦ Real.exp (γ * y))]

private lemma sum_tieBreakAvg_underload_rhs {n : ℕ} (γ C S : ℝ) (x p : Fin n → ℝ) :
    ∑ r, underloadPotBin γ x r *
        ((1 / (n : ℝ) - tieBreakAvgProbVec x p r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) =
      ∑ r, underloadPotBin γ x r * ((1 / (n : ℝ) - p r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := by
  have hdiff : ∀ q : Fin n → ℝ, ∑ r, underloadPotBin γ x r *
      ((1 / (n : ℝ) - q r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) =
      (-γ) * (∑ r, q r * Real.exp (-γ * sortedNormLoad x r)) +
        ∑ r, underloadPotBin γ x r * ((1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := fun q ↦ by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ ↦ by
      rw [underloadPotBin_apply]; ring
  rw [hdiff, hdiff, sum_tieBreakAvgProbVec_mul_comp x p (fun y ↦ Real.exp (-γ * y))]

/-- Single-step weighted overload potential bound under random tie-breaking: averaging the
allocation vector $p$ across equal-load classes yields the exact same upper bound. -/
theorem integral_overloadPot_update_sub_le_of_tieBreakAvg {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {C S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) (x : Fin n → ℝ)
    {B : Ω → Fin n} (hB : Measurable B) {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P)
    {p : Fin n → ℝ} (hp : IsProbVec p) (hc2 : IsCondC2 C p)
    (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = tieBreakAvgProbVec x p r) :
    Integrable (fun ω ↦ overloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (overloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r * ((p r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) :=
  let h := integral_overloadPot_update_sub_le hμ hγ x hB hW hind (isProbVec_tieBreakAvgProbVec x hp)
    (isCondC2_tieBreakAvgProbVec x hc2) hp_law
  ⟨h.1, h.2.trans_eq (sum_tieBreakAvg_overload_rhs γ C S x p)⟩

/-- Single-step weighted underload potential bound under random tie-breaking. -/
theorem integral_underloadPot_update_sub_le_of_tieBreakAvg {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {C S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) (x : Fin n → ℝ)
    {B : Ω → Fin n} (hB : Measurable B) {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P)
    {p : Fin n → ℝ} (hp : IsProbVec p) (hc2 : IsCondC2 C p)
    (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = tieBreakAvgProbVec x p r) :
    Integrable (fun ω ↦ underloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (underloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - underloadPot γ x) ∂P ≤
        ∑ r, underloadPotBin γ x r * ((1 / (n : ℝ) - p r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) :=
  let h := integral_underloadPot_update_sub_le hμ hγ x hB hW hind
    (isProbVec_tieBreakAvgProbVec x hp) (isCondC2_tieBreakAvgProbVec x hc2) hp_law
  ⟨h.1, h.2.trans_eq (sum_tieBreakAvg_underload_rhs γ C S x p)⟩

/-- Filtration-conditional weighted overload drift bound under random tie-breaking. -/
theorem condExp_overloadPot_iidFiltration_update_sub_le_of_tieBreakAvg {n : ℕ} {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] {C S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {t : ℕ}
    {X : (ℕ → E) → Fin n → ℝ} (hX_meas : Measurable[iidFiltration E t] X)
    (hX_int : Integrable (fun ω ↦ overloadPot γ (X ω)) (iidMeasure ν))
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B)) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ x, IndepFun (B x) W ν)
    {p : (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ x, IsProbVec (p x)) (hc2 : ∀ x, IsCondC2 C (p x))
    (hp_law : ∀ x r, ν.real {e | binRank x (B x e) = r} = tieBreakAvgProbVec x (p x) r) :
    let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦
      Function.update (X ω) (B (X ω) (ω t)) (X ω (B (X ω) (ω t)) + W (ω t))
    Integrable (fun ω ↦ overloadPot γ (X' ω)) (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r, overloadPotBin γ (X ω) r *
          ((p (X ω) r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) :=
  let h := condExp_overloadPot_iidFiltration_update_sub_le ν hμ hγ hX_meas hX_int hB hW_meas hW_law
    hind (fun x ↦ isProbVec_tieBreakAvgProbVec x (hp x))
    (fun x ↦ isCondC2_tieBreakAvgProbVec x (hc2 x)) hp_law
  ⟨h.1, h.2.mono fun ω hω ↦ hω.trans_eq (sum_tieBreakAvg_overload_rhs γ C S (X ω) (p (X ω)))⟩

/-- Filtration-conditional weighted underload drift bound under random tie-breaking. -/
theorem condExp_underloadPot_iidFiltration_update_sub_le_of_tieBreakAvg {n : ℕ} {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] {C S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {t : ℕ}
    {X : (ℕ → E) → Fin n → ℝ} (hX_meas : Measurable[iidFiltration E t] X)
    (hX_int : Integrable (fun ω ↦ underloadPot γ (X ω)) (iidMeasure ν))
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B)) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ x, IndepFun (B x) W ν)
    {p : (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ x, IsProbVec (p x)) (hc2 : ∀ x, IsCondC2 C (p x))
    (hp_law : ∀ x r, ν.real {e | binRank x (B x e) = r} = tieBreakAvgProbVec x (p x) r) :
    let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦
      Function.update (X ω) (B (X ω) (ω t)) (X ω (B (X ω) (ω t)) + W (ω t))
    Integrable (fun ω ↦ underloadPot γ (X' ω)) (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r, underloadPotBin γ (X ω) r *
          ((1 / (n : ℝ) - p (X ω) r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) :=
  let h := condExp_underloadPot_iidFiltration_update_sub_le ν hμ hγ hX_meas hX_int hB hW_meas hW_law
    hind (fun x ↦ isProbVec_tieBreakAvgProbVec x (hp x))
    (fun x ↦ isCondC2_tieBreakAvgProbVec x (hc2 x)) hp_law
  ⟨h.1, h.2.mono fun ω hω ↦ hω.trans_eq (sum_tieBreakAvg_underload_rhs γ C S (X ω) (p (X ω)))⟩

private lemma measurable_update_step {n : ℕ} {E : Type*} [MeasurableSpace E]
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B)) {W : E → ℝ}
    (hW : Measurable W) : Measurable (fun q : (Fin n → ℝ) × E ↦
      Function.update q.1 (B q.1 q.2) (q.1 (B q.1 q.2) + W q.2)) :=
  measurable_pi_iff.mpr fun j ↦ by
    have hpj : Measurable (fun q : (Fin n → ℝ) × E ↦ q.1 j) :=
      (continuous_apply j : Continuous fun x : Fin n → ℝ ↦ x j).measurable.comp measurable_fst
    rw [show (fun q : (Fin n → ℝ) × E ↦ Function.update q.1 (B q.1 q.2)
        (q.1 (B q.1 q.2) + W q.2) j) = fun q ↦ if B q.1 q.2 = j then q.1 j + W q.2 else q.1 j by
      ext q; by_cases h : j = B q.1 q.2
      · subst h; simp
      · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h)]]
    exact Measurable.ite (hB (measurableSet_singleton j)) (hpj.add (hW.comp measurable_snd)) hpj

private lemma weighted_step_core {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {δ ε C S γ : ℝ} (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1)
    (hC : 1 ≤ C) (hS : 1 ≤ S) (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * C * S)))
    {B : ℕ → (Fin n → ℝ) → E → Fin n} (hB : ∀ t, Measurable (Function.uncurry (B t))) {W : E → ℝ}
    (hW_meas : Measurable W) {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t x, IsProbVec (p t x))
    (hc1 : ∀ t x, IsCondC1 δ ε (p t x))
    (hΦ_step : ∀ t (X : (ℕ → E) → Fin n → ℝ), Measurable[iidFiltration E t] X →
      Integrable (fun ω ↦ overloadPot γ (X ω)) (iidMeasure ν) →
      Integrable (fun ω ↦ overloadPot γ
        (Function.update (X ω) (B t (X ω) (ω t)) (X ω (B t (X ω) (ω t)) + W (ω t))))
        (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ overloadPot γ
        (Function.update (X ω) (B t (X ω) (ω t)) (X ω (B t (X ω) (ω t)) + W (ω t))) -
        overloadPot γ (X ω) | iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ ∑ r, overloadPotBin γ (X ω) r *
          ((p t (X ω) r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)))
    (hΨ_step : ∀ t (X : (ℕ → E) → Fin n → ℝ), Measurable[iidFiltration E t] X →
      Integrable (fun ω ↦ underloadPot γ (X ω)) (iidMeasure ν) →
      Integrable (fun ω ↦ underloadPot γ
        (Function.update (X ω) (B t (X ω) (ω t)) (X ω (B t (X ω) (ω t)) + W (ω t))))
        (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ underloadPot γ
        (Function.update (X ω) (B t (X ω) (ω t)) (X ω (B t (X ω) (ω t)) + W (ω t))) -
        underloadPot γ (X ω) | iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ ∑ r, underloadPotBin γ (X ω) r *
          ((1 / (n : ℝ) - p t (X ω) r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)))
    (X : ℕ → (ℕ → E) → Fin n → ℝ)
    (hXeq : X = iidTraj (0 : Fin n → ℝ)
      fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)) :
    (∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν)) ∧
      (∀ t, (iidMeasure ν)[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ -coshPot γ (X t ω) * (γ * ε * δ / (8 * (n : ℝ))) + driftMainConst δ * γ * ε) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂(iidMeasure ν) ≤ (8 * driftMainConst δ / δ) * (n : ℝ) := by
  subst hXeq
  set X := iidTraj (0 : Fin n → ℝ) fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)
  have hK : 0 < 2 * C * S := by positivity
  have hγ_K : γ ∈ Set.Ioc 0 (ε * δ / (8 * (2 * C * S))) :=
    ⟨hγ.1, by simpa [show 8 * (2 * C * S) = 16 * C * S by ring] using hγ.2⟩
  have hX_meas : ∀ t, Measurable[iidFiltration E t] (X t) :=
    fun t ↦ measurable_iidTraj_prefix 0 (fun k ↦ measurable_update_step (hB k) hW_meas) t
  have hint_both : ∀ t, Integrable (fun ω ↦ overloadPot γ (X t ω)) (iidMeasure ν) ∧
      Integrable (fun ω ↦ underloadPot γ (X t ω)) (iidMeasure ν) := fun t ↦ by
    induction t with
    | zero => simp only [X, iidTraj_zero_def]; exact ⟨integrable_const _, integrable_const _⟩
    | succ t ih =>
      dsimp only [X]; rw [iidTraj_succ_def]
      exact ⟨(hΦ_step t (X t) (hX_meas t) ih.1).1, (hΨ_step t (X t) (hX_meas t) ih.2).1⟩
  have hXsucc : ∀ t, X (t + 1) = fun ω ↦ Function.update (X t ω) (B t (X t ω) (ω t))
      (X t ω (B t (X t ω) (ω t)) + W (ω t)) := fun t ↦ iidTraj_succ_def 0 _ t
  have hΦ_drift : ∀ t, (iidMeasure ν)[fun ω ↦ overloadPot γ (X (t + 1) ω) - overloadPot γ (X t ω) |
      iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ i, overloadPotBin γ (X t ω) i *
        ((p t (X t ω) i - 1 / (n : ℝ)) * 1 * γ + 2 * C * S * 1 * (γ ^ 2 / (n : ℝ))) := fun t ↦
    (hXsucc t).symm ▸ (hΦ_step t (X t) (hX_meas t) (hint_both t).1).2.mono fun ω hω ↦
      hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)
  have hΨ_drift : ∀ t, (iidMeasure ν)[fun ω ↦ underloadPot γ (X (t + 1) ω) -
      underloadPot γ (X t ω) | iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦
        ∑ i, underloadPotBin γ (X t ω) i *
          ((1 / (n : ℝ) - p t (X t ω) i) * 1 * γ + 2 * C * S * 1 * (γ ^ 2 / (n : ℝ))) := fun t ↦
    (hXsucc t).symm ▸ (hΨ_step t (X t) (hX_meas t) (hint_both t).2).2.mono fun ω hω ↦
      hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)
  obtain ⟨hce, hint⟩ := coshPot_drift_and_integral_le_of_zero (iidFiltration E) hgrid hε hK
    zero_lt_one hγ_K (p := fun t ω ↦ p t (X t ω)) (iidTraj_zero_def 0 _) (fun t ↦ (hint_both t).1)
    (fun t ↦ (hint_both t).2) (fun t ↦ Eventually.of_forall fun ω ↦ ⟨hp t _, hc1 t _⟩) hΦ_drift
    hΨ_drift
  exact ⟨fun t ↦ ((hint_both t).1.add (hint_both t).2).congr
    (Eventually.of_forall fun ω ↦ (coshPot_def γ (X t ω)).symm), fun t ↦ by
      filter_upwards [hce t] with ω hω; simpa only [mul_one, one_mul] using hω, hint⟩

private lemma gamma_le_inv_of_weighted {n : ℕ} {δ ε C S γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hε : ε ∈ Set.Ioo 0 1) (hC : 1 ≤ C) (hS : 0 < S)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * C * S))) : γ ∈ Set.Ioc 0 (1 / S) :=
  ⟨hγ.1, hγ.2.trans (by rw [div_le_div_iff₀ (by positivity) hS]; nlinarith [hε.1, hε.2,
    hgrid.pos, hgrid.lt_one, hC, hS, show ε * δ ≤ 1 by nlinarith [hε.1, hε.2, hgrid.pos,
      hgrid.lt_one]])⟩

/-- Sequential weighted hyperbolic cosine potential drift corollary under Conditions $\mathcal{C}_1$
and $\mathcal{C}_2$ and `IsFiniteMgfWeight S μ`. -/
theorem coshPot_drift_and_integral_le_of_weighted_step {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {δ ε C S γ : ℝ} {μ : Measure ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) (hC : 1 ≤ C) (hμ : IsFiniteMgfWeight S μ)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * C * S))) {B : ℕ → (Fin n → ℝ) → E → Fin n}
    (hB : ∀ t, Measurable (Function.uncurry (B t))) {W : E → ℝ} (hW_meas : Measurable W)
    (hW_law : HasLaw W μ ν) (hind : ∀ t x, IndepFun (B t x) W ν)
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t x, IsProbVec (p t x))
    (hc1 : ∀ t x, IsCondC1 δ ε (p t x)) (hc2 : ∀ t x, IsCondC2 C (p t x))
    (hp_law : ∀ t x r, ν.real {e | binRank x (B t x e) = r} = p t x r) :
    let X := iidTraj (0 : Fin n → ℝ) fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)
    (∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν)) ∧
      (∀ t, (iidMeasure ν)[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ -coshPot γ (X t ω) * (γ * ε * δ / (8 * (n : ℝ))) + driftMainConst δ * γ * ε) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂(iidMeasure ν) ≤ (8 * driftMainConst δ / δ) * (n : ℝ) :=
  let hγS := gamma_le_inv_of_weighted hgrid hε hC hμ.pos hγ
  weighted_step_core ν hgrid hε hC hμ.one_le hγ hB hW_meas hp hc1
    (fun t _ hXm hXi ↦ condExp_overloadPot_iidFiltration_update_sub_le ν hμ hγS hXm hXi (hB t)
      hW_meas hW_law (hind t) (hp t) (hc2 t) (hp_law t))
    (fun t _ hXm hXi ↦ condExp_underloadPot_iidFiltration_update_sub_le ν hμ hγS hXm hXi (hB t)
      hW_meas hW_law (hind t) (hp t) (hc2 t) (hp_law t)) _ rfl

/-- Sequential weighted hyperbolic cosine potential drift corollary under random tie-breaking
(replacing the rank allocation law by `tieBreakAvgProbVec`). -/
theorem coshPot_drift_and_integral_le_of_weighted_step_tieBreakAvg {n : ℕ} {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] {δ ε C S γ : ℝ} {μ : Measure ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) (hC : 1 ≤ C) (hμ : IsFiniteMgfWeight S μ)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * C * S))) {B : ℕ → (Fin n → ℝ) → E → Fin n}
    (hB : ∀ t, Measurable (Function.uncurry (B t))) {W : E → ℝ} (hW_meas : Measurable W)
    (hW_law : HasLaw W μ ν) (hind : ∀ t x, IndepFun (B t x) W ν)
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t x, IsProbVec (p t x))
    (hc1 : ∀ t x, IsCondC1 δ ε (p t x)) (hc2 : ∀ t x, IsCondC2 C (p t x))
    (hp_law : ∀ t x r, ν.real {e | binRank x (B t x e) = r} = tieBreakAvgProbVec x (p t x) r) :
    let X := iidTraj (0 : Fin n → ℝ) fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)
    (∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν)) ∧
      (∀ t, (iidMeasure ν)[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ -coshPot γ (X t ω) * (γ * ε * δ / (8 * (n : ℝ))) + driftMainConst δ * γ * ε) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂(iidMeasure ν) ≤ (8 * driftMainConst δ / δ) * (n : ℝ) :=
  let hγS := gamma_le_inv_of_weighted hgrid hε hC hμ.pos hγ
  weighted_step_core ν hgrid hε hC hμ.one_le hγ hB hW_meas hp hc1
    (fun t _ hXm hXi ↦ condExp_overloadPot_iidFiltration_update_sub_le_of_tieBreakAvg ν hμ hγS hXm
      hXi (hB t) hW_meas hW_law (hind t) (hp t) (hc2 t) (hp_law t))
    (fun t _ hXm hXi ↦ condExp_underloadPot_iidFiltration_update_sub_le_of_tieBreakAvg ν hμ hγS hXm
      hXi (hB t) hW_meas hW_law (hind t) (hp t) (hc2 t) (hp_law t)) _ rfl

/-! ### 4. Monotone Two-Sided Drift Theorem Without Condition $\mathcal{C}_2$ -/

/-- Explicit additive constant $c = 16$ for the monotone two-sided drift theorem without
Condition $\mathcal{C}_2$. -/
def ptwDriftConst : ℝ := 16

lemma ptwDriftConst_def : ptwDriftConst = 16 := by rfl

theorem ptwDriftConst_pos : 0 < ptwDriftConst := by rw [ptwDriftConst_def]; norm_num

private lemma card_filter_val_Ico {n a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  by_cases hab : a ≤ b
  · have h1 := card_filter_val_lt (n := n) hb; have h2 := card_filter_val_lt (n := n) (hab.trans hb)
    have hu : (univ.filter fun i : Fin n ↦ i.1 < b) = (univ.filter fun i : Fin n ↦ i.1 < a) ∪
        univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    rw [hu, card_union_of_disjoint (disjoint_filter.mpr fun _ _ _ _ ↦ by omega), h2] at h1; omega
  · rw [Nat.sub_eq_zero_of_le (by omega), card_eq_zero, filter_eq_empty_iff]; intro _ _; omega

private lemma sum_fin_split_three {n a b : ℕ} (hab : a ≤ b) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = (∑ i : Fin n with i.1 < a, f i) +
      ((∑ i : Fin n with a ≤ i.1 ∧ i.1 < b, f i) + ∑ i : Fin n with b ≤ i.1, f i) := by
  have hu : (univ : Finset (Fin n)) = (univ.filter fun i : Fin n ↦ i.1 < a) ∪
      ((univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b) ∪ univ.filter fun i : Fin n ↦ b ≤ i.1) := by
    ext i; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; omega
  conv_lhs =>
    rw [show ∑ i : Fin n, f i = ∑ i ∈ univ, f i from rfl, hu, sum_union (by
      rw [disjoint_union_right]; exact ⟨disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
        disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩),
      sum_union (disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]

private noncomputable def threeLevelProbVec (n k₁ : ℕ) (α : ℝ) (i : Fin n) : ℝ :=
  if i.1 < k₁ then (1 - α) / (n : ℝ) else if n - k₁ ≤ i.1 then (1 + α) / (n : ℝ) else 1 / (n : ℝ)

private lemma prefixSum_threeLevelProbVec {n k₁ : ℕ} (hk : 2 * k₁ ≤ n) (α : ℝ)
    {m : ℕ} (hm : m ≤ n) : prefixSum m (threeLevelProbVec n k₁ α) =
      if m ≤ k₁ then (1 - α) * (m : ℝ) / (n : ℝ)
      else if m ≤ n - k₁ then ((m : ℝ) - α * (k₁ : ℝ)) / (n : ℝ)
      else 1 - (1 + α) * ((n - m : ℕ) : ℝ) / (n : ℝ) := by
  induction m with
  | zero => simp [prefixSum_zero]
  | succ r ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [prefixSum_succ hm, ih (Nat.le_of_succ_le hm), threeLevelProbVec]
    by_cases h1 : r + 1 ≤ k₁
    · rw [ite_eq_left h1, ite_eq_left (by omega : r ≤ k₁), ite_eq_left (by omega : r < k₁)]
      push_cast; ring
    · rw [ite_eq_right h1]; by_cases h2 : r + 1 ≤ n - k₁
      · rw [ite_eq_left h2, ite_eq_right (by omega : ¬ r < k₁),
          ite_eq_right (by omega : ¬ n - k₁ ≤ r)]
        by_cases h1r : r ≤ k₁
        · rw [ite_eq_left h1r, show r = k₁ by omega]; push_cast; ring
        · rw [ite_eq_right h1r, ite_eq_left (by omega : r ≤ n - k₁)]; push_cast; ring
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ r < k₁),
          ite_eq_left (by omega : n - k₁ ≤ r)]
        by_cases h2r : r ≤ n - k₁
        · have hrk : r = n - k₁ := by omega
          subst hrk
          have hcast : ((n - k₁ : ℕ) : ℝ) = (n : ℝ) - (k₁ : ℝ) := Nat.cast_sub (by omega)
          have hsub : ((n - (n - k₁ + 1) : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, hcast]; norm_num; ring
          by_cases h1r : n - k₁ ≤ k₁
          · have hk2 : (2 : ℝ) * (k₁ : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : 2 * k₁ = n)
            rw [ite_eq_left h1r, hcast, hsub]; field_simp [hn_pos.ne']; rw [← hk2]; ring
          · rw [ite_eq_right h1r, ite_eq_left h2r, hcast, hsub]; field_simp [hn_pos.ne']; ring
        · rw [ite_eq_right (by omega : ¬ r ≤ k₁), ite_eq_right h2r,
            Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : r + 1 ≤ n)]
          push_cast; ring

private lemma isProbVec_threeLevelProbVec {n k₁ : ℕ} (hn : 2 ≤ n) (hk : 2 * k₁ ≤ n)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) : IsProbVec (threeLevelProbVec n k₁ α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  refine isProbVec_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [threeLevelProbVec]; split_ifs
    · exact ⟨div_nonneg (by linarith [hα.2]) hn_pos.le,
        (div_le_one hn_pos).mpr (by linarith [hα.1])⟩
    · exact ⟨div_nonneg (by linarith [hα.1]) hn_pos.le,
        (div_le_one hn_pos).mpr (by linarith [hα.2])⟩
    · exact ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
  · have hsum := prefixSum_threeLevelProbVec hk α le_rfl
    rw [prefixSum_of_le le_rfl] at hsum; rw [hsum, ite_eq_right (by omega : ¬ n ≤ k₁)]
    by_cases h2 : n ≤ n - k₁
    · have hk0 : k₁ = 0 := by omega
      subst hk0; rw [ite_eq_left h2]; simp [hn_pos.ne']
    · rw [ite_eq_right h2, Nat.sub_self]; simp

private lemma prefixMajorizes_threeLevelProbVec {n : ℕ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4))
    {p : Fin n → ℝ} (hd0 : IsCondD0 p)
    (hlo : ∀ i : Fin n, (i.1 + 1 : ℝ) ≤ (n : ℝ) / 3 → p i ≤ (1 - 4 * ε) / (n : ℝ))
    (hhi : ∀ i : Fin n, 2 * (n : ℝ) / 3 ≤ (i.1 + 1 : ℝ) → (1 + 4 * ε) / (n : ℝ) ≤ p i) :
    let k₁ : ℕ := max 1 (n / 3)
    2 ≤ n ∧ 2 * k₁ ≤ n ∧ n - 2 * k₁ ≤ 3 * k₁ ∧
      PrefixMajorizes (threeLevelProbVec n k₁ (4 * ε)) p := by
  intro k₁; have hn1 : 0 < n := hd0.isProbVec.pos_len
  have hn2 : 2 ≤ n := by
    by_contra hlt; have hn_eq : n = 1 := by omega
    subst hn_eq; have h0 := hhi ⟨0, Nat.zero_lt_one⟩ (by norm_num)
    have hsum := hd0.isProbVec.sum_eq_one; simp only [Fin.sum_univ_one] at hsum
    norm_num at h0; linarith [hε.1]
  have hk_2 : 2 * k₁ ≤ n := by dsimp only [k₁]; omega
  have hk_mid : n - 2 * k₁ ≤ 3 * k₁ := by dsimp only [k₁]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_hi : ∀ i : Fin n, n - k₁ ≤ i.1 → (1 + 4 * ε) / (n : ℝ) ≤ p i := fun i hi ↦ hhi i
    (by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show 2 * n ≤ (i.1 + 1) * 3 by
      dsimp only [k₁] at hi; omega))
  have hp_lo : ∀ i : Fin n, i.1 < k₁ → p i ≤ (1 - 4 * ε) / (n : ℝ) := fun i hi ↦ by
    by_cases hn_eq : n = 2
    · subst hn_eq; have h1 := hp_hi ⟨1, by norm_num⟩ (by dsimp only [k₁]; decide)
      have hsum := hd0.isProbVec.sum_eq_one; rw [Fin.sum_univ_two] at hsum
      rw [show i = ⟨0, by norm_num⟩ from Fin.ext (by
        have : k₁ = 1 := by dsimp only [k₁]; decide
        change i.1 = 0; omega)]; norm_num at h1 ⊢; linarith
    · exact hlo i (by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast
        (show (i.1 + 1) * 3 ≤ n by dsimp only [k₁] at hi; omega))
  have hq_prob := isProbVec_threeLevelProbVec hn2 hk_2 (α := 4 * ε)
    ⟨by linarith [hε.1], by linarith [hε.2]⟩
  refine ⟨hn2, hk_2, hk_mid, prefixMajorizes_iff.mpr fun m ↦ ?_⟩
  by_cases hmn : n ≤ m
  · rw [prefixSum_of_le hmn, prefixSum_of_le hmn, hd0.isProbVec.sum_eq_one, hq_prob.sum_eq_one]
  · push Not at hmn; rw [prefixSum_threeLevelProbVec hk_2 (4 * ε) hmn.le]
    have hpref_le : ∀ r ≤ k₁, prefixSum r p ≤ (1 - 4 * ε) * (r : ℝ) / (n : ℝ) := fun r hr ↦
      (prefixSum_def r p).symm ▸ ((sum_le_sum fun i hi ↦ hp_lo i (lt_of_lt_of_le
        (mem_filter.mp hi).2 hr)).trans_eq (by
          rw [sum_const, card_filter_val_lt (by omega : r ≤ n), nsmul_eq_mul]; ring))
    have hsuff_ge : ∀ r, n - k₁ ≤ r → r ≤ n →
        (1 + 4 * ε) * ((n - r : ℕ) : ℝ) / (n : ℝ) ≤ suffixSum r p := fun r hr1 _ ↦
      (suffixSum_def r p).symm ▸ (by rw [sum_const, card_filter_val_ge, nsmul_eq_mul]; ring :
        (1 + 4 * ε) * ((n - r : ℕ) : ℝ) / (n : ℝ) = ∑ _i : Fin n with r ≤ _i.1, (1 + 4 * ε) /
          (n : ℝ)).trans_le (sum_le_sum fun i hi ↦ hp_hi i (hr1.trans (mem_filter.mp hi).2))
    have hseg_eq : ∀ a b, a ≤ b →
        prefixSum b p = prefixSum a p + ∑ i : Fin n with a ≤ i.1 ∧ i.1 < b, p i := fun a b hab ↦ by
      rw [prefixSum_def, prefixSum_def, ← sum_union (disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
      exact sum_congr (by ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega)
        fun _ _ ↦ rfl
    by_cases h1 : m ≤ k₁
    · rw [ite_eq_left h1]; exact hpref_le m h1
    · rw [ite_eq_right h1]; by_cases h2 : m ≤ n - k₁
      · rw [ite_eq_left h2]; by_cases hpm : p ⟨m - 1, by omega⟩ ≤ 1 / (n : ℝ)
        · have hmid_le : ∑ i : Fin n with k₁ ≤ i.1 ∧ i.1 < m, p i ≤ ((m - k₁ : ℕ) : ℝ) /
              (n : ℝ) := (sum_le_sum fun i hi ↦ (hd0.monotone (Fin.le_def.mpr (by
                change i.1 ≤ m - 1; have := (mem_filter.mp hi).2; omega))).trans hpm).trans_eq
            (by rw [sum_const, card_filter_val_Ico hmn.le, nsmul_eq_mul]; ring)
          have hk1 := hpref_le k₁ le_rfl; rw [Nat.cast_sub (by omega : k₁ ≤ m)] at hmid_le
          linarith [hseg_eq k₁ m (by omega), show (1 - 4 * ε) * (k₁ : ℝ) / (n : ℝ) +
            ((m : ℝ) - (k₁ : ℝ)) / (n : ℝ) = ((m : ℝ) - 4 * ε * (k₁ : ℝ)) / (n : ℝ) by ring]
        · push Not at hpm
          have hmid_ge : ((n - k₁ - m : ℕ) : ℝ) / (n : ℝ) ≤
              ∑ i : Fin n with m ≤ i.1 ∧ i.1 < n - k₁, p i :=
            (by rw [sum_const, card_filter_val_Ico (Nat.sub_le n k₁), nsmul_eq_mul]; ring :
              ((n - k₁ - m : ℕ) : ℝ) / (n : ℝ) =
                ∑ _i : Fin n with m ≤ _i.1 ∧ _i.1 < n - k₁, 1 / (n : ℝ)).trans_le
              (sum_le_sum fun i hi ↦ hpm.le.trans (hd0.monotone (Fin.le_def.mpr (by
                change m - 1 ≤ i.1; have := (mem_filter.mp hi).2; omega))))
          have htop := hsuff_ge (n - k₁) le_rfl (Nat.sub_le n k₁)
          rw [suffixSum_eq_one_sub_prefixSum hd0.isProbVec, show n - (n - k₁) = k₁ by omega] at htop
          rw [Nat.cast_sub h2, Nat.cast_sub (by omega : k₁ ≤ n)] at hmid_ge
          have hsub : prefixSum m p ≤ 1 - ((n : ℝ) - (k₁ : ℝ) - (m : ℝ)) / (n : ℝ) -
              (1 + 4 * ε) * (k₁ : ℝ) / (n : ℝ) := by linarith [hseg_eq m (n - k₁) h2]
          exact hsub.trans_eq (by field_simp [hn_pos.ne']; ring)
      · rw [ite_eq_right h2]; have hs := hsuff_ge m (by omega) hmn.le
        rw [suffixSum_eq_one_sub_prefixSum hd0.isProbVec] at hs; linarith

private lemma linearCoshDrift_threeLevel_neg {n k₁ : ℕ} (hk : 2 * k₁ ≤ n) (γ α : ℝ)
    (x : Fin n → ℝ) :
    linearCoshDrift γ (threeLevelProbVec n k₁ α) (-x) =
      linearCoshDrift γ (threeLevelProbVec n k₁ α) x := by
  have hrev : ∀ j : Fin n, 1 / (n : ℝ) - threeLevelProbVec n k₁ α (Fin.rev j) =
      threeLevelProbVec n k₁ α j - 1 / (n : ℝ) := fun j ↦ by
    dsimp only [threeLevelProbVec]; rw [Fin.val_rev]; have hj := j.2
    by_cases h1 : j.1 < k₁
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ n - (j.1 + 1) < k₁),
        ite_eq_left (by omega : n - k₁ ≤ n - (j.1 + 1))]; ring
    · rw [ite_eq_right h1]; by_cases h2 : n - k₁ ≤ j.1
      · rw [ite_eq_left h2, ite_eq_left (by omega : n - (j.1 + 1) < k₁)]; ring
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ n - (j.1 + 1) < k₁),
          ite_eq_right (by omega : ¬ n - k₁ ≤ n - (j.1 + 1))]
  rw [linearCoshDrift_def, linearCoshDrift_def, linearOverloadDrift_def, linearOverloadDrift_def,
    linearUnderloadDrift_def, linearUnderloadDrift_def, add_comm]
  have h1 : ∑ i, overloadPotBin γ (-x) i * (threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) * γ =
      ∑ i, underloadPotBin γ x i * (1 / (n : ℝ) - threeLevelProbVec n k₁ α i) * γ :=
    (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun j _ ↦ by
      simp only [Fin.revPerm_apply, overloadPotBin_neg, Fin.rev_rev, ← hrev])
  have h2 : ∑ i, underloadPotBin γ (-x) i * (1 / (n : ℝ) - threeLevelProbVec n k₁ α i) * γ =
      ∑ i, overloadPotBin γ x i * (threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) * γ :=
    (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun j _ ↦ by
      simp only [Fin.revPerm_apply, underloadPotBin_neg, Fin.rev_rev, hrev])
  rw [h1, h2]

private lemma threeLevel_drift_identity {n k₁ : ℕ} (hk : 2 * k₁ ≤ n) (γ α : ℝ) (x : Fin n → ℝ) :
    linearCoshDrift γ (threeLevelProbVec n k₁ α) x = (γ * α / (n : ℝ)) *
      ((∑ i : Fin n with n - k₁ ≤ i.1, overloadPotBin γ x i) +
        (∑ i : Fin n with i.1 < k₁, underloadPotBin γ x i) -
        ((∑ i : Fin n with i.1 < k₁, overloadPotBin γ x i) +
          ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i)) := by
  have hk_le : k₁ ≤ n - k₁ := by omega
  have hmid0 : ∀ i : Fin n, k₁ ≤ i.1 ∧ i.1 < n - k₁ →
      threeLevelProbVec n k₁ α i - 1 / (n : ℝ) = 0 := fun i hi ↦ by
    dsimp only [threeLevelProbVec]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hlo0 : ∀ i : Fin n, i.1 < k₁ →
      threeLevelProbVec n k₁ α i - 1 / (n : ℝ) = -(α / (n : ℝ)) := fun i hi ↦ by
    dsimp only [threeLevelProbVec]; rw [ite_eq_left hi]; ring
  have hhi0 : ∀ i : Fin n, n - k₁ ≤ i.1 →
      threeLevelProbVec n k₁ α i - 1 / (n : ℝ) = α / (n : ℝ) := fun i hi ↦ by
    dsimp only [threeLevelProbVec]; rw [ite_eq_right (by omega), ite_eq_left hi]; ring
  have hsub_neg : ∀ i, 1 / (n : ℝ) - threeLevelProbVec n k₁ α i =
      -(threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) := fun i ↦ by ring
  have hsumO : ∑ i : Fin n, overloadPotBin γ x i * (threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) * γ =
      (γ * α / (n : ℝ)) * ((∑ i : Fin n with n - k₁ ≤ i.1, overloadPotBin γ x i) -
        ∑ i : Fin n with i.1 < k₁, overloadPotBin γ x i) := by
    rw [sum_fin_split_three hk_le]
    have h1 : ∑ i : Fin n with i.1 < k₁, overloadPotBin γ x i *
        (threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) * γ =
        -(γ * α / (n : ℝ)) * ∑ i : Fin n with i.1 < k₁, overloadPotBin γ x i := by
      rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by rw [hlo0 i (mem_filter.mp hi).2]; ring
    have h2 : ∑ i : Fin n with k₁ ≤ i.1 ∧ i.1 < n - k₁, overloadPotBin γ x i *
        (threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) * γ = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hmid0 i (mem_filter.mp hi).2]; ring
    have h3 : ∑ i : Fin n with n - k₁ ≤ i.1, overloadPotBin γ x i *
        (threeLevelProbVec n k₁ α i - 1 / (n : ℝ)) * γ =
        (γ * α / (n : ℝ)) * ∑ i : Fin n with n - k₁ ≤ i.1, overloadPotBin γ x i := by
      rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by rw [hhi0 i (mem_filter.mp hi).2]; ring
    rw [h1, h2, h3]; ring
  have hsumU : ∑ i : Fin n, underloadPotBin γ x i *
      (1 / (n : ℝ) - threeLevelProbVec n k₁ α i) * γ =
      (γ * α / (n : ℝ)) * ((∑ i : Fin n with i.1 < k₁, underloadPotBin γ x i) -
        ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i) := by
    rw [sum_fin_split_three hk_le]
    have h1 : ∑ i : Fin n with i.1 < k₁, underloadPotBin γ x i *
        (1 / (n : ℝ) - threeLevelProbVec n k₁ α i) * γ =
        (γ * α / (n : ℝ)) * ∑ i : Fin n with i.1 < k₁, underloadPotBin γ x i := by
      rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by
        rw [hsub_neg, hlo0 i (mem_filter.mp hi).2]; ring
    have h2 : ∑ i : Fin n with k₁ ≤ i.1 ∧ i.1 < n - k₁, underloadPotBin γ x i *
        (1 / (n : ℝ) - threeLevelProbVec n k₁ α i) * γ = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hsub_neg, hmid0 i (mem_filter.mp hi).2]; ring
    have h3 : ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i *
        (1 / (n : ℝ) - threeLevelProbVec n k₁ α i) * γ =
        -(γ * α / (n : ℝ)) * ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i := by
      rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by
        rw [hsub_neg, hhi0 i (mem_filter.mp hi).2]; ring
    rw [h1, h2, h3]; ring
  rw [linearCoshDrift_def, linearOverloadDrift_def, linearUnderloadDrift_def, hsumO, hsumU]; ring

private lemma ptw_tail_jensen_le {n k₁ : ℕ} (hk1 : 1 ≤ k₁) (hk : 2 * k₁ ≤ n)
    (h2k : 2 * k₁ ≤ n - k₁ + 1) {γ : ℝ} (hγ : 0 < γ) {x : Fin n → ℝ}
    (hheavy : 1 < γ * sortedNormLoad x ⟨n - k₁, by omega⟩) :
    (k₁ : ℝ) * (overloadPotBin γ x ⟨n - k₁, by omega⟩) ^ 2 ≤
      ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i := by
  let idxL : Fin n := ⟨n - k₁, by omega⟩; have hyL : 0 < sortedNormLoad x idxL := by nlinarith
  let Gneg := univ.filter fun i : Fin n ↦ sortedNormLoad x i < 0
  have hGneg_ne : Gneg.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hall : ∀ i : Fin n, 0 ≤ sortedNormLoad x i := fun i ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (mem_filter.mpr ⟨mem_univ i, hlt⟩) (hem ▸ notMem_empty i)
    linarith [sum_sortedNormLoad (by omega) x, lt_of_lt_of_le hyL
      (single_le_sum (fun i _ ↦ hall i) (mem_univ idxL))]
  have hGneg_sub : Gneg ⊆ univ.filter fun i : Fin n ↦ n - k₁ ≤ i.1 := fun i hi ↦ by
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩; by_contra hlt; push Not at hlt
    linarith [(mem_filter.mp hi).2, antitone_sortedNormLoad x
      (Fin.le_def.mpr (show i.1 ≤ idxL.1 by dsimp only [idxL]; omega) : i ≤ idxL)]
  have hk_pos_r : (0 : ℝ) < (Gneg.card : ℝ) := Nat.cast_pos.mpr hGneg_ne.card_pos
  have hk_le : (Gneg.card : ℝ) ≤ (k₁ : ℝ) := by
    have := (card_le_card hGneg_sub).trans_eq (card_filter_val_ge n (n - k₁))
    exact_mod_cast (show Gneg.card ≤ k₁ by omega)
  have hhole : (2 * (k₁ : ℝ)) * (γ * sortedNormLoad x idxL) ≤
      γ * ∑ i ∈ Gneg, (-sortedNormLoad x i) := by
    have hsplit0 := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ sortedNormLoad x i < 0)
      (sortedNormLoad x); rw [sum_sortedNormLoad (by omega) x] at hsplit0
    have hsub : univ.filter (fun i : Fin n ↦ i.1 < n - k₁ + 1) ⊆
        univ.filter (fun i : Fin n ↦ ¬ sortedNormLoad x i < 0) := fun i hi ↦
      mem_filter.mpr ⟨mem_univ i, not_lt.mpr (hyL.le.trans (antitone_sortedNormLoad x
        (Fin.le_def.mpr (show i.1 ≤ idxL.1 by
          have := (mem_filter.mp hi).2; dsimp only [idxL]; omega) : i ≤ idxL)))⟩
    have hsum_ge : ((n - k₁ + 1 : ℕ) : ℝ) * sortedNormLoad x idxL ≤
        ∑ i ∈ Gneg, (-sortedNormLoad x i) := by
      rw [sum_neg_distrib, show -(∑ i ∈ Gneg, sortedNormLoad x i) =
        ∑ i : Fin n with ¬ sortedNormLoad x i < 0, sortedNormLoad x i by linarith]
      exact (by rw [sum_const, card_filter_val_lt (by omega : n - k₁ + 1 ≤ n), nsmul_eq_mul] :
        ((n - k₁ + 1 : ℕ) : ℝ) * sortedNormLoad x idxL =
          ∑ _i : Fin n with _i.1 < n - k₁ + 1, sortedNormLoad x idxL).trans_le
        ((sum_le_sum fun i hi ↦ antitone_sortedNormLoad x (Fin.le_def.mpr (show i.1 ≤ idxL.1 by
          have := (mem_filter.mp hi).2; dsimp only [idxL]; omega) : i ≤ idxL)).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ not_lt.mp (mem_filter.mp hi).2))
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h2k : 2 * (k₁ : ℝ) ≤ ((n - k₁ + 1 : ℕ) : ℝ)) (mul_pos hγ hyL).le).trans
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hsum_ge hγ.le))
  have hjensen : (Gneg.card : ℝ) * Real.exp ((2 * (k₁ : ℝ)) * (γ * sortedNormLoad x idxL) /
      (Gneg.card : ℝ)) ≤ ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i := by
    have hconv := convexOn_exp.map_sum_le (t := Gneg) (w := fun _ ↦ (Gneg.card : ℝ)⁻¹)
      (p := fun i ↦ -γ * sortedNormLoad x i) (fun _ _ ↦ by positivity)
      (by simp [hk_pos_r.ne']) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← mul_sum] at hconv
    have havg : (2 * (k₁ : ℝ)) * (γ * sortedNormLoad x idxL) / (Gneg.card : ℝ) ≤
        (Gneg.card : ℝ)⁻¹ * (-γ * ∑ i ∈ Gneg, sortedNormLoad x i) := by
      rw [div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left (hhole.trans_eq ?_)
        (inv_nonneg.mpr hk_pos_r.le)
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hm := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr havg).trans hconv) hk_pos_r.le
    conv_rhs at hm => rw [← mul_assoc, mul_inv_cancel₀ hk_pos_r.ne', one_mul]
    exact (by simpa only [mul_assoc, underloadPotBin_apply] using hm :
      (Gneg.card : ℝ) * Real.exp ((2 * (k₁ : ℝ)) * (γ * sortedNormLoad x idxL) /
        (Gneg.card : ℝ)) ≤ ∑ i ∈ Gneg, underloadPotBin γ x i).trans
      (sum_le_sum_of_subset_of_nonneg hGneg_sub fun i _ _ ↦ (underloadPotBin_pos γ x i).le)
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk1
  have hanti := antitoneOn_mul_exp_div (k := (2 * (k₁ : ℝ)) * (γ * sortedNormLoad x idxL))
    (by positivity) ⟨hk_pos_r, by nlinarith⟩ ⟨hk1_pos, by nlinarith⟩ hk_le
  dsimp only at hanti
  rw [show (2 * (k₁ : ℝ)) * (γ * sortedNormLoad x idxL) / (k₁ : ℝ) =
      2 * (γ * sortedNormLoad x idxL) by field_simp [hk1_pos.ne'],
    show Real.exp (2 * (γ * sortedNormLoad x idxL)) = (overloadPotBin γ x idxL) ^ 2 by
      rw [overloadPotBin_apply, sq, ← Real.exp_add]; congr 1; ring] at hanti
  exact hanti.trans hjensen

private lemma linearCoshDrift_threeLevel_le_case1 {n k₁ : ℕ} (hk1 : 1 ≤ k₁) (hk : 2 * k₁ ≤ n)
    (hmid : n - 2 * k₁ ≤ 3 * k₁) (h2k : 2 * k₁ ≤ n - k₁ + 1) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    {x : Fin n → ℝ} (hyH : 0 ≤ sortedNormLoad x ⟨k₁ - 1, by omega⟩) :
    linearCoshDrift γ (threeLevelProbVec n k₁ α) x ≤
      -coshPot γ x * (γ * α / (4 * (n : ℝ))) + 4 * γ * α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : k₁ ≤ n - k₁ := by omega
  let H := univ.filter fun i : Fin n ↦ i.1 < k₁
  let M := univ.filter fun i : Fin n ↦ k₁ ≤ i.1 ∧ i.1 < n - k₁
  let L := univ.filter fun i : Fin n ↦ n - k₁ ≤ i.1
  have hH_card : H.card = k₁ := card_filter_val_lt (by omega)
  have hM_card : M.card = n - 2 * k₁ := by rw [card_filter_val_Ico (Nat.sub_le n k₁)]; omega
  have hL_card : L.card = k₁ := by rw [card_filter_val_ge]; omega
  let idxH : Fin n := ⟨k₁ - 1, by omega⟩; let idxL : Fin n := ⟨n - k₁, by omega⟩
  have hΨ_H : ∑ i ∈ H, underloadPotBin γ x i ≤ (k₁ : ℝ) :=
    (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
      rw [underloadPotBin_apply]; exact Real.exp_le_one_iff.mpr (by
        have hy := hyH.trans (antitone_sortedNormLoad x (Fin.le_def.mpr
          (show i.1 ≤ idxH.1 by have := (mem_filter.mp hi).2; dsimp only [idxH]; omega)))
        nlinarith)).trans_eq (by rw [sum_const, hH_card, nsmul_eq_mul, mul_one])
  have hΦ_M : ∑ i ∈ M, overloadPotBin γ x i ≤ 3 * ∑ i ∈ H, overloadPotBin γ x i := by
    have h1 : ∑ i ∈ M, overloadPotBin γ x i ≤ ((n - 2 * k₁ : ℕ) : ℝ) * overloadPotBin γ x idxH :=
      (sum_le_sum fun i hi ↦ antitone_overloadPotBin hγ.le x (Fin.le_def.mpr
        (show idxH.1 ≤ i.1 by have := (mem_filter.mp hi).2; dsimp only [idxH]; omega))).trans_eq
        (by rw [sum_const, hM_card, nsmul_eq_mul])
    have h2 := (by rw [sum_const, hH_card, nsmul_eq_mul] :
      (k₁ : ℝ) * overloadPotBin γ x idxH = ∑ _i ∈ H, overloadPotBin γ x idxH).trans_le
      (sum_le_sum fun i hi ↦ antitone_overloadPotBin hγ.le x (Fin.le_def.mpr
        (show i.1 ≤ idxH.1 by have := (mem_filter.mp hi).2; dsimp only [idxH]; omega)))
    exact (h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmid :
      ((n - 2 * k₁ : ℕ) : ℝ) ≤ 3 * (k₁ : ℝ)) (overloadPotBin_pos γ x idxH).le)).trans
      (by linarith)
  rw [threeLevel_drift_identity hk γ α x]
  suffices hcore : (∑ i ∈ L, overloadPotBin γ x i) + (∑ i ∈ H, underloadPotBin γ x i) -
      ((∑ i ∈ H, overloadPotBin γ x i) + ∑ i ∈ L, underloadPotBin γ x i) ≤
      -(1 / 4 : ℝ) * coshPot γ x + 4 * (n : ℝ) by
    have hm := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ γ * α / (n : ℝ))
    linarith [show (γ * α / (n : ℝ)) * (-(1 / 4 : ℝ) * coshPot γ x + 4 * (n : ℝ)) =
      -coshPot γ x * (γ * α / (4 * (n : ℝ))) + 4 * γ * α by field_simp [hn_pos.ne']]
  have hcosh_split : coshPot γ x = ((∑ i ∈ H, overloadPotBin γ x i) +
      (∑ i ∈ M, overloadPotBin γ x i) + ∑ i ∈ L, overloadPotBin γ x i) +
      ((∑ i ∈ H, underloadPotBin γ x i) + (∑ i ∈ M, underloadPotBin γ x i) +
        ∑ i ∈ L, underloadPotBin γ x i) := by
    rw [coshPot_def, overloadPot_def, underloadPot_def, sum_fin_split_three hk_le,
      sum_fin_split_three hk_le]; dsimp only [H, M, L]; ring
  have h2k_le_n : 2 * (k₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  by_cases hyL : sortedNormLoad x idxL ≤ 0
  · have hΦ_L : ∑ i ∈ L, overloadPotBin γ x i ≤ (k₁ : ℝ) :=
      (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
        rw [overloadPotBin_apply]; exact Real.exp_le_one_iff.mpr (by
          have hy := (antitone_sortedNormLoad x (Fin.le_def.mpr
            (show idxL.1 ≤ i.1 from (mem_filter.mp hi).2))).trans hyL
          nlinarith)).trans_eq (by rw [sum_const, hL_card, nsmul_eq_mul, mul_one])
    have h1 : ∑ i ∈ M, underloadPotBin γ x i ≤
        ((n - 2 * k₁ : ℕ) : ℝ) * underloadPotBin γ x idxL :=
      (sum_le_sum fun i hi ↦ monotone_underloadPotBin hγ.le x (Fin.le_def.mpr
        (show i.1 ≤ idxL.1 by have := (mem_filter.mp hi).2; dsimp only [idxL]; omega))).trans_eq
        (by rw [sum_const, hM_card, nsmul_eq_mul])
    have h2 := (by rw [sum_const, hL_card, nsmul_eq_mul] :
      (k₁ : ℝ) * underloadPotBin γ x idxL = ∑ _i ∈ L, underloadPotBin γ x idxL).trans_le
      (sum_le_sum fun i hi ↦ monotone_underloadPotBin hγ.le x
        (Fin.le_def.mpr (show idxL.1 ≤ i.1 from (mem_filter.mp hi).2)))
    have hΨ_M : ∑ i ∈ M, underloadPotBin γ x i ≤ 3 * ∑ i ∈ L, underloadPotBin γ x i :=
      (h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmid :
        ((n - 2 * k₁ : ℕ) : ℝ) ≤ 3 * (k₁ : ℝ)) (underloadPotBin_pos γ x idxL).le)).trans
        (by linarith)
    linarith [hcosh_split]
  · push Not at hyL
    have hΨ_M : ∑ i ∈ M, underloadPotBin γ x i ≤ ((n - 2 * k₁ : ℕ) : ℝ) :=
      (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
        rw [underloadPotBin_apply]; exact Real.exp_le_one_iff.mpr (by
          have hy := hyL.le.trans (antitone_sortedNormLoad x (Fin.le_def.mpr
            (show i.1 ≤ idxL.1 by have := (mem_filter.mp hi).2; dsimp only [idxL]; omega)))
          nlinarith)).trans_eq (by rw [sum_const, hM_card, nsmul_eq_mul, mul_one])
    have hΦ_L_ub : ∑ i ∈ L, overloadPotBin γ x i ≤ (k₁ : ℝ) * overloadPotBin γ x idxL :=
      (sum_le_sum fun i hi ↦ antitone_overloadPotBin hγ.le x (Fin.le_def.mpr
        (show idxL.1 ≤ i.1 from (mem_filter.mp hi).2))).trans_eq
        (by rw [sum_const, hL_card, nsmul_eq_mul])
    have hmn_cast : ((n - 2 * k₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (2 * k₁)
    have hΦH_nn : 0 ≤ ∑ i ∈ H, overloadPotBin γ x i :=
      sum_nonneg fun i _ ↦ (overloadPotBin_pos γ x i).le
    have hΦL_nn : 0 ≤ ∑ i ∈ L, overloadPotBin γ x i :=
      sum_nonneg fun i _ ↦ (overloadPotBin_pos γ x i).le
    by_cases hlight : γ * sortedNormLoad x idxL ≤ 1
    · have hΦ_idxL : overloadPotBin γ x idxL ≤ 3 :=
        (overloadPotBin_apply γ x idxL).symm ▸ (Real.exp_le_exp.mpr hlight).trans
          (by linarith [exp_le_one_add_add_sq (v := 1) (by norm_num)])
      have hΨL_nn : 0 ≤ ∑ i ∈ L, underloadPotBin γ x i :=
        sum_nonneg fun i _ ↦ (underloadPotBin_pos γ x i).le
      nlinarith [Nat.cast_nonneg (α := ℝ) k₁]
    · push Not at hlight
      have hdom : 2 * ∑ i ∈ L, overloadPotBin γ x i ≤ ∑ i ∈ L, underloadPotBin γ x i := by
        have hΦ_ge : (2 : ℝ) ≤ overloadPotBin γ x idxL :=
          (overloadPotBin_apply γ x idxL).symm ▸ (by linarith [Real.add_one_le_exp 1] :
            (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hlight.le)
        exact (mul_le_mul_of_nonneg_left hΦ_L_ub zero_le_two).trans
          ((by nlinarith [Nat.cast_nonneg (α := ℝ) k₁, overloadPotBin_pos γ x idxL] :
            2 * ((k₁ : ℝ) * overloadPotBin γ x idxL) ≤
              (k₁ : ℝ) * (overloadPotBin γ x idxL) ^ 2).trans
            (ptw_tail_jensen_le hk1 hk h2k hγ hlight))
      linarith [hcosh_split]

private lemma linearCoshDrift_threeLevel_le {n k₁ : ℕ} (hk1 : 1 ≤ k₁) (hk : 2 * k₁ ≤ n)
    (hmid : n - 2 * k₁ ≤ 3 * k₁) (h2k : 2 * k₁ ≤ n - k₁ + 1) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (x : Fin n → ℝ) :
    linearCoshDrift γ (threeLevelProbVec n k₁ α) x ≤
      -coshPot γ x * (γ * α / (4 * (n : ℝ))) + 4 * γ * α := by
  by_cases hyH : 0 ≤ sortedNormLoad x ⟨k₁ - 1, by omega⟩
  · exact linearCoshDrift_threeLevel_le_case1 hk1 hk hmid h2k hγ hα hyH
  · push Not at hyH
    have hyNeg : 0 ≤ sortedNormLoad (-x) ⟨k₁ - 1, by omega⟩ := by
      have hrev : sortedNormLoad (-x) ⟨n - k₁, by omega⟩ =
          -sortedNormLoad x ⟨k₁ - 1, by omega⟩ := by
        rw [sortedNormLoad_neg]; congr 2; ext; rw [Fin.val_rev]
        change n - (n - k₁ + 1) = k₁ - 1; omega
      linarith [antitone_sortedNormLoad (-x) (Fin.le_def.mpr (show k₁ - 1 ≤ n - k₁ by omega) :
        (⟨k₁ - 1, by omega⟩ : Fin n) ≤ ⟨n - k₁, by omega⟩)]
    rw [← linearCoshDrift_threeLevel_neg hk γ α x, ← coshPot_neg γ x]
    exact linearCoshDrift_threeLevel_le_case1 hk1 hk hmid h2k hγ hα hyNeg

private lemma ptw_tail_quad_le {n : ℕ} (hn2 : 2 ≤ n) {ε S γ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4))
    (hS_pos : 0 < S) (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hSγ2_le : S * γ ^ 2 ≤ γ * ε / 6)
    {p : Fin n → ℝ} (hp : IsProbVec p) (x : Fin n → ℝ) :
    ∑ r : Fin n with n - max 1 (n / 3) ≤ r.1, overloadPotBin γ x r * (S * γ ^ 2 * p r) ≤
      coshPot γ x * (γ * ε / (12 * (n : ℝ))) + 1 := by
  let k₁ : ℕ := max 1 (n / 3); have hk1 : 1 ≤ k₁ := le_max_left 1 (n / 3)
  have hk_2 : 2 * k₁ ≤ n := by dsimp only [k₁]; omega
  have h2k : 2 * k₁ ≤ n - k₁ + 1 := by dsimp only [k₁]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let idxL : Fin n := ⟨n - k₁, by omega⟩
  have htail_le : ∑ r : Fin n with n - k₁ ≤ r.1, overloadPotBin γ x r * (S * γ ^ 2 * p r) ≤
      overloadPotBin γ x idxL * (γ * ε / 6) := by
    have h1 : ∑ r : Fin n with n - k₁ ≤ r.1, overloadPotBin γ x r * (S * γ ^ 2 * p r) ≤
        ∑ r : Fin n with n - k₁ ≤ r.1, overloadPotBin γ x idxL * (S * γ ^ 2 * p r) :=
      sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
        (antitone_overloadPotBin hγ_pos.le x (Fin.le_def.mpr (mem_filter.mp hr).2))
        (mul_nonneg (by positivity) (hp.nonneg r))
    have h2 : ∑ r : Fin n with n - k₁ ≤ r.1, overloadPotBin γ x idxL * (S * γ ^ 2 * p r) =
        overloadPotBin γ x idxL * (S * γ ^ 2) * ∑ r : Fin n with n - k₁ ≤ r.1, p r := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hsum1 := (sum_le_univ_sum_of_nonneg (s := univ.filter fun r : Fin n ↦ n - k₁ ≤ r.1)
      hp.nonneg).trans_eq hp.sum_eq_one
    have hΦ_nn : 0 ≤ overloadPotBin γ x idxL := (overloadPotBin_pos γ x idxL).le
    exact h1.trans (h2.symm ▸ ((mul_le_mul_of_nonneg_left hsum1 (mul_nonneg hΦ_nn
      (by positivity))).trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hSγ2_le hΦ_nn)))
  by_cases hlight : γ * sortedNormLoad x idxL ≤ 1
  · have hΦL : overloadPotBin γ x idxL ≤ 3 :=
      (overloadPotBin_apply γ x idxL).symm ▸ (Real.exp_le_exp.mpr hlight).trans
        (by linarith [exp_le_one_add_add_sq (v := 1) (by norm_num)])
    have hε0 : 0 ≤ γ * ε / 6 := by have := hε.1; positivity
    nlinarith [mul_nonneg (coshPot_nonneg γ x) (by have := hε.1; positivity :
      0 ≤ γ * ε / (12 * (n : ℝ))), mul_le_mul_of_nonneg_right hΦL hε0, hγ_pos, hγ_le1, hε.1, hε.2]
  · push Not at hlight
    have h5k : (n : ℝ) / 5 ≤ (k₁ : ℝ) := by
      have : (n : ℝ) ≤ 5 * (k₁ : ℝ) := by exact_mod_cast (show n ≤ 5 * k₁ by dsimp only [k₁]; omega)
      linarith
    have hsub_cosh : ∑ i : Fin n with n - k₁ ≤ i.1, underloadPotBin γ x i ≤ coshPot γ x := by
      rw [coshPot_def, underloadPot_def]; linarith [overloadPot_nonneg γ x,
        sum_le_univ_sum_of_nonneg (s := univ.filter fun i : Fin n ↦ n - k₁ ≤ i.1)
          fun i ↦ (underloadPotBin_pos γ x i).le]
    have hcosh_lb : ((n : ℝ) / 5) * (overloadPotBin γ x idxL) ^ 2 ≤ coshPot γ x :=
      ((mul_le_mul_of_nonneg_right h5k (sq_nonneg _)).trans
        (ptw_tail_jensen_le hk1 hk_2 h2k hγ_pos hlight)).trans hsub_cosh
    have hquad_lb : (γ * ε / 60) * (overloadPotBin γ x idxL) ^ 2 ≤
        coshPot γ x * (γ * ε / (12 * (n : ℝ))) :=
      le_of_eq_of_le (by field_simp [hn_pos.ne']; ring) (mul_le_mul_of_nonneg_right hcosh_lb
        (by have := hε.1; positivity : 0 ≤ γ * ε / (12 * (n : ℝ))))
    have hsq : 0 ≤ (γ * ε / 60) * (overloadPotBin γ x idxL - 5) ^ 2 := by have := hε.1; positivity
    nlinarith [show overloadPotBin γ x idxL * (γ * ε / 6) =
      (γ * ε / 60) * (overloadPotBin γ x idxL) ^ 2 -
        (γ * ε / 60) * (overloadPotBin γ x idxL - 5) ^ 2 + (5 / 12) * (γ * ε) by ring,
      show (5 / 12) * (γ * ε) ≤ 1 by nlinarith [hγ_pos, hγ_le1, hε.1, hε.2]]

private lemma ptw_raw_drift_le {n : ℕ} {ε S γ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4)) (hS : 1 ≤ S)
    (hγ : γ ∈ Set.Ioc 0 (ε / (6 * S))) {p : Fin n → ℝ} (hd0 : IsCondD0 p)
    (hlo : ∀ i : Fin n, (i.1 + 1 : ℝ) ≤ (n : ℝ) / 3 → p i ≤ (1 - 4 * ε) / (n : ℝ))
    (hhi : ∀ i : Fin n, 2 * (n : ℝ) / 3 ≤ (i.1 + 1 : ℝ) → (1 + 4 * ε) / (n : ℝ) ≤ p i)
    (x : Fin n → ℝ) :
    (∑ r, overloadPotBin γ x r *
        ((p r - 1 / (n : ℝ)) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r))) +
      (∑ r, underloadPotBin γ x r *
        ((1 / (n : ℝ) - p r) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r))) ≤
      -coshPot γ x * (γ * ε / (4 * (n : ℝ))) + ptwDriftConst := by
  obtain ⟨hn2, hk_2, hk_mid, hmaj⟩ := prefixMajorizes_threeLevelProbVec hε hd0 hlo hhi
  set k₁ : ℕ := max 1 (n / 3); have h2k : 2 * k₁ ≤ n - k₁ + 1 := by dsimp only [k₁]; omega
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS; have hγ_pos : 0 < γ := hγ.1
  have hSγ_le : S * γ ≤ ε / 6 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 6 * S)).mp hγ.2]
  have hSγ2_le : S * γ ^ 2 ≤ γ * ε / 6 := by nlinarith [mul_le_mul_of_nonneg_left hSγ_le hγ_pos.le]
  have hγ_le1 : γ ≤ 1 := by nlinarith [hS, hSγ_le, hε.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hq_prob := isProbVec_threeLevelProbVec hn2 hk_2 (α := 4 * ε)
    ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hlin_cosh : linearCoshDrift γ p x ≤ -coshPot γ x * (γ * ε / (n : ℝ)) + 16 * γ * ε := by
    have h1 := add_le_add (linearOverloadDrift_le_of_prefixMajorizes hγ_pos.le hd0.isProbVec hq_prob
      hmaj x) (linearUnderloadDrift_le_of_prefixMajorizes hγ_pos.le hd0.isProbVec hq_prob hmaj x)
    have h2 := linearCoshDrift_threeLevel_le (le_max_left 1 (n / 3)) hk_2 hk_mid h2k hγ_pos
      (by linarith [hε.1] : 0 < 4 * ε) x
    rw [linearCoshDrift_def] at h2 ⊢
    linarith [show -coshPot γ x * (γ * (4 * ε) / (4 * (n : ℝ))) = -coshPot γ x * (γ * ε / (n : ℝ))
      by ring]
  have hcheb_over : linearOverloadDrift γ p x ≤ 0 := by
    have hpair : ∑ i : Fin n, ∑ j : Fin n,
        (overloadPotBin γ x i - overloadPotBin γ x j) * (p i - p j) ≤ 0 :=
      sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ by
        rcases le_total i j with hij | hij
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
            (antitone_overloadPotBin hγ_pos.le x hij)) (sub_nonpos.mpr (hd0.monotone hij))
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (antitone_overloadPotBin hγ_pos.le x hij)) (sub_nonneg.mpr (hd0.monotone hij))
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n,
        (overloadPotBin γ x i - overloadPotBin γ x j) * (p i - p j) =
        2 * (n : ℝ) * (∑ i, overloadPotBin γ x i * (p i - 1 / (n : ℝ))) := by
      conv_lhs => simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, hd0.isProbVec.sum_eq_one, mul_one]
      simp_rw [mul_sub, sum_sub_distrib, mul_one_div, ← sum_div]; field_simp [hn_pos.ne']
      rw [show ∑ j : Fin n, overloadPotBin γ x j * (n : ℝ) * p j =
        (n : ℝ) * ∑ j, overloadPotBin γ x j * p j by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]; ring
    rw [hsum_eq] at hpair; rw [linearOverloadDrift_def, ← sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hn_pos]) hγ_pos.le
  have hp_head : ∀ r : Fin n, r.1 < n - k₁ → p r ≤ 3 / (n : ℝ) := fun r hr ↦ by
    have h3n : (n : ℝ) ≤ 3 * ((n - r.1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 3 * (n - r.1) by dsimp only [k₁] at hr; omega)
    have hcard : (n : ℝ) / 3 ≤ ((univ.filter fun j : Fin n ↦ r.1 ≤ j.1).card : ℝ) := by
      rw [card_filter_val_ge]; linarith
    have hsum : ((univ.filter fun j : Fin n ↦ r.1 ≤ j.1).card : ℝ) * p r ≤ 1 :=
      (by rw [sum_const, nsmul_eq_mul] : ((univ.filter fun j : Fin n ↦ r.1 ≤ j.1).card : ℝ) *
        p r = ∑ _j : Fin n with r.1 ≤ _j.1, p r).trans_le
        ((sum_le_sum fun j hj ↦ hd0.monotone (Fin.le_def.mpr (mem_filter.mp hj).2)).trans
          ((sum_le_univ_sum_of_nonneg hd0.isProbVec.nonneg).trans_eq hd0.isProbVec.sum_eq_one))
    rw [le_div_iff₀ hn_pos]; nlinarith [hd0.isProbVec.nonneg r]
  have hhead_quad : ∑ r : Fin n with r.1 < n - k₁, overloadPotBin γ x r * (S * γ ^ 2 * p r) ≤
      overloadPot γ x * (γ * ε / (2 * (n : ℝ))) :=
    (sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
      ((mul_le_mul hSγ2_le (hp_head r (mem_filter.mp hr).2) (hd0.isProbVec.nonneg r)
        (by have := hε.1; positivity)).trans_eq
        (show γ * ε / 6 * (3 / (n : ℝ)) = γ * ε / (2 * (n : ℝ)) by ring))
      (overloadPotBin_pos γ x r).le).trans
      ((sum_le_univ_sum_of_nonneg fun r ↦ mul_nonneg (overloadPotBin_pos γ x r).le
        (by have := hε.1; positivity : 0 ≤ γ * ε / (2 * (n : ℝ)))).trans_eq
        (by rw [overloadPot_def, sum_mul]))
  have htail_quad := ptw_tail_quad_le hn2 hε hS_pos hγ_pos hγ_le1 hSγ2_le hd0.isProbVec x
  have hinv_n2 : ∀ r : Fin n, S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r) ≤ γ * ε / (12 * (n : ℝ)) :=
    fun r ↦ (mul_le_of_le_one_right (by positivity) (by linarith [hd0.isProbVec.nonneg r])).trans <|
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity)
        (by nlinarith [hn2_r] : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2)) hS_pos.le).trans
      (by linarith [div_le_div_of_nonneg_right hSγ2_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
        show S * (γ ^ 2 / (2 * (n : ℝ))) = S * γ ^ 2 / (2 * (n : ℝ)) by ring,
        show γ * ε / 6 / (2 * (n : ℝ)) = γ * ε / (12 * (n : ℝ)) by ring])
  have hrem_over : ∑ r, overloadPotBin γ x r * (S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r)) ≤
      overloadPot γ x * (γ * ε / (12 * (n : ℝ))) :=
    (overloadPot_def γ x ▸ sum_mul (s := univ) (f := overloadPotBin γ x)
      (a := γ * ε / (12 * (n : ℝ)))).symm ▸ sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hinv_n2 r) (overloadPotBin_pos γ x r).le
  have hrem_under : ∑ r, underloadPotBin γ x r * (S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r)) ≤
      underloadPot γ x * (γ * ε / (12 * (n : ℝ))) :=
    (underloadPot_def γ x ▸ sum_mul (s := univ) (f := underloadPotBin γ x)
      (a := γ * ε / (12 * (n : ℝ)))).symm ▸ sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hinv_n2 r) (underloadPotBin_pos γ x r).le
  have hover_split : ∑ r, overloadPotBin γ x r * (S * γ ^ 2 * p r) =
      (∑ r : Fin n with r.1 < n - k₁, overloadPotBin γ x r * (S * γ ^ 2 * p r)) +
        ∑ r : Fin n with n - k₁ ≤ r.1, overloadPotBin γ x r * (S * γ ^ 2 * p r) := by
    rw [← sum_union (disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
    exact sum_congr (by
      ext r; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; omega) fun _ _ ↦ rfl
  have halg : (∑ r, overloadPotBin γ x r *
        ((p r - 1 / (n : ℝ)) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r))) +
      (∑ r, underloadPotBin γ x r *
        ((1 / (n : ℝ) - p r) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r))) =
      (1 - S * γ) * linearCoshDrift γ p x + (S * γ) * linearOverloadDrift γ p x +
        (∑ r, overloadPotBin γ x r * (S * γ ^ 2 * p r)) + underloadPot γ x * (S * γ ^ 2 / (n : ℝ)) +
        (∑ r, overloadPotBin γ x r * (S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r))) +
        (∑ r, underloadPotBin γ x r * (S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r))) := by
    rw [linearCoshDrift_def, linearOverloadDrift_def, linearUnderloadDrift_def, underloadPot_def,
      mul_add, mul_sum, mul_sum, mul_sum, sum_mul]
    simp only [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have h16 : (1 - S * γ) * linearCoshDrift γ p x ≤
      -coshPot γ x * (23 / 24 * (γ * ε / (n : ℝ))) + 16 * γ * ε := by
    have hm := mul_le_mul_of_nonneg_left hlin_cosh (by linarith [hε.2] : 0 ≤ 1 - S * γ)
    have hdrop : coshPot γ x * (23 / 24 * (γ * ε / (n : ℝ))) ≤
        (1 - S * γ) * (coshPot γ x * (γ * ε / (n : ℝ))) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show (23 / 24 : ℝ) ≤ 1 - S * γ by linarith [hε.2])
        (by have := hε.1; positivity : 0 ≤ γ * ε / (n : ℝ))) (coshPot_nonneg γ x)).trans_eq
        (by ring)
    have hadd := mul_le_of_le_one_left (by have := hε.1; positivity : 0 ≤ 16 * γ * ε)
      (by nlinarith [hS_pos, hγ_pos] : 1 - S * γ ≤ 1)
    linarith
  rw [halg, hover_split, ptwDriftConst_def]
  have hΨ_quad := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hSγ2_le
    hn_pos.le).trans_eq (by ring : γ * ε / 6 / (n : ℝ) = γ * ε / (6 * (n : ℝ))))
    (underloadPot_nonneg γ x)
  have hring : -coshPot γ x * (23 / 24 * (γ * ε / (n : ℝ))) +
      overloadPot γ x * (γ * ε / (2 * (n : ℝ))) + coshPot γ x * (γ * ε / (12 * (n : ℝ))) +
      underloadPot γ x * (γ * ε / (6 * (n : ℝ))) + overloadPot γ x * (γ * ε / (12 * (n : ℝ))) +
      underloadPot γ x * (γ * ε / (12 * (n : ℝ))) = -coshPot γ x * (γ * ε / (4 * (n : ℝ))) -
        (1 / 24) * (overloadPot γ x * (γ * ε / (n : ℝ))) -
        (3 / 8) * (underloadPot γ x * (γ * ε / (n : ℝ))) := by rw [coshPot_def]; ring
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ S * γ) hcheb_over,
    mul_nonneg (overloadPot_nonneg γ x) (by have := hε.1; positivity : 0 ≤ γ * ε / (n : ℝ)),
    mul_nonneg (underloadPot_nonneg γ x) (by have := hε.1; positivity : 0 ≤ γ * ε / (n : ℝ)),
    hγ_pos, hγ_le1, hε.1, hε.2]

private lemma condExp_iid_raw_step {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {t : ℕ}
    {X : (ℕ → E) → Fin n → ℝ} (hX_meas : Measurable[iidFiltration E t] X)
    (hX_int : Integrable (fun ω ↦ coshPot γ (X ω)) (iidMeasure ν))
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B))
    {W : E → ℝ} (hW_meas : Measurable W) (hW_law : HasLaw W μ ν)
    (hind : ∀ x, IndepFun (B x) W ν) {p : (Fin n → ℝ) → Fin n → ℝ}
    (hp : ∀ x, IsProbVec (p x)) (hp_law : ∀ x r, ν.real {e | binRank x (B x e) = r} = p x r) :
    let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦
      Function.update (X ω) (B (X ω) (ω t)) (X ω (B (X ω) (ω t)) + W (ω t))
    Integrable (fun ω ↦ coshPot γ (X' ω)) (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ coshPot γ (X' ω) - coshPot γ (X ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦
          (∑ r, overloadPotBin γ (X ω) r * ((p (X ω) r - 1 / (n : ℝ)) * γ +
            S * γ ^ 2 * p (X ω) r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p (X ω) r))) +
          (∑ r, underloadPotBin γ (X ω) r * ((1 / (n : ℝ) - p (X ω) r) * γ +
            S * γ ^ 2 * p (X ω) r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p (X ω) r))) := by
  intro X'; have hc2 : ∀ x, IsCondC2 (n : ℝ) (p x) := fun x ↦ isCondC2_iff.mpr
    ⟨Nat.one_le_cast.mpr (hp x).pos_len, fun i ↦
      ((hp x).le_one i).trans_eq (div_self (Nat.cast_ne_zero.mpr (hp x).pos_len.ne')).symm⟩
  have hΦ_x : Integrable (fun ω ↦ overloadPot γ (X ω)) (iidMeasure ν) :=
    hX_int.mono' (((continuous_overloadPot γ).measurable.comp
      (hX_meas.mono ((iidFiltration E).le t) le_rfl)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (overloadPot_nonneg _ _), coshPot_def]
        exact le_add_of_nonneg_right (underloadPot_nonneg γ (X ω)))
  have hΨ_x : Integrable (fun ω ↦ underloadPot γ (X ω)) (iidMeasure ν) :=
    hX_int.mono' (((continuous_underloadPot γ).measurable.comp
      (hX_meas.mono ((iidFiltration E).le t) le_rfl)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (underloadPot_nonneg _ _), coshPot_def]
        exact le_add_of_nonneg_left (overloadPot_nonneg γ (X ω)))
  have hX'_int : Integrable (fun ω ↦ coshPot γ (X' ω)) (iidMeasure ν) :=
    ((condExp_overloadPot_iidFiltration_update_sub_le ν hμ hγ hX_meas hΦ_x hB hW_meas hW_law hind
      hp hc2 hp_law).1.add (condExp_underloadPot_iidFiltration_update_sub_le ν hμ hγ hX_meas hΨ_x hB
        hW_meas hW_law hind hp hc2 hp_law).1).congr
      (Eventually.of_forall fun ω ↦ (coshPot_def γ (X' ω)).symm)
  refine ⟨hX'_int, ?_⟩
  let φ : ((Fin n → ℝ) × E) → ℝ := fun q ↦
    coshPot γ (Function.update q.1 (B q.1 q.2) (q.1 (B q.1 q.2) + W q.2)) - coshPot γ q.1
  have hφ : Measurable φ := ((continuous_coshPot γ).measurable.comp
    (measurable_update_step hB hW_meas)).sub ((continuous_coshPot γ).measurable.comp measurable_fst)
  filter_upwards [condExp_iidFiltration_eval_ae_eq ν hX_meas hφ.stronglyMeasurable
    (hX'_int.sub hX_int)] with ω hω
  rw [hω]; have hBω : Measurable (B (X ω)) := hB.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hΦ_int, hΦ_le⟩ :=
    integral_overloadPot_update_sub_le_raw hμ hγ (X ω) hBω hW_law (hind (X ω)) (hp_law (X ω))
  obtain ⟨hΨ_int, hΨ_le⟩ :=
    integral_underloadPot_update_sub_le_raw hμ hγ (X ω) hBω hW_law (hind (X ω)) (hp_law (X ω))
  let uΦ : E → ℝ := fun e ↦
    overloadPot γ (Function.update (X ω) (B (X ω) e) (X ω (B (X ω) e) + W e)) - overloadPot γ (X ω)
  let uΨ : E → ℝ := fun e ↦
    underloadPot γ (Function.update (X ω) (B (X ω) e) (X ω (B (X ω) e) + W e)) -
      underloadPot γ (X ω)
  have hsum_eq : ∫ e, φ (X ω, e) ∂ν = (∫ e, uΦ e ∂ν) + ∫ e, uΨ e ∂ν := by
    rw [← integral_add (f := uΦ) (g := uΨ) (hΦ_int.sub (integrable_const _))
      (hΨ_int.sub (integrable_const _))]
    exact integral_congr_ae (Eventually.of_forall fun e ↦ by
      dsimp only [φ, uΦ, uΨ]; rw [coshPot_def, coshPot_def]; ring)
  rw [hsum_eq]; exact add_le_add hΦ_le hΨ_le

/-- Monotone two-sided hyperbolic cosine potential drift theorem without Condition $\mathcal{C}_2$
for `IsFiniteMgfWeight S μ` and any $\gamma \in (0, \varepsilon / (6 S)]$. -/
theorem coshPot_drift_and_integral_le_ptw {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {ε S γ : ℝ} {μ : Measure ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4))
    (hμ : IsFiniteMgfWeight S μ) (hγ : γ ∈ Set.Ioc 0 (ε / (6 * S)))
    {B : ℕ → (Fin n → ℝ) → E → Fin n} (hB : ∀ t, Measurable (Function.uncurry (B t))) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ t x, IndepFun (B t x) W ν)
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hd0 : ∀ t x, IsCondD0 (p t x))
    (hlo : ∀ t x (i : Fin n), (i.1 + 1 : ℝ) ≤ (n : ℝ) / 3 → p t x i ≤ (1 - 4 * ε) / (n : ℝ))
    (hhi : ∀ t x (i : Fin n), 2 * (n : ℝ) / 3 ≤ (i.1 + 1 : ℝ) → (1 + 4 * ε) / (n : ℝ) ≤ p t x i)
    (hp_law : ∀ t x r, ν.real {e | binRank x (B t x e) = r} = p t x r) :
    let X := iidTraj (0 : Fin n → ℝ) fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)
    (∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν)) ∧
      (∀ t, (iidMeasure ν)[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ -coshPot γ (X t ω) * (γ * ε / (4 * (n : ℝ))) + ptwDriftConst) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂(iidMeasure ν) ≤ (4 * ptwDriftConst / (γ * ε)) * (n : ℝ) := by
  intro X; have hS_pos : 0 < S := hμ.pos; have hγ_pos : 0 < γ := hγ.1
  have hγ_S : γ ∈ Set.Ioc 0 (1 / S) :=
    ⟨hγ_pos, hγ.2.trans (by rw [div_le_div_iff₀ (by positivity) hS_pos]; nlinarith [hε.2])⟩
  have hX_meas : ∀ t, Measurable[iidFiltration E t] (X t) :=
    fun t ↦ measurable_iidTraj_prefix 0 (fun k ↦ measurable_update_step (hB k) hW_meas) t
  have hstep : ∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν) →
      let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦ Function.update (X t ω) (B t (X t ω) (ω t))
        (X t ω (B t (X t ω) (ω t)) + W (ω t))
      Integrable (fun ω ↦ coshPot γ (X' ω)) (iidMeasure ν) ∧
        (iidMeasure ν)[fun ω ↦ coshPot γ (X' ω) - coshPot γ (X t ω) | iidFiltration E t] ≤ᵐ[
          iidMeasure ν] fun ω ↦ -coshPot γ (X t ω) * (γ * ε / (4 * (n : ℝ))) + ptwDriftConst :=
    fun t ht ↦
      let hraw := condExp_iid_raw_step ν hμ hγ_S (hX_meas t) ht (hB t) hW_meas hW_law
        (hind t) (fun x ↦ (hd0 t x).isProbVec) (hp_law t)
      ⟨hraw.1, hraw.2.mono fun ω hω ↦ hω.trans
        (ptw_raw_drift_le hε hμ.one_le hγ (hd0 t (X t ω)) (hlo t (X t ω)) (hhi t (X t ω)) (X t ω))⟩
  have hX_int : ∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν) := fun t ↦ by
    induction t with
    | zero => simp only [X, iidTraj_zero_def]; exact integrable_const _
    | succ t ih => dsimp only [X]; rw [iidTraj_succ_def]; exact (hstep t ih).1
  have hdrift : ∀ t, (iidMeasure ν)[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) |
      iidFiltration E t] ≤ᵐ[iidMeasure ν]
      fun ω ↦ -coshPot γ (X t ω) * (γ * ε / (4 * (n : ℝ))) + ptwDriftConst := fun t ↦ by
    rw [show X (t + 1) = fun ω ↦ Function.update (X t ω) (B t (X t ω) (ω t))
      (X t ω (B t (X t ω) (ω t)) + W (ω t)) from iidTraj_succ_def 0 _ t]
    exact (hstep t (hX_int t)).2
  refine ⟨hX_int, hdrift, fun t ↦ ?_⟩
  have hn2 : 2 ≤ n := (prefixMajorizes_threeLevelProbVec hε (hd0 0 0) (hlo 0 0) (hhi 0 0)).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_le1 : γ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * S)).mp hγ.2; nlinarith [hμ.one_le, hε.2]
  have hγε_lt : γ * ε < 1 / 4 := by nlinarith [hγ_pos, hγ_le1, hε.1, hε.2]
  let α : ℝ := γ * ε / (4 * (n : ℝ)); have hα_pos : 0 < α := by have := hε.1; positivity
  have hα_lt1 : α < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < 4 * (n : ℝ))).mpr
      (by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])
  have hdiv_eq : ptwDriftConst / (1 - (1 - α)) = (4 * ptwDriftConst / (γ * ε)) * (n : ℝ) := by
    dsimp only [α]; field_simp [hn_pos.ne', hγ_pos.ne', hε.1.ne']; ring
  rw [← hdiv_eq]
  refine integral_le_div_one_sub_of_condExp_le_of_integral_le hX_int (iidFiltration E)
    ⟨by linarith, by linarith⟩ ptwDriftConst_pos (fun k ↦ ?_) ?_ t
  · let gnext : (ℕ → E) → ℝ := fun ω ↦ coshPot γ (X (k + 1) ω)
    let gcur : (ℕ → E) → ℝ := fun ω ↦ coshPot γ (X k ω)
    have hself := condExp_of_stronglyMeasurable ((iidFiltration E).le k)
      (((continuous_coshPot γ).measurable.comp (hX_meas k)).stronglyMeasurable :
        StronglyMeasurable[iidFiltration E k] gcur) (hX_int k)
    have hselfω : ∀ ω, (iidMeasure ν)[gcur | iidFiltration E k] ω = gcur ω := congrFun hself
    filter_upwards [condExp_sub (f := gnext) (g := gcur) (m := iidFiltration E k)
      (hX_int (k + 1)) (hX_int k), hdrift k] with ω hs hd
    change (iidMeasure ν)[gnext - gcur | iidFiltration E k] ω ≤ _ at hd
    rw [hs, Pi.sub_apply, hselfω ω] at hd; dsimp only [gnext, gcur, α] at hd ⊢; linarith
  · rw [hdiv_eq]; simp only [X, iidTraj_zero, coshPot_zero, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos hγ_pos hε.1)).mpr
      (by rw [ptwDriftConst_def]; linarith)) hn_pos.le

/-- Specialization of the monotone two-sided drift theorem to `IsFiniteMgfZeta ζ M μ` at
$\gamma = \min(\varepsilon / (6 S), \zeta / 2)$ where $S = \mathrm{finiteMgfParam}(\zeta, M)$. -/
theorem coshPot_drift_and_integral_le_ptw_zeta {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {ε ζ M : ℝ} {μ : Measure ℝ}
    (hε : ε ∈ Set.Ioo 0 (1 / 4)) (hμ : IsFiniteMgfZeta ζ M μ)
    {B : ℕ → (Fin n → ℝ) → E → Fin n} (hB : ∀ t, Measurable (Function.uncurry (B t))) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ t x, IndepFun (B t x) W ν)
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hd0 : ∀ t x, IsCondD0 (p t x))
    (hlo : ∀ t x (i : Fin n), (i.1 + 1 : ℝ) ≤ (n : ℝ) / 3 → p t x i ≤ (1 - 4 * ε) / (n : ℝ))
    (hhi : ∀ t x (i : Fin n), 2 * (n : ℝ) / 3 ≤ (i.1 + 1 : ℝ) → (1 + 4 * ε) / (n : ℝ) ≤ p t x i)
    (hp_law : ∀ t x r, ν.real {e | binRank x (B t x e) = r} = p t x r) :
    let γ : ℝ := min (ε / (6 * finiteMgfParam ζ M)) (ζ / 2)
    let X := iidTraj (0 : Fin n → ℝ) fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)
    (∀ t, Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure ν)) ∧
      (∀ t, (iidMeasure ν)[fun ω ↦ coshPot γ (X (t + 1) ω) - coshPot γ (X t ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ -coshPot γ (X t ω) * (γ * ε / (4 * (n : ℝ))) + ptwDriftConst) ∧
      ∀ t, ∫ ω, coshPot γ (X t ω) ∂(iidMeasure ν) ≤ (4 * ptwDriftConst / (γ * ε)) * (n : ℝ) :=
  let hwt := hμ.isFiniteMgfWeight_finiteMgfParam
  coshPot_drift_and_integral_le_ptw ν hε hwt ⟨lt_min (div_pos hε.1 (by have := hwt.pos; positivity))
    (half_pos hμ.zeta_pos), min_le_left _ _⟩ hB hW_meas hW_law hind hd0 hlo hhi hp_law

/-- Markov allocation-gap consequence of `coshPot_drift_and_integral_le_ptw`: with probability at
least $1 - 1 / n$, $\mathrm{Gap}(t) \le \frac{1}{\gamma} (\log \frac{4 c}{\gamma \varepsilon} +
2 \log n)$. -/
theorem measureReal_allocGap_ptw_le {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {ε S γ : ℝ} {μ : Measure ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4))
    (hμ : IsFiniteMgfWeight S μ) (hγ : γ ∈ Set.Ioc 0 (ε / (6 * S)))
    {B : ℕ → (Fin n → ℝ) → E → Fin n} (hB : ∀ t, Measurable (Function.uncurry (B t))) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ t x, IndepFun (B t x) W ν)
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hd0 : ∀ t x, IsCondD0 (p t x))
    (hlo : ∀ t x (i : Fin n), (i.1 + 1 : ℝ) ≤ (n : ℝ) / 3 → p t x i ≤ (1 - 4 * ε) / (n : ℝ))
    (hhi : ∀ t x (i : Fin n), 2 * (n : ℝ) / 3 ≤ (i.1 + 1 : ℝ) → (1 + 4 * ε) / (n : ℝ) ≤ p t x i)
    (hp_law : ∀ t x r, ν.real {e | binRank x (B t x e) = r} = p t x r) (t : ℕ) :
    let X := iidTraj (0 : Fin n → ℝ) fun t x e ↦ Function.update x (B t x e) (x (B t x e) + W e)
    1 - 1 / (n : ℝ) ≤ (iidMeasure ν).real {ω | allocGap (X t ω) ≤
      (1 / γ) * (Real.log (4 * ptwDriftConst / (γ * ε)) + 2 * Real.log (n : ℝ))} := by
  intro X
  obtain ⟨hX_int, _, hX_exp⟩ := coshPot_drift_and_integral_le_ptw ν hε hμ hγ hB hW_meas hW_law
    hind hd0 hlo hhi hp_law
  have hn2 : 2 ≤ n := (prefixMajorizes_threeLevelProbVec hε (hd0 0 0) (hlo 0 0) (hhi 0 0)).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < S := hμ.pos; have hγ_pos : 0 < γ := hγ.1
  have hγ_le1 : γ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * S)).mp hγ.2; nlinarith [hμ.one_le, hε.2]
  have hγε_lt : γ * ε < 1 / 4 := by nlinarith [hγ_pos, hγ_le1, hε.1, hε.2]
  let A : ℝ := 4 * ptwDriftConst / (γ * ε)
  have hA1 : 1 ≤ A := (one_le_div (mul_pos hγ_pos hε.1)).mpr (by rw [ptwDriftConst_def]; linarith)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hratio : A * (n : ℝ) / (A * (n : ℝ) ^ 2) = 1 / (n : ℝ) := by field_simp [hA_pos.ne',
    hn_pos.ne']
  have hlog : Real.log (A * (n : ℝ) ^ 2) / γ = (1 / γ) * (Real.log A + 2 * Real.log (n : ℝ)) := by
    rw [Real.log_mul hA_pos.ne' (pow_ne_zero 2 hn_pos.ne'), Real.log_pow]; push_cast; ring
  simpa only [A, hratio, hlog] using measureReal_allocGap_le_of_integral_coshPot_le hγ_pos
    (by nlinarith [(by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)), hA1] :
      1 ≤ A * (n : ℝ) ^ 2) (hX_int t) (hX_exp t)

end Papers.arxiv_2308_11083
