module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.HyperbolicDriftCore
public import Papers.arxiv_2302_04399.Potentials

import Mathlib.MeasureTheory.Measure.Trim

/-!
# Hyperbolic Cosine Potential Drift and Expectation Theorem (Theorem 3.3)

This module completes the formalization of Theorem 3.3
(`\label{thm:hyperbolic_cosine_expectation}`, cf. Los and Sauerwald 2022, Theorem 3.1, lines
457–477) of Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two
Choices* (`arXiv:2302.04399`), building on the potential definitions in `Potentials` and the
deterministic drift core in `HyperbolicDriftCore` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.04399».sum_condExp_sub_phiBin_ae_eq`,
  `Papers.«arxiv-2302.04399».sum_condExp_sub_psiBin_ae_eq`: bridge identities rewriting the sum
  of conditional per-bin potential changes as `E[Φ^{t+1} | ℱ^t] - Φ^t` and
  `E[Ψ^{t+1} | ℱ^t] - Ψ^t` almost everywhere (connecting Lemma 3.4 to Theorem 3.3).
* `Papers.«arxiv-2302.04399».hyperbolic_cosine_condExp_drift`,
  `Papers.«arxiv-2302.04399».hyperbolic_cosine_expectation`,
  `Papers.«arxiv-2302.04399».hyperbolic_cosine_expectation_of_condExp_potential`,
  `Papers.«arxiv-2302.04399».thm_hyperbolic_cosine_expectation`: Theorem 3.3
  (`\label{thm:hyperbolic_cosine_expectation}`), establishing both the conditional expectation
  drift bound and the uniform expectation bound `∫ ω, Γ^t(ω) ∂P ≤ (8 c / δ) n` for all `R > 0`.
* `Papers.«arxiv-2302.04399».hyperbolic_cosine_expectation_upto`,
  `Papers.«arxiv-2302.04399».hyperbolic_cosine_one_step_unbounded_R_counterexample`:
  finite-horizon expectation bound under `R * γ * ε * δ / (8 * n) ≤ 1` and a concrete `Two-Choice`
  counterexample showing that on a finite one-round horizon (`t = 0` only), an upper bound on
  `R * γ * ε * δ / (8 * n)` cannot be omitted.

## Source correspondence

* `main.tex`, Theorem 3.3
  (`\label{thm:hyperbolic_cosine_expectation}`, lines 457–477):
  `hyperbolic_cosine_condExp_drift`, `hyperbolic_cosine_expectation`,
  `thm_hyperbolic_cosine_expectation`.
* `main.tex`, Lemma 3.4 (`\label{lem:herd_batching_pot_changes}`,
  lines 484–488): `sum_condExp_sub_phiBin_ae_eq`, `sum_condExp_sub_psiBin_ae_eq`,
  `hyperbolic_cosine_expectation_of_condExp_potential`.
-/

public noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2302_04399

/-! ### Theorem 3.3: Conditional Drift and Uniform Expectation Bound -/

private lemma condExp_gammaPotential_diff_le_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {ℱ : ℕ → MeasurableSpace Ω} (hℱ : ∀ t, ℱ t ≤ mΩ)
    {n : ℕ} (hn : 1 ≤ n) {δ ε K γ R : ℝ}
    (hK : 0 < K) (hγ0 : 0 < γ) (hγK : γ ≤ ε * δ / (8 * K)) (hR : 0 < R)
    {y p : ℕ → Ω → Fin n → ℝ}
    (hy_meas : ∀ t, Measurable[ℱ t] (y t))
    (hy_norm : ∀ t ω, IsSortedNormalized (y t ω))
    (hp_prob : ∀ t ω, IsProbVec (p t ω))
    (hC1 : ∀ t ω, SatisfiesC1 (p t ω) δ ε)
    (hInt : ∀ t, Integrable (fun ω ↦ gammaPotential γ (y t ω)) P)
    {t : ℕ}
    (hPhi : (∑ i : Fin n,
        P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
      fun ω ↦ ∑ i : Fin n,
        phiBin γ (y t ω) i *
          ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hPsi : (∑ i : Fin n,
        P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
      fun ω ↦ ∑ i : Fin n,
        psiBin γ (y t ω) i *
          ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    P[fun ω ↦ gammaPotential γ (y (t + 1) ω) - gammaPotential γ (y t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ -gammaPotential γ (y t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) +
        R * (8 / (1 - δ)) * γ * ε := by
  have hy_t : Measurable (y t) := (hy_meas t).mono (hℱ t) le_rfl
  have hy_t1 : Measurable (y (t + 1)) := (hy_meas (t + 1)).mono (hℱ (t + 1)) le_rfl
  have hint_ΔΦ : ∀ i : Fin n,
      Integrable (fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i) P := fun i ↦
    (integrable_phiBin_of_integrable_gammaPotential hy_t1 (hInt (t + 1)) i).sub
      (integrable_phiBin_of_integrable_gammaPotential hy_t (hInt t) i)
  have hint_ΔΨ : ∀ i : Fin n,
      Integrable (fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i) P := fun i ↦
    (integrable_psiBin_of_integrable_gammaPotential hy_t1 (hInt (t + 1)) i).sub
      (integrable_psiBin_of_integrable_gammaPotential hy_t (hInt t) i)
  have hsum_Φ := condExp_finsetSum (μ := P) (s := (Finset.univ : Finset (Fin n)))
    (f := fun i ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i)
    (fun i _ ↦ hint_ΔΦ i) (ℱ t)
  have hsum_Ψ := condExp_finsetSum (μ := P) (s := (Finset.univ : Finset (Fin n)))
    (f := fun i ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i)
    (fun i _ ↦ hint_ΔΨ i) (ℱ t)
  have hsum_Φ' :
      P[fun ω ↦ ∑ i : Fin n, (phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i) | ℱ t] =ᵐ[P]
        ∑ i : Fin n, P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t] := by
    have heq : (fun ω ↦ ∑ i : Fin n, (phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i)) =
        ∑ i : Fin n, fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i := by
      funext ω; simp [Finset.sum_apply]
    simpa only [heq] using hsum_Φ
  have hsum_Ψ' :
      P[fun ω ↦ ∑ i : Fin n, (psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i) | ℱ t] =ᵐ[P]
        ∑ i : Fin n, P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t] := by
    have heq : (fun ω ↦ ∑ i : Fin n, (psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i)) =
        ∑ i : Fin n, fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i := by
      funext ω; simp [Finset.sum_apply]
    simpa only [heq] using hsum_Ψ
  have hadd := condExp_add
    (integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hint_ΔΦ i)
    (integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hint_ΔΨ i) (ℱ t)
  have hfun_eq :
      (fun ω ↦ gammaPotential γ (y (t + 1) ω) - gammaPotential γ (y t ω)) =
        (fun ω ↦ ∑ i : Fin n, (phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i)) +
          (fun ω ↦ ∑ i : Fin n, (psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i)) := by
    funext ω
    simp only [Pi.add_apply, sum_sub_distrib, gammaPotential_eq_add,
      phiPotential_eq_sum_phiBin, psiPotential_eq_sum_psiBin]
    ring
  rw [hfun_eq]
  filter_upwards [hadd, hsum_Φ', hsum_Ψ', hPhi, hPsi] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 h3 h4 h5
  have hdet := hyperbolic_cosine_half_deterministic_drift hn (hy_norm t ω) (hp_prob t ω)
    (hC1 t ω) hγ0 hK hγK hR
  linarith only [h1, h2, h3, h4, h5, hdet]

/-- Bridge identity rewriting `∑_{i=1}^n E[ΔΦ_i^{t+1} | ℱ^t]` as
`E[Φ^{t+1} | ℱ^t] - Φ^t` almost everywhere (connecting Lemma 3.4 to Theorem 3.3). -/
theorem sum_condExp_sub_phiBin_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {n : ℕ} (γ : ℝ) {y₀ y₁ : Ω → Fin n → ℝ}
    (hy₀_meas : Measurable[m] y₀) (hy₁_meas : Measurable[mΩ] y₁)
    (hInt₀ : Integrable (fun ω ↦ gammaPotential γ (y₀ ω)) P)
    (hInt₁ : Integrable (fun ω ↦ gammaPotential γ (y₁ ω)) P) :
    (∑ i : Fin n, P[fun ω ↦ phiBin γ (y₁ ω) i - phiBin γ (y₀ ω) i | m]) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ phiPotential γ (y₁ ω') | m] ω - phiPotential γ (y₀ ω) := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hy₀ : Measurable[mΩ] y₀ := hy₀_meas.mono hm le_rfl
  have hint_Δ : ∀ i : Fin n, Integrable (fun ω ↦ phiBin γ (y₁ ω) i - phiBin γ (y₀ ω) i) P :=
    fun i ↦
      ((@integrable_phiBin_of_integrable_gammaPotential Ω mΩ P n γ y₁ hy₁_meas hInt₁ i).sub
        (@integrable_phiBin_of_integrable_gammaPotential Ω mΩ P n γ y₀ hy₀ hInt₀ i))
  have hsum := (condExp_finsetSum (μ := P) (s := (Finset.univ : Finset (Fin n)))
    (f := fun i ω ↦ phiBin γ (y₁ ω) i - phiBin γ (y₀ ω) i)
    (fun i _ ↦ hint_Δ i) m).symm
  have hfun : (∑ i : Fin n, fun ω ↦ phiBin γ (y₁ ω) i - phiBin γ (y₀ ω) i) =
      (fun ω ↦ phiPotential γ (y₁ ω)) - fun ω ↦ phiPotential γ (y₀ ω) := by
    funext ω
    simp [Finset.sum_apply, sum_sub_distrib]
  rw [hfun] at hsum
  have hsub := condExp_sub
    (@integrable_phiPotential_of_integrable_gammaPotential Ω mΩ P n γ y₁ hy₁_meas hInt₁)
    (@integrable_phiPotential_of_integrable_gammaPotential Ω mΩ P n γ y₀ hy₀ hInt₀) m
  have hmeas_Φ₀ : StronglyMeasurable[m] (fun ω ↦ phiPotential γ (y₀ ω)) :=
    ((measurable_phiPotential γ).comp hy₀_meas).stronglyMeasurable
  have hself := condExp_of_stronglyMeasurable hm hmeas_Φ₀
    (@integrable_phiPotential_of_integrable_gammaPotential Ω mΩ P n γ y₀ hy₀ hInt₀)
  filter_upwards [hsum, hsub] with ω h1 h2
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2, hself]

/-- Bridge identity rewriting `∑_{i=1}^n E[ΔΨ_i^{t+1} | ℱ^t]` as
`E[Ψ^{t+1} | ℱ^t] - Ψ^t` almost everywhere (connecting Lemma 3.4 to Theorem 3.3). -/
theorem sum_condExp_sub_psiBin_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {n : ℕ} (γ : ℝ) {y₀ y₁ : Ω → Fin n → ℝ}
    (hy₀_meas : Measurable[m] y₀) (hy₁_meas : Measurable[mΩ] y₁)
    (hInt₀ : Integrable (fun ω ↦ gammaPotential γ (y₀ ω)) P)
    (hInt₁ : Integrable (fun ω ↦ gammaPotential γ (y₁ ω)) P) :
    (∑ i : Fin n, P[fun ω ↦ psiBin γ (y₁ ω) i - psiBin γ (y₀ ω) i | m]) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ psiPotential γ (y₁ ω') | m] ω - psiPotential γ (y₀ ω) := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hy₀ : Measurable[mΩ] y₀ := hy₀_meas.mono hm le_rfl
  have hint_Δ : ∀ i : Fin n, Integrable (fun ω ↦ psiBin γ (y₁ ω) i - psiBin γ (y₀ ω) i) P :=
    fun i ↦
      ((@integrable_psiBin_of_integrable_gammaPotential Ω mΩ P n γ y₁ hy₁_meas hInt₁ i).sub
        (@integrable_psiBin_of_integrable_gammaPotential Ω mΩ P n γ y₀ hy₀ hInt₀ i))
  have hsum := (condExp_finsetSum (μ := P) (s := (Finset.univ : Finset (Fin n)))
    (f := fun i ω ↦ psiBin γ (y₁ ω) i - psiBin γ (y₀ ω) i)
    (fun i _ ↦ hint_Δ i) m).symm
  have hfun : (∑ i : Fin n, fun ω ↦ psiBin γ (y₁ ω) i - psiBin γ (y₀ ω) i) =
      (fun ω ↦ psiPotential γ (y₁ ω)) - fun ω ↦ psiPotential γ (y₀ ω) := by
    funext ω
    simp [Finset.sum_apply, sum_sub_distrib]
  rw [hfun] at hsum
  have hsub := condExp_sub
    (@integrable_psiPotential_of_integrable_gammaPotential Ω mΩ P n γ y₁ hy₁_meas hInt₁)
    (@integrable_psiPotential_of_integrable_gammaPotential Ω mΩ P n γ y₀ hy₀ hInt₀) m
  have hmeas_Ψ₀ : StronglyMeasurable[m] (fun ω ↦ psiPotential γ (y₀ ω)) :=
    ((measurable_psiPotential γ).comp hy₀_meas).stronglyMeasurable
  have hself := condExp_of_stronglyMeasurable hm hmeas_Ψ₀
    (@integrable_psiPotential_of_integrable_gammaPotential Ω mΩ P n γ y₀ hy₀ hInt₀)
  filter_upwards [hsum, hsub] with ω h1 h2
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2, hself]

/-- **Theorem 3.3, conditional drift inequality (`\label{thm:hyperbolic_cosine_expectation}`,
lines 458–469, cf. Los and Sauerwald 2022, Theorem 3.1)**:
under Condition `C₁` and the per-bin conditional drift bounds on `Φ` and `Ψ`, the hyperbolic
cosine potential `Γ` satisfies both
`E[ΔΓ^{t+1} | ℱ^t] ≤ -Γ^t * R * (γ * ε * δ / (8 * n)) + R * c(δ) * γ * ε`
and the rearranged one-step form
`E[Γ^{t+1} | ℱ^t] ≤ Γ^t * (1 - R * (γ * ε * δ / (8 * n))) + R * c(δ) * γ * ε`
almost everywhere, for every round `t : ℕ` and every `R > 0`. -/
theorem hyperbolic_cosine_condExp_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ mΩ)
    {n : ℕ} (hn : 1 ≤ n) {δ ε K γ R : ℝ}
    (hK : 0 < K) (hγ0 : 0 < γ) (hγ_hi : γ ≤ min 1 (ε * δ / (8 * K))) (hR : 0 < R)
    {y p : ℕ → Ω → Fin n → ℝ}
    (hy_meas : ∀ t, Measurable[ℱ t] (y t))
    (hy_norm : ∀ t ω, IsSortedNormalized (y t ω))
    (hp_prob : ∀ t ω, IsProbVec (p t ω))
    (hC1 : ∀ t ω, SatisfiesC1 (p t ω) δ ε)
    (hInt : ∀ t, Integrable (fun ω ↦ gammaPotential γ (y t ω)) P)
    (hPhi_drift : ∀ t,
      (∑ i : Fin n, P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          phiBin γ (y t ω) i *
            ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hPsi_drift : ∀ t,
      (∑ i : Fin n, P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          psiBin γ (y t ω) i *
            ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (t : ℕ) :
    (P[fun ω ↦ gammaPotential γ (y (t + 1) ω) - gammaPotential γ (y t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ -gammaPotential γ (y t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) +
        R * hyperbolic_cosine_drift_const δ * γ * ε) ∧
    (P[fun ω ↦ gammaPotential γ (y (t + 1) ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ gammaPotential γ (y t ω) * (1 - R * (γ * ε * δ / (8 * (n : ℝ)))) +
        R * hyperbolic_cosine_drift_const δ * γ * ε) := by
  have hγK : γ ≤ ε * δ / (8 * K) := (le_min_iff.mp hγ_hi).2
  have hhalf := condExp_gammaPotential_diff_le_half P hℱ hn hK hγ0 hγK hR hy_meas hy_norm
    hp_prob hC1 hInt (hPhi_drift t) (hPsi_drift t)
  have hdiff :
      P[fun ω ↦ gammaPotential γ (y (t + 1) ω) - gammaPotential γ (y t ω) | ℱ t] ≤ᵐ[P]
        fun ω ↦ -gammaPotential γ (y t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) +
          R * hyperbolic_cosine_drift_const δ * γ * ε := by
    filter_upwards [hhalf] with ω hω
    rcases (satisfiesC1_iff (p t ω) δ ε).mp (hC1 t ω) with ⟨_hδ0, hδ1, hε0, _hε1, _, _⟩
    rw [hyperbolic_cosine_drift_const_apply]
    have h8 : 0 < 8 / (1 - δ) := div_pos (by norm_num) (sub_pos.mpr hδ1)
    have h16_eq : 16 / (1 - δ) = 2 * (8 / (1 - δ)) := by ring
    have hRγε : 0 ≤ R * γ * ε := by positivity
    nlinarith
  refine ⟨hdiff, ?_⟩
  have : IsFiniteMeasure (P.trim (hℱ t)) := isFiniteMeasure_trim (hℱ t)
  have hsub := condExp_sub (hInt (t + 1)) (hInt t) (ℱ t)
  have hmeas_Γ : StronglyMeasurable[ℱ t] (fun ω ↦ gammaPotential γ (y t ω)) :=
    ((measurable_gammaPotential γ).comp (hy_meas t)).stronglyMeasurable
  have hself := condExp_of_stronglyMeasurable (hℱ t) hmeas_Γ (hInt t)
  filter_upwards [hdiff, hsub] with ω h1 h2
  change P[fun ω' ↦ gammaPotential γ (y (t + 1) ω') - gammaPotential γ (y t ω') | ℱ t] ω ≤ _ at h1
  change P[fun ω' ↦ gammaPotential γ (y (t + 1) ω') - gammaPotential γ (y t ω') | ℱ t] ω =
    P[fun ω' ↦ gammaPotential γ (y (t + 1) ω') | ℱ t] ω -
      P[fun ω' ↦ gammaPotential γ (y t ω') | ℱ t] ω at h2
  rw [hself] at h2
  linarith

/-- **Finite-horizon expectation bound for the hyperbolic cosine potential**:
when the conditional drift bounds hold for rounds `t < T` and the step-size condition
`R * γ * ε * δ / (8 * n) ≤ 1` holds, starting from `y 0 = 0` yields
`∫ ω, Γ^t(ω) ∂P ≤ (8 * c(δ) / δ) * n` for every `t ≤ T`. -/
theorem hyperbolic_cosine_expectation_upto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ mΩ)
    {n T : ℕ} (hn : 1 ≤ n) {δ ε K γ R : ℝ}
    (hK : 0 < K) (hγ0 : 0 < γ) (hγ_hi : γ ≤ min 1 (ε * δ / (8 * K)))
    (hR : 0 < R) (hR_step : R * γ * ε * δ / (8 * (n : ℝ)) ≤ 1)
    {y p : ℕ → Ω → Fin n → ℝ}
    (hy_meas : ∀ t, Measurable[ℱ t] (y t))
    (hy_norm : ∀ t ω, IsSortedNormalized (y t ω))
    (hy0 : ∀ ω, y 0 ω = 0)
    (hp_prob : ∀ t ω, IsProbVec (p t ω))
    (hC1 : ∀ t ω, SatisfiesC1 (p t ω) δ ε)
    (hInt : ∀ t, Integrable (fun ω ↦ gammaPotential γ (y t ω)) P)
    (hPhi_drift : ∀ t < T,
      (∑ i : Fin n, P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          phiBin γ (y t ω) i *
            ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hPsi_drift : ∀ t < T,
      (∑ i : Fin n, P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          psiBin γ (y t ω) i *
            ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    ∀ t ≤ T, (∫ ω, gammaPotential γ (y t ω) ∂P) ≤
      (8 * hyperbolic_cosine_drift_const δ / δ) * (n : ℝ) := by
  have ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  rcases (satisfiesC1_iff (p 0 ω₀) δ ε).mp (hC1 0 ω₀) with ⟨hδ0, hδ1, hε0, _hε1, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγK : γ ≤ ε * δ / (8 * K) := (le_min_iff.mp hγ_hi).2
  set c : ℝ := hyperbolic_cosine_drift_const δ
  have hc_pos : 0 < c := hyperbolic_cosine_drift_const_pos hδ1
  set M : ℝ := (8 * c / δ) * (n : ℝ)
  set α : ℝ := R * γ * ε * δ / (8 * (n : ℝ))
  have hα_pos : 0 < α := by positivity
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hR_step
  have hc_ge16 : 16 ≤ c := by
    dsimp only [c]
    rw [hyperbolic_cosine_drift_const_apply, le_div_iff₀ (sub_pos.mpr hδ1)]
    linarith
  have hM_ge_2n : 2 * (n : ℝ) ≤ M := by
    dsimp only [M]
    refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
    rw [le_div_iff₀ hδ0]
    linarith
  have hX0 : (∫ ω, gammaPotential γ (y 0 ω) ∂P) = 2 * (n : ℝ) := by
    have hconst : (fun ω ↦ gammaPotential γ (y 0 ω)) = fun _ ↦ 2 * (n : ℝ) := by
      funext ω; rw [hy0 ω, gammaPotential_zero]
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hM_eq : M * (1 - α) + R * c * γ * ε = M := by
    dsimp only [M, α]
    field_simp [hδ0.ne', hn_pos.ne']
    ring
  intro t ht
  induction t with
  | zero => linarith [hX0]
  | succ s ih =>
    have hs_lt : s < T := ht
    have hs_le : s ≤ T := hs_lt.le
    have hhalf := condExp_gammaPotential_diff_le_half P hℱ hn hK hγ0 hγK hR hy_meas hy_norm
      hp_prob hC1 hInt (hPhi_drift s hs_lt) (hPsi_drift s hs_lt)
    have hfull :
        P[fun ω ↦ gammaPotential γ (y (s + 1) ω) - gammaPotential γ (y s ω) | ℱ s] ≤ᵐ[P]
          fun ω ↦ -gammaPotential γ (y s ω) * α + R * c * γ * ε := by
      filter_upwards [hhalf] with ω hω
      have h1 : 8 / (1 - δ) ≤ c := by
        dsimp only [c]; rw [hyperbolic_cosine_drift_const_apply]
        have : 0 < 1 - δ := sub_pos.mpr hδ1
        exact div_le_div_of_nonneg_right (by norm_num) this.le
      have h2 : R * (8 / (1 - δ)) * γ * ε ≤ R * c * γ * ε := by
        have : 0 ≤ R * γ * ε := by positivity
        nlinarith
      have h3 : -gammaPotential γ (y s ω) * R * (γ * ε * δ / (8 * (n : ℝ))) =
          -gammaPotential γ (y s ω) * α := by
        dsimp only [α]; ring
      linarith
    have : IsFiniteMeasure (P.trim (hℱ s)) := isFiniteMeasure_trim (hℱ s)
    have hint_rhs : Integrable (fun ω ↦ -gammaPotential γ (y s ω) * α + R * c * γ * ε) P :=
      (((hInt s).neg).mul_const α).add (integrable_const _)
    have hint_le := integral_mono_ae integrable_condExp hint_rhs hfull
    have hint_eq : (∫ ω, (-gammaPotential γ (y s ω) * α + R * c * γ * ε) ∂P) =
        -(∫ ω, gammaPotential γ (y s ω) ∂P) * α + R * c * γ * ε := by
      have h1 := integral_add (μ := P)
        (f := fun ω ↦ -gammaPotential γ (y s ω) * α) (g := fun _ ↦ R * c * γ * ε)
        (((hInt s).neg).mul_const α) (integrable_const _)
      have h2 := integral_mul_const α (fun ω ↦ -gammaPotential γ (y s ω)) (μ := P)
      have h3 := integral_neg (fun ω ↦ gammaPotential γ (y s ω)) (μ := P)
      rw [h1, h2, h3, integral_const, probReal_univ, one_smul]
    rw [integral_condExp (hℱ s), integral_sub (hInt (s + 1)) (hInt s), hint_eq] at hint_le
    have hstep_s :
        (∫ ω, gammaPotential γ (y (s + 1) ω) ∂P) ≤
          (∫ ω, gammaPotential γ (y s ω) ∂P) * (1 - α) + R * c * γ * ε := by
      linarith
    calc
      (∫ ω, gammaPotential γ (y (s + 1) ω) ∂P)
        ≤ (∫ ω, gammaPotential γ (y s ω) ∂P) * (1 - α) + R * c * γ * ε := hstep_s
      _ ≤ M * (1 - α) + R * c * γ * ε := by
          gcongr
          exact ih hs_le
      _ = M := hM_eq

/-- **Theorem 3.3 (`\label{thm:hyperbolic_cosine_expectation}`, lines 457–477, cf. Los and
Sauerwald 2022, Theorem 3.1)**:
for any allocation process starting from the empty load vector `y 0 = 0` whose probability vectors
`p t` satisfy Condition `C₁` with parameters `δ, ε ∈ (0, 1)` at every round `t ≥ 0` and whose
potentials `Φ(γ)` and `Ψ(γ)` satisfy the conditional drift upper bounds for all rounds `t ≥ 0`
with `K > 0`, `γ ∈ (0, min(1, ε * δ / (8 * K))]`, and `R > 0`, setting
`c = hyperbolic_cosine_drift_const δ = 16 / (1 - δ) > 0` yields for every round `t : ℕ`:
1. `E[ΔΓ^{t+1} | ℱ^t] ≤ -Γ^t * R * (γ * ε * δ / (8 * n)) + R * c * γ * ε` almost everywhere, and
2. `E[Γ^t] ≤ (8 * c / δ) * n` (unconditionally for all `R > 0`). -/
theorem hyperbolic_cosine_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ mΩ)
    {n : ℕ} (hn : 1 ≤ n) {δ ε K γ R : ℝ}
    (hK : 0 < K) (hγ0 : 0 < γ) (hγ_hi : γ ≤ min 1 (ε * δ / (8 * K))) (hR : 0 < R)
    {y p : ℕ → Ω → Fin n → ℝ}
    (hy_meas : ∀ t, Measurable[ℱ t] (y t))
    (hy_norm : ∀ t ω, IsSortedNormalized (y t ω))
    (hy0 : ∀ ω, y 0 ω = 0)
    (hp_prob : ∀ t ω, IsProbVec (p t ω))
    (hC1 : ∀ t ω, SatisfiesC1 (p t ω) δ ε)
    (hInt : ∀ t, Integrable (fun ω ↦ gammaPotential γ (y t ω)) P)
    (hPhi_drift : ∀ t,
      (∑ i : Fin n, P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          phiBin γ (y t ω) i *
            ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hPsi_drift : ∀ t,
      (∑ i : Fin n, P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          psiBin γ (y t ω) i *
            ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    (∀ t, P[fun ω ↦ gammaPotential γ (y (t + 1) ω) - gammaPotential γ (y t ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ -gammaPotential γ (y t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) +
        R * hyperbolic_cosine_drift_const δ * γ * ε) ∧
    (∀ t, (∫ ω, gammaPotential γ (y t ω) ∂P) ≤
      (8 * hyperbolic_cosine_drift_const δ / δ) * (n : ℝ)) := by
  refine ⟨fun t ↦ (hyperbolic_cosine_condExp_drift P ℱ hℱ hn hK hγ0 hγ_hi hR hy_meas hy_norm
    hp_prob hC1 hInt hPhi_drift hPsi_drift t).1, fun t ↦ ?_⟩
  have ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  rcases (satisfiesC1_iff (p 0 ω₀) δ ε).mp (hC1 0 ω₀) with ⟨hδ0, hδ1, hε0, _hε1, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγK : γ ≤ ε * δ / (8 * K) := (le_min_iff.mp hγ_hi).2
  set c₀ : ℝ := 8 / (1 - δ)
  set c : ℝ := hyperbolic_cosine_drift_const δ
  have hc_eq : c = 2 * c₀ := by
    dsimp only [c, c₀]; rw [hyperbolic_cosine_drift_const_apply]; ring
  have hc₀_pos : 0 < c₀ := div_pos (by norm_num) (sub_pos.mpr hδ1)
  set M₀ : ℝ := (8 * c₀ / δ) * (n : ℝ)
  set M : ℝ := (8 * c / δ) * (n : ℝ)
  have hM_eq : M = 2 * M₀ := by dsimp only [M, M₀]; rw [hc_eq]; ring
  have hM₀_pos : 0 < M₀ := by positivity
  set α : ℝ := R * γ * ε * δ / (8 * (n : ℝ))
  have hα_pos : 0 < α := by positivity
  let X : ℕ → ℝ := fun s ↦ ∫ ω, gammaPotential γ (y s ω) ∂P
  have hX_nn : ∀ s, 0 ≤ X s := fun s ↦
    integral_nonneg fun ω ↦ gammaPotential_nonneg γ (y s ω)
  have hX0 : X 0 ≤ M := by
    have hconst : (fun ω ↦ gammaPotential γ (y 0 ω)) = fun _ ↦ 2 * (n : ℝ) := by
      funext ω; rw [hy0 ω, gammaPotential_zero]
    have h0_eq : X 0 = 2 * (n : ℝ) := by
      dsimp only [X]; rw [hconst, integral_const, probReal_univ, one_smul]
    rw [h0_eq]
    dsimp only [M, c]
    rw [hyperbolic_cosine_drift_const_apply]
    refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
    rw [le_div_iff₀ hδ0]
    have : 16 ≤ 16 / (1 - δ) := by
      rw [le_div_iff₀ (sub_pos.mpr hδ1)]; linarith
    linarith
  have hstep_half : ∀ s : ℕ, X (s + 1) ≤ X s * (1 - α) + α * M₀ := fun s ↦ by
    have hhalf := condExp_gammaPotential_diff_le_half P hℱ hn hK hγ0 hγK hR hy_meas hy_norm
      hp_prob hC1 hInt (hPhi_drift s) (hPsi_drift s)
    have hrew :
        P[fun ω ↦ gammaPotential γ (y (s + 1) ω) - gammaPotential γ (y s ω) | ℱ s] ≤ᵐ[P]
          fun ω ↦ -gammaPotential γ (y s ω) * α + α * M₀ := by
      filter_upwards [hhalf] with ω hω
      have h1 : -gammaPotential γ (y s ω) * R * (γ * ε * δ / (8 * (n : ℝ))) =
          -gammaPotential γ (y s ω) * α := by dsimp only [α]; ring
      have h2 : R * (8 / (1 - δ)) * γ * ε = α * M₀ := by
        dsimp only [α, M₀, c₀]
        field_simp [hδ0.ne', hn_pos.ne']
      linarith
    have : IsFiniteMeasure (P.trim (hℱ s)) := isFiniteMeasure_trim (hℱ s)
    have hint_rhs : Integrable (fun ω ↦ -gammaPotential γ (y s ω) * α + α * M₀) P :=
      (((hInt s).neg).mul_const α).add (integrable_const _)
    have hint_le := integral_mono_ae integrable_condExp hint_rhs hrew
    have hint_eq : (∫ ω, (-gammaPotential γ (y s ω) * α + α * M₀) ∂P) =
        -(∫ ω, gammaPotential γ (y s ω) ∂P) * α + α * M₀ := by
      have h1 := integral_add (μ := P)
        (f := fun ω ↦ -gammaPotential γ (y s ω) * α) (g := fun _ ↦ α * M₀)
        (((hInt s).neg).mul_const α) (integrable_const _)
      have h2 := integral_mul_const α (fun ω ↦ -gammaPotential γ (y s ω)) (μ := P)
      have h3 := integral_neg (fun ω ↦ gammaPotential γ (y s ω)) (μ := P)
      rw [h1, h2, h3, integral_const, probReal_univ, one_smul]
    rw [integral_condExp (hℱ s), integral_sub (hInt (s + 1)) (hInt s), hint_eq] at hint_le
    dsimp only [X]
    linarith
  rcases le_or_gt α 1 with hα1 | hα1
  · exact hyperbolic_cosine_expectation_upto P ℱ hℱ hn hK hγ0 hγ_hi hR hα1 hy_meas hy_norm
      hy0 hp_prob hC1 hInt (fun s _ ↦ hPhi_drift s) (fun s _ ↦ hPsi_drift s) t (le_refl t)
  · rcases le_or_gt α 2 with hα2 | hα2
    · rcases t with _ | s
      · exact hX0
      · have hs := hstep_half s
        have hneg : X s * (1 - α) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hX_nn s) (by linarith)
        have hM_bound : α * M₀ ≤ M := by rw [hM_eq]; nlinarith
        dsimp only [X] at hs
        linarith
    · have h_next := hstep_half t
      have h_nn := hX_nn (t + 1)
      have h1 : X t * (α - 1) ≤ α * M₀ := by linarith
      have h2 : α * M₀ ≤ M * (α - 1) := by
        rw [hM_eq]
        nlinarith
      exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)

/-- Potential-level wrapper around `hyperbolic_cosine_expectation` matching the exact shape of
Lemma 3.4 (`\label{lem:herd_batching_pot_changes}`, lines 484–488), where conditional upper bounds
are given directly for `E[Φ^{t+1} | ℱ^t]` and `E[Ψ^{t+1} | ℱ^t]`. -/
theorem hyperbolic_cosine_expectation_of_condExp_potential {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ mΩ)
    {n : ℕ} (hn : 1 ≤ n) {δ ε K γ R : ℝ}
    (hK : 0 < K) (hγ0 : 0 < γ) (hγ_hi : γ ≤ min 1 (ε * δ / (8 * K))) (hR : 0 < R)
    {y p : ℕ → Ω → Fin n → ℝ}
    (hy_meas : ∀ t, Measurable[ℱ t] (y t))
    (hy_norm : ∀ t ω, IsSortedNormalized (y t ω))
    (hy0 : ∀ ω, y 0 ω = 0)
    (hp_prob : ∀ t ω, IsProbVec (p t ω))
    (hC1 : ∀ t ω, SatisfiesC1 (p t ω) δ ε)
    (hInt : ∀ t, Integrable (fun ω ↦ gammaPotential γ (y t ω)) P)
    (hPhi_pot : ∀ t,
      P[fun ω ↦ phiPotential γ (y (t + 1) ω) | ℱ t] ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          phiBin γ (y t ω) i *
            (1 + (p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
    (hPsi_pot : ∀ t,
      P[fun ω ↦ psiPotential γ (y (t + 1) ω) | ℱ t] ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          psiBin γ (y t ω) i *
            (1 + (1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) :
    (∀ t, P[fun ω ↦ gammaPotential γ (y (t + 1) ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ gammaPotential γ (y t ω) * (1 - R * (γ * ε * δ / (8 * (n : ℝ)))) +
        R * hyperbolic_cosine_drift_const δ * γ * ε) ∧
    (∀ t, (∫ ω, gammaPotential γ (y t ω) ∂P) ≤
      (8 * hyperbolic_cosine_drift_const δ / δ) * (n : ℝ)) := by
  have hPhi_drift : ∀ t,
      (∑ i : Fin n, P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          phiBin γ (y t ω) i *
            ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := fun t ↦ by
    have hbridge := sum_condExp_sub_phiBin_ae_eq P (hℱ t) γ (hy_meas t)
      ((hy_meas (t + 1)).mono (hℱ (t + 1)) le_rfl) (hInt t) (hInt (t + 1))
    filter_upwards [hbridge, hPhi_pot t] with ω h1 h2
    simp only [Finset.sum_apply] at h1 ⊢
    have hrew : (∑ i : Fin n,
        phiBin γ (y t ω) i *
          (1 + (p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
        phiPotential γ (y t ω) + ∑ i : Fin n,
          phiBin γ (y t ω) i *
            ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := by
      rw [phiPotential_eq_sum_phiBin, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    linarith only [h1, h2, hrew]
  have hPsi_drift : ∀ t,
      (∑ i : Fin n, P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n,
          psiBin γ (y t ω) i *
            ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := fun t ↦ by
    have hbridge := sum_condExp_sub_psiBin_ae_eq P (hℱ t) γ (hy_meas t)
      ((hy_meas (t + 1)).mono (hℱ (t + 1)) le_rfl) (hInt t) (hInt (t + 1))
    filter_upwards [hbridge, hPsi_pot t] with ω h1 h2
    simp only [Finset.sum_apply] at h1 ⊢
    have hrew : (∑ i : Fin n,
        psiBin γ (y t ω) i *
          (1 + (1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
        psiPotential γ (y t ω) + ∑ i : Fin n,
          psiBin γ (y t ω) i *
            ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ))) := by
      rw [psiPotential_eq_sum_psiBin, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    linarith only [h1, h2, hrew]
  refine ⟨fun t ↦ (hyperbolic_cosine_condExp_drift P ℱ hℱ hn hK hγ0 hγ_hi hR hy_meas hy_norm
      hp_prob hC1 hInt hPhi_drift hPsi_drift t).2,
    (hyperbolic_cosine_expectation P ℱ hℱ hn hK hγ0 hγ_hi hR hy_meas hy_norm hy0 hp_prob hC1
      hInt hPhi_drift hPsi_drift).2⟩

/-- **Theorem 3.3, existential paper signature (`\label{thm:hyperbolic_cosine_expectation}`,
lines 457–477)**:
for every `δ < 1` (in particular every `δ ∈ (0, 1)`), there exists a positive constant
`c = c(δ) > 0` depending only on `δ` such that the conditional drift and uniform expectation
bounds hold for every process satisfying the hypotheses of Theorem 3.3. -/
theorem thm_hyperbolic_cosine_expectation {δ : ℝ} (hδ1 : δ < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : ℕ → MeasurableSpace Ω) (_hℱ : ∀ t, ℱ t ≤ mΩ)
        {n : ℕ} (_hn : 1 ≤ n) {ε K γ R : ℝ}
        (_hK : 0 < K) (_hγ0 : 0 < γ) (_hγ_hi : γ ≤ min 1 (ε * δ / (8 * K))) (_hR : 0 < R)
        {y p : ℕ → Ω → Fin n → ℝ}
        (_hy_meas : ∀ t, Measurable[ℱ t] (y t))
        (_hy_norm : ∀ t ω, IsSortedNormalized (y t ω))
        (_hy0 : ∀ ω, y 0 ω = 0)
        (_hp_prob : ∀ t ω, IsProbVec (p t ω))
        (_hC1 : ∀ t ω, SatisfiesC1 (p t ω) δ ε)
        (_hInt : ∀ t, Integrable (fun ω ↦ gammaPotential γ (y t ω)) P)
        (_hPhi_drift : ∀ t,
          (∑ i : Fin n, P[fun ω ↦ phiBin γ (y (t + 1) ω) i - phiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
            fun ω ↦ ∑ i : Fin n,
              phiBin γ (y t ω) i *
                ((p t ω i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ))))
        (_hPsi_drift : ∀ t,
          (∑ i : Fin n, P[fun ω ↦ psiBin γ (y (t + 1) ω) i - psiBin γ (y t ω) i | ℱ t]) ≤ᵐ[P]
            fun ω ↦ ∑ i : Fin n,
              psiBin γ (y t ω) i *
                ((1 / (n : ℝ) - p t ω i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))),
        (∀ t, P[fun ω ↦ gammaPotential γ (y (t + 1) ω) - gammaPotential γ (y t ω) | ℱ t] ≤ᵐ[P]
          fun ω ↦ -gammaPotential γ (y t ω) * R * (γ * ε * δ / (8 * (n : ℝ))) +
            R * c * γ * ε) ∧
        (∀ t, (∫ ω, gammaPotential γ (y t ω) ∂P) ≤ (8 * c / δ) * (n : ℝ)) :=
  ⟨hyperbolic_cosine_drift_const δ, hyperbolic_cosine_drift_const_pos hδ1,
    fun P _ ℱ hℱ _ hn _ _ _ _ hK hγ0 hγ_hi hR _ _ hy_meas hy_norm hy0 hp_prob hC1 hInt
      hPhi hPsi ↦
      hyperbolic_cosine_expectation P ℱ hℱ hn hK hγ0 hγ_hi hR hy_meas hy_norm hy0 hp_prob hC1
        hInt hPhi hPsi⟩

/-- **Sharpness of the step-size bound `R * γ * ε * δ / (8 * n) ≤ 1` on a finite one-step
horizon**: for the `Two-Choice` probability vector `onePlusBetaVec 4 1` (`n = 4`, `δ = 1 / 4`,
`ε = 1 / 2`) with `K = 1` and `γ = 1 / 64 = ε * δ / (8 * K)`, for any proposed constant `c > 0`,
if the drift preconditions are imposed only at round `t = 0` without bounding
`R * γ * ε * δ / (8 * n)`, there exist `R > 0` and sorted normalized load vectors `y₀ = 0` and
`y₁` satisfying both `Φ` and `Ψ` drift bounds at `t = 0` while `E[Γ^1] > (8 * c / δ) * 4`. -/
theorem hyperbolic_cosine_one_step_unbounded_R_counterexample (c : ℝ) (hc : 0 < c) :
    let n : ℕ := 4
    let δ : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let K : ℝ := 1
    let γ : ℝ := 1 / 64
    let p₀ : Fin n → ℝ := onePlusBetaVec 4 1
    let P : Measure Unit := Measure.dirac ()
    let m₀ : MeasurableSpace Unit := ⊤
    IsProbVec p₀ ∧
    SatisfiesC1 p₀ δ ε ∧
    0 < K ∧ 0 < γ ∧ γ ≤ min 1 (ε * δ / (8 * K)) ∧
    ∃ (R : ℝ) (y₀ y₁ : Unit → Fin n → ℝ),
      0 < R ∧
      (∀ ω, y₀ ω = 0) ∧
      (∀ ω, IsSortedNormalized (y₀ ω)) ∧
      (∀ ω, IsSortedNormalized (y₁ ω)) ∧
      (∑ i : Fin n, P[fun ω ↦ phiBin γ (y₁ ω) i - phiBin γ (y₀ ω) i | m₀]) ≤ᵐ[P]
        (fun ω ↦ ∑ i : Fin n,
          phiBin γ (y₀ ω) i * ((p₀ i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ∧
      (∑ i : Fin n, P[fun ω ↦ psiBin γ (y₁ ω) i - psiBin γ (y₀ ω) i | m₀]) ≤ᵐ[P]
        (fun ω ↦ ∑ i : Fin n,
          psiBin γ (y₀ ω) i * ((1 / (n : ℝ) - p₀ i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ∧
      (8 * c / δ) * (n : ℝ) < ∫ ω, gammaPotential γ (y₁ ω) ∂P := by
  intro n δ ε K γ p₀ P m₀
  have hp₀ : IsProbVec p₀ := isProbVec_onePlusBetaVec (by omega) zero_le_one le_rfl
  have hC1 : SatisfiesC1 p₀ δ ε := by
    have h := satisfiesC1_onePlusBetaVec (n := 4) (by omega) zero_lt_one le_rfl
    simpa only [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num,
      show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using h
  refine ⟨hp₀, hC1, by norm_num, by norm_num, by norm_num [δ, ε, K, γ], ?_⟩
  set B : ℝ := (8 * c / δ) * (n : ℝ) + 2
  have hB_gt2 : 2 < B := by
    have h1 : 0 < (8 * c / δ) * (n : ℝ) := by positivity
    dsimp only [B]; linarith
  set M : ℝ := Real.log B / γ
  have hM_pos : 0 < M := div_pos (Real.log_pos (by linarith)) (by norm_num [γ])
  have hexp_M : Real.exp (γ * M) = B := by
    dsimp only [M]
    rw [mul_div_cancel₀ _ (by norm_num [γ]), Real.exp_log (by linarith)]
  have hexp_neg_M : Real.exp (-γ * M) = B⁻¹ := by
    rw [neg_mul, Real.exp_neg, hexp_M]
  let v₁ : Fin 4 → ℝ := fun i ↦ if (i : ℕ) = 0 then M else if (i : ℕ) = 3 then -M else 0
  have hv₁_norm : IsSortedNormalized v₁ := by
    rw [isSortedNormalized_iff]
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [v₁] <;> linarith
    · simp [Fin.sum_univ_four, v₁]
  set R : ℝ := 4096 * (B + B⁻¹)
  have hR_pos : 0 < R := by positivity
  refine ⟨R, fun _ ↦ 0, fun _ ↦ v₁, hR_pos, fun _ ↦ rfl,
    fun _ ↦ ⟨fun _ _ _ ↦ le_rfl, by simp⟩, fun _ ↦ hv₁_norm, ?_, ?_, ?_⟩
  · have hcond : ∀ i : Fin 4,
        P[fun _ : Unit ↦ phiBin γ v₁ i - phiBin γ 0 i | m₀] =
          fun _ ↦ phiBin γ v₁ i - 1 := fun i ↦ by
      have hconst : (fun _ : Unit ↦ phiBin γ v₁ i - phiBin γ 0 i) =
          fun _ ↦ phiBin γ v₁ i - 1 := by
        funext _; simp [phiBin_apply]
      rw [hconst]
      exact condExp_const le_rfl _
    simp_rw [hcond]
    refine ae_of_all P fun _ ↦ ?_
    simp only [Finset.sum_apply]
    have hL : (∑ i : Fin 4, (phiBin γ v₁ i - 1)) = B + B⁻¹ - 2 := by
      have hv0 : v₁ 0 = M := rfl
      have hv1 : v₁ 1 = 0 := rfl
      have hv2 : v₁ 2 = 0 := rfl
      have hv3 : v₁ 3 = -M := rfl
      rw [Fin.sum_univ_four]
      simp only [phiBin_apply, hv0, hv1, hv2, hv3, mul_zero, Real.exp_zero,
        show γ * -M = -γ * M by ring, hexp_M, hexp_neg_M]
      ring
    have hR_sum : (∑ i : Fin 4,
        phiBin γ (0 : Fin 4 → ℝ) i * ((p₀ i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
        B + B⁻¹ := by
      have hp_sum : (∑ i : Fin 4, p₀ i) = 1 := (isProbVec_iff p₀ |>.mp hp₀).2
      have h1 : (∑ i : Fin 4,
          phiBin γ (0 : Fin 4 → ℝ) i *
            ((p₀ i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
          ((∑ i : Fin 4, p₀ i) - 4 * (1 / (n : ℝ))) * R * γ +
            4 * (K * R * (γ ^ 2 / (n : ℝ))) := by
        simp only [phiBin_apply, Pi.zero_apply, mul_zero, Real.exp_zero, one_mul, sum_add_distrib,
          sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, sum_sub_distrib]
        ring
      rw [h1, hp_sum]
      dsimp only [n, K, γ, R]
      ring
    rw [hL, hR_sum]
    linarith
  · have hcond : ∀ i : Fin 4,
        P[fun _ : Unit ↦ psiBin γ v₁ i - psiBin γ 0 i | m₀] =
          fun _ ↦ psiBin γ v₁ i - 1 := fun i ↦ by
      have hconst : (fun _ : Unit ↦ psiBin γ v₁ i - psiBin γ 0 i) =
          fun _ ↦ psiBin γ v₁ i - 1 := by
        funext _; simp [psiBin_apply]
      rw [hconst]
      exact condExp_const le_rfl _
    simp_rw [hcond]
    refine ae_of_all P fun _ ↦ ?_
    simp only [Finset.sum_apply]
    have hL : (∑ i : Fin 4, (psiBin γ v₁ i - 1)) = B + B⁻¹ - 2 := by
      have hv0 : v₁ 0 = M := rfl
      have hv1 : v₁ 1 = 0 := rfl
      have hv2 : v₁ 2 = 0 := rfl
      have hv3 : v₁ 3 = -M := rfl
      rw [Fin.sum_univ_four]
      simp only [psiBin_apply, hv0, hv1, hv2, hv3, mul_zero, Real.exp_zero,
        show -γ * -M = γ * M by ring, hexp_M, hexp_neg_M]
      ring
    have hR_sum : (∑ i : Fin 4,
        psiBin γ (0 : Fin 4 → ℝ) i * ((1 / (n : ℝ) - p₀ i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
        B + B⁻¹ := by
      have hp_sum : (∑ i : Fin 4, p₀ i) = 1 := (isProbVec_iff p₀ |>.mp hp₀).2
      have h1 : (∑ i : Fin 4,
          psiBin γ (0 : Fin 4 → ℝ) i *
            ((1 / (n : ℝ) - p₀ i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
          (4 * (1 / (n : ℝ)) - ∑ i : Fin 4, p₀ i) * R * γ +
            4 * (K * R * (γ ^ 2 / (n : ℝ))) := by
        simp only [psiBin_apply, Pi.zero_apply, mul_zero, Real.exp_zero, one_mul, sum_add_distrib,
          sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, sum_sub_distrib]
        ring
      rw [h1, hp_sum]
      dsimp only [n, K, γ, R]
      ring
    rw [hL, hR_sum]
    linarith
  · dsimp only [P]
    rw [integral_dirac]
    have hΓ : gammaPotential γ v₁ = 2 * (B + B⁻¹ + 2) := by
      have hv0 : v₁ 0 = M := rfl
      have hv1 : v₁ 1 = 0 := rfl
      have hv2 : v₁ 2 = 0 := rfl
      have hv3 : v₁ 3 = -M := rfl
      simp only [gammaPotential_apply, Fin.sum_univ_four, hv0, hv1, hv2, hv3, mul_zero,
        Real.exp_zero, show γ * -M = -γ * M by ring, show -γ * -M = γ * M by ring,
        hexp_M, hexp_neg_M]
      ring
    rw [hΓ]
    have hB_inv : 0 < B⁻¹ := inv_pos.mpr (by linarith)
    have hB_def : B = (8 * c / δ) * (n : ℝ) + 2 := rfl
    linarith

end Papers.arxiv_2302_04399
