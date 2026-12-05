module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13548.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Double-Impulsive Integrated Pest Management Model: Total Biomass and Global Boundedness

This module establishes under standard Lean axioms total-biomass dissipation estimates and
unconditional uniform coordinatewise boundedness for all nonnegative trajectories of the
double-impulsive integrated pest management (IPM) model of Al Basir, Chowdhury, and Torres
(`arXiv:2304.13548v1`).

In the sub-unit conversion and viral replication regime (`c₁ ≤ 1`, `c₂ ≤ 1`, `θ < 1`), the total
system functional `totalBiomass X = x + y + z + v + s` satisfies a linear differential inequality
with decay rate `IPMParams.decayRateM` and logistic peak `IPMParams.logisticPeakM₀`; when both
biopesticide and chemical pesticide impulses act together, the two geometric pulse series
contribute additively in `IPMParams.asymptoticTotalBound`. Moreover, global coordinatewise
boundedness (`IPMParams.exists_pos_bound_of_isSolutionFrom` and
`IPMParams.exists_pos_bound_of_isSolution`) holds unconditionally under the standing biological
sign assumptions alone via a cascaded crop-pest Lyapunov functional and impulsive pesticide
dissipation argument.

## Main declarations

- `Papers.arxiv_2304_13548.totalBiomass`: total system biomass and pesticide functional
  `V(X) = x + y + z + v + s` with algebraic, continuity, derivative, and coordinate comparison
  lemmas.
- `IPMParams.decayRateM`, `IPMParams.logisticPeakM₀`, `IPMParams.asymptoticTotalBound`:
  total-biomass dissipation rate `m`, logistic production peak `M₀`, and combined two-channel
  impulsive asymptotic upper bound.
- `IPMParams.totalBiomass_ipmDrift_add_mul_le`,
  `IPMParams.IsSolutionFrom.totalBiomass_le_exp_bound`,
  `IPMParams.IsSolutionFrom.totalBiomass_le`,
  `IPMParams.IsSolutionFrom.eventually_totalBiomass_le`: total-biomass differential inequality,
  explicit exponential-impulsive comparison bound, uniform global bound, and ultimate boundedness.
- `IPMParams.exists_pos_bound_of_isSolutionFrom`, `IPMParams.exists_pos_bound_of_isSolution`:
  unconditional global coordinatewise upper bound `M > 0` on all five state compartments under
  `IPMParams.HasStandingAssumptions`.

## Source correspondence

- Subsection 3.1: `totalBiomass`, `IPMParams.decayRateM`, `IPMParams.logisticPeakM₀`,
  `IPMParams.asymptoticTotalBound`, `IPMParams.totalBiomass_ipmDrift_add_mul_le`,
  `IPMParams.IsSolutionFrom.totalBiomass_le_exp_bound`,
  `IPMParams.IsSolutionFrom.totalBiomass_le`,
  `IPMParams.IsSolutionFrom.eventually_totalBiomass_le`.
- Theorem 1: `IPMParams.exists_pos_bound_of_isSolutionFrom`,
  `IPMParams.exists_pos_bound_of_isSolution`.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

/-! ## 1. Total Biomass Functional and Two-Channel Impulsive Dissipation -/

/-- Total system biomass and pesticide concentration `V(X) = x + y + z + v + s`. -/
def totalBiomass (X : State) : ℝ :=
  crop X + susceptiblePest X + infectedPest X + biopesticide X + chemPesticide X

theorem totalBiomass_def (X : State) :
    totalBiomass X =
      crop X + susceptiblePest X + infectedPest X + biopesticide X + chemPesticide X := rfl

@[simp, grind =] theorem totalBiomass_mkState (x y z v s : ℝ) :
    totalBiomass (mkState x y z v s) = x + y + z + v + s := rfl

@[simp, grind =] theorem totalBiomass_zero : totalBiomass 0 = 0 := by
  rw [totalBiomass_def]; simp

@[simp, grind =] theorem totalBiomass_add (X Y : State) :
    totalBiomass (X + Y) = totalBiomass X + totalBiomass Y := by
  simp only [totalBiomass_def, crop_add, susceptiblePest_add, infectedPest_add, biopesticide_add,
    chemPesticide_add]; ring

@[simp, grind =] theorem totalBiomass_sub (X Y : State) :
    totalBiomass (X - Y) = totalBiomass X - totalBiomass Y := by
  simp only [totalBiomass_def, crop_sub, susceptiblePest_sub, infectedPest_sub, biopesticide_sub,
    chemPesticide_sub]; ring

@[simp, grind =] theorem totalBiomass_neg (X : State) :
    totalBiomass (-X) = -totalBiomass X := by
  simp only [totalBiomass_def, crop_neg, susceptiblePest_neg, infectedPest_neg, biopesticide_neg,
    chemPesticide_neg]; ring

@[simp, grind =] theorem totalBiomass_smul (c : ℝ) (X : State) :
    totalBiomass (c • X) = c * totalBiomass X := by
  simp only [totalBiomass_def, crop_smul, susceptiblePest_smul, infectedPest_smul,
    biopesticide_smul, chemPesticide_smul]; ring

@[fun_prop] theorem continuous_totalBiomass : Continuous totalBiomass := by
  have h : totalBiomass = fun X ↦
      crop X + susceptiblePest X + infectedPest X + biopesticide X + chemPesticide X := rfl
  rw [h]; fun_prop

theorem hasDerivAt_totalBiomass {f : ℝ → State} {f' : State} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ totalBiomass (f s)) (totalBiomass f') t := by
  rcases hasDerivAt_state_iff.mp hf with ⟨h0, h1, h2, h3, h4⟩
  rw [totalBiomass_def]
  exact (((h0.add h1).add h2).add h3).add h4

theorem totalBiomass_nonneg {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    0 ≤ totalBiomass X := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨h0, h1, h2, h3, h4⟩
  rw [totalBiomass_def]; positivity

theorem crop_le_totalBiomass {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    crop X ≤ totalBiomass X := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨_, h1, h2, h3, h4⟩
  rw [totalBiomass_def]; linarith

theorem susceptiblePest_le_totalBiomass {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    susceptiblePest X ≤ totalBiomass X := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨h0, _, h2, h3, h4⟩
  rw [totalBiomass_def]; linarith

theorem infectedPest_le_totalBiomass {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    infectedPest X ≤ totalBiomass X := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨h0, h1, _, h3, h4⟩
  rw [totalBiomass_def]; linarith

theorem biopesticide_le_totalBiomass {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    biopesticide X ≤ totalBiomass X := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨h0, h1, h2, _, h4⟩
  rw [totalBiomass_def]; linarith

theorem chemPesticide_le_totalBiomass {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    chemPesticide X ≤ totalBiomass X := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨h0, h1, h2, h3, _⟩
  rw [totalBiomass_def]; linarith

namespace IPMParams

/-- Dissipation rate `m = min(min(d, γ), min(μ, (d + δ)(1 - θ)))` of `totalBiomass`. -/
def decayRateM (p : IPMParams) : ℝ :=
  min (min p.d p.γ) (min p.μ ((p.d + p.δ) * (1 - p.θ)))

/-- Peak logistic production bound `M₀ = k (m + r)^2 / (4 r)`. -/
noncomputable def logisticPeakM₀ (p : IPMParams) : ℝ :=
  p.k * (p.decayRateM + p.r) ^ 2 / (4 * p.r)

/-- Asymptotic upper bound on `totalBiomass` combining logistic production and both impulsive
pesticide input channels. -/
noncomputable def asymptoticTotalBound (p : IPMParams) : ℝ :=
  p.logisticPeakM₀ / p.decayRateM +
    p.vᵢ * Real.exp (p.decayRateM * p.τ₁) / (Real.exp (p.decayRateM * p.τ₁) - 1) +
    p.sᵢ * Real.exp (p.decayRateM * p.τ₂) / (Real.exp (p.decayRateM * p.τ₂) - 1)

theorem decayRateM_def (p : IPMParams) :
    p.decayRateM = min (min p.d p.γ) (min p.μ ((p.d + p.δ) * (1 - p.θ))) := rfl

theorem logisticPeakM₀_def (p : IPMParams) :
    p.logisticPeakM₀ = p.k * (p.decayRateM + p.r) ^ 2 / (4 * p.r) := rfl

theorem asymptoticTotalBound_def (p : IPMParams) :
    p.asymptoticTotalBound =
      p.logisticPeakM₀ / p.decayRateM +
        p.vᵢ * Real.exp (p.decayRateM * p.τ₁) / (Real.exp (p.decayRateM * p.τ₁) - 1) +
        p.sᵢ * Real.exp (p.decayRateM * p.τ₂) / (Real.exp (p.decayRateM * p.τ₂) - 1) := rfl

theorem decayRateM_le_d (p : IPMParams) : p.decayRateM ≤ p.d :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem decayRateM_le_γ (p : IPMParams) : p.decayRateM ≤ p.γ :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem decayRateM_le_μ (p : IPMParams) : p.decayRateM ≤ p.μ :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem decayRateM_le_d_add_δ_mul (p : IPMParams) :
    p.decayRateM ≤ (p.d + p.δ) * (1 - p.θ) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Under standing assumptions and `p.θ < 1`, the total-biomass decay rate `decayRateM` is
strictly positive. -/
theorem decayRateM_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hθ : p.θ < 1) :
    0 < p.decayRateM := by
  rw [decayRateM_def]
  exact lt_min (lt_min hp.d_pos hp.γ_pos)
    (lt_min hp.μ_pos (mul_pos hp.d_add_δ_pos (sub_pos.mpr hθ)))

theorem logisticPeakM₀_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hθ : p.θ < 1) :
    0 < p.logisticPeakM₀ := by
  rw [logisticPeakM₀_def]
  have hm := p.decayRateM_pos hp hθ
  have hr := hp.r_pos
  have hk := hp.k_pos
  positivity

theorem exp_decayRateM_τ₁_sub_one_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hθ : p.θ < 1) : 0 < Real.exp (p.decayRateM * p.τ₁) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (p.decayRateM_pos hp hθ) hp.τ₁_pos))

theorem exp_decayRateM_τ₂_sub_one_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hθ : p.θ < 1) : 0 < Real.exp (p.decayRateM * p.τ₂) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (p.decayRateM_pos hp hθ) hp.τ₂_pos))

theorem asymptoticTotalBound_pos {p : IPMParams} (hp : p.HasStandingAssumptions) (hθ : p.θ < 1) :
    0 < p.asymptoticTotalBound := by
  rw [asymptoticTotalBound_def]
  have h1 : 0 < p.logisticPeakM₀ / p.decayRateM :=
    div_pos (p.logisticPeakM₀_pos hp hθ) (p.decayRateM_pos hp hθ)
  have h2 : 0 ≤ p.vᵢ * Real.exp (p.decayRateM * p.τ₁) / (Real.exp (p.decayRateM * p.τ₁) - 1) :=
    div_nonneg (mul_nonneg hp.vᵢ_nonneg (Real.exp_pos _).le)
      (p.exp_decayRateM_τ₁_sub_one_pos hp hθ).le
  have h3 : 0 ≤ p.sᵢ * Real.exp (p.decayRateM * p.τ₂) / (Real.exp (p.decayRateM * p.τ₂) - 1) :=
    div_nonneg (mul_nonneg hp.sᵢ_nonneg (Real.exp_pos _).le)
      (p.exp_decayRateM_τ₂_sub_one_pos hp hθ).le
  linarith

theorem totalBiomass_impulseJump (p : IPMParams) (t : ℝ) :
    totalBiomass (p.impulseJump t) =
      @ite ℝ (t ∈ p.bioImpulseSet) (Classical.propDecidable _) p.vᵢ 0 +
        @ite ℝ (t ∈ p.chemImpulseSet) (Classical.propDecidable _) p.sᵢ 0 := by
  simp [totalBiomass_def]

/-- Total-biomass dissipation differential inequality on `ODE.nonnegOrthant (Fin 5)` when
`p.c₁ ≤ 1` and `p.c₂ ≤ 1`: `V'(X) + m V(X) ≤ M₀`. -/
theorem totalBiomass_ipmDrift_add_mul_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hc₁ : p.c₁ ≤ 1) (hc₂ : p.c₂ ≤ 1) {X : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5)) :
    totalBiomass (p.ipmDrift X) + p.decayRateM * totalBiomass X ≤ p.logisticPeakM₀ := by
  rcases mem_nonnegOrthant_iff.mp hX with ⟨hx, hy, hz, hv, hs⟩
  rw [totalBiomass_def, totalBiomass_def, crop_ipmDrift, susceptiblePest_ipmDrift,
    infectedPest_ipmDrift, biopesticide_ipmDrift, chemPesticide_ipmDrift, logisticPeakM₀_def]
  have hpeak : (p.decayRateM + p.r) * crop X - p.r * crop X ^ 2 / p.k ≤
      p.k * (p.decayRateM + p.r) ^ 2 / (4 * p.r) := by
    have hpos : 0 < 4 * p.r * p.k := by have := hp.r_pos; have := hp.k_pos; positivity
    have hsq : 0 ≤ (2 * p.r * crop X - p.k * (p.decayRateM + p.r)) ^ 2 / (4 * p.r * p.k) :=
      div_nonneg (sq_nonneg _) hpos.le
    have hid : p.k * (p.decayRateM + p.r) ^ 2 / (4 * p.r) -
        ((p.decayRateM + p.r) * crop X - p.r * crop X ^ 2 / p.k) =
        (2 * p.r * crop X - p.k * (p.decayRateM + p.r)) ^ 2 / (4 * p.r * p.k) := by
      field_simp [hp.r_ne_zero, hp.k_ne_zero]; ring
    linarith
  have hc₁_term : 0 ≤ (1 - p.c₁) * p.α * crop X * susceptiblePest X :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₁) hp.α_nonneg) hx) hy
  have hc₂_term : 0 ≤ (1 - p.c₂) * p.φ * p.α * crop X * infectedPest X :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₂) hp.φ_nonneg)
      hp.α_nonneg) hx) hz
  have hm₁_term : 0 ≤ p.m₁ * chemPesticide X * susceptiblePest X :=
    mul_nonneg (mul_nonneg hp.m₁_nonneg hs) hy
  have hm₂_term : 0 ≤ p.m₂ * chemPesticide X * infectedPest X :=
    mul_nonneg (mul_nonneg hp.m₂_nonneg hs) hz
  have hd_term : 0 ≤ (p.d - p.decayRateM) * susceptiblePest X :=
    mul_nonneg (sub_nonneg.mpr p.decayRateM_le_d) hy
  have hz_term : 0 ≤ ((p.d + p.δ) * (1 - p.θ) - p.decayRateM) * infectedPest X :=
    mul_nonneg (sub_nonneg.mpr p.decayRateM_le_d_add_δ_mul) hz
  have hv_term : 0 ≤ (p.γ - p.decayRateM) * biopesticide X :=
    mul_nonneg (sub_nonneg.mpr p.decayRateM_le_γ) hv
  have hs_term : 0 ≤ (p.μ - p.decayRateM) * chemPesticide X :=
    mul_nonneg (sub_nonneg.mpr p.decayRateM_le_μ) hs
  have hdecomp : p.r * crop X * (1 - crop X / p.k) - p.α * crop X * susceptiblePest X -
      p.φ * p.α * crop X * infectedPest X +
      (p.c₁ * p.α * crop X * susceptiblePest X - p.lmb * susceptiblePest X * biopesticide X -
        p.d * susceptiblePest X - p.m₁ * chemPesticide X * susceptiblePest X) +
      (p.c₂ * p.φ * p.α * crop X * infectedPest X + p.lmb * susceptiblePest X * biopesticide X -
        (p.d + p.δ) * infectedPest X - p.m₂ * chemPesticide X * infectedPest X) +
      (p.θ * (p.d + p.δ) * infectedPest X - p.γ * biopesticide X) +
      -p.μ * chemPesticide X +
      p.decayRateM *
        (crop X + susceptiblePest X + infectedPest X + biopesticide X + chemPesticide X) =
      ((p.decayRateM + p.r) * crop X - p.r * crop X ^ 2 / p.k) -
        (1 - p.c₁) * p.α * crop X * susceptiblePest X -
        (1 - p.c₂) * p.φ * p.α * crop X * infectedPest X -
        p.m₁ * chemPesticide X * susceptiblePest X -
        p.m₂ * chemPesticide X * infectedPest X -
        (p.d - p.decayRateM) * susceptiblePest X -
        ((p.d + p.δ) * (1 - p.θ) - p.decayRateM) * infectedPest X -
        (p.γ - p.decayRateM) * biopesticide X -
        (p.μ - p.decayRateM) * chemPesticide X := by
    field_simp [hp.k_ne_zero]; ring
  linarith

private theorem geom_sum_shift_one (q : ℝ) (N : ℕ) :
    (q - 1) * (∑ j ∈ Finset.range N, q ^ (j + 1)) = q ^ (N + 1) - q := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem sum_exp_impulseTime_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    {τ m t : ℝ} (hτ : 0 < τ) (hm : 0 < m) {k : ℕ} (ht : p.impulseTime k < t) :
    (∑ i ∈ Finset.range k,
      @ite ℝ (∃ n : ℕ, 1 ≤ n ∧ p.impulseTime (i + 1) = (n : ℝ) * τ)
        (Classical.propDecidable _) (Real.exp (m * p.impulseTime (i + 1))) 0) ≤
      Real.exp (m * t) * (Real.exp (m * τ) / (Real.exp (m * τ) - 1)) := by
  classical
  have ht_pos : 0 < t := (p.impulseTime_nonneg hp k).trans_lt ht
  let P : ℕ → Prop := fun i ↦ ∃ n : ℕ, 1 ≤ n ∧ p.impulseTime (i + 1) = (n : ℝ) * τ
  let S : Finset ℕ := (Finset.range k).filter P
  let idx : ℕ → ℕ := fun i ↦ ⌊p.impulseTime (i + 1) / τ⌋₊ - 1
  have hidx_spec : ∀ i ∈ S, 1 ≤ ⌊p.impulseTime (i + 1) / τ⌋₊ ∧
      p.impulseTime (i + 1) = ((idx i + 1 : ℕ) : ℝ) * τ := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨n, hn1, hti⟩
    have hfl : ⌊p.impulseTime (i + 1) / τ⌋₊ = n := by
      rw [hti, mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
    refine ⟨hfl ▸ hn1, ?_⟩
    dsimp only [idx]; rw [hfl, Nat.sub_add_cancel hn1, hti]
  have hinj : Set.InjOn idx S := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h₁ := (hidx_spec i₁ hi₁).2
    have h₂ := (hidx_spec i₂ hi₂).2
    have hti : p.impulseTime (i₁ + 1) = p.impulseTime (i₂ + 1) := by rw [h₁, heq, ← h₂]
    exact Nat.succ.inj ((p.strictMono_impulseTime hp).injective hti)
  let N : ℕ := ⌊t / τ⌋₊
  have hsub : S.image idx ⊆ Finset.range N := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hti_lt : p.impulseTime (i + 1) < t :=
      ((p.strictMono_impulseTime hp).monotone (Nat.succ_le_of_lt hi_lt)).trans_lt ht
    have hfl_le : ⌊p.impulseTime (i + 1) / τ⌋₊ ≤ N :=
      Nat.floor_mono (div_le_div_of_nonneg_right hti_lt.le hτ.le)
    have h1 := (hidx_spec i hi).1
    rw [Finset.mem_range]; dsimp only [idx]; omega
  let q : ℝ := Real.exp (m * τ)
  have hq_gt : 1 < q := Real.one_lt_exp_iff.mpr (mul_pos hm hτ)
  have hq_pos : 0 < q := Real.exp_pos _
  have hsum_eq : (∑ i ∈ Finset.range k,
      if P i then Real.exp (m * p.impulseTime (i + 1)) else 0) =
      ∑ j ∈ S.image idx, q ^ (j + 1) := by
    rw [← Finset.sum_filter, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [q]
    rw [(hidx_spec i hi).2, show m * (((idx i + 1 : ℕ) : ℝ) * τ) =
      ((idx i + 1 : ℕ) : ℝ) * (m * τ) by ring, Real.exp_nat_mul]
  rw [hsum_eq]
  have hle_range : (∑ j ∈ S.image idx, q ^ (j + 1)) ≤ ∑ j ∈ Finset.range N, q ^ (j + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq_pos.le _
  have hgeom : ∑ j ∈ Finset.range N, q ^ (j + 1) ≤ q ^ (N + 1) / (q - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr hq_gt), mul_comm, geom_sum_shift_one]
    linarith
  have hpow_le : q ^ (N + 1) ≤ Real.exp (m * t) * q := by
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hN_le : (N : ℝ) * τ ≤ t :=
      (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht_pos.le hτ.le))
    have hmN : m * ((N : ℝ) * τ) ≤ m * t := mul_le_mul_of_nonneg_left hN_le hm.le
    push_cast
    linarith [show ((N : ℝ) + 1) * (m * τ) = m * ((N : ℝ) * τ) + m * τ by ring]
  calc (∑ j ∈ S.image idx, q ^ (j + 1))
    _ ≤ q ^ (N + 1) / (q - 1) := hle_range.trans hgeom
    _ ≤ (Real.exp (m * t) * q) / (q - 1) :=
        div_le_div_of_nonneg_right hpow_le (sub_pos.mpr hq_gt).le
    _ = Real.exp (m * t) * (q / (q - 1)) := mul_div_assoc _ _ _

/-- Reusable impulsive linear-dissipation telescoping inequality across slices `[0, t]`: if an
additive continuous functional `L` satisfies `L(ipmDrift(X r)) + m * L(X r) ≤ K` between impulses,
then `L(X t)` is bounded by exponentially decaying initial data, the steady ratio `K / m`, and the
discounted sum of impulsive jumps up to `t`. -/
private theorem impulsive_linear_dissipation_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    {L : State → ℝ} (hL_cont : Continuous L) (hL_add : ∀ Y Z, L (Y + Z) = L Y + L Z)
    (hL_deriv : ∀ {f : ℝ → State} {f' : State} {r : ℝ},
      HasDerivAt f f' r → HasDerivAt (fun u ↦ L (f u)) (L f') r)
    {m K : ℝ} (hm : 0 < m)
    (hdiss : ∀ r > 0, r ∉ p.impulseSet → L (p.ipmDrift (X r)) + m * L (X r) ≤ K)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1))) :
    L (X t) ≤ L X₀ * Real.exp (-m * t) + (K / m) * (1 - Real.exp (-m * t)) +
      Real.exp (-m * t) * ∑ i ∈ Finset.range k,
        Real.exp (m * p.impulseTime (i + 1)) * L (p.impulseJump (p.impulseTime (i + 1))) := by
  have hstep : ∀ j : ℕ, ∀ s ∈ Ioc (p.impulseTime j) (p.impulseTime (j + 1)),
      Real.exp (m * s) * L (X s) - (K / m) * Real.exp (m * s) ≤
        Real.exp (m * p.impulseTime j) * L (p.sliceCurve X₀ X j (p.impulseTime j)) -
          (K / m) * Real.exp (m * p.impulseTime j) := by
    intro j s hs
    let a := p.impulseTime j
    let c := p.sliceCurve X₀ X j
    have hc_cont : ContinuousOn c (Icc a s) :=
      (hX.continuousOn_sliceCurve hp j).mono (Icc_subset_Icc_right hs.2)
    let W : ℝ → ℝ := fun r ↦ Real.exp (m * r) * L (c r) - (K / m) * Real.exp (m * r)
    let W' : ℝ → ℝ := fun r ↦
      (m * Real.exp (m * r) * L (c r) + Real.exp (m * r) * L (p.ipmDrift (c r))) -
        (K / m) * (m * Real.exp (m * r))
    have hW_cont : ContinuousOn W (Icc a s) := by
      dsimp [W]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hL_cont.comp_continuousOn hc_cont)).sub
        (continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    have hW_anti : AntitoneOn W (Icc a s) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Icc a s) hW_cont ?_ ?_
      · intro r hr; rw [interior_Icc] at hr
        have hexp_d : HasDerivAt (fun u ↦ Real.exp (m * u)) (m * Real.exp (m * r)) r := by
          simpa [mul_comm] using ((hasDerivAt_id r).const_mul m).exp
        have hL_d : HasDerivAt (fun u ↦ L (c u)) (L (p.ipmDrift (c r))) r :=
          hL_deriv (hX.hasDerivAt_sliceCurve hp j ⟨hr.1, hr.2.trans_le hs.2⟩)
        exact ((hexp_d.mul hL_d).sub (hexp_d.const_mul (K / m))).hasDerivWithinAt
      · intro r hr; rw [interior_Icc] at hr
        have hr_pos : 0 < r := (p.impulseTime_nonneg hp j).trans_lt hr.1
        have hr_nimp : r ∉ p.impulseSet :=
          p.disjoint_Ioo_impulseTime_impulseSet hp j ⟨hr.1, hr.2.trans_le hs.2⟩
        have hcr : c r = X r := p.sliceCurve_eq_of_ne X₀ X j hr.1.ne'
        have hdr := hdiss r hr_pos hr_nimp
        dsimp only [W']
        rw [hcr]
        have hrew : m * Real.exp (m * r) * L (X r) + Real.exp (m * r) * L (p.ipmDrift (X r)) -
            K / m * (m * Real.exp (m * r)) =
            Real.exp (m * r) * (L (p.ipmDrift (X r)) + m * L (X r) - K) := by
          field_simp [hm.ne']; ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hle := hW_anti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
    dsimp only [W, c, a] at hle
    rwa [p.sliceCurve_eq_of_mem_Ioc X₀ X j hs] at hle
  have htele : ∀ n : ℕ, ∀ s ∈ Ioc (p.impulseTime n) (p.impulseTime (n + 1)),
      Real.exp (m * s) * L (X s) - (K / m) * Real.exp (m * s) ≤
        L X₀ - K / m +
          ∑ i ∈ Finset.range n,
            Real.exp (m * p.impulseTime (i + 1)) *
              L (p.impulseJump (p.impulseTime (i + 1))) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have h0 := hstep 0 s hs
      simp only [impulseTime_zero, mul_zero, Real.exp_zero, one_mul, mul_one,
        sliceCurve_zero_left, Finset.range_zero, Finset.sum_empty, add_zero] at h0 ⊢
      exact h0
    | succ n ih =>
      intro s hs
      let a := p.impulseTime (n + 1)
      have hn_lt : p.impulseTime n < a := p.strictMono_impulseTime hp (Nat.lt_succ_self n)
      have hprev := ih a ⟨hn_lt, le_rfl⟩
      have hcur := hstep (n + 1) s hs
      rw [p.sliceCurve_left X₀ X (n + 1)] at hcur
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hL_add] at hcur
      rw [Finset.sum_range_succ]
      dsimp only [a] at hprev hcur
      linarith
  let S := ∑ i ∈ Finset.range k,
    Real.exp (m * p.impulseTime (i + 1)) * L (p.impulseJump (p.impulseTime (i + 1)))
  have hmul := mul_le_mul_of_nonneg_left (htele k t ht) (Real.exp_pos (-m * t)).le
  have hexp_cancel : Real.exp (-m * t) * Real.exp (m * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hlhs : Real.exp (-m * t) *
      (Real.exp (m * t) * L (X t) - (K / m) * Real.exp (m * t)) =
      L (X t) - K / m := by
    calc Real.exp (-m * t) * (Real.exp (m * t) * L (X t) - (K / m) * Real.exp (m * t))
      _ = (Real.exp (-m * t) * Real.exp (m * t)) * (L (X t) - K / m) := by ring
      _ = L (X t) - K / m := by rw [hexp_cancel, one_mul]
  rw [hlhs] at hmul
  have hrhs : Real.exp (-m * t) * (L X₀ - K / m + S) + K / m =
      L X₀ * Real.exp (-m * t) + (K / m) * (1 - Real.exp (-m * t)) + Real.exp (-m * t) * S := by
    ring
  dsimp only [S] at hrhs hmul
  linarith

namespace IsSolutionFrom

/-- Explicit two-channel impulsive comparison upper bound on `totalBiomass (X t)` for all
`t > 0`. -/
theorem totalBiomass_le_exp_bound {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hc₁ : p.c₁ ≤ 1) (hc₂ : p.c₂ ≤ 1) (hθ : p.θ < 1)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    totalBiomass (X t) ≤ totalBiomass X₀ * Real.exp (-p.decayRateM * t) +
      (p.logisticPeakM₀ / p.decayRateM) * (1 - Real.exp (-p.decayRateM * t)) +
      p.vᵢ * Real.exp (p.decayRateM * p.τ₁) / (Real.exp (p.decayRateM * p.τ₁) - 1) +
      p.sᵢ * Real.exp (p.decayRateM * p.τ₂) / (Real.exp (p.decayRateM * p.τ₂) - 1) := by
  classical
  let m := p.decayRateM
  let M₀ := p.logisticPeakM₀
  have hm : 0 < m := p.decayRateM_pos hp hθ
  obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
  have hdiss := impulsive_linear_dissipation_le hp hX continuous_totalBiomass totalBiomass_add
    hasDerivAt_totalBiomass hm
    (fun r hr _ ↦ p.totalBiomass_ipmDrift_add_mul_le hp hc₁ hc₂ (hX.mem_nonnegOrthant hp hX₀ hr))
    hk
  have hsum_split : (∑ i ∈ Finset.range k,
      Real.exp (m * p.impulseTime (i + 1)) *
        totalBiomass (p.impulseJump (p.impulseTime (i + 1)))) =
      p.vᵢ * (∑ i ∈ Finset.range k,
        if p.impulseTime (i + 1) ∈ p.bioImpulseSet then
          Real.exp (m * p.impulseTime (i + 1)) else 0) +
      p.sᵢ * (∑ i ∈ Finset.range k,
        if p.impulseTime (i + 1) ∈ p.chemImpulseSet then
          Real.exp (m * p.impulseTime (i + 1)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p.totalBiomass_impulseJump]
    split_ifs <;> ring
  have hbio_le := sum_exp_impulseTime_le hp hp.τ₁_pos hm hk.1
  have hchem_le := sum_exp_impulseTime_le hp hp.τ₂_pos hm hk.1
  have htot_jump_le : (∑ i ∈ Finset.range k,
      Real.exp (m * p.impulseTime (i + 1)) *
        totalBiomass (p.impulseJump (p.impulseTime (i + 1)))) ≤
      Real.exp (m * t) *
        (p.vᵢ * Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1) +
          p.sᵢ * Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1)) := by
    rw [hsum_split]
    have hv_le := mul_le_mul_of_nonneg_left hbio_le hp.vᵢ_nonneg
    have hs_le := mul_le_mul_of_nonneg_left hchem_le hp.sᵢ_nonneg
    calc p.vᵢ * (∑ i ∈ Finset.range k,
          if p.impulseTime (i + 1) ∈ p.bioImpulseSet then
            Real.exp (m * p.impulseTime (i + 1)) else 0) +
        p.sᵢ * (∑ i ∈ Finset.range k,
          if p.impulseTime (i + 1) ∈ p.chemImpulseSet then
            Real.exp (m * p.impulseTime (i + 1)) else 0)
      _ ≤ p.vᵢ * (Real.exp (m * t) * (Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1))) +
          p.sᵢ * (Real.exp (m * t) * (Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1))) :=
          add_le_add hv_le hs_le
      _ = Real.exp (m * t) *
          (p.vᵢ * Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1) +
            p.sᵢ * Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1)) := by ring
  have hjump_disc : Real.exp (-m * t) * (∑ i ∈ Finset.range k,
      Real.exp (m * p.impulseTime (i + 1)) *
        totalBiomass (p.impulseJump (p.impulseTime (i + 1)))) ≤
      p.vᵢ * Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1) +
        p.sᵢ * Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left htot_jump_le (Real.exp_pos (-m * t)).le
    have hexp_cancel : Real.exp (-m * t) * Real.exp (m * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-m * t) * (∑ i ∈ Finset.range k,
          Real.exp (m * p.impulseTime (i + 1)) *
            totalBiomass (p.impulseJump (p.impulseTime (i + 1))))
      _ ≤ Real.exp (-m * t) * (Real.exp (m * t) *
          (p.vᵢ * Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1) +
            p.sᵢ * Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1))) := hmul
      _ = (Real.exp (-m * t) * Real.exp (m * t)) *
          (p.vᵢ * Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1) +
            p.sᵢ * Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1)) := by ring
      _ = p.vᵢ * Real.exp (m * p.τ₁) / (Real.exp (m * p.τ₁) - 1) +
          p.sᵢ * Real.exp (m * p.τ₂) / (Real.exp (m * p.τ₂) - 1) := by rw [hexp_cancel, one_mul]
  dsimp only [m, M₀] at hdiss hjump_disc
  linarith

/-- Uniform time-independent upper bound `totalBiomass (X t) ≤ totalBiomass X₀ +
p.asymptoticTotalBound` for all `t > 0`. -/
theorem totalBiomass_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hc₁ : p.c₁ ≤ 1) (hc₂ : p.c₂ ≤ 1) (hθ : p.θ < 1)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    totalBiomass (X t) ≤ totalBiomass X₀ + p.asymptoticTotalBound := by
  have hbound := hX.totalBiomass_le_exp_bound hp hc₁ hc₂ hθ hX₀ ht
  have hm : 0 < p.decayRateM := p.decayRateM_pos hp hθ
  have hM₀ : 0 < p.logisticPeakM₀ := p.logisticPeakM₀_pos hp hθ
  have hexp_le : Real.exp (-p.decayRateM * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-p.decayRateM * t) := Real.exp_pos _
  have hV₀ : 0 ≤ totalBiomass X₀ := totalBiomass_nonneg hX₀
  have h1 : totalBiomass X₀ * Real.exp (-p.decayRateM * t) ≤ totalBiomass X₀ :=
    mul_le_of_le_one_right hV₀ hexp_le
  have h2 : (p.logisticPeakM₀ / p.decayRateM) * (1 - Real.exp (-p.decayRateM * t)) ≤
      p.logisticPeakM₀ / p.decayRateM :=
    mul_le_of_le_one_right (div_pos hM₀ hm).le (by linarith)
  rw [p.asymptoticTotalBound_def]
  linarith

/-- Ultimate uniform boundedness of `totalBiomass`: for every `ε > 0`, eventually `totalBiomass
(X t) ≤ p.asymptoticTotalBound + ε`. -/
theorem eventually_totalBiomass_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hc₁ : p.c₁ ≤ 1) (hc₂ : p.c₂ ≤ 1) (hθ : p.θ < 1)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ t ≥ T, totalBiomass (X t) ≤ p.asymptoticTotalBound + ε := by
  have hm : 0 < p.decayRateM := p.decayRateM_pos hp hθ
  have htend : Tendsto (fun t : ℝ ↦
      (totalBiomass X₀ - p.logisticPeakM₀ / p.decayRateM) * Real.exp (-p.decayRateM * t))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))).const_mul
        (totalBiomass X₀ - p.logisticPeakM₀ / p.decayRateM))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hbound := hX.totalBiomass_le_exp_bound hp hc₁ hc₂ hθ hX₀ ht_pos
  have herr : (totalBiomass X₀ - p.logisticPeakM₀ / p.decayRateM) *
      Real.exp (-p.decayRateM * t) < ε := hT₀ t ((le_max_right _ _).trans ht)
  rw [p.asymptoticTotalBound_def]
  linarith

end IsSolutionFrom

/-! ## 2. Unconditional Global Coordinatewise Boundedness -/

private def pestCropLyapunov (p : IPMParams) (X : State) : ℝ :=
  max p.c₁ p.c₂ * crop X + susceptiblePest X + infectedPest X

private theorem continuous_pestCropLyapunov (p : IPMParams) :
    Continuous (pestCropLyapunov p) := by
  unfold pestCropLyapunov; fun_prop

private theorem pestCropLyapunov_add (p : IPMParams) (Y Z : State) :
    pestCropLyapunov p (Y + Z) = pestCropLyapunov p Y + pestCropLyapunov p Z := by
  simp only [pestCropLyapunov, crop_add, susceptiblePest_add, infectedPest_add]; ring

private theorem hasDerivAt_pestCropLyapunov (p : IPMParams) {f : ℝ → State} {f' : State} {r : ℝ}
    (hf : HasDerivAt f f' r) :
    HasDerivAt (fun u ↦ pestCropLyapunov p (f u)) (pestCropLyapunov p f') r := by
  rcases hasDerivAt_state_iff.mp hf with ⟨h0, h1, h2, -, -⟩
  exact ((h0.const_mul (max p.c₁ p.c₂)).add h1).add h2

private theorem pestCropLyapunov_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {Y : State} (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) : 0 ≤ pestCropLyapunov p Y := by
  rcases mem_nonnegOrthant_iff.mp hY with ⟨hx, hy, hz, -, -⟩
  have hC : 0 ≤ max p.c₁ p.c₂ := hp.c₁_nonneg.trans (le_max_left _ _)
  unfold pestCropLyapunov; positivity

private theorem pestCropLyapunov_impulseJump (p : IPMParams) (t : ℝ) :
    pestCropLyapunov p (p.impulseJump t) = 0 := by
  simp [pestCropLyapunov]

private theorem pestCropLyapunov_ipmDrift_add_mul_le {p : IPMParams}
    (hp : p.HasStandingAssumptions) {Bx : ℝ} {Y : State}
    (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) (hx_le : crop Y ≤ Bx) :
    pestCropLyapunov p (p.ipmDrift Y) + p.d * pestCropLyapunov p Y ≤
      max p.c₁ p.c₂ * (p.r + p.d) * Bx := by
  rcases mem_nonnegOrthant_iff.mp hY with ⟨hx, hy, hz, hv, hs⟩
  let C : ℝ := max p.c₁ p.c₂
  have hC : 0 ≤ C := hp.c₁_nonneg.trans (le_max_left _ _)
  have hc₁C : p.c₁ ≤ C := le_max_left _ _
  have hc₂C : p.c₂ ≤ C := le_max_right _ _
  change C * crop (p.ipmDrift Y) + susceptiblePest (p.ipmDrift Y) + infectedPest (p.ipmDrift Y) +
    p.d * (C * crop Y + susceptiblePest Y + infectedPest Y) ≤ C * (p.r + p.d) * Bx
  rw [crop_ipmDrift, susceptiblePest_ipmDrift, infectedPest_ipmDrift]
  have hlead : C * (p.r + p.d) * crop Y ≤ C * (p.r + p.d) * Bx :=
    mul_le_mul_of_nonneg_left hx_le (mul_nonneg hC (add_pos hp.r_pos hp.d_pos).le)
  have hquad : 0 ≤ C * p.r * crop Y * (crop Y / p.k) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hp.r_nonneg) hx) (div_nonneg hx hp.k_nonneg)
  have hxy : 0 ≤ (C - p.c₁) * p.α * crop Y * susceptiblePest Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₁C) hp.α_nonneg) hx) hy
  have hxz : 0 ≤ (C - p.c₂) * p.φ * p.α * crop Y * infectedPest Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₂C) hp.φ_nonneg)
      hp.α_nonneg) hx) hz
  have hδz : 0 ≤ p.δ * infectedPest Y := mul_nonneg hp.δ_nonneg hz
  have hm₁ : 0 ≤ p.m₁ * chemPesticide Y * susceptiblePest Y :=
    mul_nonneg (mul_nonneg hp.m₁_nonneg hs) hy
  have hm₂ : 0 ≤ p.m₂ * chemPesticide Y * infectedPest Y :=
    mul_nonneg (mul_nonneg hp.m₂_nonneg hs) hz
  have hdecomp : C * (p.r * crop Y * (1 - crop Y / p.k) - p.α * crop Y * susceptiblePest Y -
        p.φ * p.α * crop Y * infectedPest Y) +
      (p.c₁ * p.α * crop Y * susceptiblePest Y - p.lmb * susceptiblePest Y * biopesticide Y -
        p.d * susceptiblePest Y - p.m₁ * chemPesticide Y * susceptiblePest Y) +
      (p.c₂ * p.φ * p.α * crop Y * infectedPest Y + p.lmb * susceptiblePest Y * biopesticide Y -
        (p.d + p.δ) * infectedPest Y - p.m₂ * chemPesticide Y * infectedPest Y) +
      p.d * (C * crop Y + susceptiblePest Y + infectedPest Y) =
      C * (p.r + p.d) * crop Y - C * p.r * crop Y * (crop Y / p.k) -
        (C - p.c₁) * p.α * crop Y * susceptiblePest Y -
        (C - p.c₂) * p.φ * p.α * crop Y * infectedPest Y -
        p.δ * infectedPest Y - p.m₁ * chemPesticide Y * susceptiblePest Y -
        p.m₂ * chemPesticide Y * infectedPest Y := by
    ring
  linarith

private theorem impulsive_dissipation_const_le {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    {L : State → ℝ} (hL_cont : Continuous L) (hL_add : ∀ Y Z, L (Y + Z) = L Y + L Z)
    (hL_deriv : ∀ {f : ℝ → State} {f' : State} {r : ℝ},
      HasDerivAt f f' r → HasDerivAt (fun u ↦ L (f u)) (L f') r)
    (hL₀ : 0 ≤ L X₀) {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hdiss : ∀ r > 0, r ∉ p.impulseSet → L (p.ipmDrift (X r)) + m * L (X r) ≤ K)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1))) :
    L (X t) ≤ L X₀ + K / m +
      Real.exp (-m * t) * ∑ i ∈ Finset.range k,
        Real.exp (m * p.impulseTime (i + 1)) * L (p.impulseJump (p.impulseTime (i + 1))) := by
  have ht_pos : 0 < t := (p.impulseTime_nonneg hp k).trans_lt ht.1
  have hexp_le : Real.exp (-m * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-m * t) := Real.exp_pos _
  have h1 : L X₀ * Real.exp (-m * t) ≤ L X₀ := mul_le_of_le_one_right hL₀ hexp_le
  have h2 : (K / m) * (1 - Real.exp (-m * t)) ≤ K / m :=
    mul_le_of_le_one_right (div_nonneg hK hm.le) (by linarith)
  have hd := impulsive_linear_dissipation_le hp hX hL_cont hL_add hL_deriv hm hdiss ht
  linarith

/-- Unconditional global coordinatewise boundedness for any nonnegative trajectory solving
`IsSolutionFrom X₀ X` under `IPMParams.HasStandingAssumptions`. -/
theorem exists_pos_bound_of_isSolutionFrom {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) :
    ∃ M > 0, ∀ t > 0, crop (X t) ≤ M ∧ susceptiblePest (X t) ≤ M ∧
      infectedPest (X t) ≤ M ∧ biopesticide (X t) ≤ M ∧ chemPesticide (X t) ≤ M := by
  classical
  rcases mem_nonnegOrthant_iff.mp hX₀ with ⟨_, _, _, hv₀, hs₀⟩
  -- Step 1: Global logistic bound on `crop`
  let Bx : ℝ := max (crop X₀) p.k
  have hBx_pos : 0 < Bx := hp.k_pos.trans_le (le_max_right _ _)
  -- Step 2: Weighted crop-pest Lyapunov bound on `susceptiblePest` and `infectedPest`
  let C : ℝ := max p.c₁ p.c₂
  have hC_nonneg : 0 ≤ C := hp.c₁_nonneg.trans (le_max_left _ _)
  let Kw : ℝ := C * (p.r + p.d) * Bx
  have hKw_nonneg : 0 ≤ Kw :=
    mul_nonneg (mul_nonneg hC_nonneg (add_pos hp.r_pos hp.d_pos).le) hBx_pos.le
  let Bw : ℝ := pestCropLyapunov p X₀ + Kw / p.d
  have hBw_nonneg : 0 ≤ Bw :=
    add_nonneg (pestCropLyapunov_nonneg hp hX₀) (div_nonneg hKw_nonneg hp.d_nonneg)
  have hw_le : ∀ t > 0, pestCropLyapunov p (X t) ≤ Bw := by
    intro t ht
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
    have hd := impulsive_dissipation_const_le hp hX (continuous_pestCropLyapunov p)
      (pestCropLyapunov_add p) (hasDerivAt_pestCropLyapunov p) (pestCropLyapunov_nonneg hp hX₀)
      hp.d_pos hKw_nonneg
      (fun r hr _ ↦ pestCropLyapunov_ipmDrift_add_mul_le hp
        (hX.mem_nonnegOrthant hp hX₀ hr) (hX.crop_le_max hp hX₀ hr)) hk
    simp only [pestCropLyapunov_impulseJump, mul_zero, Finset.sum_const_zero] at hd
    dsimp only [Bw]; linarith
  have hyz_le : ∀ t > 0, susceptiblePest (X t) ≤ Bw ∧ infectedPest (X t) ≤ Bw := by
    intro t ht
    rcases mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht) with ⟨hx, hy, hz, -, -⟩
    have hCx : 0 ≤ C * crop (X t) := mul_nonneg hC_nonneg hx
    have hwt := hw_le t ht
    dsimp only [pestCropLyapunov] at hwt
    exact ⟨by dsimp only [C] at hCx; linarith, by dsimp only [C] at hCx; linarith⟩
  -- Step 3: Impulsive linear dissipation bound on `biopesticide`
  let Kv : ℝ := p.θ * (p.d + p.δ) * Bw
  have hKv_nonneg : 0 ≤ Kv :=
    mul_nonneg (mul_nonneg hp.θ_nonneg hp.d_add_δ_nonneg) hBw_nonneg
  let Bv : ℝ := biopesticide X₀ + Kv / p.γ +
    p.vᵢ * Real.exp (p.γ * p.τ₁) / (Real.exp (p.γ * p.τ₁) - 1)
  have hBv_nonneg : 0 ≤ Bv := by
    have hexp₁ : 0 < Real.exp (p.γ * p.τ₁) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hp.γ_pos hp.τ₁_pos))
    exact add_nonneg (add_nonneg hv₀ (div_nonneg hKv_nonneg hp.γ_nonneg))
      (div_nonneg (mul_nonneg hp.vᵢ_nonneg (Real.exp_pos _).le) hexp₁.le)
  have hv_le : ∀ t > 0, biopesticide (X t) ≤ Bv := by
    intro t ht
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
    have hd := impulsive_dissipation_const_le hp hX continuous_biopesticide biopesticide_add
      (fun hf ↦ (hasDerivAt_state_iff.mp hf).2.2.2.1) hv₀ hp.γ_pos hKv_nonneg
      (fun r hr _ ↦ by
        rw [biopesticide_ipmDrift]
        have hz_r := (hyz_le r hr).2
        have hcoeff : 0 ≤ p.θ * (p.d + p.δ) := mul_nonneg hp.θ_nonneg hp.d_add_δ_nonneg
        have hprod : p.θ * (p.d + p.δ) * infectedPest (X r) ≤ Kv :=
          mul_le_mul_of_nonneg_left hz_r hcoeff
        linarith) hk
    have hsum_eq : (∑ i ∈ Finset.range k,
        Real.exp (p.γ * p.impulseTime (i + 1)) *
          biopesticide (p.impulseJump (p.impulseTime (i + 1)))) =
        p.vᵢ * ∑ i ∈ Finset.range k,
          if p.impulseTime (i + 1) ∈ p.bioImpulseSet then
            Real.exp (p.γ * p.impulseTime (i + 1)) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [biopesticide_impulseJump]; split_ifs <;> ring
    have hbio_le := mul_le_mul_of_nonneg_left
      (sum_exp_impulseTime_le hp hp.τ₁_pos hp.γ_pos hk.1) hp.vᵢ_nonneg
    have hdisc : Real.exp (-p.γ * t) * (∑ i ∈ Finset.range k,
        Real.exp (p.γ * p.impulseTime (i + 1)) *
          biopesticide (p.impulseJump (p.impulseTime (i + 1)))) ≤
        p.vᵢ * Real.exp (p.γ * p.τ₁) / (Real.exp (p.γ * p.τ₁) - 1) := by
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hbio_le (Real.exp_pos (-p.γ * t)).le
      have hexp_cancel : Real.exp (-p.γ * t) * Real.exp (p.γ * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-p.γ * t) * (p.vᵢ * ∑ i ∈ Finset.range k,
            if p.impulseTime (i + 1) ∈ p.bioImpulseSet then
              Real.exp (p.γ * p.impulseTime (i + 1)) else 0)
        _ ≤ Real.exp (-p.γ * t) *
            (p.vᵢ * (Real.exp (p.γ * t) * (Real.exp (p.γ * p.τ₁) / (Real.exp (p.γ * p.τ₁) - 1)))) :=
            hmul
        _ = (Real.exp (-p.γ * t) * Real.exp (p.γ * t)) *
            (p.vᵢ * Real.exp (p.γ * p.τ₁) / (Real.exp (p.γ * p.τ₁) - 1)) := by ring
        _ = p.vᵢ * Real.exp (p.γ * p.τ₁) / (Real.exp (p.γ * p.τ₁) - 1) := by
            rw [hexp_cancel, one_mul]
    dsimp only [Bv]; linarith
  -- Step 4: Impulsive linear dissipation bound on `chemPesticide`
  let Bs : ℝ := chemPesticide X₀ +
    p.sᵢ * Real.exp (p.μ * p.τ₂) / (Real.exp (p.μ * p.τ₂) - 1)
  have hBs_nonneg : 0 ≤ Bs := by
    have hexp₂ : 0 < Real.exp (p.μ * p.τ₂) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hp.μ_pos hp.τ₂_pos))
    exact add_nonneg hs₀ (div_nonneg (mul_nonneg hp.sᵢ_nonneg (Real.exp_pos _).le) hexp₂.le)
  have hs_le : ∀ t > 0, chemPesticide (X t) ≤ Bs := by
    intro t ht
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
    have hd := impulsive_dissipation_const_le hp hX continuous_chemPesticide chemPesticide_add
      (fun hf ↦ (hasDerivAt_state_iff.mp hf).2.2.2.2) hs₀ hp.μ_pos le_rfl
      (fun r _ _ ↦ by rw [chemPesticide_ipmDrift]; linarith) hk
    have hsum_eq : (∑ i ∈ Finset.range k,
        Real.exp (p.μ * p.impulseTime (i + 1)) *
          chemPesticide (p.impulseJump (p.impulseTime (i + 1)))) =
        p.sᵢ * ∑ i ∈ Finset.range k,
          if p.impulseTime (i + 1) ∈ p.chemImpulseSet then
            Real.exp (p.μ * p.impulseTime (i + 1)) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [chemPesticide_impulseJump]; split_ifs <;> ring
    have hchem_le := mul_le_mul_of_nonneg_left
      (sum_exp_impulseTime_le hp hp.τ₂_pos hp.μ_pos hk.1) hp.sᵢ_nonneg
    have hdisc : Real.exp (-p.μ * t) * (∑ i ∈ Finset.range k,
        Real.exp (p.μ * p.impulseTime (i + 1)) *
          chemPesticide (p.impulseJump (p.impulseTime (i + 1)))) ≤
        p.sᵢ * Real.exp (p.μ * p.τ₂) / (Real.exp (p.μ * p.τ₂) - 1) := by
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hchem_le (Real.exp_pos (-p.μ * t)).le
      have hexp_cancel : Real.exp (-p.μ * t) * Real.exp (p.μ * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-p.μ * t) * (p.sᵢ * ∑ i ∈ Finset.range k,
            if p.impulseTime (i + 1) ∈ p.chemImpulseSet then
              Real.exp (p.μ * p.impulseTime (i + 1)) else 0)
        _ ≤ Real.exp (-p.μ * t) *
            (p.sᵢ * (Real.exp (p.μ * t) * (Real.exp (p.μ * p.τ₂) / (Real.exp (p.μ * p.τ₂) - 1)))) :=
            hmul
        _ = (Real.exp (-p.μ * t) * Real.exp (p.μ * t)) *
            (p.sᵢ * Real.exp (p.μ * p.τ₂) / (Real.exp (p.μ * p.τ₂) - 1)) := by ring
        _ = p.sᵢ * Real.exp (p.μ * p.τ₂) / (Real.exp (p.μ * p.τ₂) - 1) := by
            rw [hexp_cancel, one_mul]
    rw [zero_div, add_zero] at hd
    dsimp only [Bs]; linarith
  -- Step 5: Combine all five compartment bounds into `M > 0`
  let M : ℝ := Bx + Bw + Bv + Bs
  refine ⟨M, by dsimp only [M]; linarith, fun t ht ↦ ?_⟩
  have hx_t : crop (X t) ≤ Bx := hX.crop_le_max hp hX₀ ht
  obtain ⟨hy_t, hz_t⟩ := hyz_le t ht
  have hv_t := hv_le t ht
  have hs_t := hs_le t ht
  dsimp only [M]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Unconditional global coordinatewise boundedness for any nonnegative trajectory solving
`IsSolution X` under `IPMParams.HasStandingAssumptions`. -/
theorem exists_pos_bound_of_isSolution {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X : ℝ → State} (hX : p.IsSolution X)
    (hnonneg : ∀ t > 0, X t ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ M > 0, ∀ t > 0, crop (X t) ≤ M ∧ susceptiblePest (X t) ≤ M ∧
      infectedPest (X t) ≤ M ∧ biopesticide (X t) ≤ M ∧ chemPesticide (X t) ≤ M := by
  rcases p.isSolution_iff.mp hX with ⟨X₀, hX₀_sol⟩
  have hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    (hX₀_sol.mem_nonnegOrthant_iff_forall_pos hp).mpr hnonneg
  exact p.exists_pos_bound_of_isSolutionFrom hp hX₀ hX₀_sol

end IPMParams

end Papers.arxiv_2304_13548
