module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.GaussianInitialData

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Periodic Shifts, Weak Cluster Points, and Microcanonical Equilibrium Measures

Formalization of finite-box torus translations `torusShift`, periodic measure embeddings
`embedMeasure`, weak cluster-point passage of uniform single-site moment bounds, microcanonical
equilibrium measures (`Definition 7.4`), uniform-in-`L` fourth-moment estimates, non-vacuity Dirac
witnesses, and the microcanonical part of `Theorem 7.3(2)` on `ℤ` under standard Lean axioms.

## Source correspondence

* `arXiv:2303.06325v1`, Section 7 (`sec:random-initial-data`), lines 925–945 and 972–996:
  Definition 7.4 (`eq:def-microcanonical-finite`), uniform fourth-moment estimates for finite-box
  microcanonical measures, and `Theorem 7.3(2)` (`thm:almost-sure-initial-data`).

## Formalization Notes

* `L980`: the source formula omits the factor `lam / 2` in `H_L(ψ)`; the formalization uses the
  exact `finiteHamiltonian` (`H_L`) from `L263` (`Defs.lean`).
* `L925–933, L996`: uniform fourth-moment bounds (`ξ < 4`) yield `X_{1/2 - c}` almost surely for
  every `c ∈ (0, 1/4)`, which includes arbitrarily small `c > 0`.
-/

public section

open scoped BigOperators ComplexConjugate ENNReal NNReal Topology
open Complex Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Periodic lattice shifts, embedded probability measures, and weak cluster points -/

/-- Spatial translation `(τ_a ψ)(x) = ψ(x + a)` on finite-box periodic configurations
`ψ : Λ_L → ℂ`. -/
def torusShift {d L : ℕ} (a : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    PeriodicBox d L → ℂ :=
  fun x ↦ ψ (x + a)

theorem torusShift_def {d L : ℕ} (a : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    torusShift a ψ = fun x ↦ ψ (x + a) := by rfl

@[simp]
theorem torusShift_apply {d L : ℕ} (a : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ)
    (x : PeriodicBox d L) :
    torusShift a ψ x = ψ (x + a) := by rfl

@[simp]
theorem torusShift_zero {d L : ℕ} (ψ : PeriodicBox d L → ℂ) :
    torusShift (0 : PeriodicBox d L) ψ = ψ := by ext x; simp

theorem torusShift_comp {d L : ℕ} (a b : PeriodicBox d L) :
    torusShift a ∘ torusShift b = torusShift (a + b) := by ext ψ x; simp [add_assoc]

theorem continuous_torusShift {d L : ℕ} (a : PeriodicBox d L) : Continuous (torusShift a) :=
  continuous_pi fun x ↦ continuous_apply (x + a)

theorem measurable_torusShift {d L : ℕ} (a : PeriodicBox d L) : Measurable (torusShift a) :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (x + a)

/-- Measurable equivalence implementing the spatial translation `torusShift a` on `Λ_L → ℂ`. -/
noncomputable def torusShiftEquiv {d L : ℕ} (a : PeriodicBox d L) :
    (PeriodicBox d L → ℂ) ≃ᵐ (PeriodicBox d L → ℂ) :=
  MeasurableEquiv.piCongrLeft (fun _ : PeriodicBox d L ↦ ℂ) (Equiv.addRight a).symm

@[simp]
theorem coe_torusShiftEquiv {d L : ℕ} (a : PeriodicBox d L) :
    (torusShiftEquiv a : (PeriodicBox d L → ℂ) → (PeriodicBox d L → ℂ)) = torusShift a := by
  ext ψ x; simp [torusShiftEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

theorem measurePreserving_torusShiftEquiv {d L : ℕ} (a : PeriodicBox d L) :
    MeasurePreserving (torusShiftEquiv a) (volume : Measure (PeriodicBox d L → ℂ)) volume :=
  volume_measurePreserving_piCongrLeft (fun _ : PeriodicBox d L ↦ ℂ) (Equiv.addRight a).symm

theorem finiteParticleNumber_torusShift {d L : ℕ} (a : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    finiteParticleNumber (torusShift a ψ) = finiteParticleNumber ψ := by
  simp only [finiteParticleNumber_apply, torusShift_apply]
  exact Equiv.sum_comp (Equiv.addRight a) fun x ↦ ‖ψ x‖ ^ 2

@[simp]
theorem finiteHamiltonian_torusShift {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (a : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    finiteHamiltonian α lam L (torusShift a ψ) = finiteHamiltonian α lam L ψ := by
  simp only [finiteHamiltonian_def, torusShift_apply]
  congr 1
  · calc ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * (ψ (x + a) * conj (ψ (y + a))).re
        = ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L ((x + a) - (y + a)) * (ψ (x + a) * conj (ψ (y + a))).re :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            rw [show (x + a) - (y + a) = x - y by abel]
      _ = ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L ((x + a) - y) * (ψ (x + a) * conj (ψ y)).re :=
          Finset.sum_congr rfl fun x _ ↦ Equiv.sum_comp (Equiv.addRight a)
            fun y ↦ periodicHopping α L ((x + a) - y) * (ψ (x + a) * conj (ψ y)).re
      _ = ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re :=
          Equiv.sum_comp (Equiv.addRight a) fun x ↦
            ∑ y : PeriodicBox d L, periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re
  · congr 1; exact Equiv.sum_comp (Equiv.addRight a) fun x ↦ ‖ψ x‖ ^ 4

/-- A measure `μL` on `Λ_L → ℂ` is torus translation-invariant if its pushforward under every
finite-box lattice shift `torusShift a` equals `μL`. -/
def IsTorusTranslationInvariant {d L : ℕ} (μL : Measure (PeriodicBox d L → ℂ)) : Prop :=
  ∀ a : PeriodicBox d L, μL.map (torusShift a) = μL

@[simp]
theorem isTorusTranslationInvariant_iff {d L : ℕ} (μL : Measure (PeriodicBox d L → ℂ)) :
    IsTorusTranslationInvariant μL ↔ ∀ a : PeriodicBox d L, μL.map (torusShift a) = μL := by
  rfl

theorem IsTorusTranslationInvariant.map_eval_eq {d L : ℕ}
    {μL : Measure (PeriodicBox d L → ℂ)} (htrans : IsTorusTranslationInvariant μL)
    (x : PeriodicBox d L) :
    μL.map (fun ψ ↦ ψ x) = μL.map (fun ψ ↦ ψ 0) := by
  have hcomp : ((fun ψ : PeriodicBox d L → ℂ ↦ ψ 0) ∘ torusShift x) = fun ψ ↦ ψ x := by
    ext ψ; simp
  rw [← hcomp, ← Measure.map_map (measurable_pi_apply 0) (measurable_torusShift x), htrans x]

theorem IsTorusTranslationInvariant.integral_eval_eq {d L : ℕ}
    {μL : Measure (PeriodicBox d L → ℂ)} (htrans : IsTorusTranslationInvariant μL)
    {f : ℂ → ℝ} (hf : StronglyMeasurable f) (x : PeriodicBox d L) :
    (∫ ψ, f (ψ x) ∂μL) = ∫ ψ, f (ψ 0) ∂μL := by
  rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply x) hf, htrans.map_eval_eq x,
    integral_map_of_stronglyMeasurable (measurable_pi_apply (0 : PeriodicBox d L)) hf]

theorem continuous_embedPeriodic (d L : ℕ) : Continuous (embedPeriodic d L) := by
  rw [show embedPeriodic d L = fun ψ x ↦ ψ (torusProj L x) from funext (embedPeriodic_def d L)]
  exact continuous_pi fun x ↦ continuous_apply (torusProj L x)

theorem measurable_embedPeriodic (d L : ℕ) : Measurable (embedPeriodic d L) :=
  (continuous_embedPeriodic d L).measurable

/-- Pushforward of a finite-box probability measure on `Λ_L → ℂ` to a `(2L + 1)`-periodic
probability measure on `ℤ^d → ℂ` via `embedPeriodic d L`. -/
noncomputable def embedMeasure (d L : ℕ) (μL : ProbabilityMeasure (PeriodicBox d L → ℂ)) :
    ProbabilityMeasure ((Fin d → ℤ) → ℂ) :=
  μL.map (embedPeriodic d L)

theorem embedMeasure_def (d L : ℕ) (μL : ProbabilityMeasure (PeriodicBox d L → ℂ)) :
    embedMeasure d L μL = μL.map (embedPeriodic d L) := by rfl

@[simp]
theorem coe_embedMeasure (d L : ℕ) (μL : ProbabilityMeasure (PeriodicBox d L → ℂ)) :
    (embedMeasure d L μL : Measure ((Fin d → ℤ) → ℂ)) =
      (μL : Measure (PeriodicBox d L → ℂ)).map (embedPeriodic d L) := by rfl

/-- Weak accumulation point of a sequence of probability measures on `ℂ^{ℤ^d}` with respect to the
weak topology on `ProbabilityMeasure ((Fin d → ℤ) → ℂ)`. -/
def IsWeakClusterPoint {d : ℕ} (μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ))
    (seq : ℕ → ProbabilityMeasure ((Fin d → ℤ) → ℂ)) : Prop :=
  MapClusterPt μ atTop seq

@[simp]
theorem isWeakClusterPoint_iff {d : ℕ} (μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ))
    (seq : ℕ → ProbabilityMeasure ((Fin d → ℤ) → ℂ)) :
    IsWeakClusterPoint μ seq ↔ MapClusterPt μ atTop seq := by rfl

/-- Uniform single-site `L^p` moment bounds along a sequence of probability measures pass to any
weak cluster point `μ` on `ℂ^{ℤ^d}`. -/
theorem uniform_moment_of_mapClusterPt {d : ℕ}
    {μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)}
    {seq : ℕ → ProbabilityMeasure ((Fin d → ℤ) → ℂ)}
    (hclust : MapClusterPt μ atTop seq) {p C : ℝ} (hp : 0 ≤ p)
    (hmom : ∀ᶠ L in atTop,
      (∀ x : Fin d → ℤ,
        Integrable (fun ψ : (Fin d → ℤ) → ℂ ↦ ‖ψ x‖ ^ p) (seq L).toMeasure) ∧
      (∀ x : Fin d → ℤ,
        (∫ ψ : (Fin d → ℤ) → ℂ, ‖ψ x‖ ^ p ∂(seq L).toMeasure) ≤ C)) :
    HasUniformMomentBound p μ.toMeasure ∧
      ∀ x : Fin d → ℤ, (∫ ψ : (Fin d → ℤ) → ℂ, ‖ψ x‖ ^ p ∂μ.toMeasure) ≤ C := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hmom
  have hC_nn : 0 ≤ C := (integral_nonneg fun ψ ↦
    Real.rpow_nonneg (norm_nonneg (ψ 0)) p).trans ((hL₀ L₀ le_rfl).2 0)
  have hsite : ∀ x : Fin d → ℤ,
      Integrable (fun ψ : (Fin d → ℤ) → ℂ ↦ ‖ψ x‖ ^ p) μ.toMeasure ∧
        (∫ ψ : (Fin d → ℤ) → ℂ, ‖ψ x‖ ^ p ∂μ.toMeasure) ≤ C := fun x ↦ by
    let trunc : ℕ → BoundedContinuousFunction ((Fin d → ℤ) → ℂ) ℝ := fun M ↦
      { toFun := fun ψ : (Fin d → ℤ) → ℂ ↦ min (‖ψ x‖ ^ p) (M : ℝ)
        continuous_toFun := (((continuous_apply (A := fun _ : Fin d → ℤ ↦ ℂ) x).norm.rpow_const
          fun _ ↦ Or.inr hp).min continuous_const)
        map_bounded' := ⟨(M : ℝ) + (M : ℝ), fun ψ₁ ψ₂ ↦ by
          have hb : ∀ ψ : (Fin d → ℤ) → ℂ, ‖min (‖ψ x‖ ^ p) (M : ℝ)‖ ≤ (M : ℝ) := fun ψ ↦ by
            have hnn : 0 ≤ min (‖ψ x‖ ^ p) (M : ℝ) :=
              le_min (Real.rpow_nonneg (norm_nonneg _) p) (Nat.cast_nonneg M)
            rw [Real.norm_of_nonneg hnn]
            exact min_le_right _ _
          exact (dist_le_norm_add_norm _ _).trans (add_le_add (hb ψ₁) (hb ψ₂))⟩ }
    have htrunc_le : ∀ M : ℕ, ∫ ψ, trunc M ψ ∂μ.toMeasure ≤ C := fun M ↦ by
      let evalM : ProbabilityMeasure ((Fin d → ℤ) → ℂ) → ℝ := fun ν ↦ ∫ ψ, trunc M ψ ∂ν.toMeasure
      have hclust_eval : MapClusterPt (evalM μ) atTop (fun L ↦ evalM (seq L)) := by
        rw [mapClusterPt_def] at hclust ⊢
        change ClusterPt (evalM μ) (Filter.map (evalM ∘ seq) atTop)
        rw [← Filter.map_map]
        exact hclust.map
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (trunc M)).continuousAt
          tendsto_map
      have hev_le : ∀ᶠ L in atTop, evalM (seq L) ≤ C := eventually_atTop.mpr ⟨L₀, fun L hL ↦
        (integral_mono ((trunc M).integrable (seq L).toMeasure)
          ((hL₀ L hL).1 x) fun ψ ↦ min_le_left _ _).trans ((hL₀ L hL).2 x)⟩
      have hmem : evalM μ ∈ closure (Iic C) := mem_closure_iff_clusterPt.mpr
        ((mapClusterPt_def.mp hclust_eval).mono (le_principal_iff.mpr (eventually_map.mpr hev_le)))
      rwa [isClosed_Iic.closure_eq] at hmem
    have hmeas_f : ∀ M : ℕ, Measurable fun ψ : (Fin d → ℤ) → ℂ ↦ ENNReal.ofReal (trunc M ψ) :=
      fun M ↦ ENNReal.measurable_ofReal.comp (trunc M).continuous.measurable
    have hmono : Monotone fun (M : ℕ) (ψ : (Fin d → ℤ) → ℂ) ↦ ENNReal.ofReal (trunc M ψ) :=
      fun _ _ hM ψ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hM))
    have hsup : (fun ψ ↦ ⨆ M : ℕ, ENNReal.ofReal (trunc M ψ)) =
        fun ψ ↦ ENNReal.ofReal (‖ψ x‖ ^ p) := by
      ext ψ; refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (‖ψ x‖ ^ p)
      exact (congrArg ENNReal.ofReal (min_eq_left hM).symm).le.trans
        (le_iSup (fun N ↦ ENNReal.ofReal (trunc N ψ)) M)
    have hlint_le : (∫⁻ ψ, ENNReal.ofReal (‖ψ x‖ ^ p) ∂μ.toMeasure) ≤ ENNReal.ofReal C := by
      rw [← hsup, lintegral_iSup hmeas_f hmono]
      refine iSup_le fun M ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((trunc M).integrable _)
        (Filter.Eventually.of_forall fun ψ ↦
          le_min (Real.rpow_nonneg (norm_nonneg _) p) (Nat.cast_nonneg M))]
      exact ENNReal.ofReal_le_ofReal (htrunc_le M)
    have hint_mu : Integrable (fun ψ : (Fin d → ℤ) → ℂ ↦ ‖ψ x‖ ^ p) μ.toMeasure := by
      refine ⟨((continuous_apply (A := fun _ : Fin d → ℤ ↦ ℂ) x).norm.rpow_const
        fun _ ↦ Or.inr hp).aestronglyMeasurable, ?_⟩
      change (∫⁻ ψ : (Fin d → ℤ) → ℂ, ‖‖ψ x‖ ^ p‖ₑ ∂μ.toMeasure) < ⊤
      rw [show (fun ψ : (Fin d → ℤ) → ℂ ↦ ‖‖ψ x‖ ^ p‖ₑ) = fun ψ ↦ ENNReal.ofReal (‖ψ x‖ ^ p)
        from funext fun ψ ↦ Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_mu, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hC_nn, ofReal_integral_eq_lintegral_ofReal hint_mu
      (Filter.Eventually.of_forall fun ψ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact hlint_le
  exact ⟨(hasUniformMomentBound_iff_exists_le p μ.toMeasure).mpr
    ⟨C, fun x ↦ (hsite x).1, fun x ↦ (hsite x).2⟩, fun x ↦ (hsite x).2⟩

/-! ### Microcanonical measures (`Definition 7.4` and `Theorem 7.3(2)`) -/

/-- Finite-box microcanonical probability measure (`Definition 7.4`) on `Λ_L → ℂ`: a
torus-translation-invariant probability measure concentrated on the particle-number and energy shell
`N_L(ψ) = ρ_N (2L + 1)^d` and `H_L(ψ) = ρ_E (2L + 1)^d`. -/
def IsFiniteMicrocanonicalMeasure {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ρE ρN : ℝ) (μL : Measure (PeriodicBox d L → ℂ)) : Prop :=
  IsProbabilityMeasure μL ∧ IsTorusTranslationInvariant μL ∧
    ∀ᵐ ψ ∂μL, finiteParticleNumber ψ = ρN * ((2 * L + 1 : ℝ) ^ d) ∧
      finiteHamiltonian α lam L ψ = ρE * ((2 * L + 1 : ℝ) ^ d)

@[simp]
theorem isFiniteMicrocanonicalMeasure_iff {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ρE ρN : ℝ) (μL : Measure (PeriodicBox d L → ℂ)) :
    IsFiniteMicrocanonicalMeasure α lam L ρE ρN μL ↔
      IsProbabilityMeasure μL ∧ IsTorusTranslationInvariant μL ∧
        ∀ᵐ ψ ∂μL, finiteParticleNumber ψ = ρN * ((2 * L + 1 : ℝ) ^ d) ∧
          finiteHamiltonian α lam L ψ = ρE * ((2 * L + 1 : ℝ) ^ d) := by rfl

/-- Infinite-lattice microcanonical measure (`Definition 7.4`) on `ℂ^{ℤ^d}`: a weak cluster point
of periodic extensions of finite-box microcanonical probability measures at densities `(ρ_E, ρ_N)`
for all sufficiently large box sizes `L ≥ L₀`. -/
def IsMicrocanonicalMeasure {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam ρE ρN : ℝ)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)) : Prop :=
  ∃ seq : ∀ L : ℕ, ProbabilityMeasure (PeriodicBox d L → ℂ),
    (∃ L₀ : ℕ, ∀ L ≥ L₀, IsFiniteMicrocanonicalMeasure α lam L ρE ρN (seq L).toMeasure) ∧
    MapClusterPt μ atTop (fun L ↦ embedMeasure d L (seq L))

@[simp]
theorem isMicrocanonicalMeasure_iff {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam ρE ρN : ℝ)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)) :
    IsMicrocanonicalMeasure α lam ρE ρN μ ↔
      ∃ seq : ∀ L : ℕ, ProbabilityMeasure (PeriodicBox d L → ℂ),
        (∃ L₀ : ℕ, ∀ L ≥ L₀, IsFiniteMicrocanonicalMeasure α lam L ρE ρN (seq L).toMeasure) ∧
        MapClusterPt μ atTop (fun L ↦ embedMeasure d L (seq L)) := by rfl

theorem sum_abs_periodicHopping_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (L : ℕ) :
    (∑ z : PeriodicBox d L, |periodicHopping α L z|) ≤ ∑ w ∈ latticeBall d 0 ℓ, |α w| := by
  classical
  let s := Finset.univ.filter fun z : PeriodicBox d L ↦ torusEmbed z ∈ latticeBall d 0 ℓ
  have hsub : s.image (torusEmbed (d := d) (L := L)) ⊆ latticeBall d 0 ℓ := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩; exact (Finset.mem_filter.mp hz).2
  have hfilter : (∑ z : PeriodicBox d L, |periodicHopping α L z|) =
      ∑ z ∈ s, |α (torusEmbed z)| := by
    simp only [periodicHopping_apply]
    refine (Finset.sum_filter_of_ne (p := fun z : PeriodicBox d L ↦
      torusEmbed z ∈ latticeBall d 0 ℓ) fun z _ hne ↦ ?_).symm
    by_contra hnot
    rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg, not_le] at hnot
    exact hne (by simp [(hasInteractionRange_iff ℓ α).mp hα (torusEmbed z) hnot])
  have himg := Finset.sum_image (f := fun w : Fin d → ℤ ↦ |α w|) (s := s)
    fun z₁ _ z₂ _ h ↦ torusEmbed_injective d L h
  rw [hfilter, ← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

/-- Quadratic hopping form bound
`|∑_{x, y ∈ Λ_L} α_L(x - y) Re(ψ(x) conj(ψ(y)))| ≤ (∑_{|z|_∞ ≤ ℓ} |α(z)|) N_L(ψ)`
uniformly in the box size `L`. -/
theorem abs_periodicHopping_quad_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (L : ℕ) (ψ : PeriodicBox d L → ℂ) :
    |∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
      periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re| ≤
      (∑ w ∈ latticeBall d 0 ℓ, |α w|) * finiteParticleNumber ψ := by
  let L1 : ℝ := ∑ w ∈ latticeBall d 0 ℓ, |α w|
  have hterm : ∀ x y : PeriodicBox d L,
      |periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re| ≤
        |periodicHopping α L (x - y)| * (‖ψ x‖ ^ 2 / 2) +
          |periodicHopping α L (x - y)| * (‖ψ y‖ ^ 2 / 2) := fun x y ↦ by
    have hre : |(ψ x * conj (ψ y)).re| ≤ ‖ψ x‖ * ‖ψ y‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj])
    rw [abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (hre.trans (by nlinarith [sq_nonneg (‖ψ x‖ - ‖ψ y‖)])) (abs_nonneg _)
  have hsum1 :
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        |periodicHopping α L (x - y)| * (‖ψ x‖ ^ 2 / 2)) ≤ (L1 / 2) * finiteParticleNumber ψ := by
    have hrow : ∀ x : PeriodicBox d L,
        (∑ y : PeriodicBox d L, |periodicHopping α L (x - y)| * (‖ψ x‖ ^ 2 / 2)) ≤
          L1 * (‖ψ x‖ ^ 2 / 2) := fun x ↦ by
      have hsub : (∑ y : PeriodicBox d L, |periodicHopping α L (x - y)|) =
          ∑ z : PeriodicBox d L, |periodicHopping α L z| := by
        simpa [Equiv.subLeft_apply] using
          Equiv.sum_comp (Equiv.subLeft x) fun z ↦ |periodicHopping α L z|
      rw [← Finset.sum_mul, hsub]
      exact mul_le_mul_of_nonneg_right (sum_abs_periodicHopping_le hα L) (by positivity)
    refine (Finset.sum_le_sum fun x _ ↦ hrow x).trans_eq ?_
    rw [← Finset.mul_sum, finiteParticleNumber_apply]
    simp [← Finset.sum_div, mul_div_assoc', div_mul_eq_mul_div]
  have hsum2 :
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        |periodicHopping α L (x - y)| * (‖ψ y‖ ^ 2 / 2)) ≤ (L1 / 2) * finiteParticleNumber ψ := by
    rw [Finset.sum_comm]
    have hcol : ∀ y : PeriodicBox d L,
        (∑ x : PeriodicBox d L, |periodicHopping α L (x - y)| * (‖ψ y‖ ^ 2 / 2)) ≤
          L1 * (‖ψ y‖ ^ 2 / 2) := fun y ↦ by
      have hsub : (∑ x : PeriodicBox d L, |periodicHopping α L (x - y)|) =
          ∑ z : PeriodicBox d L, |periodicHopping α L z| := by
        simpa [Equiv.subRight_apply] using
          Equiv.sum_comp (Equiv.subRight y) fun z ↦ |periodicHopping α L z|
      rw [← Finset.sum_mul, hsub]
      exact mul_le_mul_of_nonneg_right (sum_abs_periodicHopping_le hα L) (by positivity)
    refine (Finset.sum_le_sum fun y _ ↦ hcol y).trans_eq ?_
    rw [← Finset.mul_sum, finiteParticleNumber_apply]
    simp [← Finset.sum_div, mul_div_assoc', div_mul_eq_mul_div]
  calc |∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
          periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re|
      ≤ ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
          |periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
          (|periodicHopping α L (x - y)| * (‖ψ x‖ ^ 2 / 2) +
            |periodicHopping α L (x - y)| * (‖ψ y‖ ^ 2 / 2)) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y
    _ = (∑ x, ∑ y, |periodicHopping α L (x - y)| * (‖ψ x‖ ^ 2 / 2)) +
          ∑ x, ∑ y, |periodicHopping α L (x - y)| * (‖ψ y‖ ^ 2 / 2) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ (L1 / 2) * finiteParticleNumber ψ + (L1 / 2) * finiteParticleNumber ψ :=
        add_le_add hsum1 hsum2
    _ = L1 * finiteParticleNumber ψ := by ring

/-- Uniform-in-`L` fourth-moment estimate for finite-box microcanonical measures: for `λ > 0`
and finite-range `α`, every single-site fourth moment is bounded by
`2 (ρ_E + (∑_{|z|_∞ ≤ ℓ} |α(z)|) ρ_N) / λ`. -/
theorem finite_microcanonical_fourth_moment_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hα_range : HasInteractionRange ℓ α)
    {L : ℕ} {ρE ρN : ℝ} {μL : Measure (PeriodicBox d L → ℂ)}
    (hmicro : IsFiniteMicrocanonicalMeasure α lam L ρE ρN μL) (x : PeriodicBox d L) :
    Integrable (fun ψ ↦ ‖ψ x‖ ^ 4) μL ∧
      (∫ ψ, ‖ψ x‖ ^ 4 ∂μL) ≤
        2 * (ρE + (∑ w ∈ latticeBall d 0 ℓ, |α w|) * ρN) / lam := by
  rcases hmicro with ⟨hprob, htrans, hae⟩
  let L1 : ℝ := ∑ w ∈ latticeBall d 0 ℓ, |α w|
  let V : ℝ := (2 * L + 1 : ℝ) ^ d
  have hV_pos : 0 < V := pow_pos (by positivity) d
  let B : ℝ := 2 * (ρE + L1 * ρN) / lam
  have hsum_bound : ∀ᵐ ψ ∂μL, (∑ y : PeriodicBox d L, ‖ψ y‖ ^ 4) ≤ B * V := by
    refine hae.mono fun ψ ⟨hN, hH⟩ ↦ ?_
    have hquad_ge := (abs_le.mp (abs_periodicHopping_quad_le hα_range L ψ)).1
    have hH_ge : -(L1 * finiteParticleNumber ψ) +
        (lam / 2) * ∑ y : PeriodicBox d L, ‖ψ y‖ ^ 4 ≤ finiteHamiltonian α lam L ψ := by
      rw [finiteHamiltonian_def]; linarith
    rw [hN, hH] at hH_ge
    have hmul_le : (∑ y : PeriodicBox d L, ‖ψ y‖ ^ 4) * (lam / 2) ≤ (ρE + L1 * ρN) * V := by
      dsimp [V]; linarith
    exact ((le_div_iff₀ (half_pos hlam)).mpr hmul_le).trans_eq (by dsimp [B]; ring)
  have hint : ∀ y : PeriodicBox d L, Integrable (fun ψ ↦ ‖ψ y‖ ^ 4) μL := fun y ↦
    Integrable.of_bound ((continuous_apply y).norm.pow 4).aestronglyMeasurable (|B * V| + 1)
      (hsum_bound.mono fun ψ hψ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        exact ((Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
          (Finset.mem_univ y)).trans hψ).trans ((le_abs_self _).trans (by linarith)))
  have hmeas4 : StronglyMeasurable fun z : ℂ ↦ ‖z‖ ^ 4 := (continuous_norm.pow 4).stronglyMeasurable
  have heq_site : ∀ y : PeriodicBox d L, (∫ ψ, ‖ψ y‖ ^ 4 ∂μL) = ∫ ψ, ‖ψ x‖ ^ 4 ∂μL := fun y ↦ by
    rw [htrans.integral_eval_eq hmeas4 y, htrans.integral_eval_eq hmeas4 x]
  have hsum_int : V * (∫ ψ, ‖ψ x‖ ^ 4 ∂μL) ≤ B * V := by
    have hcard : (Fintype.card (PeriodicBox d L) : ℝ) = V := by
      rw [card_periodicBox]; push_cast; rfl
    calc V * (∫ ψ, ‖ψ x‖ ^ 4 ∂μL)
        = ∑ y : PeriodicBox d L, ∫ ψ, ‖ψ y‖ ^ 4 ∂μL := by
          simp_rw [heq_site, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ∫ ψ, (∑ y : PeriodicBox d L, ‖ψ y‖ ^ 4) ∂μL :=
          (integral_finsetSum Finset.univ fun y _ ↦ hint y).symm
      _ ≤ ∫ _ψ, B * V ∂μL :=
          integral_mono_ae (integrable_finsetSum _ fun y _ ↦ hint y)
            (integrable_const (B * V)) hsum_bound
      _ = B * V := by simp
  exact ⟨hint x, le_of_mul_le_mul_right (by linarith) hV_pos⟩

private lemma hasUniformMomentBound_mono_of_le {d : ℕ}
    {μ : Measure ((Fin d → ℤ) → ℂ)} [IsFiniteMeasure μ]
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) (hmom : HasUniformMomentBound ξ₂ μ) :
    HasUniformMomentBound ξ₁ μ := by
  obtain ⟨C, hint2, hC⟩ := (hasUniformMomentBound_iff_exists_le ξ₂ μ).mp hmom
  rw [hasUniformMomentBound_iff_exists_le]
  have hle_pt : ∀ z : ℂ, ‖z‖ ^ ξ₁ ≤ 1 + ‖z‖ ^ ξ₂ := fun z ↦ by
    by_cases hz : ‖z‖ ≤ 1
    · linarith [Real.rpow_le_rpow (norm_nonneg z) hz hξ₁, Real.one_rpow ξ₁,
        Real.rpow_nonneg (norm_nonneg z) ξ₂]
    · linarith [Real.rpow_le_rpow_of_exponent_le (not_le.mp hz).le hξ]
  have hint1 : ∀ x : Fin d → ℤ, Integrable (fun ψ ↦ ‖ψ x‖ ^ ξ₁) μ := fun x ↦
    ((integrable_const (1 : ℝ)).add (hint2 x)).mono'
      ((continuous_apply x).norm.rpow_const fun _ ↦ Or.inr hξ₁).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ψ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) ξ₁)]; exact hle_pt (ψ x))
  refine ⟨μ.real Set.univ + C, hint1, fun x ↦ ?_⟩
  calc ∫ ψ, ‖ψ x‖ ^ ξ₁ ∂μ
      ≤ ∫ ψ, (1 + ‖ψ x‖ ^ ξ₂) ∂μ :=
        integral_mono (hint1 x) ((integrable_const (1 : ℝ)).add (hint2 x)) fun ψ ↦ hle_pt (ψ x)
    _ = (∫ _ψ, (1 : ℝ) ∂μ) + ∫ ψ, ‖ψ x‖ ^ ξ₂ ∂μ :=
        integral_add (integrable_const (1 : ℝ)) (hint2 x)
    _ ≤ μ.real Set.univ + C := by simp only [integral_const, smul_eq_mul, mul_one]; linarith [hC x]

private lemma ae_mem_powerLawSpace_one_of_fourth_moment
    {μ : Measure ((Fin 1 → ℤ) → ℂ)} [IsProbabilityMeasure μ]
    (hmom4 : HasUniformMomentBound 4 μ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᵐ ψ ∂μ, ψ ∈ powerLawSpace 1 (1 / 2 - c) := by
  have hsub : 0 < 1 / 2 - c := by linarith [hc.1, hc.2]
  let a : ℝ := (1 / 2 - c)⁻¹
  have ha : 0 < a := inv_pos.mpr hsub
  have ha_lt_four : a < 4 := by dsimp [a]; rw [inv_lt_comm₀ hsub (by norm_num)]; linarith [hc.2]
  let ξ : ℝ := (a + 4) / 2
  have hξ_nn : 0 ≤ ξ := by dsimp [ξ]; linarith
  have hξ_lt : ξ ≤ 4 := by dsimp [ξ]; linarith
  have hξ_gt : a * ((1 : ℕ) : ℝ) < ξ := by simp only [Nat.cast_one, mul_one, ξ]; linarith
  have hae := ae_mem_powerLawSpace_of_uniform_moment (d := 1) ha hξ_gt
    (hasUniformMomentBound_mono_of_le hξ_nn hξ_lt hmom4)
  rwa [show 1 / a = 1 / 2 - c by dsimp [a]; rw [one_div, inv_inv]] at hae

/-- Almost-sure `X_{1/2 - c}` initial data for microcanonical measures in dimension `d = 1`
(`Theorem 7.3(2)`): for `λ > 0`, finite-range `α`, any microcanonical measure `μ` on `ℂ^ℤ`, and
`c ∈ (0, 1/4)`, `μ`-almost every sample lies in `X_{1/2 - c}`. -/
theorem almost_sure_initial_data_microcanonical {ℓ : ℕ} {α : (Fin 1 → ℤ) → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hα_range : HasInteractionRange ℓ α)
    {ρE ρN : ℝ} {μ : ProbabilityMeasure ((Fin 1 → ℤ) → ℂ)}
    (hmicro : IsMicrocanonicalMeasure α lam ρE ρN μ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᵐ ψ ∂μ.toMeasure, ψ ∈ powerLawSpace 1 (1 / 2 - c) := by
  rcases hmicro with ⟨seq, ⟨L₀, hL₀⟩, hclust⟩
  let C : ℝ := 2 * (ρE + (∑ w ∈ latticeBall 1 0 ℓ, |α w|) * ρN) / lam
  have hmom_seq : ∀ᶠ L in atTop,
      (∀ x : Fin 1 → ℤ, Integrable (fun ψ : (Fin 1 → ℤ) → ℂ ↦ ‖ψ x‖ ^ (4 : ℝ))
        (embedMeasure 1 L (seq L)).toMeasure) ∧
      (∀ x : Fin 1 → ℤ,
        (∫ ψ : (Fin 1 → ℤ) → ℂ, ‖ψ x‖ ^ (4 : ℝ) ∂(embedMeasure 1 L (seq L)).toMeasure) ≤ C) := by
    refine eventually_atTop.mpr ⟨L₀, fun L hL ↦ ?_⟩
    have h4 := fun x ↦
      finite_microcanonical_fourth_moment_le hlam hα_range (hL₀ L hL) (torusProj L x)
    have hmeas_g : ∀ x : Fin 1 → ℤ,
        StronglyMeasurable (fun z : (Fin 1 → ℤ) → ℂ ↦ ‖z x‖ ^ (4 : ℝ)) := fun x ↦
      ((continuous_apply (A := fun _ : Fin 1 → ℤ ↦ ℂ) x).norm.rpow_const
        fun _ ↦ Or.inr (by norm_num)).stronglyMeasurable
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [coe_embedMeasure, integrable_map_measure (hmeas_g x).aestronglyMeasurable
        (measurable_embedPeriodic 1 L).aemeasurable]
      simpa [Function.comp_def, embedPeriodic_apply, Real.rpow_natCast] using (h4 x).1
    · rw [coe_embedMeasure,
        integral_map_of_stronglyMeasurable (measurable_embedPeriodic 1 L) (hmeas_g x)]
      simpa [embedPeriodic_apply, Real.rpow_natCast] using (h4 x).2
  exact ae_mem_powerLawSpace_one_of_fourth_moment
    (uniform_moment_of_mapClusterPt hclust (by norm_num) hmom_seq).1 hc

theorem continuous_finiteParticleNumber {d L : ℕ} :
    Continuous (finiteParticleNumber (d := d) (L := L)) := by
  rw [show (finiteParticleNumber (d := d) (L := L)) = fun ψ ↦ ∑ x, ‖ψ x‖ ^ 2
    from funext finiteParticleNumber_def]
  exact continuous_finsetSum Finset.univ fun x _ ↦ (continuous_apply x).norm.pow 2

theorem measurable_finiteParticleNumber {d L : ℕ} :
    Measurable (finiteParticleNumber (d := d) (L := L)) :=
  continuous_finiteParticleNumber.measurable

theorem continuous_finiteHamiltonian {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ) :
    Continuous (finiteHamiltonian α lam L) := by
  have heq : (finiteHamiltonian α lam L) = fun ψ ↦
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re) +
      (lam / 2) * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 4 := funext (finiteHamiltonian_def α lam L)
  rw [heq]
  exact (continuous_finsetSum Finset.univ fun x _ ↦ continuous_finsetSum Finset.univ fun y _ ↦
    continuous_const.mul (Complex.continuous_re.comp ((continuous_apply x).mul
      (Complex.continuous_conj.comp (continuous_apply y))))).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ ↦
      (continuous_apply x).norm.pow 4))

theorem measurable_finiteHamiltonian {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ) :
    Measurable (finiteHamiltonian α lam L) :=
  (continuous_finiteHamiltonian α lam L).measurable

/-- Non-vacuity witness for finite microcanonical measures: for any amplitude `r : ℝ`, finite-range
`α`, and `L ≥ ℓ`, the Dirac mass on the constant field `ψ(x) = r` satisfies
`IsFiniteMicrocanonicalMeasure` at densities `ρ_N = r²` and
`ρ_E = (∑_{|z|_∞ ≤ ℓ} α(z)) r² + (λ / 2) r⁴`. -/
theorem isFiniteMicrocanonicalMeasure_dirac {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam r : ℝ) {L : ℕ} (hL : ℓ ≤ L) :
    IsFiniteMicrocanonicalMeasure α lam L
      ((∑ z ∈ latticeBall d 0 ℓ, α z) * r ^ 2 + (lam / 2) * r ^ 4)
      (r ^ 2)
      (Measure.dirac (fun _ : PeriodicBox d L ↦ (r : ℂ))) := by
  let ψc : PeriodicBox d L → ℂ := fun _ ↦ (r : ℂ)
  refine ⟨Measure.dirac.isProbabilityMeasure, fun a ↦ ?_, ?_⟩
  · rw [Measure.map_dirac' (measurable_torusShift a)]; rfl
  · have hmeas : MeasurableSet
        {ψ : PeriodicBox d L → ℂ |
          finiteParticleNumber ψ = r ^ 2 * ((2 * L + 1 : ℝ) ^ d) ∧
          finiteHamiltonian α lam L ψ =
            ((∑ z ∈ latticeBall d 0 ℓ, α z) * r ^ 2 + (lam / 2) * r ^ 4) *
              ((2 * L + 1 : ℝ) ^ d)} :=
      (measurableSet_eq_fun measurable_finiteParticleNumber measurable_const).inter
        (measurableSet_eq_fun (measurable_finiteHamiltonian α lam L) measurable_const)
    rw [ae_dirac_iff hmeas]
    constructor
    · simp only [finiteParticleNumber_apply, norm_real, Real.norm_eq_abs, sq_abs,
        Finset.sum_const, Finset.card_univ, card_periodicBox, nsmul_eq_mul]
      push_cast; ring
    · have hhop : (∑ z : PeriodicBox d L, periodicHopping α L z) =
          ∑ w ∈ latticeBall d 0 ℓ, α w := by
        refine Finset.sum_bij_ne_zero (fun z _ _ ↦ torusEmbed z) ?_
          (fun z₁ _ _ z₂ _ _ h ↦ torusEmbed_injective d L h) ?_
          fun z _ _ ↦ periodicHopping_apply α L z
        · intro z _ hne; rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg]
          by_contra hgt
          exact hne (by simp [periodicHopping_apply,
            (hasInteractionRange_iff ℓ α).mp hα_range (torusEmbed z) (not_le.mp hgt)])
        · intro w hw hne; rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hw
          refine ⟨torusProj L w, Finset.mem_univ _, ?_, torusEmbed_torusProj_of_le (hw.trans hL)⟩
          simpa [periodicHopping_apply, torusEmbed_torusProj_of_le (hw.trans hL)] using hne
      have hre : ((r : ℂ) * conj (r : ℂ)).re = r ^ 2 := by simp [Complex.conj_ofReal]; ring
      have hquad :
          (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * (ψc x * conj (ψc y)).re) =
          (∑ w ∈ latticeBall d 0 ℓ, α w) * r ^ 2 * ((2 * L + 1 : ℝ) ^ d) := by
        simp only [ψc, hre]
        have hinner : ∀ x : PeriodicBox d L,
            (∑ y : PeriodicBox d L, periodicHopping α L (x - y) * r ^ 2) =
              (∑ w ∈ latticeBall d 0 ℓ, α w) * r ^ 2 := fun x ↦ by
          have hsub : (∑ y : PeriodicBox d L, periodicHopping α L (x - y)) =
              ∑ z : PeriodicBox d L, periodicHopping α L z := by
            simpa [Equiv.subLeft_apply] using Equiv.sum_comp (Equiv.subLeft x) (periodicHopping α L)
          rw [← Finset.sum_mul, hsub, hhop]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_periodicBox, nsmul_eq_mul]
        push_cast; ring
      have hquar :
          (lam / 2) * ∑ x : PeriodicBox d L, ‖ψc x‖ ^ 4 =
            (lam / 2) * r ^ 4 * ((2 * L + 1 : ℝ) ^ d) := by
        have h4 : ‖(r : ℂ)‖ ^ 4 = r ^ 4 := by
          rw [Complex.norm_real, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
          ring
        simp only [ψc, h4, Finset.sum_const, Finset.card_univ, card_periodicBox, nsmul_eq_mul]
        push_cast; ring
      rw [finiteHamiltonian_def, hquad, hquar]; ring

/-- Non-vacuity witness for infinite-lattice microcanonical measures: the Dirac measure on the
constant field `ψ(x) = r` is an `IsMicrocanonicalMeasure` at densities `ρ_N = r²` and
`ρ_E = (∑_{|z|_∞ ≤ ℓ} α(z)) r² + (λ / 2) r⁴`. -/
theorem isMicrocanonicalMeasure_dirac {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam r : ℝ) :
    IsMicrocanonicalMeasure α lam
      ((∑ z ∈ latticeBall d 0 ℓ, α z) * r ^ 2 + (lam / 2) * r ^ 4)
      (r ^ 2)
      ⟨Measure.dirac (fun _ : Fin d → ℤ ↦ (r : ℂ)),
        Measure.dirac.isProbabilityMeasure⟩ := by
  let seq : ∀ L : ℕ, ProbabilityMeasure (PeriodicBox d L → ℂ) :=
    fun L ↦ ⟨Measure.dirac (fun _ : PeriodicBox d L ↦ (r : ℂ)),
      Measure.dirac.isProbabilityMeasure⟩
  refine ⟨seq, ⟨ℓ, fun L hL ↦ isFiniteMicrocanonicalMeasure_dirac hα_range lam r hL⟩, ?_⟩
  have hconst : (fun L ↦ embedMeasure d L (seq L)) =
      fun _ ↦ ⟨Measure.dirac (fun _ : Fin d → ℤ ↦ (r : ℂ)),
        Measure.dirac.isProbabilityMeasure⟩ := by
    ext1 L; apply ProbabilityMeasure.toMeasure_injective; rw [coe_embedMeasure]
    change (Measure.dirac (fun _ : PeriodicBox d L ↦ (r : ℂ))).map (embedPeriodic d L) =
      Measure.dirac (fun _ : Fin d → ℤ ↦ (r : ℂ))
    rw [Measure.map_dirac' (measurable_embedPeriodic d L)]
    congr 1; ext x; simp [embedPeriodic_apply]
  rw [hconst]; exact tendsto_const_nhds.mapClusterPt

end Papers.arxiv_2303_06325
