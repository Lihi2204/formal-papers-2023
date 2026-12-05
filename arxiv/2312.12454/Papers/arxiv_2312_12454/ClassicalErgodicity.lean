module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Azouzi, Marwa Masmoudi, "Some
   characterizations of ergodicity in Riesz spaces", arXiv:2312.12454,
   https://arxiv.org/abs/2312.12454. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Tactic.TFAE

/-!
# Classical Characterizations of Ergodicity

This module formalizes the classical probability-space characterization of ergodicity used as the
point-free motivation in Section 2 of Azouzi and Masmoudi (`arXiv:2312.12454`). For a
measure-preserving transformation `τ : Ω → Ω` on a probability space `(Ω, μ)`, ergodicity is
equivalent to:
1. every measurable set `B` with `μ (symmDiff (τ ⁻¹' B) B) = 0` satisfies `μ B = 0 ∨ μ B = 1`;
2. every measurable set `A` with `0 < μ A` satisfies `μ (⋃ n : ℕ, (τ^[n + 1]) ⁻¹' A) = 1`.

We also construct an explicit non-vacuity witness on `Bool` equipped with the uniform probability
measure and the involution `(! ·)`.

## Main declarations

* `Papers.arxiv_2312_12454.theorem5_classical_ergodic_tfae`: three-way `List.TFAE` equivalence
  between `Ergodic τ μ`, the symmetric-difference zero-one law, and full-measure forward recurrence.
* `Papers.arxiv_2312_12454.ergodic_iff_forall_symmDiff_measure_zero`: equivalence between
  `Ergodic τ μ` and the symmetric-difference zero-one law.
* `Papers.arxiv_2312_12454.ergodic_iff_forall_measure_iUnion_preimage_eq_one`: equivalence between
  `Ergodic τ μ` and full-measure recurrence of positive-measure sets.
* `Papers.arxiv_2312_12454.boolSwap`, `Papers.arxiv_2312_12454.uniformBoolMeasure`, and
  `Papers.arxiv_2312_12454.boolSwap_ergodic`: non-vacuity witness on `Bool`.

## Source correspondence

* `\label{T3}` (Theorem 5, Section 2 of `arXiv:2312.12454`): formalized as
  `theorem5_classical_ergodic_tfae`, `ergodic_iff_forall_symmDiff_measure_zero`, and
  `ergodic_iff_forall_measure_iUnion_preimage_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12454

open Filter MeasureTheory Set
open scoped ENNReal symmDiff

private lemma preimage_iterate_succ_eq_self_of_preimage_eq {Ω : Type*} (τ : Ω → Ω) {B : Set Ω}
    (hB : τ ⁻¹' B = B) : ∀ n : ℕ, (τ^[n + 1]) ⁻¹' B = B
  | 0 => by simpa using hB
  | n + 1 => by
      rw [Function.iterate_succ', preimage_comp, hB,
        preimage_iterate_succ_eq_self_of_preimage_eq τ hB n]

section ClassicalErgodicity

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (τ : Ω → Ω)

/-- On a probability space `(Ω, μ)`, a measure-preserving map `τ : Ω → Ω` satisfies the following
equivalent characterizations of ergodicity:
1. `Ergodic τ μ`;
2. every measurable set `B` with `μ (symmDiff (τ ⁻¹' B) B) = 0` has `μ B = 0 ∨ μ B = 1`;
3. every measurable set `A` with `0 < μ A` satisfies `μ (⋃ n : ℕ, (τ^[n + 1]) ⁻¹' A) = 1`. -/
theorem theorem5_classical_ergodic_tfae (hτ : MeasurePreserving τ μ μ) :
    List.TFAE [
      Ergodic τ μ,
      ∀ B : Set Ω, MeasurableSet B → μ (symmDiff (τ ⁻¹' B) B) = 0 → μ B = 0 ∨ μ B = 1,
      ∀ A : Set Ω, MeasurableSet A → 0 < μ A → μ (⋃ n : ℕ, (τ^[n + 1]) ⁻¹' A) = 1
    ] := by
  tfae_have 1 → 2 := by
    intro hErg B hB hΔ
    have hae : τ ⁻¹' B =ᵐ[μ] B := measure_symmDiff_eq_zero_iff.mp hΔ
    exact hErg.toPreErgodic.prob_eq_zero_or_one hB.nullMeasurableSet hae
  tfae_have 2 → 3 := by
    intro hii A hA hA_pos
    let U : Set Ω := ⋃ n : ℕ, (τ^[n + 1]) ⁻¹' A
    have hU : MeasurableSet U :=
      MeasurableSet.iUnion fun n ↦ hA.preimage (hτ.iterate (n + 1)).measurable
    have hsub : τ ⁻¹' U ⊆ U := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨n + 1, ?_⟩
      simpa [U, Function.iterate_succ_apply] using hn
    have hpre_eq : μ (τ ⁻¹' U) = μ U := hτ.measure_preimage hU.nullMeasurableSet
    have hΔU : μ (symmDiff (τ ⁻¹' U) U) = 0 := by
      rw [symmDiff_of_le hsub,
        measure_sdiff hsub (hU.preimage hτ.measurable).nullMeasurableSet (measure_ne_top μ _),
        hpre_eq, tsub_self]
    rcases hii U hU hΔU with h0 | h1
    · exfalso
      have hA_le : μ A ≤ μ U := by
        calc
          μ A = μ ((τ^[1]) ⁻¹' A) := ((hτ.iterate 1).measure_preimage hA.nullMeasurableSet).symm
          _ ≤ μ U := measure_mono (subset_iUnion (fun n : ℕ ↦ (τ^[n + 1]) ⁻¹' A) 0)
      exact hA_pos.ne' (le_antisymm (hA_le.trans_eq h0) zero_le)
    · exact h1
  tfae_have 3 → 1 := by
    refine fun hiii ↦ Ergodic.of_preimage_eq hτ fun B hB hB_inv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases hB0 : μ B = 0
    · exact Or.inl (ae_iff.mpr (by simpa using hB0))
    · right
      have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hB0
      have hiUnion : (⋃ n : ℕ, (τ^[n + 1]) ⁻¹' B) = B := by
        have hconst : (fun n : ℕ ↦ (τ^[n + 1]) ⁻¹' B) = fun _ ↦ B :=
          funext (preimage_iterate_succ_eq_self_of_preimage_eq τ hB_inv)
        rw [hconst, iUnion_const]
      have hB1 : μ B = 1 := by
        rw [← hiUnion]
        exact hiii B hB hB_pos
      have hBc0 : μ Bᶜ = 0 := (prob_compl_eq_zero_iff₀ hB.nullMeasurableSet).mpr hB1
      exact ae_iff.mpr (by simpa [compl_def] using hBc0)
  tfae_finish

/-- A measure-preserving map `τ : Ω → Ω` on a probability space `(Ω, μ)` is ergodic if and only if
every measurable set `B` with `μ (symmDiff (τ ⁻¹' B) B) = 0` has `μ B = 0 ∨ μ B = 1`. -/
theorem ergodic_iff_forall_symmDiff_measure_zero (hτ : MeasurePreserving τ μ μ) :
    Ergodic τ μ ↔
      ∀ B : Set Ω, MeasurableSet B → μ (symmDiff (τ ⁻¹' B) B) = 0 → μ B = 0 ∨ μ B = 1 :=
  (theorem5_classical_ergodic_tfae μ τ hτ).out 1 2

/-- A measure-preserving map `τ : Ω → Ω` on a probability space `(Ω, μ)` is ergodic if and only if
every measurable set `A` with `0 < μ A` satisfies `μ (⋃ n : ℕ, (τ^[n + 1]) ⁻¹' A) = 1`. -/
theorem ergodic_iff_forall_measure_iUnion_preimage_eq_one (hτ : MeasurePreserving τ μ μ) :
    Ergodic τ μ ↔
      ∀ A : Set Ω, MeasurableSet A → 0 < μ A → μ (⋃ n : ℕ, (τ^[n + 1]) ⁻¹' A) = 1 :=
  (theorem5_classical_ergodic_tfae μ τ hτ).out 1 3

end ClassicalErgodicity

section BoolWitness

/-- The Boolean negation involution `(! ·) : Bool → Bool`. -/
def boolSwap : Bool → Bool := fun b ↦ !b

theorem boolSwap_def : boolSwap = fun b ↦ !b := rfl

@[simp, grind =]
theorem boolSwap_apply (b : Bool) : boolSwap b = !b := rfl

/-- The uniform probability measure on `Bool`, assigning mass `1 / 2` to each of `true` and
`false`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem uniformBoolMeasure_def :
    uniformBoolMeasure = (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) := rfl

theorem uniformBoolMeasure_apply (s : Set Bool) :
    uniformBoolMeasure s = (2⁻¹ : ℝ≥0∞) * (s.indicator 1 true + s.indicator 1 false) := by
  simp only [uniformBoolMeasure_def, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul]

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
noncomputable instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, ← two_mul, mul_one]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `boolSwap` preserves `uniformBoolMeasure`. -/
theorem boolSwap_measurePreserving :
    MeasurePreserving boolSwap uniformBoolMeasure uniformBoolMeasure where
  measurable := measurable_from_top
  map_eq := by
    have hm : Measurable boolSwap := measurable_from_top
    ext s hs
    simp only [uniformBoolMeasure_def, Measure.map_apply hm hs, smul_apply, add_apply,
      Measure.dirac_apply, smul_eq_mul]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [boolSwap_apply, ht, hf, add_comm]

/-- The swap involution `boolSwap` is ergodic with respect to `uniformBoolMeasure`. -/
theorem boolSwap_ergodic : Ergodic boolSwap uniformBoolMeasure := by
  refine Ergodic.of_preimage_eq boolSwap_measurePreserving fun s _ hs ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  by_cases ht : true ∈ s
  · right
    have hf : false ∈ s := by
      have : boolSwap false ∈ s := by simp [boolSwap_apply, ht]
      rwa [← mem_preimage, hs] at this
    have huniv : s = Set.univ := by
      ext b
      cases b <;> simp [ht, hf]
    simp [huniv]
  · left
    have hf : false ∉ s := by
      intro hmem
      have : true ∈ boolSwap ⁻¹' s := by simp [boolSwap_apply, hmem]
      rw [hs] at this
      exact ht this
    have hempty : s = ∅ := by
      ext b
      cases b <;> simp [ht, hf]
    simp [hempty]

/-- Non-vacuity witness exercising the symmetric-difference zero-one law on `(Bool, boolSwap)`. -/
theorem boolSwap_forall_symmDiff_measure_zero :
    ∀ B : Set Bool, MeasurableSet B →
      uniformBoolMeasure (symmDiff (boolSwap ⁻¹' B) B) = 0 →
        uniformBoolMeasure B = 0 ∨ uniformBoolMeasure B = 1 :=
  (ergodic_iff_forall_symmDiff_measure_zero uniformBoolMeasure boolSwap
    boolSwap_measurePreserving).mp boolSwap_ergodic

/-- Non-vacuity witness exercising full-measure recurrence on `(Bool, boolSwap)`. -/
theorem boolSwap_forall_measure_iUnion_preimage_eq_one :
    ∀ A : Set Bool, MeasurableSet A → 0 < uniformBoolMeasure A →
      uniformBoolMeasure (⋃ n : ℕ, (boolSwap^[n + 1]) ⁻¹' A) = 1 :=
  (ergodic_iff_forall_measure_iUnion_preimage_eq_one uniformBoolMeasure boolSwap
    boolSwap_measurePreserving).mp boolSwap_ergodic

end BoolWitness

end Papers.arxiv_2312_12454
