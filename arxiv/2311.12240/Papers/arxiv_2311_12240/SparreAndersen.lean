module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Dahlenburg, G. Pagnini, "Sturm-Liouville
   systems for the survival probability in first-passage time problems", arXiv:2311.12240 (v1),
   https://arxiv.org/abs/2311.12240v1, DOI: https://doi.org/10.1098/rspa.2023.0485. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion

import PaperLib.Probability.RandomWalk.SpitzerSurvival.DiscreteConvolution
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-!
# Discrete-Time Survival Probabilities, Sparre Andersen Theorem, and Spitzer Limits

Formalization of Section 1 of Dahlenburg & Pagnini (`arXiv:2311.12240v1`):
- The discrete-time survival probability `\phi_n(a)` on `[0, \infty)` and its Wiener--Hopf
  integral recursion (`\eqref{WH}`).
- The exact Sparre Andersen theorem `\phi_n(0) = 2^{-2n} \binom{2n}{n}` and its large-epoch
  asymptotic `\sqrt{n\pi}\,\phi_n(0) \to 1` (`\eqref{SA}`) for symmetric continuous i.i.d.
  random walks, derived unconditionally from Spitzer's generating function identity and Stirling's
  formula.
- Spitzer's ratio limit identities (`\eqref{philimit}`).

## Main declarations

- `Papers.arxiv_2311_12240.halfLineSurvivalProb`: survival probability `\phi_n(a)` starting at
  `a : ℝ` over horizon `n : ℕ`.
- `Papers.arxiv_2311_12240.wienerHopfStep`: single-step Wiener--Hopf integral operator
  `\xi \mapsto \int_0^\infty k(z - \xi) \phi(z) \, dz`.
- `Papers.arxiv_2311_12240.halfLineSurvivalProb_succ_eq_wienerHopfStep`: Chapman--Kolmogorov /
  Wiener--Hopf integral recursion for i.i.d. random walks with jump density `k`.
- `Papers.arxiv_2311_12240.centralBinomProb`: scaled central binomial coefficient
  `2^{-2n} \binom{2n}{n}`.
- `Papers.arxiv_2311_12240.sparreAndersen_exact`: exact Sparre Andersen identity
  `halfLineSurvivalProb P X n 0 = centralBinomProb n`.
- `Papers.arxiv_2311_12240.sparreAndersen_asymptotic`: asymptotic
  `\sqrt{\pi n} \cdot halfLineSurvivalProb P X n 0 \to 1`.
- `Papers.arxiv_2311_12240.tendsto_sqrt_pi_mul_of_ratio_tendsto` and
  `Papers.arxiv_2311_12240.integral_kernel_mul_limit_eq`: Spitzer's ratio limit identities.

## Source correspondence

`manuscript.tex`:
- `\eqref{WH}`: `wienerHopfStep`, `halfLineSurvivalProb_zero`,
  `halfLineSurvivalProb_succ_eq_wienerHopfStep`, `IsWienerHopfSurvivalSeq`.
- `\eqref{SA}`: `centralBinomProb`, `sparreAndersen_exact`, `sparreAndersen_asymptotic`.
- `\eqref{philimit}`: `tendsto_sqrt_pi_mul_of_ratio_tendsto`, `integral_kernel_mul_limit_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib.Probability ProbabilityTheory Real
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2311_12240

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Survival probability `\phi_n(a)` for a one-dimensional random walk started at `a` to remain
in the non-negative half-line `[0, \infty)` during the first `n` epochs. -/
noncomputable def halfLineSurvivalProb (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  P.real {ω | ∀ k ∈ Finset.Icc 1 n, 0 ≤ a + walkSum X k ω}

/-- Definitional expansion of `halfLineSurvivalProb`. -/
theorem halfLineSurvivalProb_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) :
    halfLineSurvivalProb P X n a = P.real {ω | ∀ k ∈ Finset.Icc 1 n, 0 ≤ a + walkSum X k ω} :=
  rfl

@[simp, grind =]
theorem halfLineSurvivalProb_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (a : ℝ) :
    halfLineSurvivalProb P X 0 a = 1 := by
  simp [halfLineSurvivalProb]

theorem halfLineSurvivalProb_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) :
    0 ≤ halfLineSurvivalProb P X n a :=
  measureReal_nonneg

theorem halfLineSurvivalProb_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) :
    halfLineSurvivalProb P X n a ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem halfLineSurvivalProb_monotone (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    Monotone (halfLineSurvivalProb P X n) := fun _ _ hab ↦
  measureReal_mono fun _ hω k hk ↦ by linarith [hω k hk]

/-- Single-step Wiener--Hopf integral operator `\xi \mapsto \int_0^\infty k(z - \xi) \phi(z) dz`
on the positive half-line `(0, \infty)`. -/
noncomputable def wienerHopfStep (k ϕ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), k (z - ξ) * ϕ z

/-- Definitional expansion of `wienerHopfStep`. -/
theorem wienerHopfStep_def (k ϕ : ℝ → ℝ) (ξ : ℝ) :
    wienerHopfStep k ϕ ξ = ∫ z in Set.Ioi (0 : ℝ), k (z - ξ) * ϕ z :=
  rfl

/-- Sequence `(\phi_n)_{n \ge 0}` solving the discrete-time Wiener--Hopf survival recursion
`\phi_0(\xi) = 1` and `\phi_{n+1}(\xi) = \int_0^\infty k(z - \xi) \phi_n(z) \, dz` on `(0, \infty)`
(`\eqref{WH}`). -/
def IsWienerHopfSurvivalSeq (k : ℝ → ℝ) (ϕ : ℕ → ℝ → ℝ) : Prop :=
  (∀ ξ ∈ Set.Ioi (0 : ℝ), ϕ 0 ξ = 1) ∧
    ∀ n : ℕ, ∀ ξ ∈ Set.Ioi (0 : ℝ), ϕ (n + 1) ξ = wienerHopfStep k (ϕ n) ξ

/-- Scaled central binomial probability `2^{-2n} \binom{2n}{n}` appearing in the Sparre Andersen
theorem (`\eqref{SA}`). -/
noncomputable def centralBinomProb (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n

/-- Definitional expansion of `centralBinomProb`. -/
theorem centralBinomProb_def (n : ℕ) :
    centralBinomProb n = (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n :=
  rfl

/-- Equivalent power-of-two form `2^{-2n} \binom{2n}{n}` of `centralBinomProb`. -/
theorem centralBinomProb_eq_two_pow (n : ℕ) :
    centralBinomProb n = (2 : ℝ) ^ (-(2 * (n : ℝ))) * ((2 * n).choose n : ℝ) := by
  rw [centralBinomProb_def, Nat.centralBinom]
  have hpow : (2 : ℝ) ^ (-(2 * (n : ℝ))) = ((4 : ℝ) ^ n)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    norm_num
  rw [hpow, div_eq_mul_inv, mul_comm]

@[simp, grind =]
theorem centralBinomProb_zero : centralBinomProb 0 = 1 := by
  simp [centralBinomProb]

theorem centralBinomProb_nonneg (n : ℕ) : 0 ≤ centralBinomProb n := by
  rw [centralBinomProb_def]; positivity

theorem centralBinomProb_le_one (n : ℕ) : centralBinomProb n ≤ 1 := by
  rw [centralBinomProb_def, div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow n

end Definitions

/-! ### 1. Wiener--Hopf recursion for random walks with jump density -/

section WienerHopfRecursion

private lemma measurable_halfLineSurvivalProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (halfLineSurvivalProb P X n) := by
  let S : Set (ℝ × Ω) := {p | ∀ k ∈ Finset.Icc 1 n, 0 ≤ p.1 + walkSum X k p.2}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ k ∈ Finset.Icc 1 n, {p : ℝ × Ω | 0 ≤ p.1 + walkSum X k p.2} := by
      ext p; simp [S]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
    exact measurableSet_le measurable_const
      (measurable_fst.add ((Finset.measurable_sum _ fun j _ ↦ hX j).comp measurable_snd))
  have hmeas_enn : Measurable (fun a : ℝ ↦ ∫⁻ ω : Ω, S.indicator (1 : ℝ × Ω → ℝ≥0∞) (a, ω) ∂P) :=
    Measurable.lintegral_prod_right' (measurable_const.indicator hS)
  have heq_fn : halfLineSurvivalProb P X n = fun a ↦
      (∫⁻ ω, S.indicator (1 : ℝ × Ω → ℝ≥0∞) (a, ω) ∂P).toReal := by
    ext a
    have hsec : (fun ω ↦ S.indicator (1 : ℝ × Ω → ℝ≥0∞) (a, ω)) =
        ({ω | ∀ k ∈ Finset.Icc 1 n, 0 ≤ a + walkSum X k ω}).indicator 1 := by
      ext ω; simp [S, Set.indicator_apply]
    rw [halfLineSurvivalProb_def, Measure.real, hsec]
    have hm_set : MeasurableSet {ω | ∀ k ∈ Finset.Icc 1 n, 0 ≤ a + walkSum X k ω} := by
      have heq : {ω | ∀ k ∈ Finset.Icc 1 n, 0 ≤ a + walkSum X k ω} =
          ⋂ k ∈ Finset.Icc 1 n, {ω | 0 ≤ a + walkSum X k ω} := by
        ext ω; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_le measurable_const (measurable_const.add
          (Finset.measurable_sum _ fun j _ ↦ hX j))
    rw [lintegral_indicator hm_set]
    simp
  rw [heq_fn]
  exact hmeas_enn.ennreal_toReal

/-- **Wiener--Hopf survival recursion (`\eqref{WH}`)**: for i.i.d. real-valued increments `X` whose
common jump law has Lebesgue density `k ≥ 0`, the half-line survival probabilities satisfy
`\phi_{n+1}(\xi) = \int_0^\infty k(z - \xi) \phi_n(z) \, dz`. -/
theorem halfLineSurvivalProb_succ_eq_wienerHopfStep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {k : ℝ → ℝ}
    (hk_meas : Measurable k) (hk_nn : ∀ x, 0 ≤ k x)
    (hlaw : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (k x))
    (n : ℕ) (ξ : ℝ) :
    halfLineSurvivalProb P X (n + 1) ξ = wienerHopfStep k (halfLineSurvivalProb P X n) ξ := by
  have hblocks : IndepFun (fun ω (i : Fin 1) ↦ X i.1 ω)
      (fun ω (i : Fin n) ↦ X (1 + i.1) ω) P :=
    indepFun_fin_blocks hind (fun j ↦ (hX_meas j).aemeasurable) 1 n
  have hX0_Y_ind : IndepFun (X 0) (fun ω (j : Fin n) ↦ X (1 + j.1) ω) P :=
    hblocks.comp (measurable_pi_apply 0) measurable_id
  let E : Set (ℝ × (Fin n → ℝ)) :=
    {p | 0 ≤ ξ + p.1 ∧ ∀ m ∈ Finset.Icc 1 n,
      0 ≤ (ξ + p.1) + ∑ j : Fin n with j.1 < m, p.2 j}
  have hE_meas : MeasurableSet E := by
    have heq : E = {p : ℝ × (Fin n → ℝ) | 0 ≤ ξ + p.1} ∩
        ⋂ m ∈ Finset.Icc 1 n,
          {p : ℝ × (Fin n → ℝ) | 0 ≤ (ξ + p.1) + ∑ j : Fin n with j.1 < m, p.2 j} := by
      ext p; simp [E]
    rw [heq]
    refine (measurableSet_le measurable_const (measurable_const.add measurable_fst)).inter ?_
    refine Finset.measurableSet_biInter _ fun m _ ↦ ?_
    exact measurableSet_le measurable_const ((measurable_const.add measurable_fst).add
      ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).comp measurable_snd))
  have hpre : {ω | ∀ j ∈ Finset.Icc 1 (n + 1), 0 ≤ ξ + walkSum X j ω} =
      (fun ω ↦ (X 0 ω, fun j : Fin n ↦ X (1 + j.1) ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_Icc, E]
    constructor
    · intro h
      refine ⟨by simpa [walkSum_def] using h 1 ⟨le_rfl, by omega⟩, fun m hm1 ↦ ?_⟩
      have hstep := h (m + 1) ⟨by omega, by omega⟩
      have hsum_split : walkSum X (m + 1) ω =
          X 0 ω + ∑ j : Fin n with j.1 < m, X (1 + j.1) ω := by
        rw [walkSum_def, Finset.sum_range_succ']
        have hfin : ∑ j : Fin n with j.1 < m, X (1 + j.1) ω =
            ∑ j ∈ Finset.range m, X (j + 1) ω := by
          refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro j hj
            have hjn : j < n := (Finset.mem_range.mp hj).trans_le hm1.2
            exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
          · intro j _; ring_nf
        rw [hfin]; ring
      linarith
    · rintro ⟨h1, hrest⟩ j hj1
      rcases Nat.eq_or_lt_of_le hj1.1 with rfl | hj2
      · simpa [walkSum_def] using h1
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hsum_split : walkSum X (m + 1) ω =
            X 0 ω + ∑ j : Fin n with j.1 < m, X (1 + j.1) ω := by
          rw [walkSum_def, Finset.sum_range_succ']
          have hfin : ∑ j : Fin n with j.1 < m, X (1 + j.1) ω =
              ∑ j ∈ Finset.range m, X (j + 1) ω := by
            refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro j hj
              have hjn : j < n := (Finset.mem_range.mp hj).trans_le (by omega)
              exact ⟨⟨j, hjn⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
            · intro j _; ring_nf
          rw [hfin]; ring
        linarith [hrest m ⟨by omega, by omega⟩]
  have hY_meas : Measurable (fun ω (j : Fin n) ↦ X (1 + j.1) ω) :=
    Measurable.of_eval fun j : Fin n ↦ hX_meas (1 + j.1)
  have hXfin_meas : Measurable (fun ω (j : Fin n) ↦ X j.1 ω) :=
    Measurable.of_eval fun j : Fin n ↦ hX_meas j.1
  have hprod_law : P.map (fun ω ↦ (X 0 ω, fun j : Fin n ↦ X (1 + j.1) ω)) =
      (P.map (X 0)).prod (P.map (fun ω (j : Fin n) ↦ X (1 + j.1) ω)) :=
    hX0_Y_ind.map_prod_eq_prod_map_map (hX_meas 0).aemeasurable hY_meas.aemeasurable
  have hshift := identDistrib_fin_shift hind hident 1 n
  have hsec : ∀ x : ℝ, (P.map (fun ω (j : Fin n) ↦ X (1 + j.1) ω)) (Prod.mk x ⁻¹' E) =
      ENNReal.ofReal (if 0 ≤ ξ + x then halfLineSurvivalProb P X n (ξ + x) else 0) := fun x ↦ by
    rw [hshift.map_eq, Measure.map_apply hXfin_meas (hE_meas.preimage measurable_prodMk_left)]
    by_cases hx : 0 ≤ ξ + x
    · simp only [hx, ↓reduceIte, halfLineSurvivalProb_def, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P _)]
      congr 1; ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, hx, true_and, Finset.mem_Icc]
      refine ⟨fun h m hm1 ↦ ?_, fun h m hm1 ↦ ?_⟩
      · have hfin : ∑ j : Fin n with j.1 < m, X j.1 ω = walkSum X m ω := by
          rw [walkSum_def]
          refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro j hj
            exact ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm1.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
          · intro _ _; rfl
        linarith [h m hm1]
      · have hfin : ∑ j : Fin n with j.1 < m, X j.1 ω = walkSum X m ω := by
          rw [walkSum_def]
          refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro j hj
            exact ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm1.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
          · intro _ _; rfl
        linarith [h m hm1]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]
      have hemp : (fun ω (j : Fin n) ↦ X j.1 ω) ⁻¹' (Prod.mk x ⁻¹' E) = ∅ := by
        ext ω; simp [E, hx]
      rw [hemp, measure_empty]
  rw [halfLineSurvivalProb_def, Measure.real, hpre,
    ← Measure.map_apply ((hX_meas 0).prodMk hY_meas) hE_meas, hprod_law,
    Measure.prod_apply hE_meas]
  simp_rw [hsec]
  let g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (if 0 ≤ ξ + x then halfLineSurvivalProb P X n (ξ + x) else 0)
  have hmeas_g : Measurable g :=
    Measurable.ennreal_ofReal
      (Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_id))
        ((measurable_halfLineSurvivalProb hX_meas n).comp (measurable_const.add measurable_id))
        measurable_const)
  change (∫⁻ x : ℝ, g x ∂(P.map (X 0))).toReal = wienerHopfStep k (halfLineSurvivalProb P X n) ξ
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul volume hk_meas.ennreal_ofReal hmeas_g]
  simp only [Pi.mul_apply]
  have h_eq_int : (∫⁻ x : ℝ, ENNReal.ofReal (k x) * g x) =
      ENNReal.ofReal (∫ x in Set.Ici (-ξ), k x * halfLineSurvivalProb P X n (ξ + x)) := by
    have hprod_nn : ∀ x : ℝ, ENNReal.ofReal (k x) * g x =
        ENNReal.ofReal ((Set.Ici (-ξ)).indicator
          (fun x ↦ k x * halfLineSurvivalProb P X n (ξ + x)) x) := fun x ↦ by
      dsimp only [g]
      rw [← ENNReal.ofReal_mul (hk_nn x)]
      congr 1
      by_cases hx : -ξ ≤ x
      · have hx' : 0 ≤ ξ + x := by linarith
        simp [Set.indicator_of_mem (Set.mem_Ici.mpr hx), hx']
      · have hx' : ¬ 0 ≤ ξ + x := by linarith
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici (-ξ) from hx), hx']
    simp_rw [hprod_nn]
    have hint_meas : Measurable (fun x : ℝ ↦ k x * halfLineSurvivalProb P X n (ξ + x)) :=
      hk_meas.mul ((measurable_halfLineSurvivalProb hX_meas n).comp
        (measurable_const.add measurable_id))
    have hint_int : IntegrableOn (fun x : ℝ ↦ k x * halfLineSurvivalProb P X n (ξ + x))
        (Set.Ici (-ξ)) volume := by
      have hk_int : Integrable k volume := by
        have htot : (volume.withDensity fun x ↦ ENNReal.ofReal (k x)) Set.univ < ⊤ := by
          rw [← hlaw]; exact measure_lt_top _ _
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htot
        refine ⟨hk_meas.aestronglyMeasurable, ?_⟩
        change (∫⁻ x : ℝ, ‖k x‖ₑ) < ⊤
        simp_rw [fun x : ℝ ↦ Real.eNorm_eq_ofReal (hk_nn x)]
        exact htot
      refine (hk_int.integrableOn).mono' hint_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn x),
        abs_of_nonneg (halfLineSurvivalProb_nonneg P X n (ξ + x))]
      exact mul_le_of_le_one_right (hk_nn x) (halfLineSurvivalProb_le_one P X n (ξ + x))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_int.integrable_indicator measurableSet_Ici)
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦
        mul_nonneg (hk_nn y) (halfLineSurvivalProb_nonneg P X n (ξ + y))) x),
      integral_indicator measurableSet_Ici]
  rw [h_eq_int, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ ↦
    mul_nonneg (hk_nn x) (halfLineSurvivalProb_nonneg P X n (ξ + x))), wienerHopfStep_def]
  rw [integral_Ici_eq_integral_Ioi]
  have hshift_int := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun w ↦ k (w - ξ) * halfLineSurvivalProb P X n w) z)
    ξ
  have h1 : (∫ z : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun w ↦ k (w - ξ) * halfLineSurvivalProb P X n w) z) =
      ∫ z in Set.Ioi (0 : ℝ), k (z - ξ) * halfLineSurvivalProb P X n z :=
    integral_indicator measurableSet_Ioi
  have h2 : (∫ x : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun w ↦ k (w - ξ) * halfLineSurvivalProb P X n w) (x + ξ)) =
      ∫ x in Set.Ioi (-ξ), k x * halfLineSurvivalProb P X n (ξ + x) := by
    have hset : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun w ↦ k (w - ξ) * halfLineSurvivalProb P X n w) (x + ξ)) =
        (Set.Ioi (-ξ)).indicator (fun x ↦ k x * halfLineSurvivalProb P X n (ξ + x)) := by
      ext x
      by_cases hx : -ξ < x
      · have hx' : 0 < x + ξ := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hx'), add_sub_cancel_right, add_comm x ξ]
      · have hx' : ¬ 0 < x + ξ := by linarith
        rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (-ξ) from hx),
          Set.indicator_of_notMem (show x + ξ ∉ Set.Ioi (0 : ℝ) from hx')]
    rw [hset, integral_indicator measurableSet_Ioi]
  linarith [hshift_int, h1, h2]

end WienerHopfRecursion

/-! ### 2. Central binomial generating function and Stirling asymptotic -/

section CentralBinom

private lemma centralBinomProb_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) =
      ((2 * (n : ℝ) + 1) / 2) * centralBinomProb n := by
  simp only [centralBinomProb_def]
  have hnat : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [pow_succ']
  have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h4]
  linarith

/-- Generating function `\sum_{n=0}^\infty 2^{-2n} \binom{2n}{n} u^n = (1 - u)^{-1/2}` on
`(-1, 1)`. -/
theorem tsum_centralBinomProb_mul_pow {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, centralBinomProb n * u ^ n = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - u)) := by
  have hu_abs : |u| < 1 := abs_lt.mpr hu
  let r : ℝ := (|u| + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hu_mem : u ∈ Set.Ioo (-r) r := by rw [Set.mem_Ioo, ← abs_lt]; dsimp [r]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  let V (z : ℝ) : ℝ := ∑' n : ℕ, centralBinomProb n * z ^ n
  let V' (z : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) * z ^ n
  have hsum_nat := summable_nat_succ_mul_pow hr_pos.le hr_lt1
  have hu_sum : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]; simpa using hsum_nat
  have hV_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt V (V' z) z := fun z hz ↦ by
    have hbd : ∀ (n : ℕ) y, y ∈ Set.Ioo (-r) r →
        ‖centralBinomProb n * ((n : ℝ) * y ^ (n - 1))‖ ≤ (n : ℝ) * r ^ (n - 1) := fun n y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (centralBinomProb_nonneg n),
        abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      calc centralBinomProb n * ((n : ℝ) * |y| ^ (n - 1))
          ≤ 1 * ((n : ℝ) * r ^ (n - 1)) := by gcongr; exact centralBinomProb_le_one n
        _ = (n : ℝ) * r ^ (n - 1) := one_mul _
    have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected
      (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (centralBinomProb n)) hbd h0_mem
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        have hn0 : n ≠ 0 := by simpa using hn
        simp [zero_pow hn0]) hz
    convert htsum using 1
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hbd n z hz).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, V', Nat.add_sub_cancel]
    exact tsum_congr fun n ↦ by ring
  have hode : ∀ z ∈ Set.Ioo (-r) r, (1 - z) * V' z = (1 / 2 : ℝ) * V z := fun z hz ↦ by
    have hzr : |z| < 1 := (abs_lt.mpr hz).trans hr_lt1
    have hV'_sum :
        Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) * z ^ n) := by
      refine Summable.of_norm_bounded hsum_nat fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (centralBinomProb_nonneg _), abs_pow]
      have hyr : |z| ≤ r := (abs_lt.mpr hz).le
      calc ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) * |z| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * 1 * r ^ n := by gcongr; exact centralBinomProb_le_one _
        _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by ring
    have hV_sum : Summable (fun n : ℕ ↦ centralBinomProb n * z ^ n) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hzr) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (centralBinomProb_nonneg n), abs_pow]
      calc centralBinomProb n * |z| ^ n ≤ 1 * |z| ^ n := by gcongr; exact centralBinomProb_le_one n
        _ = |z| ^ n := one_mul _
    have hnV_sum : Summable (fun n : ℕ ↦ (n : ℝ) * centralBinomProb n * z ^ n) := by
      rw [← summable_nat_add_iff 1]
      exact (hV'_sum.mul_left z).congr fun n ↦ by ring
    have hshift : z * V' z = ∑' n : ℕ, (n : ℝ) * centralBinomProb n * z ^ n := by
      rw [hnV_sum.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add, V', ← tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    have hterm : V' z = ∑' n : ℕ, (n : ℝ) * centralBinomProb n * z ^ n +
        (1 / 2 : ℝ) * V z := by
      rw [← tsum_mul_left, ← hnV_sum.tsum_add (hV_sum.mul_left (1 / 2 : ℝ))]
      refine tsum_congr fun n ↦ ?_
      rw [centralBinomProb_succ]; ring
    linarith
  let F (z : ℝ) : ℝ := Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * V z
  have hF_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt F 0 z := fun z hz ↦ by
    have h1z_pos : 0 < 1 - z := by linarith [hz.2]
    have hlog_d : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.log (1 - y))
        (-(1 / 2 : ℝ) / (1 - z)) z := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) z := by
        simpa only [zero_sub] using (hasDerivAt_id' z).const_sub (1 : ℝ)
      convert (h1.log h1z_pos.ne').const_mul (1 / 2 : ℝ) using 1; ring
    have hmul := (hlog_d.exp).mul (hV_deriv z hz)
    have hzero : Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * (-(1 / 2 : ℝ) / (1 - z)) * V z +
        Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * V' z = 0 := by
      have hode_z := hode z hz
      have hcancel : (-(1 / 2 : ℝ) / (1 - z)) * V z + V' z = 0 := by
        field_simp [h1z_pos.ne']; linarith
      calc Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * (-(1 / 2 : ℝ) / (1 - z)) * V z +
              Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * V' z
          = Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) *
              ((-(1 / 2 : ℝ) / (1 - z)) * V z + V' z) := by ring
        _ = 0 := by rw [hcancel, mul_zero]
    exact hmul.congr_deriv hzero
  have hF_const : F u = F 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hF_deriv z hz).deriv) hu_mem h0_mem
  have hF0 : F 0 = 1 := by
    have hV0 : V 0 = 1 := by
      dsimp only [V]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn]), pow_zero, mul_one,
        centralBinomProb_zero]
    simp [F, hV0]
  have hFu : Real.exp ((1 / 2 : ℝ) * Real.log (1 - u)) * V u = 1 := hF_const.trans hF0
  calc V u = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - u)) *
        (Real.exp ((1 / 2 : ℝ) * Real.log (1 - u)) * V u) := by
          rw [← mul_assoc, ← Real.exp_add, show -(1 / 2 : ℝ) * Real.log (1 - u) +
            1 / 2 * Real.log (1 - u) = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - u)) := by rw [hFu, mul_one]

/-- Square-root closed form `\sum_{n=0}^\infty 2^{-2n} \binom{2n}{n} u^n = (1 - u)^{-1/2}` on
`(-1, 1)`. -/
theorem tsum_centralBinomProb_mul_pow_eq_inv_sqrt {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, centralBinomProb n * u ^ n = (√(1 - u))⁻¹ := by
  have h1u : 0 < 1 - u := by linarith [hu.2]
  rw [tsum_centralBinomProb_mul_pow hu, Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le,
    Real.rpow_def_of_pos h1u]
  ring_nf

private lemma centralBinomProb_eq_stirling {n : ℕ} (hn : n ≠ 0) :
    √(π * (n : ℝ)) * centralBinomProb n =
      √π * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcb : (Nat.centralBinom n : ℝ) = ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hnat
    have hreal : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by
      simpa only [Nat.centralBinom, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac_ne]; linarith
  dsimp only [centralBinomProb, Stirling.stirlingSeq]
  rw [hcb, Nat.cast_mul, Nat.cast_ofNat]
  have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  have h2n_pow : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
    rw [mul_div_assoc, mul_pow, ← h4n]
  have hn_pow2 : ((n : ℝ) / Real.exp 1) ^ (2 * n) = (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have hsqrt4 : √(2 * (2 * (n : ℝ))) = 2 * √(n : ℝ) := by
    rw [show 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt2_sq : (√(2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hden_sq : ((n.factorial : ℝ) / (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)) ^ 2 =
      (n.factorial : ℝ) ^ 2 / (2 * (n : ℝ) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by
    rw [div_pow, mul_pow, hsqrt2_sq]
  rw [h2n_pow, hn_pow2, hsqrt4, Real.sqrt_mul Real.pi_pos.le, hden_sq]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqn_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hfac_ne, hpow_ne, h4_ne, hsqn_ne, hn_pos.ne']
  rw [hsqn_sq]

/-- Stirling asymptotic `\sqrt{n \pi} \cdot 2^{-2n} \binom{2n}{n} \to 1` as `n \to \infty`
(`\eqref{SA}`). -/
theorem tendsto_sqrt_pi_mul_centralBinomProb :
    Tendsto (fun n : ℕ ↦ √((n : ℝ) * π) * centralBinomProb n) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦
      √π * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2) atTop (𝓝 1) := by
    have h2n : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√π)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)
    have hnum : Tendsto (fun n : ℕ ↦ √π * Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√π * √π)) :=
      tendsto_const_nhds.mul h2n
    have hden := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
    have hne : (√π) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hdiv := hnum.div hden hne
    rwa [show √π * √π / (√π) ^ 2 = 1 by rw [← sq, div_self hne]] at hdiv
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [mul_comm (n : ℝ) π, centralBinomProb_eq_stirling (by omega)]

end CentralBinom

/-! ### 3. Sparre Andersen theorem for symmetric continuous random walks -/

section SparreAndersen

private lemma power_series_coeff_unique {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ n : ℕ, |c n| ≤ M)
    (hzero : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) → ∑' n : ℕ, c n * z ^ n = 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have habs_pos : 0 < |c n| := abs_pos.mpr hne
    have hbound : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) → |c n| ≤ 2 * M * z := fun z hz ↦ by
      have hz_pos : 0 < z := hz.1
      have hz_lt1 : z < 1 := by linarith [hz.2]
      have hsum : Summable (fun k : ℕ ↦ c k * z ^ k) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left M) fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
        exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hz_pos.le k)
      have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
      rw [hzero z hz] at hsplit
      have hhead : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = c n * z ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add]
      rw [hhead] at hsplit
      have hcn_eq : c n * z ^ n = -∑' k : ℕ, c (k + (n + 1)) * z ^ (k + (n + 1)) := by linarith
      have htail_sum : Summable (fun k : ℕ ↦ c (k + (n + 1)) * z ^ (k + (n + 1))) :=
        (summable_nat_add_iff (n + 1)).mpr hsum
      have htail_norm : Summable (fun k : ℕ ↦ M * z ^ (n + 1) * z ^ k) :=
        (summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left (M * z ^ (n + 1))
      have htail_le : |∑' k : ℕ, c (k + (n + 1)) * z ^ (k + (n + 1))| ≤
          M * z ^ (n + 1) / (1 - z) := by
        have h1 : ‖∑' k : ℕ, c (k + (n + 1)) * z ^ (k + (n + 1))‖ ≤
            ∑' k : ℕ, ‖c (k + (n + 1)) * z ^ (k + (n + 1))‖ :=
          norm_tsum_le_tsum_norm htail_sum.norm
        have h2 : ∑' k : ℕ, ‖c (k + (n + 1)) * z ^ (k + (n + 1))‖ ≤
            ∑' k : ℕ, M * z ^ (n + 1) * z ^ k := by
          refine htail_sum.norm.tsum_le_tsum (fun k ↦ ?_) htail_norm
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos, pow_add]
          calc |c (k + (n + 1))| * (z ^ k * z ^ (n + 1))
              ≤ M * (z ^ k * z ^ (n + 1)) := by gcongr; exact hc _
            _ = M * z ^ (n + 1) * z ^ k := by ring
        rw [tsum_mul_left, tsum_geometric_of_lt_one hz_pos.le hz_lt1, ← div_eq_mul_inv] at h2
        simpa [Real.norm_eq_abs] using h1.trans h2
      have hzn : |c n| * z ^ n ≤ M * z ^ (n + 1) / (1 - z) := by
        have := congrArg abs hcn_eq
        rw [abs_mul, abs_pow, abs_of_pos hz_pos, abs_neg] at this
        linarith
      have h1z : (1 / 2 : ℝ) ≤ 1 - z := by linarith [hz.2]
      have hdiv_le : M * z ^ (n + 1) / (1 - z) ≤ 2 * M * z * z ^ n := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - z), pow_succ]
        have hnn : 0 ≤ M * z * z ^ n :=
          mul_nonneg (mul_nonneg hM hz_pos.le) (pow_nonneg hz_pos.le n)
        nlinarith
      exact le_of_mul_le_mul_right (hzn.trans hdiv_le) (pow_pos hz_pos n)
    let z0 : ℝ := min (1 / 4 : ℝ) (|c n| / (4 * (M + 1)))
    have hz0_mem : z0 ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) :=
      ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hle := hbound z0 hz0_mem
    have hz0_le : z0 ≤ |c n| / (4 * (M + 1)) := min_le_right _ _
    have h2Mz : 2 * M * z0 ≤ |c n| / 2 := by
      calc 2 * M * z0 ≤ 2 * M * (|c n| / (4 * (M + 1))) := by gcongr
        _ = (M / (M + 1)) * (|c n| / 2) := by
            field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]; ring
        _ ≤ 1 * (|c n| / 2) := by
            gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = |c n| / 2 := one_mul _
    linarith

private lemma nullSingletonClass_conv_right {μ ν : Measure ℝ} [SFinite ν]
    [NullSingletonClass ν] :
    NullSingletonClass (μ ∗ ν) := by
  refine ⟨fun z ↦ ?_⟩
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton z),
    Measure.prod_apply (measurable_add (measurableSet_singleton z))]
  have hinner : ∀ x : ℝ, ν (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {z})) = 0 := fun x ↦ by
    have hset : (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {z})) = ({z - x} : Set ℝ) := by
      ext y; simp [eq_sub_iff_add_eq']
    rw [hset, measure_singleton]
  simp [hinner]

private lemma nullSingletonClass_walkSum_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hnoatom : NullSingletonClass (P.map (X 0)))
    {k : ℕ} (hk : 1 ≤ k) :
    NullSingletonClass (P.map (walkSum X k)) := by
  have hlaw := walkSum_hasLaw_convolutionPower hind hident k
  rw [hlaw.map_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Measure.convolutionPower_succ]
  have : IsFiniteMeasure ((P.map (X 0)).convolutionPower m) := inferInstance
  exact nullSingletonClass_conv_right

private lemma prob_walkSum_le_zero_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas_X : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (hnoatom : NullSingletonClass (P.map (X 0))) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | walkSum X k ω ≤ 0} = 1 / 2 := by
  have hmeas_S : Measurable (walkSum X k) :=
    Finset.measurable_sum _ fun j _ ↦ hmeas_X j
  have hnoatom_S : NullSingletonClass (P.map (walkSum X k)) :=
    nullSingletonClass_walkSum_law hind hident hnoatom hk
  have hzero_meas : P {ω | walkSum X k ω = 0} = 0 := by
    have hmap := Measure.map_apply (μ := P) hmeas_S (measurableSet_singleton (0 : ℝ))
    have hsing : (P.map (walkSum X k)) {0} = 0 := measure_singleton (0 : ℝ)
    simpa [Set.preimage, Set.mem_singleton_iff] using hmap.symm.trans hsing
  have hzero_real : P.real {ω | walkSum X k ω = 0} = 0 := by
    simp [Measure.real, hzero_meas]
  have hlt_half : P.real {ω | walkSum X k ω < 0} = 1 / 2 := by
    rw [ProbabilityTheory.prob_walkSum_lt_zero_of_symm hind hident hsymm k, hzero_real]
    norm_num
  have hdisj : Disjoint {ω | walkSum X k ω < 0} {ω | walkSum X k ω = 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
  have hunion : {ω | walkSum X k ω ≤ 0} =
      {ω | walkSum X k ω < 0} ∪ {ω | walkSum X k ω = 0} := by
    ext ω; simp [le_iff_lt_or_eq]
  rw [hunion, measureReal_union (μ := P) hdisj (hmeas_S (measurableSet_singleton (0 : ℝ))),
    hlt_half, hzero_real, add_zero]

/-- **Sparre Andersen exact theorem (`\eqref{SA}`)**: for a one-dimensional random walk
`S_n = X_1 + \dots + X_n` started at `S_0 = 0` with i.i.d. symmetric atomless real-valued
increments, the probability of remaining in the non-negative half-axis `[0, \infty)` for `n`
steps equals `2^{-2n} \binom{2n}{n}`. -/
theorem sparreAndersen_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (hnoatom : NullSingletonClass (P.map (X 0))) (n : ℕ) :
    halfLineSurvivalProb P X n 0 = centralBinomProb n := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ -X j ω
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hX_meas j).neg
  have hY_ident0 : ∀ j, IdentDistrib (Y j) (X 0) P P := fun j ↦
    ((hident j).comp measurable_neg).trans hsymm
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (hY_ident0 j).trans (hY_ident0 0).symm
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ ↦ (-·)) (fun _ ↦ measurable_neg)
  have hY_symm : IdentDistrib (fun ω ↦ -Y 0 ω) (Y 0) P P := by
    have hnn : (fun ω ↦ -Y 0 ω) = X 0 := by ext ω; simp [Y]
    rw [hnn]
    exact (hY_ident0 0).symm
  have hY_noatom : NullSingletonClass (P.map (Y 0)) := by
    rw [(hY_ident0 0).map_eq]; exact hnoatom
  have hsurv_eq : ∀ m : ℕ, halfLineSurvivalProb P X m 0 = weakSurvivalProb P Y m := fun m ↦ by
    rw [halfLineSurvivalProb_def, weakSurvivalProb_def]
    congr 1; ext ω
    simp [Y, walkSum_def, Finset.sum_neg_distrib]
  have hgf : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      ∑' m : ℕ, (weakSurvivalProb P Y m - centralBinomProb m) * u ^ m = 0 := fun u hu ↦ by
    have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_abs : |u| < 1 := abs_lt.mpr hu'
    have hsum1 : Summable (fun m : ℕ ↦ weakSurvivalProb P Y m * u ^ m) := by
      refine Summable.of_norm_bounded
        (summable_geometric_of_lt_one (abs_nonneg u) hu_abs) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weakSurvivalProb_nonneg P Y m), abs_pow]
      calc weakSurvivalProb P Y m * |u| ^ m ≤ 1 * |u| ^ m := by
            gcongr; exact weakSurvivalProb_le_one P Y m
        _ = |u| ^ m := one_mul _
    have hsum2 : Summable (fun m : ℕ ↦ centralBinomProb m * u ^ m) := by
      refine Summable.of_norm_bounded
        (summable_geometric_of_lt_one (abs_nonneg u) hu_abs) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (centralBinomProb_nonneg m), abs_pow]
      calc centralBinomProb m * |u| ^ m ≤ 1 * |u| ^ m := by
            gcongr; exact centralBinomProb_le_one m
        _ = |u| ^ m := one_mul _
    have h1 : ∑' m : ℕ, weakSurvivalProb P Y m * u ^ m =
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 - u)) := by
      have hsp := tsum_pow_mul_weakSurvivalProb_eq_exp hY_ind hY_ident hu'
      have hswap : (∑' m : ℕ, weakSurvivalProb P Y m * u ^ m) =
          ∑' m : ℕ, u ^ m * weakSurvivalProb P Y m := tsum_congr fun m ↦ mul_comm _ _
      rw [hswap, hsp]
      congr 1
      have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hu_abs).tsum_eq
      calc ∑' k : ℕ, u ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum Y (k + 1) ω ≤ 0}
          = ∑' k : ℕ, u ^ (k + 1) / ((k : ℝ) + 1) * (1 / 2 : ℝ) := by
            refine tsum_congr fun k ↦ ?_
            rw [prob_walkSum_le_zero_eq_half hY_meas hY_ind hY_ident hY_symm hY_noatom (by omega)]
        _ = (∑' k : ℕ, u ^ (k + 1) / ((k : ℝ) + 1)) * (1 / 2 : ℝ) := tsum_mul_right
        _ = (-Real.log (1 - u)) * (1 / 2 : ℝ) := by rw [hlog]
        _ = -(1 / 2 : ℝ) * Real.log (1 - u) := by ring
    have h2 := tsum_centralBinomProb_mul_pow hu'
    simp_rw [sub_mul]
    rw [hsum1.tsum_sub hsum2, h1, h2, sub_self]
  have hzero := power_series_coeff_unique (M := 2) zero_le_two (fun m ↦ by
    have h1 := abs_le.mpr
      ⟨by linarith [weakSurvivalProb_nonneg P Y m], weakSurvivalProb_le_one P Y m⟩
    have h2 := abs_le.mpr ⟨by linarith [centralBinomProb_nonneg m], centralBinomProb_le_one m⟩
    have htri := abs_sub_le (weakSurvivalProb P Y m) 0 (centralBinomProb m)
    rw [sub_zero, zero_sub, abs_neg] at htri
    linarith) hgf n
  rw [hsurv_eq n]
  linarith

/-- **Sparre Andersen asymptotic (`\eqref{SA}`)**: `\sqrt{n \pi} \, \phi_n(0) \to 1` as
`n \to \infty` for symmetric continuous i.i.d. random walks. -/
theorem sparreAndersen_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (hnoatom : NullSingletonClass (P.map (X 0))) :
    Tendsto (fun n : ℕ ↦ √((n : ℝ) * π) * halfLineSurvivalProb P X n 0) atTop (𝓝 1) := by
  refine tendsto_sqrt_pi_mul_centralBinomProb.congr fun n ↦ ?_
  rw [sparreAndersen_exact hX_meas hind hident hsymm hnoatom n]

end SparreAndersen

/-! ### 4. Spitzer's ratio limit identities (`\eqref{philimit}`) -/

section SpitzerLimit

/-- If `\phi_n(\xi) / \phi_n(0) \to \phi(\xi)` as `n \to \infty` (`\eqref{philimit}`) and
`\phi_n(0) = 2^{-2n} \binom{2n}{n}`, then `\sqrt{n\pi}\,\phi_n(\xi) \to \phi(\xi)`. -/
theorem tendsto_sqrt_pi_mul_of_ratio_tendsto {ϕ_seq : ℕ → ℝ → ℝ} {ϕ_lim : ℝ → ℝ} {ξ : ℝ}
    (h0 : ∀ n : ℕ, ϕ_seq n 0 = centralBinomProb n)
    (hratio : Tendsto (fun n : ℕ ↦ ϕ_seq n ξ / ϕ_seq n 0) atTop (𝓝 (ϕ_lim ξ))) :
    Tendsto (fun n : ℕ ↦ √((n : ℝ) * π) * ϕ_seq n ξ) atTop (𝓝 (ϕ_lim ξ)) := by
  have hprod := tendsto_sqrt_pi_mul_centralBinomProb.mul hratio
  rw [one_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  have hpos : 0 < centralBinomProb n := by
    rw [centralBinomProb_def]
    exact div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos n)) (by positivity)
  rw [h0 n]
  field_simp [hpos.ne']

/-- **Spitzer's limit integral equation (`\eqref{philimit}`)**: if `\phi_n` satisfies the
Wiener--Hopf recursion `\phi_{n+1}(\xi) = \int_0^\infty k(z - \xi) \phi_n(z) \, dz` and the
normalized ratios `\phi_n(z) / \phi_n(0)` converge pointwise to `\phi(z)` under an integrable
majorant, then `\phi(\xi) = \int_0^\infty k(z - \xi) \phi(z) \, dz` for every `\xi > 0`. -/
theorem integral_kernel_mul_limit_eq {k : ℝ → ℝ} {ϕ_seq : ℕ → ℝ → ℝ} {ϕ_lim : ℝ → ℝ}
    (hrec : ∀ n : ℕ, ∀ ξ ∈ Set.Ioi (0 : ℝ), ϕ_seq (n + 1) ξ = wienerHopfStep k (ϕ_seq n) ξ)
    (h0_pos : ∀ n : ℕ, 0 < ϕ_seq n 0)
    (h0_ratio : Tendsto (fun n : ℕ ↦ ϕ_seq n 0 / ϕ_seq (n + 1) 0) atTop (𝓝 1))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioi (0 : ℝ))
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun z ↦ k (z - ξ) * (ϕ_seq n z / ϕ_seq n 0)) (volume.restrict (Set.Ioi 0)))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Set.Ioi 0) volume)
    (hbound : ∀ n : ℕ, ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
      ‖k (z - ξ) * (ϕ_seq n z / ϕ_seq n 0)‖ ≤ bound z)
    (hlim : ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun n : ℕ ↦ ϕ_seq n z / ϕ_seq n 0) atTop (𝓝 (ϕ_lim z)))
    (hlim_ξ : Tendsto (fun n : ℕ ↦ ϕ_seq n ξ / ϕ_seq n 0) atTop (𝓝 (ϕ_lim ξ))) :
    ϕ_lim ξ = wienerHopfStep k ϕ_lim ξ := by
  have hlhs : Tendsto (fun n : ℕ ↦ ϕ_seq (n + 1) ξ / ϕ_seq (n + 1) 0) atTop (𝓝 (ϕ_lim ξ)) :=
    hlim_ξ.comp (tendsto_add_atTop_nat 1)
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ z in Set.Ioi (0 : ℝ), k (z - ξ) * (ϕ_seq n z / ϕ_seq n 0))
      atTop (𝓝 (wienerHopfStep k ϕ_lim ξ)) := by
    rw [wienerHopfStep_def]
    exact tendsto_integral_of_dominated_convergence bound hmeas hbound_int hbound
      (hlim.mono fun z hz ↦ tendsto_const_nhds.mul hz)
  have hrhs : Tendsto (fun n : ℕ ↦ ϕ_seq (n + 1) ξ / ϕ_seq (n + 1) 0)
      atTop (𝓝 (wienerHopfStep k ϕ_lim ξ)) := by
    have hprod := h0_ratio.mul hdct
    rw [one_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    rw [hrec n ξ hξ, wienerHopfStep_def]
    have heq_fn : (fun z : ℝ ↦ k (z - ξ) * (ϕ_seq n z / ϕ_seq n 0)) =
        (fun z : ℝ ↦ k (z - ξ) * ϕ_seq n z / ϕ_seq n 0) := by
      ext z; ring
    rw [heq_fn, integral_div]
    have h0n : ϕ_seq n 0 ≠ 0 := (h0_pos n).ne'
    have h0n1 : ϕ_seq (n + 1) 0 ≠ 0 := (h0_pos (n + 1)).ne'
    field_simp [h0n, h0n1]
  exact tendsto_nhds_unique hlhs hrhs

end SpitzerLimit

end Papers.arxiv_2311_12240
