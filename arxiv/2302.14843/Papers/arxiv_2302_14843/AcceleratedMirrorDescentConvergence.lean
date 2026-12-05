module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14843.AcceleratedMirrorDescent

/-!
# Accelerated Stochastic Mirror Descent: Rates and Witness (`arXiv:2302.14843`, Section 3.2)

This module proves the constant-parameter step-size corollary (`cor:acc-md-convergence-final`),
the time-varying step-size corollary (`cor:acc-md-convergence-final-vary`), the main Accelerated
Stochastic Mirror Descent high-probability convergence theorem (`thm:acc-md-convergence`, parts 1
and 2), and a concrete Rademacher non-vacuity witness on an arbitrary real normed vector space `E`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_14843.asmd_convergence_constant`: constant-parameter step-size guarantee
  `η_t = η * t` (`cor:acc-md-convergence-final`).
- `Papers.arxiv_2302_14843.asmd_convergence_varying`: time-varying step-size guarantee
  `η_t = min (t / (4 L)) (η / √t)` (`cor:acc-md-convergence-final-vary`).
- `Papers.arxiv_2302_14843.asmd_convergence`: main high-probability convergence theorem for
  Accelerated Stochastic Mirror Descent (`thm:acc-md-convergence`, parts 1 and 2).
- `Papers.arxiv_2302_14843.asmdWitnessState`,
  `Papers.arxiv_2302_14843.asmd_rademacher_witness`: concrete Rademacher non-vacuity witness.

## Source correspondence

- `appendix.tex:455-581`: `asmd_convergence_constant`.
- `appendix.tex:583-738`: `asmd_convergence_varying`.
- `appendix.tex:309-328`: `asmd_convergence`.

## Formalization Notes

- In `appendix.tex:458`, the statement of `cor:acc-md-convergence-final` prints
  `w_T = 1 / (3 σ^2 η^2 T (T + 1) (2 T + 1))`, whereas its proof at `appendix.tex:492` correctly
  sets `w_T = 1 / (2 σ^2 η^2 T (T + 1) (2 T + 1)) = 1 / (2 C)` so that `2 C log(1/δ) ≤ 12 σ^2 η^2
  T^3 log(1/δ)` (with `3`, `3 C = 18 σ^2 η^2 T^3` at `T = 1`, exceeding the claimed constant `12`).
  `asmd_convergence_constant` uses the proof's `w_T = 1 / (2 C)` and holds for all `T ≥ 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Auxiliary Lemmas -/

section AcceleratedHelpers

private lemma sum_sq_Icc_le_cube (T : ℕ) :
    ∑ i ∈ Finset.Icc 1 T, (i : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 := by
  calc
    ∑ i ∈ Finset.Icc 1 T, (i : ℝ) ^ 2 ≤ ∑ _i ∈ Finset.Icc 1 T, (T : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ by
        have hiT : (i : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
    _ = (T : ℝ) ^ 3 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private lemma asmd_zero_step_stationary {Ω E : Type*} [m0 : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {ψ : E → ℝ} {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ (fun _ ↦ (0 : ℝ)) x y z hn)
    (hz0 : ∀ ω, z 0 ω = xStar) :
    ∀ t ∈ Finset.Icc 0 T, ∀ ω, y t ω = xStar ∧ z t ω = xStar := by
  have hseq := isASMDSequence_iff.mp hasmd
  intro t ht ω
  rw [Finset.mem_Icc] at ht
  induction t with
  | zero => exact ⟨(hseq.1 ω).2.trans (hz0 ω), hz0 ω⟩
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le ht.2
    obtain ⟨hy_prev, hz_prev⟩ := ih ⟨Nat.zero_le k, hk_le⟩
    have hk_mem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, ht.2⟩
    have hstep := (hseq.2.2 (k + 1) hk_mem).2 ω
    have hmin_k := hstep.2.1
    simp only [Nat.add_sub_cancel, zero_smul] at hmin_k
    have hmem_prev := ((hseq.2.1 k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk_le⟩)).2.2 ω).2
    have hmem_curr := ((hseq.2.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht.2⟩)).2.2 ω).2
    have hz_curr : z (k + 1) ω = xStar :=
      (eq_of_isMinOn_bregmanProxObj_zero hψ hmem_prev hmem_curr
        (hψ_diff _ hmem_prev) hmin_k).trans hz_prev
    have hy_curr : y (k + 1) ω = xStar := by
      have hy_eq := hstep.2.2
      simp only [Nat.add_sub_cancel, hy_prev, hz_curr] at hy_eq
      rw [hy_eq, ← add_smul]; simp
    exact ⟨hy_curr, hz_curr⟩

end AcceleratedHelpers

/-! ### Step-Size Corollaries (`cor:acc-md-convergence-final*`) and `thm:acc-md-convergence` -/

section ConvergenceCorollaries

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure[m0] Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant-parameter step-size high-probability convergence for Accelerated Stochastic Mirror
Descent with `η_t = η * t` (`cor:acc-md-convergence-final`, using `appendix.tex:492`'s
`w_T = 1 / (2 σ^2 η^2 T (T + 1) (2 T + 1))`). -/
theorem asmd_convergence_constant (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ η δ : ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ u ∈ 𝒳, f xStar ≤ f u)
    (hL : 0 ≤ L) (hη : 0 < η) (hLη : L * η ≤ 1 / 4) (hδ : 0 < δ)
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ (fun t ↦ η * (t : ℝ)) x y z hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      bregmanDivergence ψ xStar (z T ω) ≤
        2 * bregmanDivergence ψ xStar (z 0 ω) +
          12 * (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2) * η ^ 2 * (T : ℝ) ^ 3 ∧
      f (y T ω) - f xStar ≤
        4 * bregmanDivergence ψ xStar (z 0 ω) / (η * (T : ℝ) ^ 2) +
          24 * (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2) * η * (T : ℝ)} := by
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) measureReal_nonneg
  push Not at hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hprob := asmd_backward_weight_bound ℱ hT hf hgradf hsmooth hψ hψ_diff hψ_fderiv_cont
    hxStar hmin hδ
    (fun t ht ↦ mul_pos hη (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1))
    (fun t _ ↦ by
      have hfrac : 2 * (t : ℝ) / ((t : ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hprod : L * asmdAlpha t * (η * (t : ℝ)) = (L * η) * (2 * (t : ℝ) / ((t : ℝ) + 1)) := by
        rw [asmdAlpha_def]; ring
      rw [hprod]; nlinarith [mul_nonneg hL hη.le])
    (fun t ht ↦ by
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp ht).1; omega), Nat.cast_one]
      refine le_of_eq ?_
      calc
        η * (t : ℝ) * (1 - asmdAlpha t) / asmdAlpha t
            = η * (t : ℝ) * ((1 - asmdAlpha t) / asmdAlpha t) := by ring
        _ = η * (t : ℝ) * (((t : ℝ) - 1) / 2) := by rw [one_sub_asmdAlpha_div]
        _ = η * ((t - 1 : ℕ) : ℝ) * ((((t - 1 : ℕ) : ℝ) + 1) / 2) := by rw [hcast]; ring
        _ = η * ((t - 1 : ℕ) : ℝ) / asmdAlpha (t - 1) := by rw [← inv_asmdAlpha (t - 1)]; ring)
    hasmd hξm hξ_mean hξ_sg
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, (η * (t : ℝ)) ^ 2 ≤ η ^ 2 * (T : ℝ) ^ 3 := by
    have heq : ∑ t ∈ Finset.Icc 1 T, (η * (t : ℝ)) ^ 2 =
        η ^ 2 * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left (sum_sq_Icc_le_cube T) (sq_nonneg η)
  have hseq := isASMDSequence_iff.mp hasmd
  set M : ℝ := G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hcomb : (η * (T : ℝ) * ((T : ℝ) + 1) / 2) * (f (y T ω) - f xStar) +
      bregmanDivergence ψ xStar (z T ω) ≤
      2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (T : ℝ) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 12 * M by positivity)
    linarith
  have hDT_nn : 0 ≤ bregmanDivergence ψ xStar (z T ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      ((hseq.2.1 T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩)).2.2 ω).2
      (hψ_diff _ ((hseq.2.1 T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩)).2.2 ω).2))
  have hfT_nn : 0 ≤ f (y T ω) - f xStar :=
    sub_nonneg.mpr (hmin _ ((hseq.2.1 T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩)).2.2 ω).1)
  have hterm_nn : 0 ≤ (η * (T : ℝ) * ((T : ℝ) + 1) / 2) * (f (y T ω) - f xStar) :=
    mul_nonneg (by positivity) hfT_nn
  refine ⟨by linarith, ?_⟩
  have hcoef_ge : η * (T : ℝ) ^ 2 / 2 ≤ η * (T : ℝ) * ((T : ℝ) + 1) / 2 := by nlinarith [hη, hT_pos]
  have hobj : (η * (T : ℝ) ^ 2 / 2) * (f (y T ω) - f xStar) ≤
      2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (T : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hcoef_ge hfT_nn
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hobj (show (0 : ℝ) ≤ 2 / (η * (T : ℝ) ^ 2) by positivity)
  have hlhs : 2 / (η * (T : ℝ) ^ 2) * ((η * (T : ℝ) ^ 2 / 2) * (f (y T ω) - f xStar)) =
      f (y T ω) - f xStar := by
    field_simp [hη.ne', hT_pos.ne']
  have hrhs : 2 / (η * (T : ℝ) ^ 2) *
      (2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (T : ℝ) ^ 3) =
      4 * bregmanDivergence ψ xStar (z 0 ω) / (η * (T : ℝ) ^ 2) + 24 * M * η * (T : ℝ) := by
    field_simp [hη.ne', hT_pos.ne']; ring
  rwa [hlhs, hrhs] at hdiv

/-- Time-varying step-size high-probability convergence for Accelerated Stochastic Mirror Descent
with `η_t = min (t / (4 L)) (η / √t)` (`cor:acc-md-convergence-final-vary`). -/
theorem asmd_convergence_varying (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ η δ : ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ u ∈ 𝒳, f xStar ≤ f u)
    (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hasmd : IsASMDSequence ℱ T 𝒳 ψ
      (fun t ↦ min ((t : ℝ) / (4 * L)) (η / Real.sqrt (t : ℝ))) x y z hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      bregmanDivergence ψ xStar (z T ω) ≤
        2 * bregmanDivergence ψ xStar (z 0 ω) +
          12 * (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2) * η ^ 2 * (1 + Real.log (T : ℝ)) ∧
      f (y T ω) - f xStar ≤
        16 * L / (T : ℝ) ^ 2 * bregmanDivergence ψ xStar (z 0 ω) +
          2 / (Real.sqrt (T : ℝ) * η) *
            (2 * bregmanDivergence ψ xStar (z 0 ω) +
              12 * (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2) * η ^ 2 *
                (1 + Real.log (T : ℝ)))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) measureReal_nonneg
  push Not at hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  let ηs : ℕ → ℝ := fun t ↦ min ((t : ℝ) / (4 * L)) (η / Real.sqrt (t : ℝ))
  have hηs_pos : ∀ t ∈ Finset.Icc 1 T, 0 < ηs t := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
    exact lt_min (by positivity) (div_pos hη (Real.sqrt_pos.mpr ht_pos))
  have hprob := asmd_backward_weight_bound ℱ hT hf hgradf hsmooth hψ hψ_diff hψ_fderiv_cont
    hxStar hmin hδ hηs_pos
    (fun t _ ↦ by
      have hLηt : L * ηs t ≤ (t : ℝ) / 4 := by
        calc
          L * ηs t ≤ L * ((t : ℝ) / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le
          _ = (t : ℝ) / 4 := by field_simp [hL.ne']
      have hprod : L * asmdAlpha t * ηs t ≤ (t : ℝ) / (2 * ((t : ℝ) + 1)) := by
        rw [show L * asmdAlpha t * ηs t = asmdAlpha t * (L * ηs t) by ring, asmdAlpha_def]
        calc
          2 / ((t : ℝ) + 1) * (L * ηs t) ≤ 2 / ((t : ℝ) + 1) * ((t : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hLηt (by positivity)
          _ = (t : ℝ) / (2 * ((t : ℝ) + 1)) := by
            field_simp [show (t : ℝ) + 1 ≠ 0 by positivity]; ring
      have hhalf : (t : ℝ) / (2 * ((t : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith)
    (fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      have htm1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
        have : (2 : ℝ) ≤ t := by exact_mod_cast ht.1
        linarith
      have ht_pos : (0 : ℝ) < t := by linarith
      have hstep_η : ηs t * ((t : ℝ) - 1) ≤ ηs (t - 1) * (t : ℝ) := by
        dsimp [ηs]
        rw [hcast, min_mul_of_nonneg _ _ htm1_pos.le, min_mul_of_nonneg _ _ ht_pos.le]
        refine min_le_min (le_of_eq (by ring)) ?_
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_div_iff₀ (Real.sqrt_pos.mpr ht_pos) (Real.sqrt_pos.mpr htm1_pos)]
        have hmul1 : ((t : ℝ) - 1) * Real.sqrt ((t : ℝ) - 1) ≤ (t : ℝ) * Real.sqrt (t : ℝ) :=
          mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) ht_pos.le
        nlinarith [hη]
      have hl : ηs t * (1 - asmdAlpha t) / asmdAlpha t = ηs t * ((t : ℝ) - 1) / 2 := by
        calc
          ηs t * (1 - asmdAlpha t) / asmdAlpha t =
              ηs t * ((1 - asmdAlpha t) / asmdAlpha t) := by ring
          _ = ηs t * (((t : ℝ) - 1) / 2) := by rw [one_sub_asmdAlpha_div]
          _ = ηs t * ((t : ℝ) - 1) / 2 := by ring
      have hr : ηs (t - 1) / asmdAlpha (t - 1) = ηs (t - 1) * (t : ℝ) / 2 := by
        calc
          ηs (t - 1) / asmdAlpha (t - 1) = ηs (t - 1) * (1 / asmdAlpha (t - 1)) := by ring
          _ = ηs (t - 1) * ((((t - 1 : ℕ) : ℝ) + 1) / 2) := by rw [inv_asmdAlpha]
          _ = ηs (t - 1) * (t : ℝ) / 2 := by rw [hcast]; ring
      rw [hl, hr]; linarith)
    hasmd hξm hξ_mean hξ_sg
  have hS_log : ∑ i ∈ Finset.Icc 1 T, ηs i ^ 2 ≤ η ^ 2 * (1 + Real.log (T : ℝ)) := by
    have hsum_le : ∑ i ∈ Finset.Icc 1 T, ηs i ^ 2 ≤
        η ^ 2 * ∑ i ∈ Finset.Icc 1 T, (1 : ℝ) / (i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
      have hsq : ηs i ^ 2 ≤ (η / Real.sqrt (i : ℝ)) ^ 2 := by
        have h1 : ηs i ≤ η / Real.sqrt (i : ℝ) := min_le_right _ _
        have h0 : 0 ≤ ηs i := (hηs_pos i hi).le
        nlinarith
      refine hsq.trans (le_of_eq ?_)
      rw [div_pow, Real.sq_sqrt hi_pos.le]; ring
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hT) (sq_nonneg η))
  have hS_cube : ∑ i ∈ Finset.Icc 1 T, ηs i ^ 2 ≤ (T : ℝ) ^ 3 / (16 * L ^ 2) := by
    calc
      ∑ i ∈ Finset.Icc 1 T, ηs i ^ 2 ≤ ∑ i ∈ Finset.Icc 1 T, ((T : ℝ) / (4 * L)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiT : (i : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        have hle : ηs i ≤ (T : ℝ) / (4 * L) :=
          (min_le_left _ _).trans (div_le_div_of_nonneg_right hiT (by positivity))
        have h0 : 0 ≤ ηs i := (hηs_pos i hi).le
        nlinarith
      _ = (T : ℝ) ^ 3 / (16 * L ^ 2) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hseq := isASMDSequence_iff.mp hasmd
  set M : ℝ := G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hD0_nn : 0 ≤ bregmanDivergence ψ xStar (z 0 ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      ((hseq.2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩)).2.2 ω).2
      (hψ_diff _ ((hseq.2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩)).2.2 ω).2))
  have hDT_nn : 0 ≤ bregmanDivergence ψ xStar (z T ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      ((hseq.2.1 T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩)).2.2 ω).2
      (hψ_diff _ ((hseq.2.1 T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩)).2.2 ω).2))
  have hfT_nn : 0 ≤ f (y T ω) - f xStar :=
    sub_nonneg.mpr (hmin _ ((hseq.2.1 T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩)).2.2 ω).1)
  have hcomb_log : (ηs T * ((T : ℝ) + 1) / 2) * (f (y T ω) - f xStar) +
      bregmanDivergence ψ xStar (z T ω) ≤
      2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hS_log (show (0 : ℝ) ≤ 12 * M by positivity)
    linarith
  have hBreg : bregmanDivergence ψ xStar (z T ω) ≤
      2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ)) := by
    have hterm_nn : 0 ≤ (ηs T * ((T : ℝ) + 1) / 2) * (f (y T ω) - f xStar) :=
      mul_nonneg (div_nonneg (mul_nonneg (hηs_pos T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)).le
        (by positivity)) (by norm_num)) hfT_nn
    linarith
  refine ⟨hBreg, ?_⟩
  rcases le_or_gt ((T : ℝ) / (4 * L)) (η / Real.sqrt (T : ℝ)) with hcase | hcase
  · have hηT : ηs T = (T : ℝ) / (4 * L) := min_eq_left hcase
    have hcoef_ge : (T : ℝ) ^ 2 / (8 * L) ≤ ηs T * ((T : ℝ) + 1) / 2 := by
      rw [hηT, show (T : ℝ) / (4 * L) * ((T : ℝ) + 1) / 2 = (T : ℝ) * ((T : ℝ) + 1) / (8 * L) by
        ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hT_pos]) (by positivity)
    have hobj : ((T : ℝ) ^ 2 / (8 * L)) * (f (y T ω) - f xStar) ≤
        2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * ((T : ℝ) ^ 3 / (16 * L ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hcoef_ge hfT_nn
      have h2 := mul_le_mul_of_nonneg_left hS_cube (show (0 : ℝ) ≤ 12 * M by positivity)
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hobj (show (0 : ℝ) ≤ 8 * L / (T : ℝ) ^ 2 by positivity)
    have hlhs : 8 * L / (T : ℝ) ^ 2 * (((T : ℝ) ^ 2 / (8 * L)) * (f (y T ω) - f xStar)) =
        f (y T ω) - f xStar := by
      field_simp [hL.ne', hT_pos.ne']
    have hrhs : 8 * L / (T : ℝ) ^ 2 * (2 * bregmanDivergence ψ xStar (z 0 ω) +
        12 * M * ((T : ℝ) ^ 3 / (16 * L ^ 2))) =
        16 * L / (T : ℝ) ^ 2 * bregmanDivergence ψ xStar (z 0 ω) + 6 * M * (T : ℝ) / L := by
      field_simp [hL.ne', hT_pos.ne']; ring
    rw [hlhs, hrhs] at hdiv
    have hT_le_4Lη : (T : ℝ) / L ≤ 4 * η / Real.sqrt (T : ℝ) := by
      rw [div_le_div_iff₀ hL (Real.sqrt_pos.mpr hT_pos)]
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hT_pos)] at hcase
      linarith
    have hterm2 : 6 * M * (T : ℝ) / L ≤ 24 * M * η / Real.sqrt (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hT_le_4Lη (show (0 : ℝ) ≤ 6 * M by positivity)
      linarith [show 6 * M * ((T : ℝ) / L) = 6 * M * (T : ℝ) / L by ring,
        show 6 * M * (4 * η / Real.sqrt (T : ℝ)) = 24 * M * η / Real.sqrt (T : ℝ) by ring]
    have hterm3 : 24 * M * η / Real.sqrt (T : ℝ) ≤
        2 / (Real.sqrt (T : ℝ) * η) *
          (2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ))) := by
      have h1 : 24 * M * η / Real.sqrt (T : ℝ) =
          2 / (Real.sqrt (T : ℝ) * η) * (12 * M * η ^ 2) := by
        field_simp [(Real.sqrt_pos.mpr hT_pos).ne', hη.ne']; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : 12 * M * η ^ 2 ≤ 12 * M * η ^ 2 * (1 + Real.log (T : ℝ)) := by
        nlinarith [mul_nonneg hM_nn (sq_nonneg η), hlogT_nn]
      linarith
    linarith
  · have hηT : ηs T = η / Real.sqrt (T : ℝ) := min_eq_right hcase.le
    have hcoef_ge : Real.sqrt (T : ℝ) * η / 2 ≤ ηs T * ((T : ℝ) + 1) / 2 := by
      rw [hηT]
      have h1 : Real.sqrt (T : ℝ) * η / 2 = (η / Real.sqrt (T : ℝ)) * (T : ℝ) / 2 := by
        rw [show (η / Real.sqrt (T : ℝ)) * (T : ℝ) / 2 = ((T : ℝ) / Real.sqrt (T : ℝ)) * η / 2 by
          ring, Real.div_sqrt]
      rw [h1]
      have h3 := mul_le_mul_of_nonneg_left (show (T : ℝ) ≤ (T : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ η / Real.sqrt (T : ℝ) by positivity)
      linarith
    have hobj : (Real.sqrt (T : ℝ) * η / 2) * (f (y T ω) - f xStar) ≤
        2 * bregmanDivergence ψ xStar (z 0 ω) + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hcoef_ge hfT_nn
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hobj
      (show (0 : ℝ) ≤ 2 / (Real.sqrt (T : ℝ) * η) by positivity)
    have hlhs : 2 / (Real.sqrt (T : ℝ) * η) *
        ((Real.sqrt (T : ℝ) * η / 2) * (f (y T ω) - f xStar)) = f (y T ω) - f xStar := by
      field_simp [(Real.sqrt_pos.mpr hT_pos).ne', hη.ne']
    rw [hlhs] at hdiv
    have hnonneg : 0 ≤ 16 * L / (T : ℝ) ^ 2 * bregmanDivergence ψ xStar (z 0 ω) := by positivity
    linarith

/-- Main high-probability convergence theorem for Accelerated Stochastic Mirror Descent
(`thm:acc-md-convergence`, parts 1 and 2). -/
theorem asmd_convergence (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G L σ δ : ℝ}
    {x y z : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar z₀ : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ u ∈ 𝒳, HasFDerivWithinAt f (gradf u) 𝒳 u)
    (hsmooth : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      f v ≤ f u + gradf u (v - u) + G * ‖v - u‖ + (L / 2) * ‖v - u‖ ^ 2)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ u ∈ 𝒳, DifferentiableAt ℝ ψ u)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ u ∈ 𝒳, f xStar ≤ f u)
    (hz₀ : z₀ ∈ 𝒳) (hz0 : ∀ ω, z 0 ω = z₀) (hL : 0 < L) (hδ : 0 < δ)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    (IsASMDSequence ℱ T 𝒳 ψ
        (fun t ↦ min ((t : ℝ) / (4 * L))
          (Real.sqrt (bregmanDivergence ψ xStar z₀) * (t : ℝ) /
            (Real.sqrt 6 * Real.sqrt (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) *
              (T : ℝ) ^ ((3 : ℝ) / 2)))) x y z hn →
      1 - δ ≤ P.real {ω |
        bregmanDivergence ψ xStar (z T ω) ≤ 4 * bregmanDivergence ψ xStar z₀ ∧
        f (y T ω) - f xStar ≤
          16 * L * bregmanDivergence ψ xStar z₀ / (T : ℝ) ^ 2 +
            8 * Real.sqrt 6 / Real.sqrt (T : ℝ) *
              Real.sqrt (bregmanDivergence ψ xStar z₀ *
                (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2))}) ∧
    (IsASMDSequence ℱ T 𝒳 ψ
        (fun t ↦ min ((t : ℝ) / (4 * L))
          (Real.sqrt (bregmanDivergence ψ xStar z₀) /
            (Real.sqrt 6 * Real.sqrt (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) *
              Real.sqrt (t : ℝ)))) x y z hn →
      1 - δ ≤ P.real {ω |
        bregmanDivergence ψ xStar (z T ω) ≤
          2 * (2 + Real.log (T : ℝ)) * bregmanDivergence ψ xStar z₀ ∧
        f (y T ω) - f xStar ≤
          16 * L * bregmanDivergence ψ xStar z₀ / (T : ℝ) ^ 2 +
            4 * Real.sqrt 6 * (2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ) *
              Real.sqrt (bregmanDivergence ψ xStar z₀ *
                (G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2))}) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hσ : 0 < σ := (hξ_sg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  set D₀ : ℝ := bregmanDivergence ψ xStar z₀
  set M : ℝ := G ^ 2 + (1 + Real.log (1 / δ)) * σ ^ 2
  have hM_eq : G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ)) = M := by dsimp [M]; ring
  have hD₀_nn : 0 ≤ D₀ := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar hz₀ (hψ_diff z₀ hz₀))
  have hzero_case : ∀ {c₁ c₂ : ℝ}, D₀ = 0 →
      IsASMDSequence ℱ T 𝒳 ψ (fun _ ↦ (0 : ℝ)) x y z hn →
      1 - δ ≤ P.real {ω |
        bregmanDivergence ψ xStar (z T ω) ≤ c₁ * D₀ ∧
        f (y T ω) - f xStar ≤
          16 * L * D₀ / (T : ℝ) ^ 2 + c₂ * Real.sqrt (D₀ * M)} := by
    intro c₁ c₂ hD₀_eq hasmd0
    have hz0_star : z₀ = xStar := by
      have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar hz₀ (hψ_diff z₀ hz₀)
      have hnorm0 : ‖xStar - z₀‖ = 0 := by nlinarith [sq_nonneg ‖xStar - z₀‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    have hstat := asmd_zero_step_stationary ℱ T hψ hψ_diff hasmd0 (fun ω ↦ (hz0 ω).trans hz0_star)
    have huniv : {ω | bregmanDivergence ψ xStar (z T ω) ≤ c₁ * D₀ ∧
        f (y T ω) - f xStar ≤ 16 * L * D₀ / (T : ℝ) ^ 2 + c₂ * Real.sqrt (D₀ * M)} = Set.univ := by
      ext ω
      obtain ⟨hyT, hzT⟩ := hstat T (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩) ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, hD₀_eq, mul_zero, zero_mul,
        zero_div, Real.sqrt_zero, add_zero, hyT, hzT, bregmanDivergence_self, sub_self, le_refl,
        and_self]
    rw [huniv]; simp [measureReal_def]; linarith
  have hrpow : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * Real.sqrt (T : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hT_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  constructor <;> intro hasmd
  · by_cases hδ1 : 1 ≤ δ
    · exact le_trans (by linarith) measureReal_nonneg
    push Not at hδ1
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rcases eq_or_lt_of_le hD₀_nn with hD₀_eq | hD₀_pos
    · have hη0 : (fun t : ℕ ↦ min ((t : ℝ) / (4 * L))
          (Real.sqrt D₀ * (t : ℝ) /
            (Real.sqrt 6 * Real.sqrt (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) *
              (T : ℝ) ^ ((3 : ℝ) / 2)))) = fun _ ↦ (0 : ℝ) := by
        ext t; rw [← hD₀_eq, Real.sqrt_zero, zero_mul, zero_div, min_eq_right (by positivity)]
      rw [hη0] at hasmd
      exact hzero_case hD₀_eq.symm hasmd
    · let η : ℝ := min (1 / (4 * L))
        (Real.sqrt D₀ / (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ))))
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      have hLη : L * η ≤ 1 / 4 := by
        calc
          L * η ≤ L * (1 / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le
          _ = 1 / 4 := by field_simp [hL.ne']
      have hη_eq : (fun t : ℕ ↦ min ((t : ℝ) / (4 * L))
          (Real.sqrt D₀ * (t : ℝ) /
            (Real.sqrt 6 * Real.sqrt (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) *
              (T : ℝ) ^ ((3 : ℝ) / 2)))) = fun t : ℕ ↦ η * (t : ℝ) := by
        ext t; dsimp [η]
        rw [hM_eq, hrpow, min_mul_of_nonneg _ _ (Nat.cast_nonneg t)]
        congr 1 <;> ring
      rw [hη_eq] at hasmd
      have hcor := asmd_convergence_constant ℱ hT hf hgradf hsmooth hψ hψ_diff hψ_fderiv_cont
        hxStar hmin hL.le hη_pos hLη hδ hasmd hξm hξ_mean hξ_sg
      refine hcor.trans (measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, hz0 ω] at hω ⊢
      have hη_le_r : η ≤ Real.sqrt D₀ /
          (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ))) := min_le_right _ _
      have hη_sq_T3 : η ^ 2 * (T : ℝ) ^ 3 ≤ D₀ / (6 * M) := by
        have hsq : η ^ 2 ≤ (Real.sqrt D₀ /
            (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)))) ^ 2 :=
          sq_le_sq' (by linarith [hη_pos.le]) hη_le_r
        have hrhs : (Real.sqrt D₀ /
            (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)))) ^ 2 * (T : ℝ) ^ 3 =
            D₀ / (6 * M) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD₀_pos.le,
            Real.sq_sqrt (by positivity), Real.sq_sqrt hM_pos.le, Real.sq_sqrt hT_pos.le]
          field_simp [hM_pos.ne', hT_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ 3)
        linarith
      have hBreg : 2 * D₀ + 12 * M * η ^ 2 * (T : ℝ) ^ 3 ≤ 4 * D₀ := by
        have h1 : 12 * M * (η ^ 2 * (T : ℝ) ^ 3) ≤ 12 * M * (D₀ / (6 * M)) :=
          mul_le_mul_of_nonneg_left hη_sq_T3 (by positivity)
        have h2 : 12 * M * (D₀ / (6 * M)) = 2 * D₀ := by field_simp [hM_pos.ne']; ring
        linarith
      have hinv_η : 1 / η ≤ 4 * L +
          Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)) / Real.sqrt D₀ := by
        rcases le_total (1 / (4 * L))
            (Real.sqrt D₀ / (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)))) with
            h | h
        · rw [show η = 1 / (4 * L) from min_eq_left h, one_div_one_div]
          linarith [show (0 : ℝ) ≤ Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)) /
            Real.sqrt D₀ by positivity]
        · rw [show η = Real.sqrt D₀ /
              (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ))) from min_eq_right h,
            one_div_div]
          linarith [show (0 : ℝ) ≤ 4 * L by positivity]
      have hterm1 : 4 * D₀ / (η * (T : ℝ) ^ 2) ≤
          16 * L * D₀ / (T : ℝ) ^ 2 +
            4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by
        have hmul := mul_le_mul_of_nonneg_left hinv_η
          (show (0 : ℝ) ≤ 4 * D₀ / (T : ℝ) ^ 2 by positivity)
        have hsqrt_id : 4 * D₀ / (T : ℝ) ^ 2 *
            (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)) / Real.sqrt D₀) =
            4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by
          rw [Real.sqrt_mul hD₀_pos.le]
          have h2 : (T : ℝ) * Real.sqrt (T : ℝ) / (T : ℝ) ^ 2 = 1 / Real.sqrt (T : ℝ) := by
            rw [div_eq_div_iff (by positivity) (Real.sqrt_pos.mpr hT_pos).ne', one_mul, mul_assoc,
              Real.mul_self_sqrt hT_pos.le, sq]
          rw [show 4 * D₀ / (T : ℝ) ^ 2 *
              (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)) / Real.sqrt D₀) =
            4 * Real.sqrt 6 * (D₀ / Real.sqrt D₀) * Real.sqrt M *
              ((T : ℝ) * Real.sqrt (T : ℝ) / (T : ℝ) ^ 2) by ring, Real.div_sqrt, h2]
          ring
        linarith [show 4 * D₀ / (η * (T : ℝ) ^ 2) = 4 * D₀ / (T : ℝ) ^ 2 * (1 / η) by ring,
          show 4 * D₀ / (T : ℝ) ^ 2 * (4 * L + Real.sqrt 6 * Real.sqrt M *
            ((T : ℝ) * Real.sqrt (T : ℝ)) / Real.sqrt D₀) =
            16 * L * D₀ / (T : ℝ) ^ 2 + 4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) by
            rw [mul_add, hsqrt_id]; ring]
      have hterm2 : 24 * M * η * (T : ℝ) ≤
          4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by
        have hmul := mul_le_mul_of_nonneg_left hη_le_r
          (show (0 : ℝ) ≤ 24 * M * (T : ℝ) by positivity)
        have hsimp : 24 * M * (T : ℝ) *
            (Real.sqrt D₀ / (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)))) =
            4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by
          rw [Real.sqrt_mul hD₀_pos.le]
          have h1 : 24 / Real.sqrt 6 = 4 * Real.sqrt 6 := by
            rw [show (24 : ℝ) = 4 * (Real.sqrt 6 * Real.sqrt 6) by
              linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]]
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
          rw [show 24 * M * (T : ℝ) *
              (Real.sqrt D₀ / (Real.sqrt 6 * Real.sqrt M * ((T : ℝ) * Real.sqrt (T : ℝ)))) =
            (24 / Real.sqrt 6) * (M / Real.sqrt M) * Real.sqrt D₀ *
              ((T : ℝ) / ((T : ℝ) * Real.sqrt (T : ℝ))) by ring,
            h1, Real.div_sqrt, div_mul_eq_div_div, div_self hT_pos.ne']
          ring
        linarith
      exact ⟨hω.1.trans hBreg, by
        have h8 : 4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) +
            4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) =
            8 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by ring
        linarith [hω.2]⟩
  · by_cases hδ1 : 1 ≤ δ
    · exact le_trans (by linarith) measureReal_nonneg
    push Not at hδ1
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rcases eq_or_lt_of_le hD₀_nn with hD₀_eq | hD₀_pos
    · have hη0 : (fun t : ℕ ↦ min ((t : ℝ) / (4 * L))
          (Real.sqrt D₀ /
            (Real.sqrt 6 * Real.sqrt (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) *
              Real.sqrt (t : ℝ)))) = fun _ ↦ (0 : ℝ) := by
        ext t; rw [← hD₀_eq, Real.sqrt_zero, zero_div, min_eq_right (by positivity)]
      rw [hη0] at hasmd
      exact hzero_case hD₀_eq.symm hasmd
    · let η : ℝ := Real.sqrt D₀ / (Real.sqrt 6 * Real.sqrt M)
      have hη_pos : 0 < η := by dsimp [η]; positivity
      have hη_eq : (fun t : ℕ ↦ min ((t : ℝ) / (4 * L))
          (Real.sqrt D₀ /
            (Real.sqrt 6 * Real.sqrt (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) *
              Real.sqrt (t : ℝ)))) =
          fun t : ℕ ↦ min ((t : ℝ) / (4 * L)) (η / Real.sqrt (t : ℝ)) := by
        ext t; dsimp [η]; rw [hM_eq]; congr 1; ring
      rw [hη_eq] at hasmd
      have hcor := asmd_convergence_varying ℱ hT hf hgradf hsmooth hψ hψ_diff hψ_fderiv_cont
        hxStar hmin hL hη_pos hδ hasmd hξm hξ_mean hξ_sg
      refine hcor.trans (measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, hz0 ω] at hω ⊢
      have hη_sq : η ^ 2 = D₀ / (6 * M) := by
        dsimp [η]
        rw [div_pow, mul_pow, Real.sq_sqrt hD₀_pos.le, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hM_pos.le]
      have hterm1 : 2 * D₀ + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ)) =
          2 * (2 + Real.log (T : ℝ)) * D₀ := by
        rw [hη_sq]; field_simp [hM_pos.ne']; ring
      have hD_div_η : D₀ / η = Real.sqrt 6 * Real.sqrt (D₀ * M) := by
        dsimp [η]
        rw [Real.sqrt_mul hD₀_pos.le, div_div_eq_mul_div, mul_div_right_comm, Real.div_sqrt]
        ring
      have hterm2 : 16 * L / (T : ℝ) ^ 2 * D₀ +
          2 / (Real.sqrt (T : ℝ) * η) * (2 * D₀ + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ))) =
          16 * L * D₀ / (T : ℝ) ^ 2 +
            4 * Real.sqrt 6 * (2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by
        rw [hterm1, show 16 * L / (T : ℝ) ^ 2 * D₀ +
            2 / (Real.sqrt (T : ℝ) * η) * (2 * (2 + Real.log (T : ℝ)) * D₀) =
          16 * L * D₀ / (T : ℝ) ^ 2 + 4 * (2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ) * (D₀ / η)
          by ring, hD_div_η]
        ring
      exact ⟨hterm1 ▸ hω.1, hterm2 ▸ hω.2⟩

end ConvergenceCorollaries

/-! ### Non-Vacuity Witness on the Rademacher Product Space -/

section NonVacuityWitness

/-- Projected Euclidean ASMD state `(y_t, z_t)` on `[-1, 1]` with `f(x) = (1/2) x^2`,
`ψ(x) = (1/2) x^2`, `L = 1`, `G = 0`, and Rademacher noise `rademacherNoise T 1`. -/
noncomputable def asmdWitnessState (T : ℕ) (η : ℕ → ℝ) : ℕ → (Fin T → Bool) → ℝ × ℝ
  | 0 => fun _ ↦ (1, 1)
  | t + 1 => fun ω ↦
    let prev := asmdWitnessState T η t ω
    let α := asmdAlpha (t + 1)
    let x_curr := (1 - α) * prev.1 + α * prev.2
    let z_next := max (-1) (min 1 (prev.2 - η (t + 1) * (x_curr + rademacherNoise T 1 (t + 1) ω)))
    let y_next := (1 - α) * prev.1 + α * z_next
    (y_next, z_next)

private lemma asmdWitnessState_adapted (T : ℕ) (η : ℕ → ℝ) :
    ∀ t ∈ Finset.Icc 0 T,
      StronglyMeasurable[rademacherFiltration T (t + 1)] (fun ω ↦ (asmdWitnessState T η t ω).1) ∧
      StronglyMeasurable[rademacherFiltration T (t + 1)] (fun ω ↦ (asmdWitnessState T η t ω).2) ∧
      ∀ ω, (asmdWitnessState T η t ω).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        (asmdWitnessState T η t ω).2 ∈ Set.Icc (-1 : ℝ) 1 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  induction t with
  | zero =>
    refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, fun _ ↦ ?_⟩
    simp only [asmdWitnessState, Set.mem_Icc]; norm_num
  | succ k ih =>
    obtain ⟨hsm_y, hsm_z, hmem_prev⟩ := ih ⟨Nat.zero_le k, Nat.le_of_succ_le ht.2⟩
    have hk_mem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, ht.2⟩
    have hsm_r := stronglyMeasurable_rademacherNoise T 1 hk_mem
    have hsm_y' : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (fun ω ↦ (asmdWitnessState T η k ω).1) :=
      hsm_y.mono ((rademacherFiltration T).mono (Nat.le_succ (k + 1)))
    have hsm_z' : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (fun ω ↦ (asmdWitnessState T η k ω).2) :=
      hsm_z.mono ((rademacherFiltration T).mono (Nat.le_succ (k + 1)))
    let α := asmdAlpha (k + 1)
    have hcont_z : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        max (-1 : ℝ) (min 1 (p.1.2 - η (k + 1) * (((1 - α) * p.1.1 + α * p.1.2) + p.2)))) := by
      fun_prop
    have hsm_z_next : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (fun ω ↦ (asmdWitnessState T η (k + 1) ω).2) :=
      hcont_z.comp_stronglyMeasurable ((hsm_y'.prodMk hsm_z').prodMk hsm_r)
    have hsm_y_next : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (fun ω ↦ (asmdWitnessState T η (k + 1) ω).1) :=
      (hsm_y'.const_mul (1 - α)).add (hsm_z_next.const_mul α)
    refine ⟨hsm_y_next, hsm_z_next, fun ω ↦ ?_⟩
    have hz_mem : (asmdWitnessState T η (k + 1) ω).2 ∈ Set.Icc (-1 : ℝ) 1 := by
      simp only [asmdWitnessState, Set.mem_Icc]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hα0 : 0 ≤ α := (asmdAlpha_pos (k + 1)).le
    have hα1 : α ≤ 1 := asmdAlpha_le_one (Nat.succ_pos k)
    have hy_mem : (asmdWitnessState T η (k + 1) ω).1 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hy_prev := (hmem_prev ω).1
      simp only [asmdWitnessState, Set.mem_Icc] at hz_mem hy_prev ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨hy_mem, hz_mem⟩

/-- Concrete non-vacuity witness for `asmd_convergence` on the Rademacher product space with
`E = ℝ`, `𝒳 = [-1, 1]`, `ψ(x) = (1/2) x^2`, `f(x) = (1/2) x^2`, `G = 0`, `L = 1`, `σ = 1`,
`x* = 0`, `z₀ = 1`, and `D_ψ(x*, z₀) = 1/2 > 0`. -/
theorem asmd_rademacher_witness (T : ℕ) (hT : 1 ≤ T) (δ : ℝ) (hδ : 0 < δ) :
    let ψ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let ηs : ℕ → ℝ := fun t ↦ min ((t : ℝ) / (4 * (1 : ℝ)))
      (Real.sqrt (bregmanDivergence ψ 0 1) * (t : ℝ) /
        (Real.sqrt 6 * Real.sqrt ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (1 + Real.log (1 / δ))) *
          (T : ℝ) ^ ((3 : ℝ) / 2)))
    let y : ℕ → (Fin T → Bool) → ℝ := fun t ω ↦ (asmdWitnessState T ηs t ω).1
    let z : ℕ → (Fin T → Bool) → ℝ := fun t ω ↦ (asmdWitnessState T ηs t ω).2
    let x : ℕ → (Fin T → Bool) → ℝ := fun t ω ↦
      if t = 0 then 1 else (1 - asmdAlpha t) * y (t - 1) ω + asmdAlpha t * z (t - 1) ω
    let hn : ℕ → (Fin T → Bool) → StrongDual ℝ ℝ :=
      fun t ω ↦ (x t ω + rademacherNoise T 1 t ω) • ContinuousLinearMap.id ℝ ℝ
    bregmanDivergence ψ 0 1 = 1 / 2 ∧
    IsASMDSequence (rademacherFiltration T) T (Set.Icc (-1 : ℝ) 1) ψ ηs x y z hn ∧
    (1 - δ ≤ (rademacherProdMeasure T).real {ω |
      bregmanDivergence ψ 0 (z T ω) ≤ 4 * bregmanDivergence ψ 0 1 ∧
      f (y T ω) - f 0 ≤
        16 * (1 : ℝ) * bregmanDivergence ψ 0 1 / (T : ℝ) ^ 2 +
          8 * Real.sqrt 6 / Real.sqrt (T : ℝ) *
            Real.sqrt (bregmanDivergence ψ 0 1 *
              ((0 : ℝ) ^ 2 + (1 + Real.log (1 / δ)) * (1 : ℝ) ^ 2))}) := by
  intro ψ f ηs y z x hn
  obtain ⟨hD0, hψ_sc, hψ_diff, hψ_fderiv_cont, hf_fderiv, hf_conv⟩ := half_sq_Icc_props
  let gradf : ℝ → StrongDual ℝ ℝ := fun u ↦ u • ContinuousLinearMap.id ℝ ℝ
  have hsmooth : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      f v ≤ f u + gradf u (v - u) + (0 : ℝ) * ‖v - u‖ + ((1 : ℝ) / 2) * ‖v - u‖ ^ 2 := by
    intro u _ v _
    simp only [f, gradf, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, zero_mul, add_zero, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hadapt := asmdWitnessState_adapted T ηs
  let smulId : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hasmd : IsASMDSequence (rademacherFiltration T) T (Set.Icc (-1 : ℝ) 1) ψ ηs x y z hn := by
    rw [isASMDSequence_iff]
    refine ⟨fun _ ↦ ⟨by simp [x, z, asmdWitnessState], by simp [y, z, asmdWitnessState]⟩,
      hadapt, fun t ht ↦ ?_⟩
    rw [Finset.mem_Icc] at ht
    have htp : t - 1 ∈ Finset.Icc 0 T := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hidx : t - 1 + 1 = t := Nat.sub_add_cancel ht.1
    have hsm_yp : StronglyMeasurable[rademacherFiltration T (t + 1)] (y (t - 1)) := by
      have h1 := (hadapt (t - 1) htp).1; rw [hidx] at h1
      exact h1.mono ((rademacherFiltration T).mono (Nat.le_succ t))
    have hsm_zp : StronglyMeasurable[rademacherFiltration T (t + 1)] (z (t - 1)) := by
      have h1 := (hadapt (t - 1) htp).2.1; rw [hidx] at h1
      exact h1.mono ((rademacherFiltration T).mono (Nat.le_succ t))
    have hsm_xt : StronglyMeasurable[rademacherFiltration T (t + 1)] (x t) := by
      have heq : x t = fun ω ↦ (1 - asmdAlpha t) * y (t - 1) ω + asmdAlpha t * z (t - 1) ω := by
        ext ω; simp [x, show t ≠ 0 by omega]
      rw [heq]; exact (hsm_yp.const_mul _).add (hsm_zp.const_mul _)
    have hsm_r := stronglyMeasurable_rademacherNoise T 1 (Finset.mem_Icc.mpr ht)
    have hsm_hn : StronglyMeasurable[rademacherFiltration T (t + 1)] (hn t) := by
      have heq : hn t = fun ω ↦ smulId (x t ω + rademacherNoise T 1 t ω) :=
        funext fun ω ↦ by simp [smulId, hn]
      rw [heq]; exact smulId.continuous.comp_stronglyMeasurable (hsm_xt.add hsm_r)
    refine ⟨hsm_hn, fun ω ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
    have hx_eq : x (k + 1) ω =
        (1 - asmdAlpha (k + 1)) • y k ω + asmdAlpha (k + 1) • z k ω := by simp [x, smul_eq_mul]
    have hz_eq : z (k + 1) ω =
        max (-1) (min 1 (z k ω - ηs (k + 1) * (x (k + 1) ω +
          rademacherNoise T 1 (k + 1) ω))) := by simp [z, y, x, asmdWitnessState]
    have hy_eq : y (k + 1) ω =
        (1 - asmdAlpha (k + 1)) • y k ω + asmdAlpha (k + 1) • z (k + 1) ω := by
      simp [y, z, asmdWitnessState, smul_eq_mul]
    refine ⟨by simpa only [Nat.add_sub_cancel] using hx_eq, ?_,
      by simpa only [Nat.add_sub_cancel] using hy_eq⟩
    simp only [Nat.add_sub_cancel]
    rw [hz_eq]
    have hsmul_eq : ηs (k + 1) • hn (k + 1) ω =
        (ηs (k + 1) * (x (k + 1) ω + rademacherNoise T 1 (k + 1) ω)) •
          ContinuousLinearMap.id ℝ ℝ := by dsimp [hn]; rw [smul_smul]
    rw [hsmul_eq]
    exact isMinOn_bregmanProxObj_Icc_clamp (z k ω)
      (x (k + 1) ω + rademacherNoise T 1 (k + 1) ω) (ηs (k + 1))
  obtain ⟨hξm, hξ_mean, hξ_sg⟩ := rademacherDualNoise_props T (x := x) (gradf := gradf) (hn := hn)
    fun t ω ↦ by dsimp [hn, gradf]; rw [add_smul, add_sub_cancel_left]
  have hconv := (asmd_convergence (rademacherFiltration T) hT hf_conv hf_fderiv hsmooth hψ_sc
    hψ_diff hψ_fderiv_cont (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (fun u _ ↦ by nlinarith [sq_nonneg u])
    (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (fun _ ↦ by simp [z, asmdWitnessState]) zero_lt_one hδ hξm hξ_mean hξ_sg).1 hasmd
  exact ⟨hD0, hasmd, hconv⟩

end NonVacuityWitness

end Papers.arxiv_2302_14843
