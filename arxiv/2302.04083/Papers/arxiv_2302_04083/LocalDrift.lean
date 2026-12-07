module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v2), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04083.NoiseOrthogonality

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Repaired Client Local SAM Drift Bounds

Repaired inner-loop client drift bounds (with consensus reference point `x̄^t` under `σ_g^2` as well
as direct client-point bounds under gradient homogeneity `β`) and full-round client update energy
bounds for `DFedSAM-MGS` in `arXiv:2302.04083v2` (*Improving the Model Consistency of Decentralized
Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.localIterMSE_le`,
  `Papers.arxiv_2302_04083.perturbedLocalIterMSE_le`,
  `Papers.arxiv_2302_04083.perturbedLocalIterMSE_le_expanded`,
  `Papers.arxiv_2302_04083.perturbedLocalIterMSE_le_of_homogeneity`: repaired local SAM drift
  bounds under `η K L ≤ 1 / 10`.
* `Papers.arxiv_2302_04083.clientRoundMSE_le`: full-round client update energy bound
  `E ‖z^t(i) - x^t(i)‖^2` specialized at inner step `K`.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Repaired Lemma `\label{y_x_delta}` (`main.tex:799-853`) and full-round drift input to Lemmas
  `\label{bounded_e_x}` and `\label{bounded_e_x_MG}` (`main.tex:893-895, 965-967`):
  `localIterMSE_le`, `perturbedLocalIterMSE_le`, `perturbedLocalIterMSE_le_expanded`,
  `perturbedLocalIterMSE_le_of_homogeneity`, `clientRoundMSE_le`.

## Formalization notes

In `arXiv:2302.04083v2`, the proof of Lemma `\label{y_x_delta}` (`main.tex:799-853`) invokes a
two-point bounded-variance inequality, applies `σ_g^2` across distinct client points `x^t(i)`
instead of a common consensus point `x̄^t`, and invokes Lemma `\label{lemma:deltadrift}` on
unit-normalized SAM perturbations. Here `localIterMSE_le`, `perturbedLocalIterMSE_le_expanded`, and
`perturbedLocalIterMSE_le_of_homogeneity` establish sound repaired bounds under single-point bounded
variance and samplewise `L`-smoothness. See `Papers/arxiv_2302_04083/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace BigOperators

/-! ### 1. Elementary Euclidean norm inequalities -/

section NormAlgebra

private theorem norm_sum_sq_le_card_mul_sum {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have h2 : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖v i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

section InnerNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_add_sq_le_two (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  have h3 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  linarith

private theorem norm_add_sq_le_weighted (a b : E) {c : ℝ} (hc : 0 < c) :
    ‖a + b‖ ^ 2 ≤ (1 + c) * ‖a‖ ^ 2 + (1 + c⁻¹) * ‖b‖ ^ 2 := by
  have h0 : 0 ≤ ‖Real.sqrt c • a - (Real.sqrt c)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg c), abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)),
    mul_pow, mul_pow, Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le,
    real_inner_smul_left, real_inner_smul_right] at h0
  have hmul : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne'
  have h1 := norm_add_sq_real a b
  nlinarith

private theorem norm_add_three_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 := norm_add_sq_le_weighted (a + b) c (c := (1 : ℝ) / 2) (by norm_num)
  have h2 := norm_add_sq_le_two a b
  linarith

end InnerNorm

end NormAlgebra

/-! ### 2. Client local drift bounds -/

section LocalDriftBounds

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

private theorem localIterMSE_step_abstract {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {W : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ : ℝ} {K Q : ℕ} {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) {j : ℕ}
    (ref : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (Bref : Fin m → Ω → ℝ) (hBref_int : ∀ i, Integrable (Bref i) μ)
    (hBref : ∀ i ω, ‖gradient (localObj 𝒟 F i) (ref i ω)‖ ^ 2 ≤ Bref i ω)
    (Cref : Fin m → Ω → ℝ) (hCref_int : ∀ i, Integrable (Cref i) μ)
    (hCref : ∀ i τ ω,
      ‖localSAMIter F η ρ (fun r s l ↦ ξ r s l ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ - ref i ω‖ ^ 2 ≤
        Cref i ω + 2 * ‖localSAMIter F η ρ (fun r s l ↦ ξ r s l ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ -
          dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2) :
    localIterMSE μ W F η ρ K Q ξ x₀ t j ≤
      2 * η ^ 2 * (j : ℝ) * ∑ τ ∈ Finset.range j,
        (3 * (L ^ 2 * ρ ^ 2) +
          6 * L ^ 2 * localIterMSE μ W F η ρ K Q ξ x₀ t τ +
          3 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, Cref i ω ∂μ) +
          3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, Bref i ω ∂μ)) +
      2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsm' := isLipschitzSmooth_iff.mp (isLipschitzSmooth_localObj_of_sample hs hv)
  let X := dfedSAMMGSRun W F η ρ K Q ξ x₀ t
  let Y : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i τ ω ↦
    localSAMIter F η ρ (fun r s l ↦ ξ r s l ω) (X ω) t i τ
  have hXL2 := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hYL2 := memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t
  have hYm := measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t
  let sig : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i τ ω ↦
    (perturbedSampleGrad F ρ i (Y i τ ω) (ξ t τ i ω) - sampleGrad F i (Y i τ ω) (ξ t τ i ω)) +
    (gradient (localObj 𝒟 F i) (Y i τ ω) - gradient (localObj 𝒟 F i) (ref i ω)) +
    gradient (localObj 𝒟 F i) (ref i ω)
  let noi : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i τ ω ↦
    sampleGrad F i (Y i τ ω) (ξ t τ i ω) - gradient (localObj 𝒟 F i) (Y i τ ω)
  have hnoiL2 : ∀ i τ, MemLp (noi i τ) 2 μ := fun i τ ↦
    (memLp_sampleGrad_comp hs hv hξ (hYm i τ) (hYL2 i τ) t τ i).sub
      (memLp_lipschitz_comp (hYL2 i τ) hsm'.1 (hsm'.2.2 i))
  have hclient : ∀ i : Fin m,
      ∫ ω, ‖Y i j ω - X ω i‖ ^ 2 ∂μ ≤
        2 * η ^ 2 * (j : ℝ) * ∑ τ ∈ Finset.range j,
          (3 * (L ^ 2 * ρ ^ 2) +
            6 * L ^ 2 * (∫ ω, ‖Y i τ ω - X ω i‖ ^ 2 ∂μ) +
            3 * L ^ 2 * (∫ ω, Cref i ω ∂μ) +
            3 * (∫ ω, Bref i ω ∂μ)) +
        2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) := by
    intro i
    have hpt : ∀ ω, ‖Y i j ω - X ω i‖ ^ 2 ≤
        2 * η ^ 2 * (j : ℝ) * ∑ τ ∈ Finset.range j,
          (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 +
            3 * L ^ 2 * Cref i ω + 3 * Bref i ω) +
        2 * η ^ 2 * ‖∑ τ ∈ Finset.range j, noi i τ ω‖ ^ 2 := by
      intro ω
      have htel : Y i j ω - X ω i =
          -(η • (∑ τ ∈ Finset.range j, sig i τ ω + ∑ τ ∈ Finset.range j, noi i τ ω)) := by
        rw [← Finset.sum_add_distrib]
        have hpeq : ∀ τ, sig i τ ω + noi i τ ω =
            perturbedSampleGrad F ρ i (Y i τ ω) (ξ t τ i ω) := fun τ ↦ by
          simp only [sig, noi]; abel
        simp_rw [hpeq]
        exact localSAMIter_sub_init F η ρ (fun r s l ↦ ξ r s l ω) (X ω) t i j
      rw [htel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow]
      have hsplit := norm_add_sq_le_two (∑ τ ∈ Finset.range j, sig i τ ω)
        (∑ τ ∈ Finset.range j, noi i τ ω)
      have hsum_sig := norm_sum_sq_le_card_mul_sum (Finset.range j) (fun τ ↦ sig i τ ω)
      rw [Finset.card_range] at hsum_sig
      have hterm : ∀ τ, ‖sig i τ ω‖ ^ 2 ≤
          3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 +
          3 * L ^ 2 * Cref i ω + 3 * Bref i ω := by
        intro τ
        have h3 := norm_add_three_sq_le
          (perturbedSampleGrad F ρ i (Y i τ ω) (ξ t τ i ω) - sampleGrad F i (Y i τ ω) (ξ t τ i ω))
          (gradient (localObj 𝒟 F i) (Y i τ ω) - gradient (localObj 𝒟 F i) (ref i ω))
          (gradient (localObj 𝒟 F i) (ref i ω))
        have hA : ‖perturbedSampleGrad F ρ i (Y i τ ω) (ξ t τ i ω) -
            sampleGrad F i (Y i τ ω) (ξ t τ i ω)‖ ^ 2 ≤ L ^ 2 * ρ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _)
            (norm_perturbedSampleGrad_sub_sampleGrad_le hs hρ i (Y i τ ω) (ξ t τ i ω)) 2
          rwa [mul_pow] at this
        have hB : ‖gradient (localObj 𝒟 F i) (Y i τ ω) - gradient (localObj 𝒟 F i) (ref i ω)‖ ^ 2 ≤
            L ^ 2 * Cref i ω + 2 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 := by
          have hlip := pow_le_pow_left₀ (norm_nonneg _) (hsm'.2.2 i (Y i τ ω) (ref i ω)) 2
          rw [mul_pow] at hlip
          have hc := hCref i τ ω
          nlinarith [sq_nonneg L]
        have hC := hBref i ω
        change ‖_‖ ^ 2 ≤ _
        linarith
      have hsig_comb := hsum_sig.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun τ _ ↦ hterm τ) (Nat.cast_nonneg j))
      nlinarith [sq_nonneg η]
    have hYint : ∀ τ, Integrable (fun ω ↦ ‖Y i τ ω - X ω i‖ ^ 2) μ := fun τ ↦
      ((hYL2 i τ).sub (hXL2 i)).integrable_norm_pow (by decide)
    have hnoi_int : Integrable (fun ω ↦ ‖∑ τ ∈ Finset.range j, noi i τ ω‖ ^ 2) μ :=
      (memLp_finsetSum (Finset.range j) fun τ _ ↦ hnoiL2 i τ).integrable_norm_pow (by decide)
    have ht_int : ∀ τ ∈ Finset.range j, Integrable (fun ω ↦
        3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 +
          3 * L ^ 2 * Cref i ω + 3 * Bref i ω) μ := fun τ _ ↦
      (((integrable_const _).add ((hYint τ).const_mul _)).add
        ((hCref_int i).const_mul _)).add ((hBref_int i).const_mul _)
    have hleft_int : Integrable (fun ω ↦ 2 * η ^ 2 * (j : ℝ) * ∑ τ ∈ Finset.range j,
        (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 +
          3 * L ^ 2 * Cref i ω + 3 * Bref i ω)) μ :=
      (integrable_finsetSum _ ht_int).const_mul _
    have hright_int : Integrable (fun ω ↦ 2 * η ^ 2 * ‖∑ τ ∈ Finset.range j, noi i τ ω‖ ^ 2) μ :=
      hnoi_int.const_mul _
    have hboth_int : Integrable (fun ω ↦
        2 * η ^ 2 * (j : ℝ) * (∑ τ ∈ Finset.range j,
          (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 +
            3 * L ^ 2 * Cref i ω + 3 * Bref i ω)) +
        2 * η ^ 2 * ‖∑ τ ∈ Finset.range j, noi i τ ω‖ ^ 2) μ := hleft_int.add hright_int
    have hmono := integral_mono (hYint j) hboth_int hpt
    rw [integral_add hleft_int hright_int, integral_const_mul, integral_const_mul,
      integral_finsetSum _ ht_int] at hmono
    have hsum_eq : ∑ τ ∈ Finset.range j, ∫ ω, (3 * (L ^ 2 * ρ ^ 2) +
          6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 + 3 * L ^ 2 * Cref i ω + 3 * Bref i ω) ∂μ =
        ∑ τ ∈ Finset.range j, (3 * (L ^ 2 * ρ ^ 2) +
          6 * L ^ 2 * (∫ ω, ‖Y i τ ω - X ω i‖ ^ 2 ∂μ) +
          3 * L ^ 2 * (∫ ω, Cref i ω ∂μ) + 3 * (∫ ω, Bref i ω ∂μ)) := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hIa : Integrable (fun _ : Ω ↦ 3 * (L ^ 2 * ρ ^ 2)) μ := integrable_const _
      have hIb : Integrable (fun ω ↦ 6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2) μ :=
        (hYint τ).const_mul _
      have hIab : Integrable (fun ω ↦ 3 * (L ^ 2 * ρ ^ 2) +
          6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2) μ := hIa.add hIb
      have hIc : Integrable (fun ω ↦ 3 * L ^ 2 * Cref i ω) μ := (hCref_int i).const_mul _
      have hIabc : Integrable (fun ω ↦ 3 * (L ^ 2 * ρ ^ 2) +
          6 * L ^ 2 * ‖Y i τ ω - X ω i‖ ^ 2 + 3 * L ^ 2 * Cref i ω) μ := hIab.add hIc
      have hId : Integrable (fun ω ↦ 3 * Bref i ω) μ := (hBref_int i).const_mul _
      rw [integral_add hIabc hId, integral_add hIab hIc, integral_add hIa hIb,
        integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
      simp
    rw [hsum_eq] at hmono
    have hnoi_le : ∫ ω, ‖∑ τ ∈ Finset.range j, noi i τ ω‖ ^ 2 ∂μ ≤ (j : ℝ) * σ_l ^ 2 :=
      integral_norm_sum_noise_sq_le hs hv hξ W η ρ K Q x₀ t j i
    nlinarith [sq_nonneg η]
  rw [localIterMSE_def]
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hclient i) (inv_nonneg.mpr hm_pos.le)
  have hRHS_eq : (m : ℝ)⁻¹ * ∑ i : Fin m,
      (2 * η ^ 2 * (j : ℝ) * ∑ τ ∈ Finset.range j,
        (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * (∫ ω, ‖Y i τ ω - X ω i‖ ^ 2 ∂μ) +
          3 * L ^ 2 * (∫ ω, Cref i ω ∂μ) + 3 * (∫ ω, Bref i ω ∂μ)) +
        2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2)) =
      2 * η ^ 2 * (j : ℝ) * ∑ τ ∈ Finset.range j,
        (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * localIterMSE μ W F η ρ K Q ξ x₀ t τ +
          3 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, Cref i ω ∂μ) +
          3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, Bref i ω ∂μ)) +
      2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hm0]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    refine congrArg (2 * η ^ 2 * (j : ℝ) * ·) (Finset.sum_congr rfl fun τ _ ↦ ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, mul_add, localIterMSE_def, X, Y]
    field_simp [hm0]
  rwa [hRHS_eq] at hmul

/-- Repaired local-iterate drift bound along `DFedSAM-MGS` rollouts under `η K L ≤ 1 / 10`. -/
theorem localIterMSE_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) {k : ℕ} (hk : k ≤ K) :
    localIterMSE μ W F η ρ K Q ξ x₀ t k ≤
      8 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      3 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      15 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
      8 * (K : ℝ) ^ 2 * η ^ 2 * σ_g ^ 2 +
      8 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hs' := isSampleLipschitzSmooth_iff.mp hs
  have hv' := hasBoundedVariance_iff.mp hv
  have hsm := isLipschitzSmooth_localObj_of_sample hs hv
  have hsm' := isLipschitzSmooth_iff.mp hsm
  have hsmG := hsm.avgFun_hasLipschitzGrad
  let X := dfedSAMMGSRun W F η ρ K Q ξ x₀ t
  let xbar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ avgModel (X ω)
  have hXL2 := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hxbarL2 := memLp_avgModel_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hgrad_avg : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2 ∂μ ≤
      σ_g ^ 2 + expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
    have hgf_int : ∀ i, Integrable (fun ω ↦ ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2) μ := fun i ↦
      (memLp_lipschitz_comp hxbarL2 hsm'.1 (hsm'.2.2 i)).integrable_norm_pow (by decide)
    have hG_int : Integrable (fun ω ↦ ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2) μ := by
      rw [globalObj_def]
      exact (memLp_lipschitz_comp hxbarL2 hsmG.nonneg hsmG.lipschitz).integrable_norm_pow
        (by decide)
    have hpt : ∀ ω, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2 ≤
        σ_g ^ 2 + ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 := by
      intro ω
      have hzero : ∑ i : Fin m,
          (gradient (localObj 𝒟 F i) (xbar ω) - gradient (globalObj 𝒟 F) (xbar ω)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          globalObj_def, hsm.gradient_avgFun (xbar ω), ← Nat.cast_smul_eq_nsmul ℝ m,
          smul_inv_smul₀ hm0, sub_self]
      have hexp : ∑ i : Fin m, ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2 =
          (∑ i : Fin m, ‖gradient (localObj 𝒟 F i) (xbar ω) -
            gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2) +
          (m : ℝ) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 := by
        have h1 : ∀ i : Fin m, ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2 =
            ‖gradient (localObj 𝒟 F i) (xbar ω) - gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 +
            2 * ⟪gradient (localObj 𝒟 F i) (xbar ω) - gradient (globalObj 𝒟 F) (xbar ω),
              gradient (globalObj 𝒟 F) (xbar ω)⟫ +
            ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 := fun i ↦ by
          have := norm_add_sq_real
            (gradient (localObj 𝒟 F i) (xbar ω) - gradient (globalObj 𝒟 F) (xbar ω))
            (gradient (globalObj 𝒟 F) (xbar ω))
          rwa [sub_add_cancel] at this
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hzero,
          inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, mul_add, inv_mul_cancel_left₀ hm0]
      have hgv := (hasBoundedGlobalVariance_iff.mp hv'.2.2.2.2.2.2.2).2 (xbar ω)
      rw [← globalObj_def] at hgv
      linarith
    rw [← integral_finsetSum _ fun i _ ↦ hgf_int i, ← integral_const_mul]
    have hRHS_int :
        Integrable (fun ω ↦ σ_g ^ 2 + ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2) μ :=
      (integrable_const (σ_g ^ 2)).add hG_int
    have hmono :=
      integral_mono ((integrable_finsetSum _ fun i _ ↦ hgf_int i).const_mul _) hRHS_int hpt
    rw [integral_add (integrable_const _) hG_int, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
    rwa [← expectedGradNormSq_def] at hmono
  let Dstar : ℝ :=
    (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      (fun τ ↦ localIterMSE μ W F η ρ K Q ξ x₀ t τ)
  have hle_D : ∀ τ ≤ K, localIterMSE μ W F η ρ K Q ξ x₀ t τ ≤ Dstar := fun τ hτ ↦
    Finset.le_sup' (fun s ↦ localIterMSE μ W F η ρ K Q ξ x₀ t s)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hτ))
  have hD_nn : 0 ≤ Dstar := (localIterMSE_nonneg ..).trans (hle_D 0 (Nat.zero_le K))
  have hD_le : Dstar ≤
      6 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      2 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      12 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
      6 * (K : ℝ) ^ 2 * η ^ 2 * σ_g ^ 2 +
      6 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
      12 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * Dstar := by
    refine Finset.sup'_le _ _ fun j hj_mem ↦ ?_
    have hj : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hbase := localIterMSE_step_abstract hm hρ hη0 hs hv hξ t (j := j)
      (W := W) (K := K) (Q := Q) (x₀ := x₀) (fun _ ↦ xbar)
      (fun i ω ↦ ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2)
      (fun i ↦ (memLp_lipschitz_comp hxbarL2 hsm'.1 (hsm'.2.2 i)).integrable_norm_pow (by decide))
      (fun _ _ ↦ le_rfl)
      (fun i ω ↦ 2 * ‖X ω i - xbar ω‖ ^ 2)
      (fun i ↦ (((hXL2 i).sub hxbarL2).integrable_norm_pow (by decide)).const_mul 2)
      (fun i τ ω ↦ by
        have h2 := norm_add_sq_le_two
          (localSAMIter F η ρ (fun r s l ↦ ξ r s l ω) (X ω) t i τ - X ω i) (X ω i - xbar ω)
        rw [sub_add_sub_cancel] at h2
        linarith)
    have hCeq : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, 2 * ‖X ω i - xbar ω‖ ^ 2 ∂μ =
        2 * consensusMSE μ W F η ρ K Q ξ x₀ t := by
      simp_rw [integral_const_mul, ← Finset.mul_sum, consensusMSE_def, X, xbar]; ring
    rw [hCeq] at hbase
    let M : ℝ := 3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * Dstar +
      6 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
      3 * (σ_g ^ 2 + expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t)
    have hsum_le : ∑ τ ∈ Finset.range j,
        (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * localIterMSE μ W F η ρ K Q ξ x₀ t τ +
          3 * L ^ 2 * (2 * consensusMSE μ W F η ρ K Q ξ x₀ t) +
          3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2 ∂μ)) ≤
        (j : ℝ) * M := by
      calc ∑ τ ∈ Finset.range j,
            (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * localIterMSE μ W F η ρ K Q ξ x₀ t τ +
              3 * L ^ 2 * (2 * consensusMSE μ W F η ρ K Q ξ x₀ t) +
              3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradient (localObj 𝒟 F i) (xbar ω)‖ ^ 2 ∂μ))
          ≤ ∑ _τ ∈ Finset.range j, M :=
            Finset.sum_le_sum fun τ hτ ↦ by
              have hD := hle_D τ ((Finset.mem_range.mp hτ).le.trans hj)
              dsimp only [M]
              nlinarith [sq_nonneg L]
        _ = (j : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hjK : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
    have hj_sq : (j : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjK 2
    have hM_nn : 0 ≤ M := by
      have := consensusMSE_nonneg μ W F η ρ K Q ξ x₀ t
      have := expectedGradNormSq_nonneg μ 𝒟 W F η ρ K Q ξ x₀ t
      dsimp only [M]
      positivity
    have h1a := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * η ^ 2 * (j : ℝ) by positivity)
    have h1b : 2 * η ^ 2 * (j : ℝ) * ((j : ℝ) * M) ≤ 2 * η ^ 2 * (K : ℝ) ^ 2 * M := by
      rw [show 2 * η ^ 2 * (j : ℝ) * ((j : ℝ) * M) = 2 * η ^ 2 * (j : ℝ) ^ 2 * M by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_sq (by positivity)) hM_nn
    have h2 : 2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) ≤ 2 * (K : ℝ) * η ^ 2 * σ_l ^ 2 := by
      rw [show 2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) = (j : ℝ) * (2 * η ^ 2 * σ_l ^ 2) by ring,
        show 2 * (K : ℝ) * η ^ 2 * σ_l ^ 2 = (K : ℝ) * (2 * η ^ 2 * σ_l ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hjK (by positivity)
    dsimp only [M] at h1a h1b
    linarith
  have hηKL_sq : (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 ≤ 1 / 100 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hη0.le (Nat.cast_nonneg K)) hs'.1) hη 2
    nlinarith
  have hcoeff : 12 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * Dstar ≤ (12 / 100) * Dstar := by nlinarith
  have hnn1 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 := by positivity
  have hnn2 : 0 ≤ (K : ℝ) * η ^ 2 * σ_l ^ 2 := by positivity
  have hnn3 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t :=
    mul_nonneg (by positivity) (consensusMSE_nonneg ..)
  have hnn4 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * σ_g ^ 2 := by positivity
  have hnn5 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t :=
    mul_nonneg (by positivity) (expectedGradNormSq_nonneg ..)
  exact (hle_D k hk).trans (by nlinarith)

/-- Perturbed local-iterate drift bounded by `2 * localIterMSE + 2 * ρ^2`. -/
theorem perturbedLocalIterMSE_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hρ : 0 ≤ ρ)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t k : ℕ) :
    perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ t k ≤
      2 * localIterMSE μ W F η ρ K Q ξ x₀ t k + 2 * ρ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  rw [perturbedLocalIterMSE_def, localIterMSE_def]
  have hclient : ∀ i : Fin m,
      ∫ ω, ‖(localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k +
          samPerturbation ρ (sampleGrad F i
            (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
              (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k) (ξ t k i ω))) -
        dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k -
        dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ) + 2 * ρ ^ 2 := by
    intro i
    let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k
    let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i
    let δ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      samPerturbation ρ (sampleGrad F i (Y ω) (ξ t k i ω))
    have hYm : Measurable Y := measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t i k
    have hYL2 : MemLp Y 2 μ := memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i k
    have hXL2 : MemLp X 2 μ := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t i
    have hδm : Measurable δ :=
      (measurable_samPerturbation ρ).comp
        ((measurable_uncurry_sampleGrad hs hv i).comp (hYm.prodMk (hξ'.1 t k i)))
    have hδL2 : MemLp δ 2 μ :=
      MemLp.of_bound hδm.aestronglyMeasurable ρ
        (Filter.Eventually.of_forall fun _ ↦ norm_samPerturbation_le hρ _)
    have hLHS_int : Integrable (fun ω ↦ ‖(Y ω + δ ω) - X ω‖ ^ 2) μ :=
      ((hYL2.add hδL2).sub hXL2).integrable_norm_pow (by decide)
    have hYint : Integrable (fun ω ↦ ‖Y ω - X ω‖ ^ 2) μ :=
      (hYL2.sub hXL2).integrable_norm_pow (by decide)
    have hRHS_int : Integrable (fun ω ↦ 2 * ‖Y ω - X ω‖ ^ 2 + 2 * ρ ^ 2) μ :=
      (hYint.const_mul 2).add (integrable_const (2 * ρ ^ 2))
    have hmono := integral_mono hLHS_int hRHS_int fun ω ↦ by
      have heq : (Y ω + δ ω) - X ω = (Y ω - X ω) + δ ω := by abel
      rw [heq]
      have h2 := norm_add_sq_le_two (Y ω - X ω) (δ ω)
      have hδ_le : ‖δ ω‖ ≤ ρ := norm_samPerturbation_le hρ _
      have hδ_sq : ‖δ ω‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg (δ ω)) hδ_le 2
      linarith
    rw [integral_add (hYint.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
    exact hmono
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hclient i) (inv_nonneg.mpr hm_pos.le)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hm0] at hmul
  linarith

/-- Expanded perturbed local-iterate drift bound combining `perturbedLocalIterMSE_le` with
`localIterMSE_le`. -/
theorem perturbedLocalIterMSE_le_expanded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) {k : ℕ} (hk : k ≤ K) :
    perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ t k ≤
      16 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      6 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      30 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
      16 * (K : ℝ) ^ 2 * η ^ 2 * σ_g ^ 2 +
      16 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
      2 * ρ ^ 2 := by
  have h1 := perturbedLocalIterMSE_le hm hρ hs hv hξ t k (W := W) (η := η) (K := K) (Q := Q)
    (x₀ := x₀)
  have h2 := localIterMSE_le hm hρ hη0 hη hs hv hξ t hk (W := W) (Q := Q) (x₀ := x₀)
  linarith

/-- Direct client-point analog of the perturbed local drift bound under uniform gradient
homogeneity `HasHomogeneityBound (localObj 𝒟 F) β`, without `consensusMSE`. -/
theorem perturbedLocalIterMSE_le_of_homogeneity {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g β η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hβ : HasHomogeneityBound (localObj 𝒟 F) β)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) {k : ℕ} (hk : k ≤ K) :
    perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ t k ≤
      16 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      6 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      32 * (K : ℝ) ^ 2 * η ^ 2 * β ^ 2 +
      32 * (K : ℝ) ^ 2 * η ^ 2 *
        ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖gradient (globalObj 𝒟 F)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i)‖ ^ 2 ∂μ) +
      2 * ρ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hs' := isSampleLipschitzSmooth_iff.mp hs
  have hβ' := hasHomogeneityBound_iff.mp hβ
  have hsmG := (isLipschitzSmooth_localObj_of_sample hs hv).avgFun_hasLipschitzGrad
  let X := dfedSAMMGSRun W F η ρ K Q ξ x₀ t
  have hXL2 := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hGint : ∀ i, Integrable (fun ω ↦ ‖gradient (globalObj 𝒟 F) (X ω i)‖ ^ 2) μ := fun i ↦ by
    rw [globalObj_def]
    exact (memLp_lipschitz_comp (hXL2 i) hsmG.nonneg hsmG.lipschitz).integrable_norm_pow
      (by decide)
  let Gclient : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, ‖gradient (globalObj 𝒟 F) (X ω i)‖ ^ 2 ∂μ
  have hG_nn : 0 ≤ Gclient := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  let Dstar : ℝ :=
    (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      (fun τ ↦ localIterMSE μ W F η ρ K Q ξ x₀ t τ)
  have hle_D : ∀ τ ≤ K, localIterMSE μ W F η ρ K Q ξ x₀ t τ ≤ Dstar := fun τ hτ ↦
    Finset.le_sup' (fun s ↦ localIterMSE μ W F η ρ K Q ξ x₀ t s)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hτ))
  have hD_nn : 0 ≤ Dstar := (localIterMSE_nonneg ..).trans (hle_D 0 (Nat.zero_le K))
  have hD_le : Dstar ≤
      6 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      2 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      12 * (K : ℝ) ^ 2 * η ^ 2 * β ^ 2 +
      12 * (K : ℝ) ^ 2 * η ^ 2 * Gclient +
      12 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * Dstar := by
    refine Finset.sup'_le _ _ fun j hj_mem ↦ ?_
    have hj : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hbase := localIterMSE_step_abstract hm hρ hη0 hs hv hξ t (j := j)
      (W := W) (K := K) (Q := Q) (x₀ := x₀) (fun i ω ↦ X ω i)
      (fun i ω ↦ 2 * β ^ 2 + 2 * ‖gradient (globalObj 𝒟 F) (X ω i)‖ ^ 2)
      (fun i ↦ (integrable_const (2 * β ^ 2)).add ((hGint i).const_mul 2))
      (fun i ω ↦ by
        have h2 := norm_add_sq_le_two
          (gradient (localObj 𝒟 F i) (X ω i) - gradient (globalObj 𝒟 F) (X ω i))
          (gradient (globalObj 𝒟 F) (X ω i))
        rw [sub_add_cancel] at h2
        have hb := pow_le_pow_left₀ (norm_nonneg _) (hβ'.2 i (X ω i)) 2
        rw [← globalObj_def] at hb
        linarith)
      (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ integrable_const 0)
      (fun i τ ω ↦ by
        have hsq : 0 ≤ ‖localSAMIter F η ρ (fun r s l ↦ ξ r s l ω) (X ω) t i τ - X ω i‖ ^ 2 :=
          sq_nonneg _
        linarith)
    have hBeq : (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, (2 * β ^ 2 + 2 * ‖gradient (globalObj 𝒟 F) (X ω i)‖ ^ 2) ∂μ =
        2 * β ^ 2 + 2 * Gclient := by
      have hi : ∀ i, ∫ ω, (2 * β ^ 2 + 2 * ‖gradient (globalObj 𝒟 F) (X ω i)‖ ^ 2) ∂μ =
          2 * β ^ 2 + 2 * ∫ ω, ‖gradient (globalObj 𝒟 F) (X ω i)‖ ^ 2 ∂μ := fun i ↦ by
        rw [integral_add (integrable_const _) ((hGint i).const_mul 2), integral_const,
          integral_const_mul]
        simp
      simp_rw [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hm0, Gclient]
      ring
    simp only [integral_zero, Finset.sum_const_zero, mul_zero, add_zero] at hbase
    rw [hBeq] at hbase
    let M : ℝ := 3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * Dstar + 6 * β ^ 2 + 6 * Gclient
    have hsum_le : ∑ τ ∈ Finset.range j,
        (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * localIterMSE μ W F η ρ K Q ξ x₀ t τ +
          3 * (2 * β ^ 2 + 2 * Gclient)) ≤
        (j : ℝ) * M := by
      calc ∑ τ ∈ Finset.range j,
            (3 * (L ^ 2 * ρ ^ 2) + 6 * L ^ 2 * localIterMSE μ W F η ρ K Q ξ x₀ t τ +
              3 * (2 * β ^ 2 + 2 * Gclient))
          ≤ ∑ _τ ∈ Finset.range j, M :=
            Finset.sum_le_sum fun τ hτ ↦ by
              have hD := hle_D τ ((Finset.mem_range.mp hτ).le.trans hj)
              dsimp only [M]
              nlinarith [sq_nonneg L]
        _ = (j : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hjK : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
    have hj_sq : (j : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjK 2
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have h1a := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * η ^ 2 * (j : ℝ) by positivity)
    have h1b : 2 * η ^ 2 * (j : ℝ) * ((j : ℝ) * M) ≤ 2 * η ^ 2 * (K : ℝ) ^ 2 * M := by
      rw [show 2 * η ^ 2 * (j : ℝ) * ((j : ℝ) * M) = 2 * η ^ 2 * (j : ℝ) ^ 2 * M by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_sq (by positivity)) hM_nn
    have h2 : 2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) ≤ 2 * (K : ℝ) * η ^ 2 * σ_l ^ 2 := by
      rw [show 2 * η ^ 2 * ((j : ℝ) * σ_l ^ 2) = (j : ℝ) * (2 * η ^ 2 * σ_l ^ 2) by ring,
        show 2 * (K : ℝ) * η ^ 2 * σ_l ^ 2 = (K : ℝ) * (2 * η ^ 2 * σ_l ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hjK (by positivity)
    dsimp only [M] at h1a h1b
    linarith
  have hηKL_sq : (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 ≤ 1 / 100 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hη0.le (Nat.cast_nonneg K)) hs'.1) hη 2
    nlinarith
  have hcoeff : 12 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * Dstar ≤ (12 / 100) * Dstar := by nlinarith
  have hnn1 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 := by positivity
  have hnn2 : 0 ≤ (K : ℝ) * η ^ 2 * σ_l ^ 2 := by positivity
  have hnn3 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * β ^ 2 := by positivity
  have hnn4 : 0 ≤ (K : ℝ) ^ 2 * η ^ 2 * Gclient := mul_nonneg (by positivity) hG_nn
  have hloc_le : localIterMSE μ W F η ρ K Q ξ x₀ t k ≤
      8 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      3 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      16 * (K : ℝ) ^ 2 * η ^ 2 * β ^ 2 +
      16 * (K : ℝ) ^ 2 * η ^ 2 * Gclient :=
    (hle_D k hk).trans (by nlinarith)
  have hp := perturbedLocalIterMSE_le hm hρ hs hv hξ t k (W := W) (η := η) (K := K) (Q := Q)
    (x₀ := x₀)
  linarith

/-- Full-round client update energy `(1 / m) ∑_i E ‖z^t(i) - x^t(i)‖^2` bounded at inner step
`K`. -/
theorem clientRoundMSE_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) :
    clientRoundMSE μ W F η ρ K Q ξ x₀ t ≤
      8 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
      3 * (K : ℝ) * η ^ 2 * σ_l ^ 2 +
      15 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
      8 * (K : ℝ) ^ 2 * η ^ 2 * σ_g ^ 2 +
      8 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
  rw [clientRoundMSE_eq_localIterMSE]
  exact localIterMSE_le hm hρ hη0 hη hs hv hξ t le_rfl

end LocalDriftBounds

end Papers.arxiv_2302_04083
