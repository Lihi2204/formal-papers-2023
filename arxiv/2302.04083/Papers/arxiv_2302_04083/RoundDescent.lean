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
# Average-Model Preservation and One-Round Expected Smoothness Descent

Multi-gossip client-average preservation (`x̄^{t+1} = z̄^t`) and the repaired one-round expected
smoothness descent inequality on `f(x̄^t)` for `DFedSAM-MGS` in `arXiv:2302.04083v2` (*Improving
the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.avgModel_dfedSAMMGSRun_succ`: multi-gossip averaging with any doubly
  stochastic gossip matrix preserves the client-averaged model `x̄^{t+1} = z̄^t`.
* `Papers.arxiv_2302_04083.expectedGlobalObj_succ_le`: repaired one-round expected smoothness
  descent inequality for `DFedSAM-MGS`.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Average-model preservation and one-round smoothness
  descent (`main.tex:1001-1058, 1131-1190`): `avgModel_dfedSAMMGSRun_succ`,
  `expectedGlobalObj_succ_le`.

## Formalization notes

In `arXiv:2302.04083v2`, `main.tex:1037-1038, 1169-1170` drop the consensus error `‖x^t(i) - x̄^t‖`
from the linear drift term and `main.tex:1045-1050, 1177-1182` omit a factor of `K` in
Cauchy-Schwarz on the quadratic smoothness term. Here `expectedGlobalObj_succ_le` retains all
consensus-drift and quadratic `K`-factors under samplewise `L`-smoothness and single-point bounded
variance. See `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace BigOperators

section NormHelpers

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

end InnerNorm

end NormHelpers

section RoundDescent

variable {m d : ℕ} {Ξ Ω : Type*}

/-- Multi-gossip averaging with any doubly stochastic gossip matrix preserves the client-averaged
model: `x̄^{t+1} = z̄^t`. -/
theorem avgModel_dfedSAMMGSRun_succ {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ (t + 1) ω) =
      avgModel (localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω)
        (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t) := by
  have hWQ : W ^ Q ∈ doublyStochastic ℝ (Fin m) := pow_mem hW.mem_doublyStochastic Q
  have hcol : (1 : Fin m → ℝ) ᵥ* (W ^ Q) = 1 := ((_root_.mem_doublyStochastic).mp hWQ).2.2
  rw [avgModel_apply, avgModel_apply]
  congr 1
  have hsum : ∑ i : Fin m, dfedSAMMGSRun W F η ρ K Q ξ x₀ (t + 1) ω i =
      ∑ i : Fin m, ∑ l : Fin m, (W ^ Q) i l •
        localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t l := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [dfedSAMMGSRun_apply, dfedSAMMGSTraj_succ, multiGossipIter_eq_pow_sum]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]
  have hcol_l : ∑ i : Fin m, (W ^ Q) i l = 1 := by
    simpa [Matrix.vecMul, dotProduct] using congr_fun hcol l
  rw [hcol_l, one_smul]

/-- One-round expected smoothness descent for `DFedSAM-MGS` under samplewise `L`-smoothness,
single-point bounded variance, and doubly stochastic gossip mixing. -/
theorem expectedGlobalObj_succ_le [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hW : IsGossipMatrix G W)
    (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) :
    expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ (t + 1) ≤
      expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t -
      (η * (K : ℝ) / 2 - η ^ 2 * (K : ℝ) ^ 2 * L) *
        expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
      (η * (K : ℝ) * L ^ 2 + 4 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) * ρ ^ 2 +
      2 * η ^ 2 * (K : ℝ) * L * σ_l ^ 2 +
      (2 * η * L ^ 2 + 8 * η ^ 2 * (K : ℝ) * L ^ 3) *
        (∑ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k) +
      (2 * η * (K : ℝ) * L ^ 2 + 8 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) *
        consensusMSE μ W F η ρ K Q ξ x₀ t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hs' := isSampleLipschitzSmooth_iff.mp hs
  have hsm := isLipschitzSmooth_localObj_of_sample hs hv
  have hsm' := isLipschitzSmooth_iff.mp hsm
  have hsmG := hsm.avgFun_hasLipschitzGrad
  let X := dfedSAMMGSRun W F η ρ K Q ξ x₀ t
  let xbar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ avgModel (X ω)
  let xbar1 : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ (t + 1) ω)
  let Y : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
    localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (X ω) t i k
  have hXL2 := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hxbarL2 : MemLp xbar 2 μ := memLp_avgModel_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hxbar1L2 : MemLp xbar1 2 μ := memLp_avgModel_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ (t + 1)
  have hYL2 := memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t
  have hYm := measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t
  have hgradL2 : MemLp (fun ω ↦ gradient (globalObj 𝒟 F) (xbar ω)) 2 μ := by
    rw [globalObj_def]
    exact memLp_lipschitz_comp hxbarL2 hsmG.nonneg hsmG.lipschitz
  let A : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
    perturbedSampleGrad F ρ i (Y i k ω) (ξ t k i ω) - sampleGrad F i (Y i k ω) (ξ t k i ω)
  let B : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
    gradient (localObj 𝒟 F i) (Y i k ω) - gradient (localObj 𝒟 F i) (xbar ω)
  let E : Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
    sampleGrad F i (Y i k ω) (ξ t k i ω) - gradient (localObj 𝒟 F i) (Y i k ω)
  have hAL2 : ∀ i k, MemLp (A i k) 2 μ := fun i k ↦
    (memLp_perturbedSampleGrad_comp ρ hs hv hξ (hYm i k) (hYL2 i k) t k i).sub
      (memLp_sampleGrad_comp hs hv hξ (hYm i k) (hYL2 i k) t k i)
  have hBL2 : ∀ i k, MemLp (B i k) 2 μ := fun i k ↦
    (memLp_lipschitz_comp (hYL2 i k) hsm'.1 (hsm'.2.2 i)).sub
      (memLp_lipschitz_comp hxbarL2 hsm'.1 (hsm'.2.2 i))
  have hEL2 : ∀ i k, MemLp (E i k) 2 μ := fun i k ↦
    (memLp_sampleGrad_comp hs hv hξ (hYm i k) (hYL2 i k) t k i).sub
      (memLp_lipschitz_comp (hYL2 i k) hsm'.1 (hsm'.2.2 i))
  let R : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K, (A i k ω + B i k ω)
  let N : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K, E i k ω
  have hRL2 : MemLp R 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      memLp_finsetSum (Finset.range K) fun k _ ↦ (hAL2 i k).add (hBL2 i k)).const_smul (m : ℝ)⁻¹
  have hNL2 : MemLp N 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      memLp_finsetSum (Finset.range K) fun k _ ↦ hEL2 i k).const_smul (m : ℝ)⁻¹
  -- Step 1: Exact decomposition `xbar1 - xbar = -η • (K • ∇ f(x̄^t) + R + N)`
  have hdiff_eq : ∀ ω, xbar1 ω - xbar ω =
      -(η • ((K : ℝ) • gradient (globalObj 𝒟 F) (xbar ω) + R ω + N ω)) := by
    intro ω
    have hx1 : xbar1 ω = avgModel (localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω) (X ω) t) :=
      avgModel_dfedSAMMGSRun_succ hW F η ρ K Q ξ x₀ t ω
    conv_lhs =>
      rw [hx1, show xbar ω = avgModel (X ω) from rfl, avgModel_apply, avgModel_apply,
        ← smul_sub, ← Finset.sum_sub_distrib]
    have htel : ∀ i : Fin m,
        localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω) (X ω) t i - X ω i =
          -(η • ∑ k ∈ Finset.range K,
            (gradient (localObj 𝒟 F i) (xbar ω) + (A i k ω + B i k ω) + E i k ω)) := by
      intro i
      rw [localSAMOut_apply, localSAMIter_sub_init]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [A, B, E]; abel
    simp_rw [htel]
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg, smul_comm (m : ℝ)⁻¹ η]
    congr 2
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, ← Finset.smul_sum, smul_comm (m : ℝ)⁻¹ (K : ℝ)]
    rw [globalObj_def, hsm.gradient_avgFun (xbar ω)]
    simp [R, N, Finset.sum_add_distrib, smul_add]
  -- Step 2: Smoothness inequality integrated
  have hobj_int0 : Integrable (fun ω ↦ globalObj 𝒟 F (xbar ω)) μ :=
    integrable_globalObj_avgModel hs hv hξ W η ρ K Q x₀ t
  have hobj_int1 : Integrable (fun ω ↦ globalObj 𝒟 F (xbar1 ω)) μ :=
    integrable_globalObj_avgModel hs hv hξ W η ρ K Q x₀ (t + 1)
  have hsub_L2 : MemLp (fun ω ↦ xbar1 ω - xbar ω) 2 μ := hxbar1L2.sub hxbarL2
  have hlin_int : Integrable (fun ω ↦ ⟪gradient (globalObj 𝒟 F) (xbar ω), xbar1 ω - xbar ω⟫) μ :=
    hgradL2.integrable_inner (𝕜 := ℝ) hsub_L2
  have hquad_int : Integrable (fun ω ↦ L / 2 * ‖xbar1 ω - xbar ω‖ ^ 2) μ :=
    (hsub_L2.integrable_norm_pow (by decide)).const_mul (L / 2)
  have hobj_lin_int : Integrable (fun ω ↦ globalObj 𝒟 F (xbar ω) +
      ⟪gradient (globalObj 𝒟 F) (xbar ω), xbar1 ω - xbar ω⟫) μ := hobj_int0.add hlin_int
  have hdesc_rhs_int : Integrable (fun ω ↦ (globalObj 𝒟 F (xbar ω) +
      ⟪gradient (globalObj 𝒟 F) (xbar ω), xbar1 ω - xbar ω⟫) +
      L / 2 * ‖xbar1 ω - xbar ω‖ ^ 2) μ := hobj_lin_int.add hquad_int
  have hdescent := integral_mono hobj_int1 hdesc_rhs_int fun ω ↦ by
    have := hsmG.apply_le_add_inner_add_div_norm_sq (xbar ω) (xbar1 ω)
    rwa [← globalObj_def] at this
  rw [integral_add hobj_lin_int hquad_int, integral_add hobj_int0 hlin_int,
    integral_const_mul] at hdescent
  -- Step 3: Bound `∫ ‖R‖^2`
  have hR_bound : ∫ ω, ‖R ω‖ ^ 2 ∂μ ≤
      2 * (K : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
      4 * (K : ℝ) * L ^ 2 * (∑ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k) +
      4 * (K : ℝ) ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t := by
    have hYint : ∀ i k, Integrable (fun ω ↦ ‖Y i k ω - X ω i‖ ^ 2) μ := fun i k ↦
      ((hYL2 i k).sub (hXL2 i)).integrable_norm_pow (by decide)
    have hXint : ∀ i, Integrable (fun ω ↦ ‖X ω i - xbar ω‖ ^ 2) μ := fun i ↦
      ((hXL2 i).sub hxbarL2).integrable_norm_pow (by decide)
    have ht_int : ∀ i k, Integrable (fun ω ↦
        2 * (L ^ 2 * ρ ^ 2) + 4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2 +
          4 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2) μ := fun i k ↦
      ((integrable_const _).add ((hYint i k).const_mul _)).add ((hXint i).const_mul _)
    have hR_pt : ∀ ω, ‖R ω‖ ^ 2 ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m, (K : ℝ) * ∑ k ∈ Finset.range K,
          (2 * (L ^ 2 * ρ ^ 2) + 4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2 +
            4 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2) := by
      intro ω
      rw [show R ω = (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K, (A i k ω + B i k ω) from rfl,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hm_pos.le, mul_pow]
      have hs1 := norm_sum_sq_le_card_mul_sum (Finset.univ : Finset (Fin m))
        (fun i ↦ ∑ k ∈ Finset.range K, (A i k ω + B i k ω))
      rw [Finset.card_univ, Fintype.card_fin] at hs1
      have hs2 : ∀ i : Fin m, ‖∑ k ∈ Finset.range K, (A i k ω + B i k ω)‖ ^ 2 ≤
          (K : ℝ) * ∑ k ∈ Finset.range K, (2 * (L ^ 2 * ρ ^ 2) +
            4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2 + 4 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2) := by
        intro i
        have hc := norm_sum_sq_le_card_mul_sum (Finset.range K) (fun k ↦ A i k ω + B i k ω)
        rw [Finset.card_range] at hc
        refine hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
          (Nat.cast_nonneg K))
        have h2 := norm_add_sq_le_two (A i k ω) (B i k ω)
        have hA : ‖A i k ω‖ ^ 2 ≤ L ^ 2 * ρ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _)
            (norm_perturbedSampleGrad_sub_sampleGrad_le hs hρ i (Y i k ω) (ξ t k i ω)) 2
          rwa [mul_pow] at this
        have hB : ‖B i k ω‖ ^ 2 ≤
            2 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2 + 2 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2 := by
          have hlip := pow_le_pow_left₀ (norm_nonneg _) (hsm'.2.2 i (Y i k ω) (xbar ω)) 2
          rw [mul_pow] at hlip
          have htr := norm_add_sq_le_two (Y i k ω - X ω i) (X ω i - xbar ω)
          rw [sub_add_sub_cancel] at htr
          nlinarith [sq_nonneg L]
        linarith
      have hcomb := mul_le_mul_of_nonneg_left
        (hs1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hs2 i) hm_pos.le))
        (sq_nonneg (m : ℝ)⁻¹)
      exact hcomb.trans_eq (by field_simp [hm0])
    have hmono := integral_mono (hRL2.integrable_norm_pow (by decide))
      ((integrable_finsetSum _ fun i _ ↦
        (integrable_finsetSum _ fun k _ ↦ ht_int i k).const_mul _).const_mul _) hR_pt
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun k _ ↦ ht_int i k).const_mul _] at hmono
    have hsimpl : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (K : ℝ) * ∑ k ∈ Finset.range K,
        (2 * (L ^ 2 * ρ ^ 2) + 4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2 +
          4 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2) ∂μ =
        2 * (K : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
        4 * (K : ℝ) * L ^ 2 * (∑ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k) +
        4 * (K : ℝ) ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t := by
      have hi : ∀ i : Fin m, ∫ ω, (K : ℝ) * ∑ k ∈ Finset.range K,
          (2 * (L ^ 2 * ρ ^ 2) + 4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2 +
            4 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2) ∂μ =
          (K : ℝ) * ∑ k ∈ Finset.range K, (2 * (L ^ 2 * ρ ^ 2) +
            4 * L ^ 2 * (∫ ω, ‖Y i k ω - X ω i‖ ^ 2 ∂μ) +
            4 * L ^ 2 * (∫ ω, ‖X ω i - xbar ω‖ ^ 2 ∂μ)) := by
        intro i
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ ht_int i k]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hIa : Integrable (fun _ : Ω ↦ 2 * (L ^ 2 * ρ ^ 2)) μ := integrable_const _
        have hIb : Integrable (fun ω ↦ 4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2) μ :=
          (hYint i k).const_mul _
        have hIab : Integrable (fun ω ↦ 2 * (L ^ 2 * ρ ^ 2) +
            4 * L ^ 2 * ‖Y i k ω - X ω i‖ ^ 2) μ := hIa.add hIb
        have hIc : Integrable (fun ω ↦ 4 * L ^ 2 * ‖X ω i - xbar ω‖ ^ 2) μ :=
          (hXint i).const_mul _
        rw [integral_add hIab hIc, integral_add hIa hIb,
          integral_const, integral_const_mul, integral_const_mul]
        simp
      simp_rw [hi, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.range K)]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      simp only [localIterMSE_def, consensusMSE_def, X, Y, xbar, ← Finset.mul_sum]
      field_simp [hm0]
    rwa [hsimpl] at hmono
  -- Step 4: Bound `∫ ‖N‖^2 ≤ K σ_l^2`
  have hN_bound : ∫ ω, ‖N ω‖ ^ 2 ∂μ ≤ (K : ℝ) * σ_l ^ 2 := by
    have hNeq : ∀ ω, ‖N ω‖ ^ 2 = (m : ℝ)⁻¹ ^ 2 *
        ‖∑ i : Fin m, ∑ k ∈ Finset.range K, E i k ω‖ ^ 2 := fun ω ↦ by
      simp [N, norm_smul, mul_pow]
    simp_rw [hNeq, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left
      (integral_norm_double_sum_noise_sq_le hs hv hξ W η ρ K Q x₀ t) (sq_nonneg (m : ℝ)⁻¹)
    have h2 : (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * (K : ℝ) * σ_l ^ 2) =
        (m : ℝ)⁻¹ * ((K : ℝ) * σ_l ^ 2) := by
      field_simp [hm0]
    have h3 : (m : ℝ)⁻¹ * ((K : ℝ) * σ_l ^ 2) ≤ 1 * ((K : ℝ) * σ_l ^ 2) :=
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm)) (by positivity)
    linarith
  -- Step 5: Linear inner-product term via martingale orthogonality and Young's inequality
  have hgrad_N_zero : ∫ ω, ⟪gradient (globalObj 𝒟 F) (xbar ω), N ω⟫ ∂μ = 0 := by
    have : Nonempty Ξ := nonempty_of_isProbabilityMeasure (𝒟 ⟨0, hm⟩)
    simp_rw [show ∀ ω, ⟪gradient (globalObj 𝒟 F) (xbar ω), N ω⟫ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        ⟪gradient (globalObj 𝒟 F) (xbar ω), E i k ω⟫ from
      fun ω ↦ by simp only [N, real_inner_smul_right, inner_sum]]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun k _ ↦ hgradL2.integrable_inner (𝕜 := ℝ) (hEL2 i k)]
    have hzero : ∀ i : Fin m, ∫ ω, ∑ k ∈ Finset.range K,
        ⟪gradient (globalObj 𝒟 F) (xbar ω), E i k ω⟫ ∂μ = 0 := by
      intro i
      rw [integral_finsetSum _ fun k _ ↦ hgradL2.integrable_inner (𝕜 := ℝ) (hEL2 i k)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      let S : Set (ℕ × ℕ × Fin m) :=
        {p | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨ (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)}
      have hfac_X : ∀ l : Fin m, ∃ φl : (S → Ξ) → EuclideanSpace ℝ (Fin d),
          Measurable φl ∧ ∀ ω, X ω l = φl (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω) := by
        intro l
        obtain ⟨φY, hφYm, hφYeq⟩ :=
          exists_past_factorization_localSAMIter hs hv W η ρ K Q x₀ ξ t 0 l
        have hsub : ∀ p : pastIdx m K t 0, p.1 ∈ S := by
          intro ⟨⟨r, τ, j⟩, hp⟩
          rw [pastIdx_def] at hp
          simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range,
            Finset.mem_singleton, Finset.mem_univ, and_true, Nat.not_lt_zero, and_false,
            or_false] at hp
          exact Or.inl hp.1
        refine ⟨fun g ↦ φY (fun p ↦ g ⟨p.1, hsub p⟩),
          hφYm.comp (Measurable.of_eval fun p ↦ measurable_pi_apply (⟨p.1, hsub p⟩ : S)),
          fun ω ↦ by simpa [X, localSAMIter_zero] using hφYeq ω⟩
      classical
      choose φX hφXm hφXe using hfac_X
      refine integral_inner_noise_eq_zero hs hv hξ W η ρ K Q x₀ t k i hgradL2
        ⟨fun g ↦ gradient (globalObj 𝒟 F) ((m : ℝ)⁻¹ • ∑ l : Fin m, φX l g), ?_, fun ω ↦ ?_⟩
      · have hcontG : Continuous (gradient (globalObj 𝒟 F)) := by
          rw [globalObj_def]; exact hsmG.continuous_grad
        exact hcontG.measurable.comp
          ((measurable_const : Measurable (fun _ : S → Ξ ↦ (m : ℝ)⁻¹)).smul
            (Finset.measurable_sum Finset.univ fun l _ ↦ hφXm l))
      · dsimp only [xbar]
        rw [avgModel_apply]
        congr 2
        exact Finset.sum_congr rfl fun l _ ↦ hφXe l ω
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  have hgrad_norm_eq :
      ∫ ω, ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 ∂μ =
        expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := (expectedGradNormSq_def ..).symm
  have hlin_bound : ∫ ω, ⟪gradient (globalObj 𝒟 F) (xbar ω), xbar1 ω - xbar ω⟫ ∂μ ≤
      -(η * (K : ℝ) / 2) * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
      (η / (2 * (K : ℝ))) * ∫ ω, ‖R ω‖ ^ 2 ∂μ := by
    have hpt_lin : ∀ ω, ⟪gradient (globalObj 𝒟 F) (xbar ω), xbar1 ω - xbar ω⟫ =
        -(η * (K : ℝ)) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 -
        η * ⟪gradient (globalObj 𝒟 F) (xbar ω), R ω⟫ -
        η * ⟪gradient (globalObj 𝒟 F) (xbar ω), N ω⟫ := fun ω ↦ by
      rw [hdiff_eq ω, inner_neg_right, real_inner_smul_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    simp_rw [hpt_lin]
    have hI1 : Integrable (fun ω ↦ -(η * (K : ℝ)) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2) μ :=
      (hgradL2.integrable_norm_pow (by decide)).const_mul (-(η * (K : ℝ)))
    have hI2 : Integrable (fun ω ↦ η * ⟪gradient (globalObj 𝒟 F) (xbar ω), R ω⟫) μ :=
      (hgradL2.integrable_inner (𝕜 := ℝ) hRL2).const_mul η
    have hI12 : Integrable (fun ω ↦ -(η * (K : ℝ)) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 -
        η * ⟪gradient (globalObj 𝒟 F) (xbar ω), R ω⟫) μ := hI1.sub hI2
    have hI3 : Integrable (fun ω ↦ η * ⟪gradient (globalObj 𝒟 F) (xbar ω), N ω⟫) μ :=
      (hgradL2.integrable_inner (𝕜 := ℝ) hNL2).const_mul η
    rw [integral_sub hI12 hI3, integral_sub hI1 hI2, integral_const_mul,
      integral_const_mul, integral_const_mul, hgrad_N_zero, mul_zero, sub_zero]
    have hY1 : Integrable (fun ω ↦ ((K : ℝ) / 2) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2) μ :=
      (hgradL2.integrable_norm_pow (by decide)).const_mul ((K : ℝ) / 2)
    have hY2 : Integrable (fun ω ↦ (1 / (2 * (K : ℝ))) * ‖R ω‖ ^ 2) μ :=
      (hRL2.integrable_norm_pow (by decide)).const_mul (1 / (2 * (K : ℝ)))
    have hY12 : Integrable (fun ω ↦ ((K : ℝ) / 2) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 +
        (1 / (2 * (K : ℝ))) * ‖R ω‖ ^ 2) μ := hY1.add hY2
    have hyoung_int := integral_mono
      (show Integrable (fun ω ↦ -⟪gradient (globalObj 𝒟 F) (xbar ω), R ω⟫) μ from
        (hgradL2.integrable_inner (𝕜 := ℝ) hRL2).neg)
      hY12 fun ω ↦ by
      have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm
        (gradient (globalObj 𝒟 F) (xbar ω)) (R ω))
      have hsq : 0 ≤ ((K : ℝ) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ - ‖R ω‖) ^ 2 := sq_nonneg _
      have hdiv : 2 * (K : ℝ) * (‖gradient (globalObj 𝒟 F) (xbar ω)‖ * ‖R ω‖) ≤
          (K : ℝ) ^ 2 * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 + ‖R ω‖ ^ 2 := by nlinarith
      have hprod : ‖gradient (globalObj 𝒟 F) (xbar ω)‖ * ‖R ω‖ ≤
          ((K : ℝ) / 2) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 +
          (1 / (2 * (K : ℝ))) * ‖R ω‖ ^ 2 := by
        have hpos2K : (0 : ℝ) < 2 * (K : ℝ) := by positivity
        rw [← mul_le_mul_iff_right₀ hpos2K]
        have hEq : (2 * (K : ℝ)) * (((K : ℝ) / 2) * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 +
            (1 / (2 * (K : ℝ))) * ‖R ω‖ ^ 2) =
            (K : ℝ) ^ 2 * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 + ‖R ω‖ ^ 2 := by
          field_simp [hK0]
        linarith
      linarith
    rw [integral_neg, integral_add hY1 hY2, integral_const_mul, integral_const_mul,
      hgrad_norm_eq] at hyoung_int
    rw [hgrad_norm_eq]
    have hmul := mul_le_mul_of_nonneg_left hyoung_int hη0.le
    have hcoeff1 : η * ((K : ℝ) / 2) = η * (K : ℝ) / 2 := by ring
    have hcoeff2 : η * (1 / (2 * (K : ℝ))) = η / (2 * (K : ℝ)) := by ring
    linarith [
      show η * (((K : ℝ) / 2) * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
          (1 / (2 * (K : ℝ))) * ∫ ω, ‖R ω‖ ^ 2 ∂μ) =
        (η * (K : ℝ) / 2) * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
        (η / (2 * (K : ℝ))) * ∫ ω, ‖R ω‖ ^ 2 ∂μ by ring,
      show η * -∫ a, ⟪gradient (globalObj 𝒟 F) (xbar a), R a⟫ ∂μ =
        -η * ∫ a, ⟪gradient (globalObj 𝒟 F) (xbar a), R a⟫ ∂μ by ring]
  -- Step 6: Quadratic term via weighted norm-square bounds
  have hquad_bound : ∫ ω, ‖xbar1 ω - xbar ω‖ ^ 2 ∂μ ≤
      2 * η ^ 2 * (K : ℝ) ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
      4 * η ^ 2 * ∫ ω, ‖R ω‖ ^ 2 ∂μ +
      4 * η ^ 2 * ∫ ω, ‖N ω‖ ^ 2 ∂μ := by
    have hQ1 : Integrable (fun ω ↦
        2 * η ^ 2 * (K : ℝ) ^ 2 * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2) μ :=
      (hgradL2.integrable_norm_pow (by decide)).const_mul _
    have hQ2 : Integrable (fun ω ↦ 4 * η ^ 2 * ‖R ω‖ ^ 2) μ :=
      (hRL2.integrable_norm_pow (by decide)).const_mul _
    have hQ12 : Integrable (fun ω ↦
        2 * η ^ 2 * (K : ℝ) ^ 2 * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 +
        4 * η ^ 2 * ‖R ω‖ ^ 2) μ := hQ1.add hQ2
    have hQ3 : Integrable (fun ω ↦ 4 * η ^ 2 * ‖N ω‖ ^ 2) μ :=
      (hNL2.integrable_norm_pow (by decide)).const_mul _
    have hQ123 : Integrable (fun ω ↦
        (2 * η ^ 2 * (K : ℝ) ^ 2 * ‖gradient (globalObj 𝒟 F) (xbar ω)‖ ^ 2 +
        4 * η ^ 2 * ‖R ω‖ ^ 2) + 4 * η ^ 2 * ‖N ω‖ ^ 2) μ := hQ12.add hQ3
    have hmono := integral_mono (hsub_L2.integrable_norm_pow (by decide)) hQ123 fun ω ↦ by
      rw [hdiff_eq ω, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow]
      have h1 := norm_add_sq_le_weighted
        ((K : ℝ) • gradient (globalObj 𝒟 F) (xbar ω) + R ω) (N ω) (c := (1 : ℝ) / 3) (by norm_num)
      have h2 := norm_add_sq_le_weighted
        ((K : ℝ) • gradient (globalObj 𝒟 F) (xbar ω)) (R ω) (c := (1 : ℝ) / 2) (by norm_num)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg K), mul_pow] at h2
      nlinarith [sq_nonneg η]
    rw [integral_add hQ12 hQ3, integral_add hQ1 hQ2,
      integral_const_mul, integral_const_mul, integral_const_mul, hgrad_norm_eq] at hmono
    exact hmono
  -- Step 7: Assemble all bounds
  have hR_coeff : 0 ≤ η / (2 * (K : ℝ)) + 2 * η ^ 2 * L :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hs'.1)
  have hR_scaled := mul_le_mul_of_nonneg_left hR_bound hR_coeff
  have hN_scaled : 2 * η ^ 2 * L * ∫ ω, ‖N ω‖ ^ 2 ∂μ ≤ 2 * η ^ 2 * (K : ℝ) * L * σ_l ^ 2 := by
    have := mul_le_mul_of_nonneg_left hN_bound
      (mul_nonneg (by positivity) hs'.1 : 0 ≤ 2 * η ^ 2 * L)
    linarith
  have hQ_scaled :=
    mul_le_mul_of_nonneg_left hquad_bound (div_nonneg hs'.1 (by norm_num) : 0 ≤ L / 2)
  have hR_expand : (η / (2 * (K : ℝ)) + 2 * η ^ 2 * L) *
      (2 * (K : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
        4 * (K : ℝ) * L ^ 2 * (∑ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k) +
        4 * (K : ℝ) ^ 2 * L ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t) =
      (η * (K : ℝ) * L ^ 2 + 4 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) * ρ ^ 2 +
      (2 * η * L ^ 2 + 8 * η ^ 2 * (K : ℝ) * L ^ 3) *
        (∑ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k) +
      (2 * η * (K : ℝ) * L ^ 2 + 8 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) *
        consensusMSE μ W F η ρ K Q ξ x₀ t := by
    field_simp [hK0]
    ring
  rw [hR_expand] at hR_scaled
  have heq0 : ∫ ω, globalObj 𝒟 F (xbar ω) ∂μ = expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t :=
    (expectedGlobalObj_def ..).symm
  have heq1 : ∫ ω, globalObj 𝒟 F (xbar1 ω) ∂μ =
      expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ (t + 1) := (expectedGlobalObj_def ..).symm
  rw [heq0, heq1] at hdescent
  linarith

end RoundDescent

end Papers.arxiv_2302_04083
