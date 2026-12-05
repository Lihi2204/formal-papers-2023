module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Zhang, Jiang Hu, Mikael Johansson,
   "Composite federated learning with heterogeneous data", arXiv:2309.01795 (v1),
   https://arxiv.org/abs/2309.01795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01795.Assumptions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Key Convergence Lemmas for Composite Federated Learning

Appendix Lemmas 3.4 and 3.5, together with
the proximal three-point inequality from Jiaojiao Zhang, Jiang Hu,
and Mikael Johansson, *Composite federated learning with heterogeneous data*, `arXiv:2309.01795v1`.

## Main declarations

* `Papers.arxiv_2309_01795.proximalOp_three_point_le`: three-point property
  `\label{eqn:three-point}` of the proximal operator $P_{\tilde{\eta} g}$.
* `expect_lambda_diff_sq_sub_le`: Lemma 3.4, bounding the evolution of local direction inconsistency
  $\mathbb{E}\|\Lambda^{r+2} - \bar{\Lambda}^{r+2}\|^2$.
* `Papers.arxiv_2309_01795.expect_preProx_sub_opt_sq_le`: Lemma 3.5, one-step progress of
  $\mathbb{E}\|P_{\tilde{\eta} g}(\bar{x}^{r+2}) - x^\star\|^2$.

## Source correspondence

* Appendix `\label{app:prf-thm-utility}` (`\label{lem:Lambda-4.4}` / `\label{eq:Lambda-19}`):
  `expect_lambda_diff_sq_sub_le`.
* Appendix `\label{app:prf-thm-utility}` (`\label{lem:x-x*-4.5}` / `\label{eqn:three-point}` /
  `\label{eq:x-bar-x*-24}`): `proximalOp_three_point_le`, `expect_preProx_sub_opt_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2309_01795

section AlgebraicHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_add_sq_le_two_mul (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h3 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  linarith

private lemma norm_sub_sq_le_two_mul (a b : H) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul a (-b)

private lemma norm_add_sq_le_young (a b : H) {c : ℝ} (hc : 0 < c) :
    ‖a + b‖ ^ 2 ≤ (1 + c) * ‖a‖ ^ 2 + (1 + c⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have h3 : 0 ≤ (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hcross : 2 * (‖a‖ * ‖b‖) ≤ c * ‖a‖ ^ 2 + c⁻¹ * ‖b‖ ^ 2 := by
    have hexp : (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2 =
        c * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + c⁻¹ * ‖b‖ ^ 2 := by
      calc (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2
          = Real.sqrt c ^ 2 * ‖a‖ ^ 2 - 2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * (‖a‖ * ‖b‖) +
              (Real.sqrt c ^ 2)⁻¹ * ‖b‖ ^ 2 := by ring
        _ = c * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + c⁻¹ * ‖b‖ ^ 2 := by
            rw [hsq, mul_inv_cancel₀ hne]; ring
    linarith
  linarith

private lemma norm_add_sq_le_tau_split (a b : H) {τ : ℕ} (hτ : 2 ≤ τ) :
    ‖a + b‖ ^ 2 ≤ (1 + 1 / ((τ : ℝ) - 1)) * ‖a‖ ^ 2 + (τ : ℝ) * ‖b‖ ^ 2 := by
  have hτ_gt : (1 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hc : 0 < 1 / ((τ : ℝ) - 1) := by positivity
  have h := norm_add_sq_le_young a b hc
  have hinv : 1 + (1 / ((τ : ℝ) - 1))⁻¹ = (τ : ℝ) := by
    have hne : (τ : ℝ) - 1 ≠ 0 := sub_ne_zero.2 hτ_gt.ne'
    field_simp
    ring
  rwa [hinv] at h

private lemma inner_le_half_div_add_half_mul (a b : H) {α : ℝ} (hα : 0 < α) :
    ⟪a, b⟫_ℝ ≤ (2 * α)⁻¹ * ‖a‖ ^ 2 + (α / 2) * ‖b‖ ^ 2 := by
  have h1 : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (‖a‖ - α * ‖b‖) ^ 2 := sq_nonneg _
  have h2 : ‖a‖ * ‖b‖ ≤ (2 * α)⁻¹ * ‖a‖ ^ 2 + (α / 2) * ‖b‖ ^ 2 := by
    have hne : α ≠ 0 := hα.ne'
    have hmul : 2 * α * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + α ^ 2 * ‖b‖ ^ 2 := by nlinarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 (by positivity : 0 ≤ 2 * α))
    have hsimp : (2 * α)⁻¹ * (‖a‖ ^ 2 + α ^ 2 * ‖b‖ ^ 2) =
        (2 * α)⁻¹ * ‖a‖ ^ 2 + (α / 2) * ‖b‖ ^ 2 := by
      field_simp
    have hlhs : (2 * α)⁻¹ * (2 * α * (‖a‖ * ‖b‖)) = ‖a‖ * ‖b‖ := by
      field_simp
    linarith
  exact h1.trans h2

private lemma norm_finset_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Nat.cast_succ]
      by_cases hs : s = ∅
      · subst hs; simp
      · have hcard : (0 : ℝ) < (s.card : ℝ) :=
          Nat.cast_pos.2 (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs))
        have hc : 0 < (s.card : ℝ) := hcard
        have hy := norm_add_sq_le_young (v a) (∑ i ∈ s, v i) hc
        have hinv : 1 + (s.card : ℝ)⁻¹ = ((s.card : ℝ) + 1) / (s.card : ℝ) := by
          field_simp [hcard.ne']
        rw [hinv] at hy
        have hmul : ((s.card : ℝ) + 1) / (s.card : ℝ) * ‖∑ i ∈ s, v i‖ ^ 2 ≤
            ((s.card : ℝ) + 1) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
          calc ((s.card : ℝ) + 1) / (s.card : ℝ) * ‖∑ i ∈ s, v i‖ ^ 2
              ≤ ((s.card : ℝ) + 1) / (s.card : ℝ) * ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
            _ = ((s.card : ℝ) + 1) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
                field_simp [hcard.ne']
        linarith

private lemma exp_five_fourths_le_four : Real.exp (5 / 4 : ℝ) ≤ 4 := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h5 : Real.exp (5 : ℝ) ≤ (4 : ℝ) ^ 4 := by
    rw [hpow]
    have hle : (Real.exp 1) ^ 5 ≤ (27182818286 / 10000000000 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le 5
    linarith [show (27182818286 / 10000000000 : ℝ) ^ 5 ≤ (4 : ℝ) ^ 4 by norm_num]
  have h4 : (Real.exp (5 / 4 : ℝ)) ^ 4 = Real.exp (5 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0)).1
    (h4.trans_le h5)

private lemma avgVec_sum {ι : Type*} {n : ℕ} (s : Finset ι) (u : ι → Fin n → H) :
    avgVec (fun i ↦ ∑ t ∈ s, u t i) = ∑ t ∈ s, avgVec (u t) := by
  simp only [avgVec_def]
  rw [Finset.sum_comm, Finset.smul_sum]

end AlgebraicHelpers

section ExpectationHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrable_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → ℝ) (hu : ∀ i ∈ s, Integrable (u i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, u i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, u i ω) = fun ω ↦ u a ω + ∑ i ∈ s, u i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hu a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → ℝ) (hu : ∀ i ∈ s, Integrable (u i) P) :
    ∫ ω, ∑ i ∈ s, u i ω ∂P = ∑ i ∈ s, ∫ ω, u i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hu a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
      congr 1
      exact ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)

private lemma integrable_norm_sq_of_memLp2 {H : Type*} [NormedAddCommGroup H]
    {P : Measure Ω} {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa [Real.rpow_two] using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma memLp2_finset_sum {ι H : Type*} [NormedAddCommGroup H]
    {P : Measure Ω} (s : Finset ι) (u : ι → Ω → H) (hu : ∀ i ∈ s, MemLp (u i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, u i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, u i ω) = fun ω ↦ u a ω + ∑ i ∈ s, u i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hu a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma integrable_inner_of_memLp2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hmul : MemLp (fun ω ↦ ‖f ω‖ * ‖g ω‖) 1 P := hf.norm.mul hg.norm
  refine (memLp_one_iff_integrable.1 hmul).mono'
    (hf.aestronglyMeasurable.inner (𝕜 := ℝ) hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [abs_real_inner_le_norm]

end ExpectationHelpers

section ThreePointProperty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proximal three-point inequality (`\label{eqn:three-point}`, lines 664–668)**:
for $x^+ = P_{\gamma g}(u - \gamma d)$ with $\gamma > 0$ and any $z$ with $g(z) \ne \top$,
$\langle d, x^+ - z\rangle \le -\frac{1}{2\gamma}\|x^+ - u\|^2 + \frac{1}{2\gamma}\|u - z\|^2 -
\frac{1}{2\gamma}\|x^+ - z\|^2 + g(z) - g(x^+)$. -/
theorem proximalOp_three_point_le {g : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {γ : ℝ≥0} (hγ : 0 < γ) (u d z : H) (hz : g z ≠ ⊤) :
    let xPlus := VariationalAnalysis.proximalOp g γ (u - (γ : ℝ) • d)
    ⟪d, xPlus - z⟫_ℝ ≤
      -(2 * (γ : ℝ))⁻¹ * ‖xPlus - u‖ ^ 2 +
      (2 * (γ : ℝ))⁻¹ * ‖u - z‖ ^ 2 -
      (2 * (γ : ℝ))⁻¹ * ‖xPlus - z‖ ^ 2 +
      (g z).toReal - (g xPlus).toReal := by
  intro xPlus
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hγ_ne : (γ : ℝ) ≠ 0 := hγ_pos.ne'
  have hmem := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hψ hconv hlsc hγ
    (u - (γ : ℝ) • d)
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hmem hz
  rw [innerₗ_apply_apply] at hsub
  have hvec : (γ : ℝ)⁻¹ • ((u - (γ : ℝ) • d) - xPlus) = (γ : ℝ)⁻¹ • (u - xPlus) - d := by
    rw [sub_right_comm, smul_sub, inv_smul_smul₀ hγ_ne]
  rw [hvec, inner_sub_right, real_inner_smul_right] at hsub
  have hcomm1 : ⟪z - xPlus, u - xPlus⟫_ℝ = ⟪u - xPlus, z - xPlus⟫_ℝ := real_inner_comm _ _
  have hcomm2 : ⟪z - xPlus, d⟫_ℝ = -⟪d, xPlus - z⟫_ℝ := by
    rw [real_inner_comm, show z - xPlus = -(xPlus - z) by abel, inner_neg_right]
  rw [hcomm1, hcomm2] at hsub
  have hthree : 2 * ⟪u - xPlus, z - xPlus⟫_ℝ =
      ‖xPlus - u‖ ^ 2 + ‖xPlus - z‖ ^ 2 - ‖u - z‖ ^ 2 := by
    have hdiff : (u - xPlus) - (z - xPlus) = u - z := by abel
    have hexp := norm_sub_sq_real (u - xPlus) (z - xPlus)
    rw [hdiff, norm_sub_rev u xPlus, norm_sub_rev z xPlus] at hexp
    linarith
  have hlin : ⟪d, xPlus - z⟫_ℝ ≤
      -(γ : ℝ)⁻¹ * ⟪u - xPlus, z - xPlus⟫_ℝ + (g z).toReal - (g xPlus).toReal := by
    linarith
  refine hlin.trans_eq ?_
  rw [show ⟪u - xPlus, z - xPlus⟫_ℝ =
    (‖xPlus - u‖ ^ 2 + ‖xPlus - z‖ ^ 2 - ‖u - z‖ ^ 2) / 2 by linarith]
  field_simp
  ring

end ThreePointProperty

section ConvergenceLemmas

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- **Lemma 3.4 (`\label{lem:Lambda-4.4}`, Eq. `\label{eq:Lambda-19}`)**:
under Assumptions 3.1, 3.2, and 3.3, for every round `r : ℕ`,
$$\mathbb{E}\left[\sum_{i=1}^n \|\Lambda_i^{r+2} - \bar{\Lambda}^{r+2}\|^2\right] -
2\eta^2\tau^2 L^2 n\,
  \mathbb{E}\|P_{\tilde{\eta} g}(\bar{x}^{r+2}) - P_{\tilde{\eta} g}(\bar{x}^{r+1})\|^2 \le
4\eta^2\tau L^2 \sum_{t=0}^{\tau-1} \sum_{i=1}^n
  \mathbb{E}\|z_{i,t}^{r+1} - P_{\tilde{\eta} g}(\bar{x}^{r+1})\|^2 +
4\eta^2\tau n \frac{\sigma^2}{b}.$$ -/
theorem expect_lambda_diff_sq_sub_le [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (r : ℕ) :
    ∫ ω, ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
        avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))‖ ^ 2 ∂P -
      2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) *
        ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) (r + 1) -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 *
        ∑ t ∈ Finset.range τ, ∑ i : Fin n,
          ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P +
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
  have hL_nonneg : 0 ≤ L := hf.2.1.le
  have hmem := memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀
  let u : ℕ → Ω → H := fun k ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) k
  let z : ℕ → Fin n → Ω → H := fun t i ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) r t i
  let s : ℕ → Fin n → Ω → H := fun t i ω ↦
    stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)
  let Y : Fin n → Ω → H := fun i ω ↦
    (τ : ℝ) • grad i (u (r + 1) ω) - ∑ t ∈ Finset.range τ, stochGradAt g η η_g τ x₀ G r t i ω
  have hY_memLp : ∀ i : Fin n, MemLp (Y i) 2 P := fun i ↦
    ((hmem (r + 1)).2.2.2.2.2 i |> fun _ ↦ by
      have hgi : MemLp (fun ω ↦ grad i (u (r + 1) ω)) 2 P := by
        have hlip := (hf.2.2 i).2.lipschitz
        have hu2 := (hmem (r + 1)).2.2.1
        have hmeas := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg (r + 1)).2.2.1
        refine MemLp.mono' ((hu2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
          (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
            (hmeas.mono (hsg.le_ambient (r + 1) 0))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hd := hlip (u (r + 1) ω) 0
        rw [sub_zero] at hd
        have htri : ‖grad i (u (r + 1) ω)‖ ≤
            ‖grad i (u (r + 1) ω) - grad i 0‖ + ‖grad i 0‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (grad i (u (r + 1) ω) - grad i 0) (grad i 0)
        exact htri.trans (add_le_add_left hd _)
      exact (hgi.const_smul (τ : ℝ)).sub
        (memLp2_finset_sum (Finset.range τ) _ fun t _ ↦ hsg.2.2.2.2.2.1 r t i))
  have hpt : ∀ ω : Ω,
      ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))‖ ^ 2 ≤
      (η : ℝ) ^ 2 * ∑ i : Fin n, ‖Y i ω‖ ^ 2 := by
    intro ω
    have hlam_eq : ∀ i : Fin n,
        lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1)) =
        (η : ℝ) • (Y i ω - avgVec (fun j ↦ Y j ω)) := by
      intro i
      rw [lambdaVec_succ_eq_sum grad g hη hηg τ (x₀ ω) (G ω) r i,
        avgVec_lambdaVec grad g hη hηg τ (x₀ ω) (G ω) (r + 1)]
      simp only [Y, avgVec_sub, avgVec_smul, avgGrad_def, avgVec_sum, mul_smul, u, stochGradAt_def]
      module
    have hnorm_eq : ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))‖ ^ 2 =
        (η : ℝ) ^ 2 * ∑ i : Fin n, ‖Y i ω - avgVec (fun j ↦ Y j ω)‖ ^ 2 := by
      simp_rw [hlam_eq, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg η), mul_pow,
        ← Finset.mul_sum]
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_left (sum_norm_sub_avgVec_sq_le fun j ↦ Y j ω) (sq_nonneg _)
  have hint_lhs : Integrable (fun ω ↦ ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
        avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))‖ ^ 2) P := by
    refine integrable_finset_sum_real Finset.univ _ fun i _ ↦ ?_
    have hsub_memLp : MemLp (fun ω ↦
        lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))) 2 P := by
      refine ((hmem (r + 1)).2.2.2.2.2 i).sub ?_
      simp only [avgVec_def]
      exact (memLp2_finset_sum Finset.univ _ fun j _ ↦
        (hmem (r + 1)).2.2.2.2.2 j).const_smul ((n : ℝ)⁻¹)
    exact integrable_norm_sq_of_memLp2 hsub_memLp
  have hint_Y : Integrable (fun ω ↦ (η : ℝ) ^ 2 * ∑ i : Fin n, ‖Y i ω‖ ^ 2) P :=
    (integrable_finset_sum_real Finset.univ _ fun i _ ↦
      integrable_norm_sq_of_memLp2 (hY_memLp i)).const_mul _
  have hstep1 : ∫ ω, ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
        avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))‖ ^ 2 ∂P ≤
      (η : ℝ) ^ 2 * ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P := by
    calc ∫ ω, ∑ i : Fin n,
          ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1) i -
            avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) (r + 1))‖ ^ 2 ∂P
        ≤ ∫ ω, (η : ℝ) ^ 2 * ∑ i : Fin n, ‖Y i ω‖ ^ 2 ∂P :=
          integral_mono hint_lhs hint_Y hpt
      _ = (η : ℝ) ^ 2 * ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finset_sum_real Finset.univ _ fun i _ ↦
            integrable_norm_sq_of_memLp2 (hY_memLp i)]
  have hYi_bound : ∀ i : Fin n,
      ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤
        2 * (τ : ℝ) ^ 2 * L ^ 2 * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
        4 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
        4 * ((τ : ℝ) * (σ ^ 2 / (b : ℝ))) := by
    intro i
    let U : Ω → H := fun ω ↦ (τ : ℝ) • (grad i (u (r + 1) ω) - grad i (u r ω))
    let V : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ, (grad i (u r ω) - grad i (z t i ω))
    let W : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ, s t i ω
    have hsplit : ∀ ω : Ω, ‖Y i ω‖ ^ 2 ≤
        2 * ‖U ω‖ ^ 2 + 4 * ‖V ω‖ ^ 2 + 4 * ‖W ω‖ ^ 2 := by
      intro ω
      have hdecomp : Y i ω = U ω + (V ω - W ω) := by
        simp only [Y, U, V, W, s, stochGradAt_def, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, Nat.cast_smul_eq_nsmul]
        module
      rw [hdecomp]
      have h1 := norm_add_sq_le_two_mul (U ω) (V ω - W ω)
      have h2 := norm_sub_sq_le_two_mul (V ω) (W ω)
      linarith
    have hU_pt : ∀ ω : Ω, ‖U ω‖ ^ 2 ≤ (τ : ℝ) ^ 2 * L ^ 2 * ‖u (r + 1) ω - u r ω‖ ^ 2 := by
      intro ω
      simp only [U, norm_smul, Real.norm_natCast]
      have hlip := (hf.2.2 i).2.lipschitz (u (r + 1) ω) (u r ω)
      have hsq : ‖grad i (u (r + 1) ω) - grad i (u r ω)‖ ^ 2 ≤
          L ^ 2 * ‖u (r + 1) ω - u r ω‖ ^ 2 := by
        nlinarith [norm_nonneg (grad i (u (r + 1) ω) - grad i (u r ω)),
          norm_nonneg (u (r + 1) ω - u r ω)]
      nlinarith [sq_nonneg (τ : ℝ)]
    have hV_pt : ∀ ω : Ω, ‖V ω‖ ^ 2 ≤
        (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
      intro ω
      have hcs := norm_finset_sum_sq_le_card_mul (Finset.range τ)
        (fun t ↦ grad i (u r ω) - grad i (z t i ω))
      rw [Finset.card_range] at hcs
      have hsum_lip : ∑ t ∈ Finset.range τ, ‖grad i (u r ω) - grad i (z t i ω)‖ ^ 2 ≤
          L ^ 2 * ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hlip := (hf.2.2 i).2.lipschitz (u r ω) (z t i ω)
        rw [norm_sub_rev (u r ω) (z t i ω)] at hlip
        nlinarith [norm_nonneg (grad i (u r ω) - grad i (z t i ω)),
          norm_nonneg (z t i ω - u r ω)]
      calc ‖V ω‖ ^ 2
          ≤ (τ : ℝ) * ∑ t ∈ Finset.range τ, ‖grad i (u r ω) - grad i (z t i ω)‖ ^ 2 := hcs
        _ ≤ (τ : ℝ) * (L ^ 2 * ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_lip (Nat.cast_nonneg τ)
        _ = (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by ring
    have hu_diff_memLp : MemLp (fun ω ↦ u (r + 1) ω - u r ω) 2 P :=
      (hmem (r + 1)).2.2.1.sub (hmem r).2.2.1
    have hz_diff_memLp : ∀ t, MemLp (fun ω ↦ z t i ω - u r ω) 2 P := fun t ↦
      ((hmem r).2.2.2.2.1 t i).sub (hmem r).2.2.1
    have hW_memLp : MemLp W 2 P := by
      refine memLp2_finset_sum (Finset.range τ) (fun t ↦ s t i) fun t _ ↦ ?_
      refine (hsg.2.2.2.2.2.1 r t i).sub ?_
      have hlip := (hf.2.2 i).2.lipschitz
      have hz2 := (hmem r).2.2.2.2.1 t i
      have hmeas := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i
      refine MemLp.mono' ((hz2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
        (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
          (hmeas.mono (hsg.le_ambient r t))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hd := hlip (z t i ω) 0
      rw [sub_zero] at hd
      have htri : ‖grad i (z t i ω)‖ ≤ ‖grad i (z t i ω) - grad i 0‖ + ‖grad i 0‖ := by
        rw [add_comm]; exact norm_le_insert' _ _
      exact htri.trans (add_le_add_left hd _)
    have hU_memLp : MemLp U 2 P := by
      have hlip := (hf.2.2 i).2.lipschitz
      have hmeas1 := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg (r + 1)).2.2.1
      have hmeas0 := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.1
      have hdiff_meas : AEStronglyMeasurable (fun ω ↦ grad i (u (r + 1) ω) - grad i (u r ω)) P :=
        (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
          (hmeas1.mono (hsg.le_ambient (r + 1) 0))).sub
          ((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
            (hmeas0.mono (hsg.le_ambient r 0)))).aestronglyMeasurable
      have hgdiff : MemLp (fun ω ↦ grad i (u (r + 1) ω) - grad i (u r ω)) 2 P :=
        MemLp.mono' (hu_diff_memLp.norm.const_mul L) hdiff_meas
          (Filter.Eventually.of_forall fun ω ↦ hlip (u (r + 1) ω) (u r ω))
      exact hgdiff.const_smul (τ : ℝ)
    have hV_memLp : MemLp V 2 P := by
      refine memLp2_finset_sum (Finset.range τ) _ fun t _ ↦ ?_
      have hlip := (hf.2.2 i).2.lipschitz
      have hmeas0 := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.1
      have hmeast := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i
      have hdiff_meas : AEStronglyMeasurable (fun ω ↦ grad i (u r ω) - grad i (z t i ω)) P :=
        (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
          (hmeas0.mono (hsg.le_ambient r 0))).sub
          ((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
            (hmeast.mono (hsg.le_ambient r t)))).aestronglyMeasurable
      refine MemLp.mono' ((hz_diff_memLp t).norm.const_mul L) hdiff_meas
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hd := hlip (u r ω) (z t i ω)
      rwa [norm_sub_rev (u r ω) (z t i ω)] at hd
    have h_uV_int : Integrable (fun ω ↦
        (2 * ((τ : ℝ) ^ 2 * L ^ 2)) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
        (4 * ((τ : ℝ) * L ^ 2)) * ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) P :=
      ((integrable_norm_sq_of_memLp2 hu_diff_memLp).const_mul _).add
        ((integrable_finset_sum_real (Finset.range τ) _ fun t _ ↦
          integrable_norm_sq_of_memLp2 (hz_diff_memLp t)).const_mul _)
    have hRHS_int : Integrable (fun ω ↦
        (2 * ((τ : ℝ) ^ 2 * L ^ 2)) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
        (4 * ((τ : ℝ) * L ^ 2)) * ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 +
        4 * ‖W ω‖ ^ 2) P :=
      h_uV_int.add ((integrable_norm_sq_of_memLp2 hW_memLp).const_mul 4)
    have hint_comb : ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤
        2 * (τ : ℝ) ^ 2 * L ^ 2 * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
        4 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
        4 * ∫ ω, ‖W ω‖ ^ 2 ∂P := by
      have hmono := integral_mono (integrable_norm_sq_of_memLp2 (hY_memLp i)) hRHS_int
        fun ω ↦ by
          have h1 := hsplit ω
          have h2 := hU_pt ω
          have h3 := hV_pt ω
          linarith
      rw [integral_add h_uV_int ((integrable_norm_sq_of_memLp2 hW_memLp).const_mul 4),
        integral_add
          ((integrable_norm_sq_of_memLp2 hu_diff_memLp).const_mul (2 * ((τ : ℝ) ^ 2 * L ^ 2)))
          ((integrable_finset_sum_real (Finset.range τ) _ fun t _ ↦
            integrable_norm_sq_of_memLp2 (hz_diff_memLp t)).const_mul (4 * ((τ : ℝ) * L ^ 2))),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finset_sum_real (Finset.range τ) _ fun t _ ↦
          integrable_norm_sq_of_memLp2 (hz_diff_memLp t)] at hmono
      linarith
    have hW_bound : ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ (τ : ℝ) * (σ ^ 2 / (b : ℝ)) :=
      integral_norm_worker_noise_sum_sq_le hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r i
    linarith
  have hsum_i : ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤
      2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
      4 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ∑ i : Fin n, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
      4 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
    calc ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P
        ≤ ∑ i : Fin n,
            (2 * (τ : ℝ) ^ 2 * L ^ 2 * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
            4 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
            4 * ((τ : ℝ) * (σ ^ 2 / (b : ℝ)))) :=
          Finset.sum_le_sum fun i _ ↦ hYi_bound i
      _ = 2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
          4 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ∑ i : Fin n, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
          4 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          ring
  have hmul_eta := mul_le_mul_of_nonneg_left hsum_i (sq_nonneg (η : ℝ))
  have hfinal := hstep1.trans hmul_eta
  have hring : (η : ℝ) ^ 2 *
      (2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
      4 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ, ∑ i : Fin n, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
      4 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ))) =
      2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) * ∫ ω, ‖u (r + 1) ω - u r ω‖ ^ 2 ∂P +
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 *
        ∑ t ∈ Finset.range τ, ∑ i : Fin n, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P +
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
    ring
  rw [hring] at hfinal
  dsimp only [u, z] at hfinal
  linarith

/-- **Lemma 3.5 (`\label{lem:x-x*-4.5}`, Eq. `\label{eq:x-bar-x*-24}`)**:
under Assumptions 3.1, 3.2, and 3.3, at a global minimizer $x^\star$ of $f + g$
($g(x^\star) \ne \top$),
$$\mathbb{E}\|P_{\tilde{\eta} g}(\bar{x}^{r+2}) - x^\star\|^2 -
2\tilde{\eta}\left(\frac{L}{2} - \frac{1}{4\tilde{\eta}}\right)
\mathbb{E}\|P_{\tilde{\eta} g}(\bar{x}^{r+2}) - P_{\tilde{\eta} g}(\bar{x}^{r+1})\|^2 \le
\left(1 - \frac{\mu\tilde{\eta}}{2}\right)
  \mathbb{E}\|P_{\tilde{\eta} g}(\bar{x}^{r+1}) - x^\star\|^2 +
4\tilde{\eta}^2 \frac{1}{n\tau}\frac{\sigma^2}{b} +
\left(4\tilde{\eta}^2 L^2 + \frac{2\tilde{\eta} L^2}{\mu}\right)
\frac{1}{n\tau} \sum_{i=1}^n \sum_{t=0}^{\tau-1}
  \mathbb{E}\|z_{i,t}^{r+1} - P_{\tilde{\eta} g}(\bar{x}^{r+1})\|^2.$$ -/
theorem expect_preProx_sub_opt_sq_le [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (r : ℕ) :
    let te := tEta (η : ℝ) (η_g : ℝ) τ
    ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) (r + 1) - xStar‖ ^ 2 ∂P -
      2 * te * (L / 2 - (4 * te)⁻¹) *
        ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) (r + 1) -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      (1 - μ * te / 2) * ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) r - xStar‖ ^ 2 ∂P +
      4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) +
      (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) *
        ((n : ℝ) * (τ : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ t ∈ Finset.range τ,
            ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
              preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P := by
  intro te
  have hμ_pos : 0 < μ := hf.1
  have hL_pos : 0 < L := hf.2.1
  have hte_pos : 0 < te := NNReal.coe_pos.2 (tEtaNNReal_pos hη hηg τ)
  have hte_ne : te ≠ 0 := hte_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hnt_pos : 0 < (n : ℝ) * (τ : ℝ) := mul_pos hn_pos hτ_pos
  have hf_sc := avgObj_strongConvexOn hf
  have hf_sm := avgObj_hasLipschitzGrad hf
  have hmem := memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀
  let u : ℕ → Ω → H := fun k ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) k
  let z : ℕ → Fin n → Ω → H := fun t i ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) r t i
  let gAvg : Ω → H := fun ω ↦
    ((n : ℝ) * (τ : ℝ))⁻¹ • ∑ t ∈ Finset.range τ, ∑ i : Fin n, grad i (z t i ω)
  let sAvg : Ω → H := fun ω ↦
    ((n : ℝ) * (τ : ℝ))⁻¹ • ∑ t ∈ Finset.range τ, ∑ i : Fin n,
      (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω))
  let d : Ω → H := fun ω ↦ gAvg ω + sAvg ω
  have hxBar_succ_eq : ∀ ω : Ω,
      xBarSeq g η η_g τ (x₀ ω) (G ω) (r + 1) = u r ω - te • d ω := by
    intro ω
    rw [xBar_succ_eq_sub_avg_grad g hη hηg τ (x₀ ω) (G ω) r]
    congr 1
    simp only [te, tEta_def, d, gAvg, sAvg, avgVec_def, stochGradAt_def, z]
    rw [← smul_add, ← Finset.sum_add_distrib, ← Finset.smul_sum, smul_smul]
    have hcoeff : ((η_g : ℝ) * (η : ℝ)) * (n : ℝ)⁻¹ =
        (η : ℝ) * (η_g : ℝ) * (τ : ℝ) * ((n : ℝ) * (τ : ℝ))⁻¹ := by
      field_simp [hn_pos.ne', hτ_pos.ne']
    have hsum_eq : ∑ t ∈ Finset.range τ, ∑ i : Fin n,
        G ω r t i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) =
        ∑ t ∈ Finset.range τ,
          (∑ i : Fin n, grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) +
           ∑ i : Fin n, (G ω r t i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
             grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      abel
    rw [hcoeff, hsum_eq, smul_smul]
  have hpt : ∀ ω : Ω,
      ‖u (r + 1) ω - xStar‖ ^ 2 -
        2 * te * (L / 2 - (4 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 ≤
      (1 - μ * te / 2) * ‖u r ω - xStar‖ ^ 2 +
      4 * te ^ 2 * ‖sAvg ω‖ ^ 2 +
      (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) *
        ((n : ℝ) * (τ : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 -
      2 * te * ⟪sAvg ω, u r ω - xStar⟫_ℝ := by
    intro ω
    have hu_succ : u (r + 1) ω =
        VariationalAnalysis.proximalOp g (tEtaNNReal η η_g τ) (u r ω - te • d ω) := by
      change preProxGlobal g η η_g τ (x₀ ω) (G ω) (r + 1) = _
      rw [preProxGlobal_def, hxBar_succ_eq ω]
    have h3pt := proximalOp_three_point_le hψ hconv hlsc (tEtaNNReal_pos hη hηg τ)
      (u r ω) (d ω) xStar hxStar_top
    dsimp only at h3pt
    rw [coe_tEtaNNReal, ← hu_succ] at h3pt
    have hsm := hf_sm.apply_le_add_inner_add_div_norm_sq (u r ω) (u (r + 1) ω)
    have hsc := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_sm.hasFDerivAt (u r ω)) xStar
    have hmin_real : TauCeti.compositeObj (avgObj f) g xStar ≤
        TauCeti.compositeObj (avgObj f) g (u (r + 1) ω) := by
      have hu_top : g (u (r + 1) ω) ≠ ⊤ := by
        rw [hu_succ]
        exact VariationalAnalysis.apply_proximalOp_ne_top hψ hconv hlsc
          (tEtaNNReal_pos hη hηg τ) _
      have he := hmin (u (r + 1) ω)
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hxStar_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hu_top,
        EReal.coe_le_coe_iff] at he
      exact he
    have hinner_split : ⟪avgGrad grad (u r ω), u (r + 1) ω - u r ω⟫_ℝ =
        ⟪avgGrad grad (u r ω), xStar - u r ω⟫_ℝ +
        ⟪d ω, u (r + 1) ω - xStar⟫_ℝ +
        ⟪avgGrad grad (u r ω) - d ω, u (r + 1) ω - xStar⟫_ℝ := by
      have h1 : u (r + 1) ω - u r ω = (xStar - u r ω) + (u (r + 1) ω - xStar) := by abel
      rw [h1, inner_add_right, inner_sub_left]
      ring
    have hcross_decomp : ⟪avgGrad grad (u r ω) - d ω, u (r + 1) ω - xStar⟫_ℝ =
        ⟪avgGrad grad (u r ω) - d ω, u (r + 1) ω - u r ω⟫_ℝ +
        ⟪avgGrad grad (u r ω) - gAvg ω, u r ω - xStar⟫_ℝ -
        ⟪sAvg ω, u r ω - xStar⟫_ℝ := by
      have h1 : u (r + 1) ω - xStar = (u (r + 1) ω - u r ω) + (u r ω - xStar) := by abel
      have h2 : avgGrad grad (u r ω) - d ω = (avgGrad grad (u r ω) - gAvg ω) - sAvg ω := by
        simp only [d]; abel
      rw [h1, inner_add_right, h2]
      simp only [inner_sub_left]
      ring
    have hy1 : ⟪avgGrad grad (u r ω) - d ω, u (r + 1) ω - u r ω⟫_ℝ ≤
        (4 * te)⁻¹ * ‖u (r + 1) ω - u r ω‖ ^ 2 +
        te * ‖avgGrad grad (u r ω) - d ω‖ ^ 2 := by
      rw [real_inner_comm]
      have h := inner_le_half_div_add_half_mul (u (r + 1) ω - u r ω) (avgGrad grad (u r ω) - d ω)
        (by positivity : 0 < 2 * te)
      have h4te : (2 * (2 * te))⁻¹ = (4 * te)⁻¹ := by ring
      have h2te : 2 * te / 2 = te := by ring
      rwa [h4te, h2te] at h
    have hdiff_d : ‖avgGrad grad (u r ω) - d ω‖ ^ 2 ≤
        2 * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2 + 2 * ‖sAvg ω‖ ^ 2 := by
      have h2 : avgGrad grad (u r ω) - d ω = (avgGrad grad (u r ω) - gAvg ω) - sAvg ω := by
        simp only [d]; abel
      rw [h2]
      exact norm_sub_sq_le_two_mul _ _
    have hy2 : ⟪avgGrad grad (u r ω) - gAvg ω, u r ω - xStar⟫_ℝ ≤
        μ⁻¹ * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2 +
        (μ / 4) * ‖u r ω - xStar‖ ^ 2 := by
      have h := inner_le_half_div_add_half_mul (avgGrad grad (u r ω) - gAvg ω) (u r ω - xStar)
        (by positivity : 0 < μ / 2)
      have h2m : (2 * (μ / 2))⁻¹ = μ⁻¹ := by ring
      have hm4 : μ / 2 / 2 = μ / 4 := by ring
      rwa [h2m, hm4] at h
    have hg_diff_bound : ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2 ≤
        L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
      have havg_eq : avgGrad grad (u r ω) - gAvg ω =
          ((n : ℝ) * (τ : ℝ))⁻¹ •
            ∑ t ∈ Finset.range τ, ∑ i : Fin n, (grad i (u r ω) - grad i (z t i ω)) := by
        simp only [avgGrad_def, avgVec_def, gAvg]
        have hsum_const : ∑ _ ∈ Finset.range τ, ∑ i : Fin n, grad i (u r ω) =
            (τ : ℝ) • ∑ i : Fin n, grad i (u r ω) := by
          rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
        have hfirst : ((n : ℝ) * (τ : ℝ))⁻¹ • ∑ _ ∈ Finset.range τ, ∑ i : Fin n, grad i (u r ω) =
            (n : ℝ)⁻¹ • ∑ i : Fin n, grad i (u r ω) := by
          rw [hsum_const, smul_smul]
          congr 1
          field_simp [hn_pos.ne', hτ_pos.ne']
        rw [← hfirst, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
      rw [havg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnt_pos.le), mul_pow]
      have hcs1 := norm_finset_sum_sq_le_card_mul (Finset.range τ)
        (fun t ↦ ∑ i : Fin n, (grad i (u r ω) - grad i (z t i ω)))
      rw [Finset.card_range] at hcs1
      have hcs2 : ∑ t ∈ Finset.range τ, ‖∑ i : Fin n, (grad i (u r ω) - grad i (z t i ω))‖ ^ 2 ≤
          (n : ℝ) * ∑ t ∈ Finset.range τ, ∑ i : Fin n,
            ‖grad i (u r ω) - grad i (z t i ω)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have h := norm_finset_sum_sq_le_card_mul Finset.univ
          (fun i ↦ grad i (u r ω) - grad i (z t i ω))
        rwa [Finset.card_univ, Fintype.card_fin] at h
      have hlip_sum : ∑ t ∈ Finset.range τ, ∑ i : Fin n,
            ‖grad i (u r ω) - grad i (z t i ω)‖ ^ 2 ≤
          L ^ 2 * ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hlip := (hf.2.2 i).2.lipschitz (u r ω) (z t i ω)
        rw [norm_sub_rev (u r ω) (z t i ω)] at hlip
        nlinarith [norm_nonneg (grad i (u r ω) - grad i (z t i ω)),
          norm_nonneg (z t i ω - u r ω)]
      calc (((n : ℝ) * (τ : ℝ))⁻¹) ^ 2 *
            ‖∑ t ∈ Finset.range τ, ∑ i : Fin n, (grad i (u r ω) - grad i (z t i ω))‖ ^ 2
          ≤ (((n : ℝ) * (τ : ℝ))⁻¹) ^ 2 *
              ((τ : ℝ) * ((n : ℝ) * (L ^ 2 * ∑ i : Fin n, ∑ t ∈ Finset.range τ,
                ‖z t i ω - u r ω‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact hcs1.trans ((mul_le_mul_of_nonneg_left hcs2 hτ_pos.le).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip_sum hn_pos.le) hτ_pos.le))
        _ = L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
            field_simp [hn_pos.ne', hτ_pos.ne']
    have hcomp_ineq :
        (2 * te)⁻¹ * ‖u (r + 1) ω - xStar‖ ^ 2 ≤
          ((2 * te)⁻¹ - μ / 4) * ‖u r ω - xStar‖ ^ 2 +
          (L / 2 - (4 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
          (2 * te * L ^ 2 + L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 +
          2 * te * ‖sAvg ω‖ ^ 2 -
          ⟪sAvg ω, u r ω - xStar⟫_ℝ := by
      simp only [TauCeti.compositeObj_def] at hmin_real
      have hsc' : avgObj f (u r ω) + ⟪avgGrad grad (u r ω), xStar - u r ω⟫_ℝ +
          μ / 2 * ‖u r ω - xStar‖ ^ 2 ≤ avgObj f xStar := by
        rwa [norm_sub_rev xStar (u r ω)] at hsc
      have h3pt' : ⟪d ω, u (r + 1) ω - xStar⟫_ℝ ≤
          -(2 * te)⁻¹ * ‖u (r + 1) ω - u r ω‖ ^ 2 +
          (2 * te)⁻¹ * ‖u r ω - xStar‖ ^ 2 -
          (2 * te)⁻¹ * ‖u (r + 1) ω - xStar‖ ^ 2 +
          (g xStar).toReal - (g (u (r + 1) ω)).toReal := h3pt
      have hcomb : 0 ≤
          ((2 * te)⁻¹ - μ / 2) * ‖u r ω - xStar‖ ^ 2 -
          (2 * te)⁻¹ * ‖u (r + 1) ω - xStar‖ ^ 2 +
          (L / 2 - (2 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
          ⟪avgGrad grad (u r ω) - d ω, u (r + 1) ω - xStar⟫_ℝ := by
        linarith
      have hte_diff : te * ‖avgGrad grad (u r ω) - d ω‖ ^ 2 ≤
          2 * (te * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2) + 2 * te * ‖sAvg ω‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hdiff_d hte_pos.le
        have hr : te * (2 * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2 + 2 * ‖sAvg ω‖ ^ 2) =
            2 * (te * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2) + 2 * te * ‖sAvg ω‖ ^ 2 := by ring
        rwa [hr] at hm
      have hterm1 : te * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2 ≤
          te * L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
        calc te * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2
            ≤ te * (L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hg_diff_bound hte_pos.le
          _ = te * L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by ring
      have hterm2 : μ⁻¹ * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2 ≤
          (L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
        calc μ⁻¹ * ‖avgGrad grad (u r ω) - gAvg ω‖ ^ 2
            ≤ μ⁻¹ * (L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hg_diff_bound (inv_nonneg.2 hμ_pos.le)
          _ = (L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by
              field_simp [hμ_pos.ne']
      have hdist : (2 * te * L ^ 2 + L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 =
          2 * (te * L ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) +
          (L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 := by ring
      have hmu_ring : ((2 * te)⁻¹ - μ / 2) * ‖u r ω - xStar‖ ^ 2 +
          μ / 4 * ‖u r ω - xStar‖ ^ 2 =
          ((2 * te)⁻¹ - μ / 4) * ‖u r ω - xStar‖ ^ 2 := by ring
      have hL_ring : (L / 2 - (2 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
          (4 * te)⁻¹ * ‖u (r + 1) ω - u r ω‖ ^ 2 =
          (L / 2 - (4 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 := by ring
      have h2te_eq : -(2 * te)⁻¹ + (4 * te)⁻¹ = -(4 * te)⁻¹ := by
        field_simp [hte_ne]; ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hcomp_ineq (by positivity : 0 ≤ 2 * te)
    have hlhs_eq : 2 * te * ((2 * te)⁻¹ * ‖u (r + 1) ω - xStar‖ ^ 2) =
        ‖u (r + 1) ω - xStar‖ ^ 2 := by field_simp [hte_ne]
    have hrhs_eq : 2 * te *
        (((2 * te)⁻¹ - μ / 4) * ‖u r ω - xStar‖ ^ 2 +
        (L / 2 - (4 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
        (2 * te * L ^ 2 + L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 +
        2 * te * ‖sAvg ω‖ ^ 2 -
        ⟪sAvg ω, u r ω - xStar⟫_ℝ) =
        (1 - μ * te / 2) * ‖u r ω - xStar‖ ^ 2 +
        2 * te * (L / 2 - (4 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2 +
        (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) *
          ((n : ℝ) * (τ : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 +
        4 * te ^ 2 * ‖sAvg ω‖ ^ 2 -
        2 * te * ⟪sAvg ω, u r ω - xStar⟫_ℝ := by
      field_simp [hte_ne, hμ_pos.ne']
      ring
    rw [hlhs_eq, hrhs_eq] at hmul2
    linarith
  have hu1_memLp : MemLp (fun ω ↦ u (r + 1) ω - xStar) 2 P :=
    (hmem (r + 1)).2.2.1.sub (memLp_const xStar)
  have hu0_memLp : MemLp (fun ω ↦ u r ω - xStar) 2 P :=
    (hmem r).2.2.1.sub (memLp_const xStar)
  have hudiff_memLp : MemLp (fun ω ↦ u (r + 1) ω - u r ω) 2 P :=
    (hmem (r + 1)).2.2.1.sub (hmem r).2.2.1
  have hzdiff_memLp : ∀ t (i : Fin n), MemLp (fun ω ↦ z t i ω - u r ω) 2 P := fun t i ↦
    ((hmem r).2.2.2.2.1 t i).sub (hmem r).2.2.1
  have hsAvg_memLp : MemLp sAvg 2 P := by
    refine (memLp2_finset_sum (Finset.range τ) _ fun t _ ↦
      memLp2_finset_sum Finset.univ _ fun i _ ↦ ?_).const_smul (((n : ℝ) * (τ : ℝ))⁻¹)
    refine (hsg.2.2.2.2.2.1 r t i).sub ?_
    have hlip := (hf.2.2 i).2.lipschitz
    have hz2 := (hmem r).2.2.2.2.1 t i
    have hmeas := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i
    refine MemLp.mono' ((hz2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
      (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
        (hmeas.mono (hsg.le_ambient r t))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hd := hlip (z t i ω) 0
    rw [sub_zero] at hd
    have htri : ‖grad i (z t i ω)‖ ≤ ‖grad i (z t i ω) - grad i 0‖ + ‖grad i 0‖ := by
      rw [add_comm]; exact norm_le_insert' _ _
    exact htri.trans (add_le_add_left hd _)
  have hcross_zero : ∫ ω, ⟪sAvg ω, u r ω - xStar⟫_ℝ ∂P = 0 := by
    have hcomm : (fun ω ↦ ⟪sAvg ω, u r ω - xStar⟫_ℝ) = fun ω ↦ ⟪u r ω - xStar, sAvg ω⟫_ℝ :=
      funext fun ω ↦ real_inner_comm _ _
    rw [hcomm]
    have hu_meas : StronglyMeasurable[ℱ r 0] (fun ω ↦ u r ω - xStar) :=
      ((stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.1).sub
        stronglyMeasurable_const
    have hsAvg_ce : P[sAvg | ℱ r 0] =ᵐ[P] 0 := by
      have hsmul_ce := MeasureTheory.condExp_smul (μ := P) (((n : ℝ) * (τ : ℝ))⁻¹)
        (fun ω ↦ ∑ t ∈ Finset.range τ, ∑ i : Fin n,
          (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω))) (ℱ r 0)
      have hsum_t_ce := MeasureTheory.condExp_finsetSum (μ := P) (s := Finset.range τ)
        (f := fun t ω ↦ ∑ i : Fin n, (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)))
        (fun t _ ↦ (memLp2_finset_sum Finset.univ
          (fun i ω ↦ stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)) fun i _ ↦ by
          refine (hsg.2.2.2.2.2.1 r t i).sub ?_
          have hlip := (hf.2.2 i).2.lipschitz
          have hz2 := (hmem r).2.2.2.2.1 t i
          have hmeas := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i
          refine MemLp.mono' ((hz2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
            (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
              (hmeas.mono (hsg.le_ambient r t))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          have hd := hlip (z t i ω) 0
          rw [sub_zero] at hd
          have htri : ‖grad i (z t i ω)‖ ≤ ‖grad i (z t i ω) - grad i 0‖ + ‖grad i 0‖ := by
            rw [add_comm]; exact norm_le_insert' _ _
          exact htri.trans (add_le_add_left hd _)).integrable one_le_two) (ℱ r 0)
      have hterm0 : ∀ t : ℕ,
          P[fun ω ↦ ∑ i : Fin n,
            (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)) | ℱ r 0] =ᵐ[P] 0 := by
        intro t
        have htower := MeasureTheory.condExp_condExp_of_le (μ := P)
          (hsg.step_mono r (Nat.zero_le t)) (hsg.le_ambient r t)
          (f := fun ω ↦ ∑ i : Fin n, (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)))
        have hsum_i_ce := MeasureTheory.condExp_finsetSum (μ := P) (s := Finset.univ)
          (f := fun i ω ↦ stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω))
          (fun i _ ↦ by
            have hlip := (hf.2.2 i).2.lipschitz
            have hz2 := (hmem r).2.2.2.2.1 t i
            have hmeas := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i
            have hg2 : MemLp (fun ω ↦ grad i (z t i ω)) 2 P :=
              MemLp.mono' ((hz2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
                (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
                  (hmeas.mono (hsg.le_ambient r t))).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun ω ↦ by
                  have hd := hlip (z t i ω) 0
                  rw [sub_zero] at hd
                  have htri : ‖grad i (z t i ω)‖ ≤ ‖grad i (z t i ω) - grad i 0‖ + ‖grad i 0‖ := by
                    rw [add_comm]; exact norm_le_insert' _ _
                  exact htri.trans (add_le_add_left hd _))
            exact ((hsg.2.2.2.2.2.1 r t i).sub hg2).integrable one_le_two) (ℱ r t)
        have hinner0 : P[fun ω ↦ ∑ i : Fin n,
            (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)) | ℱ r t] =ᵐ[P] 0 := by
          have hPi : (fun ω ↦ ∑ i : Fin n,
              (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω))) =
              ∑ i ∈ Finset.univ, fun ω ↦ stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω) := by
            ext ω; simp
          filter_upwards [hsum_i_ce,
            (Finset.eventually_all Finset.univ).2 fun i _ ↦
              condExp_stochNoise_eq_zero hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r t i] with ω h1 h2
          simp only [Pi.zero_apply]
          rw [hPi, h1, Finset.sum_apply]
          exact Finset.sum_eq_zero fun i _ ↦ h2 i (Finset.mem_univ i)
        have hcongr := MeasureTheory.condExp_congr_ae hinner0 (m := ℱ r 0)
        rw [MeasureTheory.condExp_zero] at hcongr
        exact htower.symm.trans hcongr
      have hPi_t : (fun ω ↦ ∑ t ∈ Finset.range τ, ∑ i : Fin n,
          (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω))) =
          ∑ t ∈ Finset.range τ, fun ω ↦ ∑ i : Fin n,
            (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)) := by
        ext ω; simp
      filter_upwards [hsmul_ce, hsum_t_ce,
        (Finset.eventually_all (Finset.range τ)).2 fun t _ ↦ hterm0 t] with ω h1 h2 h3
      have hsAvg_eq : sAvg = (((n : ℝ) * (τ : ℝ))⁻¹ • fun ω ↦
          ∑ t ∈ Finset.range τ, ∑ i : Fin n,
            (stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω))) := rfl
      simp only [Pi.zero_apply]
      rw [hsAvg_eq, h1, Pi.smul_apply, hPi_t, h2, Finset.sum_apply,
        Finset.sum_eq_zero fun t ht ↦ h3 t ht, smul_zero]
    exact integral_inner_eq_zero_of_condExp_eq_zero (hsg.le_ambient r 0)
      hu_meas hu0_memLp hsAvg_memLp hsAvg_ce
  have hint_l : Integrable (fun ω ↦
      ‖u (r + 1) ω - xStar‖ ^ 2 -
        2 * te * (L / 2 - (4 * te)⁻¹) * ‖u (r + 1) ω - u r ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp2 hu1_memLp).sub
      ((integrable_norm_sq_of_memLp2 hudiff_memLp).const_mul _)
  have hsum_int : Integrable (fun ω ↦
      ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) P :=
    integrable_finset_sum_real Finset.univ _ fun i _ ↦
      integrable_finset_sum_real (Finset.range τ) _ fun t _ ↦
        integrable_norm_sq_of_memLp2 (hzdiff_memLp t i)
  have hr1 : Integrable (fun ω ↦
      (1 - μ * te / 2) * ‖u r ω - xStar‖ ^ 2 + 4 * te ^ 2 * ‖sAvg ω‖ ^ 2) P :=
    ((integrable_norm_sq_of_memLp2 hu0_memLp).const_mul _).add
      ((integrable_norm_sq_of_memLp2 hsAvg_memLp).const_mul _)
  have hr2 : Integrable (fun ω ↦
      (1 - μ * te / 2) * ‖u r ω - xStar‖ ^ 2 + 4 * te ^ 2 * ‖sAvg ω‖ ^ 2 +
      (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) * ((n : ℝ) * (τ : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2) P :=
    hr1.add (hsum_int.const_mul _)
  have hint_r : Integrable (fun ω ↦
      (1 - μ * te / 2) * ‖u r ω - xStar‖ ^ 2 +
      4 * te ^ 2 * ‖sAvg ω‖ ^ 2 +
      (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) *
        ((n : ℝ) * (τ : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 -
      2 * te * ⟪sAvg ω, u r ω - xStar⟫_ℝ) P :=
    hr2.sub ((integrable_inner_of_memLp2 hsAvg_memLp hu0_memLp).const_mul _)
  have hmono := integral_mono hint_l hint_r hpt
  rw [integral_sub (integrable_norm_sq_of_memLp2 hu1_memLp)
      ((integrable_norm_sq_of_memLp2 hudiff_memLp).const_mul _),
    integral_const_mul,
    integral_sub hr2 ((integrable_inner_of_memLp2 hsAvg_memLp hu0_memLp).const_mul _),
    integral_add hr1 (hsum_int.const_mul _),
    integral_add
      ((integrable_norm_sq_of_memLp2 hu0_memLp).const_mul _)
      ((integrable_norm_sq_of_memLp2 hsAvg_memLp).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hcross_zero, mul_zero, sub_zero,
    integral_finset_sum_real Finset.univ _ fun i _ ↦
      integrable_finset_sum_real (Finset.range τ) _ fun t _ ↦
        integrable_norm_sq_of_memLp2 (hzdiff_memLp t i)] at hmono
  have hsum_swap : ∑ i : Fin n, ∫ ω, ∑ t ∈ Finset.range τ, ‖z t i ω - u r ω‖ ^ 2 ∂P =
      ∑ i : Fin n, ∑ t ∈ Finset.range τ, ∫ ω, ‖z t i ω - u r ω‖ ^ 2 ∂P :=
    Finset.sum_congr rfl fun i _ ↦
      integral_finset_sum_real (Finset.range τ) _ fun t _ ↦
        integrable_norm_sq_of_memLp2 (hzdiff_memLp t i)
  rw [hsum_swap] at hmono
  have hvar : ∫ ω, ‖sAvg ω‖ ^ 2 ∂P ≤ ((n : ℝ) * (τ : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) := by
    have h := integral_norm_avg_noise_sq_le hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r
    rwa [mul_comm (τ : ℝ) (n : ℝ)] at h
  have hvar_mul : 4 * te ^ 2 * ∫ ω, ‖sAvg ω‖ ^ 2 ∂P ≤
      4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) := by
    calc 4 * te ^ 2 * ∫ ω, ‖sAvg ω‖ ^ 2 ∂P
        ≤ 4 * te ^ 2 * (((n : ℝ) * (τ : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) := by ring
  dsimp only [u, z] at hmono hvar_mul
  linarith

end ConvergenceLemmas

end Papers.arxiv_2309_01795

end
