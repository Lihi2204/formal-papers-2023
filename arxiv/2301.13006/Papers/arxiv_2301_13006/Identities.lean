module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2301_13006.Algorithm

/-!
# Generalized KL Divergence, One-Step Identities, and Prediction-Error Formulas

Formalization under standard Lean axioms of the weighted Kullback–Leibler divergence (built on
`InformationTheory.discreteKLDiv`), truncation and initialization bounds, saddle-point
log-optimality identities, extragradient orthogonality identity, and one-step divergence recursion
of Li, Chen, Huang, Chi, Poor, and Chen, *Fast Computation of Optimal Transport via
Entropy-Regularized Extragradient Methods* (`arXiv:2301.13006`):

1. **Finite KL utilities over `InformationTheory.discreteKLDiv`**: uniform-reference entropy bound
   (`discreteKLDiv_le_log_card_of_uniform`), multiplicative ratio shift
   (`discreteKLDiv_add_log_le_of_div_le`), and four-point algebraic mirror-descent step identity
   (`discreteKLDiv_step_decomp`).
2. **Weighted generalized KL divergence `genKL`**: `genKL`, nonnegativity (`genKL_nonneg`),
   truncation perturbation bounds (`genKL_trunc_le` and `genKL_trunc_le_otParam`), initialization
   bounds (`genKL_init_le` and `genKL_init_le_otParam`), and weighted four-point decomposition
   (`genKL_step_decomp`).
3. **Saddle-point log identities and orthogonality identity**: softmax zero-sum inner product
   `sum_mul_log_softmax`, saddle-point dual/primal log relations (`sum_mul_log_saddle_mu`,
   `sum_mul_log_saddle_p`), and `mirrorDescent_orthogonality_identity`.
4. **Prediction error and one-step KL recursion**: `predictionError`, exact extragradient
   prediction-error decomposition `predictionError_eq`, and exact one-step KL recursion
   `genKL_succ_eq`.
5. **Binary `Fin 2` witnesses**: active `Fin 2` witness with boundary marginal `r 1 = 0` and
   sharpness of absolute continuity in `InformationTheory.discreteKLDiv_nonneg`.

## Main declarations

* `Papers.arxiv_2301_13006.discreteKLDiv_le_log_card_of_uniform`,
  `Papers.arxiv_2301_13006.discreteKLDiv_add_log_le_of_div_le`,
  `Papers.arxiv_2301_13006.discreteKLDiv_step_decomp`
* `Papers.arxiv_2301_13006.genKL`, `Papers.arxiv_2301_13006.genKL_nonneg`,
  `Papers.arxiv_2301_13006.genKL_trunc_le`,
  `Papers.arxiv_2301_13006.genKL_trunc_le_otParam`,
  `Papers.arxiv_2301_13006.genKL_init_le`,
  `Papers.arxiv_2301_13006.genKL_init_le_otParam`,
  `Papers.arxiv_2301_13006.genKL_step_decomp`
* `Papers.arxiv_2301_13006.sum_mul_log_softmax`,
  `Papers.arxiv_2301_13006.sum_mul_log_saddle_mu`,
  `Papers.arxiv_2301_13006.sum_mul_log_saddle_p`,
  `Papers.arxiv_2301_13006.mirrorDescent_orthogonality_identity`
* `Papers.arxiv_2301_13006.predictionError`,
  `Papers.arxiv_2301_13006.predictionError_eq`,
  `Papers.arxiv_2301_13006.genKL_succ_eq`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `analysis.tex` (, lines 93–96): `genKL`, `genKL_nonneg` (over
  `InformationTheory.discreteKLDiv`).
* `analysis.tex` (, lines 110–143):
  `discreteKLDiv_add_log_le_of_div_le`, `genKL_trunc_le`, `genKL_trunc_le_otParam`.
* `analysis.tex` (lines 189–203): `discreteKLDiv_le_log_card_of_uniform`, `genKL_init_le`,
  `genKL_init_le_otParam`.
* `analysis.tex` (, , lines 322–352):
  `discreteKLDiv_step_decomp`, `genKL_step_decomp`, `genKL_succ_eq`.
* `proofs.tex` (, ,
  , lines 12–133): `sum_mul_log_softmax`, `sum_mul_log_saddle_mu`,
  `sum_mul_log_saddle_p`, `mirrorDescent_orthogonality_identity`, `predictionError`,
  `predictionError_eq`.

## Formalization Notes

* `analysis.tex`, lines 135–143: claims `K_trunc ≤ 1` in
  `((1 + C₃) / (15 * C₂ * √B)) * log(1 + 2 e^{-B}) ≤ e^{-B}` for "$C_2 \sqrt{C_1}$ sufficiently
  large", whereas the coefficient of `e^{-B}` from `log(1 + x) ≤ x` is `2(1 + C₃) / (15 C₂ √B)`,
  which exceeds `1` for the paper's explicit parameter tuple `(C₁ = 124, C₂ = 0.024, C₃ = 1)` used
  with `analysis_part2.tex:192` at small `n / ε` (e.g. `n = 2, ε = 0.99`). `genKL_trunc_le_otParam`
  proves the exact sharp bound `(2 * (1 + C₃) / (15 * C₂ * √B)) * exp (-B)` without assuming
  `K_trunc ≤ 1`.
-/

@[expose] public section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2301_13006

/-! ### 1. Finite KL identities over `discreteKLDiv` -/

section FinKL

variable {α : Type*} [Fintype α]

/-- Uniform-reference KL bound: for any probability distribution `p`,
`discreteKLDiv p (fun _ ↦ (Fintype.card α : ℝ)⁻¹) ≤ Real.log (Fintype.card α)`.
-/
theorem discreteKLDiv_le_log_card_of_uniform {p : α → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    discreteKLDiv p (fun _ ↦ (Fintype.card α : ℝ)⁻¹) ≤
      Real.log (Fintype.card α) := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by
    have _ : Nonempty α := hp.nonempty
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ a : α, p a * Real.log (p a / (Fintype.card α : ℝ)⁻¹) =
      p a * Real.log (p a) + p a * Real.log (Fintype.card α) := fun a ↦ by
    by_cases hpa : p a = 0
    · simp [hpa]
    · rw [div_inv_eq_mul, Real.log_mul hpa hne, mul_add]
  have heq : discreteKLDiv p (fun _ ↦ (Fintype.card α : ℝ)⁻¹) =
      -finiteShannonEntropy p + Real.log (Fintype.card α) := by
    rw [discreteKLDiv_eq_sum, finiteShannonEntropy_def]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    ring
  linarith [finiteShannonEntropy_nonneg hp]

/-- Multiplicative ratio shift bound: if `p` is a probability
distribution, `q₁, q₂` are strictly positive, and `∀ a, q₁ a / q₂ a ≤ M`, then
`discreteKLDiv p q₂ ≤ discreteKLDiv p q₁ + Real.log M`. -/
theorem discreteKLDiv_add_log_le_of_div_le {p q₁ q₂ : α → ℝ} {M : ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq₁ : ∀ a, 0 < q₁ a) (hq₂ : ∀ a, 0 < q₂ a)
    (hdiv : ∀ a, q₁ a / q₂ a ≤ M) :
    discreteKLDiv p q₂ ≤ discreteKLDiv p q₁ + Real.log M := by
  have hterm : ∀ a : α, p a * Real.log (p a / q₂ a) ≤
      p a * Real.log (p a / q₁ a) + p a * Real.log M := fun a ↦ by
    by_cases hpa : p a = 0
    · simp [hpa]
    · have hp_pos : 0 < p a := lt_of_le_of_ne (hp.nonneg a) (Ne.symm hpa)
      have hsplit : p a / q₂ a = (p a / q₁ a) * (q₁ a / q₂ a) := by
        field_simp [(hq₁ a).ne', (hq₂ a).ne']
      rw [hsplit, Real.log_mul (div_pos hp_pos (hq₁ a)).ne' (div_pos (hq₁ a) (hq₂ a)).ne']
      have hlog : Real.log (q₁ a / q₂ a) ≤ Real.log M :=
        Real.log_le_log (div_pos (hq₁ a) (hq₂ a)) (hdiv a)
      nlinarith [hp.nonneg a]
  calc discreteKLDiv p q₂
      = ∑ a, p a * Real.log (p a / q₂ a) := discreteKLDiv_eq_sum p q₂
    _ ≤ ∑ a, (p a * Real.log (p a / q₁ a) + p a * Real.log M) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = discreteKLDiv p q₁ + Real.log M := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul,
          discreteKLDiv_eq_sum]

/-- Four-point algebraic step identity for `discreteKLDiv` on strictly positive vectors. -/
theorem discreteKLDiv_step_decomp (η : ℝ) {xStar xMid xNext xPrev : α → ℝ}
    (hxStar : ∀ a, 0 < xStar a) (hxMid : ∀ a, 0 < xMid a)
    (hxNext : ∀ a, 0 < xNext a) (hxPrev : ∀ a, 0 < xPrev a) :
    (1 - η) * discreteKLDiv xStar xPrev -
      (1 - η) * discreteKLDiv xMid xPrev -
      η * discreteKLDiv xMid xStar -
      discreteKLDiv xNext xMid +
      (∑ a, (xMid a - xNext a) * (Real.log (xMid a) - Real.log (xNext a))) +
      (∑ a, (xMid a - xStar a) *
        (Real.log (xNext a) - (1 - η) * Real.log (xPrev a) - η * Real.log (xStar a))) =
      discreteKLDiv xStar xNext := by
  simp only [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.log_div (hxStar a).ne' (hxPrev a).ne', Real.log_div (hxMid a).ne' (hxPrev a).ne',
    Real.log_div (hxMid a).ne' (hxStar a).ne', Real.log_div (hxNext a).ne' (hxMid a).ne',
    Real.log_div (hxStar a).ne' (hxNext a).ne']
  ring

end FinKL

/-! ### 2. Weighted generalized KL divergence `genKL` -/

section GenKL

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted generalized KL divergence
`genKL invEtaP ημ p₁ μ₁ p₂ μ₂ = ∑ i, invEtaP i * discreteKLDiv (p₁ i) (p₂ i) +
∑ j, (ημ j)⁻¹ * discreteKLDiv (μ₁ j) (μ₂ j)`. -/
noncomputable def genKL (invEtaP : ι → ℝ) (ημ : κ → ℝ)
    (p₁ : ι → κ → ℝ) (μ₁ : κ → Bool → ℝ)
    (p₂ : ι → κ → ℝ) (μ₂ : κ → Bool → ℝ) : ℝ :=
  (∑ i, invEtaP i * discreteKLDiv (p₁ i) (p₂ i)) + ∑ j, (ημ j)⁻¹ * discreteKLDiv (μ₁ j) (μ₂ j)

/-- Definitional equality for `genKL`. -/
theorem genKL_def (invEtaP : ι → ℝ) (ημ : κ → ℝ) :
    genKL invEtaP ημ = fun p₁ μ₁ p₂ μ₂ ↦
      (∑ i, invEtaP i * discreteKLDiv (p₁ i) (p₂ i)) +
        ∑ j, (ημ j)⁻¹ * discreteKLDiv (μ₁ j) (μ₂ j) := rfl

/-- Pointwise evaluation formula for `genKL`. -/
@[grind =]
theorem genKL_apply (invEtaP : ι → ℝ) (ημ : κ → ℝ)
    (p₁ : ι → κ → ℝ) (μ₁ : κ → Bool → ℝ) (p₂ : ι → κ → ℝ) (μ₂ : κ → Bool → ℝ) :
    genKL invEtaP ημ p₁ μ₁ p₂ μ₂ =
      (∑ i, invEtaP i * discreteKLDiv (p₁ i) (p₂ i)) +
        ∑ j, (ημ j)⁻¹ * discreteKLDiv (μ₁ j) (μ₂ j) := rfl

/-- Self-divergence `genKL invEtaP ημ p μ p μ = 0`. -/
@[simp, grind =]
theorem genKL_self (invEtaP : ι → ℝ) (ημ : κ → ℝ) (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    genKL invEtaP ημ p μ p μ = 0 := by
  simp [genKL_apply]

/-- Nonnegativity of `genKL` for nonnegative weights and absolutely continuous probability
distributions. -/
theorem genKL_nonneg {invEtaP : ι → ℝ} {ημ : κ → ℝ}
    (hinvEtaP : ∀ i, 0 ≤ invEtaP i) (hημ : ∀ j, 0 ≤ ημ j)
    {p₁ p₂ : ι → κ → ℝ} {μ₁ μ₂ : κ → Bool → ℝ}
    (hp₁ : ∀ i, ProbabilityTheory.IsProbDist (p₁ i))
    (hp₂ : ∀ i, ProbabilityTheory.IsProbDist (p₂ i))
    (hμ₁ : ∀ j, ProbabilityTheory.IsProbDist (μ₁ j))
    (hμ₂ : ∀ j, ProbabilityTheory.IsProbDist (μ₂ j))
    (habsP : ∀ i j, p₂ i j = 0 → p₁ i j = 0)
    (habsMu : ∀ j b, μ₂ j b = 0 → μ₁ j b = 0) :
    0 ≤ genKL invEtaP ημ p₁ μ₁ p₂ μ₂ := by
  rw [genKL_apply]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
  · exact mul_nonneg (hinvEtaP i) (discreteKLDiv_nonneg (hp₁ i).nonneg (hp₂ i).nonneg
      (hp₁ i).sum_eq_one (hp₂ i).sum_eq_one (habsP i))
  · exact mul_nonneg (inv_nonneg.mpr (hημ j)) (discreteKLDiv_nonneg (hμ₁ j).nonneg (hμ₂ j).nonneg
      (hμ₁ j).sum_eq_one (hμ₂ j).sum_eq_one (habsMu j))

/-- General truncation perturbation bound for `genKL`:
replacing `μ j` by `adjustVec B (μ j)` increases `genKL` by at most
`Real.log (1 + 2 * Real.exp (-B)) * ∑ j, (ημ j)⁻¹`. -/
theorem genKL_trunc_le (invEtaP : ι → ℝ) {ημ : κ → ℝ} (B : ℝ)
    (hημ : ∀ j, 0 < ημ j) (pStar : ι → κ → ℝ) {μStar : κ → Bool → ℝ}
    (p : ι → κ → ℝ) {μ : κ → Bool → ℝ}
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hμ_pos : ∀ j b, 0 < μ j b) (hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j)) :
    genKL invEtaP ημ pStar μStar p (fun j ↦ adjustVec B (μ j)) ≤
      genKL invEtaP ημ pStar μStar p μ + Real.log (1 + 2 * Real.exp (-B)) * ∑ j, (ημ j)⁻¹ := by
  rw [genKL_apply, genKL_apply]
  have hterm : ∀ j : κ, (ημ j)⁻¹ * discreteKLDiv (μStar j) (adjustVec B (μ j)) ≤
      (ημ j)⁻¹ * discreteKLDiv (μStar j) (μ j) + (ημ j)⁻¹ * Real.log (1 + 2 * Real.exp (-B)) :=
    fun j ↦ by
      have hadj_pos : ∀ b : Bool, 0 < adjustVec B (μ j) b :=
        adjustVec_pos B ⟨true, hμ_pos j true⟩
      have hdiv : ∀ b : Bool, μ j b / adjustVec B (μ j) b ≤ 1 + 2 * Real.exp (-B) := fun b ↦ by
        simpa only [Fintype.card_bool, Nat.cast_ofNat] using div_adjustVec_le B (hμ j) b
      have hfin := discreteKLDiv_add_log_le_of_div_le (hμStar j) (hμ_pos j) hadj_pos hdiv
      have hmul := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr (hημ j).le)
      linarith
  have hsum : ∑ j : κ, (ημ j)⁻¹ * discreteKLDiv (μStar j) (adjustVec B (μ j)) ≤
      (∑ j : κ, (ημ j)⁻¹ * discreteKLDiv (μStar j) (μ j)) +
        Real.log (1 + 2 * Real.exp (-B)) * ∑ j : κ, (ημ j)⁻¹ := by
    calc ∑ j : κ, (ημ j)⁻¹ * discreteKLDiv (μStar j) (adjustVec B (μ j))
        ≤ ∑ j : κ, ((ημ j)⁻¹ * discreteKLDiv (μStar j) (μ j) +
            (ημ j)⁻¹ * Real.log (1 + 2 * Real.exp (-B))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : κ, (ημ j)⁻¹ * discreteKLDiv (μStar j) (μ j)) +
            Real.log (1 + 2 * Real.exp (-B)) * ∑ j : κ, (ημ j)⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (Real.log _)]
  linarith

private lemma sum_inv_otParamEtaMu_eq {C₁ C₂ C₃ : ℝ} {n : ℕ} {ε : ℝ} {c : κ → ℝ}
    (hκ : Fintype.card κ = n) (hn : (n : ℝ) ≠ 0) (hc_sum : ∑ j, c j = 1) :
    ∑ j : κ, (otParamEtaMu C₁ C₂ C₃ n ε c j)⁻¹ =
      (1 + C₃) / (15 * C₂ * Real.sqrt (otParamB C₁ n ε)) := by
  simp only [otParamEtaMu_apply, inv_div, ← Finset.sum_div, Finset.sum_add_distrib, hc_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hκ]
  rw [mul_div_cancel_left₀ C₃ hn]

/-- Specialized truncation perturbation bound for `otParam*` with the sharp factor
`2 * (1 + C₃) / (15 * C₂ * √B)` (no unstated
`K_trunc ≤ 1` restriction). -/
theorem genKL_trunc_le_otParam {C₁ C₂ C₃ : ℝ} {n : ℕ} {ε : ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hκ : Fintype.card κ = n) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hε : 0 < ε) (hnε : ε < n) (hc_nonneg : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1)
    (pStar : ι → κ → ℝ) {μStar : κ → Bool → ℝ} (p : ι → κ → ℝ) {μ : κ → Bool → ℝ}
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hμ_pos : ∀ j b, 0 < μ j b) (hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j)) :
    genKL (otParamInvEtaP C₁ C₂ n ε r) (otParamEtaMu C₁ C₂ C₃ n ε c)
        pStar μStar p (fun j ↦ adjustVec (otParamB C₁ n ε) (μ j)) ≤
      genKL (otParamInvEtaP C₁ C₂ n ε r) (otParamEtaMu C₁ C₂ C₃ n ε c) pStar μStar p μ +
        (2 * (1 + C₃) / (15 * C₂ * Real.sqrt (otParamB C₁ n ε))) *
          Real.exp (-otParamB C₁ n ε) := by
  set B : ℝ := otParamB C₁ n ε
  have hημ_pos : ∀ j, 0 < otParamEtaMu C₁ C₂ C₃ n ε c j := fun j ↦
    otParamEtaMu_pos hC₁ hC₂ hC₃ hε hnε (hc_nonneg j)
  have hgen := genKL_trunc_le (otParamInvEtaP C₁ C₂ n ε r) B hημ_pos pStar p hμStar hμ_pos hμ
  have hsum : ∑ j : κ, (otParamEtaMu C₁ C₂ C₃ n ε c j)⁻¹ =
      (1 + C₃) / (15 * C₂ * Real.sqrt B) :=
    sum_inv_otParamEtaMu_eq hκ (hε.trans hnε).ne' hc_sum
  have hsum_nn : 0 ≤ (1 + C₃) / (15 * C₂ * Real.sqrt B) :=
    hsum ▸ Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hημ_pos j).le
  have hlog_le : Real.log (1 + 2 * Real.exp (-B)) ≤ 2 * Real.exp (-B) := by
    have hpos : 0 < 1 + 2 * Real.exp (-B) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hprod : Real.log (1 + 2 * Real.exp (-B)) * ∑ j : κ, (otParamEtaMu C₁ C₂ C₃ n ε c j)⁻¹ ≤
      (2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) := by
    rw [hsum]
    calc Real.log (1 + 2 * Real.exp (-B)) * ((1 + C₃) / (15 * C₂ * Real.sqrt B))
        ≤ (2 * Real.exp (-B)) * ((1 + C₃) / (15 * C₂ * Real.sqrt B)) :=
          mul_le_mul_of_nonneg_right hlog_le hsum_nn
      _ = (2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) := by ring
  exact hgen.trans (add_le_add le_rfl hprod)

/-- General initialization bound for `genKL` against uniform initial
iterates `otPInit` and `otMuInit`. -/
theorem genKL_init_le {invEtaP : ι → ℝ} {ημ : κ → ℝ}
    (hinvEtaP : ∀ i, 0 ≤ invEtaP i) (hημ : ∀ j, 0 ≤ ημ j)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j)) :
    genKL invEtaP ημ pStar μStar otPInit otMuInit ≤
      (∑ i, invEtaP i) * Real.log (Fintype.card κ) + (∑ j, (ημ j)⁻¹) * Real.log 2 := by
  rw [genKL_apply]
  have hp_le : ∑ i : ι, invEtaP i * discreteKLDiv (pStar i) (otPInit i) ≤
      (∑ i : ι, invEtaP i) * Real.log (Fintype.card κ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hinvEtaP i)
    simpa only [otPInit_def] using discreteKLDiv_le_log_card_of_uniform (hpStar i)
  have hμ_le : ∑ j : κ, (ημ j)⁻¹ * discreteKLDiv (μStar j) (otMuInit j) ≤
      (∑ j : κ, (ημ j)⁻¹) * Real.log 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hημ j))
    simpa only [otMuInit_def, Fintype.card_bool, Nat.cast_ofNat] using
      discreteKLDiv_le_log_card_of_uniform (hμStar j)
  exact add_le_add hp_le hμ_le

/-- Specialized initialization bound for `otParam*`: under
`2 / 15 ≤ otParamB C₁ n ε` and `C₃ ≤ 1`,
`genKL ... pStar μStar otPInit otMuInit ≤ 2 * Real.sqrt (otParamB C₁ n ε) * Real.log n / C₂`. -/
theorem genKL_init_le_otParam {C₁ C₂ C₃ : ℝ} {n : ℕ} {ε : ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hB : 2 / 15 ≤ otParamB C₁ n ε) (hr_nonneg : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hc_nonneg : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j)) :
    genKL (otParamInvEtaP C₁ C₂ n ε r) (otParamEtaMu C₁ C₂ C₃ n ε c)
        pStar μStar otPInit otMuInit ≤
      2 * Real.sqrt (otParamB C₁ n ε) * Real.log n / C₂ := by
  set B : ℝ := otParamB C₁ n ε
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn)
  have hinv_nn : ∀ i, 0 ≤ otParamInvEtaP C₁ C₂ n ε r i := fun i ↦
    otParamInvEtaP_nonneg hC₂.le (hr_nonneg i)
  have hημ_pos : ∀ j, 0 < otParamEtaMu C₁ C₂ C₃ n ε c j := fun j ↦
    div_pos (mul_pos (mul_pos (by norm_num) hC₂) hsqrt_pos)
      (add_pos_of_nonneg_of_pos (hc_nonneg j) (div_pos hC₃ hn_pos))
  have hgen := genKL_init_le hinv_nn (fun j ↦ (hημ_pos j).le) hpStar hμStar
  have hp_sum : ∑ i : ι, otParamInvEtaP C₁ C₂ n ε r i = Real.sqrt B / C₂ := by
    simp only [otParamInvEtaP_apply, ← Finset.sum_div, ← Finset.mul_sum, hr_sum, mul_one]; rfl
  have hμ_sum : ∑ j : κ, (otParamEtaMu C₁ C₂ C₃ n ε c j)⁻¹ =
      (1 + C₃) / (15 * C₂ * Real.sqrt B) :=
    sum_inv_otParamEtaMu_eq hκ hn_pos.ne' hc_sum
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
  have hterm2 : ((1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.log 2 ≤
      Real.sqrt B * Real.log n / C₂ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hC₂]
    have hnum : (1 + C₃) * Real.log 2 ≤ 2 * Real.log n :=
      mul_le_mul (by linarith) hlog2_le hlog2_pos.le (by norm_num)
    have h1 : (1 + C₃) * Real.log 2 * C₂ ≤ 2 * Real.log n * C₂ :=
      mul_le_mul_of_nonneg_right hnum hC₂.le
    have h2 : 2 * Real.log n * C₂ ≤ Real.sqrt B * Real.log n * (15 * C₂ * Real.sqrt B) := by
      have hB2 : 2 ≤ 15 * B := by linarith
      have hmul : 2 * (C₂ * Real.log n) ≤ (15 * B) * (C₂ * Real.log n) :=
        mul_le_mul_of_nonneg_right hB2 (mul_nonneg hC₂.le (hlog2_pos.le.trans hlog2_le))
      calc 2 * Real.log n * C₂ = 2 * (C₂ * Real.log n) := by ring
        _ ≤ (15 * B) * (C₂ * Real.log n) := hmul
        _ = (15 * (Real.sqrt B * Real.sqrt B)) * (C₂ * Real.log n) := by rw [hsqB]
        _ = Real.sqrt B * Real.log n * (15 * C₂ * Real.sqrt B) := by ring
    exact h1.trans h2
  rw [hp_sum, hμ_sum, hκ] at hgen
  have hterm1 : Real.sqrt B / C₂ * Real.log n = Real.sqrt B * Real.log n / C₂ :=
    div_mul_eq_mul_div _ _ _
  have htwo : Real.sqrt B * Real.log n / C₂ + Real.sqrt B * Real.log n / C₂ =
      2 * Real.sqrt B * Real.log n / C₂ := by ring
  linarith

/-- Weighted four-point step decomposition for `genKL`. -/
theorem genKL_step_decomp (invEtaP : ι → ℝ) (ημ : κ → ℝ) (η : ℝ)
    {pStar pMid pNext pPrev : ι → κ → ℝ} {μStar μMid μNext μPrev : κ → Bool → ℝ}
    (hpStar : ∀ i j, 0 < pStar i j) (hpMid : ∀ i j, 0 < pMid i j)
    (hpNext : ∀ i j, 0 < pNext i j) (hpPrev : ∀ i j, 0 < pPrev i j)
    (hμStar : ∀ j b, 0 < μStar j b) (hμMid : ∀ j b, 0 < μMid j b)
    (hμNext : ∀ j b, 0 < μNext j b) (hμPrev : ∀ j b, 0 < μPrev j b) :
    (1 - η) * genKL invEtaP ημ pStar μStar pPrev μPrev -
      (1 - η) * genKL invEtaP ημ pMid μMid pPrev μPrev -
      η * genKL invEtaP ημ pMid μMid pStar μStar -
      genKL invEtaP ημ pNext μNext pMid μMid +
      ((∑ i, invEtaP i * ∑ j,
          (pMid i j - pNext i j) * (Real.log (pMid i j) - Real.log (pNext i j))) +
        ∑ j, (ημ j)⁻¹ * ∑ b : Bool,
          (μMid j b - μNext j b) * (Real.log (μMid j b) - Real.log (μNext j b))) +
      ((∑ i, invEtaP i * ∑ j, (pMid i j - pStar i j) *
          (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) - η * Real.log (pStar i j))) +
        ∑ j, (ημ j)⁻¹ * ∑ b : Bool, (μMid j b - μStar j b) *
          (Real.log (μNext j b) - (1 - η) * Real.log (μPrev j b) - η * Real.log (μStar j b))) =
      genKL invEtaP ημ pStar μStar pNext μNext := by
  have hp_sum : (1 - η) * (∑ i, invEtaP i * discreteKLDiv (pStar i) (pPrev i)) -
      (1 - η) * (∑ i, invEtaP i * discreteKLDiv (pMid i) (pPrev i)) -
      η * (∑ i, invEtaP i * discreteKLDiv (pMid i) (pStar i)) -
      (∑ i, invEtaP i * discreteKLDiv (pNext i) (pMid i)) +
      (∑ i, invEtaP i * ∑ j,
        (pMid i j - pNext i j) * (Real.log (pMid i j) - Real.log (pNext i j))) +
      (∑ i, invEtaP i * ∑ j, (pMid i j - pStar i j) *
        (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) - η * Real.log (pStar i j))) =
      ∑ i, invEtaP i * discreteKLDiv (pStar i) (pNext i) := by
    calc _ = ∑ i, invEtaP i * ((1 - η) * discreteKLDiv (pStar i) (pPrev i) -
            (1 - η) * discreteKLDiv (pMid i) (pPrev i) - η * discreteKLDiv (pMid i) (pStar i) -
            discreteKLDiv (pNext i) (pMid i) +
            (∑ j, (pMid i j - pNext i j) * (Real.log (pMid i j) - Real.log (pNext i j))) +
            (∑ j, (pMid i j - pStar i j) *
              (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) -
                η * Real.log (pStar i j)))) := by
          simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [← mul_assoc]
          ring
      _ = ∑ i, invEtaP i * discreteKLDiv (pStar i) (pNext i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [discreteKLDiv_step_decomp η (hpStar i) (hpMid i) (hpNext i) (hpPrev i)]
  have hμ_sum : (1 - η) * (∑ j, (ημ j)⁻¹ * discreteKLDiv (μStar j) (μPrev j)) -
      (1 - η) * (∑ j, (ημ j)⁻¹ * discreteKLDiv (μMid j) (μPrev j)) -
      η * (∑ j, (ημ j)⁻¹ * discreteKLDiv (μMid j) (μStar j)) -
      (∑ j, (ημ j)⁻¹ * discreteKLDiv (μNext j) (μMid j)) +
      (∑ j, (ημ j)⁻¹ * ∑ b : Bool,
        (μMid j b - μNext j b) * (Real.log (μMid j b) - Real.log (μNext j b))) +
      (∑ j, (ημ j)⁻¹ * ∑ b : Bool, (μMid j b - μStar j b) *
        (Real.log (μNext j b) - (1 - η) * Real.log (μPrev j b) - η * Real.log (μStar j b))) =
      ∑ j, (ημ j)⁻¹ * discreteKLDiv (μStar j) (μNext j) := by
    calc _ = ∑ j, (ημ j)⁻¹ * ((1 - η) * discreteKLDiv (μStar j) (μPrev j) -
            (1 - η) * discreteKLDiv (μMid j) (μPrev j) - η * discreteKLDiv (μMid j) (μStar j) -
            discreteKLDiv (μNext j) (μMid j) +
            (∑ b : Bool, (μMid j b - μNext j b) * (Real.log (μMid j b) - Real.log (μNext j b))) +
            (∑ b : Bool, (μMid j b - μStar j b) *
              (Real.log (μNext j b) - (1 - η) * Real.log (μPrev j b) -
                η * Real.log (μStar j b)))) := by
          simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [← mul_assoc]
          ring
      _ = ∑ j, (ημ j)⁻¹ * discreteKLDiv (μStar j) (μNext j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [discreteKLDiv_step_decomp η (hμStar j) (hμMid j) (hμNext j) (hμPrev j)]
  simp only [genKL_apply]
  linarith

end GenKL

/-! ### 3. Saddle-point log identities and orthogonality identity -/

section OrthogonalityIdentity

/-- Zero-sum inner product with `log (Finset.univ.softmax g)` cancels the log-partition normalizer
and equals `∑ a, v a * g a`. -/
theorem sum_mul_log_softmax {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) {v : α → ℝ} (hv : ∑ a, v a = 0) :
    ∑ a, v a * Real.log (Finset.univ.softmax g a) = ∑ a, v a * g a := by
  have hlog : ∀ a : α, v a * Real.log (Finset.univ.softmax g a) =
      v a * g a - v a * Finset.univ.logSumExp g := fun a ↦ by
    rw [Finset.log_softmax Finset.univ_nonempty g a, mul_sub]
  simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dual saddle-point log identity:
for any saddle point `(pStar, μStar)` of `regGame` with `0 < τμ j`, `τμ j * ημ j = η`, and any
zero-sum vector `v : Bool → ℝ`,
`η * ∑ b, v b * Real.log (μStar j b) =
ημ j * (v true - v false) * ((∑ i, r i * pStar i j) - c j)`. -/
theorem sum_mul_log_saddle_mu {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    {j : κ} {η : ℝ} {ημ : κ → ℝ} (hτμ : 0 < τμ j) (hcoupl : τμ j * ημ j = η)
    {v : Bool → ℝ} (hv : ∑ b : Bool, v b = 0) :
    η * ∑ b : Bool, v b * Real.log (μStar j b) =
      ημ j * (v true - v false) * ((∑ i, r i * pStar i j) - c j) := by
  have hsm := isSaddlePointOn_regGame_mu_eq_softmax hpStar hμStar hsaddle hτμ
  rw [hsm, sum_mul_log_softmax _ hv]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, ← hcoupl]
  field_simp [hτμ.ne']
  ring

/-- Primal saddle-point log identity: handles both `τp i = 0` (`r i = 0`,
`invEtaP i = 0`) and `0 < τp i` seamlessly without dividing by `r i`. -/
theorem sum_mul_log_saddle_p {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    {i : ι} {η : ℝ} {invEtaP : ι → ℝ} (hτp : 0 ≤ τp i) (hcoupl : η * invEtaP i = τp i)
    (hinv0 : τp i = 0 → invEtaP i = 0) (hr0 : τp i = 0 → r i = 0)
    {v : κ → ℝ} (hv : ∑ j : κ, v j = 0) :
    invEtaP i * η * ∑ j : κ, v j * Real.log (pStar i j) =
      -r i * ∑ j : κ, v j * ((1 / 2 : ℝ) * W i j + (μStar j true - μStar j false)) := by
  by_cases hτp0 : τp i = 0
  · simp [hinv0 hτp0, hr0 hτp0]
  · have hτp_pos : 0 < τp i := (hτp).lt_of_ne' hτp0
    have hκ_ne : Nonempty κ := (hpStar i).nonempty
    have hsm := isSaddlePointOn_regGame_p_eq_softmax hpStar hμStar hsaddle hτp_pos
    rw [hsm, sum_mul_log_softmax _ hv, mul_comm (invEtaP i) η, hcoupl, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hτp_pos.ne']

/-- **Extragradient orthogonality identity**: for any
step `t : ℕ`, any saddle point `(pStar, μStar)` of `regGame W r c τp τμ` under `0 < τμ`, `0 ≤ τp`,
`τp i = 0 → r i = 0`, and exact parameter couplings, the weighted inner product vanishes:
`⟨ζ̄^{t+1} - ζ^⋆, log ζ^{t+1} - (1 - η) log ζ^{t, trunc} - η log ζ^⋆⟩ = 0`. -/
theorem mirrorDescent_orthogonality_identity (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ) (invEtaP : ι → ℝ) (τp : ι → ℝ) (τμ : κ → ℝ)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    (hτμ : ∀ j, 0 < τμ j) (hτp : ∀ i, 0 ≤ τp i) (hr0 : ∀ i, τp i = 0 → r i = 0)
    (hημ_ne : ∀ j, ημ j ≠ 0) (hcoupl_μ : ∀ j, τμ j * ημ j = η)
    (hcoupl_p : ∀ i, η * invEtaP i = τp i) (hcoupl_PR : ∀ i, invEtaP i * ηPR = r i)
    (hinv0 : ∀ i, τp i = 0 → invEtaP i = 0) (t : ℕ) :
    (∑ i, invEtaP i * ∑ j, (otPMid W r c B η ημ ηPR (t + 1) i j - pStar i j) *
        (Real.log (otP W r c B η ημ ηPR (t + 1) i j) -
          (1 - η) * Real.log (otP W r c B η ημ ηPR t i j) -
          η * Real.log (pStar i j))) +
      ∑ j, (ημ j)⁻¹ * ∑ b : Bool, (otMuMid W r c B η ημ ηPR (t + 1) j b - μStar j b) *
        (Real.log (otMu W r c B η ημ ηPR (t + 1) j b) -
          (1 - η) * Real.log (otMuAdj W r c B η ημ ηPR t j b) -
          η * Real.log (μStar j b)) = 0 := by
  let pMid := otPMid W r c B η ημ ηPR (t + 1)
  let pNext := otP W r c B η ημ ηPR (t + 1)
  let pPrev := otP W r c B η ημ ηPR t
  let μMid := otMuMid W r c B η ημ ηPR (t + 1)
  let μNext := otMu W r c B η ημ ηPR (t + 1)
  let μAdj := otMuAdj W r c B η ημ ηPR t
  have hp_term : ∀ i : ι, invEtaP i * ∑ j, (pMid i j - pStar i j) *
      (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) - η * Real.log (pStar i j)) =
      -∑ j, r i * (pMid i j - pStar i j) *
        ((μMid j true - μMid j false) - (μStar j true - μStar j false)) := fun i ↦ by
    have hκ_ne : Nonempty κ := (hpStar i).nonempty
    let v : κ → ℝ := fun j ↦ pMid i j - pStar i j
    have hv : ∑ j : κ, v j = 0 := by
      dsimp only [v, pMid]
      rw [Finset.sum_sub_distrib, (isProbDist_otPMid W r c B η ημ ηPR (t + 1) i).sum_eq_one,
        (hpStar i).sum_eq_one, sub_self]
    have hsplit : ∑ j : κ, v j *
        (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) - η * Real.log (pStar i j)) =
        (∑ j, v j * Real.log (pNext i j)) - (1 - η) * (∑ j, v j * Real.log (pPrev i j)) -
          η * (∑ j, v j * Real.log (pStar i j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hnext : ∑ j : κ, v j * Real.log (pNext i j) =
        (1 - η) * (∑ j, v j * Real.log (pPrev i j)) -
          ηPR * ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μMid j true - μMid j false)) := by
      simpa only [pNext, otP_succ] using
        sum_mul_log_otPUpdateStep W η ηPR μMid (otP_pos W r c B η ημ ηPR t i) hv
    have hsad := sum_mul_log_saddle_p hpStar hμStar hsaddle (hτp i) (hcoupl_p i)
      (hinv0 i) (hr0 i) hv
    calc invEtaP i * ∑ j, (pMid i j - pStar i j) *
          (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) - η * Real.log (pStar i j))
        = invEtaP i * (-ηPR * ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μMid j true - μMid j false))) -
            (invEtaP i * η) * ∑ j, v j * Real.log (pStar i j) := by
          rw [hsplit, hnext]; ring
      _ = -(invEtaP i * ηPR) * ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μMid j true - μMid j false)) -
            (-r i * ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μStar j true - μStar j false))) := by
          rw [hsad]; ring
      _ = -∑ j, r i * (pMid i j - pStar i j) *
            ((μMid j true - μMid j false) - (μStar j true - μStar j false)) := by
          rw [hcoupl_PR i, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
          simp only [← Finset.sum_sub_distrib, v]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hμ_term : ∀ j : κ, (ημ j)⁻¹ * ∑ b : Bool, (μMid j b - μStar j b) *
      (Real.log (μNext j b) - (1 - η) * Real.log (μAdj j b) - η * Real.log (μStar j b)) =
      ∑ i, r i * (pMid i j - pStar i j) *
        ((μMid j true - μMid j false) - (μStar j true - μStar j false)) := fun j ↦ by
    let u : Bool → ℝ := fun b ↦ μMid j b - μStar j b
    have hu : ∑ b : Bool, u b = 0 := by
      dsimp only [u, μMid]
      rw [Finset.sum_sub_distrib, (isProbDist_otMuMid W r c B η ημ ηPR (t + 1) j).sum_eq_one,
        (hμStar j).sum_eq_one, sub_self]
    have hsplit : ∑ b : Bool, u b *
        (Real.log (μNext j b) - (1 - η) * Real.log (μAdj j b) - η * Real.log (μStar j b)) =
        (∑ b, u b * Real.log (μNext j b)) - (1 - η) * (∑ b, u b * Real.log (μAdj j b)) -
          η * (∑ b, u b * Real.log (μStar j b)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hnext : ∑ b : Bool, u b * Real.log (μNext j b) =
        (1 - η) * (∑ b, u b * Real.log (μAdj j b)) +
          ημ j * (u true - u false) * ((∑ i, r i * pMid i j) - c j) := by
      simpa only [μNext, otMu_succ] using
        sum_mul_log_otMuUpdateStep r c η ημ pMid (otMuAdj_pos W r c B η ημ ηPR t j) hu
    have hsad := sum_mul_log_saddle_mu hpStar hμStar hsaddle (hτμ j) (hcoupl_μ j) hu
    have hdiff : ∑ b : Bool, u b *
        (Real.log (μNext j b) - (1 - η) * Real.log (μAdj j b) - η * Real.log (μStar j b)) =
        ημ j * (u true - u false) * ∑ i, r i * (pMid i j - pStar i j) := by
      rw [hsplit, hnext, hsad]
      have hr_diff : ((∑ i, r i * pMid i j) - c j) - ((∑ i, r i * pStar i j) - c j) =
          ∑ i, r i * (pMid i j - pStar i j) := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination ημ j * (u true - u false) * hr_diff
    calc (ημ j)⁻¹ * ∑ b : Bool, (μMid j b - μStar j b) *
          (Real.log (μNext j b) - (1 - η) * Real.log (μAdj j b) - η * Real.log (μStar j b))
        = (ημ j)⁻¹ * (ημ j * (u true - u false) * ∑ i, r i * (pMid i j - pStar i j)) := by
          change (ημ j)⁻¹ * ∑ b : Bool, u b * _ = _; rw [hdiff]
      _ = (u true - u false) * ∑ i, r i * (pMid i j - pStar i j) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hημ_ne j), one_mul]
      _ = ∑ i, r i * (pMid i j - pStar i j) *
            ((μMid j true - μMid j false) - (μStar j true - μStar j false)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by simp only [u]; ring
  have h1 : ∑ i : ι, invEtaP i * ∑ j, (pMid i j - pStar i j) *
      (Real.log (pNext i j) - (1 - η) * Real.log (pPrev i j) - η * Real.log (pStar i j)) =
      -∑ i : ι, ∑ j : κ, r i * (pMid i j - pStar i j) *
        ((μMid j true - μMid j false) - (μStar j true - μStar j false)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hp_term i, Finset.sum_neg_distrib]
  have h2 : ∑ j : κ, (ημ j)⁻¹ * ∑ b : Bool, (μMid j b - μStar j b) *
      (Real.log (μNext j b) - (1 - η) * Real.log (μAdj j b) - η * Real.log (μStar j b)) =
      ∑ i : ι, ∑ j : κ, r i * (pMid i j - pStar i j) *
        ((μMid j true - μMid j false) - (μStar j true - μStar j false)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hμ_term j, Finset.sum_comm]
  change (∑ i : ι, invEtaP i * ∑ j, (pMid i j - pStar i j) * _) +
      ∑ j : κ, (ημ j)⁻¹ * ∑ b : Bool, (μMid j b - μStar j b) * _ = 0
  rw [h1, h2, neg_add_cancel]

end OrthogonalityIdentity

/-! ### 4. Prediction error and one-step KL recursion -/

section PredictionErrorAndRecursion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted extragradient prediction-error pairing
`⟨ζ₁ - ζ₂, log ζ₁ - log ζ₂⟩ = ∑ i, invEtaP i * ∑ j, (p₁ i j - p₂ i j) * (log (p₁ i j) -
log (p₂ i j)) + ∑ j, (ημ j)⁻¹ * ∑ b, (μ₁ j b - μ₂ j b) * (log (μ₁ j b) - log (μ₂ j b))`. -/
noncomputable def predictionError (invEtaP : ι → ℝ) (ημ : κ → ℝ)
    (p₁ : ι → κ → ℝ) (μ₁ : κ → Bool → ℝ)
    (p₂ : ι → κ → ℝ) (μ₂ : κ → Bool → ℝ) : ℝ :=
  (∑ i, invEtaP i * ∑ j, (p₁ i j - p₂ i j) * (Real.log (p₁ i j) - Real.log (p₂ i j))) +
    ∑ j, (ημ j)⁻¹ * ∑ b : Bool, (μ₁ j b - μ₂ j b) * (Real.log (μ₁ j b) - Real.log (μ₂ j b))

/-- Definitional equality for `predictionError`. -/
theorem predictionError_def (invEtaP : ι → ℝ) (ημ : κ → ℝ) :
    predictionError invEtaP ημ = fun p₁ μ₁ p₂ μ₂ ↦
      (∑ i, invEtaP i * ∑ j, (p₁ i j - p₂ i j) * (Real.log (p₁ i j) - Real.log (p₂ i j))) +
        ∑ j, (ημ j)⁻¹ *
          ∑ b : Bool, (μ₁ j b - μ₂ j b) * (Real.log (μ₁ j b) - Real.log (μ₂ j b)) := rfl

/-- Pointwise evaluation formula for `predictionError`. -/
@[grind =]
theorem predictionError_apply (invEtaP : ι → ℝ) (ημ : κ → ℝ)
    (p₁ : ι → κ → ℝ) (μ₁ : κ → Bool → ℝ) (p₂ : ι → κ → ℝ) (μ₂ : κ → Bool → ℝ) :
    predictionError invEtaP ημ p₁ μ₁ p₂ μ₂ =
      (∑ i, invEtaP i * ∑ j, (p₁ i j - p₂ i j) * (Real.log (p₁ i j) - Real.log (p₂ i j))) +
        ∑ j, (ημ j)⁻¹ *
          ∑ b : Bool, (μ₁ j b - μ₂ j b) * (Real.log (μ₁ j b) - Real.log (μ₂ j b)) := rfl

/-- Self-pairing `predictionError invEtaP ημ p μ p μ = 0`. -/
@[simp, grind =]
theorem predictionError_self (invEtaP : ι → ℝ) (ημ : κ → ℝ)
    (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    predictionError invEtaP ημ p μ p μ = 0 := by
  simp [predictionError_apply]

/-- **Prediction-error bilinear identity**:
expresses `predictionError` between the midpoint `(p̄^{t+1}, μ̄^{t+1})` and next iterate
`(p^{t+1}, μ^{t+1})` directly in terms of iterate differences. -/
theorem predictionError_eq (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ) (invEtaP : ι → ℝ)
    (hcoupl_PR : ∀ i, invEtaP i * ηPR = r i) (hημ_ne : ∀ j, ημ j ≠ 0) (t : ℕ) :
    predictionError invEtaP ημ
        (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
        (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) =
      (∑ j, (otMuMid W r c B η ημ ηPR (t + 1) j true - otMuMid W r c B η ημ ηPR (t + 1) j false -
          otMu W r c B η ημ ηPR (t + 1) j true + otMu W r c B η ημ ηPR (t + 1) j false) *
        ∑ i, r i * (otP W r c B η ημ ηPR t i j - otPMid W r c B η ημ ηPR (t + 1) i j)) +
      ∑ j, (otMuMid W r c B η ημ ηPR (t + 1) j true - otMuMid W r c B η ημ ηPR (t + 1) j false -
          otMuAdj W r c B η ημ ηPR t j true + otMuAdj W r c B η ημ ηPR t j false) *
        ∑ i, r i * (otPMid W r c B η ημ ηPR (t + 1) i j - otP W r c B η ημ ηPR (t + 1) i j) := by
  let pPrev := otP W r c B η ημ ηPR t
  let pMid := otPMid W r c B η ημ ηPR (t + 1)
  let pNext := otP W r c B η ημ ηPR (t + 1)
  let μAdj := otMuAdj W r c B η ημ ηPR t
  let μMid := otMuMid W r c B η ημ ηPR (t + 1)
  let μNext := otMu W r c B η ημ ηPR (t + 1)
  have hp_eq : ∑ i : ι, invEtaP i * ∑ j : κ,
      (pMid i j - pNext i j) * (Real.log (pMid i j) - Real.log (pNext i j)) =
      ∑ j : κ, (μMid j true - μMid j false - μAdj j true + μAdj j false) *
        ∑ i : ι, r i * (pMid i j - pNext i j) := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp
    have hp_i : ∀ i : ι, invEtaP i * ∑ j : κ,
        (pMid i j - pNext i j) * (Real.log (pMid i j) - Real.log (pNext i j)) =
        ∑ j : κ, r i * (pMid i j - pNext i j) *
          (μMid j true - μMid j false - μAdj j true + μAdj j false) := fun i ↦ by
      let v : κ → ℝ := fun j ↦ pMid i j - pNext i j
      have hv : ∑ j : κ, v j = 0 := by
        dsimp only [v, pMid, pNext]
        rw [Finset.sum_sub_distrib, (isProbDist_otPMid W r c B η ημ ηPR (t + 1) i).sum_eq_one,
          (isProbDist_otP W r c B η ημ ηPR (t + 1) i).sum_eq_one, sub_self]
      have hsplit : ∑ j : κ, v j * (Real.log (pMid i j) - Real.log (pNext i j)) =
          (∑ j, v j * Real.log (pMid i j)) - ∑ j, v j * Real.log (pNext i j) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      have hmid : ∑ j : κ, v j * Real.log (pMid i j) =
          (1 - η) * (∑ j, v j * Real.log (pPrev i j)) -
            ηPR * ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μAdj j true - μAdj j false)) := by
        simpa only [pMid, otPMid_succ] using
          sum_mul_log_otPUpdateStep W η ηPR μAdj (otP_pos W r c B η ημ ηPR t i) hv
      have hnext : ∑ j : κ, v j * Real.log (pNext i j) =
          (1 - η) * (∑ j, v j * Real.log (pPrev i j)) -
            ηPR * ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μMid j true - μMid j false)) := by
        simpa only [pNext, otP_succ] using
          sum_mul_log_otPUpdateStep W η ηPR μMid (otP_pos W r c B η ημ ηPR t i) hv
      have hcancel : ∑ j : κ, v j * (Real.log (pMid i j) - Real.log (pNext i j)) =
          ηPR * ∑ j, v j * (μMid j true - μMid j false - μAdj j true + μAdj j false) := by
        rw [hsplit, hmid, hnext]
        have hdiff : ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μMid j true - μMid j false)) -
            ∑ j, v j * ((1 / 2 : ℝ) * W i j + (μAdj j true - μAdj j false)) =
            ∑ j, v j * (μMid j true - μMid j false - μAdj j true + μAdj j false) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linear_combination ηPR * hdiff
      change invEtaP i * ∑ j, v j * (Real.log (pMid i j) - Real.log (pNext i j)) = _
      rw [hcancel, ← mul_assoc, hcoupl_PR i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [v]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hp_i i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hμ_eq : ∑ j : κ, (ημ j)⁻¹ * ∑ b : Bool,
      (μMid j b - μNext j b) * (Real.log (μMid j b) - Real.log (μNext j b)) =
      ∑ j : κ, (μMid j true - μMid j false - μNext j true + μNext j false) *
        ∑ i : ι, r i * (pPrev i j - pMid i j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let u : Bool → ℝ := fun b ↦ μMid j b - μNext j b
    have hu : ∑ b : Bool, u b = 0 := by
      dsimp only [u, μMid, μNext]
      rw [Finset.sum_sub_distrib, (isProbDist_otMuMid W r c B η ημ ηPR (t + 1) j).sum_eq_one,
        (isProbDist_otMu W r c B η ημ ηPR (t + 1) j).sum_eq_one, sub_self]
    have hsplit : ∑ b : Bool, u b * (Real.log (μMid j b) - Real.log (μNext j b)) =
        (∑ b, u b * Real.log (μMid j b)) - ∑ b, u b * Real.log (μNext j b) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hmid : ∑ b : Bool, u b * Real.log (μMid j b) =
        (1 - η) * (∑ b, u b * Real.log (μAdj j b)) +
          ημ j * (u true - u false) * ((∑ i, r i * pPrev i j) - c j) := by
      simpa only [μMid, otMuMid_succ] using
        sum_mul_log_otMuUpdateStep r c η ημ pPrev (otMuAdj_pos W r c B η ημ ηPR t j) hu
    have hnext : ∑ b : Bool, u b * Real.log (μNext j b) =
        (1 - η) * (∑ b, u b * Real.log (μAdj j b)) +
          ημ j * (u true - u false) * ((∑ i, r i * pMid i j) - c j) := by
      simpa only [μNext, otMu_succ] using
        sum_mul_log_otMuUpdateStep r c η ημ pMid (otMuAdj_pos W r c B η ημ ηPR t j) hu
    have hcancel : ∑ b : Bool, u b * (Real.log (μMid j b) - Real.log (μNext j b)) =
        ημ j * (u true - u false) * ∑ i, r i * (pPrev i j - pMid i j) := by
      rw [hsplit, hmid, hnext]
      have hr_diff : ((∑ i, r i * pPrev i j) - c j) - ((∑ i, r i * pMid i j) - c j) =
          ∑ i, r i * (pPrev i j - pMid i j) := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination ημ j * (u true - u false) * hr_diff
    change (ημ j)⁻¹ * ∑ b : Bool, u b * (Real.log (μMid j b) - Real.log (μNext j b)) = _
    rw [hcancel, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hημ_ne j), one_mul]
    simp only [u]; ring
  rw [predictionError_apply]
  change (∑ i : ι, invEtaP i * _) + ∑ j : κ, (ημ j)⁻¹ * _ = _
  rw [hp_eq, hμ_eq, add_comm]

/-- **Exact one-step KL recursion**: combining
`genKL_step_decomp` with `mirrorDescent_orthogonality_identity`. -/
theorem genKL_succ_eq (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ) (invEtaP : ι → ℝ) (τp : ι → ℝ) (τμ : κ → ℝ)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hpStar_pos : ∀ i j, 0 < pStar i j)
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    (hτμ : ∀ j, 0 < τμ j) (hτp : ∀ i, 0 ≤ τp i) (hr0 : ∀ i, τp i = 0 → r i = 0)
    (hημ_ne : ∀ j, ημ j ≠ 0) (hcoupl_μ : ∀ j, τμ j * ημ j = η)
    (hcoupl_p : ∀ i, η * invEtaP i = τp i) (hcoupl_PR : ∀ i, invEtaP i * ηPR = r i)
    (hinv0 : ∀ i, τp i = 0 → invEtaP i = 0) (t : ℕ) :
    genKL invEtaP ημ pStar μStar
        (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) =
      (1 - η) * genKL invEtaP ημ pStar μStar
          (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) -
        (1 - η) * genKL invEtaP ημ
          (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
          (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) -
        η * genKL invEtaP ημ
          (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1)) pStar μStar -
        genKL invEtaP ημ
          (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1))
          (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1)) +
        predictionError invEtaP ημ
          (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
          (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) := by
  have hμStar_pos : ∀ j b, 0 < μStar j b := fun j b ↦
    isSaddlePointOn_regGame_mu_pos hpStar hμStar hsaddle (hτμ j) b
  have hdecomp := genKL_step_decomp invEtaP ημ η
    hpStar_pos (otPMid_pos W r c B η ημ ηPR (t + 1))
    (otP_pos W r c B η ημ ηPR (t + 1)) (otP_pos W r c B η ημ ηPR t)
    hμStar_pos (otMuMid_pos W r c B η ημ ηPR (t + 1))
    (otMu_pos W r c B η ημ ηPR (t + 1)) (otMuAdj_pos W r c B η ημ ηPR t)
  have horth := mirrorDescent_orthogonality_identity W r c B η ημ ηPR invEtaP τp τμ
    hpStar hμStar hsaddle hτμ hτp hr0 hημ_ne hcoupl_μ hcoupl_p hcoupl_PR hinv0 t
  rw [horth, add_zero, ← predictionError_apply] at hdecomp
  exact hdecomp.symm

end PredictionErrorAndRecursion

/-! ### 5. Binary `Fin 2` witnesses -/

section Witnesses

private lemma half_lt_log_two_id : (1 / 2 : ℝ) < Real.log 2 := by
  have hlt := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg] at hlt
  have hexp : Real.exp (1 / 2) < 2 := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))] at hlt; linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

/-- Active nontrivial `Fin 2` witness with boundary marginal `r 1 = 0` and constants
`C₁ = 124, C₂ = 0.024, C₃ = 1`: verifies `genKL_init_le_otParam`, `genKL_trunc_le_otParam`,
`predictionError_eq`, and `genKL_succ_eq` against a strictly positive softmax saddle point from
`exists_isSaddlePointOn_regGame_pos_softmax`. -/
theorem exists_nontrivial_genKL_identities_fin_two :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι)
      (W : Matrix ι ι ℝ) (r c : ι → ℝ) (C₁ C₂ C₃ ε : ℝ)
      (pStar : ι → ι → ℝ) (μStar : ι → Bool → ℝ),
      let B := otParamB C₁ (Fintype.card ι) ε
      let η := otParamEta C₁ C₂ (Fintype.card ι) ε
      let ημ := otParamEtaMu C₁ C₂ C₃ (Fintype.card ι) ε c
      let ηPR := otParamEtaPR C₁ C₂ (Fintype.card ι) ε
      let invEtaP := otParamInvEtaP C₁ C₂ (Fintype.card ι) ε r
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧ (∃ i, r i = 0) ∧
      (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
      (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
      (∀ i j, 0 < pStar i j) ∧ (∀ j b, 0 < μStar j b) ∧
      genKL invEtaP ημ pStar μStar otPInit otMuInit ≤
        2 * Real.sqrt B * Real.log (Fintype.card ι) / C₂ ∧
      (∀ t : ℕ,
        genKL invEtaP ημ pStar μStar (otP W r c B η ημ ηPR t)
          (fun j ↦ adjustVec B (otMu W r c B η ημ ηPR t j)) ≤
        genKL invEtaP ημ pStar μStar (otP W r c B η ημ ηPR t) (otMu W r c B η ημ ηPR t) +
          (2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B)) ∧
      (∀ t : ℕ,
        predictionError invEtaP ημ
          (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
          (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) =
        (∑ j, (otMuMid W r c B η ημ ηPR (t + 1) j true -
            otMuMid W r c B η ημ ηPR (t + 1) j false -
            otMu W r c B η ημ ηPR (t + 1) j true +
            otMu W r c B η ημ ηPR (t + 1) j false) *
          ∑ i, r i * (otP W r c B η ημ ηPR t i j - otPMid W r c B η ημ ηPR (t + 1) i j)) +
        ∑ j, (otMuMid W r c B η ημ ηPR (t + 1) j true -
            otMuMid W r c B η ημ ηPR (t + 1) j false -
            otMuAdj W r c B η ημ ηPR t j true + otMuAdj W r c B η ημ ηPR t j false) *
          ∑ i, r i * (otPMid W r c B η ημ ηPR (t + 1) i j - otP W r c B η ημ ηPR (t + 1) i j)) ∧
      (∀ t : ℕ,
        genKL invEtaP ημ pStar μStar
          (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) =
        (1 - η) * genKL invEtaP ημ pStar μStar
            (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) -
          (1 - η) * genKL invEtaP ημ
            (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
            (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) -
          η * genKL invEtaP ημ
            (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1)) pStar μStar -
          genKL invEtaP ημ
            (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1))
            (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1)) +
          predictionError invEtaP ημ
            (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
            (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1))) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := Pi.single 0 1
  let c : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let C₁ : ℝ := 124; let C₂ : ℝ := 3 / 125; let C₃ : ℝ := 1; let ε : ℝ := 1 / 2
  have hC₁ : 0 < C₁ := by norm_num [C₁]
  have hC₂ : 0 < C₂ := by norm_num [C₂]
  have hC₃ : 0 < C₃ := by norm_num [C₃]
  have hε : 0 < ε := by norm_num [ε]
  have hnε : ε < (2 : ℕ) := by norm_num [ε]
  have hr : ProbabilityTheory.IsProbDist r := ProbabilityTheory.isProbDist_pi_single 0
  have hc : ProbabilityTheory.IsProbDist c := GameTheory.isProbDist_uniform (A := Fin 2)
  let B := otParamB C₁ 2 ε
  let η := otParamEta C₁ C₂ 2 ε
  let ημ := otParamEtaMu C₁ C₂ C₃ 2 ε c
  let ηPR := otParamEtaPR C₁ C₂ 2 ε
  let invEtaP := otParamInvEtaP C₁ C₂ 2 ε r
  let τp := otParamTauP C₂ 2 ε r
  let τμ := otParamTauMu C₁ C₂ C₃ 2 ε c
  have hτp_nn : ∀ i, 0 ≤ τp i := fun i ↦ otParamTauP_nonneg 2 hC₂.le hε.le (hr.nonneg i)
  have hτμ_pos : ∀ j, 0 < τμ j := fun j ↦
    otParamTauMu_pos hC₁ hC₂ hC₃ le_rfl hε hnε (hc.nonneg j)
  have hr0 : ∀ i, τp i = 0 → r i = 0 := fun i h ↦
    otParamTauP_eq_zero_imp hC₂.ne' le_rfl hε.ne' h
  obtain ⟨pStar, μStar, hpStar, hμStar, hsaddle, hpStar_pos, hμStar_pos, -, -⟩ :=
    exists_isSaddlePointOn_regGame_pos_softmax W r c hτp_nn hτμ_pos hr0
  have hlog4 : (1 : ℝ) < Real.log ((2 : ℝ) / ε) := by
    rw [show (2 : ℝ) / ε = 2 * 2 by norm_num [ε], Real.log_mul (by norm_num) (by norm_num)]
    linarith [half_lt_log_two_id]
  have hB_ge : 2 / 15 ≤ B := by
    rw [show B = C₁ * Real.log ((2 : ℝ) / ε) by exact otParamB_def C₁ 2 ε]
    norm_num [C₁]; linarith
  have hinit := genKL_init_le_otParam (by simp : Fintype.card (Fin 2) = 2) le_rfl hC₂ hC₃ le_rfl
    hB_ge hr.nonneg hr.sum_eq_one hc.nonneg hc.sum_eq_one hpStar hμStar
  have hημ_ne : ∀ j, ημ j ≠ 0 := fun j ↦
    (otParamEtaMu_pos hC₁ hC₂ hC₃ hε hnε (hc.nonneg j)).ne'
  have hcoupl_μ : ∀ j, τμ j * ημ j = η := fun j ↦
    otParamTauMu_mul_otParamEtaMu C₂ hC₁ hC₃ le_rfl hε hnε (hc.nonneg j)
  have hcoupl_p : ∀ i, η * invEtaP i = τp i := fun i ↦
    otParamEta_mul_otParamInvEtaP r i hC₁ hC₂.ne' le_rfl hε hnε
  have hcoupl_PR : ∀ i, invEtaP i * ηPR = r i := fun i ↦
    otParamInvEtaP_mul_otParamEtaPR r i hC₁ hC₂.ne' hε hnε
  have hinv0 : ∀ i, τp i = 0 → invEtaP i = 0 := fun i h ↦ by
    simp only [invEtaP, otParamInvEtaP_apply, hr0 i h, mul_zero, zero_div]
  refine ⟨Fin 2, inferInstance, inferInstance, W, r, c, C₁, C₂, C₃, ε, pStar, μStar,
    hr, hc, ⟨1, by simp [r]⟩, hpStar, hμStar, hpStar_pos, hμStar_pos, ?_, ?_, ?_, ?_⟩
  · simpa [Fintype.card_fin] using hinit
  · intro t
    simpa [Fintype.card_fin] using genKL_trunc_le_otParam (by simp : Fintype.card (Fin 2) = 2)
      hC₁ hC₂ hC₃ hε hnε hc.nonneg hc.sum_eq_one pStar (otP W r c B η ημ ηPR t)
      hμStar (otMu_pos W r c B η ημ ηPR t) (isProbDist_otMu W r c B η ημ ηPR t)
  · intro t
    simpa [Fintype.card_fin] using
      predictionError_eq W r c B η ημ ηPR invEtaP hcoupl_PR hημ_ne t
  · intro t
    simpa [Fintype.card_fin] using genKL_succ_eq W r c B η ημ ηPR invEtaP τp τμ
      hpStar hμStar hpStar_pos hsaddle hτμ_pos hτp_nn hr0 hημ_ne hcoupl_μ hcoupl_p hcoupl_PR
      hinv0 t

/-- **Sharpness of absolute continuity in `discreteKLDiv_nonneg`**: on `Bool`,
when `q true = 0` and `p = uniform`, `discreteKLDiv p q = 2⁻¹ * Real.log (2⁻¹) < 0`.
-/
theorem exists_discreteKLDiv_lt_zero_of_not_abs :
    ∃ p q : Bool → ℝ, ProbabilityTheory.IsProbDist p ∧ ProbabilityTheory.IsProbDist q ∧
      q true = 0 ∧ p true ≠ 0 ∧ discreteKLDiv p q < 0 := by
  let p : Bool → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let q : Bool → ℝ := fun b ↦ if b then 0 else 1
  have hp : ProbabilityTheory.IsProbDist p := GameTheory.isProbDist_uniform (A := Bool)
  have hq : ProbabilityTheory.IsProbDist q :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [q], by simp [q]⟩
  refine ⟨p, q, hp, hq, by simp [q], by norm_num [p], ?_⟩
  have hval : discreteKLDiv p q = (2 : ℝ)⁻¹ * Real.log ((2 : ℝ)⁻¹) := by
    simp [discreteKLDiv_eq_sum, p, q]
  rw [hval]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

end Witnesses

end Papers.arxiv_2301_13006
end
