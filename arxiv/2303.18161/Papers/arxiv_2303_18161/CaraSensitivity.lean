module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18161.WienerMarket

/-!
# Critical Price-Impact Threshold and Strategy Monotonicity in CARA Equilibrium

Formalizes the comparative statics of `caraHatTheta`, `caraHatS`, the critical price-impact
threshold `caraCriticalAlpha`, and the optimal constant CARA strategy `caraOptimalStrategy` with
respect to `α` (`Section 3.2` of `arXiv:2303.18161v2`):

1. **Properties of `caraHatTheta` and `caraHatS`**: bounds `0 ≤ caraHatTheta Prm < 1`,
   `caraHatS n σ Prm 0 = caraHatTheta Prm`, denominator positivity up to `caraAlphaMax`,
   explicit positive derivative, continuity and strict monotonicity on `(-∞, α_max]`, and the
   threshold `1 < caraHatS n σ Prm α_max` for `n ≥ 2` (versus `= 1` at `n = 1`).
2. **Unique critical price-impact parameter `caraCriticalAlpha`**: intermediate-value existence
   and uniqueness of `α₀ ∈ (0, α_max)` satisfying `caraHatS n σ Prm α₀ = 1`, together with
   sign equivalences for `1 - caraHatS` and `caraEquilibriumExistsCond`.
3. **Optimal CARA strategy sensitivity**: cross-term cancellation formula
   `caraOptimalStrategy_eq_div`, positivity threshold `0 < caraOptimalStrategy M Prm i ↔ α < α₀`,
   explicit positive derivative on `(-∞, α_max) \ {α₀}`, piecewise strict monotonicity on
   `(-∞, α₀)` and `(α₀, α_max)` (and on `(-∞, α_max)` when `n = 1`), and exact `α_max`
   evaluations on `figure1Params`.

## Main declarations

* `Papers.«arxiv-2303.18161».caraHatTheta_nonneg`, `Papers.«arxiv-2303.18161».caraHatTheta_lt_one`
* `Papers.«arxiv-2303.18161».caraHatS_zero`, `Papers.«arxiv-2303.18161».lt_caraAlphaMax_iff`
* `Papers.«arxiv-2303.18161».caraHatS_hasDerivAt`, `Papers.«arxiv-2303.18161».caraHatS_continuousOn`
* `Papers.«arxiv-2303.18161».caraHatS_strictMonoOn`,
  `Papers.«arxiv-2303.18161».one_lt_caraHatS_alphaMax`
* `Papers.«arxiv-2303.18161».existsUnique_caraCriticalAlpha`,
  `Papers.«arxiv-2303.18161».caraCriticalAlpha`
* `Papers.«arxiv-2303.18161».caraCriticalAlpha_spec`,
  `Papers.«arxiv-2303.18161».caraHatS_lt_one_iff`
* `Papers.«arxiv-2303.18161».one_lt_caraHatS_iff`
* `Papers.«arxiv-2303.18161».caraEquilibriumExistsCond_iff_ne_criticalAlpha`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_eq_div`,
  `Papers.«arxiv-2303.18161».caraOptimalStrategy_pos_iff`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_neg_iff`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_hasDerivAt`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_deriv_pos`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_strictMonoOn_Iio`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_strictMonoOn_Ioo`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_strictMonoOn_Iio_of_one`
* `Papers.«arxiv-2303.18161».figure1Params_alphaMax_four`,
  `Papers.«arxiv-2303.18161».figure1Params_alphaMax_one`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 3.2
  (`\label{subsec:alpha}`) and Figure 1 (`\label{fig:pi_CARA}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Properties of `caraHatTheta` and `caraHatS` -/

section HatThetaAndHatS

private lemma agent_denom_pos {n : ℕ} (hn : 0 < n) (Prm : RelativeInvestorParams n)
    (j : Fin n) : 0 < (n : ℝ) + Prm.concernWeight j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith [Prm.concernWeight_nonneg j]

private lemma agent_denom_ne_zero {n : ℕ} (hn : 0 < n) (Prm : RelativeInvestorParams n)
    (j : Fin n) : (n : ℝ) + Prm.concernWeight j ≠ 0 :=
  (agent_denom_pos hn Prm j).ne'

/-- The normalized relative-concern sum `caraHatTheta` is nonnegative. -/
theorem caraHatTheta_nonneg {n : ℕ} (Prm : RelativeInvestorParams n) : 0 ≤ caraHatTheta Prm := by
  rw [caraHatTheta_def]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (Prm.concernWeight_nonneg j)
    (add_nonneg (Nat.cast_nonneg n) (Prm.concernWeight_nonneg j))

/-- For `n ≥ 1`, the normalized relative-concern sum `caraHatTheta` is strictly less than `1`. -/
theorem caraHatTheta_lt_one {n : ℕ} (hn : 0 < n) (Prm : RelativeInvestorParams n) :
    caraHatTheta Prm < 1 := by
  rw [caraHatTheta_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : ∑ j : Fin n, Prm.concernWeight j / ((n : ℝ) + Prm.concernWeight j) <
      ∑ _ : Fin n, (1 : ℝ) / n := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ ↦ ?_
    rw [div_lt_div_iff₀ (agent_denom_pos hn Prm j) hn']
    nlinarith [Prm.concernWeight_nonneg j, Prm.concernWeight_le_one j]
  exact hlt.trans_eq (by simp [hn'.ne'])

/-- At zero price impact (`α = 0`), `caraHatS` equals `caraHatTheta`. -/
@[simp]
theorem caraHatS_zero (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) :
    caraHatS n σ Prm 0 = caraHatTheta Prm := by
  rw [caraHatS_def]
  simp

/-- For `α ≤ α_max`, each product `δ_j * α` is bounded above by `n * σ^2 / 2`. -/
theorem riskTolerance_mul_le_half (n : ℕ) (hn : 0 < n) (σ : ℝ) (Prm : RelativeInvestorParams n)
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) (j : Fin n) :
    Prm.riskTolerance j * α ≤ ((n : ℝ) * σ ^ 2) / 2 := by
  let δmax := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Prm.riskTolerance
  have hj_le : Prm.riskTolerance j ≤ δmax := Finset.le_sup' Prm.riskTolerance (Finset.mem_univ j)
  have hmax_pos : 0 < δmax := lt_of_lt_of_le (Prm.riskTolerance_pos j) hj_le
  rw [caraAlphaMax_def] at hα
  have hle_max : δmax * α ≤ ((n : ℝ) * σ ^ 2) / 2 := by
    have heq : δmax * (((n : ℝ) * σ ^ 2) / (2 * δmax)) = ((n : ℝ) * σ ^ 2) / 2 := by
      field_simp [hmax_pos.ne']
    exact (mul_le_mul_of_nonneg_left hα hmax_pos.le).trans_eq heq
  rcases le_or_gt 0 α with hα0 | hα0
  · exact (mul_le_mul_of_nonneg_right hj_le hα0).trans hle_max
  · exact (mul_nonpos_of_nonneg_of_nonpos (Prm.riskTolerance_pos j).le hα0.le).trans
      (by positivity)

/-- For `σ ≠ 0` and `α ≤ α_max`, the denominator factor `n * σ^2 - δ_j * α` is strictly
positive (in fact at least `n * σ^2 / 2`). -/
theorem sub_riskTolerance_mul_pos (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) (j : Fin n) :
    0 < (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnsq : 0 < (n : ℝ) * σ ^ 2 := mul_pos hn' (sq_pos_of_ne_zero hσ)
  linarith [riskTolerance_mul_le_half n hn σ Prm hα j]

/-- For `α < α_max`, every quadratic-denominator factor `n * σ^2 - 2 * δ_j * α` is strictly
positive. -/
theorem sub_two_mul_riskTolerance_mul_pos (n : ℕ) (hn : 0 < n) (σ : ℝ)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α < caraAlphaMax n hn σ Prm) (j : Fin n) :
    0 < (n : ℝ) * σ ^ 2 - 2 * Prm.riskTolerance j * α := by
  let δmax := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Prm.riskTolerance
  have hj_le : Prm.riskTolerance j ≤ δmax := Finset.le_sup' Prm.riskTolerance (Finset.mem_univ j)
  have hmax_pos : 0 < δmax := lt_of_lt_of_le (Prm.riskTolerance_pos j) hj_le
  rw [caraAlphaMax_def] at hα
  rcases le_or_gt 0 α with hα0 | hα0
  · have hlt_max : 2 * δmax * α < (n : ℝ) * σ ^ 2 := by
      have heq : 2 * δmax * (((n : ℝ) * σ ^ 2) / (2 * δmax)) = (n : ℝ) * σ ^ 2 := by
        field_simp [hmax_pos.ne']
      linarith [(mul_lt_mul_of_pos_left hα (by positivity : 0 < 2 * δmax)).trans_eq heq]
    have hle : 2 * Prm.riskTolerance j * α ≤ 2 * δmax * α :=
      mul_le_mul_of_nonneg_right (by linarith) hα0
    linarith
  · have hneg : 2 * Prm.riskTolerance j * α < 0 :=
      mul_neg_of_pos_of_neg (mul_pos two_pos (Prm.riskTolerance_pos j)) hα0
    have hnsq : (0 : ℝ) ≤ (n : ℝ) * σ ^ 2 := by positivity
    linarith

/-- Equivalence between `α < caraAlphaMax n hn σ Prm` and the uniform positivity condition
`∀ j, 0 < n * σ^2 - 2 * δ_j * α`. -/
theorem lt_caraAlphaMax_iff (n : ℕ) (hn : 0 < n) (σ : ℝ) (Prm : RelativeInvestorParams n)
    (α : ℝ) :
    α < caraAlphaMax n hn σ Prm ↔
      ∀ j : Fin n, 0 < (n : ℝ) * σ ^ 2 - 2 * Prm.riskTolerance j * α := by
  refine ⟨fun h j ↦ sub_two_mul_riskTolerance_mul_pos n hn σ Prm h j, fun h ↦ ?_⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Prm.riskTolerance
  have h2δ : 0 < 2 * Prm.riskTolerance j₀ := mul_pos two_pos (Prm.riskTolerance_pos j₀)
  rw [caraAlphaMax_def, hj₀]
  exact (lt_div_iff₀' h2δ).mpr (by linarith [h j₀])

private lemma caraHatS_term_hasDerivAt (n : ℕ) (hn : 0 < n) (σ : ℝ)
    (Prm : RelativeInvestorParams n) (j : Fin n) {α : ℝ}
    (hden : (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α ≠ 0) :
    HasDerivAt
      (fun x ↦ ((n : ℝ) * x * Prm.riskTolerance j) /
        (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * x)))
      (((n : ℝ) ^ 2 * σ ^ 2 * Prm.riskTolerance j) /
        (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) ^ 2))
      α := by
  have hθ : (n : ℝ) + Prm.concernWeight j ≠ 0 := agent_denom_ne_zero hn Prm j
  have hnum : HasDerivAt (fun x ↦ (n : ℝ) * x * Prm.riskTolerance j)
      ((n : ℝ) * Prm.riskTolerance j) α := by
    simpa using ((hasDerivAt_id α).const_mul (n : ℝ)).mul_const (Prm.riskTolerance j)
  have hsub : HasDerivAt (fun x ↦ (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * x)
      (-Prm.riskTolerance j) α := by
    simpa using ((hasDerivAt_id α).const_mul (Prm.riskTolerance j)).const_sub ((n : ℝ) * σ ^ 2)
  have hdiv := hnum.div (hsub.const_mul ((n : ℝ) + Prm.concernWeight j)) (mul_ne_zero hθ hden)
  convert hdiv using 1
  field_simp [hθ, hden]
  ring

private lemma caraHatS_hasDerivAt_of_ne_zero (n : ℕ) (hn : 0 < n) (σ : ℝ)
    (Prm : RelativeInvestorParams n) {α : ℝ}
    (hden : ∀ j, (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α ≠ 0) :
    HasDerivAt (caraHatS n σ Prm)
      (∑ j : Fin n, ((n : ℝ) ^ 2 * σ ^ 2 * Prm.riskTolerance j) /
        (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) ^ 2))
      α := by
  have heq : caraHatS n σ Prm = fun x ↦
      (∑ j : Fin n, ((n : ℝ) * x * Prm.riskTolerance j) /
        (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * x))) +
        caraHatTheta Prm :=
    funext fun x ↦ caraHatS_def n σ Prm x
  rw [heq]
  exact (HasDerivAt.fun_sum fun j _ ↦
    caraHatS_term_hasDerivAt n hn σ Prm j (hden j)).add_const (caraHatTheta Prm)

/-- Derivative of `caraHatS n σ Prm` at any `α ≤ α_max` (whenever `n ≥ 1`, `σ ≠ 0`). -/
theorem caraHatS_hasDerivAt (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    HasDerivAt (caraHatS n σ Prm)
      (∑ j : Fin n, ((n : ℝ) ^ 2 * σ ^ 2 * Prm.riskTolerance j) /
        (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) ^ 2))
      α :=
  caraHatS_hasDerivAt_of_ne_zero n hn σ Prm fun j ↦
    (sub_riskTolerance_mul_pos n hn hσ Prm hα j).ne'

/-- The derivative sum of `caraHatS` is strictly positive for all `α ≤ α_max`. -/
theorem caraHatS_deriv_pos (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    0 < ∑ j : Fin n, ((n : ℝ) ^ 2 * σ ^ 2 * Prm.riskTolerance j) /
      (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) ^ 2) := by
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : 0 < Prm.riskTolerance j := Prm.riskTolerance_pos j
  have hθ : 0 < (n : ℝ) + Prm.concernWeight j := agent_denom_pos hn Prm j
  have hden : 0 < (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α :=
    sub_riskTolerance_mul_pos n hn hσ Prm hα j
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  positivity

/-- For `n ≥ 1` and `σ ≠ 0`, `caraHatS n σ Prm` is continuous on `(-∞, α_max]`. -/
theorem caraHatS_continuousOn (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    ContinuousOn (caraHatS n σ Prm) (Set.Iic (caraAlphaMax n hn σ Prm)) :=
  fun _ hα ↦ (caraHatS_hasDerivAt n hn hσ Prm hα).continuousAt.continuousWithinAt

/-- For `n ≥ 1` and `σ ≠ 0`, `caraHatS n σ Prm` is strictly increasing on `(-∞, α_max]`. -/
theorem caraHatS_strictMonoOn (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    StrictMonoOn (caraHatS n σ Prm) (Set.Iic (caraAlphaMax n hn σ Prm)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (caraHatS_continuousOn n hn hσ Prm) fun x hx ↦ ?_
  rw [(caraHatS_hasDerivAt n hn hσ Prm (interior_subset hx)).deriv]
  exact caraHatS_deriv_pos n hn hσ Prm (interior_subset hx)

/-- When `n ≥ 2` and `σ ≠ 0`, `1 < caraHatS n σ Prm α_max`. -/
theorem one_lt_caraHatS_alphaMax (n : ℕ) (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    1 < caraHatS n σ Prm (caraAlphaMax n (by omega) σ Prm) := by
  have hn1 : 0 < n := by omega
  let αmax := caraAlphaMax n hn1 σ Prm
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ Prm.riskTolerance
  have hαmax_eq : αmax = ((n : ℝ) * σ ^ 2) / (2 * Prm.riskTolerance j₀) := by
    dsimp [αmax]
    rw [caraAlphaMax_def, hj₀]
  rw [caraHatS_def, caraHatTheta_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  conv_rhs =>
    arg 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hj₀_sum :
      ((n : ℝ) * αmax * Prm.riskTolerance j₀) /
          (((n : ℝ) + Prm.concernWeight j₀) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j₀ * αmax)) +
        Prm.concernWeight j₀ / ((n : ℝ) + Prm.concernWeight j₀) = 1 := by
    have hθ : (n : ℝ) + Prm.concernWeight j₀ ≠ 0 := agent_denom_ne_zero hn1 Prm j₀
    have hδ : Prm.riskTolerance j₀ ≠ 0 := (Prm.riskTolerance_pos j₀).ne'
    have hden : (n : ℝ) * σ ^ 2 - Prm.riskTolerance j₀ * αmax ≠ 0 :=
      (sub_riskTolerance_mul_pos n hn1 hσ Prm le_rfl j₀).ne'
    rw [hαmax_eq] at hden ⊢
    field_simp [hθ, hδ, hden]
    ring
  have herase_ne : (Finset.univ.erase j₀ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]; omega)
  have hpos_rest : 0 < ∑ j ∈ Finset.univ.erase j₀,
      ((n : ℝ) * αmax * Prm.riskTolerance j) /
        (((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * αmax)) := by
    refine Finset.sum_pos (fun j _ ↦ ?_) herase_ne
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hαpos : 0 < αmax := caraAlphaMax_pos n hn1 hσ Prm
    have hδ : 0 < Prm.riskTolerance j := Prm.riskTolerance_pos j
    have hθ : 0 < (n : ℝ) + Prm.concernWeight j := agent_denom_pos hn1 Prm j
    have hden : 0 < (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * αmax :=
      sub_riskTolerance_mul_pos n hn1 hσ Prm le_rfl j
    positivity
  have hnonneg_rest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀,
      Prm.concernWeight j / ((n : ℝ) + Prm.concernWeight j) :=
    Finset.sum_nonneg fun j _ ↦
      div_nonneg (Prm.concernWeight_nonneg j) (agent_denom_pos hn1 Prm j).le
  linarith

/-- In the single-agent boundary case `n = 1`, `caraHatS` equals `1` at `α_max`. -/
theorem caraHatS_alphaMax_of_one {σ : ℝ} (hσ : σ ≠ 0) (Prm : RelativeInvestorParams 1) :
    caraHatS 1 σ Prm (caraAlphaMax 1 zero_lt_one σ Prm) = 1 := by
  have hden0 : σ ^ 2 - Prm.riskTolerance 0 * caraAlphaMax 1 zero_lt_one σ Prm ≠ 0 := by
    simpa using (sub_riskTolerance_mul_pos 1 zero_lt_one hσ Prm le_rfl 0).ne'
  have hθ0 : (1 : ℝ) + Prm.concernWeight 0 ≠ 0 := by
    simpa using agent_denom_ne_zero zero_lt_one Prm 0
  have hδ0 : Prm.riskTolerance 0 ≠ 0 := (Prm.riskTolerance_pos 0).ne'
  have hmax : caraAlphaMax 1 zero_lt_one σ Prm = σ ^ 2 / (2 * Prm.riskTolerance 0) := by
    rw [caraAlphaMax_def]
    have hsup : Finset.univ.sup' ⟨⟨0, zero_lt_one⟩, Finset.mem_univ _⟩ Prm.riskTolerance =
        Prm.riskTolerance 0 := by
      refine le_antisymm ?_ (Finset.le_sup' Prm.riskTolerance (Finset.mem_univ _))
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j
      exact le_rfl
    rw [hsup]
    ring
  rw [caraHatS_def, caraHatTheta_def, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Nat.cast_one, one_mul]
  rw [hmax] at hden0 ⊢
  field_simp [hθ0, hδ0, hden0]
  ring

/-- In the single-agent boundary case `n = 1`, `caraHatS < 1` on `(-∞, α_max)`. -/
theorem caraHatS_lt_one_of_one {n : ℕ} (hn : n = 1) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α < caraAlphaMax n (by omega) σ Prm) :
    caraHatS n σ Prm α < 1 := by
  subst hn
  have hlt := caraHatS_strictMonoOn 1 zero_lt_one hσ Prm hα.le
    (le_rfl : caraAlphaMax 1 zero_lt_one σ Prm ≤ _) hα
  rwa [caraHatS_alphaMax_of_one hσ Prm] at hlt

end HatThetaAndHatS

/-! ### 2. Unique Critical Price-Impact Parameter `caraCriticalAlpha` -/

section CriticalAlpha

/-- Existence and uniqueness of the critical price-impact parameter `α₀ ∈ (0, α_max)` satisfying
`caraHatS n σ Prm α₀ = 1` when `n ≥ 2` and `σ ≠ 0`. -/
theorem existsUnique_caraCriticalAlpha (n : ℕ) (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    ∃! α₀, α₀ ∈ Set.Ioo 0 (caraAlphaMax n (by omega) σ Prm) ∧ caraHatS n σ Prm α₀ = 1 := by
  have hn1 : 0 < n := by omega
  have hmax_pos : 0 < caraAlphaMax n hn1 σ Prm := caraAlphaMax_pos n hn1 hσ Prm
  have hcont : ContinuousOn (caraHatS n σ Prm) (Set.Icc 0 (caraAlphaMax n hn1 σ Prm)) :=
    (caraHatS_continuousOn n hn1 hσ Prm).mono Set.Icc_subset_Iic_self
  have h0 : caraHatS n σ Prm 0 < 1 := by
    rw [caraHatS_zero]
    exact caraHatTheta_lt_one hn1 Prm
  have h1 : 1 < caraHatS n σ Prm (caraAlphaMax n hn1 σ Prm) :=
    one_lt_caraHatS_alphaMax n hn hσ Prm
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := intermediate_value_Ioo hmax_pos.le hcont ⟨h0, h1⟩
  refine ⟨α₀, ⟨hα₀_mem, hα₀_eq⟩, fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
  exact (caraHatS_strictMonoOn n hn1 hσ Prm).injOn hβ_mem.2.le hα₀_mem.2.le
    (hβ_eq.trans hα₀_eq.symm)

/-- The unique critical price-impact threshold `α₀ ∈ (0, α_max)` solving `caraHatS = 1`. -/
def caraCriticalAlpha (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) : ℝ :=
  Classical.choose (existsUnique_caraCriticalAlpha n hn hσ Prm).exists

/-- Specification of `caraCriticalAlpha`: it lies in `(0, α_max)` and solves `caraHatS = 1`. -/
theorem caraCriticalAlpha_spec (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    caraCriticalAlpha n hn σ hσ Prm ∈ Set.Ioo 0 (caraAlphaMax n (by omega) σ Prm) ∧
      caraHatS n σ Prm (caraCriticalAlpha n hn σ hσ Prm) = 1 :=
  Classical.choose_spec (existsUnique_caraCriticalAlpha n hn hσ Prm).exists

/-- Positivity of `caraCriticalAlpha`. -/
theorem caraCriticalAlpha_pos (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) : 0 < caraCriticalAlpha n hn σ hσ Prm :=
  (caraCriticalAlpha_spec n hn σ hσ Prm).1.1

/-- Strict upper bound `caraCriticalAlpha < α_max`. -/
theorem caraCriticalAlpha_lt_alphaMax (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    caraCriticalAlpha n hn σ hσ Prm < caraAlphaMax n (by omega) σ Prm :=
  (caraCriticalAlpha_spec n hn σ hσ Prm).1.2

/-- Evaluation `caraHatS n σ Prm (caraCriticalAlpha n hn σ hσ Prm) = 1`. -/
@[simp]
theorem caraHatS_caraCriticalAlpha (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) :
    caraHatS n σ Prm (caraCriticalAlpha n hn σ hσ Prm) = 1 :=
  (caraCriticalAlpha_spec n hn σ hσ Prm).2

/-- Uniqueness characterization of `caraCriticalAlpha` on `(-∞, α_max]`. -/
theorem caraCriticalAlpha_eq_of (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ}
    (hα : α ≤ caraAlphaMax n (by omega) σ Prm) (hs : caraHatS n σ Prm α = 1) :
    α = caraCriticalAlpha n hn σ hσ Prm :=
  (caraHatS_strictMonoOn n (by omega) hσ Prm).injOn hα
    (caraCriticalAlpha_lt_alphaMax n hn σ hσ Prm).le
    (hs.trans (caraHatS_caraCriticalAlpha n hn σ hσ Prm).symm)

/-- On `(-∞, α_max]`, `caraHatS < 1` if and only if `α < caraCriticalAlpha`. -/
theorem caraHatS_lt_one_iff (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n (by omega) σ Prm) :
    caraHatS n σ Prm α < 1 ↔ α < caraCriticalAlpha n hn σ hσ Prm := by
  have hle : caraCriticalAlpha n hn σ hσ Prm ≤ caraAlphaMax n (by omega) σ Prm :=
    (caraCriticalAlpha_lt_alphaMax n hn σ hσ Prm).le
  rw [← caraHatS_caraCriticalAlpha n hn σ hσ Prm]
  exact (caraHatS_strictMonoOn n (by omega) hσ Prm).lt_iff_lt hα hle

/-- On `(-∞, α_max]`, `1 < caraHatS` if and only if `caraCriticalAlpha < α`. -/
theorem one_lt_caraHatS_iff (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n (by omega) σ Prm) :
    1 < caraHatS n σ Prm α ↔ caraCriticalAlpha n hn σ hσ Prm < α := by
  have hle : caraCriticalAlpha n hn σ hσ Prm ≤ caraAlphaMax n (by omega) σ Prm :=
    (caraCriticalAlpha_lt_alphaMax n hn σ hσ Prm).le
  rw [← caraHatS_caraCriticalAlpha n hn σ hσ Prm]
  exact (caraHatS_strictMonoOn n (by omega) hσ Prm).lt_iff_lt hle hα

/-- Reformulation of `caraEquilibriumExistsCond M Prm` as `caraHatS ≠ 1`. -/
theorem caraEquilibriumExistsCond_iff_hatS_ne_one {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    caraEquilibriumExistsCond M Prm ↔
      caraHatS M.numAgents M.volatility Prm M.impact ≠ 1 := by
  rw [caraEquilibriumExistsCond_iff, caraHatS_def]
  constructor <;> intro h heq <;> exact h (by linarith)

/-- Under `2 ≤ M.numAgents` and `M.impact < α_max`, the CARA equilibrium nondegeneracy condition
holds if and only if `M.impact ≠ caraCriticalAlpha`. -/
theorem caraEquilibriumExistsCond_iff_ne_criticalAlpha {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) :
    caraEquilibriumExistsCond M Prm ↔
      M.impact ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm := by
  rw [caraEquilibriumExistsCond_iff_hatS_ne_one]
  refine not_congr ⟨fun hs ↦ ?_, fun heq ↦ ?_⟩
  · exact caraCriticalAlpha_eq_of M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le hs
  · rw [heq]
    exact caraHatS_caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm

end CriticalAlpha

/-! ### 3. Optimal Strategy Representation, Sign, Derivative, and Monotonicity -/

section OptimalStrategySensitivity

/-- Individual linear-response coefficient `a_j(α) = n^2 δ_j μ / ((n + θ_j)(n σ^2 - δ_j α))`
appearing in the normalized CARA equilibrium representation. -/
def caraA {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (α : ℝ) (j : Fin M.numAgents) : ℝ :=
  ((M.numAgents : ℝ) ^ 2 * Prm.riskTolerance j * M.drift) /
    (((M.numAgents : ℝ) + Prm.concernWeight j) *
      ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α))

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraA`. -/
theorem caraA_def {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (α : ℝ) (j : Fin M.numAgents) :
    caraA M Prm α j = ((M.numAgents : ℝ) ^ 2 * Prm.riskTolerance j * M.drift) /
      (((M.numAgents : ℝ) + Prm.concernWeight j) *
        ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α)) := rfl

/-- Sum `A(α) = ∑_{j=1}^n a_j(α)` of individual linear-response coefficients. -/
def caraASum {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (α : ℝ) : ℝ :=
  ∑ j : Fin M.numAgents, caraA M Prm α j

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraASum`. -/
theorem caraASum_def {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (α : ℝ) :
    caraASum M Prm α = ∑ j : Fin M.numAgents, caraA M Prm α j := rfl

/-- Positivity of `caraA` whenever `α ≤ α_max`. -/
theorem caraA_pos {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) {α : ℝ}
    (hα : α ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) (j : Fin M.numAgents) :
    0 < caraA M Prm α j := by
  rw [caraA_def]
  have hn : (0 : ℝ) < M.numAgents := M.numAgents_coe_pos
  have hδ : 0 < Prm.riskTolerance j := Prm.riskTolerance_pos j
  have hμ : 0 < M.drift := M.drift_pos
  have hθ : 0 < (M.numAgents : ℝ) + Prm.concernWeight j := agent_denom_pos M.numAgents_pos Prm j
  have hden : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α :=
    sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm hα j
  positivity

/-- Positivity of `caraASum` whenever `α ≤ α_max`. -/
theorem caraASum_pos {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) {α : ℝ}
    (hα : α ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) :
    0 < caraASum M Prm α := by
  rw [caraASum_def]
  exact Finset.sum_pos (fun j _ ↦ caraA_pos M Prm hα j) ⟨M.agentZero, Finset.mem_univ _⟩

private lemma caraS_mul_caraA_eq {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (α : ℝ) (i k : Fin M.numAgents) :
    (((M.numAgents : ℝ) * α * Prm.riskTolerance i) /
        (((M.numAgents : ℝ) + Prm.concernWeight i) *
          ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance i * α))) *
        caraA M Prm α k =
      caraA M Prm α i *
        (((M.numAgents : ℝ) * α * Prm.riskTolerance k) /
          (((M.numAgents : ℝ) + Prm.concernWeight k) *
            ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance k * α))) := by
  rw [caraA_def, caraA_def]
  simp only [div_mul_div_comm]
  congr 1; ring

/-- Normalized rational representation of `caraOptimalStrategy` after canceling the cross terms
`s_i A - a_i ∑ s_k = 0`. -/
theorem caraOptimalStrategy_eq_div {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0)
    (hs : caraHatS M.numAgents M.volatility Prm M.impact ≠ 1) :
    caraOptimalStrategy M Prm i =
      (caraA M Prm M.impact i * (1 - caraHatTheta Prm) +
        (Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i)) *
          caraASum M Prm M.impact) /
        (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
  let s : Fin M.numAgents → ℝ := fun j ↦
    ((M.numAgents : ℝ) * M.impact * Prm.riskTolerance j) /
      (((M.numAgents : ℝ) + Prm.concernWeight j) *
        ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))
  have hs_hat : caraHatS M.numAgents M.volatility Prm M.impact = (∑ j, s j) + caraHatTheta Prm := by
    rw [caraHatS_def]
  have hdenom_eq : 1 - caraHatTheta Prm - ∑ j, s j =
      1 - caraHatS M.numAgents M.volatility Prm M.impact := by
    rw [hs_hat]
    ring
  have hsumFirst :
      (∑ j : Fin M.numAgents,
          ((M.numAgents : ℝ) / ((M.numAgents : ℝ) + Prm.concernWeight j)) *
            (((M.numAgents : ℝ) * Prm.riskTolerance j) /
              ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) *
            M.drift) = caraASum M Prm M.impact := by
    rw [caraASum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [caraA_def]
    field_simp [agent_denom_ne_zero M.numAgents_pos Prm j, hden j]
  have hlead :
      ((M.numAgents : ℝ) / ((M.numAgents : ℝ) + Prm.concernWeight i)) *
        (((M.numAgents : ℝ) * Prm.riskTolerance i * M.drift) /
          ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance i * M.impact)) =
        caraA M Prm M.impact i := by
    rw [caraA_def]
    field_simp [agent_denom_ne_zero M.numAgents_pos Prm i, hden i]
  have hcross : s i * caraASum M Prm M.impact = caraA M Prm M.impact i * ∑ k, s k := by
    rw [caraASum_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ caraS_mul_caraA_eq M Prm M.impact i k
  have h1ms : 1 - caraHatS M.numAgents M.volatility Prm M.impact ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [caraOptimalStrategy_def]
  dsimp only
  rw [hlead, hsumFirst, hdenom_eq]
  change caraA M Prm M.impact i +
      (Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i) + s i) *
        (caraASum M Prm M.impact / (1 - caraHatS M.numAgents M.volatility Prm M.impact)) =
    (caraA M Prm M.impact i * (1 - caraHatTheta Prm) +
      (Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i)) *
        caraASum M Prm M.impact) /
      (1 - caraHatS M.numAgents M.volatility Prm M.impact)
  field_simp [h1ms]
  rw [hs_hat]
  linear_combination hcross

private lemma caraOptimalStrategy_num_pos {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) {α : ℝ}
    (hα : α ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) :
    0 < caraA M Prm α i * (1 - caraHatTheta Prm) +
      (Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i)) * caraASum M Prm α := by
  have ha : 0 < caraA M Prm α i := caraA_pos M Prm hα i
  have hθ : 0 < 1 - caraHatTheta Prm := sub_pos.mpr (caraHatTheta_lt_one M.numAgents_pos Prm)
  have hq : 0 ≤ Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i) :=
    div_nonneg (Prm.concernWeight_nonneg i) (agent_denom_pos M.numAgents_pos Prm i).le
  exact add_pos_of_pos_of_nonneg (mul_pos ha hθ) (mul_nonneg hq (caraASum_pos M Prm hα).le)

private lemma caraOptimalStrategy_eq_div_of_ne {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : M.impact ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
    (i : Fin M.numAgents) :
    caraOptimalStrategy M Prm i =
      (caraA M Prm M.impact i * (1 - caraHatTheta Prm) +
        (Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i)) *
          caraASum M Prm M.impact) /
        (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα.le j).ne'
  have hs : caraHatS M.numAgents M.volatility Prm M.impact ≠ 1 := by
    rw [← caraEquilibriumExistsCond_iff_hatS_ne_one]
    exact (caraEquilibriumExistsCond_iff_ne_criticalAlpha M hn Prm hα).mpr hne
  exact caraOptimalStrategy_eq_div M Prm i hden hs

/-- For `2 ≤ M.numAgents`, `M.impact < α_max`, and `M.impact ≠ α₀`, agent `i`'s equilibrium
investment is strictly positive if and only if `M.impact < α₀`. -/
theorem caraOptimalStrategy_pos_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : M.impact ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
    (i : Fin M.numAgents) :
    0 < caraOptimalStrategy M Prm i ↔
      M.impact < caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm := by
  rw [caraOptimalStrategy_eq_div_of_ne M hn Prm hα hne i,
    div_pos_iff_of_pos_left (caraOptimalStrategy_num_pos M Prm i hα.le), sub_pos]
  exact caraHatS_lt_one_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le

/-- For `2 ≤ M.numAgents`, `M.impact < α_max`, and `M.impact ≠ α₀`, agent `i`'s equilibrium
investment is strictly negative if and only if `α₀ < M.impact`. -/
theorem caraOptimalStrategy_neg_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : M.impact ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
    (i : Fin M.numAgents) :
    caraOptimalStrategy M Prm i < 0 ↔
      caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm < M.impact := by
  rw [caraOptimalStrategy_eq_div_of_ne M hn Prm hα hne i, div_neg_iff]
  have hnum := caraOptimalStrategy_num_pos M Prm i hα.le
  constructor
  · rintro (⟨_, hden_neg⟩ | ⟨hnum_neg, _⟩)
    · rw [sub_neg] at hden_neg
      exact (one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le).mp
        hden_neg
    · linarith
  · intro hlt
    refine Or.inl ⟨hnum, sub_neg.mpr ?_⟩
    exact (one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le).mpr hlt

private lemma caraA_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (j : Fin M.numAgents) {α : ℝ}
    (hden : (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α ≠ 0) :
    HasDerivAt (fun x ↦ caraA M Prm x j)
      (((M.numAgents : ℝ) ^ 2 * Prm.riskTolerance j ^ 2 * M.drift) /
        (((M.numAgents : ℝ) + Prm.concernWeight j) *
          ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α) ^ 2))
      α := by
  have hθ : (M.numAgents : ℝ) + Prm.concernWeight j ≠ 0 :=
    agent_denom_ne_zero M.numAgents_pos Prm j
  have heq : (fun x ↦ caraA M Prm x j) = fun x ↦
      (((M.numAgents : ℝ) ^ 2 * Prm.riskTolerance j * M.drift) /
        ((M.numAgents : ℝ) + Prm.concernWeight j)) /
        ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * x) := by
    ext x
    rw [caraA_def]
    by_cases hdx : (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * x = 0
    · simp [hdx]
    · field_simp [hθ, hdx]
  rw [heq]
  have hlin : HasDerivAt (fun x ↦ (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * x)
      (-Prm.riskTolerance j) α := by
    simpa using ((hasDerivAt_id α).const_mul (Prm.riskTolerance j)).const_sub
      ((M.numAgents : ℝ) * M.volatility ^ 2)
  have hdiv := (hasDerivAt_const α
    (((M.numAgents : ℝ) ^ 2 * Prm.riskTolerance j * M.drift) /
      ((M.numAgents : ℝ) + Prm.concernWeight j))).div hlin hden
  convert hdiv using 1
  field_simp [hθ, hden]
  ring

private lemma caraOptimalStrategy_eventuallyEq_div {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    {α : ℝ}
    (hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α ≠ 0)
    (hs : caraHatS M.numAgents M.volatility Prm α ≠ 1) :
    (fun x ↦ caraOptimalStrategy { M with impact := x } Prm i) =ᶠ[𝓝 α]
      (fun x ↦
        (caraA M Prm x i * (1 - caraHatTheta Prm) +
          (Prm.concernWeight i / ((M.numAgents : ℝ) + Prm.concernWeight i)) * caraASum M Prm x) /
          (1 - caraHatS M.numAgents M.volatility Prm x)) := by
  have hall_den_ev : ∀ᶠ x in 𝓝 α,
      ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * x ≠ 0 := by
    refine eventually_all.mpr fun j ↦ ?_
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne
      (hden j)
  have hs_cont : ContinuousAt (caraHatS M.numAgents M.volatility Prm) α :=
    (caraHatS_hasDerivAt_of_ne_zero M.numAgents M.numAgents_pos M.volatility Prm hden).continuousAt
  filter_upwards [hall_den_ev, hs_cont.eventually_ne hs] with x hxden hxs
  exact caraOptimalStrategy_eq_div { M with impact := x } Prm i hxden hxs

/-- Explicit quotient-rule derivative of `α ↦ caraOptimalStrategy { M with impact := α } Prm i` at
any `α` where the denominators `n σ^2 - δ_j α` are nonzero and `caraHatS ≠ 1`. -/
theorem caraOptimalStrategy_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) {α : ℝ}
    (hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α ≠ 0)
    (hs : caraHatS M.numAgents M.volatility Prm α ≠ 1) :
    let n : ℝ := M.numAgents
    let a' (j : Fin M.numAgents) : ℝ :=
      (n ^ 2 * Prm.riskTolerance j ^ 2 * M.drift) /
        ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * α) ^ 2)
    let num := caraA M Prm α i * (1 - caraHatTheta Prm) +
      (Prm.concernWeight i / (n + Prm.concernWeight i)) * caraASum M Prm α
    let num' := a' i * (1 - caraHatTheta Prm) +
      (Prm.concernWeight i / (n + Prm.concernWeight i)) * ∑ j : Fin M.numAgents, a' j
    let den := 1 - caraHatS M.numAgents M.volatility Prm α
    let den' := -∑ j : Fin M.numAgents, (n ^ 2 * M.volatility ^ 2 * Prm.riskTolerance j) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * α) ^ 2)
    HasDerivAt (fun x ↦ caraOptimalStrategy { M with impact := x } Prm i)
      ((num' * den - num * den') / den ^ 2) α := by
  intro n a' num num' den den'
  have ha_sum : HasDerivAt (caraASum M Prm) (∑ j : Fin M.numAgents, a' j) α := by
    have heq : caraASum M Prm = fun x ↦ ∑ j : Fin M.numAgents, caraA M Prm x j :=
      funext fun x ↦ caraASum_def M Prm x
    rw [heq]
    exact HasDerivAt.fun_sum fun j _ ↦ caraA_hasDerivAt M Prm j (hden j)
  have hnum : HasDerivAt
      (fun x ↦ caraA M Prm x i * (1 - caraHatTheta Prm) +
        (Prm.concernWeight i / (n + Prm.concernWeight i)) * caraASum M Prm x)
      num' α :=
    ((caraA_hasDerivAt M Prm i (hden i)).mul_const (1 - caraHatTheta Prm)).add
      (ha_sum.const_mul (Prm.concernWeight i / (n + Prm.concernWeight i)))
  have hden_deriv : HasDerivAt (fun x ↦ 1 - caraHatS M.numAgents M.volatility Prm x) den' α :=
    (caraHatS_hasDerivAt_of_ne_zero M.numAgents M.numAgents_pos M.volatility Prm hden).const_sub 1
  exact (hnum.div hden_deriv (sub_ne_zero.mpr hs.symm)).congr_of_eventuallyEq
    (caraOptimalStrategy_eventuallyEq_div M Prm i hden hs)

private lemma caraCross_deriv_pos {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) {α : ℝ}
    (hα : α < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (j k : Fin M.numAgents) :
    let n : ℝ := M.numAgents
    let a' (r : Fin M.numAgents) : ℝ :=
      (n ^ 2 * Prm.riskTolerance r ^ 2 * M.drift) /
        ((n + Prm.concernWeight r) * (n * M.volatility ^ 2 - Prm.riskTolerance r * α) ^ 2)
    let s (r : Fin M.numAgents) : ℝ :=
      (n * α * Prm.riskTolerance r) /
        ((n + Prm.concernWeight r) * (n * M.volatility ^ 2 - Prm.riskTolerance r * α))
    let s' (r : Fin M.numAgents) : ℝ :=
      (n ^ 2 * M.volatility ^ 2 * Prm.riskTolerance r) /
        ((n + Prm.concernWeight r) * (n * M.volatility ^ 2 - Prm.riskTolerance r * α) ^ 2)
    0 < caraA M Prm α j * s' k - a' j * s k := by
  intro n a' s s'
  have hn_pos : (0 : ℝ) < M.numAgents := M.numAgents_coe_pos
  have hσ2_pos : 0 < M.volatility ^ 2 := sq_pos_of_ne_zero M.volatility_ne_zero
  have hμ_pos : 0 < M.drift := M.drift_pos
  have hδj_pos : 0 < Prm.riskTolerance j := Prm.riskTolerance_pos j
  have hδk_pos : 0 < Prm.riskTolerance k := Prm.riskTolerance_pos k
  have hθj_pos : 0 < (M.numAgents : ℝ) + Prm.concernWeight j :=
    agent_denom_pos M.numAgents_pos Prm j
  have hθk_pos : 0 < (M.numAgents : ℝ) + Prm.concernWeight k :=
    agent_denom_pos M.numAgents_pos Prm k
  have hdj_pos : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α :=
    sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm hα.le j
  have hdk_pos : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance k * α :=
    sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm hα.le k
  have h2j_pos : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 - 2 * Prm.riskTolerance j * α :=
    sub_two_mul_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility Prm hα j
  have hfac :
      caraA M Prm α j * s' k - a' j * s k =
        (((M.numAgents : ℝ) ^ 3 * Prm.riskTolerance j * Prm.riskTolerance k * M.drift) /
          (((M.numAgents : ℝ) + Prm.concernWeight j) * ((M.numAgents : ℝ) + Prm.concernWeight k) *
            ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α) ^ 2 *
            ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance k * α) ^ 2)) *
          ((M.numAgents : ℝ) * M.volatility ^ 2 *
              ((M.numAgents : ℝ) * M.volatility ^ 2 - 2 * Prm.riskTolerance j * α) +
            Prm.riskTolerance j * Prm.riskTolerance k * α ^ 2) := by
    rw [caraA_def]
    dsimp only [n, a', s, s']
    field_simp [hθj_pos.ne', hθk_pos.ne', hdj_pos.ne', hdk_pos.ne']
    ring
  rw [hfac]
  have hquad : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 *
        ((M.numAgents : ℝ) * M.volatility ^ 2 - 2 * Prm.riskTolerance j * α) +
      Prm.riskTolerance j * Prm.riskTolerance k * α ^ 2 := by
    have h1 : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 *
        ((M.numAgents : ℝ) * M.volatility ^ 2 - 2 * Prm.riskTolerance j * α) :=
      mul_pos (mul_pos hn_pos hσ2_pos) h2j_pos
    have h2 : 0 ≤ Prm.riskTolerance j * Prm.riskTolerance k * α ^ 2 := by positivity
    linarith
  positivity

/-- At every `α < α_max` with `caraHatS ≠ 1`, the derivative of the optimal CARA strategy with
respect to `α` is strictly positive. -/
theorem caraOptimalStrategy_deriv_pos {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) {α : ℝ}
    (hα : α < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hs : caraHatS M.numAgents M.volatility Prm α ≠ 1) :
    0 < deriv (fun x ↦ caraOptimalStrategy { M with impact := x } Prm i) α := by
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα.le j).ne'
  rw [(caraOptimalStrategy_hasDerivAt M Prm i hden hs).deriv]
  dsimp only
  let n : ℝ := M.numAgents
  let a' (j : Fin M.numAgents) : ℝ :=
    (n ^ 2 * Prm.riskTolerance j ^ 2 * M.drift) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * α) ^ 2)
  let s (j : Fin M.numAgents) : ℝ :=
    (n * α * Prm.riskTolerance j) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * α))
  let s' (j : Fin M.numAgents) : ℝ :=
    (n ^ 2 * M.volatility ^ 2 * Prm.riskTolerance j) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * α) ^ 2)
  refine div_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.symm))
  have hs_hat : caraHatS M.numAgents M.volatility Prm α = (∑ k, s k) + caraHatTheta Prm := by
    rw [caraHatS_def]
  let T := 1 - caraHatTheta Prm
  have h1 : a' i * T * (T - ∑ k, s k) + caraA M Prm α i * T * ∑ k, s' k =
      T ^ 2 * a' i + T * ∑ k, (caraA M Prm α i * s' k - a' i * s k) := by
    simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    have hsub1 : (∑ k, a' i * T * s k) = ∑ k, T * (a' i * s k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hsub2 : (∑ k, caraA M Prm α i * T * s' k) = ∑ k, T * (caraA M Prm α i * s' k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub1, hsub2]
    ring
  have hA : (∑ j, a' j) * ∑ k, s k = ∑ j, ∑ k, a' j * s k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hB : (∑ j, caraA M Prm α j) * ∑ k, s' k = ∑ j, ∑ k, caraA M Prm α j * s' k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hC : ∑ j, ∑ k, (caraA M Prm α j * s' k - a' j * s k) =
      (∑ j, ∑ k, caraA M Prm α j * s' k) - ∑ j, ∑ k, a' j * s k := by
    simp only [Finset.sum_sub_distrib]
  have h2 : (∑ j, a' j) * (T - ∑ k, s k) + (∑ j, caraA M Prm α j) * ∑ k, s' k =
      T * ∑ j, a' j + ∑ j, ∑ k, (caraA M Prm α j * s' k - a' j * s k) := by
    rw [mul_sub, hA, hB, hC]
    ring
  have hfactor :
      (a' i * T + (Prm.concernWeight i / (n + Prm.concernWeight i)) * ∑ j, a' j) *
          (1 - caraHatS M.numAgents M.volatility Prm α) -
        (caraA M Prm α i * T +
          (Prm.concernWeight i / (n + Prm.concernWeight i)) * caraASum M Prm α) *
          (-∑ k, s' k) =
      T ^ 2 * a' i + T * ∑ k, (caraA M Prm α i * s' k - a' i * s k) +
        (Prm.concernWeight i / (n + Prm.concernWeight i)) *
          (T * ∑ j, a' j + ∑ j, ∑ k, (caraA M Prm α j * s' k - a' j * s k)) := by
    rw [hs_hat, caraASum_def]
    have hsub : 1 - (∑ k, s k + caraHatTheta Prm) = T - ∑ k, s k := by dsimp [T]; ring
    rw [hsub]
    linear_combination h1 + (Prm.concernWeight i / (n + Prm.concernWeight i)) * h2
  rw [hfactor]
  have hT : 0 < T := sub_pos.mpr (caraHatTheta_lt_one M.numAgents_pos Prm)
  have hai' : 0 < a' i := by
    have hn_pos := M.numAgents_coe_pos
    have hδi := Prm.riskTolerance_pos i
    have hμ := M.drift_pos
    have hθi := agent_denom_pos M.numAgents_pos Prm i
    have hdi :=
      sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm hα.le i
    positivity
  have ha'_nonneg : 0 ≤ ∑ j : Fin M.numAgents, a' j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hn_pos := M.numAgents_coe_pos
    have hδj := Prm.riskTolerance_pos j
    have hμ := M.drift_pos
    have hθj := (agent_denom_pos M.numAgents_pos Prm j).le
    positivity
  have hcross_i : 0 ≤ ∑ k, (caraA M Prm α i * s' k - a' i * s k) :=
    Finset.sum_nonneg fun k _ ↦ (caraCross_deriv_pos M Prm hα i k).le
  have hcross_all : 0 ≤ ∑ j, ∑ k, (caraA M Prm α j * s' k - a' j * s k) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      (caraCross_deriv_pos M Prm hα j k).le
  have hqi : 0 ≤ Prm.concernWeight i / (n + Prm.concernWeight i) :=
    div_nonneg (Prm.concernWeight_nonneg i) (agent_denom_pos M.numAgents_pos Prm i).le
  have hterm1 : 0 < T ^ 2 * a' i := mul_pos (sq_pos_of_pos hT) hai'
  have hterm2 : 0 ≤ T * ∑ k, (caraA M Prm α i * s' k - a' i * s k) :=
    mul_nonneg hT.le hcross_i
  have hterm3 : 0 ≤ (Prm.concernWeight i / (n + Prm.concernWeight i)) *
      (T * ∑ j, a' j + ∑ j, ∑ k, (caraA M Prm α j * s' k - a' j * s k)) :=
    mul_nonneg hqi (add_nonneg (mul_nonneg hT.le ha'_nonneg) hcross_all)
  linarith

private lemma caraOptimalStrategy_strictMonoOn_of_convex {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    {D : Set ℝ} (hconv : Convex ℝ D)
    (hmax : ∀ α ∈ D, α < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hs : ∀ α ∈ D, caraHatS M.numAgents M.volatility Prm α ≠ 1) :
    StrictMonoOn (fun α ↦ caraOptimalStrategy { M with impact := α } Prm i) D := by
  refine strictMonoOn_of_deriv_pos hconv (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α ≠ 0 :=
      fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
        (hmax α hα).le j).ne'
    exact (caraOptimalStrategy_hasDerivAt M Prm i hden (hs α hα)).continuousAt.continuousWithinAt
  · exact caraOptimalStrategy_deriv_pos M Prm i (hmax α (interior_subset hα))
      (hs α (interior_subset hα))

/-- For `2 ≤ M.numAgents`, `α ↦ caraOptimalStrategy { M with impact := α } Prm i` is strictly
increasing on `(-∞, α₀)`. -/
theorem caraOptimalStrategy_strictMonoOn_Iio {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) :
    StrictMonoOn (fun α ↦ caraOptimalStrategy { M with impact := α } Prm i)
      (Set.Iio (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)) := by
  have hα0 := caraCriticalAlpha_lt_alphaMax M.numAgents hn M.volatility M.volatility_ne_zero Prm
  refine caraOptimalStrategy_strictMonoOn_of_convex M Prm i (convex_Iio _)
    (fun α hα ↦ lt_trans hα hα0) (fun α hα ↦ ?_)
  exact ((caraHatS_lt_one_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm
    (lt_trans hα hα0).le).mpr hα).ne

/-- For `2 ≤ M.numAgents`, `α ↦ caraOptimalStrategy { M with impact := α } Prm i` is strictly
increasing on `(α₀, α_max)`. -/
theorem caraOptimalStrategy_strictMonoOn_Ioo {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) :
    StrictMonoOn (fun α ↦ caraOptimalStrategy { M with impact := α } Prm i)
      (Set.Ioo (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
        (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)) := by
  refine caraOptimalStrategy_strictMonoOn_of_convex M Prm i (convex_Ioo _ _)
    (fun α hα ↦ hα.2) (fun α hα ↦ ?_)
  exact ((one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm
    hα.2.le).mpr hα.1).ne'

/-- When `M.numAgents = 1`, `α ↦ caraOptimalStrategy { M with impact := α } Prm i` is strictly
increasing on the entire interval `(-∞, α_max)`. -/
theorem caraOptimalStrategy_strictMonoOn_Iio_of_one {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn1 : M.numAgents = 1)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) :
    StrictMonoOn (fun α ↦ caraOptimalStrategy { M with impact := α } Prm i)
      (Set.Iio (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)) :=
  caraOptimalStrategy_strictMonoOn_of_convex M Prm i (convex_Iio _) (fun _ hα ↦ hα) fun _ hα ↦
    (caraHatS_lt_one_of_one hn1 M.volatility_ne_zero Prm hα).ne

end OptimalStrategySensitivity


section Figure1AlphaMax

/-- Exact `α_max = 0.06` (`3 / 50`) for `figure1Params 4` (`n = 12`, `σ = 0.2`). -/
theorem figure1Params_alphaMax_four :
    caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)) = 3 / 50 := by
  rw [caraAlphaMax_def]
  have hsup : Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
      (figure1Params 4 (by norm_num)).riskTolerance = 4 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [figure1Params_riskTolerance] <;> norm_num
    · have h0 := Finset.le_sup' (figure1Params 4 (by norm_num)).riskTolerance
        (Finset.mem_univ (0 : Fin 12))
      simpa [figure1Params_riskTolerance] using h0
  rw [hsup]
  norm_num

/-- Exact `α_max = 4 / 45` for `figure1Params 1` (`n = 12`, `σ = 0.2`, `δ_max = δ_{11} = 2.7`). -/
theorem figure1Params_alphaMax_one :
    caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)) = 4 / 45 := by
  rw [caraAlphaMax_def]
  have hsup : Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
      (figure1Params 1 (by norm_num)).riskTolerance = 27 / 10 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [figure1Params_riskTolerance] <;> norm_num
    · have h11 := Finset.le_sup' (figure1Params 1 (by norm_num)).riskTolerance
        (Finset.mem_univ (⟨11, by norm_num⟩ : Fin 12))
      simpa [figure1Params_riskTolerance] using (by norm_num : (27 : ℝ) / 10 ≤ _).trans h11
  rw [hsup]
  norm_num

end Figure1AlphaMax

end Papers.arxiv_2303_18161

end
