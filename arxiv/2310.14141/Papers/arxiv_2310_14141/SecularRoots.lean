module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.QuantumSearchReduction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Secular Roots and Eigenvector Perturbation for 4×4 Quantum Search

This module supplies the intermediate-value root existence, reduced eigenvector construction,
unitary phase perturbation, and secular normalization estimates used by
`Papers.arxiv_2310_14141.QuantumSearchCore`.

## Main declarations

- `Papers.arxiv_2310_14141.abs_sqrt_one_add_sub_one_le`, `abs_inv_sqrt_one_add_sub_one_le`
- `secularRationalFn`, `secularRationalFn_def`, `exists_secular_roots`
- `reducedEigenvector`, `reducedEigenvector_def`, `reducedEigenvector_dot_weights`,
  `reducedEigenvector_mulVec`
- `exp_mulVec_of_eigenvector`, `norm_exp_neg_I_mul_ofReal_sub_one`
- `secularNormFactor`, `secularNormFactor_def`, `abs_secularNormFactor_sub_le`

## Source correspondence

Supports the eigenvalue and eigenvector perturbation analysis around `\label{eq:lambdaEps}` and
`\label{eq:det}` in Section 3 of Lugão and Portugal (arXiv:2310.14141v1,
`sn-article.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Matrix ComplexConjugate

section SecularPerturbation

/-- Elementary square-root bound `|√(1 + x) - 1| ≤ |x|` for `x ≥ -1`. -/
theorem abs_sqrt_one_add_sub_one_le {x : ℝ} (hx : -1 ≤ x) :
    |Real.sqrt (1 + x) - 1| ≤ |x| := by
  have h1x : 0 ≤ 1 + x := by linarith
  have hden : 1 ≤ Real.sqrt (1 + x) + 1 := by linarith [Real.sqrt_nonneg (1 + x)]
  have hid : (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1) = x := by
    have hsq : Real.sqrt (1 + x) * Real.sqrt (1 + x) = 1 + x := Real.mul_self_sqrt h1x
    linarith
  have hdiv : Real.sqrt (1 + x) - 1 = x / (Real.sqrt (1 + x) + 1) :=
    eq_div_of_mul_eq (by linarith) hid
  rw [hdiv, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (1 + x) + 1)]
  exact div_le_self (abs_nonneg x) hden

/-- Elementary inverse square-root bound `|1 / √(1 + x) - 1| ≤ 2 |x|` for `|x| ≤ 1 / 2`. -/
theorem abs_inv_sqrt_one_add_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(Real.sqrt (1 + x))⁻¹ - 1| ≤ 2 * |x| := by
  have h1x : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 + x) :=
    (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt h1x)
  have hsqrt_pos : 0 < Real.sqrt (1 + x) := by linarith
  have hid : (Real.sqrt (1 + x))⁻¹ - 1 = -(Real.sqrt (1 + x) - 1) / Real.sqrt (1 + x) := by
    field_simp; ring
  rw [hid, abs_div, abs_neg, abs_of_pos hsqrt_pos]
  calc
    |Real.sqrt (1 + x) - 1| / Real.sqrt (1 + x)
        ≤ |x| / (1 / 2) :=
          div_le_div₀ (abs_nonneg _) (abs_sqrt_one_add_sub_one_le (by linarith))
            (by norm_num) hsqrt_ge
    _ = 2 * |x| := by ring

/-- Reduced secular rational function
`F(δ) = μ_0 (ε² - δ²) / (δ ε²) - δ² ∑ j : Fin 3, μ_{j+1} / (Δ_j² (Δ_j - δ))`. -/
noncomputable def secularRationalFn (μ₀ eps : ℝ) (μ_ex Δ : Fin 3 → ℝ) (δ : ℝ) : ℝ :=
  μ₀ * (eps ^ 2 - δ ^ 2) / (δ * eps ^ 2) -
    δ ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ))

/-- Definitional expansion of `secularRationalFn`. -/
theorem secularRationalFn_def (μ₀ eps : ℝ) (μ_ex Δ : Fin 3 → ℝ) (δ : ℝ) :
    secularRationalFn μ₀ eps μ_ex Δ δ =
      μ₀ * (eps ^ 2 - δ ^ 2) / (δ * eps ^ 2) -
        δ ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) := by
  rfl

private lemma continuousOn_secularRationalFn (μ₀ eps : ℝ) (μ_ex Δ : Fin 3 → ℝ)
    {a b : ℝ} (heps : eps ≠ 0) (hΔ_ne : ∀ j : Fin 3, Δ j ≠ 0)
    (hzero : ∀ δ ∈ Set.Icc a b, δ ≠ 0)
    (hgap : ∀ j : Fin 3, ∀ δ ∈ Set.Icc a b, Δ j - δ ≠ 0) :
    ContinuousOn (secularRationalFn μ₀ eps μ_ex Δ) (Set.Icc a b) := by
  unfold secularRationalFn
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun δ hδ ↦
      mul_ne_zero (hzero δ hδ) (pow_ne_zero 2 heps)
  · refine ContinuousOn.mul (by fun_prop) ?_
    simp_rw [Fin.sum_univ_three]
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun δ hδ ↦
        mul_ne_zero (pow_ne_zero 2 (hΔ_ne 0)) (hgap 0 δ hδ)
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun δ hδ ↦
        mul_ne_zero (pow_ne_zero 2 (hΔ_ne 1)) (hgap 1 δ hδ)
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun δ hδ ↦
        mul_ne_zero (pow_ne_zero 2 (hΔ_ne 2)) (hgap 2 δ hδ)

/-- Existence of positive and negative roots of `secularRationalFn` within `η` of `±ε`. -/
theorem exists_secular_roots {μ₀ eps Δ_min : ℝ} {μ_ex Δ : Fin 3 → ℝ}
    (hμ₀ : 0 < μ₀) (heps : 0 < eps) (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j, Δ_min ≤ Δ j) (hμ_ex : ∀ j, 0 ≤ μ_ex j)
    (heps_le : eps ≤ (1 / 4) * Δ_min)
    (hη_le : 4 * eps ^ 4 * (∑ j : Fin 3, μ_ex j / Δ j ^ 3) / μ₀ ≤ (1 / 2) * eps) :
    let η := 4 * eps ^ 4 * (∑ j : Fin 3, μ_ex j / Δ j ^ 3) / μ₀
    (∃ δ_pos ∈ Set.Icc (eps - η) eps, secularRationalFn μ₀ eps μ_ex Δ δ_pos = 0) ∧
      (∃ δ_neg ∈ Set.Icc (-eps - η) (-eps), secularRationalFn μ₀ eps μ_ex Δ δ_neg = 0) := by
  intro η
  let M₃ := ∑ j : Fin 3, μ_ex j / Δ j ^ 3
  have hM₃_nonneg : 0 ≤ M₃ := Finset.sum_nonneg fun j _ ↦
    div_nonneg (hμ_ex j) (pow_nonneg (hΔ_min.trans_le (hΔ_le j)).le 3)
  have hΔ_ne : ∀ j : Fin 3, Δ j ≠ 0 := fun j ↦ (hΔ_min.trans_le (hΔ_le j)).ne'
  have hη_nonneg : 0 ≤ η := by positivity
  have heps_sub_ge : (1 / 2) * eps ≤ eps - η := by linarith
  have heps_sub_pos : 0 < eps - η := by linarith
  have hrem_bound : ∀ δ : ℝ, |δ| ≤ (1 / 2) * Δ_min →
      0 ≤ δ ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) ∧
        δ ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) ≤ 2 * δ ^ 2 * M₃ := by
    intro δ hδ
    have hsub_ge : ∀ j : Fin 3, (1 / 2) * Δ j ≤ Δ j - δ := by
      intro j; have h1 : δ ≤ |δ| := le_abs_self δ; linarith [hΔ_le j]
    constructor
    · refine mul_nonneg (sq_nonneg δ) (Finset.sum_nonneg fun j _ ↦ ?_)
      have hpos : 0 < Δ j := hΔ_min.trans_le (hΔ_le j)
      have hsub_pos : 0 < Δ j - δ := by linarith [hsub_ge j]
      exact div_nonneg (hμ_ex j) (mul_nonneg (sq_nonneg _) hsub_pos.le)
    · have hsum_le : ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) ≤ 2 * M₃ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpos : 0 < Δ j := hΔ_min.trans_le (hΔ_le j)
        have h1 : μ_ex j / (Δ j ^ 2 * (Δ j - δ)) ≤ μ_ex j / (Δ j ^ 2 * ((1 / 2) * Δ j)) :=
          div_le_div_of_nonneg_left (hμ_ex j) (by positivity)
            (mul_le_mul_of_nonneg_left (hsub_ge j) (sq_nonneg _))
        exact h1.trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_left hsum_le (sq_nonneg δ)]
  have hgap_Icc : ∀ {a b : ℝ}, |a| ≤ (1 / 2) * Δ_min → |b| ≤ (1 / 2) * Δ_min →
      ∀ j : Fin 3, ∀ δ ∈ Set.Icc a b, Δ j - δ ≠ 0 := by
    intro a b ha hb j δ ⟨hδa, hδb⟩
    have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
    have hpos : 0 < Δ j := hΔ_min.trans_le (hΔ_le j)
    linarith [hΔ_le j]
  constructor
  · have hab : eps - η ≤ eps := by linarith
    have ha_abs : |eps - η| ≤ (1 / 2) * Δ_min := by
      rw [abs_of_pos heps_sub_pos]; linarith
    have hb_abs : |eps| ≤ (1 / 2) * Δ_min := by rw [abs_of_pos heps]; linarith
    have hcont := continuousOn_secularRationalFn μ₀ eps μ_ex Δ heps.ne' hΔ_ne
      (fun δ ⟨h1, _⟩ ↦ by linarith) (hgap_Icc ha_abs hb_abs)
    have hFb : secularRationalFn μ₀ eps μ_ex Δ eps ≤ 0 := by
      rw [secularRationalFn_def, sub_self, mul_zero, zero_div, zero_sub, neg_nonpos]
      exact (hrem_bound eps hb_abs).1
    have hFa : 0 ≤ secularRationalFn μ₀ eps μ_ex Δ (eps - η) := by
      rw [secularRationalFn_def]
      have hrem := (hrem_bound (eps - η) ha_abs).2
      have hsq_le : (eps - η) ^ 2 ≤ eps ^ 2 := by nlinarith
      have hsq_sub_nonneg : 0 ≤ eps ^ 2 - (eps - η) ^ 2 := by linarith
      have h1 : (3 / 2 : ℝ) * eps * η ≤ eps ^ 2 - (eps - η) ^ 2 := by
        rw [show eps ^ 2 - (eps - η) ^ 2 = η * (2 * eps - η) by ring]; nlinarith
      have hden_pos : 0 < (eps - η) * eps ^ 2 := mul_pos heps_sub_pos (sq_pos_of_pos heps)
      have hden_le : (eps - η) * eps ^ 2 ≤ eps ^ 3 := by
        calc (eps - η) * eps ^ 2 ≤ eps * eps ^ 2 := by gcongr
          _ = eps ^ 3 := by ring
      have hmain : 6 * eps ^ 2 * M₃ ≤ μ₀ * (eps ^ 2 - (eps - η) ^ 2) / ((eps - η) * eps ^ 2) := by
        calc
          6 * eps ^ 2 * M₃ = μ₀ * ((3 / 2 : ℝ) * eps * η) / eps ^ 3 := by
            change 6 * eps ^ 2 * M₃ = μ₀ * ((3 / 2 : ℝ) * eps * (4 * eps ^ 4 * M₃ / μ₀)) / eps ^ 3
            field_simp [hμ₀.ne', heps.ne']; ring
          _ ≤ μ₀ * (eps ^ 2 - (eps - η) ^ 2) / eps ^ 3 := by gcongr
          _ ≤ μ₀ * (eps ^ 2 - (eps - η) ^ 2) / ((eps - η) * eps ^ 2) :=
              div_le_div_of_nonneg_left (mul_nonneg hμ₀.le hsq_sub_nonneg) hden_pos hden_le
      have hrem' : (eps - η) ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - (eps - η))) ≤
          6 * eps ^ 2 * M₃ := by nlinarith
      linarith
    exact intermediate_value_Icc' hab hcont ⟨hFb, hFa⟩
  · have hab : -eps - η ≤ -eps := by linarith
    have ha_abs : |-eps - η| ≤ (1 / 2) * Δ_min := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have hb_abs : |-eps| ≤ (1 / 2) * Δ_min := by
      rw [abs_of_neg (neg_neg_of_pos heps)]; linarith
    have hcont := continuousOn_secularRationalFn μ₀ eps μ_ex Δ heps.ne' hΔ_ne
      (fun δ ⟨_, h2⟩ ↦ by linarith) (hgap_Icc ha_abs hb_abs)
    have hFb : secularRationalFn μ₀ eps μ_ex Δ (-eps) ≤ 0 := by
      rw [secularRationalFn_def, show eps ^ 2 - (-eps) ^ 2 = 0 by ring, mul_zero, zero_div,
        zero_sub, neg_nonpos]
      exact (hrem_bound (-eps) hb_abs).1
    have hFa : 0 ≤ secularRationalFn μ₀ eps μ_ex Δ (-eps - η) := by
      rw [secularRationalFn_def]
      have hrem := (hrem_bound (-eps - η) ha_abs).2
      have hsq_le : (-eps - η) ^ 2 ≤ (9 / 4 : ℝ) * eps ^ 2 := by nlinarith
      have hsq_sub_nonneg : 0 ≤ (-eps - η) ^ 2 - eps ^ 2 := by nlinarith
      have h1 : 2 * eps * η ≤ (-eps - η) ^ 2 - eps ^ 2 := by
        rw [show (-eps - η) ^ 2 - eps ^ 2 = η * (2 * eps + η) by ring]; nlinarith
      have hden_pos : 0 < (eps + η) * eps ^ 2 := by positivity
      have hden_le : (eps + η) * eps ^ 2 ≤ (3 / 2 : ℝ) * eps ^ 3 := by
        calc (eps + η) * eps ^ 2 ≤ ((3 / 2 : ℝ) * eps) * eps ^ 2 := by gcongr; linarith
          _ = (3 / 2 : ℝ) * eps ^ 3 := by ring
      have hne_neg : -eps - η ≠ 0 := by linarith
      have hne_pos : eps + η ≠ 0 := by linarith
      have hratio_eq : μ₀ * (eps ^ 2 - (-eps - η) ^ 2) / ((-eps - η) * eps ^ 2) =
          μ₀ * ((-eps - η) ^ 2 - eps ^ 2) / ((eps + η) * eps ^ 2) := by
        field_simp [hne_neg, hne_pos, heps.ne']; ring
      have hmain : (16 / 3 : ℝ) * eps ^ 2 * M₃ ≤
          μ₀ * (eps ^ 2 - (-eps - η) ^ 2) / ((-eps - η) * eps ^ 2) := by
        rw [hratio_eq]
        calc
          (16 / 3 : ℝ) * eps ^ 2 * M₃ = μ₀ * (2 * eps * η) / ((3 / 2 : ℝ) * eps ^ 3) := by
            change (16 / 3 : ℝ) * eps ^ 2 * M₃ =
              μ₀ * (2 * eps * (4 * eps ^ 4 * M₃ / μ₀)) / ((3 / 2 : ℝ) * eps ^ 3)
            field_simp [hμ₀.ne', heps.ne']; ring
          _ ≤ μ₀ * ((-eps - η) ^ 2 - eps ^ 2) / ((3 / 2 : ℝ) * eps ^ 3) := by gcongr
          _ ≤ μ₀ * ((-eps - η) ^ 2 - eps ^ 2) / ((eps + η) * eps ^ 2) :=
              div_le_div_of_nonneg_left (mul_nonneg hμ₀.le hsq_sub_nonneg) hden_pos hden_le
      have hrem' : (-eps - η) ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - (-eps - η))) ≤
          (9 / 2 : ℝ) * eps ^ 2 * M₃ := by nlinarith
      have h_cmp : (9 / 2 : ℝ) * eps ^ 2 * M₃ ≤ (16 / 3 : ℝ) * eps ^ 2 * M₃ := by
        nlinarith [sq_nonneg eps]
      linarith
    exact intermediate_value_Icc' hab hcont ⟨hFb, hFa⟩

/-- Reduced 4-component eigenvector attached to a root `δ` of `secularRationalFn`. -/
noncomputable def reducedEigenvector (φ μ : Fin 4 → ℝ) (γ δ : ℝ) : Fin 4 → ℝ :=
  Fin.cases (-Real.sqrt (μ 0) / δ)
    (fun j : Fin 3 ↦ Real.sqrt (μ j.succ) / (γ * (φ 0 - φ j.succ) - δ))

/-- Definitional expansion of `reducedEigenvector`. -/
theorem reducedEigenvector_def (φ μ : Fin 4 → ℝ) (γ δ : ℝ) :
    reducedEigenvector φ μ γ δ =
      Fin.cases (-Real.sqrt (μ 0) / δ)
        (fun j : Fin 3 ↦ Real.sqrt (μ j.succ) / (γ * (φ 0 - φ j.succ) - δ)) := by
  rfl

/-- Weighted sum identity `∑ l, √(μ l) * (reducedEigenvector φ μ γ δ l) = 1` at a secular
root `δ`. -/
theorem reducedEigenvector_dot_weights {φ μ : Fin 4 → ℝ} {γ eps : ℝ}
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ₀ : 0 < μ 0) (heps : 0 < eps)
    (hΔ_pos : ∀ j : Fin 3, 0 < γ * (φ 0 - φ j.succ))
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1)
    (heps_sq : eps ^ 2 = μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    {δ : ℝ} (hδ0 : δ ≠ 0) (hδ_gap : ∀ j : Fin 3, γ * (φ 0 - φ j.succ) - δ ≠ 0)
    (hF : secularRationalFn (μ 0) eps (fun j ↦ μ j.succ) (fun j ↦ γ * (φ 0 - φ j.succ)) δ = 0) :
    (∑ l : Fin 4, Real.sqrt (μ l) * reducedEigenvector φ μ γ δ l) = 1 := by
  let Δ : Fin 3 → ℝ := fun j ↦ γ * (φ 0 - φ j.succ)
  have hS₂_eq : ∑ j : Fin 3, μ j.succ / Δ j ^ 2 = μ 0 / eps ^ 2 := by
    have hS₂_ne : (∑ j : Fin 3, μ j.succ / Δ j ^ 2) ≠ 0 := by
      intro h0; rw [h0, div_zero] at heps_sq; linarith [sq_pos_of_pos heps]
    have hmul : (∑ j : Fin 3, μ j.succ / Δ j ^ 2) * eps ^ 2 = μ 0 := by
      calc (∑ j : Fin 3, μ j.succ / Δ j ^ 2) * eps ^ 2
          = eps ^ 2 * ∑ j : Fin 3, μ j.succ / Δ j ^ 2 := mul_comm _ _
        _ = μ 0 := by rw [heps_sq, div_mul_cancel₀ _ hS₂_ne]
    exact eq_div_of_mul_eq (sq_pos_of_pos heps).ne' hmul
  rw [Fin.sum_univ_succ]
  simp only [reducedEigenvector, Fin.cases_zero, Fin.cases_succ]
  have h0 : Real.sqrt (μ 0) * (-Real.sqrt (μ 0) / δ) = -(μ 0 / δ) := by
    rw [mul_div_assoc', mul_neg, neg_div, Real.mul_self_sqrt hμ₀.le]
  have hj : ∀ j : Fin 3,
      Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / (Δ j - δ)) =
        μ j.succ / Δ j + δ * (μ j.succ / Δ j ^ 2) +
          δ ^ 2 * (μ j.succ / (Δ j ^ 2 * (Δ j - δ))) := by
    intro j
    have hsq : Real.sqrt (μ j.succ) * Real.sqrt (μ j.succ) = μ j.succ :=
      Real.mul_self_sqrt (hμ_nonneg j.succ)
    have hΔj : Δ j ≠ 0 := (hΔ_pos j).ne'
    have hgapj : Δ j - δ ≠ 0 := hδ_gap j
    calc
      Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / (Δ j - δ))
          = (Real.sqrt (μ j.succ) * Real.sqrt (μ j.succ)) / (Δ j - δ) := by ring
      _ = μ j.succ / (Δ j - δ) := by rw [hsq]
      _ = μ j.succ / Δ j + δ * (μ j.succ / Δ j ^ 2) +
            δ ^ 2 * (μ j.succ / (Δ j ^ 2 * (Δ j - δ))) := by
          field_simp; ring
  rw [h0, Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hγ_opt, hS₂_eq]
  have hF' : μ 0 / δ - δ * (μ 0 / eps ^ 2) -
      δ ^ 2 * ∑ j : Fin 3, μ j.succ / (Δ j ^ 2 * (Δ j - δ)) = 0 := by
    have hrat : μ 0 / δ - δ * (μ 0 / eps ^ 2) = μ 0 * (eps ^ 2 - δ ^ 2) / (δ * eps ^ 2) := by
      field_simp [hδ0, heps.ne']
    rw [hrat]
    exact hF
  linarith

/-- Eigenvector equation
`H_{\mathrm{red}} *ᵥ reducedEigenvector = (-γ φ_0 + δ) • reducedEigenvector` at a secular
root `δ`. -/
theorem reducedEigenvector_mulVec {φ μ : Fin 4 → ℝ} {γ eps : ℝ}
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ₀ : 0 < μ 0) (heps : 0 < eps)
    (hΔ_pos : ∀ j : Fin 3, 0 < γ * (φ 0 - φ j.succ))
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1)
    (heps_sq : eps ^ 2 = μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    {δ : ℝ} (hδ0 : δ ≠ 0) (hδ_gap : ∀ j : Fin 3, γ * (φ 0 - φ j.succ) - δ ≠ 0)
    (hF : secularRationalFn (μ 0) eps (fun j ↦ μ j.succ) (fun j ↦ γ * (φ 0 - φ j.succ)) δ = 0) :
    reducedSearchHamiltonian φ μ γ *ᵥ reducedEigenvector φ μ γ δ =
      (-γ * φ 0 + δ) • reducedEigenvector φ μ γ δ := by
  have hdot := reducedEigenvector_dot_weights hμ_nonneg hμ₀ heps hΔ_pos hγ_opt heps_sq hδ0 hδ_gap hF
  ext l
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hrow : ∑ l' : Fin 4, reducedSearchHamiltonian φ μ γ l l' * reducedEigenvector φ μ γ δ l' =
      -γ * φ l * reducedEigenvector φ μ γ δ l -
        Real.sqrt (μ l) * ∑ l' : Fin 4, Real.sqrt (μ l') * reducedEigenvector φ μ γ δ l' := by
    simp only [reducedSearchHamiltonian_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [hrow, hdot, mul_one]
  refine Fin.cases ?_ (fun j : Fin 3 ↦ ?_) l
  · simp only [reducedEigenvector, Fin.cases_zero]
    field_simp [hδ0]; ring
  · simp only [reducedEigenvector, Fin.cases_succ]
    have hgapj : γ * (φ 0 - φ j.succ) - δ ≠ 0 := hδ_gap j
    field_simp [hgapj]; ring

/-- Action of `exp(-i t H)` on a real eigenvector `v` of `H`. -/
theorem exp_mulVec_of_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℝ) (v : m → ℝ) (lam t : ℝ) (hv : H *ᵥ v = lam • v) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.map Complex.ofRealHom) *ᵥ
        (fun i ↦ (v i : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) • (fun i ↦ (v i : ℂ)) := by
  open scoped Matrix.Norms.Operator in
  let M : Matrix m m ℂ := (-Complex.I * (t : ℂ)) • H.map Complex.ofRealHom
  let vC : m → ℂ := fun i ↦ (v i : ℂ)
  let c : ℂ := -Complex.I * (t : ℂ) * (lam : ℂ)
  have hMv : M *ᵥ vC = c • vC := by
    ext i
    have hi : (H *ᵥ v) i = (lam • v) i := congrFun hv i
    have hiC : (∑ x : m, (H i x : ℂ) * (v x : ℂ)) = (lam : ℂ) * (v i : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      exact_mod_cast hi
    dsimp only [M]
    rw [Matrix.smul_mulVec]
    simp only [vC, c, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.ofRealHom_eq_coe]
    rw [hiC]; ring
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ vC = c ^ k • vC := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul,
        mul_comm, ← pow_succ]
  let mulVecV : Matrix m m ℂ →L[ℂ] (m → ℂ) :=
    ⟨{ toFun := fun A ↦ A *ᵥ vC
       map_add' := fun A B ↦ Matrix.add_mulVec A B vC
       map_smul' := fun a A ↦ Matrix.smul_mulVec a A vC },
     LinearMap.continuous_of_finiteDimensional _⟩
  let smulV : ℂ →L[ℂ] (m → ℂ) :=
    ⟨{ toFun := fun a ↦ a • vC
       map_add' := fun a b ↦ add_smul a b vC
       map_smul' := fun a b ↦ smul_assoc a b vC },
     LinearMap.continuous_of_finiteDimensional _⟩
  change mulVecV (NormedSpace.exp M) = smulV (Complex.exp c)
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) M,
    mulVecV.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) M)]
  have htsum : (∑' k : ℕ, mulVecV (((Nat.factorial k : ℂ)⁻¹) • M ^ k)) =
      ∑' k : ℕ, smulV (((Nat.factorial k : ℂ)⁻¹) • c ^ k) := by
    refine tsum_congr fun k ↦ ?_
    simp only [mulVecV, smulV, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_mulVec, hpow k, smul_assoc]
  rw [htsum, ← smulV.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) c),
    ← congrFun (NormedSpace.exp_eq_tsum ℂ) c, ← congrFun Complex.exp_eq_exp_ℂ c]

/-- Chord bound `‖exp(-i α) - 1‖ ≤ |α|`. -/
theorem norm_exp_neg_I_mul_ofReal_sub_one (α : ℝ) :
    ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ ≤ |α| := by
  have hexp : Complex.exp (-Complex.I * (α : ℂ)) - 1 =
      ((-2 * Real.sin (α / 2) ^ 2 : ℝ) : ℂ) + ((-Real.sin α : ℝ) : ℂ) * Complex.I := by
    have hmul : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I]
    have hcos : Real.cos (-α) - 1 = -2 * Real.sin (α / 2) ^ 2 := by
      have h1 : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
        simpa [two_mul] using Real.cos_two_mul' (α / 2)
      have h2 := Real.sin_sq_add_cos_sq (α / 2)
      rw [Real.cos_neg]; linarith
    have hsin : Real.sin (-α) = -Real.sin α := Real.sin_neg α
    have h1 : Complex.cos ((-α : ℝ) : ℂ) + Complex.sin ((-α : ℝ) : ℂ) * Complex.I - 1 =
        (((Real.cos (-α) - 1 : ℝ) : ℂ) + ((Real.sin (-α) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [h1, hcos, hsin]
  have hsq : ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ ^ 2 ≤ |α| ^ 2 := by
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hsin2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      simpa [two_mul] using Real.sin_two_mul (α / 2)
    have hid : (-2 * Real.sin (α / 2) ^ 2) ^ 2 + (-Real.sin α) ^ 2 =
        4 * Real.sin (α / 2) ^ 2 := by
      rw [hsin2]
      calc
        (-2 * Real.sin (α / 2) ^ 2) ^ 2 + (-(2 * Real.sin (α / 2) * Real.cos (α / 2))) ^ 2
            = 4 * Real.sin (α / 2) ^ 2 * (Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2) := by ring
        _ = 4 * Real.sin (α / 2) ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = 4 * Real.sin (α / 2) ^ 2 := by ring
    rw [hid]
    have hle : |Real.sin (α / 2)| ≤ |α / 2| := Real.abs_sin_le_abs
    calc
      4 * Real.sin (α / 2) ^ 2 = (2 * |Real.sin (α / 2)|) ^ 2 := by
        rw [← sq_abs (Real.sin (α / 2))]; ring
      _ ≤ (2 * |α / 2|) ^ 2 := by gcongr
      _ = |α| ^ 2 := by rw [abs_div, abs_two]; ring
  exact (abs_le_of_sq_le_sq' (by simpa [sq_abs] using hsq) (abs_nonneg α)).2

/-- Secular normalization factor `D(δ) = (δ² / μ_0) ∑ j : Fin 3, μ_{j+1} / (Δ_j - δ)²`. -/
noncomputable def secularNormFactor (μ₀ : ℝ) (μ_ex Δ : Fin 3 → ℝ) (δ : ℝ) : ℝ :=
  (δ ^ 2 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j - δ) ^ 2

/-- Definitional expansion of `secularNormFactor`. -/
theorem secularNormFactor_def (μ₀ : ℝ) (μ_ex Δ : Fin 3 → ℝ) (δ : ℝ) :
    secularNormFactor μ₀ μ_ex Δ δ =
      (δ ^ 2 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j - δ) ^ 2 := by
  rfl

/-- Second-order error bound on `secularNormFactor` around `1 + σ u` at a secular root `δ`
within `4 ε (ε / Δ_min)` of `σ ε` (`σ² = 1`). -/
theorem abs_secularNormFactor_sub_le {μ₀ eps Δ_min : ℝ} {μ_ex Δ : Fin 3 → ℝ}
    (hμ₀ : 0 < μ₀) (heps : 0 < eps) (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j, Δ_min ≤ Δ j) (hμ_ex : ∀ j, 0 ≤ μ_ex j)
    (heps_le : eps ≤ (1 / 4) * Δ_min) (hx : eps / Δ_min < 1 / 64)
    (heps_sq : eps ^ 2 = μ₀ / ∑ j : Fin 3, μ_ex j / Δ j ^ 2)
    {δ σ : ℝ} (hσ_sq : σ ^ 2 = 1) (hδ_abs : |δ| ≤ (3 / 2) * eps)
    (hδ_near : |δ - σ * eps| ≤ 4 * eps * (eps / Δ_min))
    (hFδ : secularRationalFn μ₀ eps μ_ex Δ δ = 0) :
    let S₂ := ∑ j : Fin 3, μ_ex j / Δ j ^ 2
    let M₃ := ∑ j : Fin 3, μ_ex j / Δ j ^ 3
    let u := eps * M₃ / S₂
    |secularNormFactor μ₀ μ_ex Δ δ - (1 + σ * u)| ≤ 92 * (eps / Δ_min) ^ 2 := by
  intro S₂ M₃ u
  let x := eps / Δ_min
  have hx_pos : 0 < x := div_pos heps hΔ_min
  have hΔ_pos : ∀ j : Fin 3, 0 < Δ j := fun j ↦ hΔ_min.trans_le (hΔ_le j)
  have hS₂_pos : 0 < S₂ := by
    by_contra hle
    have h0 : S₂ ≤ 0 := le_of_not_gt hle
    have hnn : 0 ≤ S₂ := Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_ex j) (sq_nonneg _)
    have hS₂0 : S₂ = 0 := le_antisymm h0 hnn
    rw [show ∑ j : Fin 3, μ_ex j / Δ j ^ 2 = S₂ from rfl, hS₂0, div_zero] at heps_sq
    linarith [sq_pos_of_pos heps]
  have hM₃_nonneg : 0 ≤ M₃ := Finset.sum_nonneg fun j _ ↦
    div_nonneg (hμ_ex j) (pow_nonneg (hΔ_pos j).le 3)
  have hM₃_le : M₃ ≤ S₂ / Δ_min := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : μ_ex j / Δ j ^ 3 ≤ μ_ex j / (Δ_min * Δ j ^ 2) :=
      div_le_div_of_nonneg_left (hμ_ex j) (mul_pos hΔ_min (sq_pos_of_pos (hΔ_pos j)))
        ((mul_le_mul_of_nonneg_right (hΔ_le j) (sq_nonneg (Δ j))).trans_eq (by ring))
    exact h1.trans_eq (by ring)
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_le : u ≤ x := by
    calc u = eps * M₃ / S₂ := rfl
      _ ≤ eps * (S₂ / Δ_min) / S₂ := by gcongr
      _ = x := by simp only [x]; field_simp [hS₂_pos.ne']
  have hδ_gap : ∀ j : Fin 3, (1 / 2) * Δ j ≤ Δ j - δ := fun j ↦ by
    have h1 : δ ≤ (3 / 2) * eps := (abs_le.mp hδ_abs).2; linarith [hΔ_le j]
  have hσ_abs : |σ| = 1 := by
    rw [sq_eq_one_iff] at hσ_sq
    rcases hσ_sq with rfl | rfl <;> simp
  have hδ_ne : δ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos heps] at hδ_near
    have h4x : 4 * eps * (eps / Δ_min) ≤ (1 / 16) * eps := by nlinarith
    linarith
  have hratio_sq : δ ^ 2 / eps ^ 2 =
      1 - (δ ^ 3 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) := by
    have h1 : μ₀ * (eps ^ 2 - δ ^ 2) / (δ * eps ^ 2) =
        δ ^ 2 * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) :=
      sub_eq_zero.mp hFδ
    field_simp [hμ₀.ne', heps.ne', hδ_ne] at h1 ⊢
    linarith
  let A := σ * u - (δ ^ 3 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ))
  have hA_eq : δ ^ 2 / eps ^ 2 = 1 - σ * u + A := by rw [hratio_sq]; ring
  have hS₂_ne : ∑ j : Fin 3, μ_ex j / Δ j ^ 2 ≠ 0 := hS₂_pos.ne'
  have hM₃_inv_μ₀ : M₃ / μ₀ ≤ 1 / (eps ^ 2 * Δ_min) := by
    calc M₃ / μ₀ ≤ (S₂ / Δ_min) / μ₀ := by gcongr
      _ = 1 / (eps ^ 2 * Δ_min) := by
          dsimp only [S₂]; rw [heps_sq]; field_simp [hμ₀.ne', hS₂_ne]
  have hS₄_le : (∑ j : Fin 3, μ_ex j / Δ j ^ 4) / μ₀ ≤ 1 / (eps ^ 2 * Δ_min ^ 2) := by
    have h1 : ∑ j : Fin 3, μ_ex j / Δ j ^ 4 ≤ S₂ / Δ_min ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h2 : μ_ex j / Δ j ^ 4 ≤ μ_ex j / (Δ_min ^ 2 * Δ j ^ 2) :=
        div_le_div_of_nonneg_left (hμ_ex j)
          (mul_pos (sq_pos_of_pos hΔ_min) (sq_pos_of_pos (hΔ_pos j)))
          ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ_min.le (hΔ_le j) 2)
            (sq_nonneg (Δ j))).trans_eq (by ring))
      exact h2.trans_eq (by ring)
    calc (∑ j : Fin 3, μ_ex j / Δ j ^ 4) / μ₀ ≤ (S₂ / Δ_min ^ 2) / μ₀ := by gcongr
      _ = 1 / (eps ^ 2 * Δ_min ^ 2) := by
          dsimp only [S₂]; rw [heps_sq]; field_simp [hμ₀.ne', hS₂_ne]
  have hA_abs : |A| ≤ 30 * x ^ 2 := by
    have hu_eq : σ * u = (σ * eps ^ 3 / μ₀) * M₃ := by
      dsimp only [u, S₂]
      rw [show σ * (eps * M₃ / ∑ j : Fin 3, μ_ex j / Δ j ^ 2) =
          σ * eps * M₃ / ∑ j : Fin 3, μ_ex j / Δ j ^ 2 by ring,
        show σ * eps ^ 3 / μ₀ * M₃ = σ * eps * (eps ^ 2) * M₃ / μ₀ by ring, heps_sq]
      field_simp [hμ₀.ne', hS₂_ne]
    have hsplit : A = (σ * eps ^ 3 - δ ^ 3) * (M₃ / μ₀) +
        (-(δ ^ 4 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j ^ 3 * (Δ j - δ))) := by
      change σ * u - (δ ^ 3 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ)) = _
      rw [hu_eq]
      have hdiff_sum : (∑ j : Fin 3, μ_ex j / (Δ j ^ 2 * (Δ j - δ))) - M₃ =
          δ * ∑ j : Fin 3, μ_ex j / (Δ j ^ 3 * (Δ j - δ)) := by
        simp only [M₃, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdj : Δ j ≠ 0 := (hΔ_pos j).ne'
        have hgj : Δ j - δ ≠ 0 := by linarith [hδ_gap j, hΔ_pos j]
        field_simp [hdj, hgj]; ring
      linear_combination -(δ ^ 3 / μ₀) * hdiff_sum
    have h1 : |(σ * eps ^ 3 - δ ^ 3) * (M₃ / μ₀)| ≤ 19 * x ^ 2 := by
      have hσ3 : σ ^ 3 = σ := by
        calc σ ^ 3 = σ * σ ^ 2 := by ring
          _ = σ := by rw [hσ_sq, mul_one]
      have hcub : σ * eps ^ 3 - δ ^ 3 = (σ * eps - δ) * (eps ^ 2 + σ * eps * δ + δ ^ 2) := by
        calc
          σ * eps ^ 3 - δ ^ 3 = (σ * eps) ^ 3 - δ ^ 3 := by rw [mul_pow, hσ3]
          _ = (σ * eps - δ) * ((σ * eps) ^ 2 + (σ * eps) * δ + δ ^ 2) := by ring
          _ = (σ * eps - δ) * (eps ^ 2 + σ * eps * δ + δ ^ 2) := by
              rw [mul_pow, hσ_sq, one_mul]
      have hpoly : |eps ^ 2 + σ * eps * δ + δ ^ 2| ≤ (19 / 4 : ℝ) * eps ^ 2 := by
        calc |eps ^ 2 + σ * eps * δ + δ ^ 2|
              ≤ |eps ^ 2 + σ * eps * δ| + |δ ^ 2| := abs_add_le _ _
          _ ≤ (|eps ^ 2| + |σ * eps * δ|) + |δ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = eps ^ 2 + eps * |δ| + |δ| ^ 2 := by
                rw [abs_of_pos (sq_pos_of_pos heps), abs_mul, abs_mul, hσ_abs, one_mul,
                  abs_of_pos heps, abs_sq, sq_abs]
          _ ≤ eps ^ 2 + eps * ((3 / 2) * eps) + ((3 / 2) * eps) ^ 2 := by gcongr
          _ = (19 / 4 : ℝ) * eps ^ 2 := by ring
      have hneg_near : |σ * eps - δ| ≤ 4 * eps * x := by rw [abs_sub_comm]; exact hδ_near
      rw [abs_mul, hcub, abs_mul]
      calc |σ * eps - δ| * |eps ^ 2 + σ * eps * δ + δ ^ 2| * |M₃ / μ₀|
            ≤ (4 * eps * x) * ((19 / 4 : ℝ) * eps ^ 2) * (1 / (eps ^ 2 * Δ_min)) := by
              gcongr
              rw [abs_of_nonneg (div_nonneg hM₃_nonneg hμ₀.le)]
              exact hM₃_inv_μ₀
        _ = 19 * x ^ 2 := by simp only [x]; field_simp [heps.ne', hΔ_min.ne']
    have h2 : |-(δ ^ 4 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j ^ 3 * (Δ j - δ))| ≤ 11 * x ^ 2 := by
      have hsum_le : |∑ j : Fin 3, μ_ex j / (Δ j ^ 3 * (Δ j - δ))| ≤
          2 * ∑ j : Fin 3, μ_ex j / Δ j ^ 4 := by
        have hnonneg : 0 ≤ ∑ j : Fin 3, μ_ex j / (Δ j ^ 3 * (Δ j - δ)) :=
          Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_ex j)
            (mul_nonneg (pow_nonneg (hΔ_pos j).le 3) (by linarith [hδ_gap j, hΔ_pos j]))
        rw [abs_of_nonneg hnonneg, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hposj : 0 < Δ j := hΔ_pos j
        have h3 : μ_ex j / (Δ j ^ 3 * (Δ j - δ)) ≤
            μ_ex j / (Δ j ^ 3 * ((1 / 2) * Δ j)) :=
          div_le_div_of_nonneg_left (hμ_ex j) (by positivity)
            (mul_le_mul_of_nonneg_left (hδ_gap j) (pow_nonneg hposj.le 3))
        exact h3.trans_eq (by ring)
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ δ ^ 4), abs_of_pos hμ₀]
      have hδ4 : δ ^ 4 ≤ (81 / 16 : ℝ) * eps ^ 4 := by
        have habs4 : |δ| ^ 4 ≤ ((3 / 2 : ℝ) * eps) ^ 4 := pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 4
        have hpow4 : |δ| ^ 4 = δ ^ 4 := by
          calc |δ| ^ 4 = (|δ| ^ 2) ^ 2 := by ring
            _ = (δ ^ 2) ^ 2 := by rw [sq_abs]
            _ = δ ^ 4 := by ring
        linarith
      calc δ ^ 4 / μ₀ * |∑ j : Fin 3, μ_ex j / (Δ j ^ 3 * (Δ j - δ))|
            ≤ ((81 / 16 : ℝ) * eps ^ 4 / μ₀) * (2 * ∑ j : Fin 3, μ_ex j / Δ j ^ 4) := by gcongr
        _ = (81 / 8 : ℝ) * eps ^ 4 * ((∑ j : Fin 3, μ_ex j / Δ j ^ 4) / μ₀) := by ring
        _ ≤ (81 / 8 : ℝ) * eps ^ 4 * (1 / (eps ^ 2 * Δ_min ^ 2)) := by gcongr
        _ = (81 / 8 : ℝ) * x ^ 2 := by simp only [x]; field_simp [heps.ne', hΔ_min.ne']
        _ ≤ 11 * x ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  let Bval : ℝ := (eps ^ 2 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j - δ) ^ 2
  let B : ℝ := Bval - (1 + 2 * σ * u)
  have hB_abs : |B| ≤ 42 * x ^ 2 := by
    have h1_eq : (1 : ℝ) = (eps ^ 2 / μ₀) * S₂ := by
      dsimp only [S₂]; rw [heps_sq]; field_simp [hμ₀.ne', hS₂_ne]
    have hu_eq : 2 * σ * u = (eps ^ 2 / μ₀) * (2 * σ * eps * M₃) := by
      dsimp only [u, S₂]
      rw [show 2 * σ * (eps * M₃ / ∑ j : Fin 3, μ_ex j / Δ j ^ 2) =
          2 * σ * eps * M₃ / ∑ j : Fin 3, μ_ex j / Δ j ^ 2 by ring,
        show eps ^ 2 / μ₀ * (2 * σ * eps * M₃) =
          2 * σ * eps * M₃ * eps ^ 2 / μ₀ by ring, heps_sq]
      field_simp [hμ₀.ne', hS₂_ne]
    have hB_split : B = (2 * eps ^ 2 * (δ - σ * eps)) * (M₃ / μ₀) +
        (eps ^ 2 * δ ^ 2 / μ₀) *
          ∑ j : Fin 3, μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2) := by
      have hsum_diff : (∑ j : Fin 3, μ_ex j / (Δ j - δ) ^ 2) - S₂ - 2 * σ * eps * M₃ =
          2 * (δ - σ * eps) * M₃ +
            δ ^ 2 * ∑ j : Fin 3, μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2) := by
        simp only [S₂, M₃, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdj : Δ j ≠ 0 := (hΔ_pos j).ne'
        have hgj : Δ j - δ ≠ 0 := by linarith [hδ_gap j, hΔ_pos j]
        field_simp [hdj, hgj]; ring
      dsimp only [B, Bval]
      rw [h1_eq, hu_eq]
      linear_combination (eps ^ 2 / μ₀) * hsum_diff
    have hB1 : |(2 * eps ^ 2 * (δ - σ * eps)) * (M₃ / μ₀)| ≤ 8 * x ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (sq_pos_of_pos heps),
        abs_of_nonneg (div_nonneg hM₃_nonneg hμ₀.le)]
      calc 2 * eps ^ 2 * |δ - σ * eps| * (M₃ / μ₀)
            ≤ 2 * eps ^ 2 * (4 * eps * x) * (1 / (eps ^ 2 * Δ_min)) := by gcongr
        _ = 8 * x ^ 2 := by simp only [x]; field_simp [heps.ne', hΔ_min.ne']; norm_num
    have hB2 : |(eps ^ 2 * δ ^ 2 / μ₀) *
        ∑ j : Fin 3, μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2)| ≤ 34 * x ^ 2 := by
      have hsum_le : |∑ j : Fin 3, μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2)| ≤
          15 * ∑ j : Fin 3, μ_ex j / Δ j ^ 4 := by
        have h32 : ∀ j : Fin 3, 0 ≤ 3 * Δ j - 2 * δ := by
          intro j; have h1 : δ ≤ (3 / 2) * eps := (abs_le.mp hδ_abs).2; linarith [hΔ_le j]
        have hnonneg : 0 ≤
            ∑ j : Fin 3, μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2) :=
          Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (hμ_ex j) (h32 j))
            (mul_nonneg (pow_nonneg (hΔ_pos j).le 3) (sq_nonneg _))
        rw [abs_of_nonneg hnonneg, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hposj : 0 < Δ j := hΔ_pos j
        have hgj : (1 / 2) * Δ j ≤ Δ j - δ := hδ_gap j
        have h32_le : 3 * Δ j - 2 * δ ≤ (15 / 4 : ℝ) * Δ j := by
          have h1 : -(3 / 2 * eps) ≤ δ := (abs_le.mp hδ_abs).1; linarith [hΔ_le j]
        have hnum_le : μ_ex j * (3 * Δ j - 2 * δ) ≤ μ_ex j * ((15 / 4 : ℝ) * Δ j) :=
          mul_le_mul_of_nonneg_left h32_le (hμ_ex j)
        have hden_ge : Δ j ^ 3 * ((1 / 2 : ℝ) * Δ j) ^ 2 ≤ Δ j ^ 3 * (Δ j - δ) ^ 2 := by gcongr
        calc μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2)
              ≤ μ_ex j * ((15 / 4 : ℝ) * Δ j) / (Δ j ^ 3 * ((1 / 2 : ℝ) * Δ j) ^ 2) :=
                div_le_div₀ (mul_nonneg (hμ_ex j) (by positivity)) hnum_le
                  (by positivity) hden_ge
          _ = 15 * (μ_ex j / Δ j ^ 4) := by field_simp [hposj.ne']; ring
      have hδ2 : δ ^ 2 ≤ (9 / 4 : ℝ) * eps ^ 2 := by
        have habs2 : |δ| ^ 2 ≤ ((3 / 2 : ℝ) * eps) ^ 2 := pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
        rw [sq_abs] at habs2; linarith
      rw [abs_mul, abs_div, abs_of_nonneg (mul_nonneg (sq_nonneg eps) (sq_nonneg δ)),
        abs_of_pos hμ₀]
      calc eps ^ 2 * δ ^ 2 / μ₀ *
            |∑ j : Fin 3, μ_ex j * (3 * Δ j - 2 * δ) / (Δ j ^ 3 * (Δ j - δ) ^ 2)|
            ≤ (eps ^ 2 * ((9 / 4 : ℝ) * eps ^ 2) / μ₀) *
                (15 * ∑ j : Fin 3, μ_ex j / Δ j ^ 4) := by gcongr
        _ = (135 / 4 : ℝ) * eps ^ 4 * ((∑ j : Fin 3, μ_ex j / Δ j ^ 4) / μ₀) := by ring
        _ ≤ (135 / 4 : ℝ) * eps ^ 4 * (1 / (eps ^ 2 * Δ_min ^ 2)) := by gcongr
        _ = (135 / 4 : ℝ) * x ^ 2 := by simp only [x]; field_simp [heps.ne', hΔ_min.ne']
        _ ≤ 34 * x ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)
    rw [hB_split]
    exact (abs_add_le _ _).trans ((add_le_add hB1 hB2).trans_eq (by ring))
  have hD_prod : secularNormFactor μ₀ μ_ex Δ δ = (δ ^ 2 / eps ^ 2) * Bval := by
    simp only [secularNormFactor, Bval]; field_simp [hμ₀.ne', heps.ne']
  have hD_decomp : secularNormFactor μ₀ μ_ex Δ δ - (1 + σ * u) =
      -2 * u ^ 2 + A * (1 + 2 * σ * u + B) + B * (1 - σ * u) := by
    rw [hD_prod, hA_eq, show Bval = 1 + 2 * σ * u + B by ring]
    calc (1 - σ * u + A) * (1 + 2 * σ * u + B) - (1 + σ * u)
          = -2 * σ ^ 2 * u ^ 2 + A * (1 + 2 * σ * u + B) + B * (1 - σ * u) := by ring
      _ = -2 * u ^ 2 + A * (1 + 2 * σ * u + B) + B * (1 - σ * u) := by rw [hσ_sq, mul_one]
  have hu_64 : u ≤ 1 / 64 := hu_le.trans hx.le
  have h12B : |1 + 2 * σ * u + B| ≤ 5 / 4 := by
    calc |1 + 2 * σ * u + B| ≤ |1 + 2 * σ * u| + |B| := abs_add_le _ _
      _ ≤ (1 + 2 * |σ| * u) + 42 * x ^ 2 := by
          gcongr
          calc |1 + 2 * σ * u| ≤ 1 + |2 * σ * u| := by simpa using abs_add_le 1 (2 * σ * u)
            _ = 1 + 2 * |σ| * u := by
                rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hu_nonneg]
      _ ≤ (1 + 2 * 1 * (1 / 64)) + 42 * (1 / 64) ^ 2 := by rw [hσ_abs]; gcongr
      _ ≤ 5 / 4 := by norm_num
  have h1u : |1 - σ * u| ≤ 5 / 4 := by
    calc |1 - σ * u| ≤ 1 + |σ * u| := by simpa using abs_sub (1 : ℝ) (σ * u)
      _ = 1 + |σ| * u := by rw [abs_mul, abs_of_nonneg hu_nonneg]
      _ ≤ 1 + 1 * (1 / 64) := by rw [hσ_abs]; gcongr
      _ ≤ 5 / 4 := by norm_num
  rw [hD_decomp]
  calc |-2 * u ^ 2 + A * (1 + 2 * σ * u + B) + B * (1 - σ * u)|
        ≤ |-2 * u ^ 2 + A * (1 + 2 * σ * u + B)| + |B * (1 - σ * u)| := abs_add_le _ _
    _ ≤ (|-2 * u ^ 2| + |A * (1 + 2 * σ * u + B)|) + |B * (1 - σ * u)| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ = 2 * u ^ 2 + |A| * |1 + 2 * σ * u + B| + |B| * |1 - σ * u| := by
          rw [abs_mul, abs_neg, abs_two, abs_sq, abs_mul, abs_mul]
    _ ≤ 2 * x ^ 2 + (30 * x ^ 2) * (5 / 4) + (42 * x ^ 2) * (5 / 4) := by gcongr
    _ = 92 * x ^ 2 := by ring

end SecularPerturbation

end Papers.arxiv_2310_14141
