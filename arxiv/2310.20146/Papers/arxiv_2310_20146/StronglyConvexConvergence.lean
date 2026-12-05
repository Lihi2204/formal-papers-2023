module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20146.CouplingAndIteration
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt

/-!
# Linear Convergence of OGAProx in the Strongly Convex–Strongly Concave Setting

Formalizes Section 3.2 (`\label{lemma:sconvexsconcave}` and
`\label{theorem:stronglyconvexstronglyconcave}`) of Hui Ouyang, *A Note on the Convergence of the
OGAProx* (`arXiv:2310.20146v1`), together with counterexamples documenting the two statement
discrepancies in Section 3.2, all proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.IsOGAProxStronglyConvexScheduleParams`,
  `Papers.arxiv_2310_20146.ogaProxSigmaTilde`,
  `Papers.arxiv_2310_20146.lemma_sconvexsconcave_tk`,
  `Papers.arxiv_2310_20146.lemma_sconvexsconcave_sum`,
  `Papers.arxiv_2310_20146.lemma_sconvexsconcave_leq`,
  `Papers.arxiv_2310_20146.lemma_sconvexsconcave_sum_ereal`,
  `Papers.arxiv_2310_20146.lemma_sconvexsconcave_leq_ereal`: constant step-size schedule
  admissibility, effective dual step parameter `\tilde{\sigma}`, and the three parts of Lemma 3.6
  in both `.toReal` and `EReal` forms.
* `Papers.arxiv_2310_20146.ogaProxStrongThetaThreshold`,
  `Papers.arxiv_2310_20146.IsOGAProxStronglyConvexParams`,
  `Papers.arxiv_2310_20146.ogaProx_stronglyConvex_params_valid`,
  `Papers.arxiv_2310_20146.theorem_stronglyconvexstronglyconcave_bounded`,
  `Papers.arxiv_2310_20146.theorem_stronglyconvexstronglyconcave_bound`,
  `Papers.arxiv_2310_20146.theorem_stronglyconvexstronglyconcave`: contraction threshold
  `\tilde{\theta}`, parameter admissibility, boundedness of `(x^k, y^k)` and
  `(\hat{x}_{k+1}, \hat{y}_{k+1})`, two-sided ergodic gap bound, and linear `O(θ^k)` convergence
  of `f(\hat{x}_{k+1}, \hat{y}_{k+1})` to `f(x^*, y^*)` (Theorem 3.7).
* `Papers.arxiv_2310_20146.errata_lemma_sconvexsconcave_fixed_index`,
  `Papers.arxiv_2310_20146.errata_lemma_sconvexsconcave_printed_ineq_false`,
  `Papers.arxiv_2310_20146.errata_theorem_stronglyconvexstronglyconcave_minus_sign`: explicit
  counterexamples on `ℝ × ℝ` demonstrating the index/sign slips in Section 3.2.

## Source correspondence

Read against `fconvergence.tex` (`arXiv:2310.20146v1`):

* Section 3.2, Lemma 3.6 (`\label{lemma:sconvexsconcave}`, lines 1195–1271):
  `IsOGAProxStronglyConvexScheduleParams`, `ogaProxSigmaTilde`, `lemma_sconvexsconcave_tk`,
  `lemma_sconvexsconcave_sum`, `lemma_sconvexsconcave_leq`, `lemma_sconvexsconcave_sum_ereal`,
  `lemma_sconvexsconcave_leq_ereal`.
* Section 3.2, Theorem 3.7 (`\label{theorem:stronglyconvexstronglyconcave}`, lines 1274–1383):
  `ogaProxStrongThetaThreshold`, `IsOGAProxStronglyConvexParams`,
  `ogaProx_stronglyConvex_params_valid`, `theorem_stronglyconvexstronglyconcave_bounded`,
  `theorem_stronglyconvexstronglyconcave_bound`, `theorem_stronglyconvexstronglyconcave`.

## Formalization notes

1. In Lemma 3.6(ii) and 3.6(iii) (`\label{lemma:sconvexsconcave:sum}` and
   `\label{lemma:sconvexsconcave:leq}`, lines 1220, 1233–1237, 1265 of `arXiv:2310.20146v1`), the
   summand is printed as `f(x^{k+1}, y) - f(x, y^{k+1})` with the outer upper summation index `k`
   instead of the running summation index `i + 1` (`f(x^{i+1}, y) - f(x, y^{i+1})`). On `ℝ × ℝ`
   with `Φ(x, y) = (1/2)(x - 1)^2`, `g(y) = (1/2) y^2`, `μ = ν = α = τ = σ = 1`, `θ = 1/2`,
   `(x^0, y^0) = (0, 0)`, `(x, y) = (3/4, 0)`, and `k = 2`, the true `i + 1` sum equals `3/32 > 0`
   whereas the printed `k + 1` sum equals `-9/128 < 0`
   (`errata_lemma_sconvexsconcave_fixed_index`); at `Φ(x, y) = x y + (1/2) x^2`,
   `g(y) = (1/2) y^2`, `μ = ν = L_yx = σ = τ = α = 1`, `L_yy = 0`, `θ = 1/2`,
   `(x^0, y^0) = (1, 1)`, `(x, y) = (1, 0)`, `k = 1`, the printed `k + 1` inequalities literally
   fail (`-91/128 ≤ -1`, `errata_lemma_sconvexsconcave_printed_ineq_false`).
2. In Theorem 3.7 (`\label{theorem:stronglyconvexstronglyconcave}`, lines 1295–1296, 1346,
   1375–1378 of `arXiv:2310.20146v1`), the lower bound has a minus sign before `(1 / (2σ)) ‖y^* -
   y^0‖^2`, printing `-\theta^{k-1} (\frac{1}{2\tau} \|\hat{x}_k - x^0\|^2 - \frac{1}{2\sigma}
   \|y^* - y^0\|^2)` instead of `-\theta^{k-1} (\frac{1}{2\tau} \|\hat{x}_k - x^0\|^2 +
   \frac{1}{2\sigma} \|y^* - y^0\|^2)` (since Lemma 3.6(iii) bounds the negated sum from above by
   `+(1 / (2τ)) ‖\hat{x}_k - x^0‖^2 + (1 / (2σ)) ‖y^* - y^0‖^2`). On `ℝ × ℝ` with
   `Φ(x, y) = (1/2) x^2`, `g(y) = (1/2) y^2`, `μ = ν = α = τ = σ = 1`, `θ = 1/2`,
   `(x^0, y^0) = (0, 1)`, `(x^*, y^*) = (0, 0)`, and `k = 1`, the printed lower bound evaluates to
   `1/2 > 0` whereas `f(\hat{x}_1, \hat{y}_1) - f(0, 0) = -1/8 < 0`
   (`errata_theorem_stronglyconvexstronglyconcave_minus_sign`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators Gradient

namespace Papers.arxiv_2310_20146

/-! ### 1. Lemma 3.6: Constant-parameter telescoping and energy bounds -/

/-- Constant-parameter schedule admissibility condition for Lemma 3.6
(`\label{eq:lemma:sconvexsconcave}`, lines 1197–1209). -/
def IsOGAProxStronglyConvexScheduleParams (μ ν L_yx L_yy σ τ θ α : ℝ) : Prop :=
  0 < μ ∧ 0 < ν ∧ 0 < σ ∧ 0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 0 < α ∧
    1 + μ * τ = 1 / θ ∧ 1 + ν * σ = 1 / θ ∧
    L_yx / α ≤ 1 / τ ∧
    L_yy ≤ (1 - θ * σ * (α * L_yx + L_yy)) / σ ∧
    0 < 1 - θ * σ * (α * L_yx + L_yy)

/-- Definitional unfolding of `IsOGAProxStronglyConvexScheduleParams`. -/
theorem isOGAProxStronglyConvexScheduleParams_def (μ ν L_yx L_yy σ τ θ α : ℝ) :
    IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α ↔
      0 < μ ∧ 0 < ν ∧ 0 < σ ∧ 0 < τ ∧ θ ∈ Set.Ioo 0 1 ∧ 0 < α ∧
        1 + μ * τ = 1 / θ ∧ 1 + ν * σ = 1 / θ ∧
        L_yx / α ≤ 1 / τ ∧
        L_yy ≤ (1 - θ * σ * (α * L_yx + L_yy)) / σ ∧
        0 < 1 - θ * σ * (α * L_yx + L_yy) := Iff.rfl

/-- Effective dual step-size parameter `\tilde{\sigma} := \sigma / (1 - \theta \sigma (\alpha L_{yx}
+ L_{yy}))` (line 1210). -/
def ogaProxSigmaTilde (L_yx L_yy σ θ α : ℝ) : ℝ :=
  σ / (1 - θ * σ * (α * L_yx + L_yy))

/-- Definitional unfolding of `ogaProxSigmaTilde`. -/
theorem ogaProxSigmaTilde_def (L_yx L_yy σ θ α : ℝ) :
    ogaProxSigmaTilde L_yx L_yy σ θ α = σ / (1 - θ * σ * (α * L_yx + L_yy)) := rfl

/-- Evaluation formula for `ogaProxSigmaTilde`. -/
@[simp, grind =]
theorem ogaProxSigmaTilde_apply (L_yx L_yy σ θ α : ℝ) :
    ogaProxSigmaTilde L_yx L_yy σ θ α = σ / (1 - θ * σ * (α * L_yx + L_yy)) := rfl

/-- Positivity of `ogaProxSigmaTilde` under `IsOGAProxStronglyConvexScheduleParams`. -/
theorem ogaProxSigmaTilde_pos {μ ν L_yx L_yy σ τ θ α : ℝ}
    (hp : IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α) :
    0 < ogaProxSigmaTilde L_yx L_yy σ θ α :=
  div_pos hp.2.2.1 hp.2.2.2.2.2.2.2.2.2.2

/-- **Lemma 3.6(i)**: for constant `θ_k ≡ θ ≠ 0`,
`t_k = 1 / θ ^ k`. -/
theorem lemma_sconvexsconcave_tk {θ : ℝ} (hθ0 : θ ≠ 0) (k : ℕ) :
    ogaProxWeight (fun _ ↦ θ) k = 1 / θ ^ k := by
  rw [ogaProxWeight_def, Finset.prod_const, Finset.card_range, pow_succ']
  field_simp [hθ0]

private lemma ogaProxB_add_sconv_eq_inv_mul_ogaProxA {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) {ν L_yx L_yy μ σ τ θ α : ℝ}
    (hτ0 : τ ≠ 0) (hσ0 : σ ≠ 0) (hθ0 : θ ≠ 0)
    (hμτ : 1 + μ * τ = 1 / θ) (hνσ : 1 + ν * σ = 1 / θ)
    (x0 : H₁) (y0 : H₂) (j : ℕ) (x : H₁) (y : H₂) :
    ogaProxB Φ g ν L_yx L_yy (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) (fun _ ↦ α) x0 y0 j x y +
        (μ / 2) * ‖x - ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1)‖ ^ 2 =
      (1 / θ) * ogaProxA Φ g L_yx L_yy (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) (fun _ ↦ α)
        x0 y0 (j + 1) x y := by
  simp only [ogaProxB_def, ogaProxA_def, prevIdx_succ]
  have hx_coeff : (1 / (2 * τ)) + μ / 2 = (1 / θ) * (1 / (2 * τ)) := by
    calc (1 / (2 * τ)) + μ / 2 = (1 + μ * τ) / (2 * τ) := by field_simp [hτ0]
      _ = (1 / θ) / (2 * τ) := by rw [hμτ]
      _ = (1 / θ) * (1 / (2 * τ)) := by ring
  have hy_coeff : (1 / 2) * (1 / σ + ν) = (1 / θ) * (1 / (2 * σ)) := by
    calc (1 / 2) * (1 / σ + ν) = (1 + ν * σ) / (2 * σ) := by field_simp [hσ0]
      _ = (1 / θ) / (2 * σ) := by rw [hνσ]
      _ = (1 / θ) * (1 / (2 * σ)) := by ring
  rw [show (1 / (2 * τ)) *
          ‖x - ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1)‖ ^ 2 +
        (1 / 2) * (1 / σ + ν) *
          ‖y - ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1)‖ ^ 2 +
        ⟪ogaProxGradDiff Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1),
          ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1) - y⟫_ℝ +
        (L_yx / (2 * α)) *
          ‖ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1) -
            ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 j‖ ^ 2 +
        (L_yy / 2) *
          ‖ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1) -
            ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 j‖ ^ 2 +
        (μ / 2) *
          ‖x - ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1)‖ ^ 2 =
      ((1 / (2 * τ)) + μ / 2) *
        ‖x - ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1)‖ ^ 2 +
      ((1 / 2) * (1 / σ + ν)) *
        ‖y - ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1)‖ ^ 2 +
      ⟪ogaProxGradDiff Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1),
        ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1) - y⟫_ℝ +
      (L_yx / (2 * α)) *
        ‖ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1) -
          ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 j‖ ^ 2 +
      (L_yy / 2) *
        ‖ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 (j + 1) -
          ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0 j‖ ^ 2 by ring,
    hx_coeff, hy_coeff]
  field_simp [hθ0]

private lemma ogaProxC_const_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) {μ ν L_yx L_yy σ τ θ α : ℝ}
    (hp : IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α)
    (x0 : H₁) (y0 : H₂) (j : ℕ) :
    0 ≤ ogaProxC Φ g L_yx L_yy (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) (fun _ ↦ α) x0 y0 j := by
  obtain ⟨_, _, hσ, hτ, _, _, _, _, hLx, hLy, _⟩ := hp
  rw [ogaProxC_def]
  have h1 : 0 ≤ 1 / τ - L_yx / α := sub_nonneg.2 hLx
  have h2 : 0 ≤ 1 / σ - L_yy - θ * (L_yx * α + L_yy) := by
    have hEq : 1 / σ - L_yy - θ * (L_yx * α + L_yy) =
        (1 - θ * σ * (α * L_yx + L_yy)) / σ - L_yy := by
      field_simp [hσ.ne']; ring
    rw [hEq]
    exact sub_nonneg.2 hLy
  positivity

/-- **Lemma 3.6(ii)** (`\label{lemma:sconvexsconcave:sum}`, repaired running index `i + 1` in the
summand): weighted telescoping descent inequality for `0 < k`. -/
theorem lemma_sconvexsconcave_sum {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ σ τ θ α : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) {k : ℕ} (hk : 0 < k) :
    let xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    ∑ i ∈ Finset.range k,
        ogaProxWeight (fun _ ↦ θ) i *
          ((saddleObj Φ g (xSeq (i + 1)) y).toReal - (saddleObj Φ g x (ySeq (i + 1))).toReal) ≤
      (1 / (2 * τ)) * ‖x - x0‖ ^ 2 + (1 / (2 * σ)) * ‖y - y0‖ ^ 2 -
        (1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 -
        (1 / θ ^ k) * ((1 - θ * σ * (α * L_yx + L_yy)) / (2 * σ)) * ‖y - ySeq k‖ ^ 2 -
        (1 / (2 * θ ^ (k - 1))) * (1 / τ - L_yx / α) * ‖xSeq k - xSeq (k - 1)‖ ^ 2 -
        (1 / (2 * θ ^ (k - 1))) * (1 / ogaProxSigmaTilde L_yx L_yy σ θ α - L_yy) *
          ‖ySeq k - ySeq (k - 1)‖ ^ 2 := by
  have hp' := hp
  obtain ⟨_, _, hσ, hτ, hθ, hα, hμτ, hνσ, _, _, _⟩ := hp'
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  set σs : ℕ → ℝ := fun _ ↦ σ
  set τs : ℕ → ℝ := fun _ ↦ τ
  set θs : ℕ → ℝ := fun _ ↦ θ
  set αs : ℕ → ℝ := fun _ ↦ α
  set xSeq := ogaProxX Φ g σs τs θs x0 y0
  set ySeq := ogaProxY Φ g σs τs θs x0 y0
  set t := ogaProxWeight θs
  set a := fun j ↦ ogaProxA Φ g L_yx L_yy σs τs θs αs x0 y0 j x y
  set c := fun j ↦ ogaProxC Φ g L_yx L_yy σs τs θs αs x0 y0 j
  have ht_pos : ∀ j, 0 < t j := fun j ↦ ogaProxWeight_pos (fun _ ↦ hθ.1) j
  have hstep : ∀ j,
      t j * ((saddleObj Φ g (xSeq (j + 1)) y).toReal - (saddleObj Φ g x (ySeq (j + 1))).toReal) ≤
        (t j * a j - t (j + 1) * a (j + 1)) - t j * c j := by
    intro j
    have h1 := ogaProx_oneStep_toReal_le hc hφ_sconv (fun _ ↦ hσ) (fun _ ↦ hτ)
      (fun _ ↦ hθ.1.le) (fun _ ↦ hα) hx0 hy0 hx hy j
    have hb := ogaProxB_add_sconv_eq_inv_mul_ogaProxA Φ g (L_yx := L_yx) (L_yy := L_yy)
      (α := α) hτ.ne' hσ.ne' hθ0 hμτ hνσ x0 y0 j x y
    have ht_succ : t j * (1 / θ) = t (j + 1) := by
      dsimp only [t, θs]
      rw [ogaProxWeight_succ]
      ring
    have hmul := mul_le_mul_of_nonneg_left h1 (ht_pos j).le
    rw [hb] at hmul
    calc t j * ((saddleObj Φ g (xSeq (j + 1)) y).toReal -
          (saddleObj Φ g x (ySeq (j + 1))).toReal)
        ≤ t j * (a j - (1 / θ) * a (j + 1) - c j) := hmul
      _ = (t j * a j - t (j + 1) * a (j + 1)) - t j * c j := by
          rw [← ht_succ]; ring
  have hsum_le :
      ∑ j ∈ Finset.range k,
          t j * ((saddleObj Φ g (xSeq (j + 1)) y).toReal -
            (saddleObj Φ g x (ySeq (j + 1))).toReal) ≤
        t 0 * a 0 - t k * a k - ∑ j ∈ Finset.range k, t j * c j := by
    calc ∑ j ∈ Finset.range k,
          t j * ((saddleObj Φ g (xSeq (j + 1)) y).toReal - (saddleObj Φ g x (ySeq (j + 1))).toReal)
        ≤ ∑ j ∈ Finset.range k, ((t j * a j - t (j + 1) * a (j + 1)) - t j * c j) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (∑ j ∈ Finset.range k, (t j * a j - t (j + 1) * a (j + 1))) -
            ∑ j ∈ Finset.range k, t j * c j := by rw [Finset.sum_sub_distrib]
      _ = (t 0 * a 0 - t k * a k) - ∑ j ∈ Finset.range k, t j * c j := by
          rw [Finset.sum_range_sub']
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsum_c : ∑ j ∈ Finset.range (m + 1), t j * c j =
      (∑ j ∈ Finset.range m, t j * c j) + t m * c m := Finset.sum_range_succ _ m
  have hsum_c_prev_nn : 0 ≤ ∑ j ∈ Finset.range m, t j * c j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ht_pos j).le (ogaProxC_const_nonneg Φ g hp x0 y0 j)
  have ht0a0 : t 0 * a 0 = (1 / (2 * τ)) * ‖x - x0‖ ^ 2 + (1 / (2 * σ)) * ‖y - y0‖ ^ 2 := by
    dsimp only [t, a, ogaProxA_def, σs, τs]
    simp [ogaProxWeight_zero (show θs 0 ≠ 0 from hθ0)]
  have hqm1 := abs_inner_ogaProxGradDiff_le hc θs (fun _ ↦ hσ) (fun _ ↦ hτ) (fun _ ↦ hα)
    hx0 hy0 y (m + 1)
  have hqm1_neg :
      -⟪ogaProxGradDiff Φ g σs τs θs x0 y0 (m + 1), ySeq (m + 1) - y⟫_ℝ ≤
        (L_yx / 2) * (α * ‖y - ySeq (m + 1)‖ ^ 2 + (1 / α) * ‖xSeq (m + 1) - xSeq m‖ ^ 2) +
          (L_yy / 2) * (‖y - ySeq (m + 1)‖ ^ 2 + ‖ySeq (m + 1) - ySeq m‖ ^ 2) := by
    have hneg : -⟪ogaProxGradDiff Φ g σs τs θs x0 y0 (m + 1), ySeq (m + 1) - y⟫_ℝ ≤
        |⟪ogaProxGradDiff Φ g σs τs θs x0 y0 (m + 1), ySeq (m + 1) - y⟫_ℝ| := neg_le_abs _
    simpa only [prevIdx_succ, αs, xSeq, ySeq] using hneg.trans hqm1
  have htk : t (m + 1) = 1 / θ ^ (m + 1) := lemma_sconvexsconcave_tk hθ0 (m + 1)
  have htm : t m = 1 / θ ^ m := lemma_sconvexsconcave_tk hθ0 m
  have ha_m1_lb :
      (1 / θ ^ (m + 1)) * (1 / (2 * τ)) * ‖x - xSeq (m + 1)‖ ^ 2 +
          (1 / θ ^ (m + 1)) * ((1 - θ * σ * (α * L_yx + L_yy)) / (2 * σ)) *
            ‖y - ySeq (m + 1)‖ ^ 2 ≤
        t (m + 1) * a (m + 1) := by
    rw [htk]
    simp only [a, ogaProxA_def, prevIdx_succ, σs, τs, θs, αs, xSeq, ySeq]
    have hθ_pos := hθ.1
    have hq_scaled := mul_le_mul_of_nonneg_left hqm1_neg
      (show 0 ≤ 1 / θ ^ m by positivity)
    have hident :
        (1 / θ ^ (m + 1)) *
            ((1 / (2 * τ)) * ‖x - xSeq (m + 1)‖ ^ 2 +
              (1 / (2 * σ)) * ‖y - ySeq (m + 1)‖ ^ 2 +
              θ * ⟪ogaProxGradDiff Φ g σs τs θs x0 y0 (m + 1), ySeq (m + 1) - y⟫_ℝ +
              θ * (L_yx / (2 * α)) * ‖xSeq (m + 1) - xSeq m‖ ^ 2 +
              θ * (L_yy / 2) * ‖ySeq (m + 1) - ySeq m‖ ^ 2) +
          (1 / θ ^ m) * (-⟪ogaProxGradDiff Φ g σs τs θs x0 y0 (m + 1), ySeq (m + 1) - y⟫_ℝ) =
        (1 / θ ^ (m + 1)) * (1 / (2 * τ)) * ‖x - xSeq (m + 1)‖ ^ 2 +
          (1 / θ ^ (m + 1)) * (1 / (2 * σ)) * ‖y - ySeq (m + 1)‖ ^ 2 +
          (1 / θ ^ m) * (L_yx / (2 * α)) * ‖xSeq (m + 1) - xSeq m‖ ^ 2 +
          (1 / θ ^ m) * (L_yy / 2) * ‖ySeq (m + 1) - ySeq m‖ ^ 2 := by
      rw [pow_succ']; field_simp [hθ0]; ring
    have hrhs_ident :
        (1 / θ ^ (m + 1)) * (1 / (2 * τ)) * ‖x - xSeq (m + 1)‖ ^ 2 +
          (1 / θ ^ (m + 1)) * (1 / (2 * σ)) * ‖y - ySeq (m + 1)‖ ^ 2 +
          (1 / θ ^ m) * (L_yx / (2 * α)) * ‖xSeq (m + 1) - xSeq m‖ ^ 2 +
          (1 / θ ^ m) * (L_yy / 2) * ‖ySeq (m + 1) - ySeq m‖ ^ 2 -
        (1 / θ ^ m) *
          ((L_yx / 2) * (α * ‖y - ySeq (m + 1)‖ ^ 2 + (1 / α) * ‖xSeq (m + 1) - xSeq m‖ ^ 2) +
            (L_yy / 2) * (‖y - ySeq (m + 1)‖ ^ 2 + ‖ySeq (m + 1) - ySeq m‖ ^ 2)) =
        (1 / θ ^ (m + 1)) * (1 / (2 * τ)) * ‖x - xSeq (m + 1)‖ ^ 2 +
          (1 / θ ^ (m + 1)) * ((1 - θ * σ * (α * L_yx + L_yy)) / (2 * σ)) *
            ‖y - ySeq (m + 1)‖ ^ 2 := by
      rw [pow_succ']; field_simp [hθ0, hα.ne', hσ.ne']; ring
    linarith
  have hcm_eq :
      t m * c m =
        (1 / (2 * θ ^ m)) * (1 / τ - L_yx / α) * ‖xSeq (m + 1) - xSeq m‖ ^ 2 +
          (1 / (2 * θ ^ m)) * (1 / ogaProxSigmaTilde L_yx L_yy σ θ α - L_yy) *
            ‖ySeq (m + 1) - ySeq m‖ ^ 2 := by
    rw [htm]
    simp only [c, ogaProxC_def, ogaProxSigmaTilde_def, σs, τs, θs, αs, xSeq, ySeq]
    have hne_sig : 1 - θ * σ * (α * L_yx + L_yy) ≠ 0 := hp.2.2.2.2.2.2.2.2.2.2.ne'
    field_simp [hθ0, hσ.ne', hne_sig]; ring
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [hsum_c, sub_add_eq_sub_sub] at hsum_le
  dsimp only [t, a, c, xSeq, ySeq] at hsum_le hsum_c_prev_nn ht0a0 ha_m1_lb hcm_eq ⊢
  linarith

/-- **Lemma 3.6(iii)** (`\label{lemma:sconvexsconcave:leq}`, repaired running index `i + 1` in the
summand): dropping the nonpositive trailing terms yields both inequalities of Lemma 3.6(iii). -/
theorem lemma_sconvexsconcave_leq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ σ τ θ α : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) {k : ℕ} (hk : 0 < k) :
    let xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let S := ∑ i ∈ Finset.range k,
        ogaProxWeight (fun _ ↦ θ) i *
          ((saddleObj Φ g (xSeq (i + 1)) y).toReal - (saddleObj Φ g x (ySeq (i + 1))).toReal)
    S ≤ S + (1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 +
          (1 / θ ^ k) * (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖y - ySeq k‖ ^ 2 ∧
      S + (1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 +
          (1 / θ ^ k) * (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖y - ySeq k‖ ^ 2 ≤
        (1 / (2 * τ)) * ‖x - x0‖ ^ 2 + (1 / (2 * σ)) * ‖y - y0‖ ^ 2 := by
  have hsum := lemma_sconvexsconcave_sum hc hφ_sconv hp hx0 hy0 hx hy hk
  have hst_pos := ogaProxSigmaTilde_pos hp
  have hθ_pos : 0 < θ := hp.2.2.2.2.1.1
  have hLx : L_yx / α ≤ 1 / τ := hp.2.2.2.2.2.2.2.2.1
  have hLy : L_yy ≤ (1 - θ * σ * (α * L_yx + L_yy)) / σ := hp.2.2.2.2.2.2.2.2.2.1
  set xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  have h1 : 0 ≤ (1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 +
      (1 / θ ^ k) * (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖y - ySeq k‖ ^ 2 := by
    have hτ := hp.2.2.2.1
    positivity
  refine ⟨by linarith, ?_⟩
  have hsig_eq : 1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α) =
      (1 - θ * σ * (α * L_yx + L_yy)) / (2 * σ) := by
    have hσ := hp.2.2.1
    have hpos := hp.2.2.2.2.2.2.2.2.2.2
    rw [ogaProxSigmaTilde_def]
    field_simp [hσ.ne', hpos.ne']
  have htail1 : 0 ≤ (1 / (2 * θ ^ (k - 1))) * (1 / τ - L_yx / α) * ‖xSeq k - xSeq (k - 1)‖ ^ 2 := by
    have hc1 : 0 ≤ 1 / τ - L_yx / α := sub_nonneg.2 hLx
    positivity
  have htail2 : 0 ≤ (1 / (2 * θ ^ (k - 1))) *
      (1 / ogaProxSigmaTilde L_yx L_yy σ θ α - L_yy) * ‖ySeq k - ySeq (k - 1)‖ ^ 2 := by
    have hc2 : 0 ≤ 1 / ogaProxSigmaTilde L_yx L_yy σ θ α - L_yy := by
      rw [ogaProxSigmaTilde_def, one_div_div]
      exact sub_nonneg.2 hLy
    positivity
  rw [hsig_eq]
  linarith

private lemma sum_sconvexsconcave_ereal_eval {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy σ τ θ : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hσ : 0 < σ) (hτ : 0 < τ) (hθ : 0 < θ)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) :
    let xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    (x ∈ domPhiProj Φ ∧ g y ≠ ⊤ →
      ∀ k : ℕ,
        (∑ i ∈ Finset.range k,
            (ogaProxWeight (fun _ ↦ θ) i : EReal) *
              (saddleObj Φ g (xSeq (i + 1)) y - saddleObj Φ g x (ySeq (i + 1)))) =
          ((∑ i ∈ Finset.range k,
              ogaProxWeight (fun _ ↦ θ) i *
                ((saddleObj Φ g (xSeq (i + 1)) y).toReal -
                  (saddleObj Φ g x (ySeq (i + 1))).toReal) : ℝ) : EReal)) ∧
    (¬ (x ∈ domPhiProj Φ ∧ g y ≠ ⊤) →
      ∀ {k : ℕ}, 0 < k →
        (∑ i ∈ Finset.range k,
            (ogaProxWeight (fun _ ↦ θ) i : EReal) *
              (saddleObj Φ g (xSeq (i + 1)) y - saddleObj Φ g x (ySeq (i + 1)))) = ⊥) := by
  dsimp only
  set xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  have hxy : ∀ j, xSeq (j + 1) ∈ domPhiProj Φ ∧ g (ySeq (j + 1)) ≠ ⊤ := fun j ↦
    ogaProx_mem_domains hc (fun _ ↦ θ) (fun _ ↦ hσ) (fun _ ↦ hτ) hx0 hy0 (j + 1)
  have ht : ∀ j, 0 < ogaProxWeight (fun _ ↦ θ) j := fun j ↦
    ogaProxWeight_pos (fun _ ↦ hθ) j
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hy⟩ k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hs1 := EReal.coe_toReal (hc.saddleObj_ne_top (hxy m).1 hy)
        (hc.saddleObj_ne_bot (hxy m).1 hy)
      have hs2 := EReal.coe_toReal (hc.saddleObj_ne_top hx (hxy m).2)
        (hc.saddleObj_ne_bot hx (hxy m).2)
      conv_lhs => rw [← hs1, ← hs2, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
  · intro hnot k hk
    have hbot_term : ∀ i,
        (ogaProxWeight (fun _ ↦ θ) i : EReal) *
          (saddleObj Φ g (xSeq (i + 1)) y - saddleObj Φ g x (ySeq (i + 1))) = ⊥ := by
      intro i
      by_cases hx : x ∈ domPhiProj Φ
      · have hy : g y = ⊤ := not_ne_iff.1 fun hne ↦ hnot ⟨hx, hne⟩
        have h1 : saddleObj Φ g (xSeq (i + 1)) y = ⊥ := by
          rw [saddleObj_def, hy,
            ← EReal.coe_toReal (hc.phi_y_ne_top (hxy i).1 y) (hc.phi_ne_bot _ y)]
          rfl
        have h2 := hc.saddleObj_ne_top hx (hxy i).2
        rw [h1]
        induction hs2 : saddleObj Φ g x (ySeq (i + 1)) with
        | bot => simp [EReal.coe_mul_bot_of_pos (ht i)]
        | top => exact absurd hs2 h2
        | coe r => simp [EReal.coe_mul_bot_of_pos (ht i)]
      · have h2 : saddleObj Φ g x (ySeq (i + 1)) = ⊤ := by
          rw [saddleObj_def, IsOGAProxCoupling.phi_eq_top_of_not_mem x hx,
            ← EReal.coe_toReal (hxy i).2 (hc.g_proper.ne_bot _), EReal.top_sub_coe]
        have h1 : saddleObj Φ g (xSeq (i + 1)) y ≠ ⊤ := by
          rw [saddleObj_def,
            ← EReal.coe_toReal (hc.phi_y_ne_top (hxy i).1 y) (hc.phi_ne_bot _ y)]
          induction hgy : g y with
          | bot => exact absurd hgy (hc.g_proper.ne_bot y)
          | top => simp
          | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
        rw [h2, sub_eq_add_neg, EReal.neg_top]
        induction hs1 : saddleObj Φ g (xSeq (i + 1)) y with
        | bot => simp [EReal.coe_mul_bot_of_pos (ht i)]
        | top => exact absurd hs1 h1
        | coe r => simp [EReal.coe_mul_bot_of_pos (ht i)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    induction m with
    | zero => rw [Finset.sum_range_one, hbot_term 0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (Nat.succ_pos n), hbot_term (n + 1)]
      exact EReal.bot_add _

/-- **Lemma 3.6(ii)** (`\label{lemma:sconvexsconcave:sum}`, `EReal` form with repaired running
index `i + 1` in the summand): holds for ALL `(x, y) ∈ H₁ × H₂` and every `0 < k`. -/
theorem lemma_sconvexsconcave_sum_ereal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ σ τ θ α : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) {k : ℕ} (hk : 0 < k) :
    let xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    (∑ i ∈ Finset.range k,
        (ogaProxWeight (fun _ ↦ θ) i : EReal) *
          (saddleObj Φ g (xSeq (i + 1)) y - saddleObj Φ g x (ySeq (i + 1)))) ≤
      (((1 / (2 * τ)) * ‖x - x0‖ ^ 2 + (1 / (2 * σ)) * ‖y - y0‖ ^ 2 -
        (1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 -
        (1 / θ ^ k) * ((1 - θ * σ * (α * L_yx + L_yy)) / (2 * σ)) * ‖y - ySeq k‖ ^ 2 -
        (1 / (2 * θ ^ (k - 1))) * (1 / τ - L_yx / α) * ‖xSeq k - xSeq (k - 1)‖ ^ 2 -
        (1 / (2 * θ ^ (k - 1))) * (1 / ogaProxSigmaTilde L_yx L_yy σ θ α - L_yy) *
          ‖ySeq k - ySeq (k - 1)‖ ^ 2 : ℝ) : EReal) := by
  dsimp only
  obtain ⟨heval, hbot⟩ := sum_sconvexsconcave_ereal_eval hc hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.1
    hx0 hy0 x y
  by_cases hdom : x ∈ domPhiProj Φ ∧ g y ≠ ⊤
  · rw [heval hdom k, EReal.coe_le_coe_iff]
    exact lemma_sconvexsconcave_sum hc hφ_sconv hp hx0 hy0 hdom.1 hdom.2 hk
  · rw [hbot hdom hk]
    exact bot_le

/-- **Lemma 3.6(iii)** (`\label{lemma:sconvexsconcave:leq}`, `EReal` form with repaired running
index `i + 1` in the summand): holds for ALL `(x, y) ∈ H₁ × H₂` and every `0 < k`. -/
theorem lemma_sconvexsconcave_leq_ereal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ σ τ θ α : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy σ τ θ α)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) {k : ℕ} (hk : 0 < k) :
    let xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
    let S : EReal := ∑ i ∈ Finset.range k,
        (ogaProxWeight (fun _ ↦ θ) i : EReal) *
          (saddleObj Φ g (xSeq (i + 1)) y - saddleObj Φ g x (ySeq (i + 1)))
    S ≤ S + (((1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 +
          (1 / θ ^ k) * (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) *
            ‖y - ySeq k‖ ^ 2 : ℝ) : EReal) ∧
      S + (((1 / θ ^ k) * (1 / (2 * τ)) * ‖x - xSeq k‖ ^ 2 +
          (1 / θ ^ k) * (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) *
            ‖y - ySeq k‖ ^ 2 : ℝ) : EReal) ≤
        (((1 / (2 * τ)) * ‖x - x0‖ ^ 2 + (1 / (2 * σ)) * ‖y - y0‖ ^ 2 : ℝ) : EReal) := by
  dsimp only
  obtain ⟨heval, hbot⟩ := sum_sconvexsconcave_ereal_eval hc hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.1
    hx0 hy0 x y
  by_cases hdom : x ∈ domPhiProj Φ ∧ g y ≠ ⊤
  · have hleq := lemma_sconvexsconcave_leq hc hφ_sconv hp hx0 hy0 hdom.1 hdom.2 hk
    dsimp only at hleq
    rw [heval hdom k]
    refine ⟨?_, ?_⟩
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc]
      exact hleq.1
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc]
      exact hleq.2
  · rw [hbot hdom hk, EReal.bot_add]
    exact ⟨le_rfl, bot_le⟩

/-! ### 2. Theorem 3.7: Parameter admissibility, boundedness, and linear `O(θ^k)` convergence -/

/-- Contraction threshold `\tilde{\theta} := \max \{ \frac{L_{yx}}{\alpha \mu + L_{yx}},
\frac{\alpha L_{yx} + 2 L_{yy}}{\nu + \alpha L_{yx} + 2 L_{yy}} \}` (lines 1284–1285). -/
def ogaProxStrongThetaThreshold (μ ν L_yx L_yy α : ℝ) : ℝ :=
  max (L_yx / (α * μ + L_yx)) ((α * L_yx + 2 * L_yy) / (ν + α * L_yx + 2 * L_yy))

/-- Definitional unfolding of `ogaProxStrongThetaThreshold`. -/
theorem ogaProxStrongThetaThreshold_def (μ ν L_yx L_yy α : ℝ) :
    ogaProxStrongThetaThreshold μ ν L_yx L_yy α =
      max (L_yx / (α * μ + L_yx)) ((α * L_yx + 2 * L_yy) / (ν + α * L_yx + 2 * L_yy)) := rfl

/-- Evaluation formula for `ogaProxStrongThetaThreshold`. -/
@[simp, grind =]
theorem ogaProxStrongThetaThreshold_apply (μ ν L_yx L_yy α : ℝ) :
    ogaProxStrongThetaThreshold μ ν L_yx L_yy α =
      max (L_yx / (α * μ + L_yx)) ((α * L_yx + 2 * L_yy) / (ν + α * L_yx + 2 * L_yy)) := rfl

/-- Standing parameter admissibility predicate for Theorem 3.7 (lines 1283–1292). -/
def IsOGAProxStronglyConvexParams (μ ν L_yx L_yy α θ : ℝ) : Prop :=
  0 < μ ∧ 0 < ν ∧ 0 ≤ L_yx ∧ 0 ≤ L_yy ∧ 0 < α ∧
    θ ∈ Set.Ioo (ogaProxStrongThetaThreshold μ ν L_yx L_yy α) 1

/-- Definitional unfolding of `IsOGAProxStronglyConvexParams`. -/
theorem isOGAProxStronglyConvexParams_def (μ ν L_yx L_yy α θ : ℝ) :
    IsOGAProxStronglyConvexParams μ ν L_yx L_yy α θ ↔
      0 < μ ∧ 0 < ν ∧ 0 ≤ L_yx ∧ 0 ≤ L_yy ∧ 0 < α ∧
        θ ∈ Set.Ioo (ogaProxStrongThetaThreshold μ ν L_yx L_yy α) 1 := Iff.rfl

/-- Nonnegativity of the contraction threshold `\tilde{\theta} ≥ 0`. -/
theorem ogaProxStrongThetaThreshold_nonneg {μ ν L_yx L_yy α : ℝ}
    (hμ : 0 < μ) (hLx : 0 ≤ L_yx) (hα : 0 < α) :
    0 ≤ ogaProxStrongThetaThreshold μ ν L_yx L_yy α := by
  rw [ogaProxStrongThetaThreshold_def]
  have hden : 0 < α * μ + L_yx := by positivity
  exact le_max_of_le_left (div_nonneg hLx hden.le)

/-- **Parameter verification for Theorem 3.7** (line 1311, citing Boț–Csetnek–Sedlmayer
Proposition 13): when `θ ∈ (\tilde{θ}, 1)`, setting `σ = (1 / ν) * ((1 - θ) / θ)` and
`τ = (1 / μ) * ((1 - θ) / θ)` satisfies all requirements of
`IsOGAProxStronglyConvexScheduleParams`. -/
theorem ogaProx_stronglyConvex_params_valid {μ ν L_yx L_yy α θ : ℝ}
    (hp : IsOGAProxStronglyConvexParams μ ν L_yx L_yy α θ) :
    IsOGAProxStronglyConvexScheduleParams μ ν L_yx L_yy
      ((1 / ν) * ((1 - θ) / θ)) ((1 / μ) * ((1 - θ) / θ)) θ α := by
  obtain ⟨hμ, hν, hLx, hLy, hα, hθ_gt, hθ_lt⟩ := hp
  have hθ_nn : 0 ≤ ogaProxStrongThetaThreshold μ ν L_yx L_yy α :=
    ogaProxStrongThetaThreshold_nonneg hμ hLx hα
  have hθ0 : 0 < θ := lt_of_le_of_lt hθ_nn hθ_gt
  have h1mθ : 0 < 1 - θ := sub_pos.2 hθ_lt
  have hσ : 0 < (1 / ν) * ((1 - θ) / θ) := by positivity
  have hτ : 0 < (1 / μ) * ((1 - θ) / θ) := by positivity
  have hμτ : 1 + μ * ((1 / μ) * ((1 - θ) / θ)) = 1 / θ := by
    field_simp [hμ.ne', hθ0.ne']; ring
  have hνσ : 1 + ν * ((1 / ν) * ((1 - θ) / θ)) = 1 / θ := by
    field_simp [hν.ne', hθ0.ne']; ring
  have hth1 : L_yx / (α * μ + L_yx) < θ :=
    lt_of_le_of_lt (le_max_left _ _) hθ_gt
  have hth2 : (α * L_yx + 2 * L_yy) / (ν + α * L_yx + 2 * L_yy) < θ :=
    lt_of_le_of_lt (le_max_right _ _) hθ_gt
  have hden1 : 0 < α * μ + L_yx := by positivity
  have hden2 : 0 < ν + α * L_yx + 2 * L_yy := by positivity
  have hLx_le : L_yx / α ≤ 1 / ((1 / μ) * ((1 - θ) / θ)) := by
    rw [div_lt_iff₀ hden1] at hth1
    have hmul : (1 - θ) * L_yx < θ * (α * μ) := by linarith
    have hdiv : L_yx / α < μ * θ / (1 - θ) := by
      rw [div_lt_div_iff₀ hα h1mθ]
      linarith
    have hinv : 1 / ((1 / μ) * ((1 - θ) / θ)) = μ * θ / (1 - θ) := by
      field_simp [hμ.ne', hθ0.ne', h1mθ.ne']
    rw [hinv]
    exact hdiv.le
  have hθσ_eq : θ * ((1 / ν) * ((1 - θ) / θ)) = (1 - θ) / ν := by
    field_simp [hν.ne', hθ0.ne']
  have hterm2 : θ * ((1 / ν) * ((1 - θ) / θ)) * (α * L_yx + 2 * L_yy) < 1 := by
    rw [div_lt_iff₀ hden2] at hth2
    rw [hθσ_eq, div_mul_eq_mul_div, div_lt_one hν]
    have hθ_nu : θ * ν < ν := by nlinarith
    linarith
  have hpos : 0 < 1 - θ * ((1 / ν) * ((1 - θ) / θ)) * (α * L_yx + L_yy) := by
    have hnonneg : 0 ≤ θ * ((1 / ν) * ((1 - θ) / θ)) * L_yy := by positivity
    linarith
  have hLy_le : L_yy ≤ (1 - θ * ((1 / ν) * ((1 - θ) / θ)) * (α * L_yx + L_yy)) /
      ((1 / ν) * ((1 - θ) / θ)) := by
    rw [le_div_iff₀ hσ, ← sub_nonneg]
    have hsub : 1 - θ * ((1 / ν) * ((1 - θ) / θ)) * (α * L_yx + L_yy) -
        L_yy * ((1 / ν) * ((1 - θ) / θ)) =
        (ν * θ - ((1 - θ) * L_yy + θ * (1 - θ) * (α * L_yx + L_yy))) / (ν * θ) := by
      field_simp [hν.ne', hθ0.ne']
      ring
    rw [hsub]
    refine div_nonneg ?_ (by positivity)
    rw [div_lt_iff₀ hden2] at hth2
    have hquad : θ * (1 - θ) * (α * L_yx + L_yy) ≤ (1 - θ) * (α * L_yx + L_yy) := by
      nlinarith [show 0 ≤ (1 - θ) * (α * L_yx + L_yy) by positivity]
    linarith
  exact ⟨hμ, hν, hσ, hτ, ⟨hθ0, hθ_lt⟩, hα, hμτ, hνσ, hLx_le, hLy_le, hpos⟩

/-- **Boundedness of OGAProx iterates and ergodic averages** (lines 1317–1322): under
`IsOGAProxStronglyConvexParams`, both `((x^k, y^k))_{k ∈ ℕ}` and
`((\hat{x}_{k+1}, \hat{y}_{k+1}))_{k ∈ ℕ}` have bounded range. -/
theorem theorem_stronglyconvexstronglyconcave_bounded {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ α θ : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexParams μ ν L_yx L_yy α θ)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) :
    Bornology.IsBounded (Set.range (fun k : ℕ ↦
        (ogaProxX Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
            (fun _ ↦ θ) x0 y0 k,
          ogaProxY Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
            (fun _ ↦ θ) x0 y0 k))) ∧
      Bornology.IsBounded (Set.range (fun k : ℕ ↦
        (ergodicAvg (ogaProxWeight (fun _ ↦ θ))
            (ogaProxX Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
              (fun _ ↦ θ) x0 y0) (k + 1),
          ergodicAvg (ogaProxWeight (fun _ ↦ θ))
            (ogaProxY Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
              (fun _ ↦ θ) x0 y0) (k + 1)))) := by
  have hsched := ogaProx_stronglyConvex_params_valid hp
  have hst_pos := ogaProxSigmaTilde_pos hsched
  have hσ : 0 < (1 / ν) * ((1 - θ) / θ) := hsched.2.2.1
  have hτ : 0 < (1 / μ) * ((1 - θ) / θ) := hsched.2.2.2.1
  have hθ : θ ∈ Set.Ioo 0 1 := hsched.2.2.2.2.1
  set σ := (1 / ν) * ((1 - θ) / θ)
  set τ := (1 / μ) * ((1 - θ) / θ)
  set xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set t := ogaProxWeight (fun _ ↦ θ)
  obtain ⟨hxStar, hyStar, hbotStar, htopStar⟩ := hc.saddlePoint_mem_domains hsad
  have hsad_iff := isSaddlePointOn_univ_iff_forall_le.1 hsad
  set C0 : ℝ := (1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2
  have hC0 : 0 ≤ C0 := by positivity
  have hiter_bound : ∀ k : ℕ, 0 < k →
      (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 +
        (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖yStar - ySeq k‖ ^ 2 ≤ C0 := by
    intro k hk
    have hleq := lemma_sconvexsconcave_leq hc hφ_sconv hsched hx0 hy0 hxStar hyStar hk
    have hS_nn : 0 ≤ ∑ i ∈ Finset.range k,
        t i * ((saddleObj Φ g (xSeq (i + 1)) yStar).toReal -
          (saddleObj Φ g xStar (ySeq (i + 1))).toReal) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (ogaProxWeight_pos (fun _ ↦ hθ.1) i).le ?_
      obtain ⟨hxi, hyi⟩ := ogaProx_mem_domains hc (fun _ ↦ θ) (fun _ ↦ hσ) (fun _ ↦ hτ)
        hx0 hy0 (i + 1)
      have h1 : (saddleObj Φ g xStar (ySeq (i + 1))).toReal ≤ (saddleObj Φ g xStar yStar).toReal :=
        EReal.toReal_le_toReal (hsad_iff xStar (ySeq (i + 1))).1
          (hc.saddleObj_ne_bot hxStar hyi) htopStar
      have h2 : (saddleObj Φ g xStar yStar).toReal ≤ (saddleObj Φ g (xSeq (i + 1)) yStar).toReal :=
        EReal.toReal_le_toReal (hsad_iff (xSeq (i + 1)) yStar).2
          hbotStar (hc.saddleObj_ne_top hxi hyStar)
      linarith
    have hpow_le : θ ^ k ≤ 1 := pow_le_one₀ hθ.1.le hθ.2.le
    have hpow_pos : 0 < θ ^ k := pow_pos hθ.1 k
    have hone_le : 1 ≤ 1 / θ ^ k := (one_le_div hpow_pos).2 hpow_le
    have h1 : 0 ≤ (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖yStar - ySeq k‖ ^ 2 := by
      positivity
    have h3 : (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 +
        (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖yStar - ySeq k‖ ^ 2 ≤
      (1 / θ ^ k) * (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 +
        (1 / θ ^ k) * (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖yStar - ySeq k‖ ^ 2 := by
      nlinarith
    linarith [hleq.1, hleq.2]
  have hx_bdd : Bornology.IsBounded (Set.range xSeq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ‖x0‖ (‖xStar‖ + Real.sqrt (2 * τ * C0)), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [xSeq]
    · have hkpos := Nat.pos_of_ne_zero hk
      have h1 : (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 ≤ C0 := by
        have h2 : 0 ≤ (1 / (2 * ogaProxSigmaTilde L_yx L_yy σ θ α)) * ‖yStar - ySeq k‖ ^ 2 := by
          positivity
        linarith [hiter_bound k hkpos]
      have hsq : ‖xSeq k - xStar‖ ^ 2 ≤ 2 * τ * C0 := by
        rw [norm_sub_rev]
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * τ by positivity)
        have hne : 2 * τ ≠ 0 := by positivity
        rwa [← mul_assoc, mul_one_div_cancel hne, one_mul] at hmul
      have hnorm : ‖xSeq k - xStar‖ ≤ Real.sqrt (2 * τ * C0) :=
        (Real.le_sqrt_of_sq_le hsq)
      have htri : ‖xSeq k‖ ≤ ‖xStar‖ + Real.sqrt (2 * τ * C0) := by
        calc ‖xSeq k‖ = ‖xStar + (xSeq k - xStar)‖ := by abel_nf
          _ ≤ ‖xStar‖ + ‖xSeq k - xStar‖ := norm_add_le _ _
          _ ≤ ‖xStar‖ + Real.sqrt (2 * τ * C0) := by linarith
      exact htri.trans (le_max_right _ _)
  have hy_bdd : Bornology.IsBounded (Set.range ySeq) := by
    rw [isBounded_iff_forall_norm_le]
    set σT := ogaProxSigmaTilde L_yx L_yy σ θ α
    refine ⟨max ‖y0‖ (‖yStar‖ + Real.sqrt (2 * σT * C0)), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ySeq]
    · have hkpos := Nat.pos_of_ne_zero hk
      have h1 : (1 / (2 * σT)) * ‖yStar - ySeq k‖ ^ 2 ≤ C0 := by
        have h2 : 0 ≤ (1 / (2 * τ)) * ‖xStar - xSeq k‖ ^ 2 := by positivity
        linarith [hiter_bound k hkpos]
      have hsq : ‖ySeq k - yStar‖ ^ 2 ≤ 2 * σT * C0 := by
        rw [norm_sub_rev]
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * σT by positivity)
        have hne : 2 * σT ≠ 0 := by positivity
        rwa [← mul_assoc, mul_one_div_cancel hne, one_mul] at hmul
      have hnorm : ‖ySeq k - yStar‖ ≤ Real.sqrt (2 * σT * C0) :=
        Real.le_sqrt_of_sq_le hsq
      have htri : ‖ySeq k‖ ≤ ‖yStar‖ + Real.sqrt (2 * σT * C0) := by
        calc ‖ySeq k‖ = ‖yStar + (ySeq k - yStar)‖ := by abel_nf
          _ ≤ ‖yStar‖ + ‖ySeq k - yStar‖ := norm_add_le _ _
          _ ≤ ‖yStar‖ + Real.sqrt (2 * σT * C0) := by linarith
      exact htri.trans (le_max_right _ _)
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun _ ↦ hθ.1) i).le
  have ht0 : 0 < t 0 := ogaProxWeight_pos (fun _ ↦ hθ.1) 0
  have hxHat_bdd := isBounded_range_ergodicAvg ht_nn ht0 hx_bdd
  have hyHat_bdd := isBounded_range_ergodicAvg ht_nn ht0 hy_bdd
  refine ⟨?_, ?_⟩
  · exact (hx_bdd.prod hy_bdd).subset (by rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩)
  · exact (hxHat_bdd.prod hyHat_bdd).subset (by rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩)

/-- **Two-sided ergodic saddle-value bound of Theorem 3.7** (repaired lower-bound sign `+ (1 / (2σ))
‖y^* - y^0‖^2`, lines 1295–1301): holds for every `0 < k`. -/
theorem theorem_stronglyconvexstronglyconcave_bound {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ α θ : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexParams μ ν L_yx L_yy α θ)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {k : ℕ} (hk : 0 < k) :
    let xHat := ergodicAvg (ogaProxWeight (fun _ ↦ θ))
      (ogaProxX Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
        (fun _ ↦ θ) x0 y0) k;
    let yHat := ergodicAvg (ogaProxWeight (fun _ ↦ θ))
      (ogaProxY Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
        (fun _ ↦ θ) x0 y0) k;
    -θ ^ (k - 1) *
        ((1 / (2 * ((1 / μ) * ((1 - θ) / θ)))) * ‖xHat - x0‖ ^ 2 +
          (1 / (2 * ((1 / ν) * ((1 - θ) / θ)))) * ‖yStar - y0‖ ^ 2) ≤
        (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ∧
      (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ≤
        θ ^ (k - 1) *
          ((1 / (2 * ((1 / μ) * ((1 - θ) / θ)))) * ‖xStar - x0‖ ^ 2 +
            (1 / (2 * ((1 / ν) * ((1 - θ) / θ)))) * ‖yHat - y0‖ ^ 2) := by
  have hsched := ogaProx_stronglyConvex_params_valid hp
  set σ := (1 / ν) * ((1 - θ) / θ)
  set τ := (1 / μ) * ((1 - θ) / θ)
  set xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set t := ogaProxWeight (fun _ ↦ θ)
  set xHat := ergodicAvg t xSeq k
  set yHat := ergodicAvg t ySeq k
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun _ ↦ hsched.2.2.2.2.1.1) i).le
  have ht0 : 0 < t 0 := ogaProxWeight_pos (fun _ ↦ hsched.2.2.2.2.1.1) 0
  obtain ⟨hxStar, hyStar, _, _⟩ := hc.saddlePoint_mem_domains hsad
  obtain ⟨hxHat, hyHat⟩ := ogaProx_ergodicAvg_mem_domains hc (fun _ ↦ θ)
    (fun _ ↦ hsched.2.2.1) (fun _ ↦ hsched.2.2.2.1) hx0 hy0 ht_nn ht0 hk
  obtain ⟨hub, hlb⟩ := ogaProx_ergodic_sub_saddle_bounds hc hsad (fun _ ↦ θ)
    (fun _ ↦ hsched.2.2.1) (fun _ ↦ hsched.2.2.2.1) hx0 hy0 ht_nn ht0 hk
  have hS_pos : 0 < ∑ i ∈ Finset.range k, t i := sum_weights_pos ht_nn ht0 hk
  have hsum_t_ge : 1 / θ ^ (k - 1) ≤ ∑ i ∈ Finset.range k, t i := by
    have hk1_mem : k - 1 ∈ Finset.range k := Finset.mem_range.2 (Nat.sub_lt hk Nat.one_pos)
    calc 1 / θ ^ (k - 1) = t (k - 1) :=
          (lemma_sconvexsconcave_tk hsched.2.2.2.2.1.1.ne' (k - 1)).symm
      _ ≤ ∑ i ∈ Finset.range k, t i := Finset.single_le_sum (fun i _ ↦ ht_nn i) hk1_mem
  have hinv_le : (∑ i ∈ Finset.range k, t i)⁻¹ ≤ θ ^ (k - 1) := by
    have hpow_pos : 0 < θ ^ (k - 1) := pow_pos hsched.2.2.2.2.1.1 (k - 1)
    calc (∑ i ∈ Finset.range k, t i)⁻¹ ≤ (1 / θ ^ (k - 1))⁻¹ :=
          inv_anti₀ (div_pos one_pos hpow_pos) hsum_t_ge
      _ = θ ^ (k - 1) := by rw [one_div, inv_inv]
  have hleq1 := lemma_sconvexsconcave_leq hc hφ_sconv hsched hx0 hy0 hxStar hyHat hk
  have hleq2 := lemma_sconvexsconcave_leq hc hφ_sconv hsched hx0 hy0 hxHat hyStar hk
  have hrhs1_nn : 0 ≤ (1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yHat - y0‖ ^ 2 :=
    add_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos zero_lt_two hsched.2.2.2.1).le)
      (sq_nonneg _)) (mul_nonneg (div_nonneg zero_le_one (mul_pos zero_lt_two hsched.2.2.1).le)
      (sq_nonneg _))
  have hrhs2_nn : 0 ≤ (1 / (2 * τ)) * ‖xHat - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2 :=
    add_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos zero_lt_two hsched.2.2.2.1).le)
      (sq_nonneg _)) (mul_nonneg (div_nonneg zero_le_one (mul_pos zero_lt_two hsched.2.2.1).le)
      (sq_nonneg _))
  have hupper : (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal ≤
      θ ^ (k - 1) * ((1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yHat - y0‖ ^ 2) := by
    calc (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal
        ≤ (∑ i ∈ Finset.range k, t i)⁻¹ *
            ∑ j ∈ Finset.range k,
              t j * ((saddleObj Φ g (xSeq (j + 1)) yHat).toReal -
                (saddleObj Φ g xStar (ySeq (j + 1))).toReal) := hub
      _ ≤ (∑ i ∈ Finset.range k, t i)⁻¹ *
            ((1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yHat - y0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hleq1.1.trans hleq1.2) (inv_nonneg.2 hS_pos.le)
      _ ≤ θ ^ (k - 1) * ((1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yHat - y0‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le hrhs1_nn
  have hlower :
      -θ ^ (k - 1) * ((1 / (2 * τ)) * ‖xHat - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2) ≤
      (saddleObj Φ g xHat yHat).toReal - (saddleObj Φ g xStar yStar).toReal := by
    have hsub : (saddleObj Φ g xStar yStar).toReal - (saddleObj Φ g xHat yHat).toReal ≤
        θ ^ (k - 1) * ((1 / (2 * τ)) * ‖xHat - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2) := by
      calc (saddleObj Φ g xStar yStar).toReal - (saddleObj Φ g xHat yHat).toReal
          ≤ (∑ i ∈ Finset.range k, t i)⁻¹ *
              ∑ j ∈ Finset.range k,
                t j * ((saddleObj Φ g (xSeq (j + 1)) yStar).toReal -
                  (saddleObj Φ g xHat (ySeq (j + 1))).toReal) := hlb
        _ ≤ (∑ i ∈ Finset.range k, t i)⁻¹ *
              ((1 / (2 * τ)) * ‖xHat - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hleq2.1.trans hleq2.2) (inv_nonneg.2 hS_pos.le)
        _ ≤ θ ^ (k - 1) * ((1 / (2 * τ)) * ‖xHat - x0‖ ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le hrhs2_nn
    linarith
  exact ⟨hlower, hupper⟩

/-- **Theorem 3.7** (`\label{theorem:stronglyconvexstronglyconcave}`, lines 1282–1308): under
`IsOGAProxStronglyConvexParams`, the OGAProx iterates `(x^k, y^k)` and ergodic averages
`(\hat{x}_{k+1}, \hat{y}_{k+1})` are bounded, the ergodic saddle-point objective value gap
satisfies the repaired two-sided exponential bound, has asymptotic rate `O(θ^k)` as `k → ∞`,
and `f(\hat{x}_{k+1}, \hat{y}_{k+1})` converges linearly to `f(x^*, y^*)` both in `.toReal` and
in `EReal`. -/
theorem theorem_stronglyconvexstronglyconcave {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy μ α θ : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hφ_sconv : ∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ Φ x y))
    (hp : IsOGAProxStronglyConvexParams μ ν L_yx L_yy α θ)
    {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) xStar yStar)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) :
    let xHat := ergodicAvg (ogaProxWeight (fun _ ↦ θ))
      (ogaProxX Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
        (fun _ ↦ θ) x0 y0);
    let yHat := ergodicAvg (ogaProxWeight (fun _ ↦ θ))
      (ogaProxY Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ)) (fun _ ↦ (1 / μ) * ((1 - θ) / θ))
        (fun _ ↦ θ) x0 y0);
    Bornology.IsBounded (Set.range (ogaProxIter Φ g (fun _ ↦ (1 / ν) * ((1 - θ) / θ))
        (fun _ ↦ (1 / μ) * ((1 - θ) / θ)) (fun _ ↦ θ) x0 y0)) ∧
    Bornology.IsBounded (Set.range (fun k : ℕ ↦ (xHat (k + 1), yHat (k + 1)))) ∧
    (∀ {k : ℕ}, 0 < k →
      -θ ^ (k - 1) *
          ((1 / (2 * ((1 / μ) * ((1 - θ) / θ)))) * ‖xHat k - x0‖ ^ 2 +
            (1 / (2 * ((1 / ν) * ((1 - θ) / θ)))) * ‖yStar - y0‖ ^ 2) ≤
        (saddleObj Φ g (xHat k) (yHat k)).toReal - (saddleObj Φ g xStar yStar).toReal ∧
      (saddleObj Φ g (xHat k) (yHat k)).toReal - (saddleObj Φ g xStar yStar).toReal ≤
        θ ^ (k - 1) *
          ((1 / (2 * ((1 / μ) * ((1 - θ) / θ)))) * ‖xStar - x0‖ ^ 2 +
            (1 / (2 * ((1 / ν) * ((1 - θ) / θ)))) * ‖yHat k - y0‖ ^ 2)) ∧
    ((fun k : ℕ ↦ (saddleObj Φ g (xHat (k + 1)) (yHat (k + 1))).toReal -
      (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ θ ^ k)) ∧
    Tendsto (fun k : ℕ ↦ (saddleObj Φ g (xHat (k + 1)) (yHat (k + 1))).toReal)
      atTop (𝓝 (saddleObj Φ g xStar yStar).toReal) ∧
    Tendsto (fun k : ℕ ↦ saddleObj Φ g (xHat (k + 1)) (yHat (k + 1)))
      atTop (𝓝 (saddleObj Φ g xStar yStar)) := by
  dsimp only
  have hsched := ogaProx_stronglyConvex_params_valid hp
  have hθ : θ ∈ Set.Ioo 0 1 := hsched.2.2.2.2.1
  have hσ : 0 < (1 / ν) * ((1 - θ) / θ) := hsched.2.2.1
  have hτ : 0 < (1 / μ) * ((1 - θ) / θ) := hsched.2.2.2.1
  set t := ogaProxWeight (fun _ ↦ θ)
  set σ := (1 / ν) * ((1 - θ) / θ)
  set τ := (1 / μ) * ((1 - θ) / θ)
  set xSeq := ogaProxX Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  set ySeq := ogaProxY Φ g (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ θ) x0 y0
  obtain ⟨hb_iter, hb_hat⟩ :=
    theorem_stronglyconvexstronglyconcave_bounded hc hφ_sconv hp hsad hx0 hy0
  have hbdd := hb_hat
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨B, hB⟩ := hbdd
  set M : ℝ := max
    ((1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 + (1 / (2 * σ)) * (B + ‖y0‖) ^ 2)
    ((1 / (2 * τ)) * (B + ‖x0‖) ^ 2 + (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left (by positivity)
  have habs_le : ∀ k : ℕ,
      |(saddleObj Φ g (ergodicAvg t xSeq (k + 1)) (ergodicAvg t ySeq (k + 1))).toReal -
        (saddleObj Φ g xStar yStar).toReal| ≤ M * θ ^ k := by
    intro k
    have hbk := theorem_stronglyconvexstronglyconcave_bound hc hφ_sconv hp hsad hx0 hy0
      (Nat.succ_pos k)
    simp only [Nat.succ_sub_one] at hbk
    have hpair : ‖(ergodicAvg t xSeq (k + 1), ergodicAvg t ySeq (k + 1))‖ ≤ B := hB _ ⟨k, rfl⟩
    have hx_le : ‖ergodicAvg t xSeq (k + 1)‖ ≤ B :=
      (le_max_left ‖ergodicAvg t xSeq (k + 1)‖ ‖ergodicAvg t ySeq (k + 1)‖).trans hpair
    have hy_le : ‖ergodicAvg t ySeq (k + 1)‖ ≤ B :=
      (le_max_right ‖ergodicAvg t xSeq (k + 1)‖ ‖ergodicAvg t ySeq (k + 1)‖).trans hpair
    have hx_norm : ‖ergodicAvg t xSeq (k + 1) - x0‖ ≤ B + ‖x0‖ :=
      (norm_sub_le _ _).trans (add_le_add hx_le le_rfl)
    have hy_norm : ‖ergodicAvg t ySeq (k + 1) - y0‖ ≤ B + ‖y0‖ :=
      (norm_sub_le _ _).trans (add_le_add hy_le le_rfl)
    have hub_M :
        (1 / (2 * τ)) * ‖xStar - x0‖ ^ 2 +
          (1 / (2 * σ)) * ‖ergodicAvg t ySeq (k + 1) - y0‖ ^ 2 ≤ M := by
      have hsq : ‖ergodicAvg t ySeq (k + 1) - y0‖ ^ 2 ≤ (B + ‖y0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity))).trans
        (le_max_left _ _)
    have hlb_M :
        (1 / (2 * τ)) * ‖ergodicAvg t xSeq (k + 1) - x0‖ ^ 2 +
          (1 / (2 * σ)) * ‖yStar - y0‖ ^ 2 ≤ M := by
      have hsq : ‖ergodicAvg t xSeq (k + 1) - x0‖ ^ 2 ≤ (B + ‖x0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
      exact (add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) le_rfl).trans
        (le_max_right _ _)
    have hpow_nn : 0 ≤ θ ^ k := pow_nonneg hθ.1.le k
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [hbk.1]
    · nlinarith [hbk.2]
  have hbigO :
      (fun k : ℕ ↦
        (saddleObj Φ g (ergodicAvg t xSeq (k + 1)) (ergodicAvg t ySeq (k + 1))).toReal -
          (saddleObj Φ g xStar yStar).toReal) =O[atTop] (fun k : ℕ ↦ θ ^ k) := by
    refine IsBigO.of_bound M (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hθ.1.le k)]
    exact habs_le k
  have hzero : Tendsto (fun k : ℕ ↦ θ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  have hlim_sub : Tendsto (fun k : ℕ ↦
      (saddleObj Φ g (ergodicAvg t xSeq (k + 1)) (ergodicAvg t ySeq (k + 1))).toReal -
        (saddleObj Φ g xStar yStar).toReal) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using habs_le k)
      ((hzero.const_mul M).trans (by simp))
  have hlim_real : Tendsto (fun k : ℕ ↦
      (saddleObj Φ g (ergodicAvg t xSeq (k + 1)) (ergodicAvg t ySeq (k + 1))).toReal)
      atTop (𝓝 (saddleObj Φ g xStar yStar).toReal) := by
    simpa using hlim_sub.add_const (saddleObj Φ g xStar yStar).toReal
  obtain ⟨_, _, hbotStar, htopStar⟩ := hc.saddlePoint_mem_domains hsad
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun _ ↦ hθ.1) i).le
  have ht0 : 0 < t 0 := ogaProxWeight_pos (fun _ ↦ hθ.1) 0
  have hlim_ereal : Tendsto (fun k : ℕ ↦
      saddleObj Φ g (ergodicAvg t xSeq (k + 1)) (ergodicAvg t ySeq (k + 1)))
      atTop (𝓝 (saddleObj Φ g xStar yStar)) := by
    have hcoe := EReal.tendsto_coe.2 hlim_real
    rw [EReal.coe_toReal htopStar hbotStar] at hcoe
    refine hcoe.congr fun k ↦ ?_
    obtain ⟨hxk, hyk⟩ := ogaProx_ergodicAvg_mem_domains hc (fun _ ↦ θ) (fun _ ↦ hσ) (fun _ ↦ hτ)
      hx0 hy0 ht_nn ht0 (Nat.succ_pos k)
    exact EReal.coe_toReal (hc.saddleObj_ne_top hxk hyk) (hc.saddleObj_ne_bot hxk hyk)
  exact ⟨hb_iter, hb_hat,
    fun hk ↦ theorem_stronglyconvexstronglyconcave_bound hc hφ_sconv hp hsad hx0 hy0 hk,
    hbigO, hlim_real, hlim_ereal⟩

/-! ### 3. Section 3.2 errata counterexamples on `ℝ × ℝ` -/

private lemma scalar_half_sq_strongConvex (c r : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith 1
      (fun u : ℝ ↦ (((1 / 2 : ℝ) * (u - c) ^ 2 + r : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp hq ⊢
  have hlin : (1 / 2 : ℝ) * ((a * p.1 + b * q.1) - c) ^ 2 + r -
      (1 / 2 : ℝ) * (a * p.1 + b * q.1) ^ 2 =
      a * ((1 / 2 : ℝ) * (p.1 - c) ^ 2 + r - (1 / 2 : ℝ) * p.1 ^ 2) +
        b * ((1 / 2 : ℝ) * (q.1 - c) ^ 2 + r - (1 / 2 : ℝ) * q.1 ^ 2) := by
    linear_combination ((1 / 2 : ℝ) * c ^ 2 + r) * hab.symm
  nlinarith

private lemma scalar_half_sq_proximalMap_one (c z : ℝ) :
    TauCeti.proximalMap (fun u : ℝ ↦ (((1 / 2 : ℝ) * (u - c) ^ 2 : ℝ) : EReal)) 1 z =
      (z + c) / 2 := by
  have hsq_id (u : ℝ) :
      (1 / 2 : ℝ) * (u - c) ^ 2 + (z - u) ^ 2 / (2 * (1 : ℝ≥0)) =
        ((z - c) ^ 2 / 4) + (u - (z + c) / 2) ^ 2 := by
    norm_num; ring
  have hres : TauCeti.moreauYosidaResolvent
      (fun u : ℝ ↦ (((1 / 2 : ℝ) * (u - c) ^ 2 : ℝ) : EReal)) 1 z = {(z + c) / 2} := by
    ext u
    rw [TauCeti.mem_moreauYosidaResolvent_iff, mem_singleton_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (show (0 : ℝ≥0) < 1 by norm_num),
      ← EReal.coe_add, EReal.coe_le_coe_iff, Real.dist_eq, sq_abs]
    constructor
    · intro hu
      have h0 := hu ((z + c) / 2)
      rw [hsq_id u, hsq_id ((z + c) / 2)] at h0
      nlinarith [sq_nonneg (u - (z + c) / 2)]
    · rintro rfl w
      rw [hsq_id ((z + c) / 2), hsq_id w]
      nlinarith [sq_nonneg (w - (z + c) / 2)]
  have hne : (TauCeti.moreauYosidaResolvent
      (fun u : ℝ ↦ (((1 / 2 : ℝ) * (u - c) ^ 2 : ℝ) : EReal)) 1 z).Nonempty := by
    rw [hres]; exact singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [hres, mem_singleton_iff] at hmem

private lemma scalar_const_coupling (c : ℝ) :
    IsOGAProxCoupling (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - c) ^ 2 : ℝ) : EReal))
      (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) 1 0 0 := by
  have hg_sconv : VariationalAnalysis.IsStronglyConvexWith 1
      (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) := by
    simpa using scalar_half_sq_strongConvex 0 0
  have hg_cont : Continuous (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) :=
    EReal.continuous_coe_iff.2 (by fun_prop)
  have hphi_cont : Continuous (fun x : ℝ ↦ (((1 / 2 : ℝ) * (x - c) ^ 2 : ℝ) : EReal)) :=
    EReal.continuous_coe_iff.2 (by fun_prop)
  have hepi : Convex ℝ {p : ℝ × ℝ | (((1 / 2 : ℝ) * (p.1 - c) ^ 2 : ℝ) : EReal) ≤ p.2} := by
    convert (scalar_half_sq_strongConvex c 0).convex_epigraph zero_le_one using 2
    simp
  refine ⟨fun _ _ ↦ EReal.coe_ne_bot _, ⟨(0, 0), EReal.coe_ne_top _⟩,
    zero_le_one, le_rfl, le_rfl,
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    hg_cont.lowerSemicontinuous, hg_sconv,
    fun _ _ ↦ TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    fun _ _ ↦ hepi,
    fun _ _ ↦ hphi_cont.lowerSemicontinuous,
    ?_, fun _ _ _ ↦ EReal.coe_ne_top _,
    fun _ _ ↦ concaveOn_const _ convex_univ,
    fun _ _ ↦ differentiable_const _,
    fun x x' _ _ y y' _ _ ↦ by simp [gradYPhi_def]⟩
  have hdom : domPhiProj (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - c) ^ 2 : ℝ) : EReal)) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact ⟨0, EReal.coe_ne_top _⟩
  rw [hdom]
  exact isClosed_univ

/-- **Erratum counterexample for Lemma 3.6(ii)–(iii)** (`\label{lemma:sconvexsconcave:sum}` and
`\label{lemma:sconvexsconcave:leq}`, lines 1220, 1233–1234, 1265 of `arXiv:2310.20146v1`):
on `ℝ × ℝ` with `Φ(x, y) = (1/2)(x - 1)^2`, `g(y) = (1/2) y^2`, `μ = ν = α = τ = σ = 1`,
`θ = 1/2`, `(x^0, y^0) = (0, 0)`, `(x, y) = (3/4, 0)`, and `k = 2`, all standing assumptions hold,
the true running-index (`i + 1`) sum equals `3 / 32 > 0`, whereas the printed fixed-index (`k + 1`)
sum equals `-9 / 128 < 0`. -/
theorem errata_lemma_sconvexsconcave_fixed_index :
    let Φ : ℝ → ℝ → EReal := fun x _ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)
    let σs : ℕ → ℝ := fun _ ↦ 1
    let τs : ℕ → ℝ := fun _ ↦ 1
    let θs : ℕ → ℝ := fun _ ↦ 1 / 2
    let xSeq := ogaProxX Φ g σs τs θs 0 0
    let ySeq := ogaProxY Φ g σs τs θs 0 0
    IsOGAProxCoupling Φ g 1 0 0 ∧
      (∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith 1 (fun x ↦ Φ x y)) ∧
      IsOGAProxStronglyConvexScheduleParams 1 1 0 0 1 1 (1 / 2) 1 ∧
      (∑ i ∈ Finset.range 2,
          ogaProxWeight θs i *
            ((saddleObj Φ g (xSeq (i + 1)) 0).toReal -
              (saddleObj Φ g (3 / 4) (ySeq (i + 1))).toReal)) = 3 / 32 ∧
      (∑ i ∈ Finset.range 2,
          ogaProxWeight θs i *
            ((saddleObj Φ g (xSeq (2 + 1)) 0).toReal -
              (saddleObj Φ g (3 / 4) (ySeq (2 + 1))).toReal)) = -9 / 128 := by
  dsimp only
  have hsched : IsOGAProxStronglyConvexScheduleParams 1 1 0 0 1 1 (1 / 2) 1 := by
    rw [isOGAProxStronglyConvexScheduleParams_def]
    norm_num
  have hgrad0 : ∀ x y : ℝ,
      gradYPhi (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal)) x y = 0 := by
    intro x y
    rw [gradYPhi_def]
    simp only [EReal.toReal_coe]
    exact (hasGradientAt_const y ((1 / 2 : ℝ) * (x - 1) ^ 2)).gradient
  have hy_step : ∀ j : ℕ,
      ogaProxY (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 0 j = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ogaProxY_succ_of_nonneg _ _ _ _ _ _ zero_le_one]
      simp only [hgrad0, smul_zero, sub_self, add_zero, ih]
      have h1 : (⟨(1 : ℝ), zero_le_one⟩ : ℝ≥0) = (1 : ℝ≥0) := rfl
      rw [h1]
      have hfun : (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) =
          (fun u : ℝ ↦ (((1 / 2 : ℝ) * (u - 0) ^ 2 : ℝ) : EReal)) := by
        ext y; simp
      rw [hfun, scalar_half_sq_proximalMap_one]
      norm_num
  have hx_step : ∀ j : ℕ,
      ogaProxX (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 0 (j + 1) =
      (ogaProxX (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 0 j + 1) / 2 := by
    intro j
    rw [ogaProxX_succ_of_nonneg _ _ _ _ _ _ zero_le_one]
    have h1 : (⟨(1 : ℝ), zero_le_one⟩ : ℝ≥0) = (1 : ℝ≥0) := rfl
    rw [h1]
    simp only [saddleObj_apply, hy_step]
    have hg0 : (((1 / 2 : ℝ) * (0 : ℝ) ^ 2 : ℝ) : EReal) = 0 := by norm_num
    simp only [hg0, sub_zero]
    exact scalar_half_sq_proximalMap_one 1 _
  have hx0 : ogaProxX (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal))
      (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 0 0 = 0 := rfl
  have hx1 := hx_step 0
  rw [hx0] at hx1
  have hx2 := hx_step 1
  rw [hx1] at hx2
  have hx3 := hx_step 2
  rw [hx2] at hx3
  have ht0 : ogaProxWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)) 0 = 1 :=
    ogaProxWeight_zero (by norm_num)
  have ht1 : ogaProxWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)) 1 = 2 := by
    rw [lemma_sconvexsconcave_tk (by norm_num) 1]; norm_num
  have hphi_sconv : ∀ (y : ℝ), (fun u : ℝ ↦ (((1 / 2 : ℝ) * u ^ 2 : ℝ) : EReal)) y ≠ ⊤ →
      VariationalAnalysis.IsStronglyConvexWith 1
        (fun x : ℝ ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal)) := by
    intro _ _
    convert scalar_half_sq_strongConvex 1 0 using 1
    ext x; simp
  refine ⟨scalar_const_coupling 1, hphi_sconv, hsched, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ht0, ht1, hy_step, hx1, hx2, saddleObj_apply, ← EReal.coe_sub, EReal.toReal_coe]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ht0, ht1, hy_step, hx3, saddleObj_apply, ← EReal.coe_sub, EReal.toReal_coe]
    norm_num

private lemma scalar_quad_proximalMap_one (b c z : ℝ) :
    TauCeti.proximalMap (fun u : ℝ ↦ (((1 / 2 : ℝ) * u ^ 2 + b * u + c : ℝ) : EReal)) 1 z =
      (z - b) / 2 := by
  have hsq (u : ℝ) : (1 / 2 : ℝ) * u ^ 2 + b * u + c + (z - u) ^ 2 / (2 * (1 : ℝ≥0)) =
      (c + z ^ 2 / 2 - (z - b) ^ 2 / 4) + (u - (z - b) / 2) ^ 2 := by norm_num; ring
  have hres : TauCeti.moreauYosidaResolvent (fun u : ℝ ↦
      (((1 / 2 : ℝ) * u ^ 2 + b * u + c : ℝ) : EReal)) 1 z = {(z - b) / 2} := by
    ext u; rw [TauCeti.mem_moreauYosidaResolvent_iff, mem_singleton_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and, ← EReal.coe_add,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (show (0 : ℝ≥0) < 1 by norm_num),
      EReal.coe_le_coe_iff, Real.dist_eq, sq_abs]
    refine ⟨fun hu ↦ ?_, fun h w ↦ ?_⟩
    · have h0 := hu ((z - b) / 2)
      rw [hsq u, hsq ((z - b) / 2)] at h0; nlinarith [sq_nonneg (u - (z - b) / 2)]
    · rw [h, hsq ((z - b) / 2), hsq w]; nlinarith [sq_nonneg (w - (z - b) / 2)]
  have hmem := TauCeti.proximalMap_mem_of_nonempty (by rw [hres]; exact singleton_nonempty _)
  rwa [hres, mem_singleton_iff] at hmem

/-- **Erratum counterexample for the printed inequalities in Lemma 3.6(ii)–(iii)**
(`fconvergence.tex:1220, 1233-1237, 1265` of `arXiv:2310.20146v1`): with
`Φ(x, y) = x y + (1/2) x^2`, `g(y) = (1/2) y^2`, `μ = ν = L_yx = σ = τ = α = 1`, `L_yy = 0`,
`θ = 1/2`, `(x^0, y^0) = (1, 1)`, `(x, y) = (1, 0)`, and `k = 1`, all standing assumptions hold,
`printedLHS = -91 / 128`, and `rhs_ii = rhs_iii = -1`, so both printed inequalities fail. -/
theorem errata_lemma_sconvexsconcave_printed_ineq_false :
    let Φ : ℝ → ℝ → EReal := fun x y ↦ (((x * y + (1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
    let g : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)
    let σs : ℕ → ℝ := fun _ ↦ 1; let τs : ℕ → ℝ := fun _ ↦ 1; let θs : ℕ → ℝ := fun _ ↦ 1 / 2
    let xSeq := ogaProxX Φ g σs τs θs 1 1; let ySeq := ogaProxY Φ g σs τs θs 1 1
    let printedLHS := ∑ i ∈ Finset.range 1, ogaProxWeight θs i *
      ((saddleObj Φ g (xSeq (1 + 1)) 0).toReal - (saddleObj Φ g 1 (ySeq (1 + 1))).toReal)
    let rhs_ii := (1 / (2 * 1)) * ‖(1 : ℝ) - 1‖ ^ 2 + (1 / (2 * 1)) * ‖(0 : ℝ) - 1‖ ^ 2 -
      (1 / (1 / 2 : ℝ) ^ 1) * (1 / (2 * 1)) * ‖(1 : ℝ) - xSeq 1‖ ^ 2 -
      (1 / (1 / 2 : ℝ) ^ 1) * ((1 - (1 / 2) * 1 * (1 * 1 + 0)) / (2 * 1)) * ‖(0 : ℝ) - ySeq 1‖ ^ 2 -
      (1 / (2 * (1 / 2 : ℝ) ^ (1 - 1))) * (1 / 1 - 1 / 1) * ‖xSeq 1 - xSeq (1 - 1)‖ ^ 2 -
      (1 / (2 * (1 / 2 : ℝ) ^ (1 - 1))) * (1 / ogaProxSigmaTilde 1 0 1 (1 / 2) 1 - 0) *
        ‖ySeq 1 - ySeq (1 - 1)‖ ^ 2
    let rhs_iii := (1 / (2 * 1)) * ‖(1 : ℝ) - 1‖ ^ 2 + (1 / (2 * 1)) * ‖(0 : ℝ) - 1‖ ^ 2 -
      (1 / (1 / 2 : ℝ) ^ 1) * (1 / (2 * 1)) * ‖(1 : ℝ) - xSeq 1‖ ^ 2 -
      (1 / (1 / 2 : ℝ) ^ 1) * (1 / (2 * ogaProxSigmaTilde 1 0 1 (1 / 2) 1)) * ‖(0 : ℝ) - ySeq 1‖ ^ 2
    IsOGAProxCoupling Φ g 1 1 0 ∧
      (∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith 1 (fun x ↦ Φ x y)) ∧
      IsOGAProxStronglyConvexScheduleParams 1 1 1 0 1 1 (1 / 2) 1 ∧
      (1 : ℝ) ∈ domPhiProj Φ ∧ g 1 ≠ ⊤ ∧ (1 : ℝ) ∈ domPhiProj Φ ∧ g 0 ≠ ⊤ ∧
      ySeq 1 = 1 ∧ xSeq 1 = 0 ∧ ySeq 2 = 1 / 4 ∧ xSeq 2 = -1 / 8 ∧ printedLHS = -91 / 128 ∧
      rhs_ii = -1 ∧ rhs_iii = -1 ∧ ¬ (printedLHS ≤ rhs_ii) ∧ ¬ (printedLHS ≤ rhs_iii) := by
  intro Φ g σs τs θs xSeq ySeq printedLHS rhs_ii rhs_iii
  have hphi_sconv (y : ℝ) : VariationalAnalysis.IsStronglyConvexWith 1 (fun x ↦ Φ x y) := by
    convert scalar_half_sq_strongConvex (-y) (-((1 / 2 : ℝ) * y ^ 2)) using 1
    ext x; simp only [Φ]; congr 1; ring
  have hd (x y : ℝ) : HasGradientAt (fun z : ℝ ↦ (Φ x z).toReal) x y := by
    rw [show (fun z : ℝ ↦ (Φ x z).toReal) = fun z : ℝ ↦ x * z + (1 / 2 : ℝ) * x ^ 2 from
      funext fun z ↦ EReal.toReal_coe _, hasGradientAt_iff_hasFDerivAt]
    exact (((hasFDerivAt_id y).const_mul x).add_const _).congr_fderiv (by ext; simp [mul_comm])
  have hgrad (x y : ℝ) : gradYPhi Φ x y = x := (hd x y).gradient
  have hdom : domPhiProj Φ = Set.univ := Set.eq_univ_iff_forall.2 fun _ ↦ ⟨0, EReal.coe_ne_top _⟩
  have hc : IsOGAProxCoupling Φ g 1 1 0 := by
    refine ⟨fun _ _ ↦ EReal.coe_ne_bot _, ⟨(0, 0), EReal.coe_ne_top _⟩, zero_le_one, zero_le_one,
      le_rfl, TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous,
      by convert scalar_half_sq_strongConvex 0 0 using 1; ext y; simp [g],
      fun _ _ ↦ TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      fun y _ ↦ (hphi_sconv y).convex_epigraph zero_le_one,
      fun y _ ↦ (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous,
      hdom ▸ isClosed_univ, fun _ _ _ ↦ EReal.coe_ne_top _, fun x _ ↦ ⟨convex_univ,
        fun y _ z _ a b _ _ hab ↦ le_of_eq (by
          simp only [Φ, EReal.toReal_coe, smul_eq_mul]
          linear_combination ((1 / 2 : ℝ) * x ^ 2) * hab)⟩,
      fun x _ y ↦ (hd x y).differentiableAt, fun x x' _ _ y y' _ _ ↦ by simp [hgrad]⟩
  have hsched : IsOGAProxStronglyConvexScheduleParams 1 1 1 0 1 1 (1 / 2) 1 := by
    rw [isOGAProxStronglyConvexScheduleParams_def]; norm_num
  have hx0 : xSeq 0 = 1 := rfl; have hy0 : ySeq 0 = 1 := rfl
  have h1 : (⟨(1 : ℝ), zero_le_one⟩ : ℝ≥0) = (1 : ℝ≥0) := rfl
  have hy_step (k : ℕ) : ySeq (k + 1) =
      (ySeq k + ((3 / 2 : ℝ) * xSeq k - (1 / 2 : ℝ) * prevIdx xSeq k)) / 2 := by
    dsimp only [ySeq]; rw [ogaProxY_succ_of_nonneg Φ g τs θs 1 1 zero_le_one]
    simp only [xSeq, σs, τs, θs, hgrad, smul_eq_mul]
    rw [h1, show g = fun u : ℝ ↦ (((1 / 2 : ℝ) * u ^ 2 + 0 * u + 0 : ℝ) : EReal) from
      funext fun u ↦ by simp [g], scalar_quad_proximalMap_one]; ring
  have hx_step (k : ℕ) : xSeq (k + 1) = (xSeq k - ySeq (k + 1)) / 2 := by
    dsimp only [xSeq]; rw [ogaProxX_succ_of_nonneg Φ g σs θs 1 1 zero_le_one, h1]
    convert scalar_quad_proximalMap_one (ySeq (k + 1)) (-(1 / 2 : ℝ) * ySeq (k + 1) ^ 2)
      (xSeq k) using 2
    ext u; simp only [saddleObj_apply, Φ, g, ← EReal.coe_sub]; congr 1; ring
  have hy1 : ySeq 1 = 1 := by rw [hy_step 0, prevIdx_zero, hx0, hy0]; norm_num
  have hx1 : xSeq 1 = 0 := by rw [hx_step 0, hx0, hy1]; norm_num
  have hy2 : ySeq 2 = 1 / 4 := by rw [hy_step 1, prevIdx_succ, hx1, hy1, hx0]; norm_num
  have hx2 : xSeq 2 = -1 / 8 := by rw [hx_step 1, hx1, hy2]; norm_num
  have hsig : ogaProxSigmaTilde 1 0 1 (1 / 2) 1 = 2 := by rw [ogaProxSigmaTilde_def]; norm_num
  have hlhs : printedLHS = -91 / 128 := by
    simp only [printedLHS, Finset.sum_range_one, ogaProxWeight_zero (by norm_num : θs 0 ≠ 0),
      hx2, hy2, saddleObj_apply, Φ, g, ← EReal.coe_sub, EReal.toReal_coe]; norm_num
  have hii : rhs_ii = -1 := by
    simp only [rhs_ii, hx0, hy0, hx1, hy1, hsig, Real.norm_eq_abs, sq_abs]; norm_num
  have hiii : rhs_iii = -1 := by
    simp only [rhs_iii, hx1, hy1, hsig, Real.norm_eq_abs, sq_abs]; norm_num
  refine ⟨hc, fun y _ ↦ hphi_sconv y, hsched, hdom ▸ Set.mem_univ _, EReal.coe_ne_top _,
    hdom ▸ Set.mem_univ _, EReal.coe_ne_top _, hy1, hx1, hy2, hx2, hlhs, hii, hiii,
    by rw [hlhs, hii]; norm_num, by rw [hlhs, hiii]; norm_num⟩

/-- **Erratum counterexample for Theorem 3.7** (`\label{theorem:stronglyconvexstronglyconcave}`,
lines 1295–1296 of `arXiv:2310.20146v1`): on `ℝ × ℝ` with `Φ(x, y) = (1/2) x^2`,
`g(y) = (1/2) y^2`, `μ = ν = α = τ = σ = 1`, `θ = 1/2`, `(x^0, y^0) = (0, 1)`,
`(x^*, y^*) = (0, 0)`, and `k = 1`, all standing assumptions hold,
`f(\hat{x}_1, \hat{y}_1) - f(0, 0) = -1 / 8`, whereas the printed lower bound
`-(1/2)^0 ((1/2) ‖\hat{x}_1 - 0‖^2 - (1/2) ‖0 - 1‖^2)` equals `1 / 2 > -1 / 8`, violating the
printed inequality. -/
theorem errata_theorem_stronglyconvexstronglyconcave_minus_sign :
    let Φ : ℝ → ℝ → EReal := fun x _ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)
    let σs : ℕ → ℝ := fun _ ↦ 1
    let τs : ℕ → ℝ := fun _ ↦ 1
    let θs : ℕ → ℝ := fun _ ↦ 1 / 2
    let xHat1 := ergodicAvg (ogaProxWeight θs) (ogaProxX Φ g σs τs θs 0 1) 1
    let yHat1 := ergodicAvg (ogaProxWeight θs) (ogaProxY Φ g σs τs θs 0 1) 1
    let printedLHS := -(1 / 2 : ℝ) ^ 0 *
      ((1 / (2 * 1)) * ‖xHat1 - 0‖ ^ 2 - (1 / (2 * 1)) * ‖(0 : ℝ) - 1‖ ^ 2)
    IsOGAProxCoupling Φ g 1 0 0 ∧
      (∀ y, g y ≠ ⊤ → VariationalAnalysis.IsStronglyConvexWith 1 (fun x ↦ Φ x y)) ∧
      IsOGAProxStronglyConvexParams 1 1 0 0 1 (1 / 2) ∧
      IsSaddlePointOn Set.univ Set.univ (saddleObj Φ g) 0 0 ∧
      (0 : ℝ) ∈ domPhiProj Φ ∧
      g 1 ≠ ⊤ ∧
      (saddleObj Φ g xHat1 yHat1).toReal - (saddleObj Φ g 0 0).toReal = -1 / 8 ∧
      printedLHS = 1 / 2 ∧
      ¬ (printedLHS ≤ (saddleObj Φ g xHat1 yHat1).toReal - (saddleObj Φ g 0 0).toReal) := by
  dsimp only
  have hparams : IsOGAProxStronglyConvexParams 1 1 0 0 1 (1 / 2) := by
    rw [isOGAProxStronglyConvexParams_def, ogaProxStrongThetaThreshold_def]
    norm_num
  have hgrad0 : ∀ x y : ℝ,
      gradYPhi (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) x y = 0 := by
    intro x y
    rw [gradYPhi_def]
    simp only [EReal.toReal_coe]
    exact (hasGradientAt_const y ((1 / 2 : ℝ) * x ^ 2)).gradient
  have hy1 : ogaProxY (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
      (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 1 1 = 1 / 2 := by
    rw [ogaProxY_succ_of_nonneg _ _ _ _ _ _ zero_le_one]
    simp only [ogaProxX_zero, ogaProxY_zero, prevIdx_zero, hgrad0, smul_zero, sub_self, add_zero]
    have h1 : (⟨(1 : ℝ), zero_le_one⟩ : ℝ≥0) = (1 : ℝ≥0) := rfl
    rw [h1]
    have hfun : (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) =
        (fun u : ℝ ↦ (((1 / 2 : ℝ) * (u - 0) ^ 2 : ℝ) : EReal)) := by
      ext y; simp
    rw [hfun, scalar_half_sq_proximalMap_one]
    norm_num
  have hx1 : ogaProxX (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
      (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 1 1 = 0 := by
    rw [ogaProxX_succ_of_nonneg _ _ _ _ _ _ zero_le_one]
    have h1 : (⟨(1 : ℝ), zero_le_one⟩ : ℝ≥0) = (1 : ℝ≥0) := rfl
    rw [h1]
    simp only [ogaProxX_zero, saddleObj_apply, hy1]
    have hg : (((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 : ℝ) : EReal) = ((1 / 8 : ℝ) : EReal) := by norm_num
    simp only [hg]
    have hsub : ∀ x : ℝ, (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal) - ((1 / 8 : ℝ) : EReal) =
        (((1 / 2 : ℝ) * (x - 0) ^ 2 : ℝ) : EReal) + ((-1 / 8 : ℝ) : EReal) := fun x ↦ by
      rw [← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring
    have hres : TauCeti.moreauYosidaResolvent
        (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal) - ((1 / 8 : ℝ) : EReal)) 1 0 =
        TauCeti.moreauYosidaResolvent
          (fun x : ℝ ↦ (((1 / 2 : ℝ) * (x - 0) ^ 2 : ℝ) : EReal)) 1 0 := by
      ext u
      simp only [TauCeti.mem_moreauYosidaResolvent_iff, hsub]
      refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
      have hshift : ∀ w : ℝ, (((1 / 2 : ℝ) * (w - 0) ^ 2 : ℝ) : EReal) +
          ((-1 / 8 : ℝ) : EReal) + (edist (0 : ℝ) w ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞) =
          ((((1 / 2 : ℝ) * (w - 0) ^ 2 : ℝ) : EReal) +
            (edist (0 : ℝ) w ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞)) + ((-1 / 8 : ℝ) : EReal) :=
        fun w ↦ by abel
      rw [hshift u, hshift z]
      exact (EReal.addLECancellable_coe (-1 / 8)).add_le_add_iff_right
    have h0 : TauCeti.proximalMap
        (fun x : ℝ ↦ (((1 / 2 : ℝ) * (x - 0) ^ 2 : ℝ) : EReal)) 1 0 = 0 := by
      rw [scalar_half_sq_proximalMap_one]
      norm_num
    rw [TauCeti.proximalMap_def] at h0 ⊢
    rwa [hres]
  have ht0 : ogaProxWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)) 0 ≠ 0 := by
    rw [ogaProxWeight_zero (by norm_num)]; exact one_ne_zero
  have hxHat1 : ergodicAvg (ogaProxWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)))
      (ogaProxX (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 1) 1 = 0 := by
    rw [ergodicAvg_one ht0, hx1]
  have hyHat1 : ergodicAvg (ogaProxWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)))
      (ogaProxY (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 1) 1 = 1 / 2 := by
    rw [ergodicAvg_one ht0, hy1]
  have hcoup : IsOGAProxCoupling (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
      (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) 1 0 0 := by
    simpa using scalar_const_coupling 0
  have hsad : IsSaddlePointOn Set.univ Set.univ
      (saddleObj (fun x _ : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal))) 0 0 := by
    rw [isSaddlePointOn_univ_iff_forall_le]
    intro x y
    simp only [saddleObj_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  refine ⟨hcoup, fun _ _ ↦ by simpa using scalar_half_sq_strongConvex 0 0,
    hparams, hsad, ⟨0, EReal.coe_ne_top _⟩, EReal.coe_ne_top _, ?_, ?_, ?_⟩
  · simp only [hxHat1, hyHat1, saddleObj_apply, ← EReal.coe_sub, EReal.toReal_coe]
    norm_num
  · simp only [hxHat1, Real.norm_eq_abs]
    norm_num
  · simp only [hxHat1, hyHat1, saddleObj_apply, ← EReal.coe_sub, EReal.toReal_coe,
      Real.norm_eq_abs]
    norm_num

end Papers.arxiv_2310_20146
