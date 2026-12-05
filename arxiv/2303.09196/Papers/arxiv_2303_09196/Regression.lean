module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.Distortion
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev Lasso Regression Case Study

Formalization of the Chebyshev-feature Lasso ordered-risk regression problem (`eq:regression`)
under standard Lean axioms: feature map via Chebyshev polynomials of the first kind, squared-error
regression loss, ordered-risk Lasso objective, convexity of both the per-sample loss and the
ordered-risk Lasso objective, and an unconditional non-degenerate witness matching the paper's
experimental parameters.

## Source correspondence

- `content-old/cases.tex`, Section `\label{sec:case-studies}`, Regression (`\label{eq:regression}`):
  - Feature map $f_d(x) = (T_k(x))_{k=0}^{d}$: `chebyshevFeatures`, `chebyshevFeatures_apply`.
  - Squared-error loss $\ell(\theta, (x, y)) = (\langle f_d(x), \theta \rangle - y)^2$:
    `regressionLoss`, `regressionLoss_def`, `convexOn_regressionLoss`.
  - Ordered-risk Lasso objective: `lassoOrderedRiskObj`, `lassoOrderedRiskObj_def`,
    `convexOn_lassoOrderedRiskObj`.
  - Non-degenerate witness ($d = 20$, $n = 50$, $\lambda = 0.2$,
    $\theta_\star = (0, 0, 0.2, 0.5, 1.0)$): `exists_regression_witness`.
-/

@[expose] public section

noncomputable section

open Finset Function Real Set

namespace Papers.arxiv_2303_09196

/-! ### Chebyshev features and regression loss -/

section RegressionLoss

/-- Chebyshev feature map $f_d(x) = (T_k(x))_{k=0}^{d} \in \mathbb{R}^{d+1}$ built from the
Chebyshev polynomials of the first kind. -/
def chebyshevFeatures (d : ℕ) (x : ℝ) : Fin (d + 1) → ℝ :=
  fun k ↦ (Polynomial.Chebyshev.T ℝ (k.1 : ℤ)).eval x

/-- Coordinate evaluation of `chebyshevFeatures`. -/
@[simp]
lemma chebyshevFeatures_apply (d : ℕ) (x : ℝ) (k : Fin (d + 1)) :
    chebyshevFeatures d x k = (Polynomial.Chebyshev.T ℝ (k.1 : ℤ)).eval x :=
  rfl

/-- Squared-error Chebyshev regression loss
$\ell(\theta, (x, y)) = (\langle f_d(x), \theta \rangle - y)^2$. -/
def regressionLoss (d : ℕ) (θ : Fin (d + 1) → ℝ) (x y : ℝ) : ℝ :=
  (chebyshevFeatures d x ⬝ᵥ θ - y) ^ 2

/-- Definitional unfolding of `regressionLoss`. -/
lemma regressionLoss_def (d : ℕ) (θ : Fin (d + 1) → ℝ) (x y : ℝ) :
    regressionLoss d θ x y = (chebyshevFeatures d x ⬝ᵥ θ - y) ^ 2 :=
  rfl

/-- Ordered-risk Lasso regression objective combining the ordered risk of the empirical squared
losses with the $\ell_1$-regularization term $\lambda \|\theta\|_1$. -/
def lassoOrderedRiskObj (n d : ℕ) (A : Set (Fin n → ℝ)) (X Y : Fin n → ℝ) (lam : ℝ)
    (θ : Fin (d + 1) → ℝ) : ℝ :=
  orderedRiskReal A (fun i ↦ regressionLoss d θ (X i) (Y i)) + lam * ∑ k : Fin (d + 1), |θ k|

/-- Definitional unfolding of `lassoOrderedRiskObj`. -/
lemma lassoOrderedRiskObj_def (n d : ℕ) (A : Set (Fin n → ℝ)) (X Y : Fin n → ℝ) (lam : ℝ)
    (θ : Fin (d + 1) → ℝ) :
    lassoOrderedRiskObj n d A X Y lam θ =
      orderedRiskReal A (fun i ↦ regressionLoss d θ (X i) (Y i)) +
        lam * ∑ k : Fin (d + 1), |θ k| :=
  rfl

/-- Convexity of the squared-error regression loss `θ ↦ regressionLoss d θ x y` on `Set.univ`. -/
theorem convexOn_regressionLoss (d : ℕ) (x y : ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ regressionLoss d θ x y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [regressionLoss_def, smul_eq_mul]
  have haff : chebyshevFeatures d x ⬝ᵥ (t₁ • θ₁ + t₂ • θ₂) - y =
      t₁ * (chebyshevFeatures d x ⬝ᵥ θ₁ - y) + t₂ * (chebyshevFeatures d x ⬝ᵥ θ₂ - y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc t₁ * (chebyshevFeatures d x ⬝ᵥ θ₁) + t₂ * (chebyshevFeatures d x ⬝ᵥ θ₂) - y
        = t₁ * (chebyshevFeatures d x ⬝ᵥ θ₁) + t₂ * (chebyshevFeatures d x ⬝ᵥ θ₂) -
            (t₁ + t₂) * y := by rw [hsum, one_mul]
      _ = t₁ * (chebyshevFeatures d x ⬝ᵥ θ₁ - y) + t₂ * (chebyshevFeatures d x ⬝ᵥ θ₂ - y) := by
          ring
  rw [haff]
  set u := chebyshevFeatures d x ⬝ᵥ θ₁ - y
  set v := chebyshevFeatures d x ⬝ᵥ θ₂ - y
  have hdiff : t₁ * u ^ 2 + t₂ * v ^ 2 - (t₁ * u + t₂ * v) ^ 2 = t₁ * t₂ * (u - v) ^ 2 := by
    calc t₁ * u ^ 2 + t₂ * v ^ 2 - (t₁ * u + t₂ * v) ^ 2
        = (t₁ + t₂) * (t₁ * u ^ 2 + t₂ * v ^ 2) - (t₁ * u + t₂ * v) ^ 2 := by rw [hsum, one_mul]
      _ = t₁ * t₂ * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ t₁ * t₂ * (u - v) ^ 2 := mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg _)
  linarith

private lemma convexOn_orderedRiskReal_comp {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Set (Fin n → ℝ)} (hAne : A.Nonempty) (hAsub : A ⊆ simplex n)
    {f : Fin n → E → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun θ ↦ orderedRiskReal A (fun i ↦ f i θ)) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  dsimp only
  rw [orderedRiskReal_def]
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hμ_nn : ∀ i, 0 ≤ μ i := (mem_simplex_iff.mp (hAsub hμ)).1
  have hdot : μ ⬝ᵥ (fun i ↦ f i (t₁ • θ₁ + t₂ • θ₂)) ≤
      t₁ * (μ ⬝ᵥ fun i ↦ f i θ₁) + t₂ * (μ ⬝ᵥ fun i ↦ f i θ₂) := by
    calc μ ⬝ᵥ (fun i ↦ f i (t₁ • θ₁ + t₂ • θ₂))
        = ∑ i : Fin n, μ i * f i (t₁ • θ₁ + t₂ • θ₂) := rfl
      _ ≤ ∑ i : Fin n, μ i * (t₁ * f i θ₁ + t₂ * f i θ₂) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hf i).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ht₁ ht₂ hsum) (hμ_nn i)
      _ = t₁ * (∑ i : Fin n, μ i * f i θ₁) + t₂ * (∑ i : Fin n, μ i * f i θ₂) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = t₁ * (μ ⬝ᵥ fun i ↦ f i θ₁) + t₂ * (μ ⬝ᵥ fun i ↦ f i θ₂) := rfl
  have h1 : μ ⬝ᵥ (fun i ↦ f i θ₁) ≤ orderedRiskReal A (fun i ↦ f i θ₁) :=
    le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨μ, hμ, rfl⟩
  have h2 : μ ⬝ᵥ (fun i ↦ f i θ₂) ≤ orderedRiskReal A (fun i ↦ f i θ₂) :=
    le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨μ, hμ, rfl⟩
  simpa only [smul_eq_mul] using hdot.trans
    (add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂))

private lemma convexOn_l1Penalty (d : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun θ : Fin (d + 1) → ℝ ↦ lam * ∑ k : Fin (d + 1), |θ k|) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ t₁ t₂ ht₁ ht₂ _ ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsum_le : ∑ k : Fin (d + 1), |t₁ * θ₁ k + t₂ * θ₂ k| ≤
      t₁ * (∑ k : Fin (d + 1), |θ₁ k|) + t₂ * (∑ k : Fin (d + 1), |θ₂ k|) := by
    calc ∑ k : Fin (d + 1), |t₁ * θ₁ k + t₂ * θ₂ k|
        ≤ ∑ k : Fin (d + 1), (|t₁ * θ₁ k| + |t₂ * θ₂ k|) :=
          Finset.sum_le_sum fun k _ ↦ abs_add_le _ _
      _ = ∑ k : Fin (d + 1), (t₁ * |θ₁ k| + t₂ * |θ₂ k|) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
      _ = t₁ * (∑ k : Fin (d + 1), |θ₁ k|) + t₂ * (∑ k : Fin (d + 1), |θ₂ k|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlam
  linarith

/-- Convexity of the ordered-risk Lasso regression objective `lassoOrderedRiskObj n d A X Y lam`
on `Set.univ` for any nonempty ambiguity set `A ⊆ simplex n` and `0 ≤ lam`. -/
theorem convexOn_lassoOrderedRiskObj {n d : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) (X Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lassoOrderedRiskObj n d A X Y lam) := by
  have h1 : ConvexOn ℝ Set.univ
      (fun θ ↦ orderedRiskReal A (fun i ↦ regressionLoss d θ (X i) (Y i))) :=
    convexOn_orderedRiskReal_comp hAne hAsub fun i ↦ convexOn_regressionLoss d (X i) (Y i)
  have h2 : ConvexOn ℝ Set.univ (fun θ : Fin (d + 1) → ℝ ↦ lam * ∑ k : Fin (d + 1), |θ k|) :=
    convexOn_l1Penalty d hlam
  exact h1.add h2

/-- Unconditional non-degenerate joint-hypothesis witness for the Chebyshev Lasso regression
case study with the paper's setup (`d = 20`, `n = 50`, `lam = 0.2`, `θStar` matching
`(0, 0, 0.2, 0.5, 1.0)` on the first five Chebyshev modes, `A = simplex 50`, design points
`X i ∈ [-1, 1]`, bounded perturbations `E i ∈ [-0.2, 0.2]`, and responses generated by
`chebyshevFeatures 4`). -/
theorem exists_regression_witness :
    ∃ (A : Set (Fin 50 → ℝ)) (X Y E : Fin 50 → ℝ) (θStar : Fin 5 → ℝ) (θFull : Fin 21 → ℝ),
      A = simplex 50 ∧ A.Nonempty ∧ A ⊆ simplex 50 ∧ Convex.IsPermInvariant A ∧
        (0 : ℝ) < 0.2 ∧
        θStar = ![0, 0, (0.2 : ℝ), (0.5 : ℝ), (1.0 : ℝ)] ∧
        (∀ k : Fin 5, θFull ⟨k.1, by omega⟩ = θStar k) ∧
        (∀ i : Fin 50, X i ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ i : Fin 50, E i ∈ Set.Icc (-0.2 : ℝ) 0.2) ∧
        (∀ i : Fin 50, Y i = chebyshevFeatures 4 (X i) ⬝ᵥ θStar + E i) ∧
        ConvexOn ℝ Set.univ (lassoOrderedRiskObj 50 20 A X Y 0.2) := by
  let θStar : Fin 5 → ℝ := ![0, 0, (0.2 : ℝ), (0.5 : ℝ), (1.0 : ℝ)]
  let θFull : Fin 21 → ℝ := fun k ↦ if h : k.1 < 5 then θStar ⟨k.1, h⟩ else 0
  let X : Fin 50 → ℝ := fun i ↦ -1 + 2 * (i.1 : ℝ) / 49
  let E : Fin 50 → ℝ := fun i ↦ (0.2 : ℝ) * (-1 : ℝ) ^ i.1
  let Y : Fin 50 → ℝ := fun i ↦ chebyshevFeatures 4 (X i) ⬝ᵥ θStar + E i
  have hAne : (simplex 50).Nonempty :=
    ⟨fun _ ↦ (50 : ℝ)⁻¹, barycenter_mem_simplex (by omega : 0 < 50)⟩
  have hX : ∀ i : Fin 50, X i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.1 : ℝ) ≤ 49 := by exact_mod_cast Nat.le_of_lt_succ i.2
    dsimp only [X]
    constructor <;> linarith
  have hE : ∀ i : Fin 50, E i ∈ Set.Icc (-0.2 : ℝ) 0.2 := fun i ↦ by
    dsimp only [E]
    rcases neg_one_pow_eq_or ℝ i.1 with h1 | h1 <;> rw [h1] <;> constructor <;> norm_num
  refine ⟨simplex 50, X, Y, E, θStar, θFull, rfl, hAne, Subset.rfl, isPermInvariant_simplex 50,
    by norm_num, rfl, fun k ↦ by simp [θFull, k.2], hX, hE, fun _ ↦ rfl,
    convexOn_lassoOrderedRiskObj hAne Subset.rfl X Y (by norm_num)⟩

end RegressionLoss

end Papers.arxiv_2303_09196
