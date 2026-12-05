module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Angelia Nedić,
"Accelerating Distributed Nash Equilibrium Seeking", arXiv:2310.15384 (v1),
https://arxiv.org/abs/2310.15384. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_15384.Algorithm

/-!
# Three-Point Potential Inequality for the Accelerated Direct Method

This module formalizes Proposition 1 (`\label{prop:3points}`, Eqs. (8)–(16)) of Tatiana Tatarenko
and Angelia Nedić, *"Accelerating Distributed Nash Equilibrium Seeking"* (`arXiv:2310.15384v1`),
combining the three-point Frobenius metric projection lemma (`three_point_matrixProjection_le`),
telescoping of the extrapolated pseudo-gradient differences, restricted strong monotonicity on the
consensus subspace, and Frobenius disagreement contraction under symmetric row-stochastic mixing.

## Main declarations

- `Papers.«arxiv-2310.15384».potentialA1`, `Papers.«arxiv-2310.15384».potentialA2`,
  `Papers.«arxiv-2310.15384».potentialB1`, `Papers.«arxiv-2310.15384».potentialB2`: the four
  Lyapunov weight coefficients $a_1, a_2, b_1, b_2$ appearing in Proposition 1.
- `Papers.«arxiv-2310.15384».three_point_potential_bound`: Proposition 1 for trajectories
  initialized in `fullActionSet Ω` under local coordinatewise Lipschitz regularity
  `IsCoordLipschitzGame`.
- `Papers.«arxiv-2310.15384».three_point_potential_bound_of_isGlobal`: Proposition 1 for
  arbitrary trajectories initialized in `augActionSet Ω` under global coordinatewise Lipschitz
  regularity `IsGlobalCoordLipschitzGame`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2310.15384v1`):

- `\label{prop:3points}` (Proposition 1, lines 437–448) and Eqs. (8)–(16) (lines 450–621):
  `Papers.«arxiv-2310.15384».potentialA1`, `Papers.«arxiv-2310.15384».potentialA2`,
  `Papers.«arxiv-2310.15384».potentialB1`, `Papers.«arxiv-2310.15384».potentialB2`,
  `Papers.«arxiv-2310.15384».three_point_potential_bound`,
  `Papers.«arxiv-2310.15384».three_point_potential_bound_of_isGlobal`.

## Formalization notes

See `README.md#formalization-notes` for the invariance requirement `X0 ∈ fullActionSet Ω`
(or global Lipschitz regularity `IsGlobalCoordLipschitzGame`) ensuring that `augPseudoGrad` remains
$L$-Lipschitz along communicated and consensus matrices $\hat{\mathbf{x}}^t$ and
$\mathbf{x}^{t+1}_\parallel$.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
open GameTheory

namespace Papers.arxiv_2310_15384

/-! ### 1. Potential Coefficients $a_1, a_2, b_1, b_2$ -/

section PotentialCoefficients

/-- Consensus-error forward Lyapunov weight
$a_1 = \frac{1-\eta}{2} + \frac{\mu}{2n}\alpha$ in Proposition 1. -/
noncomputable def potentialA1 (n : ℕ) (η μ α : ℝ) : ℝ :=
  (1 - η) / 2 + μ / (2 * n) * α

/-- Definitional unfolding of `potentialA1`. -/
theorem potentialA1_def (n : ℕ) (η μ α : ℝ) :
    potentialA1 n η μ α = (1 - η) / 2 + μ / (2 * n) * α :=
  rfl

/-- Disagreement-error forward Lyapunov weight
$a_2 = \frac{1-\eta}{2} - \left(L + \frac{2nL^2}{\mu}\right)\alpha$ in Proposition 1. -/
noncomputable def potentialA2 (n : ℕ) (η μ L α : ℝ) : ℝ :=
  (1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α

/-- Definitional unfolding of `potentialA2`. -/
theorem potentialA2_def (n : ℕ) (η μ L α : ℝ) :
    potentialA2 n η μ L α = (1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α :=
  rfl

/-- Consensus-error backward Lyapunov weight
$b_1 = \frac{1 + \eta \|W - I\|^2}{2}$ in Proposition 1. -/
noncomputable def potentialB1 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : ℝ :=
  (1 + η * ‖W - 1‖ ^ 2) / 2

/-- Definitional unfolding of `potentialB1`. -/
theorem potentialB1_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    potentialB1 W η = (1 + η * ‖W - 1‖ ^ 2) / 2 :=
  rfl

/-- Disagreement-error backward Lyapunov weight
$b_2 = \frac{(1-\eta)\sigma^2 + \eta(1 + \|W - I\|^2)}{2}$ in Proposition 1. -/
noncomputable def potentialB2 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (η σ : ℝ) : ℝ :=
  ((1 - η) * σ ^ 2 + η * (1 + ‖W - 1‖ ^ 2)) / 2

/-- Definitional unfolding of `potentialB2`. -/
theorem potentialB2_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (η σ : ℝ) :
    potentialB2 W η σ = ((1 - η) * σ ^ 2 + η * (1 + ‖W - 1‖ ^ 2)) / 2 :=
  rfl

end PotentialCoefficients

/-! ### 2. Telescoping, Extrapolation Damping, and Monotonicity Estimates -/

section AlgebraicLemmas

private lemma telescoping_grad_diff_sum {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (θ : ℕ → ℝ) (X Xhat : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (hθ_step : ∀ t : ℕ, θ (t + 1) * lam = θ t)
    (hinit : X 1 = Xhat 0) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k,
        (θ t * α *
            ⟪augPseudoGrad J (Xhat t) +
                lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))),
              X (t + 1) - Xstar⟫_ℝ +
          (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) =
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ +
          θ t * α * lam *
            ⟪augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1)), X (t + 1) - X t⟫_ℝ +
          (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) -
      θ k * α * ⟪augPseudoGrad J (X (k + 1)) - augPseudoGrad J (Xhat k), X (k + 1) - Xstar⟫_ℝ := by
  induction k with
  | zero =>
    simp [hinit]
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    set F := augPseudoGrad J
    have hvec1 : F (Xhat (m + 1)) + lam • (F (X (m + 1)) - F (Xhat m)) =
        F (X (m + 2)) - (F (X (m + 2)) - F (Xhat (m + 1))) +
          lam • (F (X (m + 1)) - F (Xhat m)) := by abel
    have hvec2 : X (m + 2) - Xstar = (X (m + 1) - Xstar) + (X (m + 2) - X (m + 1)) := by abel
    have hsplit_inner :
        ⟪F (Xhat (m + 1)) + lam • (F (X (m + 1)) - F (Xhat m)), X (m + 2) - Xstar⟫_ℝ =
          ⟪F (X (m + 2)), X (m + 2) - Xstar⟫_ℝ -
            ⟪F (X (m + 2)) - F (Xhat (m + 1)), X (m + 2) - Xstar⟫_ℝ +
            lam * ⟪F (X (m + 1)) - F (Xhat m), X (m + 1) - Xstar⟫_ℝ +
            lam * ⟪F (X (m + 1)) - F (Xhat m), X (m + 2) - X (m + 1)⟫_ℝ := by
      rw [hvec1, inner_add_left, inner_sub_left, Matrix.frobenius_inner_smul_left, conj_trivial]
      nth_rw 3 [hvec2]
      rw [inner_add_right]
      ring
    have hcancel :
        θ (m + 1) * α * (lam * ⟪F (X (m + 1)) - F (Xhat m), X (m + 1) - Xstar⟫_ℝ) =
          θ m * α * ⟪F (X (m + 1)) - F (Xhat m), X (m + 1) - Xstar⟫_ℝ := by
      calc θ (m + 1) * α * (lam * ⟪F (X (m + 1)) - F (Xhat m), X (m + 1) - Xstar⟫_ℝ)
          = (θ (m + 1) * lam) * α * ⟪F (X (m + 1)) - F (Xhat m), X (m + 1) - Xstar⟫_ℝ := by ring
        _ = θ m * α * ⟪F (X (m + 1)) - F (Xhat m), X (m + 1) - Xstar⟫_ℝ := by rw [hθ_step m]
    rw [Nat.add_sub_cancel, hsplit_inner]
    linear_combination hcancel

private lemma extrapolation_damping_nonneg {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (θ : ℕ → ℝ) (X Xhat : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (α lam η L : ℝ) (hη_pos : 0 < η) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (hθ_nonneg : ∀ t : ℕ, 0 ≤ θ t) (hinit : X 1 = Xhat 0) (k : ℕ)
    (hθ_quad : ∀ t ∈ Finset.Icc 1 k,
      θ t * L ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η))
    (hlip_seq : ∀ t ∈ Finset.Icc 1 k,
      ‖augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))‖ ≤ L * ‖X t - Xhat (t - 1)‖) :
    ∑ t ∈ Finset.Icc 1 k,
        (θ t * η / 2) * (‖X (t + 1) - Xhat t‖ ^ 2 - ‖X (t + 1) - X t‖ ^ 2) +
      (θ k * (1 - η) / 2) * ‖X (k + 1) - Xhat k‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
        (θ t * α * lam *
            ⟪augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1)), X (t + 1) - X t⟫_ℝ +
          (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) := by
  induction k with
  | zero =>
    simp [hinit]
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsub_mem : ∀ t ∈ Finset.Icc 1 m, t ∈ Finset.Icc 1 (m + 1) := by
      intro t ht
      rw [hIcc]
      exact Finset.mem_insert_of_mem ht
    have hm1_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := by simp
    have ih' := ih (fun t ht ↦ hθ_quad t (hsub_mem t ht)) (fun t ht ↦ hlip_seq t (hsub_mem t ht))
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    simp only [Nat.add_sub_cancel]
    set F := augPseudoGrad J
    set d₁ := ‖X (m + 1) - Xhat m‖
    set d₂ := ‖X (m + 2) - X (m + 1)‖
    have hcs :
        -L * d₁ * d₂ ≤ ⟪F (X (m + 1)) - F (Xhat m), X (m + 2) - X (m + 1)⟫_ℝ := by
      have h1 : |⟪F (X (m + 1)) - F (Xhat m), X (m + 2) - X (m + 1)⟫_ℝ| ≤
          ‖F (X (m + 1)) - F (Xhat m)‖ * d₂ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖F (X (m + 1)) - F (Xhat m)‖ ≤ L * d₁ := by
        simpa [F, d₁] using hlip_seq (m + 1) hm1_mem
      have h3 : ‖F (X (m + 1)) - F (Xhat m)‖ * d₂ ≤ (L * d₁) * d₂ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have h4 := neg_abs_le ⟪F (X (m + 1)) - F (Xhat m), X (m + 2) - X (m + 1)⟫_ℝ
      linarith
    have hcoeff_nonneg : 0 ≤ θ (m + 1) * α * lam :=
      mul_nonneg (mul_nonneg (hθ_nonneg (m + 1)) hα) hlam
    have hinner_bound :
        -θ (m + 1) * α * lam * L * d₁ * d₂ ≤
          θ (m + 1) * α * lam * ⟪F (X (m + 1)) - F (Xhat m), X (m + 2) - X (m + 1)⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nonneg
      linarith
    have hquad_m1 : θ (m + 1) * L ^ 2 * α ^ 2 * lam ^ 2 ≤ θ m * η * (1 - η) := by
      simpa using hθ_quad (m + 1) hm1_mem
    have hquad_div :
        θ (m + 1) * L ^ 2 * α ^ 2 * lam ^ 2 / (2 * η) ≤ θ m * (1 - η) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsq_nonneg :
        0 ≤ (θ (m + 1) / (2 * η)) * (L * α * lam * d₁ - η * d₂) ^ 2 :=
      mul_nonneg (div_nonneg (hθ_nonneg (m + 1)) (by positivity)) (sq_nonneg _)
    have hsq_expand :
        (θ (m + 1) / (2 * η)) * (L * α * lam * d₁ - η * d₂) ^ 2 =
          (θ (m + 1) * L ^ 2 * α ^ 2 * lam ^ 2 / (2 * η)) * d₁ ^ 2 -
            θ (m + 1) * α * lam * L * d₁ * d₂ +
            (θ (m + 1) * η / 2) * d₂ ^ 2 := by
      field_simp [hη_pos.ne']
      ring
    have hd1_sq :
        (θ (m + 1) * L ^ 2 * α ^ 2 * lam ^ 2 / (2 * η)) * d₁ ^ 2 ≤
          (θ m * (1 - η) / 2) * d₁ ^ 2 :=
      mul_le_mul_of_nonneg_right hquad_div (sq_nonneg _)
    have hdecomp :
        (θ (m + 1) / 2) * ‖X (m + 2) - Xhat (m + 1)‖ ^ 2 =
          (θ (m + 1) * η / 2) * ‖X (m + 2) - Xhat (m + 1)‖ ^ 2 +
            (θ (m + 1) * (1 - η) / 2) * ‖X (m + 2) - Xhat (m + 1)‖ ^ 2 := by
      ring
    have hstep_comb :
        (θ (m + 1) * η / 2) * (‖X (m + 2) - Xhat (m + 1)‖ ^ 2 - d₂ ^ 2) +
            (θ (m + 1) * (1 - η) / 2) * ‖X (m + 2) - Xhat (m + 1)‖ ^ 2 ≤
          θ (m + 1) * α * lam * ⟪F (X (m + 1)) - F (Xhat m), X (m + 2) - X (m + 1)⟫_ℝ +
            (θ (m + 1) / 2) * ‖X (m + 2) - Xhat (m + 1)‖ ^ 2 +
            (θ m * (1 - η) / 2) * d₁ ^ 2 := by
      linarith
    dsimp only [d₁, d₂] at hstep_comb
    linarith

private lemma terminal_extrapolation_bound {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (Xk Xhatk Xstar : Matrix (Fin n) (Fin n) ℝ)
    (θk α η L : ℝ) (hη_lt : η < 1) (hθk : 0 ≤ θk) (hα : 0 ≤ α)
    (hlip : ‖augPseudoGrad J Xk - augPseudoGrad J Xhatk‖ ≤ L * ‖Xk - Xhatk‖) :
    -(θk * L ^ 2 * α ^ 2 / (2 * (1 - η))) * ‖Xk - Xstar‖ ^ 2 ≤
      -θk * α * ⟪augPseudoGrad J Xk - augPseudoGrad J Xhatk, Xk - Xstar⟫_ℝ +
        (θk * (1 - η) / 2) * ‖Xk - Xhatk‖ ^ 2 := by
  have h1mη : 0 < 1 - η := sub_pos.mpr hη_lt
  have hcs :
      ⟪augPseudoGrad J Xk - augPseudoGrad J Xhatk, Xk - Xstar⟫_ℝ ≤
        L * ‖Xk - Xhatk‖ * ‖Xk - Xstar‖ := by
    calc ⟪augPseudoGrad J Xk - augPseudoGrad J Xhatk, Xk - Xstar⟫_ℝ
        ≤ |⟪augPseudoGrad J Xk - augPseudoGrad J Xhatk, Xk - Xstar⟫_ℝ| := le_abs_self _
      _ ≤ ‖augPseudoGrad J Xk - augPseudoGrad J Xhatk‖ * ‖Xk - Xstar‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (L * ‖Xk - Xhatk‖) * ‖Xk - Xstar‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
  have hinner_bound :
      -θk * α * L * ‖Xk - Xhatk‖ * ‖Xk - Xstar‖ ≤
        -θk * α * ⟪augPseudoGrad J Xk - augPseudoGrad J Xhatk, Xk - Xstar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg hθk hα)
    linarith
  have hsq :
      0 ≤ (θk * (1 - η) / 2) * (‖Xk - Xhatk‖ - L * α / (1 - η) * ‖Xk - Xstar‖) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hθk h1mη.le) (by norm_num)) (sq_nonneg _)
  have hexpand :
      (θk * (1 - η) / 2) * (‖Xk - Xhatk‖ - L * α / (1 - η) * ‖Xk - Xstar‖) ^ 2 =
        (θk * (1 - η) / 2) * ‖Xk - Xhatk‖ ^ 2 -
          θk * α * L * ‖Xk - Xhatk‖ * ‖Xk - Xstar‖ +
          (θk * L ^ 2 * α ^ 2 / (2 * (1 - η))) * ‖Xk - Xstar‖ ^ 2 := by
    field_simp [h1mη.ne']
    ring
  linarith

private lemma inner_augPseudoGrad_lower_bound {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ L : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hL_nonneg : 0 ≤ L) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ augActionSet Ω)
    (hlip1 : ‖augPseudoGrad J X - augPseudoGrad J (consensusMatrix X)‖ ≤
      L * ‖X - consensusMatrix X‖)
    (hlip2 : ‖augPseudoGrad J (consensusMatrix X) - augPseudoGrad J (replicateRowMatrix xStar)‖ ≤
      L * ‖consensusMatrix X - replicateRowMatrix xStar‖) :
    (μ / (2 * n)) * ‖consensusMatrix X - replicateRowMatrix xStar‖ ^ 2 -
        (L + 2 * n * L ^ 2 / μ) * ‖disagreementMatrix X‖ ^ 2 ≤
      ⟪augPseudoGrad J X, X - replicateRowMatrix xStar⟫_ℝ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hμ_pos : 0 < μ := hrsm.mu_pos
  set F := augPseudoGrad J
  set Xpar := consensusMatrix X
  set Xperp := disagreementMatrix X
  set Xstar := replicateRowMatrix xStar
  have hX_sub_Xstar : X - Xstar = (Xpar - Xstar) + Xperp := by
    change X - Xstar = (Xpar - Xstar) + (X - Xpar)
    abel
  have hvi : 0 ≤ ⟪F Xstar, X - Xstar⟫_ℝ :=
    inner_augPseudoGrad_eqStar_nonneg hconv hrsm.isCostNashEquilibriumOn hX
  have hsplit1 :
      ⟪F X, X - Xstar⟫_ℝ =
        ⟪F X - F Xpar, X - Xstar⟫_ℝ + ⟪F Xpar - F Xstar, X - Xstar⟫_ℝ +
          ⟪F Xstar, X - Xstar⟫_ℝ := by
    have hF_split : F X = (F X - F Xpar) + (F Xpar - F Xstar) + F Xstar := by abel
    conv_lhs => rw [hF_split]
    rw [inner_add_left, inner_add_left]
  have hsplit2 :
      ⟪F Xpar - F Xstar, X - Xstar⟫_ℝ =
        ⟪F Xpar - F Xstar, Xpar - Xstar⟫_ℝ + ⟪F Xpar - F Xstar, Xperp⟫_ℝ := by
    rw [hX_sub_Xstar, inner_add_right]
  have hterm1 :
      -L * ‖Xperp‖ * ‖Xpar - Xstar‖ - L * ‖Xperp‖ ^ 2 ≤ ⟪F X - F Xpar, X - Xstar⟫_ℝ := by
    have hcs : |⟪F X - F Xpar, X - Xstar⟫_ℝ| ≤ ‖F X - F Xpar‖ * ‖X - Xstar‖ :=
      abs_real_inner_le_norm _ _
    have hnorm_sum : ‖X - Xstar‖ ≤ ‖Xpar - Xstar‖ + ‖Xperp‖ := by
      rw [hX_sub_Xstar]; exact norm_add_le _ _
    have hprod : ‖F X - F Xpar‖ * ‖X - Xstar‖ ≤ L * ‖Xperp‖ * ‖Xpar - Xstar‖ + L * ‖Xperp‖ ^ 2 :=
      calc ‖F X - F Xpar‖ * ‖X - Xstar‖
          ≤ (L * ‖Xperp‖) * (‖Xpar - Xstar‖ + ‖Xperp‖) :=
            mul_le_mul hlip1 hnorm_sum (norm_nonneg _) (mul_nonneg hL_nonneg (norm_nonneg _))
        _ = L * ‖Xperp‖ * ‖Xpar - Xstar‖ + L * ‖Xperp‖ ^ 2 := by ring
    linarith [neg_abs_le ⟪F X - F Xpar, X - Xstar⟫_ℝ]
  have hterm2 :
      (μ / n) * ‖Xpar - Xstar‖ ^ 2 ≤ ⟪F Xpar - F Xstar, Xpar - Xstar⟫_ℝ := by
    simpa [F, Xpar, Xstar, consensusMatrix_def] using
      mul_norm_sub_sq_le_inner_augPseudoGrad hrsm (consensusVec X)
  have hterm3 :
      -L * ‖Xpar - Xstar‖ * ‖Xperp‖ ≤ ⟪F Xpar - F Xstar, Xperp⟫_ℝ := by
    have hcs : |⟪F Xpar - F Xstar, Xperp⟫_ℝ| ≤ ‖F Xpar - F Xstar‖ * ‖Xperp‖ :=
      abs_real_inner_le_norm _ _
    have hprod : ‖F Xpar - F Xstar‖ * ‖Xperp‖ ≤ L * ‖Xpar - Xstar‖ * ‖Xperp‖ :=
      calc ‖F Xpar - F Xstar‖ * ‖Xperp‖
          ≤ (L * ‖Xpar - Xstar‖) * ‖Xperp‖ :=
            mul_le_mul_of_nonneg_right hlip2 (norm_nonneg _)
        _ = L * ‖Xpar - Xstar‖ * ‖Xperp‖ := by ring
    linarith [neg_abs_le ⟪F Xpar - F Xstar, Xperp⟫_ℝ]
  have hyoung :
      0 ≤ (μ / (2 * n)) * (‖Xpar - Xstar‖ - (2 * n * L / μ) * ‖Xperp‖) ^ 2 :=
    mul_nonneg (div_nonneg hμ_pos.le (by positivity)) (sq_nonneg _)
  have hyoung_exp :
      (μ / (2 * n)) * (‖Xpar - Xstar‖ - (2 * n * L / μ) * ‖Xperp‖) ^ 2 =
        (μ / (2 * n)) * ‖Xpar - Xstar‖ ^ 2 -
          2 * L * ‖Xpar - Xstar‖ * ‖Xperp‖ +
          (2 * n * L ^ 2 / μ) * ‖Xperp‖ ^ 2 := by
    field_simp [hn_pos.ne', hμ_pos.ne']
    ring
  have hcomm : -L * ‖Xperp‖ * ‖Xpar - Xstar‖ = -L * ‖Xpar - Xstar‖ * ‖Xperp‖ := by ring
  have hhalf : μ / (n : ℝ) = 2 * (μ / (2 * n)) := by field_simp [hn_pos.ne']
  rw [hhalf] at hterm2
  have hrhs_target :
      (μ / (2 * n)) * ‖Xpar - Xstar‖ ^ 2 - (L + 2 * n * L ^ 2 / μ) * ‖Xperp‖ ^ 2 =
        (μ / (2 * n)) * ‖Xpar - Xstar‖ ^ 2 - L * ‖Xperp‖ ^ 2 -
          (2 * n * L ^ 2 / μ) * ‖Xperp‖ ^ 2 := by
    ring
  linarith

end AlgebraicLemmas

/-! ### 3. Proposition 1: Three-Point Potential Inequality -/

section PropositionOne

private lemma three_point_potential_core {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ L : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hL_nonneg : 0 ≤ L)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W)
    {α lam η : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {θ : ℕ → ℝ} (hθ_pos : ∀ t : ℕ, 0 < θ t)
    (hθ_step : ∀ t : ℕ, θ (t + 1) * lam = θ t)
    (hθ_quad : ∀ t : ℕ, 1 ≤ t → θ t * L ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η))
    (X0 : Matrix (Fin n) (Fin n) ℝ)
    (hlip_all : ∀ Y Z : Matrix (Fin n) (Fin n) ℝ,
      (Y ∈ Set.range (admSeq Ω hne hclosed hconv_set J W α lam X0) ∨
        Y ∈ Set.range (admHatSeq Ω hne hclosed hconv_set J W α lam X0) ∨
        Y ∈ Set.range (fun t ↦ consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)) ∨
        Y = replicateRowMatrix xStar) →
      (Z ∈ Set.range (admSeq Ω hne hclosed hconv_set J W α lam X0) ∨
        Z ∈ Set.range (admHatSeq Ω hne hclosed hconv_set J W α lam X0) ∨
        Z ∈ Set.range (fun t ↦ consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)) ∨
        Z = replicateRowMatrix xStar) →
      ‖augPseudoGrad J Y - augPseudoGrad J Z‖ ≤ L * ‖Y - Z‖)
    (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k,
        (θ t * potentialA1 n η μ α *
            ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1)) -
              replicateRowMatrix xStar‖ ^ 2 +
          θ t * potentialA2 n η μ L α *
            ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1))‖ ^ 2) -
      (θ k * L ^ 2 * α ^ 2 / (2 * (1 - η))) *
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * potentialB1 W η *
          ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t) -
            replicateRowMatrix xStar‖ ^ 2 +
        θ t * potentialB2 W η (mixingContraction W) *
          ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)‖ ^ 2) := by
  let X := admSeq Ω hne hclosed hconv_set J W α lam X0
  let Xhat := admHatSeq Ω hne hclosed hconv_set J W α lam X0
  let Xstar := replicateRowMatrix xStar
  have hXstar_mem : Xstar ∈ augActionSet Ω := hrsm.replicateRowMatrix_mem_augActionSet
  have hstep_3p : ∀ t ∈ Finset.Icc 1 k,
      θ t * α *
          ⟪augPseudoGrad J (Xhat t) +
              lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))),
            X (t + 1) - Xstar⟫_ℝ +
        (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2 ≤
      (θ t / 2) * (‖Xhat t - Xstar‖ ^ 2 - ‖X (t + 1) - Xstar‖ ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hX_succ :
        admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1) =
          matrixProjection (augActionSet Ω) (nonempty_augActionSet hne)
            (isClosed_augActionSet hclosed) (convex_augActionSet hconv_set)
            (Xhat t - α • (augPseudoGrad J (Xhat t) +
              lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))))) :=
      admSeq_succ_of_pos Ω hne hclosed hconv_set J W α lam X0 ht1
    have h3p := three_point_matrixProjection_le (nonempty_augActionSet hne)
      (isClosed_augActionSet hclosed) (convex_augActionSet hconv_set) α (Xhat t)
      (augPseudoGrad J (Xhat t) + lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))))
      hXstar_mem
    dsimp only at h3p
    rw [← hX_succ] at h3p
    have hmul := mul_le_mul_of_nonneg_left h3p (hθ_pos t).le
    rw [norm_sub_rev (Xhat t) (X (t + 1)), norm_sub_rev Xstar (Xhat t),
      norm_sub_rev Xstar (X (t + 1))] at hmul
    calc θ t * α *
            ⟪augPseudoGrad J (Xhat t) +
                lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))),
              X (t + 1) - Xstar⟫_ℝ +
          (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2
        = θ t * (α *
            ⟪augPseudoGrad J (Xhat t) +
                lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))),
              X (t + 1) - Xstar⟫_ℝ +
            (1 / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) := by ring
      _ ≤ θ t * ((1 / 2) * ‖Xhat t - Xstar‖ ^ 2 - (1 / 2) * ‖X (t + 1) - Xstar‖ ^ 2) := hmul
      _ = (θ t / 2) * (‖Xhat t - Xstar‖ ^ 2 - ‖X (t + 1) - Xstar‖ ^ 2) := by ring
  have hsum_3p :
      ∑ t ∈ Finset.Icc 1 k,
          (θ t * α *
              ⟪augPseudoGrad J (Xhat t) +
                  lam • (augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1))),
                X (t + 1) - Xstar⟫_ℝ +
            (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) ≤
        ∑ t ∈ Finset.Icc 1 k,
          (θ t / 2) * (‖Xhat t - Xstar‖ ^ 2 - ‖X (t + 1) - Xstar‖ ^ 2) :=
    Finset.sum_le_sum hstep_3p
  have htel := telescoping_grad_diff_sum J θ X Xhat Xstar α lam hθ_step rfl k
  have hdamp := extrapolation_damping_nonneg J θ X Xhat α lam η L hη_pos hα.le hlam.le
    (fun t ↦ (hθ_pos t).le) rfl k
    (fun t ht ↦ hθ_quad t (Finset.mem_Icc.mp ht).1)
    (fun t _ ↦ hlip_all (X t) (Xhat (t - 1))
      (Or.inl ⟨t, rfl⟩) (Or.inr (Or.inl ⟨t - 1, rfl⟩)))
  have hterm := terminal_extrapolation_bound J (X (k + 1)) (Xhat k) Xstar (θ k) α η L
    hη_lt (hθ_pos k).le hα.le
    (hlip_all (X (k + 1)) (Xhat k) (Or.inl ⟨k + 1, rfl⟩) (Or.inr (Or.inl ⟨k, rfl⟩)))
  have hcomb1 :
      ∑ t ∈ Finset.Icc 1 k,
          (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ +
            (θ t * (1 - η) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) -
        (θ k * L ^ 2 * α ^ 2 / (2 * (1 - η))) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 k,
        ((θ t * (1 - η) / 2) * ‖Xhat t - Xstar‖ ^ 2 +
          (θ t * η / 2) *
            (‖X (t + 1) - X t‖ ^ 2 - ‖X (t + 1) - Xhat t‖ ^ 2 + ‖Xhat t - Xstar‖ ^ 2 -
              ‖X (t + 1) - Xstar‖ ^ 2)) := by
    have hrhs_rew :
        ∑ t ∈ Finset.Icc 1 k,
            ((θ t * (1 - η) / 2) * ‖Xhat t - Xstar‖ ^ 2 +
              (θ t * η / 2) *
                (‖X (t + 1) - X t‖ ^ 2 - ‖X (t + 1) - Xhat t‖ ^ 2 + ‖Xhat t - Xstar‖ ^ 2 -
                  ‖X (t + 1) - Xstar‖ ^ 2)) =
          ∑ t ∈ Finset.Icc 1 k,
              (θ t / 2) * (‖Xhat t - Xstar‖ ^ 2 - ‖X (t + 1) - Xstar‖ ^ 2) -
            ∑ t ∈ Finset.Icc 1 k,
              (θ t * η / 2) * (‖X (t + 1) - Xhat t‖ ^ 2 - ‖X (t + 1) - X t‖ ^ 2) +
            ∑ t ∈ Finset.Icc 1 k, (θ t * (1 - η) / 2) * ‖X (t + 1) - Xstar‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hrhs_rew]
    have hlhs_rew :
        ∑ t ∈ Finset.Icc 1 k,
            (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ +
              (θ t * (1 - η) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) =
          ∑ t ∈ Finset.Icc 1 k,
              (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ) +
            ∑ t ∈ Finset.Icc 1 k, (θ t * (1 - η) / 2) * ‖X (t + 1) - Xstar‖ ^ 2 :=
      Finset.sum_add_distrib
    rw [hlhs_rew]
    have hsum_split :
        ∑ t ∈ Finset.Icc 1 k,
            (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ +
              θ t * α * lam *
                ⟪augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1)), X (t + 1) - X t⟫_ℝ +
              (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) =
          ∑ t ∈ Finset.Icc 1 k,
              (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ) +
            ∑ t ∈ Finset.Icc 1 k,
              (θ t * α * lam *
                  ⟪augPseudoGrad J (X t) - augPseudoGrad J (Xhat (t - 1)), X (t + 1) - X t⟫_ℝ +
                (θ t / 2) * ‖X (t + 1) - Xhat t‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    linarith
  have hlhs_lower :
      ∑ t ∈ Finset.Icc 1 k,
          (θ t * potentialA1 n η μ α * ‖consensusMatrix (X (t + 1)) - Xstar‖ ^ 2 +
            θ t * potentialA2 n η μ L α * ‖disagreementMatrix (X (t + 1))‖ ^ 2) ≤
        ∑ t ∈ Finset.Icc 1 k,
          (θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ +
            (θ t * (1 - η) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hXt1_mem : X (t + 1) ∈ augActionSet Ω :=
      admSeq_mem_augActionSet Ω hne hclosed hconv_set J W α lam X0 (by omega)
    have hinner_lb := inner_augPseudoGrad_lower_bound hconv hrsm hL_nonneg hXt1_mem
      (hlip_all (X (t + 1)) (consensusMatrix (X (t + 1)))
        (Or.inl ⟨t + 1, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨t + 1, rfl⟩))))
      (hlip_all (consensusMatrix (X (t + 1))) Xstar
        (Or.inr (Or.inr (Or.inl ⟨t + 1, rfl⟩))) (Or.inr (Or.inr (Or.inr rfl))))
    have hpyth : ‖X (t + 1) - Xstar‖ ^ 2 =
        ‖consensusMatrix (X (t + 1)) - Xstar‖ ^ 2 + ‖disagreementMatrix (X (t + 1))‖ ^ 2 :=
      norm_sub_replicateRowMatrix_sq (X (t + 1)) xStar
    have hθa_nonneg : 0 ≤ θ t * α := mul_nonneg (hθ_pos t).le hα.le
    have hmul := mul_le_mul_of_nonneg_left hinner_lb hθa_nonneg
    calc θ t * potentialA1 n η μ α * ‖consensusMatrix (X (t + 1)) - Xstar‖ ^ 2 +
          θ t * potentialA2 n η μ L α * ‖disagreementMatrix (X (t + 1))‖ ^ 2
        = θ t * α *
              (μ / (2 * ↑n) * ‖consensusMatrix (X (t + 1)) - Xstar‖ ^ 2 -
                (L + 2 * ↑n * L ^ 2 / μ) * ‖disagreementMatrix (X (t + 1))‖ ^ 2) +
            (θ t * (1 - η) / 2) *
              (‖consensusMatrix (X (t + 1)) - Xstar‖ ^ 2 +
                ‖disagreementMatrix (X (t + 1))‖ ^ 2) := by
          rw [potentialA1_def, potentialA2_def]
          ring
      _ ≤ θ t * α * ⟪augPseudoGrad J (X (t + 1)), X (t + 1) - Xstar⟫_ℝ +
            (θ t * (1 - η) / 2) * ‖X (t + 1) - Xstar‖ ^ 2 := by
          rw [hpyth]
          exact add_le_add_left hmul _
  have hrhs_upper :
      ∑ t ∈ Finset.Icc 1 k,
          ((θ t * (1 - η) / 2) * ‖Xhat t - Xstar‖ ^ 2 +
            (θ t * η / 2) *
              (‖X (t + 1) - X t‖ ^ 2 - ‖X (t + 1) - Xhat t‖ ^ 2 + ‖Xhat t - Xstar‖ ^ 2 -
                ‖X (t + 1) - Xstar‖ ^ 2)) ≤
        ∑ t ∈ Finset.Icc 1 k,
          (θ t * potentialB1 W η * ‖consensusMatrix (X t) - Xstar‖ ^ 2 +
            θ t * potentialB2 W η (mixingContraction W) * ‖disagreementMatrix (X t)‖ ^ 2) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hrhs1 : ‖Xhat t - Xstar‖ ^ 2 ≤
        ‖consensusMatrix (X t) - Xstar‖ ^ 2 +
          mixingContraction W ^ 2 * ‖disagreementMatrix (X t)‖ ^ 2 :=
      norm_mul_sub_replicateRowMatrix_sq_le hW.isSymm hW.rowStochastic (X t) xStar
    have hrhs2 : ‖X (t + 1) - X t‖ ^ 2 - ‖X (t + 1) - Xhat t‖ ^ 2 + ‖Xhat t - Xstar‖ ^ 2 ≤
        ‖X t - Xstar‖ ^ 2 + ‖Xhat t - X t‖ ^ 2 + ‖Xstar - X (t + 1)‖ ^ 2 :=
      norm_sub_sq_sub_norm_sub_sq_add_le (X (t + 1)) (X t) (Xhat t) Xstar
    have hdiff_W : ‖Xhat t - X t‖ ^ 2 ≤ ‖W - 1‖ ^ 2 * ‖X t - Xstar‖ ^ 2 := by
      have h := norm_mul_sub_self_sq_le hW.rowStochastic (X t) xStar
      rwa [norm_sub_rev (1 : Matrix (Fin n) (Fin n) ℝ) W] at h
    have hpyth_t : ‖X t - Xstar‖ ^ 2 =
        ‖consensusMatrix (X t) - Xstar‖ ^ 2 + ‖disagreementMatrix (X t)‖ ^ 2 :=
      norm_sub_replicateRowMatrix_sq (X t) xStar
    have hc1 : 0 ≤ θ t * (1 - η) / 2 :=
      div_nonneg (mul_nonneg (hθ_pos t).le (sub_pos.mpr hη_lt).le) (by norm_num)
    have hc2 : 0 ≤ θ t * η / 2 :=
      div_nonneg (mul_nonneg (hθ_pos t).le hη_pos.le) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hrhs1 hc1
    have h2 :
        (θ t * η / 2) *
            (‖X (t + 1) - X t‖ ^ 2 - ‖X (t + 1) - Xhat t‖ ^ 2 + ‖Xhat t - Xstar‖ ^ 2 -
              ‖X (t + 1) - Xstar‖ ^ 2) ≤
          (θ t * η / 2) *
            ((1 + ‖W - 1‖ ^ 2) *
              (‖consensusMatrix (X t) - Xstar‖ ^ 2 + ‖disagreementMatrix (X t)‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc2
      rw [norm_sub_rev Xstar (X (t + 1))] at hrhs2
      rw [← hpyth_t]
      linarith
    calc (θ t * (1 - η) / 2) * ‖Xhat t - Xstar‖ ^ 2 +
          (θ t * η / 2) *
            (‖X (t + 1) - X t‖ ^ 2 - ‖X (t + 1) - Xhat t‖ ^ 2 + ‖Xhat t - Xstar‖ ^ 2 -
              ‖X (t + 1) - Xstar‖ ^ 2)
        ≤ (θ t * (1 - η) / 2) *
              (‖consensusMatrix (X t) - Xstar‖ ^ 2 +
                mixingContraction W ^ 2 * ‖disagreementMatrix (X t)‖ ^ 2) +
            (θ t * η / 2) *
              ((1 + ‖W - 1‖ ^ 2) *
                (‖consensusMatrix (X t) - Xstar‖ ^ 2 + ‖disagreementMatrix (X t)‖ ^ 2)) :=
          add_le_add h1 h2
      _ = θ t * potentialB1 W η * ‖consensusMatrix (X t) - Xstar‖ ^ 2 +
            θ t * potentialB2 W η (mixingContraction W) * ‖disagreementMatrix (X t)‖ ^ 2 := by
          rw [potentialB1_def, potentialB2_def]
          ring
  exact (sub_le_sub_right hlhs_lower _).trans (hcomb1.trans hrhs_upper)

/-- **Proposition 1 (`\label{prop:3points}`) on `fullActionSet Ω`**: for a convex, restricted
strongly monotone, coordinatewise Lipschitz game over a connected symmetric mixing matrix `W` with
initial state `X0 ∈ fullActionSet Ω`, parameters `α > 0`, `λ > 0`, `η ∈ (0, 1)`, and positive
weights `θ` satisfying `θ_{t+1} λ = θ_t` and `θ_{t-1} η (1 - η) ≥ θ_t L^2 α^2 λ^2`, the iterates
of Algorithm 1 satisfy the weighted three-point potential inequality with `σ = mixingContraction W`.
-/
theorem three_point_potential_bound {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W)
    {α lam η : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {θ : ℕ → ℝ} (hθ_pos : ∀ t : ℕ, 0 < θ t)
    (hθ_step : ∀ t : ℕ, θ (t + 1) * lam = θ t)
    (hθ_quad : ∀ t : ℕ, 1 ≤ t →
      θ t * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η))
    {X0 : Matrix (Fin n) (Fin n) ℝ} (hX0 : X0 ∈ fullActionSet Ω) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k,
        (θ t * potentialA1 n η μ α *
            ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1)) -
              replicateRowMatrix xStar‖ ^ 2 +
          θ t * potentialA2 n η μ (pseudoGradLipConst L_self L_opp) α *
            ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1))‖ ^ 2) -
      (θ k * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2 / (2 * (1 - η))) *
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * potentialB1 W η *
          ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t) -
            replicateRowMatrix xStar‖ ^ 2 +
        θ t * potentialB2 W η (mixingContraction W) *
          ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)‖ ^ 2) := by
  have hmem_aug : ∀ Y,
      (Y ∈ Set.range (admSeq Ω hne hclosed hconv_set J W α lam X0) ∨
        Y ∈ Set.range (admHatSeq Ω hne hclosed hconv_set J W α lam X0) ∨
        Y ∈ Set.range (fun t ↦ consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)) ∨
        Y = replicateRowMatrix xStar) → Y ∈ augActionSet Ω := by
    intro Y hY
    rcases hY with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl
    · exact fullActionSet_subset_augActionSet Ω
        (admSeq_mem_fullActionSet hne hclosed hconv_set J hW.rowStochastic α lam hX0 t)
    · exact fullActionSet_subset_augActionSet Ω
        (admHatSeq_mem_fullActionSet hne hclosed hconv_set J hW.rowStochastic α lam hX0 t)
    · exact fullActionSet_subset_augActionSet Ω
        (consensusMatrix_admSeq_mem_fullActionSet hne hclosed hconv_set
          J hW.rowStochastic α lam hX0 t)
    · exact hrsm.replicateRowMatrix_mem_augActionSet
  exact three_point_potential_core hne hclosed hconv_set hconv hrsm
    (pseudoGradLipConst_nonneg L_self L_opp) hW hα hlam hη_pos hη_lt
    hθ_pos hθ_step hθ_quad X0
    (fun Y Z hY hZ ↦ norm_augPseudoGrad_sub_le hlip (hmem_aug Y hY) (hmem_aug Z hZ)) k

/-- **Proposition 1 (`\label{prop:3points}`) under global coordinatewise Lipschitz regularity**:
holds for any initial state `X0 ∈ augActionSet Ω` without requiring off-diagonal feasibility
`X0 ∈ fullActionSet Ω`. -/
theorem three_point_potential_bound_of_isGlobal {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsGlobalCoordLipschitzGame J L_self L_opp)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W)
    {α lam η : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {θ : ℕ → ℝ} (hθ_pos : ∀ t : ℕ, 0 < θ t)
    (hθ_step : ∀ t : ℕ, θ (t + 1) * lam = θ t)
    (hθ_quad : ∀ t : ℕ, 1 ≤ t →
      θ t * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η))
    (X0 : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k,
        (θ t * potentialA1 n η μ α *
            ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1)) -
              replicateRowMatrix xStar‖ ^ 2 +
          θ t * potentialA2 n η μ (pseudoGradLipConst L_self L_opp) α *
            ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1))‖ ^ 2) -
      (θ k * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2 / (2 * (1 - η))) *
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * potentialB1 W η *
          ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t) -
            replicateRowMatrix xStar‖ ^ 2 +
        θ t * potentialB2 W η (mixingContraction W) *
          ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)‖ ^ 2) :=
  three_point_potential_core hne hclosed hconv_set hconv hrsm
    (pseudoGradLipConst_nonneg L_self L_opp) hW hα hlam hη_pos hη_lt
    hθ_pos hθ_step hθ_quad X0
    (fun Y Z _ _ ↦ norm_augPseudoGrad_sub_le_of_isGlobal hlip Y Z) k

end PropositionOne

end Papers.arxiv_2310_15384
