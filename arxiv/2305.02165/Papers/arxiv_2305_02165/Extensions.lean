module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Jinwen Yang, "On a Unified and
   Simplified Proof for the Ergodic Convergence Rates of PPM, PDHG and ADMM", arXiv:2305.02165,
   https://arxiv.org/abs/2305.02165v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02165.ErgodicRates

/-!
# Linearized and Inexact Splitting Extensions (`arXiv:2305.02165`, Section 3)

Formalizes Section 3 of Lu--Yang (`arXiv:2305.02165`):
- Subsection 3.1 (Linearized methods): linearized update reformulations for gradient descent
  and Linearized PDHG (Algorithm 4 `\label{alg:l-pdhg}`), Theorem 2,
  Corollary 4 (gradient descent $\mathcal{O}(1/k)$ ergodic rate), and Corollary 5 (Linearized
  PDHG $\mathcal{O}(1/k)$ ergodic rate).
- Subsection 3.2 (Inexact methods): Theorem 3 (`\label{thm:inexact}`, $\mathcal{O}(1/k)$
  ergodic rate with additive subgradient error accumulation, both in explicit-diameter and
  `Metric.diam` forms) and Remark 2 (inexact PDHG and inexact ADMM specializations).
- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying joint satisfiability
  of the main ergodic convergence theorems.

## Main declarations

- `Papers.arxiv_2305_02165.gradientDescent_isLinearizedUpdate`,
  `Papers.arxiv_2305_02165.linearizedPdhg_isLinearizedUpdate`:
  linearized update reformulations for gradient descent and Algorithm 4.
- `Papers.arxiv_2305_02165.linearized_ergodic_rate`,
  `Papers.arxiv_2305_02165.linearizedSet_ergodic_rate`:
  Theorem 2.
- `Papers.arxiv_2305_02165.gradientDescent_ergodic_rate`: Corollary 4 (gradient descent).
- `Papers.arxiv_2305_02165.linearizedPdhg_ergodic_rate`,
  `Papers.arxiv_2305_02165.linearizedPdhg_ergodic_rate_euclidean`:
  Corollary 5 (Linearized PDHG).
- `Papers.arxiv_2305_02165.inexact_ergodic_rate`,
  `Papers.arxiv_2305_02165.inexact_ergodic_rate_diam`,
  `Papers.arxiv_2305_02165.inexact_pdhg_ergodic_rate`,
  `Papers.arxiv_2305_02165.inexact_admm_ergodic_rate`:
  Theorem 3 and Remark 2 (inexact PDHG and inexact ADMM).
- `Papers.arxiv_2305_02165.euclideanFin2_unified_ergodic_benchmark`:
  non-degenerate `EuclideanSpace ℝ (Fin 2)` joint-satisfiability witness.

## Source correspondence

Compiled source: `average_rate.tex` (`arXiv:2305.02165`, Section 3).

- Gradient descent & `\label{alg:l-pdhg}` (`average_rate.tex:563-591`):
  `gradientDescent_isLinearizedUpdate`, `linearizedPdhg_isLinearizedUpdate`.
- `\label{thm:linear}` (`average_rate.tex:621-626`): `linearized_ergodic_rate`,
  `linearizedSet_ergodic_rate`.
- Corollary 4 (`average_rate.tex:648-653`): `gradientDescent_ergodic_rate`.
- Corollary 5 (`average_rate.tex:668-676`): `linearizedPdhg_ergodic_rate`,
  `linearizedPdhg_ergodic_rate_euclidean`.
- `\label{thm:inexact}` & Remark 2 (`average_rate.tex:783-791`): `inexact_ergodic_rate`,
  `inexact_ergodic_rate_diam`, `inexact_pdhg_ergodic_rate`, `inexact_admm_ergodic_rate`.

## Formalization Notes

See `Papers/arxiv_2305_02165/README.md` (`## Formalization Notes`):
- In `average_rate.tex:564`, the prose writes $P = \frac{1}{\eta} I$ for Linearized PDHG,
  whereas Corollary 5 (`average_rate.tex:673-675`) states the correct symmetric block operator
  `Optimization.symmBlockOp (1 / η) A A_adj`
  ($P = \begin{pmatrix} \frac{1}{\eta} I & A^T \\ A & \frac{1}{\eta} I \end{pmatrix}$).
-/

public section

open Filter Set Topology PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_02165

/-! ### Subsection 3.1: Linearized Reformulations and Theorem 2 -/

section LinearizedMethods

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Gradient descent `x (k + 1) = x k - η • grad_f (x k)` (`η > 0`) is an instance of the
linearized update rule (`IsLinearizedUpdate`) with `P = (1 / η) • I` and `F (k + 1) = grad_f (x k)`.
-/
theorem gradientDescent_isLinearizedUpdate {grad_f : X → X} {η : ℝ} (hη : 0 < η)
    {x : ℕ → X} (hx : IsGradientDescentIter grad_f η x) :
    IsLinearizedUpdate ((1 / η) • ContinuousLinearMap.id ℝ X)
      (fun k ↦ grad_f (x (k - 1))) x := by
  intro k
  have hstep : x k - x (k + 1) = η • grad_f (x k) := by
    rw [hx k]
    abel
  simp only [smul_apply, ContinuousLinearMap.id_apply, hstep, smul_smul,
    one_div_mul_cancel hη.ne', one_smul, Nat.add_sub_cancel]

/-- Linearized PDHG (Algorithm 4) with `η > 0` is an instance of the
linearized update rule (`IsLinearizedUpdate`) with `P = Optimization.symmBlockOp (1 / η) A A_adj`
and `F (k + 1) = (grad_f x_k - A* λ_{k+1}, grad_gConj λ_k + A x_{k+1})`. -/
theorem linearizedPdhg_isLinearizedUpdate {grad_f : X → X} {grad_gConj : Λ → Λ}
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsLinearizedPdhgIter grad_f grad_gConj A A_adj η z) :
    IsLinearizedUpdate (Optimization.symmBlockOp (1 / η) A A_adj)
      (fun k ↦ WithLp.toLp 2
        (grad_f (z (k - 1)).ofLp.1 - A_adj (z k).ofLp.2,
         grad_gConj (z (k - 1)).ofLp.2 + A (z k).ofLp.1)) z := by
  intro k
  obtain ⟨hx_step, hlam_step⟩ := hz k
  apply WithLp.ofLp_injective 2
  ext
  · simp only [Optimization.symmBlockOp_apply, WithLp.ofLp_toLp, Nat.add_sub_cancel]
    change (1 / η) • ((z k).ofLp.1 - (z (k + 1)).ofLp.1) +
        A_adj ((z k).ofLp.2 - (z (k + 1)).ofLp.2) =
      grad_f (z k).ofLp.1 - A_adj (z (k + 1)).ofLp.2
    rw [hx_step, sub_sub_cancel, smul_smul, one_div_mul_cancel hη.ne', one_smul, map_sub]
    abel
  · simp only [Optimization.symmBlockOp_apply, WithLp.ofLp_toLp, Nat.add_sub_cancel]
    change A ((z k).ofLp.1 - (z (k + 1)).ofLp.1) +
        (1 / η) • ((z k).ofLp.2 - (z (k + 1)).ofLp.2) =
      grad_gConj (z k).ofLp.2 + A (z (k + 1)).ofLp.1
    rw [hlam_step, sub_sub_cancel, smul_smul, one_div_mul_cancel hη.ne', one_smul,
      two_smul, map_sub, map_sub, map_add]
    abel

/-- **Theorem 2 (`\label{thm:linear}`, single-valued form)**: Let `L : X → Λ → ℝ` be convex in
`x` and concave in `λ`, let `P, E` satisfy `SatisfiesGapApprox L P E F z` with `P ⪰ 0`, and
suppose `IsLinearizedUpdate P F z`. Then for every `k ≥ 1` and `w = (x, λ)`,
`L x̄_k λ - L x λ̄_k ≤ psdNormSq P (w - z 0) / (2 * k)`. -/
theorem linearized_ergodic_rate {L : X → Λ → ℝ}
    (hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ L x lam))
    (hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ L x lam))
    {P E : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P)
    {F : ℕ → WithLp 2 (X × Λ)} {z : ℕ → WithLp 2 (X × Λ)}
    (hupd : IsLinearizedUpdate P F z) (hgap : SatisfiesGapApprox L P E F z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (X × Λ)) :
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) := by
  obtain ⟨_, hPE, happrox⟩ := hgap
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hstep : ∀ i : ℕ,
      L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2 ≤
        (1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w) -
          (1 / 2 : ℝ) * Optimization.psdNormSq P (z (i + 1) - w) := by
    intro i
    have h1 := happrox i w
    rw [← hupd i] at h1
    have h2 := hP.inner_sub_eq_half_psdNormSq (z i) (z (i + 1)) w
    have h3 := Optimization.psdNormSq_le_of_sub_isSelfAdjointPSD hPE (z i - z (i + 1))
    linarith
  have hsum :
      ∑ i ∈ Finset.range k,
        (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2) ≤
      (1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) := by
    calc ∑ i ∈ Finset.range k,
          (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2)
        ≤ ∑ i ∈ Finset.range k,
            ((1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w) -
              (1 / 2 : ℝ) * Optimization.psdNormSq P (z (i + 1) - w)) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ ≤ (1 / 2 : ℝ) * Optimization.psdNormSq P (z 0 - w) := by
          rw [Finset.sum_range_sub'
            (fun j ↦ (1 / 2 : ℝ) * Optimization.psdNormSq P (z j - w)) k]
          linarith [hP.psdNormSq_nonneg (z k - w)]
      _ = (1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) := by
          rw [Optimization.psdNormSq_sub_comm]
  have hj_x := Optimization.convexOn_cesaroAvg_le (z := fun i ↦ (z i).ofLp.1)
    (hL_conv w.ofLp.2) hk (fun i _ ↦ Set.mem_univ _)
  have hj_lam := Optimization.concaveOn_le_cesaroAvg (z := fun i ↦ (z i).ofLp.2)
    (hL_conc w.ofLp.1) hk (fun i _ ↦ Set.mem_univ _)
  have havg :
      L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
          L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2) := by
    rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  calc L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k)
      ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2) := havg
    _ ≤ (k : ℝ)⁻¹ * ((1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hk_pos.le)
    _ = Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) := by ring

/-- **Theorem 2 (`\label{thm:linear}`, set-valued form)**: Extension of
`linearized_ergodic_rate` to set-valued approximations `P (z k - z (k + 1)) ∈ F (k + 1)`. -/
theorem linearizedSet_ergodic_rate {L : X → Λ → ℝ}
    (hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ L x lam))
    (hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ L x lam))
    {P E : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P) (hE : Optimization.IsSelfAdjointPSD E)
    (hPE : Optimization.IsSelfAdjointPSD (P - E))
    {F : ℕ → Set (WithLp 2 (X × Λ))} {z : ℕ → WithLp 2 (X × Λ)}
    (hupd : IsLinearizedSetUpdate P F z)
    (happrox : ∀ k : ℕ, ∀ v ∈ F (k + 1), ∀ w : WithLp 2 (X × Λ),
      L (z (k + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (k + 1)).ofLp.2 ≤
        ⟪v, z (k + 1) - w⟫_ℝ + (1 / 2 : ℝ) * Optimization.psdNormSq E (z k - z (k + 1)))
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (X × Λ)) :
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) :=
  linearized_ergodic_rate (F := fun k ↦ P (z (k - 1) - z k)) hL_conv hL_conc hP
    (fun _ ↦ rfl)
    ⟨hE, hPE, fun k' w' ↦ happrox k' _ (hupd k') w'⟩ hk w

/-! ### Corollaries 4 & 5: Gradient Descent and Linearized PDHG Ergodic Rates -/

/-- **Corollary 4 (`average_rate.tex:648-653`, Gradient descent ergodic rate)**: For a convex
`L`-smooth function `f : X → ℝ` (`L ≥ 0`), step size `0 < η` with `η * L ≤ 1`, and gradient
descent iterates `x (k + 1) = x k - η • grad_f (x k)`, the Cesàro average `x̄_k` satisfies
`f x̄_k - f u ≤ ‖u - x 0‖^2 / (2 * η * k)` for every `k ≥ 1` and `u : X`. -/
theorem gradientDescent_ergodic_rate {L : ℝ} (hL : 0 ≤ L) {f : X → ℝ} {grad_f : X → X}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f grad_f)
    {η : ℝ} (hη : 0 < η) (hstep : η * L ≤ 1)
    {x : ℕ → X} (hx : IsGradientDescentIter grad_f η x)
    {k : ℕ} (hk : 1 ≤ k) (u : X) :
    f (Optimization.cesaroAvg x k) - f u ≤ ‖u - x 0‖ ^ 2 / (2 * η * (k : ℝ)) := by
  let L_gd : X → Unit → ℝ := fun x' _ ↦ f x'
  let z : ℕ → WithLp 2 (X × Unit) := fun i ↦ WithLp.toLp 2 (x i, ())
  let P : WithLp 2 (X × Unit) →L[ℝ] WithLp 2 (X × Unit) :=
    (1 / η) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Unit))
  let E : WithLp 2 (X × Unit) →L[ℝ] WithLp 2 (X × Unit) :=
    L • ContinuousLinearMap.id ℝ (WithLp 2 (X × Unit))
  let F : ℕ → WithLp 2 (X × Unit) :=
    fun i ↦ WithLp.toLp 2 (grad_f (x (i - 1)), ())
  have hP : Optimization.IsSelfAdjointPSD P :=
    Optimization.isSelfAdjointPSD_id.smul (by positivity)
  have hE : Optimization.IsSelfAdjointPSD E :=
    Optimization.isSelfAdjointPSD_id.smul hL
  have hPE_scalar : 0 ≤ 1 / η - L := by
    have h1 : L ≤ 1 / η := (le_div_iff₀ hη).mpr (by linarith)
    linarith
  have hPE : Optimization.IsSelfAdjointPSD (P - E) := by
    have hsub : P - E = (1 / η - L) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Unit)) := by
      ext v; simp [P, E, sub_smul]
    rw [hsub]
    exact Optimization.isSelfAdjointPSD_id.smul hPE_scalar
  have hupd : IsLinearizedUpdate P F z := by
    intro i
    have hgd := gradientDescent_isLinearizedUpdate hη hx i
    apply WithLp.ofLp_injective 2
    ext
    simpa [P, F, z] using hgd
  have hgap : SatisfiesGapApprox L_gd P E F z := by
    refine ⟨hE, hPE, fun i w ↦ ?_⟩
    have h3pt := Optimization.sub_le_inner_add_half_norm_sq_of_convexOn_hasLipschitzGrad
      hf_conv hf_smooth w.ofLp.1 (x (i + 1)) (x i)
    have hinner : ⟪F (i + 1), z (i + 1) - w⟫_ℝ = ⟪grad_f (x i), x (i + 1) - w.ofLp.1⟫_ℝ := by
      simp [F, z, WithLp.prod_inner_apply]
    have hnorm : Optimization.psdNormSq E (z i - z (i + 1)) = L * ‖x i - x (i + 1)‖ ^ 2 := by
      rw [Optimization.psdNormSq_def]
      simp [E, z, WithLp.prod_inner_apply, real_inner_smul_right]
    change f (x (i + 1)) - f w.ofLp.1 ≤ _
    rw [hinner, hnorm]
    linarith
  have hrate := linearized_ergodic_rate
    (fun _ ↦ hf_conv) (fun _ ↦ concaveOn_const _ convex_univ) hP hupd hgap hk
    (WithLp.toLp 2 (u, ()))
  have hx_avg : Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k =
      Optimization.cesaroAvg x k := rfl
  have hnorm_w :
      Optimization.psdNormSq P (WithLp.toLp 2 (u, ()) - z 0) =
        (1 / η) * ‖u - x 0‖ ^ 2 := by
    rw [Optimization.psdNormSq_def]
    simp [P, z, WithLp.prod_inner_apply, real_inner_smul_right]
  change f (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) - f u ≤ _ at hrate
  rw [hx_avg, hnorm_w] at hrate
  calc f (Optimization.cesaroAvg x k) - f u
      ≤ (1 / η) * ‖u - x 0‖ ^ 2 / (2 * (k : ℝ)) := hrate
    _ = ‖u - x 0‖ ^ 2 / (2 * η * (k : ℝ)) := by ring

/-- **Corollary 5 (`average_rate.tex:668-676`, Linearized PDHG ergodic rate)**: Suppose `f : X → ℝ`
and `gConj : Λ → ℝ` are convex and `L`-smooth (`L ≥ 0`) with gradients `grad_f` and
`grad_gConj`, and `0 < η` satisfies `η * (L + ‖A‖) ≤ 1`. Then Linearized PDHG (Algorithm 4)
satisfies
`pdhgLagReal f A gConj x̄_k λ - pdhgLagReal f A gConj x λ̄_k ≤
psdNormSq M_{1/η} (w - z 0) / (2 * k)` for every `k ≥ 1` and `w = (x, λ)`. -/
theorem linearizedPdhg_ergodic_rate {L : ℝ} (hL : 0 ≤ L)
    {f : X → ℝ} {grad_f : X → X}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f grad_f)
    {gConj : Λ → ℝ} {grad_gConj : Λ → Λ}
    (hg_conv : ConvexOn ℝ Set.univ gConj) (hg_smooth : TauCeti.HasLipschitzGrad L gConj grad_gConj)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : η * (L + ‖A‖) ≤ 1)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsLinearizedPdhgIter grad_f grad_gConj A A_adj η z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (X × Λ)) :
    pdhgLagReal f A gConj (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        pdhgLagReal f A gConj w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq (Optimization.symmBlockOp (1 / η) A A_adj) (w - z 0) /
        (2 * (k : ℝ)) := by
  let P := Optimization.symmBlockOp (1 / η) A A_adj
  let E := L • ContinuousLinearMap.id ℝ (WithLp 2 (X × Λ))
  let F : ℕ → WithLp 2 (X × Λ) :=
    fun i ↦ WithLp.toLp 2
      (grad_f (z (i - 1)).ofLp.1 - A_adj (z i).ofLp.2,
       grad_gConj (z (i - 1)).ofLp.2 + A (z i).ofLp.1)
  have hstep_A : η * ‖A‖ ≤ 1 := by
    have h1 : η * ‖A‖ ≤ η * (L + ‖A‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith
  have hP : Optimization.IsSelfAdjointPSD P :=
    Optimization.isSelfAdjointPSD_symmBlockOp_inv h_adj hη hstep_A
  have hE : Optimization.IsSelfAdjointPSD E :=
    Optimization.isSelfAdjointPSD_id.smul hL
  have hPE : Optimization.IsSelfAdjointPSD (P - E) :=
    Optimization.isSelfAdjointPSD_symmBlockOp_sub_smul_id h_adj hη hstep
  have hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ pdhgLagReal f A gConj x lam) := by
    intro lam
    have hlin : ConvexOn ℝ Set.univ (fun x ↦ -⟪lam, A x⟫_ℝ) :=
      (-((innerSL ℝ lam).toLinearMap.comp A.toLinearMap)).convexOn convex_univ
    convert (hf_conv.add hlin).add (convexOn_const (-gConj lam) convex_univ) using 1
    ext x
    simp [pdhgLagReal_def, sub_eq_add_neg, add_assoc]
  have hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ pdhgLagReal f A gConj x lam) := by
    intro x
    have hlin : ConcaveOn ℝ Set.univ (fun lam ↦ -⟪lam, A x⟫_ℝ) := by
      convert (((innerSL ℝ (A x)).toLinearMap).convexOn convex_univ).neg using 1
      ext lam
      simp [real_inner_comm]
    convert ((concaveOn_const (f x) convex_univ).add hlin).add hg_conv.neg using 1
    ext lam
    simp [pdhgLagReal_def, sub_eq_add_neg, add_assoc]
  have hgap : SatisfiesGapApprox (pdhgLagReal f A gConj) P E F z := by
    refine ⟨hE, hPE, fun i u ↦ ?_⟩
    have hf_3pt := Optimization.sub_le_inner_add_half_norm_sq_of_convexOn_hasLipschitzGrad
      hf_conv hf_smooth u.ofLp.1 (z (i + 1)).ofLp.1 (z i).ofLp.1
    have hg_3pt := Optimization.sub_le_inner_add_half_norm_sq_of_convexOn_hasLipschitzGrad
      hg_conv hg_smooth u.ofLp.2 (z (i + 1)).ofLp.2 (z i).ofLp.2
    have hinner :
        ⟪F (i + 1), z (i + 1) - u⟫_ℝ =
          ⟪grad_f (z i).ofLp.1 - A_adj (z (i + 1)).ofLp.2,
            (z (i + 1)).ofLp.1 - u.ofLp.1⟫_ℝ +
          ⟪grad_gConj (z i).ofLp.2 + A (z (i + 1)).ofLp.1,
            (z (i + 1)).ofLp.2 - u.ofLp.2⟫_ℝ := by
      simp [F, WithLp.prod_inner_apply]
    have hnormE :
        Optimization.psdNormSq E (z i - z (i + 1)) =
          L * (‖(z i).ofLp.1 - (z (i + 1)).ofLp.1‖ ^ 2 +
            ‖(z i).ofLp.2 - (z (i + 1)).ofLp.2‖ ^ 2) := by
      rw [Optimization.psdNormSq_def]
      simp only [E, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hcross :
        -⟪u.ofLp.2, A (z (i + 1)).ofLp.1⟫_ℝ + ⟪(z (i + 1)).ofLp.2, A u.ofLp.1⟫_ℝ =
          ⟪-A_adj (z (i + 1)).ofLp.2, (z (i + 1)).ofLp.1 - u.ofLp.1⟫_ℝ +
          ⟪A (z (i + 1)).ofLp.1, (z (i + 1)).ofLp.2 - u.ofLp.2⟫_ℝ := by
      have h1 : ⟪(z (i + 1)).ofLp.2, A u.ofLp.1⟫_ℝ =
          ⟪A_adj (z (i + 1)).ofLp.2, u.ofLp.1⟫_ℝ := by
        rw [real_inner_comm, h_adj, real_inner_comm]
      have h2 : ⟪A_adj (z (i + 1)).ofLp.2, (z (i + 1)).ofLp.1⟫_ℝ =
          ⟪A (z (i + 1)).ofLp.1, (z (i + 1)).ofLp.2⟫_ℝ := by
        rw [real_inner_comm, ← h_adj]
      have h3 : ⟪u.ofLp.2, A (z (i + 1)).ofLp.1⟫_ℝ =
          ⟪A (z (i + 1)).ofLp.1, u.ofLp.2⟫_ℝ := real_inner_comm _ _
      rw [h1, h3, inner_neg_left, inner_sub_right, inner_sub_right, h2]
      ring
    rw [inner_neg_left] at hcross
    rw [pdhgLagReal_def, pdhgLagReal_def, hinner, hnormE, inner_sub_left, inner_add_left]
    linarith
  exact linearized_ergodic_rate hL_conv hL_conc hP
    (linearizedPdhg_isLinearizedUpdate hη hz) hgap hk w

/-- Euclidean matrix specialization of Corollary 5 (`average_rate.tex:668-676`) for
`A : Matrix m n ℝ` and `0 < η ≤ 1 / (L + ‖A‖)`. -/
theorem linearizedPdhg_ergodic_rate_euclidean {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ n → ℝ} {grad_f : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f grad_f)
    {gConj : EuclideanSpace ℝ m → ℝ} {grad_gConj : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    (hg_conv : ConvexOn ℝ Set.univ gConj) (hg_smooth : TauCeti.HasLipschitzGrad L gConj grad_gConj)
    (A : Matrix m n ℝ) {η : ℝ} (hη : 0 < η) (hstep : η * (L + ‖A‖) ≤ 1)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ m)}
    (hz : IsLinearizedPdhgIter grad_f grad_gConj A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM η z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ m)) :
    pdhgLagReal f A.rectToEuclideanCLM gConj
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        pdhgLagReal f A.rectToEuclideanCLM gConj w.ofLp.1
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq
        (Optimization.symmBlockOp (1 / η) A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM)
        (w - z 0) / (2 * (k : ℝ)) := by
  rw [← Matrix.norm_rectToEuclideanCLM] at hstep
  exact linearizedPdhg_ergodic_rate hL hf_conv hf_smooth hg_conv hg_smooth
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A) hη hstep hz hk w

end LinearizedMethods

/-! ### Subsection 3.2: Inexact Splitting Methods (`\label{thm:inexact}` and Remark 2) -/

section InexactMethods

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

private lemma sum_range_norm_succ_eq_Icc {H : Type*} [NormedAddCommGroup H]
    (eps : ℕ → H) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖eps (i + 1)‖ = ∑ i ∈ Finset.Icc 1 k, ‖eps i‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, hIcc, Finset.sum_insert (by simp), ih, add_comm]

private lemma inexact_sum_gap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} (hP : Optimization.IsSelfAdjointPSD P)
    {eps z : ℕ → H} {w : H} {D : ℝ} {gap : ℕ → ℝ}
    (hgap : ∀ i : ℕ, gap i ≤ ⟪P (z i - z (i + 1)) + eps (i + 1), z (i + 1) - w⟫_ℝ)
    (hdist : ∀ i : ℕ, ‖z (i + 1) - w‖ ≤ D) (k : ℕ) :
    ∑ i ∈ Finset.range k, gap i ≤
      (1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) +
        D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖ := by
  have hstep : ∀ i : ℕ,
      gap i ≤ (1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w) -
        (1 / 2 : ℝ) * Optimization.psdNormSq P (z (i + 1) - w) + D * ‖eps (i + 1)‖ := by
    intro i
    have hg := hgap i
    have hpol := hP.inner_sub_le_half_psdNormSq (z i) (z (i + 1)) w
    have hcs : ⟪eps (i + 1), z (i + 1) - w⟫_ℝ ≤ D * ‖eps (i + 1)‖ :=
      (real_inner_le_norm _ _).trans
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hdist i) (norm_nonneg _))
    rw [inner_add_left] at hg
    linarith
  calc ∑ i ∈ Finset.range k, gap i
      ≤ ∑ i ∈ Finset.range k,
          (((1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w) -
              (1 / 2 : ℝ) * Optimization.psdNormSq P (z (i + 1) - w)) +
            D * ‖eps (i + 1)‖) := Finset.sum_le_sum fun i _ ↦ hstep i
    _ ≤ (1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) +
          D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub'
            (fun j ↦ (1 / 2 : ℝ) * Optimization.psdNormSq P (z j - w)) k,
          sum_range_norm_succ_eq_Icc, ← Optimization.psdNormSq_sub_comm P w (z 0)]
        linarith [hP.psdNormSq_nonneg (z k - w)]

/-- **Theorem 3 (`\label{thm:inexact}`, inexact $\mathcal{O}(1/k)$ ergodic rate)**:
Let `X₀ ⊆ X` and `Λ₀ ⊆ Λ` be sets such that `Z := X₀ ×ˢ Λ₀` has diameter at most `D` in
`WithLp 2 (X × Λ)`, let `L : X → Λ → ℝ` be convex in `x` on `X₀` and concave in `λ` on `Λ₀`,
and let `P ⪰ 0`. Suppose
`P (z k - z (k + 1)) + eps (k + 1) ∈ constrainedSaddleSubdiff X₀ Λ₀ L (z (k + 1))` for all
`k : ℕ`. Then for every `k ≥ 1` and `w = (x, λ)` with `w.ofLp ∈ X₀ ×ˢ Λ₀`,
`L x̄_k λ - L x λ̄_k ≤ psdNormSq P (w - z 0) / (2 * k) + (D * ∑ i ∈ Icc 1 k, ‖eps i‖) / k`. -/
theorem inexact_ergodic_rate {X₀ : Set X} {Λ₀ : Set Λ} {D : ℝ}
    (hdiam : ∀ u v : WithLp 2 (X × Λ),
      u.ofLp.1 ∈ X₀ → u.ofLp.2 ∈ Λ₀ → v.ofLp.1 ∈ X₀ → v.ofLp.2 ∈ Λ₀ → ‖u - v‖ ≤ D)
    {L : X → Λ → ℝ}
    (hL_conv : ∀ lam ∈ Λ₀, ConvexOn ℝ X₀ (fun x ↦ L x lam))
    (hL_conc : ∀ x ∈ X₀, ConcaveOn ℝ Λ₀ (fun lam ↦ L x lam))
    {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P)
    {eps z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsInexactProxIter P (Optimization.constrainedSaddleSubdiff X₀ Λ₀ L) eps z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : w.ofLp.1 ∈ X₀) (hlam : w.ofLp.2 ∈ Λ₀) :
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) +
        (D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hmem_iter : ∀ i : ℕ, (z (i + 1)).ofLp.1 ∈ X₀ ∧ (z (i + 1)).ofLp.2 ∈ Λ₀ :=
    fun i ↦ Optimization.mem_of_mem_constrainedSaddleSubdiff (hz i)
  have hsum := inexact_sum_gap_le hP
    (fun i ↦ Optimization.gap_le_inner_of_mem_constrainedSaddleSubdiff (hz i) hx hlam)
    (fun i ↦ hdiam (z (i + 1)) w (hmem_iter i).1 (hmem_iter i).2 hx hlam) k
  have hj_x := Optimization.convexOn_cesaroAvg_le (z := fun i ↦ (z i).ofLp.1)
    (hL_conv w.ofLp.2 hlam) hk (fun i _ ↦ (hmem_iter i).1)
  have hj_lam := Optimization.concaveOn_le_cesaroAvg (z := fun i ↦ (z i).ofLp.2)
    (hL_conc w.ofLp.1 hx) hk (fun i _ ↦ (hmem_iter i).2)
  have havg :
      L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
          L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2) := by
    rw [Finset.sum_sub_distrib, mul_sub]; linarith
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hk_pos.le),
    show (k : ℝ)⁻¹ * ((1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) +
      D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) =
    Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) +
      (D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) / (k : ℝ) by ring]

/-- **Theorem 3 (`\label{thm:inexact}`, `Metric.diam` form)**: When
`Z := {u : WithLp 2 (X × Λ) | u.ofLp.1 ∈ X₀ ∧ u.ofLp.2 ∈ Λ₀}` is bounded, instantiating
`inexact_ergodic_rate` with `D := Metric.diam Z` yields the $\mathcal{O}(1/k)$ ergodic
rate bound with `Metric.diam Z` as the diameter constant. -/
theorem inexact_ergodic_rate_diam {X₀ : Set X} {Λ₀ : Set Λ}
    (hZ_bdd : Bornology.IsBounded {u : WithLp 2 (X × Λ) | u.ofLp.1 ∈ X₀ ∧ u.ofLp.2 ∈ Λ₀})
    {L : X → Λ → ℝ}
    (hL_conv : ∀ lam ∈ Λ₀, ConvexOn ℝ X₀ (fun x ↦ L x lam))
    (hL_conc : ∀ x ∈ X₀, ConcaveOn ℝ Λ₀ (fun lam ↦ L x lam))
    {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P)
    {eps z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsInexactProxIter P (Optimization.constrainedSaddleSubdiff X₀ Λ₀ L) eps z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : w.ofLp.1 ∈ X₀) (hlam : w.ofLp.2 ∈ Λ₀) :
    let D := Metric.diam {u : WithLp 2 (X × Λ) | u.ofLp.1 ∈ X₀ ∧ u.ofLp.2 ∈ Λ₀}
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) +
        (D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) / (k : ℝ) := by
  refine inexact_ergodic_rate
    (fun u v hu1 hu2 hv1 hv2 ↦ ?_) hL_conv hL_conc hP hz hk hx hlam
  have hdist := Metric.dist_le_diam_of_mem hZ_bdd ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
  rwa [dist_eq_norm] at hdist

/-- **Remark 2 (`average_rate.tex:789-791`, inexact PDHG ergodic rate)**: Specializing
Theorem 3 to the symmetric PDHG metric `M_{1/η}` (`0 < η`, `η * ‖A‖ ≤ 1`) yields the
$\mathcal{O}(1/k)$ ergodic gap bound with additive error accumulation for inexact PDHG. -/
theorem inexact_pdhg_ergodic_rate {X₀ : Set X} {Λ₀ : Set Λ} {D : ℝ}
    (hdiam : ∀ u v : WithLp 2 (X × Λ),
      u.ofLp.1 ∈ X₀ → u.ofLp.2 ∈ Λ₀ → v.ofLp.1 ∈ X₀ → v.ofLp.2 ∈ Λ₀ → ‖u - v‖ ≤ D)
    {f : X → ℝ} {gConj : Λ → ℝ}
    (hf_conv : ConvexOn ℝ X₀ f) (hg_conv : ConvexOn ℝ Λ₀ gConj)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1)
    {eps z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsInexactProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
      (Optimization.constrainedSaddleSubdiff X₀ Λ₀ (pdhgLagReal f A gConj)) eps z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : w.ofLp.1 ∈ X₀) (hlam : w.ofLp.2 ∈ Λ₀) :
    pdhgLagReal f A gConj (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        pdhgLagReal f A gConj w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq (Optimization.symmBlockOp (1 / η) A A_adj) (w - z 0) /
          (2 * (k : ℝ)) +
        (D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) / (k : ℝ) := by
  have hL_conv : ∀ lam ∈ Λ₀, ConvexOn ℝ X₀ (fun x ↦ pdhgLagReal f A gConj x lam) := by
    intro lam _
    convert (hf_conv.add
      ((-((innerSL ℝ lam).toLinearMap.comp A.toLinearMap)).convexOn hf_conv.1)).add
      (convexOn_const (-gConj lam) hf_conv.1) using 1
    ext x; simp [pdhgLagReal_def, sub_eq_add_neg, add_assoc]
  have hL_conc : ∀ x ∈ X₀, ConcaveOn ℝ Λ₀ (fun lam ↦ pdhgLagReal f A gConj x lam) := by
    intro x _
    have hlin : ConcaveOn ℝ Λ₀ (fun lam ↦ -⟪lam, A x⟫_ℝ) := by
      convert (((innerSL ℝ (A x)).toLinearMap).convexOn hg_conv.1).neg using 1
      ext lam; simp [real_inner_comm]
    convert ((concaveOn_const (f x) hg_conv.1).add hlin).add hg_conv.neg using 1
    ext lam; simp [pdhgLagReal_def, sub_eq_add_neg, add_assoc]
  exact inexact_ergodic_rate hdiam hL_conv hL_conc
    (Optimization.isSelfAdjointPSD_symmBlockOp_inv h_adj hη hstep) hz hk hx hlam

private lemma admm_inexact_step_le {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → ℝ} {g : Y → ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y}
    (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {v z' w : WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hv : v ∈ admmSaddleSubdiff (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal))
      A A_adj B B_adj b z') :
    admmLagReal f g A B b z'.ofLp.1 z'.ofLp.2.ofLp.1 w.ofLp.2.ofLp.2 -
        admmLagReal f g A B b w.ofLp.1 w.ofLp.2.ofLp.1 z'.ofLp.2.ofLp.2 ≤
      ⟪v, z' - w⟫_ℝ := by
  obtain ⟨_, _, _, _, hsub_y, hsub_x, hres_eq⟩ := mem_admmSaddleSubdiff_iff.1 hv
  have hgy := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ Y) hsub_y (EReal.coe_ne_top (g w.ofLp.1))
  have hfx := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ X) hsub_x (EReal.coe_ne_top (f w.ofLp.2.ofLp.1))
  rw [innerₗ_apply_apply, EReal.toReal_coe, EReal.toReal_coe, inner_add_right,
    real_inner_comm v.ofLp.1 (w.ofLp.1 - z'.ofLp.1), ← neg_sub z'.ofLp.1 w.ofLp.1,
    inner_neg_right, ← hB_adj, map_neg, inner_neg_left,
    real_inner_comm z'.ofLp.2.ofLp.2 (B (z'.ofLp.1 - w.ofLp.1))] at hgy
  rw [innerₗ_apply_apply, EReal.toReal_coe, EReal.toReal_coe, inner_add_right,
    real_inner_comm v.ofLp.2.ofLp.1 (w.ofLp.2.ofLp.1 - z'.ofLp.2.ofLp.1),
    ← neg_sub z'.ofLp.2.ofLp.1 w.ofLp.2.ofLp.1, inner_neg_right, ← hA_adj, map_neg,
    inner_neg_left, real_inner_comm z'.ofLp.2.ofLp.2 (A (z'.ofLp.2.ofLp.1 -
      w.ofLp.2.ofLp.1))] at hfx
  rw [admmLagReal_def, admmLagReal_def, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, hres_eq, map_sub,
    real_inner_comm (A z'.ofLp.2.ofLp.1 + B z'.ofLp.1 - b),
    inner_add_left, inner_add_right, inner_sub_right, inner_sub_left,
    real_inner_comm z'.ofLp.2.ofLp.2 (A z'.ofLp.2.ofLp.1),
    real_inner_comm z'.ofLp.2.ofLp.2 (B z'.ofLp.1),
    real_inner_comm z'.ofLp.2.ofLp.2 b] at hgy hfx ⊢
  linarith

/-- **Remark 2 (`average_rate.tex:789-791`, inexact ADMM ergodic rate)**: Applying the
inexact proximal framework to the ADMM metric operator
`Optimization.admmBlockOp (Y := Y) η A A_adj` (`η > 0`) and three-block saddle
subdifferential `admmSaddleSubdiff` over a region `Z_admm` of diameter at most `D` yields
the $\mathcal{O}(1/k)$ ergodic Lagrangian gap bound with additive error accumulation. -/
theorem inexact_admm_ergodic_rate {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {X₀ : Set X} {Y₀ : Set Y} {Λ₀ : Set Λ} {D : ℝ}
    (hdiam : ∀ u v : WithLp 2 (Y × WithLp 2 (X × Λ)),
      u ∈ {z | z.ofLp.1 ∈ Y₀ ∧ z.ofLp.2.ofLp.1 ∈ X₀ ∧ z.ofLp.2.ofLp.2 ∈ Λ₀} →
      v ∈ {z | z.ofLp.1 ∈ Y₀ ∧ z.ofLp.2.ofLp.1 ∈ X₀ ∧ z.ofLp.2.ofLp.2 ∈ Λ₀} →
      ‖u - v‖ ≤ D)
    {f : X → ℝ} {g : Y → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y}
    (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η)
    {eps z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsInexactProxIter (Optimization.admmBlockOp (Y := Y) η A A_adj)
      (admmSaddleSubdiff (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A A_adj B B_adj b)
      eps z)
    (hmem : ∀ k : ℕ,
      z (k + 1) ∈ {z | z.ofLp.1 ∈ Y₀ ∧ z.ofLp.2.ofLp.1 ∈ X₀ ∧ z.ofLp.2.ofLp.2 ∈ Λ₀})
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hw : w ∈ {z | z.ofLp.1 ∈ Y₀ ∧ z.ofLp.2.ofLp.1 ∈ X₀ ∧ z.ofLp.2.ofLp.2 ∈ Λ₀}) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let lamBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.2) k
    admmLagReal f g A B b yBar xBar w.ofLp.2.ofLp.2 -
        admmLagReal f g A B b w.ofLp.1 w.ofLp.2.ofLp.1 lamBar ≤
      Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (w - z 0) /
          (2 * (k : ℝ)) +
        (D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) / (k : ℝ) := by
  intro yBar xBar lamBar
  let P := Optimization.admmBlockOp (Y := Y) η A A_adj
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum := inexact_sum_gap_le (Optimization.isSelfAdjointPSD_admmBlockOp (Y := Y) hη hA_adj)
    (fun i ↦ admm_inexact_step_le hA_adj hB_adj b (w := w) (hz i))
    (fun i ↦ hdiam (z (i + 1)) w (hmem i) hw) k
  have hres : ⟪w.ofLp.2.ofLp.2, A xBar + B yBar - b⟫_ℝ =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        ⟪w.ofLp.2.ofLp.2, A (z (i + 1)).ofLp.2.ofLp.1 + B (z (i + 1)).ofLp.1 - b⟫_ℝ := by
    conv_lhs =>
      rw [show A xBar = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, A (z (i + 1)).ofLp.2.ofLp.1 by
        simpa only [xBar, ContinuousLinearMap.coe_coe, Optimization.cesaroAvg_eq_sum_range] using
          Optimization.linearMap_cesaroAvg A.toLinearMap (fun i ↦ (z i).ofLp.2.ofLp.1) k,
        show B yBar = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, B (z (i + 1)).ofLp.1 by
          simpa only [yBar, ContinuousLinearMap.coe_coe, Optimization.cesaroAvg_eq_sum_range] using
            Optimization.linearMap_cesaroAvg B.toLinearMap (fun i ↦ (z i).ofLp.1) k,
        show b = (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, b by
          rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ hk_pos.ne', one_smul]]
    rw [← smul_add, ← smul_sub, real_inner_smul_right,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, inner_sum]
  have havg :
      admmLagReal f g A B b yBar xBar w.ofLp.2.ofLp.2 -
          admmLagReal f g A B b w.ofLp.1 w.ofLp.2.ofLp.1 lamBar ≤
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (admmLagReal f g A B b (z (i + 1)).ofLp.1 (z (i + 1)).ofLp.2.ofLp.1 w.ofLp.2.ofLp.2 -
            admmLagReal f g A B b w.ofLp.1 w.ofLp.2.ofLp.1 (z (i + 1)).ofLp.2.ofLp.2) := by
    simp only [admmLagReal_def]
    conv_lhs =>
      rw [hres, show f w.ofLp.2.ofLp.1 = (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, f w.ofLp.2.ofLp.1 by
        simp [hk_pos.ne'], show g w.ofLp.1 = (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, g w.ofLp.1 by
        simp [hk_pos.ne']]
      simp only [lamBar, Optimization.cesaroAvg_eq_sum_range, real_inner_smul_left, sum_inner]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_sub]
    linarith [Optimization.convexOn_cesaroAvg_le (z := fun i ↦ (z i).ofLp.2.ofLp.1)
        hf_conv hk (fun i _ ↦ Set.mem_univ _),
      Optimization.convexOn_cesaroAvg_le (z := fun i ↦ (z i).ofLp.1)
        hg_conv hk (fun i _ ↦ Set.mem_univ _)]
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hk_pos.le),
    show (k : ℝ)⁻¹ * ((1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) +
      D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) =
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) +
        (D * ∑ i ∈ Finset.Icc 1 k, ‖eps i‖) / (k : ℝ) by ring]

end InexactMethods

/-! ### Non-Degenerate `EuclideanSpace ℝ (Fin 2)` Joint-Satisfiability Witness -/

section NonVacuity

/-- **Joint-satisfiability benchmark on `EuclideanSpace ℝ (Fin 2)`**: For the bilinear
saddle problem `L(x, λ) = -⟪λ, A x⟫_ℝ` with non-diagonal symmetric operator
`A (x₀, x₁) = (x₀ - x₁, -x₀ + x₁)` (`‖A‖ ≤ 2`) and step size `η = 1 / 4`, the constant
stationary sequence `z_k ≡ zStar = ((1, 1), (0, 0)) ≠ 0` jointly satisfies `IsPpmIter`,
`IsPdhgIterReal`, and `IsLinearizedPdhgIter`, and yields the exact $\mathcal{O}(1/k)$ ergodic
rate bound at every `k ≥ 1`. -/
theorem euclideanFin2_unified_ergodic_benchmark :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 ![x 0 - x 1, -x 0 + x 1]
          map_add' := fun x y ↦ by
            apply WithLp.ofLp_injective 2
            ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c x ↦ by
            apply WithLp.ofLp_injective 2
            ext i; fin_cases i <;> simp <;> ring }
    let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (WithLp.toLp 2 ![1, 1], 0)
    let zSeq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ zStar
    let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x lam ↦ -⟪lam, A x⟫_ℝ
    zStar ≠ 0 ∧
      IsPpmIter L (1 / 4 : ℝ) zSeq ∧
      IsPdhgIterReal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) A A (1 / 4 : ℝ) zSeq ∧
      IsLinearizedPdhgIter (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) A A (1 / 4 : ℝ) zSeq ∧
      ∀ k : ℕ, 1 ≤ k → ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        L (Optimization.cesaroAvg (fun i ↦ (zSeq i).ofLp.1) k) w.ofLp.2 -
            L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (zSeq i).ofLp.2) k) ≤
          Optimization.psdNormSq (Optimization.symmBlockOp (1 / (1 / 4 : ℝ)) A A)
            (w - zSeq 0) / (2 * (k : ℝ)) := by
  intro A zStar zSeq L
  have hne : zStar ≠ 0 := by
    intro h0
    have h0' := congrArg (fun p ↦ (p.ofLp.1).ofLp 0) h0
    simp [zStar] at h0'
  have hA_symm : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, A, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hnormA : ‖A‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsq : (x.ofLp 0 - x.ofLp 1) ^ 2 + (-x.ofLp 0 + x.ofLp 1) ^ 2 ≤
        4 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
    calc Real.sqrt ((x.ofLp 0 - x.ofLp 1) ^ 2 + (-x.ofLp 0 + x.ofLp 1) ^ 2)
        ≤ Real.sqrt (4 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hAz : A (WithLp.toLp 2 ![1, 1]) = 0 := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [A]
  have hppm : IsPpmIter L (1 / 4 : ℝ) zSeq := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [isMinOn_univ_iff]
      intro x
      simp only [zSeq, zStar, L, inner_zero_left, neg_zero, zero_add, sub_self,
        norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    · rw [isMinOn_univ_iff]
      intro lam
      simp only [zSeq, zStar, L, hAz, inner_zero_right, neg_zero, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero]
      positivity
  have hpdhg : IsPdhgIterReal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) A A (1 / 4 : ℝ) zSeq := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [isMinOn_univ_iff]
      intro x
      simp only [zSeq, zStar, map_zero, inner_zero_left, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero]
      positivity
    · rw [isMinOn_univ_iff]
      intro lam
      have h2x : (2 : ℝ) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![1, 1] = WithLp.toLp 2 ![1, 1] := by
        rw [two_smul]; abel
      simp only [zSeq, zStar, h2x, hAz, inner_zero_left, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, sub_zero, add_zero]
      positivity
  have hlpdhg : IsLinearizedPdhgIter (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) A A (1 / 4 : ℝ) zSeq := by
    intro k
    have h2x : (2 : ℝ) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1, 1] = WithLp.toLp 2 ![1, 1] := by
      rw [two_smul]; abel
    refine ⟨?_, ?_⟩
    · simp [zSeq, zStar]
    · simp [zSeq, zStar, h2x, hAz]
  refine ⟨hne, hppm, hpdhg, hlpdhg, fun k hk w ↦ ?_⟩
  have hrate := pdhg_ergodic_rate_real (convexOn_const 0 convex_univ)
    (convexOn_const 0 convex_univ) hA_symm (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith : (1 / 4 : ℝ) * ‖A‖ ≤ 1) hpdhg hk w
  simpa only [pdhgLagReal_def, zero_sub, sub_zero, L] using hrate

end NonVacuity

end Papers.arxiv_2305_02165
