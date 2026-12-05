module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Jinwen Yang, "On a Unified and
   Simplified Proof for the Ergodic Convergence Rates of PPM, PDHG and ADMM", arXiv:2305.02165,
   https://arxiv.org/abs/2305.02165v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Papers.arxiv_2305_02165.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Degenerate-Metric Proximal Point Equivalences for PPM, PDHG, and ADMM (`arXiv:2305.02165`)

Proves Section 2's three operator-splitting equivalences showing that PPM (Algorithm 1),
PDHG (Algorithm 2), and ADMM (Algorithm 3) are all instances of the generic degenerate-metric
proximal point inclusion `P (z k - z (k + 1)) ∈ F (z (k + 1))` with suitable self-adjoint
positive-semidefinite operators `P`.

## Main declarations

- `Papers.arxiv_2305_02165.ppm_isGenericProxIter`,
  `Papers.arxiv_2305_02165.isPpmIter_iff_isGenericProxIter`:
  Lemma 1 on real inner product spaces.
- `Papers.arxiv_2305_02165.pdhg_isGenericProxIter_iff`,
  `Papers.arxiv_2305_02165.pdhg_isGenericProxIter`,
  `Papers.arxiv_2305_02165.pdhgReal_isGenericProxIter_iff`,
  `Papers.arxiv_2305_02165.pdhgReal_isGenericProxIter`,
  `Papers.arxiv_2305_02165.pdhg_isGenericProxIter_fenchelConjugate`,
  `Papers.arxiv_2305_02165.pdhg_isGenericProxIter_inGamma0`,
  `Papers.arxiv_2305_02165.pdhg_isGenericProxIter_euclidean`:
  Lemma 2 equivalences and specializations for extended-real, real-valued,
  Fenchel-conjugate, `Γ₀`, and Euclidean matrix formulations.
- `Papers.arxiv_2305_02165.admm_isGenericProxIter_iff`,
  `Papers.arxiv_2305_02165.admm_isGenericProxIter`,
  `Papers.arxiv_2305_02165.admmReal_isGenericProxIter`,
  `Papers.arxiv_2305_02165.admm_isGenericProxIter_euclidean`:
  Lemma 3 equivalence and formulations for extended-real, real-valued, and
  Euclidean matrix settings.

## Source correspondence

Compiled source: `average_rate.tex` (`arXiv:2305.02165`, Section 2).

- `\label{lem:ppm}`: `ppm_isGenericProxIter`, `isPpmIter_iff_isGenericProxIter`.
- `\label{lem:pdhg}`: `pdhg_isGenericProxIter_iff`, `pdhg_isGenericProxIter`,
  `pdhgReal_isGenericProxIter_iff`, `pdhgReal_isGenericProxIter`,
  `pdhg_isGenericProxIter_fenchelConjugate`, `pdhg_isGenericProxIter_inGamma0`,
  `pdhg_isGenericProxIter_euclidean`.
- `\label{lem:admm}`: `admm_isGenericProxIter_iff`, `admm_isGenericProxIter`,
  `admmReal_isGenericProxIter`, `admm_isGenericProxIter_euclidean`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_02165

/-! ### Quadratic Perturbation Gradients -/

section QuadGradients

private lemma convexOn_norm_sq_self (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ConvexOn ℝ Set.univ (fun u : H ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have hid :
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 =
        a * b * ‖x - y‖ ^ 2 := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y x]
    ring
  have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma hasFDerivAt_norm_sq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ : H) :
    HasFDerivAt (fun u : H ↦ ‖u‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : H ↦ ‖x₀ + h‖ ^ 2 - ‖x₀‖ ^ 2 - innerSL ℝ ((2 : ℝ) • x₀) h) =
      fun h : H ↦ ‖h‖ ^ 2 := by
    ext h
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      innerSL_apply_apply, real_inner_smul_left, real_inner_comm h x₀]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma hasFDerivAt_shifted_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (η : ℝ) (x₀ x : H) :
    HasFDerivAt (fun u : H ↦ (1 / (2 * η)) * ‖u - x₀‖ ^ 2)
      (innerSL ℝ ((1 / η) • (x - x₀))) x := by
  have hsub : HasFDerivAt (fun u : H ↦ u - x₀) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hnorm : HasFDerivAt (fun u : H ↦ ‖u - x₀‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (x - x₀))) x := by
    simpa [Function.comp_def] using (hasFDerivAt_norm_sq_self (x - x₀)).comp x hsub
  have hmul : HasFDerivAt (fun u : H ↦ (1 / (2 * η)) * ‖u - x₀‖ ^ 2)
      ((1 / (2 * η)) • innerSL ℝ ((2 : ℝ) • (x - x₀))) x :=
    hnorm.const_mul (1 / (2 * η))
  convert hmul using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma convexOn_shifted_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {η : ℝ} (hη : 0 < η) (x₀ : H) :
    ConvexOn ℝ Set.univ (fun u : H ↦ (1 / (2 * η)) * ‖u - x₀‖ ^ 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun u : H ↦ ‖u - x₀‖ ^ 2) := by
    simpa [Function.comp_def] using
      (convexOn_norm_sq_self H).comp_affineMap
        (AffineMap.id ℝ H - AffineMap.const ℝ H x₀)
  exact hconv.smul (by positivity)

private lemma hasFDerivAt_linear_plus_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (η : ℝ) (c x₀ x : H) :
    HasFDerivAt (fun u : H ↦ ⟪c, u - x₀⟫_ℝ + (1 / (2 * η)) * ‖u - x₀‖ ^ 2)
      (innerSL ℝ (c + (1 / η) • (x - x₀))) x := by
  have hlin : HasFDerivAt (fun u : H ↦ ⟪c, u - x₀⟫_ℝ) (innerSL ℝ c) x := by
    have hsub : HasFDerivAt (fun u : H ↦ u - x₀) (ContinuousLinearMap.id ℝ H) x :=
      (hasFDerivAt_id x).sub_const x₀
    simpa [Function.comp_def] using ((innerSL ℝ c).hasFDerivAt).comp x hsub
  convert hlin.add (hasFDerivAt_shifted_quad η x₀ x) using 1
  ext v
  simp

private lemma convexOn_linear_plus_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {η : ℝ} (hη : 0 < η) (c x₀ : H) :
    ConvexOn ℝ Set.univ (fun u : H ↦ ⟪c, u - x₀⟫_ℝ + (1 / (2 * η)) * ‖u - x₀‖ ^ 2) := by
  have hlin : ConvexOn ℝ Set.univ (fun u : H ↦ ⟪c, u - x₀⟫_ℝ) := by
    have h1 : ConvexOn ℝ Set.univ (fun u : H ↦ ⟪c, u⟫_ℝ) :=
      (innerSL ℝ c).toLinearMap.convexOn convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun _ : H ↦ -⟪c, x₀⟫_ℝ) :=
      convexOn_const (-⟪c, x₀⟫_ℝ) convex_univ
    convert h1.add h2 using 1
    ext u
    simp [sub_eq_add_neg, inner_add_right, inner_neg_right]
  exact hlin.add (convexOn_shifted_quad hη x₀)

private lemma hasFDerivAt_admm_quad {E Λ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    (η : ℝ) (M : E →L[ℝ] Λ) (M_adj : Λ →L[ℝ] E)
    (h_adj : ∀ u lam, ⟪M u, lam⟫_ℝ = ⟪u, M_adj lam⟫_ℝ) (c : E) (r : Λ) (u : E) :
    HasFDerivAt (fun v : E ↦ -⟪c, v⟫_ℝ + (η / 2) * ‖M v + r‖ ^ 2)
      (innerSL ℝ (-c + η • M_adj (M u + r))) u := by
  have hlin : HasFDerivAt (fun v : E ↦ -⟪c, v⟫_ℝ) (innerSL ℝ (-c)) u := by
    convert (innerSL ℝ (-c)).hasFDerivAt using 1
    ext v
    simp
  have haff : HasFDerivAt (fun v : E ↦ M v + r) M u :=
    M.hasFDerivAt.add_const r
  have hnorm : HasFDerivAt (fun v : E ↦ ‖M v + r‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • M_adj (M u + r))) u := by
    change HasFDerivAt ((fun w : Λ ↦ ‖w‖ ^ 2) ∘ fun v : E ↦ M v + r)
      (innerSL ℝ ((2 : ℝ) • M_adj (M u + r))) u
    have hcomp := (hasFDerivAt_norm_sq_self (M u + r)).comp u haff
    convert hcomp using 1
    ext v
    calc
      ⟪(2 : ℝ) • M_adj (M u + r), v⟫_ℝ
          = 2 * ⟪M_adj (M u + r), v⟫_ℝ := real_inner_smul_left _ _ _
      _ = 2 * ⟪v, M_adj (M u + r)⟫_ℝ := by rw [real_inner_comm]
      _ = 2 * ⟪M v, M u + r⟫_ℝ := by rw [← h_adj]
      _ = 2 * ⟪M u + r, M v⟫_ℝ := by rw [real_inner_comm]
      _ = ⟪(2 : ℝ) • (M u + r), M v⟫_ℝ := (real_inner_smul_left _ _ _).symm
  have hquad : HasFDerivAt (fun v : E ↦ (η / 2) * ‖M v + r‖ ^ 2)
      (innerSL ℝ (η • M_adj (M u + r))) u := by
    convert hnorm.const_mul (η / 2) using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  convert hlin.add hquad using 1
  ext v
  simp

private lemma convexOn_admm_quad {E Λ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    {η : ℝ} (hη : 0 < η) (M : E →L[ℝ] Λ) (c : E) (r : Λ) :
    ConvexOn ℝ Set.univ (fun v : E ↦ -⟪c, v⟫_ℝ + (η / 2) * ‖M v + r‖ ^ 2) := by
  have hlin : ConvexOn ℝ Set.univ (fun v : E ↦ -⟪c, v⟫_ℝ) := by
    have h1 : ConvexOn ℝ Set.univ (fun v : E ↦ ⟪-c, v⟫_ℝ) :=
      (innerSL ℝ (-c)).toLinearMap.convexOn convex_univ
    simpa [inner_neg_left] using h1
  have hnorm : ConvexOn ℝ Set.univ (fun v : E ↦ ‖M v + r‖ ^ 2) := by
    simpa [Function.comp_def] using
      (convexOn_norm_sq_self Λ).comp_affineMap
        (M.toLinearMap.toAffineMap + AffineMap.const ℝ E r)
  exact hlin.add (hnorm.smul (by positivity))

end QuadGradients

/-! ### Lemma 1: Proximal Point Method Equivalence -/

section LemmaPpm

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- **Lemma 1**: For a convex--concave minimax objective `L : X → Λ → ℝ` and
step size `η > 0`, the PPM update rule (`IsPpmIter L η z`) is equivalent to the generic
proximal inclusion `IsGenericProxIter ((1 / η) • ContinuousLinearMap.id ℝ _) (saddleSubdiff L) z`.
-/
theorem isPpmIter_iff_isGenericProxIter {L : X → Λ → ℝ}
    (hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ L x lam))
    (hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ L x lam))
    {η : ℝ} (hη : 0 < η) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPpmIter L η z ↔
      IsGenericProxIter ((1 / η) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Λ)))
        (Optimization.saddleSubdiff L) z := by
  simp only [isPpmIter_iff, isGenericProxIter_iff, Optimization.mem_saddleSubdiff_iff,
    smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_smul,
    WithLp.ofLp_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · rw [Optimization.isMinOn_add_iff_neg_mem_subdifferential
      (hL_conv (z (k + 1)).ofLp.2) (convexOn_shifted_quad hη (z k).ofLp.1)
      (hasFDerivAt_shifted_quad η (z k).ofLp.1 (z (k + 1)).ofLp.1)]
    have hneg : -((1 / η) • ((z (k + 1)).ofLp.1 - (z k).ofLp.1)) =
        (1 / η) • ((z k).ofLp.1 - (z (k + 1)).ofLp.1) := by
      rw [← smul_neg, neg_sub]
    rw [hneg]
  · change IsMinOn (fun lam ↦ (-fun u ↦ L (z (k + 1)).ofLp.1 u) lam +
        (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2) Set.univ (z (k + 1)).ofLp.2 ↔ _
    rw [Optimization.isMinOn_add_iff_neg_mem_subdifferential
      (hL_conc (z (k + 1)).ofLp.1).neg (convexOn_shifted_quad hη (z k).ofLp.2)
      (hasFDerivAt_shifted_quad η (z k).ofLp.2 (z (k + 1)).ofLp.2)]
    have hneg : -((1 / η) • ((z (k + 1)).ofLp.2 - (z k).ofLp.2)) =
        (1 / η) • ((z k).ofLp.2 - (z (k + 1)).ofLp.2) := by
      rw [← smul_neg, neg_sub]
    rw [hneg]
    rfl

/-- Forward direction of Lemma 1. -/
theorem ppm_isGenericProxIter {L : X → Λ → ℝ}
    (hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ L x lam))
    (hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ L x lam))
    {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (X × Λ)} (hz : IsPpmIter L η z) :
    IsGenericProxIter ((1 / η) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Λ)))
      (Optimization.saddleSubdiff L) z :=
  (isPpmIter_iff_isGenericProxIter hL_conv hL_conc hη z).1 hz

end LemmaPpm

/-! ### Lemma 2: PDHG Equivalence -/

section LemmaPdhg

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- **Lemma 2 (`\label{lem:pdhg}`, extended-real equivalence)**: For proper convex potentials
`f : X → EReal` and `gConj : Λ → EReal` and step size `η > 0`, the PDHG update rule
(`IsPdhgIter f gConj A A_adj η z`) is equivalent to the generic degenerate-metric proximal
inclusion `IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
(Optimization.erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ) gConj) z`. -/
theorem pdhg_isGenericProxIter_iff {f : X → EReal} {gConj : Λ → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential gConj)
    (hg_conv : Convex ℝ {q : Λ × ℝ | gConj q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPdhgIter f gConj A A_adj η z ↔
      IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
        (Optimization.erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ) gConj) z := by
  have hx_vec : ∀ k : ℕ,
      (Optimization.symmBlockOp (1 / η) A A_adj (z k - z (k + 1))).ofLp.1 +
          A_adj (z (k + 1)).ofLp.2 =
        -(-A_adj (z k).ofLp.2 + (1 / η) • ((z (k + 1)).ofLp.1 - (z k).ofLp.1)) := by
    intro k
    simp only [Optimization.symmBlockOp_apply, WithLp.ofLp_sub, Prod.fst_sub, map_sub,
      smul_sub]
    abel
  have hlam_vec : ∀ k : ℕ,
      (Optimization.symmBlockOp (1 / η) A A_adj (z k - z (k + 1))).ofLp.2 -
          A (z (k + 1)).ofLp.1 =
        -(A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1) +
          (1 / η) • ((z (k + 1)).ofLp.2 - (z k).ofLp.2)) := by
    intro k
    simp only [Optimization.symmBlockOp_apply, WithLp.ofLp_sub, Prod.snd_sub, map_sub,
      map_smul, smul_sub]
    module
  constructor
  · intro hz k
    obtain ⟨hx_min, hlam_min⟩ := hz k
    have hx_min' :
        IsMinOn (fun x ↦ f x +
          ((⟪-A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
            (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.1 := by
      simpa only [inner_neg_left] using hx_min
    have hx_sub := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hf_prop hf_conv
      (convexOn_linear_plus_quad hη (-A_adj (z k).ofLp.2) (z k).ofLp.1)
      (hasFDerivAt_linear_plus_quad η (-A_adj (z k).ofLp.2) (z k).ofLp.1
        (z (k + 1)).ofLp.1)).1 hx_min'
    have hlam_sub := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hg_prop hg_conv
      (convexOn_linear_plus_quad hη
        (A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1)) (z k).ofLp.2)
      (hasFDerivAt_linear_plus_quad η
        (A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1)) (z k).ofLp.2
        (z (k + 1)).ofLp.2)).1 hlam_min
    have hbil := Optimization.mem_erealSaddleSubdiff_bilinear_iff (A : X →ₗ[ℝ] Λ)
      (A_adj : Λ →ₗ[ℝ] X) h_adj hf_prop.ne_bot hg_prop.ne_bot
      (z := z (k + 1)) (w := Optimization.symmBlockOp (1 / η) A A_adj (z k - z (k + 1)))
    simp only [ContinuousLinearMap.coe_coe] at hbil
    rw [hbil]
    refine ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ Λ) hlam_sub,
      TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx_sub, ?_, ?_⟩
    · rw [hx_vec k]
      exact hx_sub
    · rw [hlam_vec k]
      exact hlam_sub
  · intro hgen k
    have hk := hgen k
    have hbil := Optimization.mem_erealSaddleSubdiff_bilinear_iff (A : X →ₗ[ℝ] Λ)
      (A_adj : Λ →ₗ[ℝ] X) h_adj hf_prop.ne_bot hg_prop.ne_bot
      (z := z (k + 1)) (w := Optimization.symmBlockOp (1 / η) A A_adj (z k - z (k + 1)))
    simp only [ContinuousLinearMap.coe_coe] at hbil
    rw [hbil] at hk
    obtain ⟨_, _, hx_mem, hlam_mem⟩ := hk
    rw [hx_vec k] at hx_mem
    rw [hlam_vec k] at hlam_mem
    have hx_min' := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hf_prop hf_conv
      (convexOn_linear_plus_quad hη (-A_adj (z k).ofLp.2) (z k).ofLp.1)
      (hasFDerivAt_linear_plus_quad η (-A_adj (z k).ofLp.2) (z k).ofLp.1
        (z (k + 1)).ofLp.1)).2 hx_mem
    have hlam_min := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hg_prop hg_conv
      (convexOn_linear_plus_quad hη
        (A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1)) (z k).ofLp.2)
      (hasFDerivAt_linear_plus_quad η
        (A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1)) (z k).ofLp.2
        (z (k + 1)).ofLp.2)).2 hlam_mem
    refine ⟨?_, hlam_min⟩
    simpa only [inner_neg_left] using hx_min'

/-- **Lemma 2 (`\label{lem:pdhg}`, extended-real form)**: For proper convex potentials
`f : X → EReal` and `gConj : Λ → EReal` and step size `η > 0`, the PDHG update rule
(`IsPdhgIter f gConj A A_adj η z`) satisfies the generic degenerate-metric proximal inclusion
`Optimization.symmBlockOp (1 / η) A A_adj (z k - z (k + 1)) ∈
Optimization.erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ) gConj (z (k + 1))`. -/
theorem pdhg_isGenericProxIter {f : X → EReal} {gConj : Λ → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential gConj)
    (hg_conv : Convex ℝ {q : Λ × ℝ | gConj q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPdhgIter f gConj A A_adj η z) :
    IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
      (Optimization.erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ) gConj) z :=
  (pdhg_isGenericProxIter_iff hf_prop hf_conv hg_prop hg_conv h_adj hη z).1 hz

/-- **Lemma 2 (`\label{lem:pdhg}`, real-valued equivalence)**: For everywhere-finite convex
functions `f : X → ℝ` and `gConj : Λ → ℝ` and `η > 0`, the PDHG update rule
(`IsPdhgIterReal f gConj A A_adj η z`) is equivalent to
`IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj) (saddleSubdiff _) z`. -/
theorem pdhgReal_isGenericProxIter_iff {f : X → ℝ} {gConj : Λ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ gConj)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPdhgIterReal f gConj A A_adj η z ↔
      IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
        (Optimization.saddleSubdiff (pdhgLagReal f A gConj)) z := by
  have hf_prop : VariationalAnalysis.IsProperPotential (fun x ↦ (f x : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_prop : VariationalAnalysis.IsProperPotential (fun lam ↦ (gConj lam : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_epi : Convex ℝ {q : X × ℝ | (f q.1 : EReal) ≤ q.2} := by
    convert hf_conv.convex_epigraph using 1
    ext ⟨q, r⟩; simp [EReal.coe_le_coe_iff]
  have hg_epi : Convex ℝ {q : Λ × ℝ | (gConj q.1 : EReal) ≤ q.2} := by
    convert hg_conv.convex_epigraph using 1
    ext ⟨q, r⟩; simp [EReal.coe_le_coe_iff]
  rw [isPdhgIterReal_iff_isPdhgIter_coe,
    pdhg_isGenericProxIter_iff hf_prop hf_epi hg_prop hg_epi h_adj hη z,
    isGenericProxIter_iff, isGenericProxIter_iff]
  refine forall_congr' fun k ↦ ?_
  have hbil := Optimization.mem_erealSaddleSubdiff_bilinear_iff (A : X →ₗ[ℝ] Λ)
    (A_adj : Λ →ₗ[ℝ] X) h_adj hf_prop.ne_bot hg_prop.ne_bot
    (z := z (k + 1)) (w := Optimization.symmBlockOp (1 / η) A A_adj (z k - z (k + 1)))
  simp only [ContinuousLinearMap.coe_coe] at hbil
  rw [hbil, Optimization.mem_saddleSubdiff_iff]
  have h1_fun :
      (fun x' ↦ (pdhgLagReal f A gConj x' (z (k + 1)).ofLp.2 : EReal)) =
        fun x' ↦ (f x' : EReal) +
          (((innerₗ X) x' (-A_adj (z (k + 1)).ofLp.2) +
            (-gConj (z (k + 1)).ofLp.2 : ℝ) : ℝ) : EReal) := by
    funext x'
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, pdhgLagReal_def, innerₗ_apply_apply,
      inner_neg_right, ← h_adj x' (z (k + 1)).ofLp.2, real_inner_comm (A x')]
    ring
  have h2_fun :
      (fun lam' ↦ (-pdhgLagReal f A gConj (z (k + 1)).ofLp.1 lam' : EReal)) =
        fun lam' ↦ (gConj lam' : EReal) +
          (((innerₗ Λ) lam' (A (z (k + 1)).ofLp.1) +
            (-f (z (k + 1)).ofLp.1 : ℝ) : ℝ) : EReal) := by
    funext lam'
    rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff, pdhgLagReal_def, innerₗ_apply_apply]
    ring
  rw [h1_fun, h2_fun,
    TauCeti.mem_subdifferential_add_affine_iff (innerₗ X) (-A_adj (z (k + 1)).ofLp.2)
      (-gConj (z (k + 1)).ofLp.2),
    TauCeti.mem_subdifferential_add_affine_iff (innerₗ Λ) (A (z (k + 1)).ofLp.1)
      (-f (z (k + 1)).ofLp.1), sub_neg_eq_add]
  simp [EReal.coe_ne_top]

/-- **Lemma 2 (`\label{lem:pdhg}`, real-valued form)**: For everywhere-finite convex functions
`f : X → ℝ` and `gConj : Λ → ℝ` and `η > 0`, the PDHG update rule (`IsPdhgIterReal`) is an
instance of `IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj) (saddleSubdiff _) z`.
-/
theorem pdhgReal_isGenericProxIter {f : X → ℝ} {gConj : Λ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ gConj)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPdhgIterReal f gConj A A_adj η z) :
    IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
      (Optimization.saddleSubdiff (pdhgLagReal f A gConj)) z :=
  (pdhgReal_isGenericProxIter_iff hf_conv hg_conv h_adj hη z).1 hz

/-- Specialization of Lemma 2 to `gConj = g*`, the Fenchel conjugate of a
proper potential `g : Λ → EReal` whose conjugate is not identically `⊤`. -/
theorem pdhg_isGenericProxIter_fenchelConjugate {f : X → EReal} {g : Λ → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hgConj_top : ∃ lam₀, TauCeti.fenchelConjugate (innerₗ Λ) g lam₀ ≠ ⊤)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPdhgIter f (TauCeti.fenchelConjugate (innerₗ Λ) g) A A_adj η z) :
    IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A_adj)
      (Optimization.erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ)
        (TauCeti.fenchelConjugate (innerₗ Λ) g)) z := by
  obtain ⟨_, lam_g, hlam_g⟩ := VariationalAnalysis.isProperPotential_iff.1 hg_prop
  have hgConj_prop :
      VariationalAnalysis.IsProperPotential (TauCeti.fenchelConjugate (innerₗ Λ) g) :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun lam ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ Λ) hlam_g lam, hgConj_top⟩
  exact pdhg_isGenericProxIter hf_prop hf_conv hgConj_prop
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Λ) g) h_adj hη hz

/-- Hilbert-space specialization of Lemma 2 for `f, g ∈ Γ₀` and the
Hilbert adjoint `A.adjoint`. -/
theorem pdhg_isGenericProxIter_inGamma0 [CompleteSpace X] [CompleteSpace Λ]
    {f : X → EReal} {g : Λ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (A : X →L[ℝ] Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPdhgIter f (TauCeti.fenchelConjugate (innerₗ Λ) g) A A.adjoint η z) :
    IsGenericProxIter (Optimization.symmBlockOp (1 / η) A A.adjoint)
      (Optimization.erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ)
        (TauCeti.fenchelConjugate (innerₗ Λ) g)) z := by
  have hgConj : VariationalAnalysis.InGamma0 (TauCeti.fenchelConjugate (innerₗ Λ) g) :=
    hg.fenchelConjugate
  exact pdhg_isGenericProxIter hf.isProperPotential hf.convex_epigraph
    hgConj.isProperPotential hgConj.convex_epigraph
    (fun x lam ↦ by
      calc
        ⟪A x, lam⟫_ℝ = ⟪lam, A x⟫_ℝ := real_inner_comm _ _
        _ = ⟪A.adjoint lam, x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left A x lam).symm
        _ = ⟪x, A.adjoint lam⟫_ℝ := real_inner_comm _ _)
    hη hz

/-- Euclidean matrix specialization of Lemma 2 for `A : Matrix m n ℝ` and
`Aᵀ : Matrix n m ℝ`. -/
theorem pdhg_isGenericProxIter_euclidean {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ n → EReal} {gConj : EuclideanSpace ℝ m → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : EuclideanSpace ℝ n × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential gConj)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ m × ℝ | gConj q.1 ≤ q.2})
    (A : Matrix m n ℝ) {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ m)}
    (hz : IsPdhgIter f gConj A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM η z) :
    IsGenericProxIter
      (Optimization.symmBlockOp (1 / η) A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM)
      (Optimization.erealSaddleSubdiff f
        (fun x lam ↦ -⟪lam, A.rectToEuclideanCLM x⟫_ℝ) gConj) z :=
  pdhg_isGenericProxIter hf_prop hf_conv hg_prop hg_conv
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A) hη hz

end LemmaPdhg

/-! ### Lemma 3: ADMM Equivalence -/

section LemmaAdmm

variable {X Y Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- **Lemma 3 (`\label{lem:admm}`, extended-real equivalence)**: For proper convex potentials
`f : X → EReal` and `g : Y → EReal` and penalty parameter `η > 0`, the ADMM update rule
(`IsAdmmIter f g A A_adj B B_adj b η z`) is equivalent to the degenerate three-block proximal
inclusion `IsGenericProxIter (Optimization.admmBlockOp η A A_adj)
(admmSaddleSubdiff f g A A_adj B B_adj b) z`. -/
theorem admm_isGenericProxIter_iff {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y}
    (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η)
    (z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))) :
    IsAdmmIter f g A A_adj B B_adj b η z ↔
      IsGenericProxIter (Optimization.admmBlockOp (Y := Y) η A A_adj)
        (admmSaddleSubdiff f g A A_adj B B_adj b) z := by
  have hres_of_lam : ∀ k : ℕ,
      (z (k + 1)).ofLp.2.ofLp.2 =
        (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) →
      η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) =
        (z k).ofLp.2.ofLp.2 - (z (k + 1)).ofLp.2.ofLp.2 := by
    intro k hlam_eq
    rw [hlam_eq]
    abel
  have hy_vec_of_res : ∀ k : ℕ,
      η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) =
        (z k).ofLp.2.ofLp.2 - (z (k + 1)).ofLp.2.ofLp.2 →
      (Optimization.admmBlockOp (Y := Y) η A A_adj (z k - z (k + 1))).ofLp.1 +
          B_adj (z (k + 1)).ofLp.2.ofLp.2 =
        -(-B_adj (z k).ofLp.2.ofLp.2 +
          η • B_adj (B (z (k + 1)).ofLp.1 + (A (z k).ofLp.2.ofLp.1 - b))) := by
    intro k hres
    have hrearr : B (z (k + 1)).ofLp.1 + (A (z k).ofLp.2.ofLp.1 - b) =
        A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b := by abel
    rw [Optimization.admmBlockOp_apply, WithLp.ofLp_toLp, zero_add, hrearr, ← map_smul, hres,
      map_sub]
    abel
  have hx_vec_of_res : ∀ k : ℕ,
      η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) =
        (z k).ofLp.2.ofLp.2 - (z (k + 1)).ofLp.2.ofLp.2 →
      (Optimization.admmBlockOp (Y := Y) η A A_adj (z k - z (k + 1))).ofLp.2.ofLp.1 +
          A_adj (z (k + 1)).ofLp.2.ofLp.2 =
        -(-A_adj (z (k + 1)).ofLp.2.ofLp.2 +
          η • A_adj (A (z (k + 1)).ofLp.2.ofLp.1 + (B (z (k + 1)).ofLp.1 - b))) := by
    intro k hres
    have h1 :
        (Optimization.admmBlockOp (Y := Y) η A A_adj (z k - z (k + 1))).ofLp.2.ofLp.1 =
          η • A_adj (A (z k).ofLp.2.ofLp.1 - A (z (k + 1)).ofLp.2.ofLp.1) -
            A_adj ((z k).ofLp.2.ofLp.2 - (z (k + 1)).ofLp.2.ofLp.2) := by
      simp [Optimization.admmBlockOp_apply]
    rw [h1, ← hres]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
    abel
  constructor
  · intro hz k
    obtain ⟨hy_min, hlam_eq, hx_min⟩ := hz k
    have hy_min' :
        IsMinOn (fun y ↦ g y +
          ((-⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
            (η / 2) * ‖B y + (A (z k).ofLp.2.ofLp.1 - b)‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.1 := by
      have harg : ∀ y : Y,
          B y + (A (z k).ofLp.2.ofLp.1 - b) = A (z k).ofLp.2.ofLp.1 + B y - b :=
        fun y ↦ by abel
      simpa only [harg] using hy_min
    have hy_sub := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hg_prop hg_conv
      (convexOn_admm_quad hη B (B_adj (z k).ofLp.2.ofLp.2)
        (A (z k).ofLp.2.ofLp.1 - b))
      (hasFDerivAt_admm_quad η B B_adj hB_adj (B_adj (z k).ofLp.2.ofLp.2)
        (A (z k).ofLp.2.ofLp.1 - b) (z (k + 1)).ofLp.1)).1 hy_min'
    have hx_min' :
        IsMinOn (fun x ↦ f x +
          ((-⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
            (η / 2) * ‖A x + (B (z (k + 1)).ofLp.1 - b)‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.2.ofLp.1 := by
      have harg : ∀ x : X,
          A x + (B (z (k + 1)).ofLp.1 - b) = A x + B (z (k + 1)).ofLp.1 - b :=
        fun x ↦ by abel
      simpa only [harg] using hx_min
    have hx_sub := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hf_prop hf_conv
      (convexOn_admm_quad hη A (A_adj (z (k + 1)).ofLp.2.ofLp.2)
        (B (z (k + 1)).ofLp.1 - b))
      (hasFDerivAt_admm_quad η A A_adj hA_adj (A_adj (z (k + 1)).ofLp.2.ofLp.2)
        (B (z (k + 1)).ofLp.1 - b) (z (k + 1)).ofLp.2.ofLp.1)).1 hx_min'
    have hres := hres_of_lam k hlam_eq
    have hlam_vec :
        (Optimization.admmBlockOp (Y := Y) η A A_adj (z k - z (k + 1))).ofLp.2.ofLp.2 =
          A (z (k + 1)).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b := by
      simp only [Optimization.admmBlockOp_apply, WithLp.ofLp_sub, Prod.snd_sub, map_sub]
      rw [hlam_eq]
      have hη_cancel :
          (1 / η) • (η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b)) =
            A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b := by
        rw [smul_smul, one_div_mul_cancel hη.ne', one_smul]
      rw [smul_sub, hη_cancel]
      abel
    rw [mem_admmSaddleSubdiff_iff]
    refine ⟨hg_prop.ne_bot _, TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hy_sub,
      hf_prop.ne_bot _, TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx_sub, ?_, ?_, hlam_vec⟩
    · rwa [hy_vec_of_res k hres]
    · rwa [hx_vec_of_res k hres]
  · intro hgen k
    have hk := hgen k
    rw [mem_admmSaddleSubdiff_iff] at hk
    obtain ⟨_, _, _, _, hy_mem, hx_mem, hlam_vec⟩ := hk
    have hlam_eq :
        (z (k + 1)).ofLp.2.ofLp.2 =
          (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) := by
      simp only [Optimization.admmBlockOp_apply, WithLp.ofLp_sub, Prod.snd_sub, map_sub]
        at hlam_vec
      have hdiv :
          (1 / η) • ((z k).ofLp.2.ofLp.2 - (z (k + 1)).ofLp.2.ofLp.2) =
            A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b := by
        have hstep := congrArg (· + A (z k).ofLp.2.ofLp.1 - A (z (k + 1)).ofLp.2.ofLp.1) hlam_vec
        rw [smul_sub]
        calc
          (1 / η) • (z k).ofLp.2.ofLp.2 - (1 / η) • (z (k + 1)).ofLp.2.ofLp.2 =
              -A (z k).ofLp.2.ofLp.1 + (1 / η) • (z k).ofLp.2.ofLp.2 -
                (-A (z (k + 1)).ofLp.2.ofLp.1 + (1 / η) • (z (k + 1)).ofLp.2.ofLp.2) +
                A (z k).ofLp.2.ofLp.1 - A (z (k + 1)).ofLp.2.ofLp.1 := by abel
          _ = A (z (k + 1)).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b +
                A (z k).ofLp.2.ofLp.1 - A (z (k + 1)).ofLp.2.ofLp.1 := hstep
          _ = A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b := by abel
      have hmul := congrArg (η • ·) hdiv
      rw [smul_smul, mul_one_div_cancel hη.ne', one_smul] at hmul
      have hfinal := congrArg (fun u ↦ (z k).ofLp.2.ofLp.2 - u) hmul
      simpa only [sub_sub_cancel] using hfinal
    have hres := hres_of_lam k hlam_eq
    rw [hy_vec_of_res k hres] at hy_mem
    rw [hx_vec_of_res k hres] at hx_mem
    have hy_min' := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hg_prop hg_conv
      (convexOn_admm_quad hη B (B_adj (z k).ofLp.2.ofLp.2)
        (A (z k).ofLp.2.ofLp.1 - b))
      (hasFDerivAt_admm_quad η B B_adj hB_adj (B_adj (z k).ofLp.2.ofLp.2)
        (A (z k).ofLp.2.ofLp.1 - b) (z (k + 1)).ofLp.1)).2 hy_mem
    have hx_min' := (Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential
      hf_prop hf_conv
      (convexOn_admm_quad hη A (A_adj (z (k + 1)).ofLp.2.ofLp.2)
        (B (z (k + 1)).ofLp.1 - b))
      (hasFDerivAt_admm_quad η A A_adj hA_adj (A_adj (z (k + 1)).ofLp.2.ofLp.2)
        (B (z (k + 1)).ofLp.1 - b) (z (k + 1)).ofLp.2.ofLp.1)).2 hx_mem
    refine ⟨?_, hlam_eq, ?_⟩
    · have harg : ∀ y : Y,
          A (z k).ofLp.2.ofLp.1 + B y - b = B y + (A (z k).ofLp.2.ofLp.1 - b) :=
        fun y ↦ by abel
      simpa only [harg] using hy_min'
    · have harg : ∀ x : X,
          A x + B (z (k + 1)).ofLp.1 - b = A x + (B (z (k + 1)).ofLp.1 - b) :=
        fun x ↦ by abel
      simpa only [harg] using hx_min'

/-- **Lemma 3 (`\label{lem:admm}`, extended-real form)**: For proper convex potentials
`f : X → EReal` and `g : Y → EReal` and penalty parameter `η > 0`, the ADMM update rule
(`IsAdmmIter f g A A_adj B B_adj b η z`) satisfies the degenerate three-block proximal inclusion
`Optimization.admmBlockOp η A A_adj (z k - z (k + 1)) ∈
admmSaddleSubdiff f g A A_adj B B_adj b (z (k + 1))`. -/
theorem admm_isGenericProxIter {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y}
    (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIter f g A A_adj B B_adj b η z) :
    IsGenericProxIter (Optimization.admmBlockOp (Y := Y) η A A_adj)
      (admmSaddleSubdiff f g A A_adj B B_adj b) z :=
  (admm_isGenericProxIter_iff hf_prop hf_conv hg_prop hg_conv hA_adj hB_adj b hη z).1 hz

/-- **Lemma 3 (`\label{lem:admm}`, real-valued form)**: For everywhere-finite convex functions
`f : X → ℝ` and `g : Y → ℝ` and `η > 0`, the ADMM update rule (`IsAdmmIterReal`) satisfies
`IsGenericProxIter (Optimization.admmBlockOp η A A_adj) (admmSaddleSubdiff ...) z`. -/
theorem admmReal_isGenericProxIter {f : X → ℝ} {g : Y → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y}
    (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIterReal f g A A_adj B B_adj b η z) :
    IsGenericProxIter (Optimization.admmBlockOp (Y := Y) η A A_adj)
      (admmSaddleSubdiff (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A A_adj B B_adj b) z := by
  have hf_prop : VariationalAnalysis.IsProperPotential (fun x ↦ (f x : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_prop : VariationalAnalysis.IsProperPotential (fun y ↦ (g y : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_epi : Convex ℝ {q : X × ℝ | (f q.1 : EReal) ≤ q.2} := by
    convert hf_conv.convex_epigraph using 1
    ext ⟨q, r⟩; simp [EReal.coe_le_coe_iff]
  have hg_epi : Convex ℝ {q : Y × ℝ | (g q.1 : EReal) ≤ q.2} := by
    convert hg_conv.convex_epigraph using 1
    ext ⟨q, r⟩; simp [EReal.coe_le_coe_iff]
  exact admm_isGenericProxIter hf_prop hf_epi hg_prop hg_epi hA_adj hB_adj b hη
    ((isAdmmIterReal_iff_isAdmmIter_coe f g A A_adj B B_adj b η z).1 hz)

/-- Euclidean matrix specialization of Lemma 3 for `A : Matrix p n ℝ`,
`B : Matrix p m ℝ`, and `b : EuclideanSpace ℝ p`. -/
theorem admm_isGenericProxIter_euclidean {p n m : Type*} [Fintype p] [Fintype n] [Fintype m]
    [DecidableEq p] [DecidableEq n] [DecidableEq m]
    {f : EuclideanSpace ℝ n → EReal} {g : EuclideanSpace ℝ m → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : EuclideanSpace ℝ n × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ m × ℝ | g q.1 ≤ q.2})
    (A : Matrix p n ℝ) (B : Matrix p m ℝ) (b : EuclideanSpace ℝ p) {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ p))}
    (hz : IsAdmmIter f g A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM
      B.rectToEuclideanCLM Bᵀ.rectToEuclideanCLM b η z) :
    IsGenericProxIter
      (Optimization.admmBlockOp (Y := EuclideanSpace ℝ m) η
        A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM)
      (admmSaddleSubdiff f g A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM
        B.rectToEuclideanCLM Bᵀ.rectToEuclideanCLM b) z :=
  admm_isGenericProxIter hf_prop hf_conv hg_prop hg_conv
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A)
    (Matrix.inner_rectToEuclideanCLM_eq_transpose B) b hη hz

end LemmaAdmm

end Papers.arxiv_2305_02165
