module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SequentialOptimality

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stabilized SQP Subproblem, Active-Set Measures, and Merit Function

Formalization of the first half of Section 5.2 (`main.tex`, lines
1317–1390) of Fukuda and Okabe (`arXiv:2310.01971`):

1. **Stabilized SQP subproblem (Eq. (5.2))**: `sqpSubproblemObj`,
   `sqpSubproblemFeasible`, candidate multipliers `sqpCandEqMult`, `sqpCandSocMult`, Slater's
   constraint qualification (`sqpSubproblem_slater_conic`, `sqpSubproblem_strictly_feasible`),
   and strict convexity and uniqueness of the global minimizer for $M_k \succ 0$
   (`sqpSubproblem_strictConvexOn`, `sqpSubproblem_unique_minimizer`).
2. **$\epsilon$-active sets, violation/optimality measures, and merit function**:
   `epsZeroActiveSet`, `epsBdPosActiveSet`, `epsBdBothActiveSet`, `feasViolation`,
   `negPartQuadForm`, `sqpHessianApprox`, `akkt2OptimalityMeasure`, `vomfPhi`, `vomfPsi`,
   `sqpMerit`, `sqpMeritGrad` (`hasGradientAt_sqpMerit`), second-order matrix comparison
   `sqpHessianApprox_quadratic_le_akkt2Matrix`, and printed-formula discrepancy
   `sqpMeritGrad_ne_printed_formula`.

## Main declarations

In `Papers.arxiv_2310_01971.SocpProblem`:
- `sqpSubproblemObj`, `sqpSubproblemFeasible`, `sqpCandEqMult`, `sqpCandSocMult`,
  `sqpSubproblem_slater_conic`, `sqpSubproblem_strictly_feasible`,
  `sqpSubproblem_printedSlater_not_feasible`, `sqpSubproblemFeasible_convex`,
  `sqpSubproblem_strictConvexOn`, `sqpSubproblem_unique_minimizer`.
- `epsZeroActiveSet`, `epsBdPosActiveSet`, `epsBdBothActiveSet`, `feasViolation`,
  `negPartQuadForm`, `sqpHessianApprox`, `akkt2OptimalityMeasure`, `vomfPhi`, `vomfPsi`,
  `sqpMerit`, `sqpMeritGrad`, `sqpMeritPrintedGrad`, `hasGradientAt_sqpMerit`,
  `sqpMeritGrad_ne_printed_formula`, `sqpHessianApprox_quadratic_le_akkt2Matrix`.

## Source correspondence

Anchored to `main.tex`: Section 5.2 (Eq. (5.2), lines
1317–1390).

## Formalization notes

1. On `main.tex:1388`, the printed gradient formula for $\tilde{F}(x; \rho, \mu, \omega)$ writes
   $\nabla f(x) - Dh(x)^T(\mu - 1/\rho) + Dg(x)^T \Pi_{\mathcal{K}}(\omega - (1/\rho)g(x))$,
   omitting $h(x)$ in $(\mu - (1/\rho)h(x))$ and reversing the sign before
   $Dg(x)^T \Pi_{\mathcal{K}}(\omega - (1/\rho)g(x))$. The exact gradient is formalized in
   `sqpMeritGrad` (`hasGradientAt_sqpMerit`), and `sqpMeritGrad_ne_printed_formula` exhibits a
   concrete counterexample to the printed expression.
2. In `main.tex:1337`, $(0, t^k + (1, 0, \dots, 0)^T)$ is claimed to be a strictly feasible
   point for Eq. (5.2) unconditionally. It satisfies the linearized conic constraint
   $Dg(x^k)\xi + \rho_k(\chi - t^k) \in \mathrm{int}(\mathcal{K})$ (`sqpSubproblem_slater_conic`),
   and lies in $\mathbb{R}^n \times \mathrm{int}(\mathcal{K})$ when $t^k \in \mathcal{K}$, yet
   `sqpSubproblem_printedSlater_not_feasible` shows it fails $\chi \in \mathcal{K}$ (and
   feasibility) when $t^k \notin \mathcal{K} - e_0$. Unconditional strict feasibility is repaired
   by $(0, t^k + (2\|t^k\| + 1) e_0)$ (`sqpSubproblem_strictly_feasible`).
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone
open scoped Topology BigOperators InnerProductSpace Gradient

namespace SocpProblem

/-! ### 1. Stabilized SQP Subproblem (Eq. (5.2)) -/

section Subproblem

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Objective function of the stabilized SQP subproblem (Eq. (5.2), `main.tex:1326`) at
`(x, μ, ω, M, ρ)` evaluated at `(ξ, χ)`. -/
noncomputable def sqpSubproblemObj (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (M : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : ℝ :=
  ⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x), ξ⟫_ℝ +
    (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) + (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i‖ ^ 2

@[simp, grind =] theorem sqpSubproblemObj_apply (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.sqpSubproblemObj x μ M ρ ξ χ =
      ⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x), ξ⟫_ℝ +
        (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) + (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i‖ ^ 2 := by
  rfl

/-- Feasible set of the stabilized SQP subproblem (Eq. (5.2), `main.tex:1327`) at
`(x, ω, ρ)`. -/
noncomputable def sqpSubproblemFeasible (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))) :=
  {q | (∀ i, q.2 i ∈ euclideanLorentz (d i)) ∧
    ∀ i, fderiv ℝ (P.socCon i) x q.1 + ρ • (q.2 i - (ω i - ρ⁻¹ • P.socCon i x)) ∈
      euclideanLorentz (d i)}

@[simp, grind =] theorem mem_sqpSubproblemFeasible_iff (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ρ : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))) :
    q ∈ P.sqpSubproblemFeasible x ω ρ ↔
      (∀ i, q.2 i ∈ euclideanLorentz (d i)) ∧
        ∀ i, fderiv ℝ (P.socCon i) x q.1 + ρ • (q.2 i - (ω i - ρ⁻¹ • P.socCon i x)) ∈
          euclideanLorentz (d i) := Iff.rfl

/-- Candidate equality multiplier `μ̄^{k+1} = μ^k - ρ_k⁻¹ (h(x^k) + Dh(x^k) ξ)` (`main.tex:1340`).
-/
noncomputable def sqpCandEqMult (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  μ - ρ⁻¹ • (P.eqCon x + fderiv ℝ P.eqCon x ξ)

@[simp, grind =] theorem sqpCandEqMult_apply (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    P.sqpCandEqMult x μ ρ ξ = μ - ρ⁻¹ • (P.eqCon x + fderiv ℝ P.eqCon x ξ) := by rfl

/-- Candidate second-order cone multiplier `ω̄^{k+1} = χ` (`main.tex:1340`). -/
def sqpCandSocMult (χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) := χ

@[simp, grind =] theorem sqpCandSocMult_apply
    (χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : sqpCandSocMult χ = χ := by rfl

private lemma single_zero_pos_mem_interior_euclideanLorentz {m : ℕ} {c : ℝ} (hc : 0 < c) :
    (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin (m + 1))) ∈
      interior (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [mem_interior_euclideanLorentz_iff]
  have htail : WithLp.toLp 2 (socTail (EuclideanSpace.single 0 c :
      EuclideanSpace ℝ (Fin (m + 1))).ofLp) = 0 := by ext j; simp [socTail_apply]
  rw [htail, norm_zero]; simpa using hc

private lemma add_single_zero_mem_interior {m : ℕ} (t : EuclideanSpace ℝ (Fin (m + 1)))
    {c : ℝ} (hc : ‖WithLp.toLp 2 (socTail t.ofLp)‖ < t.ofLp 0 + c) :
    t + EuclideanSpace.single 0 c ∈
      interior (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [mem_interior_euclideanLorentz_iff]
  have htail : WithLp.toLp 2 (socTail (t + EuclideanSpace.single 0 c).ofLp) =
      WithLp.toLp 2 (socTail t.ofLp) := by ext j; simp [socTail_apply]
  have h0 : (t + (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin (m + 1)))) 0 = t 0 + c := by
    simp
  rw [htail, h0]; exact hc

/-- Slater's constraint qualification (`main.tex:1337`): at `(0, t + e₀)`, the linearized conic
constraint image equals `ρ • e₀ ∈ int(K_i)` for every `ρ > 0`, and when `t_i ∈ K_i` the point
itself lies in `ℝ^n × int(K)` and is strictly feasible. -/
theorem sqpSubproblem_slater_conic (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    let χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
      fun i ↦ (ω i - ρ⁻¹ • P.socCon i x) + EuclideanSpace.single 0 (1 : ℝ)
    (∀ i, fderiv ℝ (P.socCon i) x 0 + ρ • (χ i - (ω i - ρ⁻¹ • P.socCon i x)) ∈
      interior (euclideanLorentz (d i) : Set _)) ∧
    ((∀ i, ω i - ρ⁻¹ • P.socCon i x ∈ euclideanLorentz (d i)) →
      (0, χ) ∈ P.sqpSubproblemFeasible x ω ρ ∧
        ∀ i, χ i ∈ interior (euclideanLorentz (d i) : Set _)) := by
  intro χ
  have hconic : ∀ i, fderiv ℝ (P.socCon i) x 0 + ρ • (χ i - (ω i - ρ⁻¹ • P.socCon i x)) ∈
      interior (euclideanLorentz (d i) : Set _) := fun i ↦ by
    rw [show fderiv ℝ (P.socCon i) x 0 + ρ • (χ i - (ω i - ρ⁻¹ • P.socCon i x)) =
      EuclideanSpace.single 0 ρ by ext j; simp [χ]]
    exact single_zero_pos_mem_interior_euclideanLorentz hρ
  refine ⟨hconic, fun ht ↦ ?_⟩
  have hχ : ∀ i, χ i ∈ interior (euclideanLorentz (d i) : Set _) := fun i ↦
    add_single_zero_mem_interior _ (by linarith [mem_euclideanLorentz_iff.mp (ht i)])
  exact ⟨⟨fun i ↦ interior_subset (hχ i), fun i ↦ interior_subset (hconic i)⟩, hχ⟩

/-- Unconditional strict feasibility of Eq. (5.2): for every `x`, `ω`, and `ρ > 0`,
shifting `t_i = ω_i - ρ⁻¹ g_i(x)` by `(2 ‖t_i‖ + 1) e₀` yields a point strictly in
`ℝ^n × int(K)` whose linearized conic constraint also lies strictly in `int(K)`. -/
theorem sqpSubproblem_strictly_feasible (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (ξ : EuclideanSpace ℝ (Fin n)) (χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))),
      (ξ, χ) ∈ P.sqpSubproblemFeasible x ω ρ ∧
        (∀ i, χ i ∈ interior (euclideanLorentz (d i) : Set _)) ∧
        ∀ i, fderiv ℝ (P.socCon i) x ξ + ρ • (χ i - (ω i - ρ⁻¹ • P.socCon i x)) ∈
          interior (euclideanLorentz (d i) : Set _) := by
  let χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
    fun i ↦
      (ω i - ρ⁻¹ • P.socCon i x) + EuclideanSpace.single 0 (2 * ‖ω i - ρ⁻¹ • P.socCon i x‖ + 1)
  have hχ : ∀ i, χ i ∈ interior (euclideanLorentz (d i) : Set _) := fun i ↦ by
    refine add_single_zero_mem_interior _ ?_
    set t := ω i - ρ⁻¹ • P.socCon i x
    have hle1 : ‖WithLp.toLp 2 (socTail t.ofLp)‖ ≤ ‖t‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_socTail_sq,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs, ← sq, sq_abs, dotProduct, socTail_apply]
      linarith [sq_nonneg (t.ofLp 0)]
    have hle2 : -t.ofLp 0 ≤ ‖t‖ := (neg_le_abs (t 0)).trans (PiLp.norm_apply_le t 0)
    linarith
  have hconic : ∀ i, fderiv ℝ (P.socCon i) x 0 + ρ • (χ i - (ω i - ρ⁻¹ • P.socCon i x)) ∈
      interior (euclideanLorentz (d i) : Set _) := fun i ↦ by
    rw [show fderiv ℝ (P.socCon i) x 0 + ρ • (χ i - (ω i - ρ⁻¹ • P.socCon i x)) =
      EuclideanSpace.single 0 (ρ * (2 * ‖ω i - ρ⁻¹ • P.socCon i x‖ + 1)) by ext j; simp [χ]]
    exact single_zero_pos_mem_interior_euclideanLorentz (by positivity)
  exact ⟨0, χ, ⟨fun i ↦ interior_subset (hχ i), fun i ↦ interior_subset (hconic i)⟩, hχ, hconic⟩

/-- Concrete counterexample showing that the printed Slater candidate `(0, t + e₀)` on
`main.tex:1337` can fail the cone constraint `χ ∈ K` (and hence subproblem feasibility) even at
a feasible global minimizer of a $C^2$ SOCP when `t = ω - ρ⁻¹ g(x) ∉ K - e₀`. -/
theorem sqpSubproblem_printedSlater_not_feasible :
    let P0 : SocpProblem 1 0 1 (fun _ ↦ 0) :=
      { obj := fun _ ↦ 0, eqCon := fun _ ↦ 0,
        socCon := fun _ _ ↦ EuclideanSpace.single 0 (2 : ℝ) }
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let ω0 : (i : Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let χ : (i : Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ (ω0 i - (1 : ℝ)⁻¹ • P0.socCon i x0) + EuclideanSpace.single 0 (1 : ℝ)
    P0.IsC2 ∧ P0.IsLocalMin x0 ∧ (∀ i, ω0 i ∈ euclideanLorentz 0) ∧
      (0, χ) ∉ P0.sqpSubproblemFeasible x0 ω0 1 := by
  intro P0 x0 ω0 χ
  have hC2 : P0.IsC2 := ⟨contDiff_const, contDiff_const, fun _ ↦ contDiff_const⟩
  have hfeas : P0.IsFeasible x0 := ⟨rfl, fun i ↦ by
    rw [mem_euclideanLorentz_zero_iff]; simp [P0]⟩
  have hmin : P0.IsLocalMin x0 := ⟨hfeas, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hω : ∀ i, ω0 i ∈ euclideanLorentz 0 := fun i ↦ (euclideanLorentz 0).zero_mem
  refine ⟨hC2, hmin, hω, fun hmem ↦ ?_⟩
  have h0 := (mem_euclideanLorentz_zero_iff.mp (hmem.1 0))
  simp [χ, P0, ω0] at h0

/-- Convexity of the feasible set `sqpSubproblemFeasible` for every `ρ : ℝ`. -/
theorem sqpSubproblemFeasible_convex (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ρ : ℝ) :
    Convex ℝ (P.sqpSubproblemFeasible x ω ρ) := by
  rintro ⟨ξ₁, χ₁⟩ h1 ⟨ξ₂, χ₂⟩ h2 a b ha hb hab
  rw [mem_sqpSubproblemFeasible_iff] at h1 h2 ⊢
  refine ⟨fun i ↦ (euclideanLorentz (d i)).convex (h1.1 i) (h2.1 i) ha hb hab, fun i ↦ ?_⟩
  have hid : fderiv ℝ (P.socCon i) x (a • ξ₁ + b • ξ₂) +
      ρ • ((a • χ₁ + b • χ₂) i - (ω i - ρ⁻¹ • P.socCon i x)) =
      a • (fderiv ℝ (P.socCon i) x ξ₁ + ρ • (χ₁ i - (ω i - ρ⁻¹ • P.socCon i x))) +
      b • (fderiv ℝ (P.socCon i) x ξ₂ + ρ • (χ₂ i - (ω i - ρ⁻¹ • P.socCon i x))) := by
    rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    conv_lhs => rw [show ω i - ρ⁻¹ • P.socCon i x = (a + b) • (ω i - ρ⁻¹ • P.socCon i x) by
      rw [hab, one_smul]]
    module
  change fderiv ℝ (P.socCon i) x (a • ξ₁ + b • ξ₂) +
      ρ • ((a • χ₁ + b • χ₂) i - (ω i - ρ⁻¹ • P.socCon i x)) ∈ euclideanLorentz (d i)
  rw [hid]; exact (euclideanLorentz (d i)).convex (h1.2 i) (h2.2 i) ha hb hab

private lemma quadForm_convex_combination_identity {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hMsym : M.IsSymm) (u v : Fin m → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v)) - ((a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v))) =
      a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
  have huv : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hMsym.apply i j]; ring
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, huv, Matrix.mulVec_sub, sub_dotProduct,
    dotProduct_sub, show b = 1 - a by linarith]; ring

private lemma norm_sq_convex_combination_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real, real_inner_comm v u,
    show b = 1 - a by linarith]; ring

/-- Strict convexity of `sqpSubproblemObj` when `M` is symmetric positive definite and `0 < ρ`. -/
theorem sqpSubproblem_strictConvexOn (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) {M : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : M.IsSymm) (hMpd : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → 0 < ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp))
    {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConvexOn ℝ (P.sqpSubproblemFeasible x ω ρ)
      (fun q ↦ P.sqpSubproblemObj x μ M ρ q.1 q.2) := by
  refine ⟨P.sqpSubproblemFeasible_convex x ω ρ, ?_⟩
  rintro ⟨ξ₁, χ₁⟩ _ ⟨ξ₂, χ₂⟩ _ hne a b ha hb hab
  have hid : a * P.sqpSubproblemObj x μ M ρ ξ₁ χ₁ + b * P.sqpSubproblemObj x μ M ρ ξ₂ χ₂ -
      P.sqpSubproblemObj x μ M ρ (a • ξ₁ + b • ξ₂) (a • χ₁ + b • χ₂) =
      (a * b / 2) * ((ξ₁ - ξ₂).ofLp ⬝ᵥ (M *ᵥ (ξ₁ - ξ₂).ofLp)) +
        (ρ * a * b / 2) * ∑ i : Fin r, ‖χ₁ i - χ₂ i‖ ^ 2 := by
    simp only [sqpSubproblemObj_apply, inner_add_right, inner_smul_right, Pi.add_apply,
      Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul]
    have hq := quadForm_convex_combination_identity hMsym ξ₁.ofLp ξ₂.ofLp hab
    have hs : ∑ i : Fin r, (a * ‖χ₁ i‖ ^ 2 + b * ‖χ₂ i‖ ^ 2 - ‖a • χ₁ i + b • χ₂ i‖ ^ 2) =
        a * b * ∑ i : Fin r, ‖χ₁ i - χ₂ i‖ ^ 2 := by
      simp_rw [norm_sq_convex_combination_identity _ _ hab, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    linear_combination (1 / 2 : ℝ) * hq + (ρ / 2 : ℝ) * hs
  have hpos : 0 < (a * b / 2) * ((ξ₁ - ξ₂).ofLp ⬝ᵥ (M *ᵥ (ξ₁ - ξ₂).ofLp)) +
      (ρ * a * b / 2) * ∑ i : Fin r, ‖χ₁ i - χ₂ i‖ ^ 2 := by
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp fun h ↦ hne (Prod.ext rfl h)
      have hsum_pos : 0 < ∑ i : Fin r, ‖χ₁ i - χ₂ i‖ ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
          sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi₀))⟩
      simp only [sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
        zero_add]; positivity
    · have hquad_pos := hMpd (ξ₁ - ξ₂) (sub_ne_zero.mpr hξ)
      have hsum_nn : 0 ≤ (ρ * a * b / 2) * ∑ i : Fin r, ‖χ₁ i - χ₂ i‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [show 0 < (a * b / 2) * ((ξ₁ - ξ₂).ofLp ⬝ᵥ (M *ᵥ (ξ₁ - ξ₂).ofLp)) by positivity]
  dsimp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]; linarith

/-- Uniqueness of the global minimizer of Eq. (5.2) when `M` is symmetric positive
definite and `0 < ρ` (`main.tex:1337`). -/
theorem sqpSubproblem_unique_minimizer (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    {M : Matrix (Fin n) (Fin n) ℝ} (hMsym : M.IsSymm)
    (hMpd : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → 0 < ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp))
    {ρ : ℝ} (hρ : 0 < ρ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin n) × ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))}
    (hq₁ : q₁ ∈ P.sqpSubproblemFeasible x ω ρ) (hq₂ : q₂ ∈ P.sqpSubproblemFeasible x ω ρ)
    (hmin₁ : ∀ q ∈ P.sqpSubproblemFeasible x ω ρ,
      P.sqpSubproblemObj x μ M ρ q₁.1 q₁.2 ≤ P.sqpSubproblemObj x μ M ρ q.1 q.2)
    (hmin₂ : ∀ q ∈ P.sqpSubproblemFeasible x ω ρ,
      P.sqpSubproblemObj x μ M ρ q₂.1 q₂.2 ≤ P.sqpSubproblemObj x μ M ρ q.1 q.2) :
    q₁ = q₂ := by
  by_contra hne
  have hsc := P.sqpSubproblem_strictConvexOn x μ ω hMsym hMpd hρ
  have hlt := hsc.2 hq₁ hq₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hle1 := hmin₁ _ (hsc.1 hq₁ hq₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hle2 := hmin₂ q₁ hq₁
  dsimp only [smul_eq_mul] at hlt; linarith

end Subproblem

/-! ### 2. $\epsilon$-Active Sets, Violation/Optimality Measures, and Merit Function -/

section MeasuresAndMerit

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Approximate zero-active index set `I_{0, ε}(x) = {i | ‖g_i(x)‖ ≤ ε}` (`main.tex:1350`). -/
def epsZeroActiveSet (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Set (Fin r) :=
  {i | ‖P.socCon i x‖ ≤ ε}

@[simp, grind =] theorem mem_epsZeroActiveSet_iff {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {i : Fin r} : i ∈ P.epsZeroActiveSet x ε ↔ ‖P.socCon i x‖ ≤ ε := Iff.rfl

/-- Approximate positive-boundary active index set
`I_{B, ε}(x) = {i | |[g_i(x)]₀ - ‖ḡ_i(x)‖| ≤ ε ∧ 0 < [g_i(x)]₀}` (`main.tex:1351`). -/
def epsBdPosActiveSet (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Set (Fin r) :=
  {i | |(P.socCon i x) 0 - ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖| ≤ ε ∧
    0 < (P.socCon i x) 0}

@[simp, grind =] theorem mem_epsBdPosActiveSet_iff {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {i : Fin r} :
    i ∈ P.epsBdPosActiveSet x ε ↔
      |(P.socCon i x) 0 - ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖| ≤ ε ∧
        0 < (P.socCon i x) 0 := Iff.rfl

/-- Joint primal–dual approximate positive-boundary index set
`I_{BB, ε}(x, ω) = {i ∈ I_{B, ε}(x) | |[ω_i]₀ - ‖ω̄_i‖| ≤ ε ∧ 0 < [ω_i]₀}` (`main.tex:1352`). -/
def epsBdBothActiveSet (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ε : ℝ) : Set (Fin r) :=
  {i ∈ P.epsBdPosActiveSet x ε |
    |(ω i) 0 - ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖| ≤ ε ∧ 0 < (ω i) 0}

@[simp, grind =] theorem mem_epsBdBothActiveSet_iff {x : EuclideanSpace ℝ (Fin n)}
    {ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))} {ε : ℝ} {i : Fin r} :
    i ∈ P.epsBdBothActiveSet x ω ε ↔
      i ∈ P.epsBdPosActiveSet x ε ∧
        |(ω i) 0 - ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖| ≤ ε ∧ 0 < (ω i) 0 := Iff.rfl

theorem epsBdBothActiveSet_subset_epsBdPosActiveSet (x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ε : ℝ) :
    P.epsBdBothActiveSet x ω ε ⊆ P.epsBdPosActiveSet x ε := fun _ hi ↦ hi.1

/-- Constraint violation measure `r_V(x) = ‖h(x)‖ + √(∑ i, ‖Π_{K_i}(-g_i(x))‖²)`
(`main.tex:1358`). -/
noncomputable def feasViolation (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖P.eqCon x‖ + Real.sqrt (∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2)

@[simp, grind =] theorem feasViolation_apply (x : EuclideanSpace ℝ (Fin n)) :
    P.feasViolation x = ‖P.eqCon x‖ +
      Real.sqrt (∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2) := by
  rfl

theorem feasViolation_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ P.feasViolation x :=
  add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem feasViolation_sq_le_four_mul_feasibilityMeasure (x : EuclideanSpace ℝ (Fin n)) :
    P.feasViolation x ^ 2 ≤ 4 * P.feasibilityMeasure x := by
  rw [feasViolation_apply, P.feasibilityMeasure_def]
  have hsum_nn : 0 ≤ ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := Real.sq_sqrt hsum_nn
  nlinarith [sq_nonneg (‖P.eqCon x‖ -
    Real.sqrt (∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2))]

theorem two_mul_feasibilityMeasure_le_feasViolation_sq (x : EuclideanSpace ℝ (Fin n)) :
    2 * P.feasibilityMeasure x ≤ P.feasViolation x ^ 2 := by
  rw [feasViolation_apply, P.feasibilityMeasure_def]
  have hsum_nn : 0 ≤ ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := Real.sq_sqrt hsum_nn
  have hprod : 0 ≤ ‖P.eqCon x‖ *
      Real.sqrt (∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2) :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

theorem feasViolation_eq_zero_iff_isFeasible (x : EuclideanSpace ℝ (Fin n)) :
    P.feasViolation x = 0 ↔ P.IsFeasible x := by
  rw [← P.feasibilityMeasure_eq_zero_iff_isFeasible]
  have h1 := P.feasViolation_sq_le_four_mul_feasibilityMeasure x
  have h2 := P.two_mul_feasibilityMeasure_le_feasViolation_sq x
  have hnn2 := P.feasibilityMeasure_nonneg x
  refine ⟨fun hv ↦ by rw [hv, sq, mul_zero] at h2; linarith, fun hq ↦ ?_⟩
  rw [hq, mul_zero] at h1; exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))

/-- Spectral negative-part excess `max { λ_max(-M), 0 } = sup ({0} ∪ {-dᵀ M d | ‖d‖ = 1})`. -/
noncomputable def negPartQuadForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup (insert (0 : ℝ)
    ((fun dVec : EuclideanSpace ℝ (Fin m) ↦ -(dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp))) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))

/-- Definitional unfolding of `SocpProblem.negPartQuadForm`. -/
theorem negPartQuadForm_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    negPartQuadForm M = sSup (insert (0 : ℝ)
      ((fun dVec : EuclideanSpace ℝ (Fin m) ↦ -(dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp))) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) := by rfl

private lemma abs_dotProduct_mulVec_le_entry_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    |v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ (∑ a : Fin m, ∑ b : Fin m, |M a b|) * ‖v‖ ^ 2 := by
  rw [dotProduct]
  have h1 : |∑ a : Fin m, v.ofLp a * (M *ᵥ v.ofLp) a| ≤
      ∑ a : Fin m, |v.ofLp a| * ∑ b : Fin m, |M a b| * |v.ofLp b| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul, Matrix.mulVec, dotProduct]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun (b : Fin m) _ ↦ (abs_mul (M a b) (v.ofLp b)).le)) (abs_nonneg _))
  have h2 : ∑ a : Fin m, |v.ofLp a| * ∑ b : Fin m, |M a b| * |v.ofLp b| ≤
      ∑ a : Fin m, ‖v‖ * ∑ b : Fin m, |M a b| * ‖v‖ := Finset.sum_le_sum fun a _ ↦ mul_le_mul
    (PiLp.norm_apply_le v a) (Finset.sum_le_sum fun (b : Fin m) _ ↦ mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le v b) (abs_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (norm_nonneg v)
  have h3 : (∑ a : Fin m, ‖v‖ * ∑ b : Fin m, |M a b| * ‖v‖) =
      (∑ a : Fin m, ∑ b : Fin m, |M a b|) * ‖v‖ ^ 2 := by
    simp_rw [mul_comm ‖v‖, ← Finset.sum_mul, mul_assoc, sq]
  exact h1.trans (h2.trans_eq h3)

/-- Boundedness above of the Rayleigh-quotient set defining `negPartQuadForm`. -/
lemma bddAbove_negPartQuadForm_set {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    BddAbove (insert (0 : ℝ)
      ((fun dVec : EuclideanSpace ℝ (Fin m) ↦ -(dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp))) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
  refine ⟨max 0 (∑ a : Fin m, ∑ b : Fin m, |M a b|), ?_⟩
  rintro y (rfl | ⟨dVec, hd, rfl⟩)
  · exact le_max_left _ _
  · have hn : ‖dVec‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd
    have hb := abs_dotProduct_mulVec_le_entry_sum M dVec
    rw [hn, one_pow, mul_one] at hb
    exact ((neg_le_abs _).trans hb).trans (le_max_right _ _)

theorem negPartQuadForm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ negPartQuadForm M :=
  le_csSup (bddAbove_negPartQuadForm_set M) (Set.mem_insert 0 _)

theorem neg_negPartQuadForm_mul_norm_sq_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (dVec : EuclideanSpace ℝ (Fin m)) :
    -(negPartQuadForm M * ‖dVec‖ ^ 2) ≤ dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp) := by
  by_cases hd : dVec = 0
  · subst hd; simp
  · have hnorm_pos : 0 < ‖dVec‖ := norm_pos_iff.mpr hd
    let u : EuclideanSpace ℝ (Fin m) := ‖dVec‖⁻¹ • dVec
    have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    have hsup : -(u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) ≤ negPartQuadForm M :=
      le_csSup (bddAbove_negPartQuadForm_set M) (Set.mem_insert_of_mem _ ⟨u, hu_sphere, rfl⟩)
    have hquad : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) =
        (‖dVec‖⁻¹) ^ 2 * (dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp)) := by
      simp only [u, WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]; ring
    rw [hquad] at hsup
    have hmul := mul_le_mul_of_nonneg_left hsup (sq_nonneg ‖dVec‖)
    have hcancel : ‖dVec‖ ^ 2 * -((‖dVec‖⁻¹) ^ 2 * (dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp))) =
        -(dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp)) := by field_simp [hnorm_pos.ne']
    linarith

theorem dotProduct_add_negPartQuadForm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (dVec : EuclideanSpace ℝ (Fin m)) :
    0 ≤ dVec.ofLp ⬝ᵥ ((M + negPartQuadForm M • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ dVec.ofLp) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, show dVec.ofLp ⬝ᵥ dVec.ofLp = ‖dVec‖ ^ 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]]
  linarith [neg_negPartQuadForm_mul_norm_sq_le M dVec]

/-- Augmented SQP second-order matrix `P(x, μ, ω, ρ, ε)` (`main.tex:1366-1375`). -/
noncomputable def sqpHessianApprox (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact P.lagrangianHessian x μ ω -
    ∑ i : Fin r, (if i ∈ P.epsBdBothActiveSet x ω ε then (ω i 0 / P.socCon i x 0) •
      ((jacobianMatrix (P.socCon i) x)ᵀ * Matrix.lorentzSignature (d i) *
        jacobianMatrix (P.socCon i) x) else 0) +
    ∑ j : Fin p, (1 / ρ) •
      Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j) ((jacobianMatrix P.eqCon x).row j) +
    ∑ i : Fin r, (if i ∈ P.epsZeroActiveSet x ε then
      (1 / ρ) • ((jacobianMatrix (P.socCon i) x)ᵀ * jacobianMatrix (P.socCon i) x) else 0) +
    ∑ i : Fin r, (if i ∈ P.epsBdPosActiveSet x ε then (1 / ρ) • Matrix.vecMulVec
      ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
        (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp))
      ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
        (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) else 0)

/-- Definitional unfolding of `SocpProblem.sqpHessianApprox` with explicit decidability. -/
theorem sqpHessianApprox_eq (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) [DecidablePred (· ∈ P.epsBdBothActiveSet x ω ε)]
    [DecidablePred (· ∈ P.epsZeroActiveSet x ε)]
    [DecidablePred (· ∈ P.epsBdPosActiveSet x ε)] :
    P.sqpHessianApprox x μ ω ρ ε = P.lagrangianHessian x μ ω -
      ∑ i : Fin r, (if i ∈ P.epsBdBothActiveSet x ω ε then (ω i 0 / P.socCon i x 0) •
        ((jacobianMatrix (P.socCon i) x)ᵀ * Matrix.lorentzSignature (d i) *
          jacobianMatrix (P.socCon i) x) else 0) +
      ∑ j : Fin p, (1 / ρ) •
        Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j) ((jacobianMatrix P.eqCon x).row j) +
      ∑ i : Fin r, (if i ∈ P.epsZeroActiveSet x ε then
        (1 / ρ) • ((jacobianMatrix (P.socCon i) x)ᵀ * jacobianMatrix (P.socCon i) x) else 0) +
      ∑ i : Fin r, (if i ∈ P.epsBdPosActiveSet x ε then (1 / ρ) • Matrix.vecMulVec
        ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp))
        ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) else 0) := by
  dsimp only [sqpHessianApprox]; congr 1
  · congr 1
    · congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ P.epsBdBothActiveSet x ω ε <;> simp [hi]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ P.epsZeroActiveSet x ε <;> simp [hi]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ P.epsBdPosActiveSet x ε <;> simp [hi]

private lemma dotProduct_vecMulVec_self {m : ℕ} (v w : Fin m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, sq]

private lemma dotProduct_transpose_mulVec_eq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma abs_lorentz_quadForm_le_norm_sq {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    |u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)| ≤ ‖u‖ ^ 2 := by
  rw [dotProduct_eq_head_add_socTail, lorentzSignature_mulVec_zero,
    socTail_lorentzSignature_mulVec, dotProduct_neg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, ← sq, sq_abs, dotProduct, socTail_apply]
  have ha : 0 ≤ u.ofLp 0 ^ 2 := sq_nonneg _
  have hb : 0 ≤ ∑ j : Fin m, (u.ofLp j.succ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- Second-order matrix domination (`main.tex:1378`): when `I_{0, ε}(x) = I_0(x^*)` and
`I_{B, ε}(x) = I_B(x^*)` with `ω ∈ K`, the quadratic form of `P(x, μ, ω, ρ, ε) + δ I` is bounded
above by `akkt2Matrix` with `η_j = θ_i = γ_i = 1 / ρ` and shifted diagonal regularization
`δ' = δ + ∑_{i ∈ I_B(x^*) \ I_{BB, ε}(x, ω)} ([ω_i]₀ / [g_i(x)]₀) ‖Dg_i(x)‖²`. -/
theorem sqpHessianApprox_quadratic_le_akkt2Matrix
    (xStar x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ρ ε δ : ℝ)
    (heq0 : P.epsZeroActiveSet x ε = P.zeroActiveSet xStar)
    (heqB : P.epsBdPosActiveSet x ε = P.bdPosActiveSet xStar)
    (hω : ∀ i, ω i ∈ euclideanLorentz (d i)) (dVec : EuclideanSpace ℝ (Fin n)) :
    let δ' : ℝ := by
      classical
      exact δ + ∑ i : Fin r,
        if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
          (ω i 0 / P.socCon i x 0) * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0
    dVec.ofLp ⬝ᵥ ((P.sqpHessianApprox x μ ω ρ ε + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        dVec.ofLp) ≤
      dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar x μ ω (fun _ ↦ 1 / ρ) (fun _ ↦ 1 / ρ) (fun _ ↦ 1 / ρ) δ' *ᵥ
        dVec.ofLp) := by
  classical
  intro δ'
  rw [P.sqpHessianApprox_eq x μ ω ρ ε, P.dotProduct_akkt2Matrix_mulVec]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have heq_eq : ∑ j : Fin p, (1 / ρ) * (dVec.ofLp ⬝ᵥ
      (Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j)
        ((jacobianMatrix P.eqCon x).row j) *ᵥ dVec.ofLp)) =
      ∑ j : Fin p, (1 / ρ) * ((fderiv ℝ P.eqCon x dVec).ofLp j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct_vecMulVec_self]; congr 2
      change (jacobianMatrix P.eqCon x *ᵥ dVec.ofLp) j = (fderiv ℝ P.eqCon x dVec).ofLp j
      rw [jacobianMatrix_mulVec]
  have hzero_eq : ∑ i : Fin r, (dVec.ofLp ⬝ᵥ ((if i ∈ P.epsZeroActiveSet x ε then
      (1 / ρ) • ((jacobianMatrix (P.socCon i) x)ᵀ * jacobianMatrix (P.socCon i) x) else 0) *ᵥ
        dVec.ofLp)) = ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then 1 / ρ else 0) *
        ‖fderiv ℝ (P.socCon i) x dVec‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heq0]; by_cases hi0 : i ∈ P.zeroActiveSet xStar
    · simp only [hi0, ↓reduceIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_eq, jacobianMatrix_mulVec,
        PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
    · simp [hi0]
  have hbd_rank1 : ∑ i : Fin r, dVec.ofLp ⬝ᵥ ((if i ∈ P.epsBdPosActiveSet x ε then
        (1 / ρ) • Matrix.vecMulVec ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp))
          ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) else 0) *ᵥ
        dVec.ofLp) = ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then 1 / ρ else 0) *
        (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heqB]; by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · simp only [hiB, ↓reduceIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1; rw [dotProduct_vecMulVec_self]; congr 1
      rw [dotProduct_comm, dotProduct_transpose_mulVec_eq, jacobianMatrix_mulVec,
        ← Matrix.lorentzSignature_transpose (d i), dotProduct_transpose_mulVec_eq,
        Matrix.lorentzSignature_transpose, dotProduct_comm]
    · simp [hiB]
  have hdelta_eq : δ * (dVec.ofLp ⬝ᵥ dVec.ofLp) = δ * ‖dVec‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rw [heq_eq, hzero_eq, hbd_rank1, hdelta_eq, P.sigmaTermAt_eq, Matrix.neg_mulVec,
    Matrix.sum_mulVec, dotProduct_neg, dotProduct_sum]
  have hsig_le : -∑ i : Fin r, dVec.ofLp ⬝ᵥ ((if i ∈ P.epsBdBothActiveSet x ω ε then
        (ω i 0 / P.socCon i x 0) • ((jacobianMatrix (P.socCon i) x)ᵀ *
          Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) x) else 0) *ᵥ dVec.ofLp) ≤
      -∑ i : Fin r, dVec.ofLp ⬝ᵥ ((if i ∈ P.bdPosActiveSet xStar then
        (ω i 0 / P.socCon i x 0) • ((jacobianMatrix (P.socCon i) x)ᵀ *
          Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) x) else 0) *ᵥ dVec.ofLp) +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
        (ω i 0 / P.socCon i x 0) * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0) * ‖dVec‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · have hiB' : i ∈ P.epsBdPosActiveSet x ε := by rwa [heqB]
      by_cases hiBB : i ∈ P.epsBdBothActiveSet x ω ε
      · simp [hiB, hiBB]
      · simp only [hiB, hiBB, not_false_eq_true, and_self, ↓reduceIte, Matrix.zero_mulVec,
          dotProduct_zero, neg_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hg0 : 0 < P.socCon i x 0 := hiB'.2
        have hω0 : 0 ≤ ω i 0 := (norm_nonneg _).trans (mem_euclideanLorentz_iff.mp (hω i))
        have hlor_term : dVec.ofLp ⬝ᵥ (((jacobianMatrix (P.socCon i) x)ᵀ *
            Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) x) *ᵥ dVec.ofLp) =
            (fderiv ℝ (P.socCon i) x dVec).ofLp ⬝ᵥ
              (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_eq,
            jacobianMatrix_mulVec, dotProduct_comm (Matrix.lorentzSignature (d i) *ᵥ _) _]
        rw [hlor_term]
        have hlip : ‖fderiv ℝ (P.socCon i) x dVec‖ ^ 2 ≤
            ‖fderiv ℝ (P.socCon i) x‖ ^ 2 * ‖dVec‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ (P.socCon i) x).le_opNorm dVec) 2
        have hpos_le := ((le_abs_self _).trans (abs_lorentz_quadForm_le_norm_sq
          (fderiv ℝ (P.socCon i) x dVec))).trans hlip
        have hmul := mul_le_mul_of_nonneg_left hpos_le (div_nonneg hω0 hg0.le)
        rw [← mul_assoc] at hmul; linarith
    · have hiB' : i ∉ P.epsBdPosActiveSet x ε := by rwa [heqB]
      simp [hiB, show i ∉ P.epsBdBothActiveSet x ω ε from fun h ↦ hiB' h.1]
  have hδ'_expand : δ' * ‖dVec‖ ^ 2 = δ * ‖dVec‖ ^ 2 +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
        (ω i 0 / P.socCon i x 0) * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0) * ‖dVec‖ ^ 2 := by
    dsimp only [δ']; rw [add_mul, Finset.sum_mul]
  rw [hδ'_expand]; linarith

/-- Second-order optimality measure `r_O(x, μ, ω, ρ, ε)` (`main.tex:1359`). -/
noncomputable def akkt2OptimalityMeasure (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) : ℝ :=
  ‖P.lagrangianGrad x μ ω‖ +
    ∑ i : Fin r, ‖WithLp.toLp 2 (socJordanMul (P.socCon i x).ofLp (ω i).ofLp)‖ +
    negPartQuadForm (P.sqpHessianApprox x μ ω ρ ε)

@[simp, grind =] theorem akkt2OptimalityMeasure_apply (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) :
    P.akkt2OptimalityMeasure x μ ω ρ ε = ‖P.lagrangianGrad x μ ω‖ +
      ∑ i : Fin r, ‖WithLp.toLp 2 (socJordanMul (P.socCon i x).ofLp (ω i).ofLp)‖ +
      negPartQuadForm (P.sqpHessianApprox x μ ω ρ ε) := by rfl

theorem akkt2OptimalityMeasure_nonneg (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) : 0 ≤ P.akkt2OptimalityMeasure x μ ω ρ ε := by
  rw [akkt2OptimalityMeasure_apply]
  exact add_nonneg (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (negPartQuadForm_nonneg _)

/-- VOMF primal-priority merit combination `Φ(x, μ, ω, ρ, ε) = r_V(x) + κ r_O(...)`
(`main.tex:1379`). -/
noncomputable def vomfPhi (κ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) : ℝ :=
  P.feasViolation x + κ * P.akkt2OptimalityMeasure x μ ω ρ ε

@[simp, grind =] theorem vomfPhi_apply (κ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) :
    P.vomfPhi κ x μ ω ρ ε = P.feasViolation x + κ * P.akkt2OptimalityMeasure x μ ω ρ ε := by
  rfl

/-- VOMF dual-priority merit combination `Ψ(x, μ, ω, ρ, ε) = κ r_V(x) + r_O(...)`
(`main.tex:1379`). -/
noncomputable def vomfPsi (κ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) : ℝ :=
  κ * P.feasViolation x + P.akkt2OptimalityMeasure x μ ω ρ ε

@[simp, grind =] theorem vomfPsi_apply (κ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) :
    P.vomfPsi κ x μ ω ρ ε = κ * P.feasViolation x + P.akkt2OptimalityMeasure x μ ω ρ ε := by
  rfl

/-- Stabilized SQP merit function `F̃(x; ρ, μ, ω)` (`main.tex:1382`). -/
noncomputable def sqpMerit (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x + (1 / (2 * ρ)) * ‖ρ • μ - P.eqCon x‖ ^ 2 +
    (1 / (2 * ρ)) * ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x)‖ ^ 2

@[simp, grind =] theorem sqpMerit_apply (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    P.sqpMerit ρ μ ω x = P.obj x + (1 / (2 * ρ)) * ‖ρ • μ - P.eqCon x‖ ^ 2 +
      (1 / (2 * ρ)) *
        ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x)‖ ^ 2 := by rfl

/-- Exact gradient `∇_x F̃(x; ρ, μ, ω)` of the stabilized SQP merit function for `0 < ρ`:
`∇f(x) - Dh(x)ᵀ (μ - ρ⁻¹ h(x)) - ∑ i Dg_i(x)ᵀ Π_{K_i}(ω_i - ρ⁻¹ g_i(x))`. -/
noncomputable def sqpMeritGrad (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x) -
    ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
      ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x))

@[simp, grind =] theorem sqpMeritGrad_apply (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    P.sqpMeritGrad ρ μ ω x = gradient P.obj x -
      (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x) -
      ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
        ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x)) := by rfl

/-- The printed gradient expression on `main.tex:1388`, which omits `h(x)` in `(μ - ρ⁻¹)` and
has `+` instead of `-` before `Dg(x)ᵀ Π_K(ω - ρ⁻¹ g(x))`. -/
noncomputable def sqpMeritPrintedGrad (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient P.obj x -
    (fderiv ℝ P.eqCon x).adjoint (μ - WithLp.toLp 2 (fun _ : Fin p ↦ ρ⁻¹)) +
    ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
      ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x))

@[simp, grind =] theorem sqpMeritPrintedGrad_apply (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    P.sqpMeritPrintedGrad ρ μ ω x = gradient P.obj x -
      (fderiv ℝ P.eqCon x).adjoint (μ - WithLp.toLp 2 (fun _ : Fin p ↦ ρ⁻¹)) +
      ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
        ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x)) := by rfl

/-- Positive homogeneity of metric projection onto a `ProperCone`. -/
lemma properCone_proj_smul_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c) (u : E) :
    K.proj (c • u) = c • K.proj u := by
  symm; rw [ProperCone.eq_proj_iff]
  refine ⟨K.smul_mem (K.proj_mem u) hc.le, ?_,
    by simpa [smul_sub] using K.polar.smul_mem (K.sub_proj_mem_polar u) hc.le⟩
  calc ⟪c • u - c • K.proj u, c • K.proj u⟫_ℝ
      = c * (c * ⟪u - K.proj u, K.proj u⟫_ℝ) := by
        rw [← smul_sub, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    _ = 0 := by rw [K.inner_sub_proj_self u, mul_zero, mul_zero]

/-- Exact Fréchet gradient of `sqpMerit` for `0 < ρ` (`main.tex:1382`). -/
theorem hasGradientAt_sqpMerit (hP : P.IsC2) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (P.sqpMerit ρ μ ω) (P.sqpMeritGrad ρ μ ω x) x := by
  have heq : P.sqpMerit ρ μ ω = fun z ↦
      P.obj z + (1 / (2 * ρ)) * ‖ρ • μ - P.eqCon z‖ ^ 2 +
        ∑ i : Fin r, (1 / (2 * ρ)) *
          ‖(euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i z)‖ ^ 2 := by
    ext z; simp [Finset.mul_sum]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hEq : HasFDerivAt (fun z ↦ (1 / (2 * ρ)) * ‖ρ • μ - P.eqCon z‖ ^ 2)
      (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x)))) x := by
    have hsub := (hP.differentiable_eqCon x).hasFDerivAt.const_sub (ρ • μ)
    have hns := (hsub.inner ℝ hsub).const_mul (1 / (2 * ρ))
    rw [show (fun z ↦ (1 / (2 * ρ)) * ‖ρ • μ - P.eqCon z‖ ^ 2) =
      fun z ↦ (1 / (2 * ρ)) * ⟪ρ • μ - P.eqCon z, ρ • μ - P.eqCon z⟫_ℝ by
      ext z; rw [real_inner_self_eq_norm_sq]]
    refine hns.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    rw [inner_neg_left, inner_neg_right, ContinuousLinearMap.adjoint_inner_left]
    have hscale : (1 / (2 * ρ)) * (2 * ⟪ρ • μ - P.eqCon x, fderiv ℝ P.eqCon x v⟫_ℝ) =
        ⟪μ - ρ⁻¹ • P.eqCon x, fderiv ℝ P.eqCon x v⟫_ℝ := by
      rw [show μ - ρ⁻¹ • P.eqCon x = ρ⁻¹ • (ρ • μ - P.eqCon x) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul], real_inner_smul_left]
      field_simp [hρ.ne']
    simp only [real_inner_comm (ρ • μ - P.eqCon x)]
    linarith [show (1 / (2 * ρ)) * (-⟪fderiv ℝ P.eqCon x v, ρ • μ - P.eqCon x⟫_ℝ +
        -⟪fderiv ℝ P.eqCon x v, ρ • μ - P.eqCon x⟫_ℝ) =
        -((1 / (2 * ρ)) * (2 * ⟪fderiv ℝ P.eqCon x v, ρ • μ - P.eqCon x⟫_ℝ)) by ring]
  have hSoc : ∀ i : Fin r, HasFDerivAt
      (fun z ↦ (1 / (2 * ρ)) * ‖(euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i z)‖ ^ 2)
      (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x))))) x := fun i ↦ by
    have hproj := (VariationalAnalysis.hasGradientAt_halfNormProjSq_neg
      (isSelfDual_euclideanLorentz (d i)) (P.socCon i x - ρ • ω i)).hasFDerivAt
    have hcomp := (hproj.comp x ((hP.differentiable_socCon i x).hasFDerivAt.sub_const
      (ρ • ω i))).const_mul ρ⁻¹
    rw [show (fun z ↦ (1 / (2 * ρ)) *
        ‖(euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i z)‖ ^ 2) =
      fun z ↦ ρ⁻¹ * ((1 / 2 : ℝ) *
        ‖(euclideanLorentz (d i)).proj (-(P.socCon i z - ρ • ω i))‖ ^ 2) by
      ext z; rw [neg_sub]; ring]
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    change ρ⁻¹ * ⟪-((euclideanLorentz (d i)).proj (-(P.socCon i x - ρ • ω i))),
        fderiv ℝ (P.socCon i) x v⟫_ℝ =
      -(⟪(fderiv ℝ (P.socCon i) x).adjoint
        ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x)), v⟫_ℝ)
    rw [neg_sub, inner_neg_left, mul_neg, ContinuousLinearMap.adjoint_inner_left]
    congr 1
    rw [← real_inner_smul_left,
      ← properCone_proj_smul_of_pos (euclideanLorentz (d i)) (inv_pos.mpr hρ),
      smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  refine (((hP.differentiable_obj x).hasGradientAt.hasFDerivAt.add hEq).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hSoc i)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sqpMeritGrad_apply, add_apply, sum_apply, neg_apply, map_add, map_neg, map_sum,
    Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Concrete counterexample demonstrating that the printed formula `sqpMeritPrintedGrad` on
`main.tex:1388` differs from the exact gradient `sqpMeritGrad` (`1 ≠ -1` at `x = 1`, `ρ = 1`,
`μ = 0`, `ω = 0`, `f(x) = 0`, `g₀(x) = -x`). -/
theorem sqpMeritGrad_ne_printed_formula :
    let P0 : SocpProblem 1 0 1 (fun _ ↦ 0) :=
      { obj := fun _ ↦ 0, eqCon := fun _ ↦ 0, socCon := fun _ x ↦ -x }
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let ω0 : (i : Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    P0.sqpMeritGrad 1 0 ω0 x0 ≠ P0.sqpMeritPrintedGrad 1 0 ω0 x0 := by
  intro P0 x0 ω0 heq
  have hproj : (euclideanLorentz 0).proj (ω0 0 - (1 : ℝ)⁻¹ • P0.socCon 0 x0) = x0 := by
    rw [show ω0 0 - (1 : ℝ)⁻¹ • P0.socCon 0 x0 = x0 by ext j; simp [P0, ω0, x0],
      (euclideanLorentz 0).proj_eq_self_iff.mpr (by rw [mem_euclideanLorentz_zero_iff]; simp [x0])]
  have hfderiv : fderiv ℝ (P0.socCon 0) x0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.neg.fderiv
  have hval := congrArg (fun v ↦ ⟪v, x0⟫_ℝ) heq
  rw [sqpMeritGrad_apply, sqpMeritPrintedGrad_apply, inner_sub_left, inner_sub_left, inner_add_left,
    inner_sub_left] at hval
  have hA : ∀ y : EuclideanSpace ℝ (Fin 0),
      ⟪(fderiv ℝ P0.eqCon x0).adjoint y, x0⟫_ℝ = 0 := fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, Subsingleton.elim (fderiv ℝ P0.eqCon x0 x0) 0,
      inner_zero_right]
  have hB : ⟪(fderiv ℝ (P0.socCon 0) x0).adjoint x0, x0⟫_ℝ = -1 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hfderiv, neg_apply, ContinuousLinearMap.id_apply,
      inner_neg_right, real_inner_self_eq_norm_sq]; simp [x0]
  rw [hA, hA, Fin.sum_univ_one, hproj, hB] at hval; linarith

end MeasuresAndMerit

end SocpProblem

end Papers.arxiv_2310_01971
