module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.MultisecantBounds

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Cubic Subproblem Optimality, Gradient Bounds, and Global Lower Bounds

Formalization under standard Lean axioms of `missingproofs.tex`
(lines 83–290) for Damien Scieur, *Adaptive Quasi-Newton and Anderson Acceleration Framework with
Explicit Global (Accelerated) Convergence Rates* (`arXiv:2305.19179v1`):

* `\label{eq:def_tildeH}`: lifted ambient-space Hessian `tildeHΓ` and projector identities.
* `\eqref{eq:app_cubic_subproblem}`, `\eqref{eq:first_order_condition}`,
  `\eqref{eq:second_order_condition}`: `cubicSubspaceModel_first_order`,
  `cubicSubspaceModel_second_order`, and `type1Model_*` specializations.
* `\label{prop:ineq_grad_qn_optimal}`, `\label{prop:ineq_grad_qn_optimal_no_b}`,
  `\label{cor:bound_depend_gamma}`: `tildeH_first_order_eq`, `norm_grad_add_sub_grad_next_eq`,
  `norm_grad_add_sub_grad_next_le`, `ineq_grad_qn_optimal_no_b`, `cor_bound_depend_gamma_*`.
* `\label{prop:global_lower_bound_xplus}`: `global_lower_bound_xplus`.

## Source notes

* `missingproofs.tex:116` omits `D\alpha` after `M\|D\alpha\|/2`; `tildeH_first_order_eq`
  restores `D.toEuclideanLin α`.
* `missingproofs.tex:137,141,145,155,168,204` writes `D_\dagger \tilde\Gamma D_\dagger^T` (and
  `D_\dagger (\Gamma - \tilde\Gamma) D_\dagger` in line 145) instead of
  `D_\dagger^T \tilde\Gamma D_\dagger`; this module uses `(pseudoInvLeft D)ᵀ * _ * pseudoInvLeft D`.
* `missingproofs.tex:206` writes `\tilde\Gamma = D(M\|D\alpha\|)D^T` for
  `\eqref{eq:lower_bound_gradient_plus}`; `cor_bound_depend_gamma_grad_next` proves it directly
  from `cor_bound_depend_gamma_zero` via the triangle inequality using `0 ≤ M`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section LiftedHessian

variable {d N : ℕ}

/-- Lifted ambient Hessian `\tilde H_\Gamma = D_\dagger^T H D_\dagger` (`\label{eq:def_tildeH}`). -/
def tildeHΓ (D : Matrix (Fin d) (Fin N) ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (pseudoInvLeft D)ᵀ * H * pseudoInvLeft D

/-- Definitional unfolding of `tildeHΓ`. -/
theorem tildeHΓ_def (D : Matrix (Fin d) (Fin N) ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :
    tildeHΓ D H = (pseudoInvLeft D)ᵀ * H * pseudoInvLeft D := rfl

/-- On `h0Matrix D G`, `tildeHΓ` agrees with `tildeH0Matrix D G`. -/
theorem tildeHΓ_h0Matrix (D G : Matrix (Fin d) (Fin N) ℝ) :
    tildeHΓ D (h0Matrix D G) = tildeH0Matrix D G := rfl

/-- Symmetry of `tildeHΓ D H` whenever `H` is symmetric. -/
theorem isSymm_tildeHΓ (D : Matrix (Fin d) (Fin N) ℝ) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsSymm) : (tildeHΓ D H).IsSymm := by
  rw [Matrix.IsSymm, tildeHΓ_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Recovery identity `Dᵀ * tildeHΓ D H * D = H` when `Dᵀ * D` is invertible. -/
theorem transpose_dirMatrix_mul_tildeHΓ_mul_dirMatrix {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) (H : Matrix (Fin N) (Fin N) ℝ) :
    Dᵀ * tildeHΓ D H * D = H := by
  have hleft : Dᵀ * (pseudoInvLeft D)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, pseudoInvLeft_mul_self hD, Matrix.transpose_one]
  rw [tildeHΓ_def, ← Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc Dᵀ, hleft, Matrix.one_mul,
    Matrix.mul_assoc, pseudoInvLeft_mul_self hD, Matrix.mul_one]

/-- Right multiplication `tildeHΓ D H * D = (pseudoInvLeft D)ᵀ * H` when `Dᵀ * D` is invertible. -/
theorem tildeHΓ_mul_dirMatrix {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (H : Matrix (Fin N) (Fin N) ℝ) : tildeHΓ D H * D = (pseudoInvLeft D)ᵀ * H := by
  rw [tildeHΓ_def, Matrix.mul_assoc, pseudoInvLeft_mul_self hD, Matrix.mul_one]

/-- Quadratic-form pullback `⟪D α, (tildeHΓ D H) (D α)⟫ = ⟪α, H α⟫` when `Dᵀ * D` is unit. -/
theorem inner_tildeHΓ_self {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (H : Matrix (Fin N) (Fin N) ℝ) (α : EuclideanSpace ℝ (Fin N)) :
    ⟪D.toEuclideanLin α, (tildeHΓ D H).toEuclideanLin (D.toEuclideanLin α)⟫_ℝ =
      ⟪α, H.toEuclideanLin α⟫_ℝ := by
  rw [inner_toEuclideanLin_left, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    transpose_dirMatrix_mul_tildeHΓ_mul_dirMatrix hD]

/-- Absorption of `gramProj D` on the right of `pseudoInvLeft D`. -/
theorem pseudoInvLeft_mul_gramProj {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    pseudoInvLeft D * gramProj D = pseudoInvLeft D := by
  rw [pseudoInvLeft_def, Matrix.mul_assoc, transpose_mul_gramProj hD]

/-- Absorption of `gramProj D` on the left of `(pseudoInvLeft D)ᵀ`. -/
theorem gramProj_mul_transpose_pseudoInvLeft {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) : gramProj D * (pseudoInvLeft D)ᵀ = (pseudoInvLeft D)ᵀ := by
  rw [← (isSymm_gramProj D).eq, ← Matrix.transpose_mul, pseudoInvLeft_mul_gramProj hD]

/-- Left projector invariance `gramProj D * tildeHΓ D H = tildeHΓ D H`. -/
theorem gramProj_mul_tildeHΓ {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (H : Matrix (Fin N) (Fin N) ℝ) : gramProj D * tildeHΓ D H = tildeHΓ D H := by
  rw [tildeHΓ_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gramProj_mul_transpose_pseudoInvLeft hD]

/-- Right projector invariance `tildeHΓ D H * gramProj D = tildeHΓ D H`. -/
theorem tildeHΓ_mul_gramProj {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (H : Matrix (Fin N) (Fin N) ℝ) : tildeHΓ D H * gramProj D = tildeHΓ D H := by
  rw [tildeHΓ_def, Matrix.mul_assoc, pseudoInvLeft_mul_gramProj hD]

/-- Nonzero operator norm of `D` when `0 < N` and `Dᵀ * D` is invertible. -/
theorem l2_opNorm_ne_zero_of_isUnit_transpose_mul_self {D : Matrix (Fin d) (Fin N) ℝ}
    (hN : 0 < N) (hD : IsUnit (Dᵀ * D)) : ‖D‖ ≠ 0 := by
  intro h0; rw [norm_eq_zero.mp h0, Matrix.transpose_zero, Matrix.zero_mul] at hD
  simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A ⟨0, hN⟩ ⟨0, hN⟩) (isUnit_zero_iff.mp hD)

private lemma l2_opNorm_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(A * B).toEuclideanLin v‖ ≤ (‖A‖ * ‖B‖) * ‖v‖
  rw [← toEuclideanLin_mul_apply, mul_assoc]
  exact (norm_toEuclideanLin_le A _).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B v) (norm_nonneg A))

end LiftedHessian

section SubproblemOptimality

variable {d N : ℕ}

private lemma inner_symm_quad_expansion {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm)
    (α δ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    ⟪α + t • δ, H.toEuclideanLin (α + t • δ)⟫_ℝ =
      ⟪α, H.toEuclideanLin α⟫_ℝ + (2 * ⟪H.toEuclideanLin α, δ⟫_ℝ) * t +
        ⟪δ, H.toEuclideanLin δ⟫_ℝ * t ^ 2 := by
  have had : ⟪α, H.toEuclideanLin δ⟫_ℝ = ⟪H.toEuclideanLin α, δ⟫_ℝ :=
    (isSymmetric_toEuclideanLin_of_isSymm hH α δ).symm
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, had,
    real_inner_comm δ (H.toEuclideanLin α)]; ring

private lemma nonneg_at_zero_of_Ioi (g : ℝ → ℝ) (hg : ContinuousAt g 0) (h : ∀ t > 0, 0 ≤ g t) :
    0 ≤ g 0 :=
  ge_of_tendsto (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun t ht ↦ h t ht)

/-- **First-order optimality condition** (`\eqref{eq:first_order_condition}`) for the cubic
subspace model `\eqref{eq:app_cubic_subproblem}`. -/
theorem cubicSubspaceModel_first_order {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin N) ℝ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm)
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hmin : IsMinOn (cubicSubspaceModel f D H M x) Set.univ α) :
    Dᵀ.toEuclideanLin (gradient f x) + H.toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0 := by
  set u := D.toEuclideanLin α
  set v := Dᵀ.toEuclideanLin (gradient f x) + H.toEuclideanLin α +
    ((M / 2) * ‖u‖) • ((Dᵀ * D).toEuclideanLin α)
  have hinner_zero : ∀ δ : EuclideanSpace ℝ (Fin N), ⟪v, δ⟫_ℝ = 0 := fun δ ↦ by
    set w := D.toEuclideanLin δ
    set c₀ := f x + ⟪gradient f x, u⟫_ℝ + ((1 : ℝ) / 2) * ⟪α, H.toEuclideanLin α⟫_ℝ
    set c₁ := ⟪gradient f x, w⟫_ℝ + ⟪H.toEuclideanLin α, δ⟫_ℝ
    set c₂ := ((1 : ℝ) / 2) * ⟪δ, H.toEuclideanLin δ⟫_ℝ
    have hfun : (fun t : ℝ ↦ cubicSubspaceModel f D H M x (α + t • δ)) = fun t : ℝ ↦
        (c₀ + c₁ * t + c₂ * t ^ 2) + (M / 6) * ‖u + t • w‖ ^ (3 : ℝ) := by
      funext t
      have hr3 : ‖u + t • w‖ ^ (3 : ℕ) = ‖u + t • w‖ ^ (3 : ℝ) := by simp
      rw [cubicSubspaceModel_def, map_add, map_smul, inner_add_right, real_inner_smul_right,
        inner_symm_quad_expansion hH α δ t, hr3]; dsimp only [c₀, c₁, c₂, u, w]; ring
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add u
    have hnorm3 :
        HasDerivAt (fun t : ℝ ↦ ‖u + t • w‖ ^ (3 : ℝ)) ((3 * ‖u‖) * ⟪u, w⟫_ℝ) 0 := by
      have hf3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℝ))
          ((3 * ‖u‖) • innerSL ℝ u) (u + (0 : ℝ) • w) := by
        simpa [show (3 : ℝ) - 2 = 1 by norm_num] using
          hasFDerivAt_norm_rpow u (p := 3) (by norm_num)
      refine (hf3.comp_hasDerivAt 0 hline).congr_deriv ?_; simp
    have hpoly : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
      simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul c₁).const_add c₀).fun_add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul c₂))
    have hderiv_val : c₁ + (M / 6) * ((3 * ‖u‖) * ⟪u, w⟫_ℝ) = ⟪v, δ⟫_ℝ := by
      have hgw : ⟪gradient f x, w⟫_ℝ = ⟪Dᵀ.toEuclideanLin (gradient f x), δ⟫_ℝ := by
        rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
      have huw : ⟪u, w⟫_ℝ = ⟪(Dᵀ * D).toEuclideanLin α, δ⟫_ℝ := by
        rw [real_inner_comm, inner_toEuclideanLin_left, toEuclideanLin_mul_apply, real_inner_comm]
      dsimp only [v, c₁]; rw [inner_add_left, inner_add_left, real_inner_smul_left, hgw, huw]; ring
    have hderiv : HasDerivAt (fun t : ℝ ↦ cubicSubspaceModel f D H M x (α + t • δ)) ⟪v, δ⟫_ℝ 0 := by
      rw [hfun, ← hderiv_val]; exact hpoly.fun_add (hnorm3.const_mul (M / 6))
    have hloc : IsLocalMin (fun t : ℝ ↦ cubicSubspaceModel f D H M x (α + t • δ)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (α + t • δ))
    exact hloc.hasDerivAt_eq_zero hderiv
  exact inner_self_eq_zero.mp (hinner_zero v)

/-- First-order optimality condition specialized to `type1Model`. -/
theorem type1Model_first_order {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hmin : IsMinOn (type1Model f D G ε M x) Set.univ α) :
    Dᵀ.toEuclideanLin (gradient f x) + (type1Matrix D G ε M).toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0 :=
  cubicSubspaceModel_first_order (isSymm_type1Matrix D G ε M)
    fun β hβ ↦ by simpa only [type1Model_def, cubicSubspaceModel_def] using hmin hβ

/-- **Second-order optimality condition** (`\eqref{eq:second_order_condition}`) for the cubic
subspace model `\eqref{eq:app_cubic_subproblem}` when `0 ≤ M`. -/
theorem cubicSubspaceModel_second_order {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin N) ℝ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm)
    {M : ℝ} (hM : 0 ≤ M) {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hmin : IsMinOn (cubicSubspaceModel f D H M x) Set.univ α) (δ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ ⟪δ, H.toEuclideanLin δ⟫_ℝ +
      ((M / 2) * ‖D.toEuclideanLin α‖) * ‖D.toEuclideanLin δ‖ ^ 2 := by
  set u := D.toEuclideanLin α; set w := D.toEuclideanLin δ
  have hfo_inner :
      ⟪gradient f x, w⟫_ℝ + ⟪H.toEuclideanLin α, δ⟫_ℝ = -((M / 2) * ‖u‖ * ⟪u, w⟫_ℝ) := by
    have h0 : ⟪Dᵀ.toEuclideanLin (gradient f x) + H.toEuclideanLin α +
        ((M / 2) * ‖u‖) • ((Dᵀ * D).toEuclideanLin α), δ⟫_ℝ = 0 := by
      rw [cubicSubspaceModel_first_order hH hmin, inner_zero_left]
    have hgw : ⟪Dᵀ.toEuclideanLin (gradient f x), δ⟫_ℝ = ⟪gradient f x, w⟫_ℝ := by
      rw [inner_toEuclideanLin_left, Matrix.transpose_transpose]
    have huw : ⟪(Dᵀ * D).toEuclideanLin α, δ⟫_ℝ = ⟪u, w⟫_ℝ := by
      rw [← toEuclideanLin_mul_apply, inner_toEuclideanLin_left, Matrix.transpose_transpose]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, hgw, huw] at h0; linarith
  have hineq_t : ∀ t : ℝ, 0 ≤ (t ^ 2 / 2) * ⟪δ, H.toEuclideanLin δ⟫_ℝ +
      (M / 6) * (‖u + t • w‖ ^ 3 - ‖u‖ ^ 3 - 3 * t * ‖u‖ * ⟪u, w⟫_ℝ) := fun t ↦ by
    have hmin_t : cubicSubspaceModel f D H M x α ≤ cubicSubspaceModel f D H M x (α + t • δ) :=
      hmin (Set.mem_univ _)
    have hDlin : D.toEuclideanLin (α + t • δ) = u + t • w := by rw [map_add, map_smul]
    rw [cubicSubspaceModel_def, cubicSubspaceModel_def, hDlin, inner_add_right,
      real_inner_smul_right, inner_symm_quad_expansion hH α δ t] at hmin_t
    have hlin := congrArg (t * ·) hfo_inner; rw [mul_add] at hlin; linarith
  by_cases hw0 : w = 0
  · have h1 := hineq_t 1
    simp only [hw0, smul_zero, add_zero, inner_zero_right, mul_zero, sub_self, one_pow,
      mul_one] at h1
    rw [hw0, norm_zero]; linarith
  · by_cases huw0 : ⟪u, w⟫_ℝ ≠ 0
    · have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      set t : ℝ := -2 * ⟪u, w⟫_ℝ / ‖w‖ ^ 2
      have hnorm_eq : ‖u + t • w‖ = ‖u‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
        have hcancel : 2 * (t * ⟪u, w⟫_ℝ) + t ^ 2 * ‖w‖ ^ 2 = 0 := by
          dsimp only [t]; field_simp [hw_sq_pos.ne']; ring
        linarith
      have hcube : (M / 6) * (‖u + t • w‖ ^ 3 - ‖u‖ ^ 3 - 3 * t * ‖u‖ * ⟪u, w⟫_ℝ) =
          (t ^ 2 / 2) * ((M / 2) * ‖u‖ * ‖w‖ ^ 2) := by
        rw [hnorm_eq, sub_self, zero_sub]; dsimp only [t]; field_simp [hw_sq_pos.ne']; ring
      have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) huw0) hw_sq_pos.ne'
      have ht_ineq := hineq_t t; rw [hcube, ← mul_add] at ht_ineq
      exact (nonneg_of_mul_nonneg_right ht_ineq (by positivity)).trans_eq (by ring)
    · rw [not_not] at huw0
      have hnorm_sq : ∀ t : ℝ, ‖u + t • w‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 := fun t ↦ by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, huw0]; ring
      by_cases hu0 : u = 0
      · have hlim := nonneg_at_zero_of_Ioi
            (fun t : ℝ ↦ ⟪δ, H.toEuclideanLin δ⟫_ℝ + t * ((M / 3) * ‖w‖ ^ 3)) (by fun_prop)
            fun t ht_pos ↦ by
          have ht_ineq := hineq_t t
          rw [hu0, zero_add, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_zero, inner_zero_left,
            mul_zero, sub_zero] at ht_ineq
          have hcomb : 0 ≤ (t ^ 2 / 2) *
              (⟪δ, H.toEuclideanLin δ⟫_ℝ + t * ((M / 3) * ‖w‖ ^ 3)) := by linarith
          exact nonneg_of_mul_nonneg_right hcomb (by positivity)
        rw [hu0, norm_zero, mul_zero, zero_mul, add_zero]; rwa [zero_mul, add_zero] at hlim
      · have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        set r := ‖u‖; let A := (3 / (4 * r)) * ‖w‖ ^ 4; let B := (1 / (8 * r ^ 3)) * ‖w‖ ^ 6
        have hlim := nonneg_at_zero_of_Ioi (fun t : ℝ ↦
            (⟪δ, H.toEuclideanLin δ⟫_ℝ + ((M / 2) * r) * ‖w‖ ^ 2) +
              t ^ 2 * ((M / 3) * (A + t ^ 2 * B))) (by fun_prop) fun t ht_pos ↦ by
          have hsqrt_le : ‖u + t • w‖ ≤ r + t ^ 2 * ‖w‖ ^ 2 / (2 * r) := by
            refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
            rw [hnorm_sq t, show (r + t ^ 2 * ‖w‖ ^ 2 / (2 * r)) ^ 2 =
                r ^ 2 + t ^ 2 * ‖w‖ ^ 2 + (t ^ 2 * ‖w‖ ^ 2 / (2 * r)) ^ 2 by
              field_simp [hr_pos.ne']; ring]
            linarith [sq_nonneg (t ^ 2 * ‖w‖ ^ 2 / (2 * r))]
          have hcube_le : ‖u + t • w‖ ^ 3 - r ^ 3 ≤
              (3 / 2) * r * ‖w‖ ^ 2 * t ^ 2 + (A + t ^ 2 * B) * t ^ 4 := by
            have hp := pow_le_pow_left₀ (norm_nonneg _) hsqrt_le 3
            have halg : (r + t ^ 2 * ‖w‖ ^ 2 / (2 * r)) ^ 3 - r ^ 3 =
                (3 / 2) * r * ‖w‖ ^ 2 * t ^ 2 + (A + t ^ 2 * B) * t ^ 4 := by
              dsimp only [A, B]; field_simp [hr_pos.ne']; ring
            linarith only [hp, halg]
          have ht_ineq := hineq_t t; rw [huw0, mul_zero, sub_zero] at ht_ineq
          have hmul := mul_le_mul_of_nonneg_left hcube_le
            (div_nonneg hM (by norm_num : (0 : ℝ) ≤ 6))
          have hcomb : 0 ≤ (t ^ 2 / 2) * ((⟪δ, H.toEuclideanLin δ⟫_ℝ + ((M / 2) * r) * ‖w‖ ^ 2) +
              t ^ 2 * ((M / 3) * (A + t ^ 2 * B))) := by linarith only [ht_ineq, hmul]
          exact nonneg_of_mul_nonneg_right hcomb (by positivity)
        rwa [zero_pow two_ne_zero, zero_mul, add_zero] at hlim

/-- Second-order optimality condition specialized to `type1Model` when `0 ≤ M`. -/
theorem type1Model_second_order {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)} {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hmin : IsMinOn (type1Model f D G ε M x) Set.univ α) (δ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ ⟪δ, (type1Matrix D G ε M).toEuclideanLin δ⟫_ℝ +
      ((M / 2) * ‖D.toEuclideanLin α‖) * ‖D.toEuclideanLin δ‖ ^ 2 :=
  cubicSubspaceModel_second_order (isSymm_type1Matrix D G ε M) hM
    (fun β hβ ↦ by simpa only [type1Model_def, cubicSubspaceModel_def] using hmin hβ) δ

end SubproblemOptimality

section OptimalityGradientBounds

variable {d N : ℕ}

/-- Ambient-space first-order optimality identity (`missingproofs.tex:116`). -/
theorem tildeH_first_order_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) {H : Matrix (Fin N) (Fin N) ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f D x)
    (hfo : Dᵀ.toEuclideanLin (gradient f x) + H.toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0) :
    gradient f x + ((tildeHΓ D H).toEuclideanLin (D.toEuclideanLin α) +
      (M * ‖D.toEuclideanLin α‖ / 2) • D.toEuclideanLin α) = 0 := by
  have hmul := congrArg (pseudoInvLeft D)ᵀ.toEuclideanLin hfo
  have hP_left : (pseudoInvLeft D)ᵀ * Dᵀ = gramProj D := by
    rw [← Matrix.transpose_mul, ← gramProj_eq_mul_pseudoInvLeft, (isSymm_gramProj D).eq]
  have ht1 : (pseudoInvLeft D)ᵀ.toEuclideanLin (Dᵀ.toEuclideanLin (gradient f x)) =
      gradient f x := by rw [toEuclideanLin_mul_apply, hP_left, reqProjectorGrad_iff.mp hP]
  have ht2 : (pseudoInvLeft D)ᵀ.toEuclideanLin (H.toEuclideanLin α) =
      (tildeHΓ D H).toEuclideanLin (D.toEuclideanLin α) := by
    rw [toEuclideanLin_mul_apply, ← tildeHΓ_mul_dirMatrix hD H, ← toEuclideanLin_mul_apply]
  have ht3 : (pseudoInvLeft D)ᵀ.toEuclideanLin ((Dᵀ * D).toEuclideanLin α) =
      D.toEuclideanLin α := by
    rw [toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hP_left, gramProj_mul_self_right hD]
  rw [map_zero, map_add, map_add, map_smul, ht1, ht2, ht3,
    show (M / 2) * ‖D.toEuclideanLin α‖ = M * ‖D.toEuclideanLin α‖ / 2 by ring, add_assoc] at hmul
  exact hmul

/-- Residual identity (`\label{prop:ineq_grad_qn_optimal}`). -/
theorem norm_grad_add_sub_grad_next_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) {H : Matrix (Fin N) (Fin N) ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f D x)
    (hfo : Dᵀ.toEuclideanLin (gradient f x) + H.toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖gradient f x + B.toEuclideanLin (D.toEuclideanLin α) -
        gradient f (x + D.toEuclideanLin α)‖ =
      ‖(tildeHΓ D H - B + (M * ‖D.toEuclideanLin α‖ / 2) • 1).toEuclideanLin
          (D.toEuclideanLin α) + gradient f (x + D.toEuclideanLin α)‖ := by
  have hgrad := eq_neg_of_add_eq_zero_left (tildeH_first_order_eq hD hP hfo)
  rw [← norm_neg (gradient f x + _ - _)]; congr 1
  rw [hgrad, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply]; abel

/-- Direct Lipschitz-Hessian gradient residual bound (`missingproofs.tex:125-128`). -/
theorem norm_grad_add_sub_grad_next_le_of_lip {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (D : Matrix (Fin d) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖gradient f x + B.toEuclideanLin (D.toEuclideanLin α) -
        gradient f (x + D.toEuclideanLin α)‖ ≤
      (L / 2) * ‖D.toEuclideanLin α‖ ^ 2 +
        ‖(B - hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ := by
  have hsplit : gradient f x + B.toEuclideanLin (D.toEuclideanLin α) -
        gradient f (x + D.toEuclideanLin α) =
      -(gradient f (x + D.toEuclideanLin α) - gradient f x -
          TauCeti.hessianOperator f x (D.toEuclideanLin α)) +
        (B - hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α) := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_hessianMatrix_apply]; abel
  have hsec := hf.norm_gradient_sub_sub_hessian_le x (x + D.toEuclideanLin α)
  rw [add_sub_cancel_left] at hsec; rw [hsplit]
  exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hsec le_rfl)

/-- Gradient residual upper bound (`\label{prop:ineq_grad_qn_optimal}`). -/
theorem norm_grad_add_sub_grad_next_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) {H : Matrix (Fin N) (Fin N) ℝ} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)} (hP : ReqProjectorGrad f D x)
    (hfo : Dᵀ.toEuclideanLin (gradient f x) + H.toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖(tildeHΓ D H - B + (M * ‖D.toEuclideanLin α‖ / 2) • 1).toEuclideanLin
        (D.toEuclideanLin α) + gradient f (x + D.toEuclideanLin α)‖ ≤
      (L / 2) * ‖D.toEuclideanLin α‖ ^ 2 +
        ‖(B - hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ := by
  rw [← norm_grad_add_sub_grad_next_eq hD hP hfo B]
  exact norm_grad_add_sub_grad_next_le_of_lip hf D x α B

end OptimalityGradientBounds

section SubproblemGradientBounds

variable {d N : ℕ}

private lemma tildeHΓ_subproblemMatrix (D G : Matrix (Fin d) (Fin N) ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) :
    tildeHΓ D (subproblemMatrix D G Γ) =
      tildeH0Matrix D G + ((1 : ℝ) / 2) • ((pseudoInvLeft D)ᵀ * Γ * pseudoInvLeft D) := by
  have hsub : subproblemMatrix D G Γ = h0Matrix D G + ((1 : ℝ) / 2) • Γ := by
    rw [subproblemMatrix_def, h0Matrix_eq, smul_add]
  rw [tildeHΓ_def, hsub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    tildeH0Matrix_def]

private lemma cond_factor_div_eq {D : Matrix (Fin d) (Fin N) ℝ} (hD_ne : ‖D‖ ≠ 0)
    (ε : EuclideanSpace ℝ (Fin N)) (L M : ℝ) :
    (‖ε‖ / ‖D‖) * ((L + M * condNumber D) / 2) * condNumber D =
      ‖ε‖ * ((L + M * condNumber D) / 2) * ‖pseudoInvLeft D‖ := by
  rw [condNumber_def]; field_simp [hD_ne]

/-- Hessian-approximation residual bound for
`B = \tilde H_\Gamma - (1 / 2) D_\dagger^T \tilde\Gamma D_\dagger`
(`missingproofs.tex:145, 168-174`). -/
theorem norm_subproblemResidual_sub_hessian_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (Γ Γtilde : Matrix (Fin N) (Fin N) ℝ) (α : EuclideanSpace ℝ (Fin N)) :
    let D := dirMatrix y z; let G := gradDiffMatrix f y z
    let B := tildeHΓ D (subproblemMatrix D G Γ) -
      ((1 : ℝ) / 2) • ((pseudoInvLeft D)ᵀ * Γtilde * pseudoInvLeft D)
    ‖(B - hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ ≤
      ‖D.toEuclideanLin α‖ *
          ((L / 2) * ‖pseudoInvLeft D‖ * ‖errorVector y z x‖ +
            (1 / 2) * ‖(pseudoInvLeft D)ᵀ * (Γ - Γtilde) * pseudoInvLeft D‖) +
        ‖((1 - gramProj D) * hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ := by
  intro D G B
  set P := gramProj D; set Ddag := pseudoInvLeft D; set Hfx := hessianMatrix f x
  have hB : B = tildeH0Matrix D G + ((1 : ℝ) / 2) • (Ddagᵀ * (Γ - Γtilde) * Ddag) := by
    dsimp only [B]; rw [tildeHΓ_subproblemMatrix, Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel
  have hPD : (P * Hfx * P).toEuclideanLin (D.toEuclideanLin α) =
      (P * Hfx).toEuclideanLin (D.toEuclideanLin α) := by
    rw [toEuclideanLin_mul_apply, Matrix.mul_assoc (P * Hfx) P D, gramProj_mul_self_right hD,
      ← toEuclideanLin_mul_apply]
  have hHfx_split : Hfx.toEuclideanLin (D.toEuclideanLin α) =
      (P * Hfx * P).toEuclideanLin (D.toEuclideanLin α) +
        ((1 - P) * Hfx).toEuclideanLin (D.toEuclideanLin α) := by
    rw [hPD, ← LinearMap.add_apply, ← map_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hdiff : (B - Hfx).toEuclideanLin (D.toEuclideanLin α) =
      (tildeH0Matrix D G - P * Hfx * P).toEuclideanLin (D.toEuclideanLin α) +
        (((1 : ℝ) / 2) • (Ddagᵀ * (Γ - Γtilde) * Ddag)).toEuclideanLin (D.toEuclideanLin α) -
        ((1 - P) * Hfx).toEuclideanLin (D.toEuclideanLin α) := by
    rw [map_sub, LinearMap.sub_apply, hB, map_add, LinearMap.add_apply, hHfx_split,
      map_sub, LinearMap.sub_apply]; abel
  have hterm1 := norm_tildeH0Matrix_sub_proj_hessian_le hf hD x α
  have hterm2 :
      ‖(((1 : ℝ) / 2) • (Ddagᵀ * (Γ - Γtilde) * Ddag)).toEuclideanLin (D.toEuclideanLin α)‖ ≤
        (1 / 2) * ‖Ddagᵀ * (Γ - Γtilde) * Ddag‖ * ‖D.toEuclideanLin α‖ := by
    rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (by norm_num)).trans_eq (by ring)
  have htri : ‖(B - Hfx).toEuclideanLin (D.toEuclideanLin α)‖ ≤
      (‖(tildeH0Matrix D G - P * Hfx * P).toEuclideanLin (D.toEuclideanLin α)‖ +
          ‖(((1 : ℝ) / 2) • (Ddagᵀ * (Γ - Γtilde) * Ddag)).toEuclideanLin (D.toEuclideanLin α)‖) +
        ‖((1 - P) * Hfx).toEuclideanLin (D.toEuclideanLin α)‖ := by
    rw [hdiff]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Parameterized gradient optimality bound (`\label{prop:ineq_grad_qn_optimal_no_b}`). -/
theorem ineq_grad_qn_optimal_no_b {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {α : EuclideanSpace ℝ (Fin N)} (Γ Γtilde : Matrix (Fin N) (Fin N) ℝ)
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hfo : (dirMatrix y z)ᵀ.toEuclideanLin (gradient f x) +
      (subproblemMatrix (dirMatrix y z) (gradDiffMatrix f y z) Γ).toEuclideanLin α +
      ((M / 2) * ‖(dirMatrix y z).toEuclideanLin α‖) •
        (((dirMatrix y z)ᵀ * dirMatrix y z).toEuclideanLin α) = 0) :
    let D := dirMatrix y z; let G := gradDiffMatrix f y z
    let B := tildeHΓ D (subproblemMatrix D G Γ) -
      ((1 : ℝ) / 2) • ((pseudoInvLeft D)ᵀ * Γtilde * pseudoInvLeft D)
    ‖(((1 : ℝ) / 2) • ((pseudoInvLeft D)ᵀ * Γtilde * pseudoInvLeft D) +
        (M * ‖D.toEuclideanLin α‖ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (D.toEuclideanLin α) + gradient f (x + D.toEuclideanLin α)‖ ≤
      (L / 2) * ‖D.toEuclideanLin α‖ ^ 2 +
        ‖(B - hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ ∧
    ‖(B - hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ ≤
      ‖D.toEuclideanLin α‖ *
          ((L / 2) * ‖pseudoInvLeft D‖ * ‖errorVector y z x‖ +
            (1 / 2) * ‖(pseudoInvLeft D)ᵀ * (Γ - Γtilde) * pseudoInvLeft D‖) +
        ‖((1 - gramProj D) * hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ := by
  intro D G B
  refine ⟨?_, norm_subproblemResidual_sub_hessian_le hf hD x Γ Γtilde α⟩
  have hmain := norm_grad_add_sub_grad_next_le hf hD hP hfo B; rwa [sub_sub_cancel] at hmain

/-- Specialization `\tilde\Gamma = 0` of `\label{cor:bound_depend_gamma}`
(`\eqref{eq:bound_gamma_0}`), in division-free product form valid for all `N : ℕ`. -/
theorem cor_bound_depend_gamma_zero_mul {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hfo : (dirMatrix y z)ᵀ.toEuclideanLin (gradient f x) +
      (type1Matrix (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M).toEuclideanLin α +
      ((M / 2) * ‖(dirMatrix y z).toEuclideanLin α‖) •
        (((dirMatrix y z)ᵀ * dirMatrix y z).toEuclideanLin α) = 0) :
    let D := dirMatrix y z; let ε := errorVector y z x
    ‖(M * ‖D.toEuclideanLin α‖ / 2) • (D.toEuclideanLin α) +
        gradient f (x + D.toEuclideanLin α)‖ ≤
      (L / 2) * ‖D.toEuclideanLin α‖ ^ 2 + ‖D.toEuclideanLin α‖ *
        (‖ε‖ * ((L + M * condNumber D) / 2) * ‖pseudoInvLeft D‖ +
          ‖(1 - gramProj D) * hessianMatrix f x * gramProj D‖) := by
  intro D ε
  set G := gradDiffMatrix f y z; set Γ : Matrix (Fin N) (Fin N) ℝ := (M * ‖D‖ * ‖ε‖) • 1
  have hfo' : Dᵀ.toEuclideanLin (gradient f x) + (subproblemMatrix D G Γ).toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0 := by
    rwa [show subproblemMatrix D G Γ = type1Matrix D G ε M from
      (type1Matrix_def D G ε M).symm ▸ subproblemMatrix_def D G Γ]
  have hopt := ineq_grad_qn_optimal_no_b hf hD Γ 0 hP hfo'; dsimp only at hopt
  have hΓ_norm : ‖(pseudoInvLeft D)ᵀ * (Γ - 0) * pseudoInvLeft D‖ ≤
      (M * ‖D‖ * ‖ε‖) * ‖pseudoInvLeft D‖ ^ 2 := by
    simp only [sub_zero, Γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((l2_opNorm_mul_le _ _).trans_eq (by rw [l2_opNorm_transpose, sq])) (by positivity)
  have hproj_norm :
      ‖((1 - gramProj D) * hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖ ≤
        ‖(1 - gramProj D) * hessianMatrix f x * gramProj D‖ * ‖D.toEuclideanLin α‖ := by
    have hP_eq : (1 - gramProj D) * hessianMatrix f x * gramProj D * D = (1 - gramProj D) *
        hessianMatrix f x * D := by rw [Matrix.mul_assoc, gramProj_mul_self_right hD]
    rw [toEuclideanLin_mul_apply, ← hP_eq, ← toEuclideanLin_mul_apply]
    exact norm_toEuclideanLin_le _ _
  have hterm : (L / 2) * ‖pseudoInvLeft D‖ * ‖ε‖ +
        (1 / 2) * ‖(pseudoInvLeft D)ᵀ * (Γ - 0) * pseudoInvLeft D‖ ≤
      ‖ε‖ * ((L + M * condNumber D) / 2) * ‖pseudoInvLeft D‖ := by
    have hstep := mul_le_mul_of_nonneg_left hΓ_norm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hid : (L / 2) * ‖pseudoInvLeft D‖ * ‖ε‖ +
          (1 / 2) * ((M * ‖D‖ * ‖ε‖) * ‖pseudoInvLeft D‖ ^ 2) =
        ‖ε‖ * ((L + M * condNumber D) / 2) * ‖pseudoInvLeft D‖ := by rw [condNumber_def]; ring
    linarith
  have hmul_Dα := mul_le_mul_of_nonneg_left hterm (norm_nonneg (D.toEuclideanLin α))
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, zero_add, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply] at hopt; linarith [hopt.1, hopt.2, hproj_norm]

/-- Specialization `\tilde\Gamma = 0` of `\label{cor:bound_depend_gamma}`
(`\eqref{eq:bound_gamma_0}`), in divided `‖ε‖ / ‖D‖` form under `0 < N`. -/
theorem cor_bound_depend_gamma_zero {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hfo : (dirMatrix y z)ᵀ.toEuclideanLin (gradient f x) +
      (type1Matrix (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M).toEuclideanLin α +
      ((M / 2) * ‖(dirMatrix y z).toEuclideanLin α‖) •
        (((dirMatrix y z)ᵀ * dirMatrix y z).toEuclideanLin α) = 0) :
    let D := dirMatrix y z; let ε := errorVector y z x
    ‖(M * ‖D.toEuclideanLin α‖ / 2) • (D.toEuclideanLin α) +
        gradient f (x + D.toEuclideanLin α)‖ ≤
      (L / 2) * ‖D.toEuclideanLin α‖ ^ 2 + ‖D.toEuclideanLin α‖ *
        ((‖ε‖ / ‖D‖) * ((L + M * condNumber D) / 2) * condNumber D +
          ‖(1 - gramProj D) * hessianMatrix f x * gramProj D‖) := by
  intro D ε
  have hmul := cor_bound_depend_gamma_zero_mul hf hD hM hP hfo; dsimp only at hmul
  rwa [cond_factor_div_eq (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD)]

/-- Specialization `\tilde\Gamma = \Gamma` of `\label{cor:bound_depend_gamma}`
(`\eqref{eq:bound_cancel_gamma}`), avoiding division by `‖D‖` and `‖D α‖`. -/
theorem cor_bound_depend_gamma_cancel {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {α : EuclideanSpace ℝ (Fin N)} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hfo : (dirMatrix y z)ᵀ.toEuclideanLin (gradient f x) +
      (subproblemMatrix (dirMatrix y z) (gradDiffMatrix f y z) Γ).toEuclideanLin α +
      ((M / 2) * ‖(dirMatrix y z).toEuclideanLin α‖) •
        (((dirMatrix y z)ᵀ * dirMatrix y z).toEuclideanLin α) = 0) :
    let D := dirMatrix y z
    ‖(((1 : ℝ) / 2) • ((pseudoInvLeft D)ᵀ * Γ * pseudoInvLeft D) +
        (M * ‖D.toEuclideanLin α‖ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (D.toEuclideanLin α) + gradient f (x + D.toEuclideanLin α)‖ ≤
      (L / 2) * ‖D.toEuclideanLin α‖ ^ 2 +
        ((L / 2) * ‖pseudoInvLeft D‖ * ‖errorVector y z x‖ * ‖D.toEuclideanLin α‖ +
          ‖((1 - gramProj D) * hessianMatrix f x).toEuclideanLin (D.toEuclideanLin α)‖) := by
  have hopt := ineq_grad_qn_optimal_no_b hf hD Γ Γ hP hfo; dsimp only at hopt
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, norm_zero, mul_zero, add_zero] at hopt
  linarith [hopt.1, hopt.2]

/-- Next-step gradient norm bound (`\eqref{eq:lower_bound_gradient_plus}`), division-free
product form valid for all `N : ℕ`. -/
theorem cor_bound_depend_gamma_grad_next_mul {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hfo : (dirMatrix y z)ᵀ.toEuclideanLin (gradient f x) +
      (type1Matrix (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M).toEuclideanLin α +
      ((M / 2) * ‖(dirMatrix y z).toEuclideanLin α‖) •
        (((dirMatrix y z)ᵀ * dirMatrix y z).toEuclideanLin α) = 0) :
    let D := dirMatrix y z; let ε := errorVector y z x
    ‖gradient f (x + D.toEuclideanLin α)‖ ≤
      ((L + M) / 2) * ‖D.toEuclideanLin α‖ ^ 2 + ‖D.toEuclideanLin α‖ *
        (‖ε‖ * ((L + M * condNumber D) / 2) * ‖pseudoInvLeft D‖ +
          ‖(1 - gramProj D) * hessianMatrix f x * gramProj D‖) := by
  intro D ε
  have h0 := cor_bound_depend_gamma_zero_mul hf hD hM hP hfo; dsimp only at h0
  set v : EuclideanSpace ℝ (Fin d) := (M * ‖D.toEuclideanLin α‖ / 2) • (D.toEuclideanLin α)
  have hv_norm : ‖v‖ = (M / 2) * ‖D.toEuclideanLin α‖ ^ 2 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have htri : ‖gradient f (x + D.toEuclideanLin α)‖ ≤ ‖v + gradient f (x + D.toEuclideanLin α)‖ +
      ‖v‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (v + gradient f (x + D.toEuclideanLin α)) v
  linarith

/-- Next-step gradient norm bound (`\label{cor:bound_depend_gamma}`,
`\eqref{eq:lower_bound_gradient_plus}`) in divided `‖ε‖ / ‖D‖` form under `0 < N`. -/
theorem cor_bound_depend_gamma_grad_next {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hfo : (dirMatrix y z)ᵀ.toEuclideanLin (gradient f x) +
      (type1Matrix (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M).toEuclideanLin α +
      ((M / 2) * ‖(dirMatrix y z).toEuclideanLin α‖) •
        (((dirMatrix y z)ᵀ * dirMatrix y z).toEuclideanLin α) = 0) :
    let D := dirMatrix y z; let ε := errorVector y z x
    ‖gradient f (x + D.toEuclideanLin α)‖ ≤
      ((L + M) / 2) * ‖D.toEuclideanLin α‖ ^ 2 + ‖D.toEuclideanLin α‖ *
        ((‖ε‖ / ‖D‖) * ((L + M * condNumber D) / 2) * condNumber D +
          ‖(1 - gramProj D) * hessianMatrix f x * gramProj D‖) := by
  intro D ε
  have hmul := cor_bound_depend_gamma_grad_next_mul hf hD hM hP hfo; dsimp only at hmul
  rwa [cond_factor_div_eq (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD)]

end SubproblemGradientBounds

section GlobalLowerBound

variable {d N : ℕ}

private lemma half_inner_type1Matrix_sub_hessian_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {M : ℝ} (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin N)) :
    let D := dirMatrix y z; let G := gradDiffMatrix f y z; let ε := errorVector y z x
    ((1 : ℝ) / 2) * ⟪β, (type1Matrix D G ε M).toEuclideanLin β⟫_ℝ -
        ((1 : ℝ) / 2) *
          ⟪D.toEuclideanLin β, (hessianMatrix f x).toEuclideanLin (D.toEuclideanLin β)⟫_ℝ ≤
      (‖D.toEuclideanLin β‖ ^ 2 / 4) *
        (L * ‖pseudoInvLeft D‖ * ‖ε‖ + M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2) := by
  intro D G ε
  have hquad : ⟪β, (type1Matrix D G ε M).toEuclideanLin β⟫_ℝ =
      ⟪D.toEuclideanLin β, G.toEuclideanLin β⟫_ℝ + ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖) * ‖β‖ ^ 2 := by
    rw [type1Matrix_def, ← subproblemMatrix_def, inner_subproblemMatrix_self, map_smul,
      LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have hsec := (abs_le.mp
    (abs_inner_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x (D.toEuclideanLin β) β)).1
  rw [toEuclideanLin_hessianMatrix_mul_sub_gradDiffMatrix, inner_sub_right] at hsec
  have hβ_le := norm_le_opNorm_pseudoInvLeft_mul hD β
  have hsum_le : ∑ i : Fin N, |β i| * ε i ≤ (‖pseudoInvLeft D‖ * ‖D.toEuclideanLin β‖) * ‖ε‖ :=
    (sum_abs_mul_le_norm_mul_norm β ε).trans (mul_le_mul_of_nonneg_right hβ_le (norm_nonneg ε))
  have hterm1 : ⟪D.toEuclideanLin β, G.toEuclideanLin β⟫_ℝ -
        ⟪D.toEuclideanLin β, (hessianMatrix f x).toEuclideanLin (D.toEuclideanLin β)⟫_ℝ ≤
      (L * ‖pseudoInvLeft D‖ * ‖ε‖ / 2) * ‖D.toEuclideanLin β‖ ^ 2 := by
    have hmul1 : (L * ‖D.toEuclideanLin β‖ / 2) * ∑ i : Fin N, |β i| * ε i ≤
        (L * ‖pseudoInvLeft D‖ * ‖ε‖ / 2) * ‖D.toEuclideanLin β‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum_le
        (div_nonneg (mul_nonneg hf.nonneg (norm_nonneg _)) zero_le_two)).trans_eq (by ring)
    rw [toEuclideanLin_hessianMatrix_apply]; linarith
  have hterm2 : ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖) * ‖β‖ ^ 2 ≤
      ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2) * ‖D.toEuclideanLin β‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg β) hβ_le 2)
      (by positivity : 0 ≤ ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖))).trans_eq (by ring)
  rw [hquad]; linarith

/-- **Deterministic global lower bound** (`\label{prop:global_lower_bound_xplus}`). -/
theorem global_lower_bound_xplus {L M δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    {x x_plus : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hε : ReqBoundedEpsilon (dirMatrix y z) (errorVector y z x) δ)
    (hκ : ReqBoundedCond (dirMatrix y z) κ) (hM : 0 ≤ M)
    (hx_plus : f x_plus ≤
      type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α)
    (hmin : IsMinOn
      (type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x) Set.univ α)
    (w : EuclideanSpace ℝ (Fin d)) :
    let D := dirMatrix y z; let P := gramProj D
    f x_plus ≤ f w + ((M + L) / 6) * ‖w - x‖ ^ 3 +
      (‖w - x‖ ^ 2 / 2) *
        (‖hessianMatrix f x - P * hessianMatrix f x * P‖ + δ * ((L * κ + M * κ ^ 2) / 2)) := by
  intro D P
  set G := gradDiffMatrix f y z; set ε := errorVector y z x; set Hfx := hessianMatrix f x
  obtain ⟨hD, hκ_le⟩ := reqBoundedCond_iff.mp hκ; obtain ⟨hδ, hε_le⟩ := reqBoundedEpsilon_iff.mp hε
  have hκ_nonneg : 0 ≤ κ := (condNumber_nonneg D).trans hκ_le; have hL : 0 ≤ L := hf.nonneg
  have htaylor := hf.sub_cubic_le_apply x w; rw [← toEuclideanLin_hessianMatrix_apply] at htaylor
  have hhess_comm : ⟪(hessianMatrix f x).toEuclideanLin (w - x), w - x⟫_ℝ =
      ⟪w - x, Hfx.toEuclideanLin (w - x)⟫_ℝ := real_inner_comm _ _
  have hres_bound : -(((1 : ℝ) / 2) * ⟪w - x, (Hfx - P * Hfx * P).toEuclideanLin (w - x)⟫_ℝ) ≤
      (‖w - x‖ ^ 2 / 2) * ‖Hfx - P * Hfx * P‖ := by
    have habs : |⟪w - x, (Hfx - P * Hfx * P).toEuclideanLin (w - x)⟫_ℝ| ≤
        ‖Hfx - P * Hfx * P‖ * ‖w - x‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_le _ _) (norm_nonneg _)).trans_eq (by ring))
    linarith [(abs_le.mp habs).1]
  by_cases hD0 : ‖D‖ = 0
  · have hDzero : D = 0 := norm_eq_zero.mp hD0
    have hP0 : P = 0 := by rw [show P = gramProj D from rfl, gramProj_def, hDzero]; simp
    have hg0 := (reqProjectorGrad_iff.mp hP).symm
    rw [show gramProj D = P from rfl, hP0, map_zero, LinearMap.zero_apply] at hg0
    have hT0 : type1Matrix D G ε M = 0 := by rw [type1Matrix_def, hDzero, norm_zero]; simp
    have hmodel0 : type1Model f D G ε M x α = f x := by rw [type1Model_def, hT0, hDzero]; simp
    have hfx_le : f x_plus ≤ f x := hmodel0 ▸ hx_plus
    simp only [hg0, inner_zero_left, add_zero] at htaylor
    rw [show Hfx - P * Hfx * P = Hfx by simp [hP0]] at hres_bound ⊢
    linarith [show (0 : ℝ) ≤ (M / 6) * ‖w - x‖ ^ 3 by positivity,
      show (0 : ℝ) ≤ (‖w - x‖ ^ 2 / 2) * (δ * ((L * κ + M * κ ^ 2) / 2)) by positivity]
  · have hD_pos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD0)
    set β : EuclideanSpace ℝ (Fin N) := (pseudoInvLeft D).toEuclideanLin (w - x)
    set p : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin (w - x)
    have hDβ : D.toEuclideanLin β = p := by
      rw [toEuclideanLin_mul_apply, ← gramProj_eq_mul_pseudoInvLeft]
    have hmin_β : f x_plus ≤ type1Model f D G ε M x β := hx_plus.trans (hmin (Set.mem_univ β))
    have hquad_err := half_inner_type1Matrix_sub_hessian_le hf hD hM x β; dsimp only at hquad_err
    have hcoeff_le : L * ‖pseudoInvLeft D‖ * ‖ε‖ + M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2 ≤
        δ * (L * κ + M * κ ^ 2) := by
      have heq_cond : L * ‖pseudoInvLeft D‖ * ‖ε‖ + M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2 =
          (‖ε‖ / ‖D‖) * (L * condNumber D + M * condNumber D ^ 2) := by
        rw [condNumber_def]; field_simp [hD0]
      have hsq := pow_le_pow_left₀ (condNumber_nonneg D) hκ_le 2
      have hpoly_le : L * condNumber D + M * condNumber D ^ 2 ≤ L * κ + M * κ ^ 2 := by nlinarith
      have hmul := mul_le_mul ((div_le_iff₀ hD_pos).mpr hε_le) hpoly_le
        (add_nonneg (mul_nonneg hL (condNumber_nonneg D)) (mul_nonneg hM (sq_nonneg _))) hδ
      linarith
    have hquad_err_κ : ((1 : ℝ) / 2) * ⟪β, (type1Matrix D G ε M).toEuclideanLin β⟫_ℝ -
          ((1 : ℝ) / 2) * ⟪p, Hfx.toEuclideanLin p⟫_ℝ ≤
        (‖p‖ ^ 2 / 2) * (δ * ((L * κ + M * κ ^ 2) / 2)) := by
      rw [← hDβ]; have hmul := mul_le_mul_of_nonneg_left hcoeff_le
        (by positivity : 0 ≤ ‖D.toEuclideanLin β‖ ^ 2 / 4); linarith
    have hgp : ⟪gradient f x, p⟫_ℝ = ⟪gradient f x, w - x⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_left, (isSymm_gramProj D).eq,
        reqProjectorGrad_iff.mp hP, real_inner_comm]
    have hHp : ⟪p, Hfx.toEuclideanLin p⟫_ℝ = ⟪w - x, (P * Hfx * P).toEuclideanLin (w - x)⟫_ℝ := by
      dsimp only [p]; rw [inner_toEuclideanLin_left, (isSymm_gramProj D).eq,
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    have hHp_split : ⟪w - x, (P * Hfx * P).toEuclideanLin (w - x)⟫_ℝ =
        ⟪w - x, Hfx.toEuclideanLin (w - x)⟫_ℝ -
          ⟪w - x, (Hfx - P * Hfx * P).toEuclideanLin (w - x)⟫_ℝ := by
      rw [show (Hfx - P * Hfx * P).toEuclideanLin =
        Hfx.toEuclideanLin - (P * Hfx * P).toEuclideanLin from map_sub _ _ _, LinearMap.sub_apply,
        inner_sub_right]; ring
    have hp_le := norm_toEuclideanLin_gramProj_le hD (w - x)
    have hp_sq_le : (‖p‖ ^ 2 / 2) * (δ * ((L * κ + M * κ ^ 2) / 2)) ≤
        (‖w - x‖ ^ 2 / 2) * (δ * ((L * κ + M * κ ^ 2) / 2)) := by gcongr
    have hp_cube_le : (M / 6) * ‖p‖ ^ 3 ≤ (M / 6) * ‖w - x‖ ^ 3 := by gcongr
    rw [type1Model_def, hDβ] at hmin_β; linarith

end GlobalLowerBound

end Papers.arxiv_2305_19179
