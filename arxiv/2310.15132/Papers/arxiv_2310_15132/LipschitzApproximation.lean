module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hamza El-Kebir, Richard Berlin, Joseph Bentsman, and Melkior Ornik, "Viability under Degraded
Control Authority", arXiv:2310.15132 (v1), https://arxiv.org/abs/2310.15132v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_15132.Defs
public import Papers.arxiv_2310_15132.GaugeApproximation
public import Papers.arxiv_2310_15132.Identifiability
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Error Bounds and Convergence for Lipschitz CDM Approximations

This module formalizes the approximation error bounds, simplex conditioning norm estimate,
convergence results, and sharpness counterexamples for `N`-mode affine approximations of
Lipschitz continuous control authority degradation maps (CDMs) from `arXiv:2310.15132v1` under
standard Lean axioms:

- **Theorem 2 (Lipschitz CDM approximation error bound)**: `lipCdmErrorBound` defines the repaired
  cluster-sample error bound `min_{w ∈ S} (‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖)`.
  `affineApprox_lip_pointwise_le` and `affineApprox_lip_error_le` establish this bound for any
  `L_P`-Lipschitz map `P` and affine map `Q u = p + P_lin u` with `K_Q = ‖P_lin‖`, and
  `lipCdm_approx_error_bound` connects `ControlAffineDynamics`, `IsLeftInvertibleControlOp`,
  `reconstructAffineMap`, and `approxNModeCdm` on disjoint inner sets `U_inner k ⊆ U_outer k`
  together with zero-residual interpolation at anchor and sample inputs.
- **Simplex conditioning norm bound**: `colSynthesisOp_opNorm_le` and
  `reconstructAffineLinearPart_norm_le` bound `‖reconstructAffineLinearPart d y hlin hdim‖` by
  `Real.sqrt m * κ * L_P * rad`, yielding uniform operator-norm control under scale-invariant
  simplex conditioning (`reconstructAffineMap_linearPart_norm_le`).
- **Corollary 1 (monotonicity and convergence)**: `lipCdmErrorBound_anti` proves monotonicity under
  sample addition `S₁ ⊆ S₂`; `lipCdmErrorBound_tendsto_zero`, `lipCdm_approx_tendsto_zero`, and
  `lipCdm_approx_tendsto_zero_of_simplex` prove convergence to `0` as covering radius and sample
  residuals tend to `0` under uniformly bounded affine operator norms.
- **Sharpness and counterexamples**: `thm2_literal_bound_false`, `cor1_unbounded_simplex_false`,
  `cor1_noncovering_limit_false`, and `lm2_missing_rmin_false` show the necessity of the affine
  slope `‖P_lin‖`, simplex conditioning, query covering, and positive inner radius `r_min > 0`.

## Main declarations

- `Papers.arxiv_2310_15132.lipCdmErrorBound`,
  `Papers.arxiv_2310_15132.affineApprox_lip_pointwise_le`,
  `Papers.arxiv_2310_15132.affineApprox_lip_error_le`,
  `Papers.arxiv_2310_15132.lipCdm_approx_error_bound`
- `Papers.arxiv_2310_15132.colSynthesisOp_opNorm_le`,
  `Papers.arxiv_2310_15132.reconstructAffineLinearPart_norm_le`,
  `Papers.arxiv_2310_15132.reconstructAffineMap_linearPart_norm_le`
- `Papers.arxiv_2310_15132.lipCdmErrorBound_anti`,
  `Papers.arxiv_2310_15132.lipCdmErrorBound_tendsto_zero`,
  `Papers.arxiv_2310_15132.lipCdm_approx_tendsto_zero`,
  `Papers.arxiv_2310_15132.lipCdm_approx_tendsto_zero_of_simplex`
- `Papers.arxiv_2310_15132.thm2_literal_bound_false`,
  `Papers.arxiv_2310_15132.cor1_unbounded_simplex_false`,
  `Papers.arxiv_2310_15132.cor1_noncovering_limit_false`,
  `Papers.arxiv_2310_15132.lm2_missing_rmin_false`

## Source correspondence

- Theorem 2 (`thm:Lip nonlin CDM`, Equation `eq:nonlinear CDM error bound`, `root.tex:728-742` in
  `arXiv:2310.15132v1`): `lipCdmErrorBound`, `affineApprox_lip_pointwise_le`,
  `affineApprox_lip_error_le`, `lipCdm_approx_error_bound`
- Corollary 1 (`cor:Lip nonlin CDM convergence`, `root.tex:746-752`):
  `reconstructAffineLinearPart_norm_le`, `lipCdmErrorBound_anti`, `lipCdmErrorBound_tendsto_zero`,
  `lipCdm_approx_tendsto_zero`, `lipCdm_approx_tendsto_zero_of_simplex`
- Lemma 2 (`lm:convergence of approximations of U`, `root.tex:756-777`):
  `lm2_missing_rmin_false`

## Formalization Notes

- Theorem 2 (`root.tex:734-736`) omits the affine slope `‖P_i‖` in Eq. (13) and writes a stray
  `\Vert` before `\min`; `thm2_literal_bound_false` refutes Eq. (13) without `‖P_i‖` on `ℝ`.
- Corollary 1 (`root.tex:746-752`) claims convergence without uniform simplex conditioning or
  covering hypotheses; `cor1_unbounded_simplex_false` and `cor1_noncovering_limit_false` show
  both hypotheses are necessary.
- Lemma 2 (`root.tex:756-761`) omits `r_min > 0`; `lm2_missing_rmin_false` shows Hausdorff error
  can stay `≥ 2` for every `ε > 0` when `ϱ ≡ 0`. See `README.md#formalization-notes`.
-/

public section

open Metric Set Filter Function
open scoped NNReal Topology

namespace Papers.arxiv_2310_15132

/-! ### Theorem 2: Lipschitz CDM approximation error bound -/

section TheoremTwo

/-- Repaired cluster-sample error bound `min_{w ∈ S} (‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖)`
for an `L_P`-Lipschitz CDM `P` and `K_Q`-Lipschitz approximation `Q` at query point `u`. -/
noncomputable def lipCdmErrorBound {U : Type*} [NormedAddCommGroup U]
    (P Q : U → U) (L_P K_Q : ℝ) (S : Finset U) (hS : S.Nonempty) (u : U) : ℝ :=
  S.inf' hS (fun w ↦ ‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖)

/-- Unapplied definitional equality for `lipCdmErrorBound`. -/
theorem lipCdmErrorBound_def (U : Type*) [NormedAddCommGroup U] :
    (lipCdmErrorBound (U := U)) =
      fun P Q L_P K_Q S hS u ↦ S.inf' hS (fun w ↦ ‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖) := by
  rfl

/-- Pointwise evaluation of `lipCdmErrorBound`. -/
@[simp]
theorem lipCdmErrorBound_apply {U : Type*} [NormedAddCommGroup U]
    (P Q : U → U) (L_P K_Q : ℝ) (S : Finset U) (hS : S.Nonempty) (u : U) :
    lipCdmErrorBound P Q L_P K_Q S hS u =
      S.inf' hS (fun w ↦ ‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖) := by
  rfl

/-- `lipCdmErrorBound` is bounded above by the bound evaluated at any sample `w ∈ S`. -/
theorem lipCdmErrorBound_le_of_mem {U : Type*} [NormedAddCommGroup U]
    (P Q : U → U) (L_P K_Q : ℝ) {S : Finset U} (hS : S.Nonempty) (u : U)
    {w : U} (hw : w ∈ S) :
    lipCdmErrorBound P Q L_P K_Q S hS u ≤ ‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖ :=
  Finset.inf'_le (fun z ↦ ‖P z - Q z‖ + (L_P + K_Q) * ‖z - u‖) hw

/-- Whenever `0 ≤ L_P + K_Q`, `lipCdmErrorBound` is nonnegative. -/
theorem lipCdmErrorBound_nonneg {U : Type*} [NormedAddCommGroup U]
    (P Q : U → U) {L_P K_Q : ℝ} (hLK : 0 ≤ L_P + K_Q)
    (S : Finset U) (hS : S.Nonempty) (u : U) :
    0 ≤ lipCdmErrorBound P Q L_P K_Q S hS u := by
  rw [lipCdmErrorBound_apply, Finset.le_inf'_iff]
  intro w _
  exact add_nonneg (norm_nonneg _) (mul_nonneg hLK (norm_nonneg _))

/-- Pointwise Lipschitz approximation error bound between an `L_P`-Lipschitz map `P` and an
affine map `Q z = p + P_lin z`: for any `u` and sample `w`,
`‖P u - Q u‖ ≤ ‖P w - Q w‖ + ((L_P : ℝ) + ‖P_lin‖) * ‖w - u‖`. -/
theorem affineApprox_lip_pointwise_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {P Q : U → U} {L_P : ℝ≥0} (hP : LipschitzWith L_P P)
    (p : U) (P_lin : U →L[ℝ] U) (hQ : ∀ z, Q z = p + P_lin z) (u w : U) :
    ‖P u - Q u‖ ≤ ‖P w - Q w‖ + ((L_P : ℝ) + ‖P_lin‖) * ‖w - u‖ := by
  have h1 : ‖P u - P w‖ ≤ (L_P : ℝ) * ‖w - u‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm w u]
    exact hP.dist_le_mul u w
  have h2 : ‖Q w - Q u‖ ≤ ‖P_lin‖ * ‖w - u‖ := by
    rw [hQ w, hQ u, add_sub_add_left_eq_sub, ← map_sub]
    exact P_lin.le_opNorm (w - u)
  have hsplit : P u - Q u = (P u - P w) + (P w - Q w) + (Q w - Q u) := by abel
  calc
    ‖P u - Q u‖ = ‖(P u - P w) + (P w - Q w) + (Q w - Q u)‖ := by rw [hsplit]
    _ ≤ ‖(P u - P w) + (P w - Q w)‖ + ‖Q w - Q u‖ := norm_add_le _ _
    _ ≤ (‖P u - P w‖ + ‖P w - Q w‖) + ‖Q w - Q u‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (L_P : ℝ) * ‖w - u‖ + ‖P w - Q w‖ + ‖P_lin‖ * ‖w - u‖ := by
      gcongr
    _ = ‖P w - Q w‖ + ((L_P : ℝ) + ‖P_lin‖) * ‖w - u‖ := by ring

/-- Cluster-sample Lipschitz approximation error bound: for an `L_P`-Lipschitz map `P`, an
affine map `Q z = p + P_lin z`, and any nonempty sample finset `S`,
`‖P u - Q u‖ ≤ lipCdmErrorBound P Q L_P ‖P_lin‖ S hS u`. -/
theorem affineApprox_lip_error_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {P Q : U → U} {L_P : ℝ≥0} (hP : LipschitzWith L_P P)
    (p : U) (P_lin : U →L[ℝ] U) (hQ : ∀ z, Q z = p + P_lin z)
    (S : Finset U) (hS : S.Nonempty) (u : U) :
    ‖P u - Q u‖ ≤ lipCdmErrorBound P Q L_P ‖P_lin‖ S hS u := by
  rw [lipCdmErrorBound_apply, Finset.le_inf'_iff]
  intro w _
  exact affineApprox_lip_pointwise_le hP p P_lin hQ u w

/-- Theorem 2 (`thm:Lip nonlin CDM`): dropping Assumption 2 (`NModeAffineCdm`) and assuming only
`LipschitzWith L_P P`, for any `N` clusters with affinely independent inputs
`Fin.cons (u₀ k) (u_s k)` and disjoint inner sets `U_inner k ⊆ U_outer k`, `approxNModeCdm`
evaluates to `some (Q_tilde k u)` on `U_inner k`, has zero residual at `u₀ k` and `u_s k j`, and
satisfies `‖P u - Q_tilde k u‖ ≤ lipCdmErrorBound P (Q_tilde k) L_P ‖P_rec k‖ (S k) (hS k) u`.
-/
theorem lipCdm_approx_error_bound
    {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {N m : ℕ}
    (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap)
    (hdim : Module.finrank ℝ U = m)
    {P : U → U} {L_P : ℝ≥0} (hP : LipschitzWith L_P P)
    {U_inner U_outer : Fin N → Set U}
    (hsub : ∀ k : Fin N, U_inner k ⊆ U_outer k)
    (hdisj : Pairwise (Disjoint on U_inner))
    {x₀ : Fin N → X} {u₀ : Fin N → U} {v_dot₀ : Fin N → X}
    {x_s : Fin N → Fin m → X} {u_s : Fin N → Fin m → U} {v_dot_s : Fin N → Fin m → X}
    (hvel₀ : ∀ k : Fin N, v_dot₀ k = sys.degradedVel 1 P (x₀ k) (u₀ k))
    (hvel_s : ∀ k : Fin N, ∀ j : Fin m, v_dot_s k j = sys.degradedVel 1 P (x_s k j) (u_s k j))
    (haff : ∀ k : Fin N, AffineIndependent ℝ (Fin.cons (u₀ k) (u_s k)))
    (S : Fin N → Finset U) (hS : ∀ k : Fin N, (S k).Nonempty) :
    let hlin : ∀ k : Fin N, LinearIndependent ℝ (fun j ↦ u_s k j - u₀ k) :=
      fun k ↦ (affineIndependent_cons_iff_linearIndependent_sub (u₀ k) (u_s k)).mp (haff k)
    let v₀ : Fin N → U :=
      fun k ↦ leftInverseOp sys.controlMap hg (x₀ k) (v_dot₀ k - sys.drift (x₀ k))
    let w_s : Fin N → Fin m → U :=
      fun k j ↦ leftInverseOp sys.controlMap hg (x_s k j) (v_dot_s k j - sys.drift (x_s k j))
    let P_rec : Fin N → (U →L[ℝ] U) :=
      fun k ↦ reconstructAffineLinearPart (fun j ↦ u_s k j - u₀ k) (fun j ↦ w_s k j - v₀ k)
        (hlin k) hdim
    let Q_tilde : Fin N → (U → U) :=
      fun k ↦ reconstructAffineMap (u₀ k) (v₀ k) (u_s k) (w_s k) (hlin k) hdim
    (∀ k : Fin N,
      ‖P (u₀ k) - Q_tilde k (u₀ k)‖ = 0 ∧
        ∀ j : Fin m, ‖P (u_s k j) - Q_tilde k (u_s k j)‖ = 0) ∧
    (∀ k : Fin N, ∀ u ∈ U_inner k,
      approxNModeCdm N U_inner U_outer Q_tilde u = some (Q_tilde k u) ∧
        ‖P u - Q_tilde k u‖ ≤ lipCdmErrorBound P (Q_tilde k) L_P ‖P_rec k‖ (S k) (hS k) u) := by
  intro hlin v₀ w_s P_rec Q_tilde
  have hv₀_eq : ∀ k : Fin N, v₀ k = P (u₀ k) := fun k ↦
    recoverDegradedInput sys hg (hvel₀ k)
  have hws_eq : ∀ k : Fin N, ∀ j : Fin m, w_s k j = P (u_s k j) := fun k j ↦
    recoverDegradedInput sys hg (hvel_s k j)
  refine ⟨fun k ↦ ⟨?_, fun j ↦ ?_⟩, fun k u hu ↦ ⟨?_, ?_⟩⟩
  · dsimp [Q_tilde]
    rw [reconstructAffineMap_anchor, hv₀_eq k, sub_self, norm_zero]
  · dsimp [Q_tilde]
    rw [reconstructAffineMap_sample, hws_eq k j, sub_self, norm_zero]
  · exact approxNModeCdm_of_mem_inner Q_tilde (hsub k) hdisj hu
  · refine affineApprox_lip_error_le hP (reconstructAffineOffset (u₀ k) (v₀ k) (P_rec k))
      (P_rec k) (fun z ↦ ?_) (S k) (hS k) u
    exact reconstructAffineMap_def (u₀ k) (v₀ k) (u_s k) (w_s k) (hlin k) hdim z

end TheoremTwo

/-! ### Simplex conditioning operator norm bound -/

section SimplexConditioning

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Operator norm bound for `colSynthesisOp y : EuclideanSpace ℝ (Fin m) →L[ℝ] U` via
Cauchy–Schwarz. -/
theorem colSynthesisOp_opNorm_le {m : ℕ} (y : Fin m → U) :
    ‖colSynthesisOp y‖ ≤ Real.sqrt (∑ j : Fin m, ‖y j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun c ↦ ?_
  rw [colSynthesisOp_def]
  have htri : ‖∑ j : Fin m, c j • y j‖ ≤ ∑ j : Fin m, |c j| * ‖y j‖ := by
    refine (norm_sum_le Finset.univ (fun j ↦ c j • y j)).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hcs :
      (∑ j : Fin m, |c j| * ‖y j‖) ^ 2 ≤
        (∑ j : Fin m, |c j| ^ 2) * (∑ j : Fin m, ‖y j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |c j|) (fun j ↦ ‖y j‖)
  have hc_sq : ∑ j : Fin m, |c j| ^ 2 = ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs]
  have hsq :
      (∑ j : Fin m, |c j| * ‖y j‖) ^ 2 ≤ (Real.sqrt (∑ j : Fin m, ‖y j‖ ^ 2) * ‖c‖) ^ 2 := by
    rw [hc_sq] at hcs
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  have hbound : ∑ j : Fin m, |c j| * ‖y j‖ ≤ Real.sqrt (∑ j : Fin m, ‖y j‖ ^ 2) * ‖c‖ :=
    le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg c))
  exact htri.trans hbound

private lemma colSynthesisOp_opNorm_le_sqrt_mul {m : ℕ} (y : Fin m → U) {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ j : Fin m, ‖y j‖ ≤ C) :
    ‖colSynthesisOp y‖ ≤ Real.sqrt m * C := by
  have hsum : ∑ j : Fin m, ‖y j‖ ^ 2 ≤ (m : ℝ) * C ^ 2 := by
    calc
      ∑ j : Fin m, ‖y j‖ ^ 2 ≤ ∑ _j : Fin m, C ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          sq_le_sq' (by linarith [norm_nonneg (y j)]) (hy j)
      _ = (m : ℝ) * C ^ 2 := by simp
  calc
    ‖colSynthesisOp y‖ ≤ Real.sqrt (∑ j : Fin m, ‖y j‖ ^ 2) := colSynthesisOp_opNorm_le y
    _ ≤ Real.sqrt ((m : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt m * C := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hC]

variable [FiniteDimensional ℝ U]

/-- Simplex conditioning bound on the reconstructed linear operator: if
`‖(colSynthesisEquiv hlin hdim).symm‖ ≤ κ`, `‖d j‖ ≤ rad`, and `‖y j‖ ≤ L_P * ‖d j‖` for every
`j : Fin m`, then `‖reconstructAffineLinearPart d y hlin hdim‖ ≤ Real.sqrt m * κ * L_P * rad`. -/
theorem reconstructAffineLinearPart_norm_le {m : ℕ} {d y : Fin m → U}
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m)
    {κ L_P rad : ℝ}
    (hκ : ‖((colSynthesisEquiv hlin hdim).symm : U →L[ℝ] EuclideanSpace ℝ (Fin m))‖ ≤ κ)
    (hrad : ∀ j : Fin m, ‖d j‖ ≤ rad)
    (hy : ∀ j : Fin m, ‖y j‖ ≤ L_P * ‖d j‖) :
    ‖reconstructAffineLinearPart d y hlin hdim‖ ≤ Real.sqrt m * κ * L_P * rad := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hcol0 : colSynthesisOp y = 0 := by
      ext c
      simp [colSynthesisOp_def]
    rw [reconstructAffineLinearPart_eq_comp_symm, hcol0, ContinuousLinearMap.zero_comp, norm_zero]
    simp
  · let j₀ : Fin m := ⟨0, hm⟩
    have hd₀_pos : 0 < ‖d j₀‖ := norm_pos_iff.mpr (hlin.ne_zero j₀)
    have hrad_nonneg : 0 ≤ rad := (hd₀_pos.le).trans (hrad j₀)
    have hLP_nonneg : 0 ≤ L_P := by nlinarith [norm_nonneg (y j₀), hy j₀]
    have hy_le : ∀ j : Fin m, ‖y j‖ ≤ L_P * rad := fun j ↦
      (hy j).trans (mul_le_mul_of_nonneg_left (hrad j) hLP_nonneg)
    have hcol : ‖colSynthesisOp y‖ ≤ Real.sqrt m * (L_P * rad) :=
      colSynthesisOp_opNorm_le_sqrt_mul y (mul_nonneg hLP_nonneg hrad_nonneg) hy_le
    rw [reconstructAffineLinearPart_eq_comp_symm]
    calc
      ‖colSynthesisOp y ∘L (colSynthesisEquiv hlin hdim).symm.toContinuousLinearMap‖
        ≤ ‖colSynthesisOp y‖ *
            ‖((colSynthesisEquiv hlin hdim).symm : U →L[ℝ] EuclideanSpace ℝ (Fin m))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Real.sqrt m * (L_P * rad)) * κ :=
          mul_le_mul hcol hκ (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hLP_nonneg hrad_nonneg))
      _ = Real.sqrt m * κ * L_P * rad := by ring

/-- Simplex conditioning norm bound specialized to `L_P`-Lipschitz CDM evaluations
`y j = P (u_s j) - P u₀` with `d j = u_s j - u₀`. -/
theorem reconstructAffineMap_linearPart_norm_le {m : ℕ} {P : U → U} {L_P : ℝ≥0}
    (hP : LipschitzWith L_P P) {u₀ : U} {u_s : Fin m → U}
    (hlin : LinearIndependent ℝ (fun j ↦ u_s j - u₀)) (hdim : Module.finrank ℝ U = m)
    {κ rad : ℝ}
    (hκ : ‖((colSynthesisEquiv hlin hdim).symm : U →L[ℝ] EuclideanSpace ℝ (Fin m))‖ ≤ κ)
    (hrad : ∀ j : Fin m, ‖u_s j - u₀‖ ≤ rad) :
    ‖reconstructAffineLinearPart (fun j ↦ u_s j - u₀) (fun j ↦ P (u_s j) - P u₀)
        hlin hdim‖ ≤ Real.sqrt m * κ * (L_P : ℝ) * rad := by
  refine reconstructAffineLinearPart_norm_le hlin hdim hκ hrad fun j ↦ ?_
  simpa only [dist_eq_norm] using hP.dist_le_mul (u_s j) u₀

end SimplexConditioning

/-! ### Corollary 1: Monotonicity and convergence of the error bound -/

section CorollaryOne

/-- Antitonicity of `lipCdmErrorBound`: enlarging the sample finset `S₁ ⊆ S₂` does not increase
the error bound for fixed `P, Q, L_P, K_Q, u`. -/
theorem lipCdmErrorBound_anti {U : Type*} [NormedAddCommGroup U]
    (P Q : U → U) (L_P K_Q : ℝ) {S₁ S₂ : Finset U}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) (u : U) :
    lipCdmErrorBound P Q L_P K_Q S₂ h₂ u ≤ lipCdmErrorBound P Q L_P K_Q S₁ h₁ u := by
  rw [lipCdmErrorBound_apply, lipCdmErrorBound_apply]
  exact Finset.inf'_mono (fun w ↦ ‖P w - Q w‖ + (L_P + K_Q) * ‖w - u‖) hsub h₁

/-- Convergence of `lipCdmErrorBound` to `0` under vanishing sample residuals `δ i → 0`,
vanishing query covering radius `ε i → 0`, and uniformly bounded approximation Lipschitz constants
`K_Q i ≤ M`. -/
theorem lipCdmErrorBound_tendsto_zero {U : Type*} [NormedAddCommGroup U]
    {ι : Type*} {F : Filter ι}
    (P : U → U) (Q : ι → U → U) {L_P M : ℝ} (K_Q : ι → ℝ)
    (S : ι → Finset U) (hS : ∀ i : ι, (S i).Nonempty) (u : U)
    {δ ε : ι → ℝ}
    (hLK_nonneg : ∀ᶠ i in F, 0 ≤ L_P + K_Q i)
    (hK_bdd : ∀ᶠ i in F, K_Q i ≤ M)
    (hres : ∀ᶠ i in F, ∀ w ∈ S i, ‖P w - Q i w‖ ≤ δ i)
    (hcov : ∀ᶠ i in F, ∃ w ∈ S i, ‖w - u‖ ≤ ε i)
    (hδ_tend : Tendsto δ F (𝓝 0))
    (hε_tend : Tendsto ε F (𝓝 0)) :
    Tendsto (fun i ↦ lipCdmErrorBound P (Q i) L_P (K_Q i) (S i) (hS i) u) F (𝓝 0) := by
  have h_lower : ∀ᶠ i in F, 0 ≤ lipCdmErrorBound P (Q i) L_P (K_Q i) (S i) (hS i) u := by
    filter_upwards [hLK_nonneg] with i hLK
    exact lipCdmErrorBound_nonneg P (Q i) hLK (S i) (hS i) u
  have h_upper : ∀ᶠ i in F,
      lipCdmErrorBound P (Q i) L_P (K_Q i) (S i) (hS i) u ≤ δ i + (L_P + M) * ε i := by
    filter_upwards [hLK_nonneg, hK_bdd, hres, hcov] with i hLK hKM hw_res hw_cov
    obtain ⟨w, hwS, hw_dist⟩ := hw_cov
    have hLM_nonneg : 0 ≤ L_P + M := hLK.trans (add_le_add_right hKM L_P)
    have hmul : (L_P + K_Q i) * ‖w - u‖ ≤ (L_P + M) * ε i :=
      mul_le_mul (add_le_add_right hKM L_P) hw_dist (norm_nonneg _) hLM_nonneg
    exact (lipCdmErrorBound_le_of_mem P (Q i) L_P (K_Q i) (hS i) u hwS).trans
      (add_le_add (hw_res w hwS) hmul)
  have h_lim : Tendsto (fun i ↦ δ i + (L_P + M) * ε i) F (𝓝 0) := by
    simpa using hδ_tend.add (tendsto_const_nhds.mul hε_tend)
  exact squeeze_zero' h_lower h_upper h_lim

/-- Corollary 1 (`cor:Lip nonlin CDM convergence`): along any filter `F` where sample residuals
`δ i → 0`, query covering radii `ε i → 0`, and reconstructed linear operator norms remain uniformly
bounded `‖P_rec i‖ ≤ M`, both the error bound and actual `approxNModeCdm` error at `u` converge to
`0`. -/
theorem lipCdm_approx_tendsto_zero
    {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} {F : Filter ι} {m : ℕ}
    (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap)
    (hdim : Module.finrank ℝ U = m)
    {P : U → U} {L_P : ℝ≥0} (hP : LipschitzWith L_P P)
    (N : ι → ℕ) (U_inner U_outer : ∀ i : ι, Fin (N i) → Set U)
    (hsub : ∀ i : ι, ∀ k : Fin (N i), U_inner i k ⊆ U_outer i k)
    (hdisj : ∀ i : ι, Pairwise (Disjoint on U_inner i))
    (k : ∀ i : ι, Fin (N i)) (u : U) (hu : ∀ᶠ i in F, u ∈ U_inner i (k i))
    {x₀ : ι → X} {u₀ : ι → U} {v_dot₀ : ι → X}
    {x_s : ι → Fin m → X} {u_s : ι → Fin m → U} {v_dot_s : ι → Fin m → X}
    (haff : ∀ i : ι, AffineIndependent ℝ (Fin.cons (u₀ i) (u_s i)))
    (Q_tilde : ∀ i : ι, Fin (N i) → (U → U))
    (hQk : ∀ i : ι, Q_tilde i (k i) =
      reconstructAffineMap (u₀ i)
        (leftInverseOp sys.controlMap hg (x₀ i) (v_dot₀ i - sys.drift (x₀ i)))
        (u_s i)
        (fun j ↦ leftInverseOp sys.controlMap hg (x_s i j) (v_dot_s i j - sys.drift (x_s i j)))
        ((affineIndependent_cons_iff_linearIndependent_sub (u₀ i) (u_s i)).mp (haff i)) hdim)
    (S : ι → Finset U) (hS : ∀ i : ι, (S i).Nonempty)
    {M : ℝ} {δ ε : ι → ℝ}
    (hnorm_bdd : ∀ᶠ i in F,
      let hlin := (affineIndependent_cons_iff_linearIndependent_sub (u₀ i) (u_s i)).mp (haff i)
      let v₀ := leftInverseOp sys.controlMap hg (x₀ i) (v_dot₀ i - sys.drift (x₀ i))
      let w_s := fun j ↦
        leftInverseOp sys.controlMap hg (x_s i j) (v_dot_s i j - sys.drift (x_s i j))
      ‖reconstructAffineLinearPart (fun j ↦ u_s i j - u₀ i) (fun j ↦ w_s j - v₀) hlin hdim‖ ≤ M)
    (hres : ∀ᶠ i in F, ∀ w ∈ S i, ‖P w - Q_tilde i (k i) w‖ ≤ δ i)
    (hcov : ∀ᶠ i in F, ∃ w ∈ S i, ‖w - u‖ ≤ ε i)
    (hδ_tend : Tendsto δ F (𝓝 0))
    (hε_tend : Tendsto ε F (𝓝 0)) :
    let hlin : ∀ i : ι, LinearIndependent ℝ (fun j ↦ u_s i j - u₀ i) :=
      fun i ↦ (affineIndependent_cons_iff_linearIndependent_sub (u₀ i) (u_s i)).mp (haff i)
    let v₀ : ι → U :=
      fun i ↦ leftInverseOp sys.controlMap hg (x₀ i) (v_dot₀ i - sys.drift (x₀ i))
    let w_s : ι → Fin m → U :=
      fun i j ↦ leftInverseOp sys.controlMap hg (x_s i j) (v_dot_s i j - sys.drift (x_s i j))
    let P_rec : ι → (U →L[ℝ] U) :=
      fun i ↦ reconstructAffineLinearPart (fun j ↦ u_s i j - u₀ i) (fun j ↦ w_s i j - v₀ i)
        (hlin i) hdim
    (∀ᶠ i in F,
      approxNModeCdm (N i) (U_inner i) (U_outer i) (Q_tilde i) u =
        some (Q_tilde i (k i) u)) ∧
    Tendsto (fun i ↦
      lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u) F (𝓝 0) ∧
    Tendsto (fun i ↦ ‖P u - Q_tilde i (k i) u‖) F (𝓝 0) := by
  intro hlin v₀ w_s P_rec
  have hLK_nonneg : ∀ᶠ i in F, 0 ≤ (L_P : ℝ) + ‖P_rec i‖ :=
    Eventually.of_forall fun i ↦ add_nonneg L_P.coe_nonneg (norm_nonneg _)
  have h_eval : ∀ᶠ i in F,
      approxNModeCdm (N i) (U_inner i) (U_outer i) (Q_tilde i) u =
        some (Q_tilde i (k i) u) := by
    filter_upwards [hu] with i hui
    exact approxNModeCdm_of_mem_inner (Q_tilde i) (hsub i (k i)) (hdisj i) hui
  have h_bound_tend :
      Tendsto (fun i ↦ lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u)
        F (𝓝 0) :=
    lipCdmErrorBound_tendsto_zero P (fun i ↦ Q_tilde i (k i)) (fun i ↦ ‖P_rec i‖)
      S hS u hLK_nonneg hnorm_bdd hres hcov hδ_tend hε_tend
  have h_err_le : ∀ i : ι,
      ‖P u - Q_tilde i (k i) u‖ ≤
        lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u := by
    intro i
    rw [hQk i]
    refine affineApprox_lip_error_le hP (reconstructAffineOffset (u₀ i) (v₀ i) (P_rec i))
      (P_rec i) (fun z ↦ ?_) (S i) (hS i) u
    exact reconstructAffineMap_def (u₀ i) (v₀ i) (u_s i) (w_s i) (hlin i) hdim z
  refine ⟨h_eval, h_bound_tend, ?_⟩
  exact squeeze_zero (fun i ↦ norm_nonneg _) h_err_le h_bound_tend

/-- Corollary 1 under scale-invariant simplex conditioning: when `u₀ i ∈ S i` approaches `u` at
rate `ε i → 0`, `‖u_s i j - u₀ i‖ ≤ rad i`, and `‖(colSynthesisEquiv (hlin i) hdim).symm‖ *
rad i ≤ κ₀`, the reconstructed linear operator norms satisfy `‖P_rec i‖ ≤ √m * κ₀ * L_P` and
the approximation error converges to `0`. -/
theorem lipCdm_approx_tendsto_zero_of_simplex
    {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} {F : Filter ι} {m : ℕ}
    (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap)
    (hdim : Module.finrank ℝ U = m)
    {P : U → U} {L_P : ℝ≥0} (hP : LipschitzWith L_P P)
    (N : ι → ℕ) (U_inner U_outer : ∀ i : ι, Fin (N i) → Set U)
    (hsub : ∀ i : ι, ∀ k : Fin (N i), U_inner i k ⊆ U_outer i k)
    (hdisj : ∀ i : ι, Pairwise (Disjoint on U_inner i))
    (k : ∀ i : ι, Fin (N i)) (u : U) (hu : ∀ᶠ i in F, u ∈ U_inner i (k i))
    {x₀ : ι → X} {u₀ : ι → U} {v_dot₀ : ι → X}
    {x_s : ι → Fin m → X} {u_s : ι → Fin m → U} {v_dot_s : ι → Fin m → X}
    (hvel₀ : ∀ i : ι, v_dot₀ i = sys.degradedVel 1 P (x₀ i) (u₀ i))
    (hvel_s : ∀ i : ι, ∀ j : Fin m, v_dot_s i j = sys.degradedVel 1 P (x_s i j) (u_s i j))
    (haff : ∀ i : ι, AffineIndependent ℝ (Fin.cons (u₀ i) (u_s i)))
    (Q_tilde : ∀ i : ι, Fin (N i) → (U → U))
    (hQk : ∀ i : ι, Q_tilde i (k i) =
      reconstructAffineMap (u₀ i)
        (leftInverseOp sys.controlMap hg (x₀ i) (v_dot₀ i - sys.drift (x₀ i)))
        (u_s i)
        (fun j ↦ leftInverseOp sys.controlMap hg (x_s i j) (v_dot_s i j - sys.drift (x_s i j)))
        ((affineIndependent_cons_iff_linearIndependent_sub (u₀ i) (u_s i)).mp (haff i)) hdim)
    (S : ι → Finset U) (hS : ∀ i : ι, (S i).Nonempty)
    (hu₀_mem : ∀ᶠ i in F, u₀ i ∈ S i)
    {κ₀ : ℝ} {rad ε : ι → ℝ}
    (hrad : ∀ᶠ i in F, ∀ j : Fin m, ‖u_s i j - u₀ i‖ ≤ rad i)
    (hκ : ∀ᶠ i in F,
      let hlin := (affineIndependent_cons_iff_linearIndependent_sub (u₀ i) (u_s i)).mp (haff i)
      ‖((colSynthesisEquiv hlin hdim).symm : U →L[ℝ] EuclideanSpace ℝ (Fin m))‖ * rad i ≤ κ₀)
    (hcov : ∀ᶠ i in F, ‖u₀ i - u‖ ≤ ε i)
    (hε_tend : Tendsto ε F (𝓝 0)) :
    let hlin : ∀ i : ι, LinearIndependent ℝ (fun j ↦ u_s i j - u₀ i) :=
      fun i ↦ (affineIndependent_cons_iff_linearIndependent_sub (u₀ i) (u_s i)).mp (haff i)
    let v₀ : ι → U :=
      fun i ↦ leftInverseOp sys.controlMap hg (x₀ i) (v_dot₀ i - sys.drift (x₀ i))
    let w_s : ι → Fin m → U :=
      fun i j ↦ leftInverseOp sys.controlMap hg (x_s i j) (v_dot_s i j - sys.drift (x_s i j))
    let P_rec : ι → (U →L[ℝ] U) :=
      fun i ↦ reconstructAffineLinearPart (fun j ↦ u_s i j - u₀ i) (fun j ↦ w_s i j - v₀ i)
        (hlin i) hdim
    (∀ᶠ i in F,
      approxNModeCdm (N i) (U_inner i) (U_outer i) (Q_tilde i) u =
        some (Q_tilde i (k i) u)) ∧
    Tendsto (fun i ↦
      lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u) F (𝓝 0) ∧
    Tendsto (fun i ↦ ‖P u - Q_tilde i (k i) u‖) F (𝓝 0) := by
  intro hlin v₀ w_s P_rec
  have hv₀_eq : ∀ i : ι, v₀ i = P (u₀ i) := fun i ↦ recoverDegradedInput sys hg (hvel₀ i)
  have hws_eq : ∀ i : ι, ∀ j : Fin m, w_s i j = P (u_s i j) := fun i j ↦
    recoverDegradedInput sys hg (hvel_s i j)
  have hnorm_bdd : ∀ᶠ i in F, ‖P_rec i‖ ≤ Real.sqrt m * κ₀ * (L_P : ℝ) := by
    filter_upwards [hrad, hκ] with i hradi hκi
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hcol0 : colSynthesisOp (fun j : Fin m ↦ w_s i j - v₀ i) = 0 := by
        ext c
        simp [colSynthesisOp_def, hm0]
      dsimp [P_rec]
      rw [reconstructAffineLinearPart_eq_comp_symm, hcol0, ContinuousLinearMap.zero_comp,
        norm_zero, hm0]
      simp
    · let j₀ : Fin m := ⟨0, hmpos⟩
      have hd₀_pos : 0 < ‖u_s i j₀ - u₀ i‖ := norm_pos_iff.mpr ((hlin i).ne_zero j₀)
      have hrad_pos : 0 < rad i := lt_of_lt_of_le hd₀_pos (hradi j₀)
      have hκ_div :
          ‖((colSynthesisEquiv (hlin i) hdim).symm : U →L[ℝ] EuclideanSpace ℝ (Fin m))‖ ≤
            κ₀ / rad i :=
        (le_div_iff₀ hrad_pos).mpr hκi
      have h_est :
          ‖P_rec i‖ ≤ Real.sqrt m * (κ₀ / rad i) * (L_P : ℝ) * rad i := by
        dsimp [P_rec]
        have h_ws_rw :
            (fun j : Fin m ↦ w_s i j - v₀ i) = (fun j : Fin m ↦ P (u_s i j) - P (u₀ i)) :=
          funext fun j ↦ by rw [hws_eq i j, hv₀_eq i]
        rw [h_ws_rw]
        exact reconstructAffineMap_linearPart_norm_le hP (hlin i) hdim hκ_div hradi
      calc
        ‖P_rec i‖ ≤ Real.sqrt m * (κ₀ / rad i) * (L_P : ℝ) * rad i := h_est
        _ = Real.sqrt m * κ₀ * (L_P : ℝ) := by
          field_simp [hrad_pos.ne']
  have hres0 : ∀ᶠ i in F,
      ∀ w ∈ ({u₀ i} : Finset U), ‖P w - Q_tilde i (k i) w‖ ≤ (0 : ℝ) := by
    refine Eventually.of_forall fun i w hw ↦ ?_
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [hQk i, reconstructAffineMap_anchor]
    change ‖P (u₀ i) - v₀ i‖ ≤ 0
    rw [hv₀_eq i, sub_self, norm_zero]
  have hcov0 : ∀ᶠ i in F, ∃ w ∈ ({u₀ i} : Finset U), ‖w - u‖ ≤ ε i := by
    filter_upwards [hcov] with i hi
    exact ⟨u₀ i, Finset.mem_singleton_self _, hi⟩
  have h_sing_tend :
      Tendsto (fun i ↦
        lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ {u₀ i}
          (Finset.singleton_nonempty _) u) F (𝓝 0) :=
    lipCdmErrorBound_tendsto_zero P (fun i ↦ Q_tilde i (k i)) (fun i ↦ ‖P_rec i‖)
      (fun i ↦ {u₀ i}) (fun _ ↦ Finset.singleton_nonempty _) u
      (Eventually.of_forall fun i ↦ add_nonneg L_P.coe_nonneg (norm_nonneg _))
      hnorm_bdd hres0 hcov0 tendsto_const_nhds hε_tend
  have h_lower : ∀ᶠ i in F,
      0 ≤ lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u :=
    Eventually.of_forall fun i ↦
      lipCdmErrorBound_nonneg P (Q_tilde i (k i))
        (add_nonneg L_P.coe_nonneg (norm_nonneg _)) (S i) (hS i) u
  have h_le_sing : ∀ᶠ i in F,
      lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u ≤
        lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ {u₀ i}
          (Finset.singleton_nonempty _) u := by
    filter_upwards [hu₀_mem] with i hui
    exact lipCdmErrorBound_anti P (Q_tilde i (k i)) L_P ‖P_rec i‖
      (Finset.singleton_nonempty _) (hS i) (Finset.singleton_subset_iff.mpr hui) u
  have h_bound_tend :
      Tendsto (fun i ↦ lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u)
        F (𝓝 0) :=
    squeeze_zero' h_lower h_le_sing h_sing_tend
  have h_eval : ∀ᶠ i in F,
      approxNModeCdm (N i) (U_inner i) (U_outer i) (Q_tilde i) u =
        some (Q_tilde i (k i) u) := by
    filter_upwards [hu] with i hui
    exact approxNModeCdm_of_mem_inner (Q_tilde i) (hsub i (k i)) (hdisj i) hui
  have h_err_le : ∀ i : ι,
      ‖P u - Q_tilde i (k i) u‖ ≤
        lipCdmErrorBound P (Q_tilde i (k i)) L_P ‖P_rec i‖ (S i) (hS i) u := by
    intro i
    rw [hQk i]
    refine affineApprox_lip_error_le hP (reconstructAffineOffset (u₀ i) (v₀ i) (P_rec i))
      (P_rec i) (fun z ↦ ?_) (S i) (hS i) u
    exact reconstructAffineMap_def (u₀ i) (v₀ i) (u_s i) (w_s i) (hlin i) hdim z
  exact ⟨h_eval, h_bound_tend, squeeze_zero (fun i ↦ norm_nonneg _) h_err_le h_bound_tend⟩

end CorollaryOne

/-! ### Sharpness and counterexamples -/

section Counterexamples

private lemma real_fin1_linearIndependent_sub {f : Fin 1 → ℝ} (hf : f 0 ≠ 0) :
    LinearIndependent ℝ f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
    mul_eq_zero] at hg
  exact hg.resolve_right hf

/-- Counterexample refuting Eq. (13) without `‖P_lin‖`: on `ℝ`, the `1`-Lipschitz map
`P u = if u ≤ 1/4 then -u else u - 1/2` is exactly interpolated at `S = {0, 1}` by the
reconstructed affine map `Q u = u / 2` (`‖P 0 - Q 0‖ = ‖P 1 - Q 1‖ = 0`), yet at `u = 1/4 ∈
Icc 0 1`, `‖P (1/4) - Q (1/4)‖ = 3/8 > 1/4 = lipCdmErrorBound P Q 1 0 S _ (1/4)`. -/
theorem thm2_literal_bound_false :
    let P : ℝ → ℝ := fun u ↦ if u ≤ 1 / 4 then -u else u - 1 / 2
    let u₀ : ℝ := 0
    let u_s : Fin 1 → ℝ := fun _ ↦ 1
    let S : Finset ℝ := {0, 1}
    have hS : S.Nonempty := ⟨0, Finset.mem_insert_self 0 {1}⟩
    ∃ (hlin : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s j - u₀)),
      let Q := reconstructAffineMap u₀ (P u₀) u_s (fun j ↦ P (u_s j)) hlin
        (Module.finrank_self ℝ)
      LipschitzWith 1 P ∧
        (∀ z : ℝ, Q z = z / 2) ∧
        ‖P 0 - Q 0‖ = 0 ∧ ‖P 1 - Q 1‖ = 0 ∧
        (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        ‖P (1 / 4) - Q (1 / 4)‖ = 3 / 8 ∧
        lipCdmErrorBound P Q 1 0 S hS (1 / 4) = 1 / 4 ∧
        ¬ (‖P (1 / 4) - Q (1 / 4)‖ ≤ lipCdmErrorBound P Q 1 0 S hS (1 / 4)) := by
  intro P u₀ u_s S hS
  have hlin : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s j - u₀) :=
    real_fin1_linearIndependent_sub (by norm_num [u_s, u₀])
  let Q := reconstructAffineMap u₀ (P u₀) u_s (fun j ↦ P (u_s j)) hlin (Module.finrank_self ℝ)
  have hP_abs : ∀ u : ℝ, P u = |u - 1 / 4| - 1 / 4 := by
    intro u
    dsimp [P]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
      ring
  have hLip : LipschitzWith 1 P := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, hP_abs x, hP_abs y,
      sub_sub_sub_cancel_right]
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1 / 4) (y - 1 / 4)
  have hQ_eq : ∀ z : ℝ, Q z = z / 2 := by
    let P_true : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hv₀ : P u₀ = (0 : ℝ) + P_true u₀ := by
      dsimp [P, P_true, u₀]
      norm_num
    have hws : ∀ j : Fin 1, P (u_s j) = (0 : ℝ) + P_true (u_s j) := fun j ↦ by
      dsimp [P, P_true, u_s]
      norm_num
    have hrec :=
      (reconstructAffineMap_eq_true_affine P_true hlin (Module.finrank_self ℝ) hv₀ hws).2.2
    intro z
    rw [show Q z = reconstructAffineMap u₀ (P u₀) u_s (fun j ↦ P (u_s j)) hlin
      (Module.finrank_self ℝ) z from rfl, hrec z, zero_add]
    simp [P_true, div_eq_mul_inv, mul_comm]
  have h0 : ‖P 0 - Q 0‖ = 0 := by
    rw [hQ_eq 0, hP_abs 0]
    norm_num
  have h1 : ‖P 1 - Q 1‖ = 0 := by
    rw [hQ_eq 1, hP_abs 1]
    norm_num
  have hmem : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have herr : ‖P (1 / 4) - Q (1 / 4)‖ = 3 / 8 := by
    rw [hQ_eq (1 / 4), hP_abs (1 / 4)]
    norm_num
  have hlit : lipCdmErrorBound P Q 1 0 S hS (1 / 4) = 1 / 4 := by
    apply le_antisymm
    · refine (lipCdmErrorBound_le_of_mem P Q 1 0 hS (1 / 4)
        (Finset.mem_insert_self 0 {1})).trans_eq ?_
      rw [h0]
      norm_num
    · rw [lipCdmErrorBound_apply, Finset.le_inf'_iff]
      intro w hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rw [h0]
        norm_num
      · rw [h1]
        norm_num
  refine ⟨hlin, hLip, hQ_eq, h0, h1, hmem, herr, hlit, ?_⟩
  rw [herr, hlit]
  norm_num

/-- Counterexample refuting Corollary 1 without simplex conditioning: on `EuclideanSpace ℝ (Fin 2)`,
shrinking clusters of diameter `δ n = 1 / (n + 2) → 0` with simplices `u₀ = 0`, `u₁ = (δ n, 0)`,
`u₂ = (δ n / 2, δ n ^ 2)` and `1`-Lipschitz `P n` yield reconstructed maps `Q n` whose error at
`u_q n = (0, δ n) ∈ closedBall (u₀ n) (δ n)` satisfies `‖P n (u_q n) - Q n (u_q n)‖ = 1/2 ≥ 1/4`,
so the approximation error does not converge to `0`. -/
theorem cor1_unbounded_simplex_false :
    let E := EuclideanSpace ℝ (Fin 2)
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let u₀ : ℕ → E := fun _ ↦ 0
    let u_s : ℕ → Fin 2 → E :=
      fun n ↦ ![WithLp.toLp 2 ![δ n, 0], WithLp.toLp 2 ![δ n / 2, δ n ^ 2]]
    let P : ℕ → E → E :=
      fun n x ↦ WithLp.toLp 2 ![δ n / 2 - |x 0 - δ n / 2|, 0]
    let u_q : ℕ → E := fun n ↦ WithLp.toLp 2 ![0, δ n]
    Tendsto δ atTop (𝓝 0) ∧
      ∃ (hlin : ∀ n : ℕ, LinearIndependent ℝ (fun j : Fin 2 ↦ u_s n j - u₀ n)),
        let Q : ℕ → E → E := fun n ↦
          reconstructAffineMap (u₀ n) (P n (u₀ n)) (u_s n) (fun j ↦ P n (u_s n j))
            (hlin n) finrank_euclideanSpace_fin
        (∀ n : ℕ,
          LipschitzWith 1 (P n) ∧
            AffineIndependent ℝ (Fin.cons (u₀ n) (u_s n)) ∧
            (u_s n 0 ∈ closedBall (u₀ n) (δ n)) ∧
            (u_s n 1 ∈ closedBall (u₀ n) (δ n)) ∧
            (‖u_s n 0 - u_s n 1‖ ≤ δ n) ∧
            (u_q n ∈ closedBall (u₀ n) (δ n)) ∧
            (1 / 4 : ℝ) ≤ ‖P n (u_q n) - Q n (u_q n)‖) ∧
          ¬ Tendsto (fun k ↦ ‖P k (u_q k) - Q k (u_q k)‖) atTop (𝓝 0) := by
  intro E δ u₀ u_s P u_q
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlin_all : ∀ n : ℕ, LinearIndependent ℝ (fun j : Fin 2 ↦ u_s n j - u₀ n) := by
    intro n
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hδpos : 0 < δ n := by positivity
    have h0_val := congrArg (fun x : E ↦ x 0) hc
    have h1_val := congrArg (fun x : E ↦ x 1) hc
    simp only [Fin.sum_univ_two, u₀, sub_zero, PiLp.zero_apply, u_s, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0_val h1_val
    change c 0 * δ n + c 1 * (δ n / 2) = 0 at h0_val
    change c 0 * 0 + c 1 * δ n ^ 2 = 0 at h1_val
    have hc1_eq : c 1 = 0 := by
      rw [mul_zero, zero_add, mul_eq_zero] at h1_val
      exact h1_val.resolve_right (pow_ne_zero 2 hδpos.ne')
    fin_cases j
    · rw [hc1_eq, zero_mul, add_zero, mul_eq_zero] at h0_val
      exact h0_val.resolve_right hδpos.ne'
    · exact hc1_eq
  have hP_lip : ∀ n : ℕ, LipschitzWith 1 (P n) := by
    intro n
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    have h0 : ‖(P n x - P n y) 0‖ = |(|y 0 - δ n / 2| - |x 0 - δ n / 2|)| := by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      have hsub :
          P n x 0 - P n y 0 = |y 0 - δ n / 2| - |x 0 - δ n / 2| := by
        change (δ n / 2 - |x 0 - δ n / 2|) - (δ n / 2 - |y 0 - δ n / 2|) =
          |y 0 - δ n / 2| - |x 0 - δ n / 2|
        ring
      rw [hsub]
    have h1 : ‖(P n x - P n y) 1‖ = 0 := by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      change |(0 : ℝ) - 0| = 0
      simp
    rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (abs_nonneg _)]
    have hlip1 : |(|y 0 - δ n / 2| - |x 0 - δ n / 2|)| ≤ |x 0 - y 0| := by
      simpa [sub_sub_sub_cancel_right, abs_sub_comm] using
        abs_abs_sub_abs_le_abs_sub (y 0 - δ n / 2) (x 0 - δ n / 2)
    have hlip2 : |x 0 - y 0| ≤ ‖x - y‖ := by
      have h := PiLp.norm_apply_le (x - y) 0
      rwa [Real.norm_eq_abs, PiLp.sub_apply] at h
    exact hlip1.trans hlip2
  have herr_exact : ∀ n : ℕ,
      ‖P n (u_q n) - reconstructAffineMap (u₀ n) (P n (u₀ n)) (u_s n)
        (fun j ↦ P n (u_s n j)) (hlin_all n) finrank_euclideanSpace_fin (u_q n)‖ = 1 / 2 := by
    intro n
    have hδpos : 0 < δ n := by positivity
    let P_lin : E →L[ℝ] E :=
      (1 / (2 * δ n) : ℝ) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (WithLp.toLp 2 ![1, 0]))
    have hP_lin_apply : ∀ z : E, P_lin z = WithLp.toLp 2 ![z 1 / (2 * δ n), 0] := by
      intro z
      ext i
      dsimp [P_lin]
      rw [smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) z) = z 1 from rfl]
      fin_cases i
      · simp [div_eq_mul_inv]
        ring
      · simp
    have hv₀ : P n (u₀ n) = (0 : E) + P_lin (u₀ n) := by
      ext i
      fin_cases i
      · simp [P, u₀, hP_lin_apply, abs_of_neg (neg_lt_zero.mpr (half_pos hδpos))]
      · simp [P, u₀, hP_lin_apply]
    have hws : ∀ j : Fin 2, P n (u_s n j) = (0 : E) + P_lin (u_s n j) := by
      intro j
      fin_cases j
      · ext i
        fin_cases i
        · simp only [P, u_s, hP_lin_apply, zero_add]
          change δ n / 2 - |δ n - δ n / 2| = 0 / (2 * δ n)
          rw [show δ n - δ n / 2 = δ n / 2 from by ring, abs_of_pos (half_pos hδpos)]
          ring
        · simp [P, u_s, hP_lin_apply]
      · ext i
        fin_cases i
        · simp [P, u_s, hP_lin_apply]
          field_simp [hδpos.ne']
        · simp [P, u_s, hP_lin_apply]
    have hrec := (reconstructAffineMap_eq_true_affine P_lin (hlin_all n)
      finrank_euclideanSpace_fin hv₀ hws).2.2
    have hQ_uq : reconstructAffineMap (u₀ n) (P n (u₀ n)) (u_s n) (fun j ↦ P n (u_s n j))
        (hlin_all n) finrank_euclideanSpace_fin (u_q n) = WithLp.toLp 2 ![1 / 2, 0] := by
      rw [hrec (u_q n), zero_add, hP_lin_apply]
      ext i
      fin_cases i
      · simp [u_q]
        field_simp [hδpos.ne']
      · simp [u_q]
    have hP_uq : P n (u_q n) = 0 := by
      ext i
      fin_cases i
      · simp [P, u_q, abs_of_neg (neg_lt_zero.mpr (half_pos hδpos))]
      · simp [P, u_q]
    rw [hQ_uq, hP_uq, zero_sub, norm_neg, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  refine ⟨hδ_tend, hlin_all, fun n ↦ ?_, ?_⟩
  · have hδpos : 0 < δ n := by positivity
    have hδhalf : δ n ≤ 1 / 2 := by
      dsimp [δ]
      rw [one_div_le_one_div (by positivity) zero_lt_two]
      linarith
    have haff : AffineIndependent ℝ (Fin.cons (u₀ n) (u_s n)) :=
      (affineIndependent_cons_iff_linearIndependent_sub (u₀ n) (u_s n)).mpr (hlin_all n)
    have hu₁_ball : u_s n 0 ∈ closedBall (u₀ n) (δ n) := by
      rw [mem_closedBall, dist_eq_norm]
      dsimp [u₀]
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp only [u_s, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hδpos]
    have hu₂_sq : (δ n / 2) ^ 2 + (δ n ^ 2) ^ 2 ≤ δ n ^ 2 := by
      have hsq_le : δ n ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (δ n)]
    have hu₂_ball : u_s n 1 ∈ closedBall (u₀ n) (δ n) := by
      rw [mem_closedBall, dist_eq_norm]
      dsimp [u₀]
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖(u_s n 1) 0‖ ^ 2 + ‖(u_s n 1) 1‖ ^ 2) ≤ δ n
      have h0 : ‖(u_s n 1) 0‖ ^ 2 = (δ n / 2) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      have h1 : ‖(u_s n 1) 1‖ ^ 2 = (δ n ^ 2) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      rw [h0, h1]
      exact Real.sqrt_le_iff.mpr ⟨hδpos.le, hu₂_sq⟩
    have hu₁₂ : ‖u_s n 0 - u_s n 1‖ ≤ δ n := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ‖(u_s n 0 - u_s n 1) 0‖ ^ 2 = (δ n / 2) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        change (δ n - δ n / 2) ^ 2 = (δ n / 2) ^ 2
        ring
      have h1 : ‖(u_s n 0 - u_s n 1) 1‖ ^ 2 = (δ n ^ 2) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        change ((0 : ℝ) - δ n ^ 2) ^ 2 = (δ n ^ 2) ^ 2
        ring
      rw [h0, h1]
      exact Real.sqrt_le_iff.mpr ⟨hδpos.le, hu₂_sq⟩
    have huq_ball : u_q n ∈ closedBall (u₀ n) (δ n) := by
      rw [mem_closedBall, dist_eq_norm]
      dsimp [u₀]
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp only [u_q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hδpos]
    have herr_ge : (1 / 4 : ℝ) ≤
        ‖P n (u_q n) - reconstructAffineMap (u₀ n) (P n (u₀ n)) (u_s n) (fun j ↦ P n (u_s n j))
          (hlin_all n) finrank_euclideanSpace_fin (u_q n)‖ := by
      rw [herr_exact n]
      norm_num
    exact ⟨hP_lip n, haff, hu₁_ball, hu₂_ball, hu₁₂, huq_ball, herr_ge⟩
  · intro htend
    have hle : (1 / 2 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ (herr_exact k).ge
    norm_num at hle

/-- Counterexample refuting Corollary 1 without query covering: on `ℝ`, for `1`-Lipschitz
`P u = |u|`, `n + 2 → ∞` distinct zero-residual samples all lying in `Icc (-1) 0` yield the fixed
reconstructed map `Q z = -z`, leaving error `‖P 1 - Q 1‖ = 2` and `lipCdmErrorBound = 2` at the
uncovered query `u = 1`. -/
theorem cor1_noncovering_limit_false :
    let P : ℝ → ℝ := fun u ↦ |u|
    let u₀ : ℝ := 0
    let u_s : Fin 1 → ℝ := fun _ ↦ -1
    let S : ℕ → Finset ℝ := fun n ↦
      (Finset.univ : Finset (Fin (n + 2))).image
        (fun k : Fin (n + 2) ↦ -((k : ℝ) / ((n : ℝ) + 1)))
    ∃ (hlin : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s j - u₀)),
      let Q := reconstructAffineMap u₀ (P u₀) u_s (fun j ↦ P (u_s j)) hlin
        (Module.finrank_self ℝ)
      let P_rec := reconstructAffineLinearPart (fun j ↦ u_s j - u₀)
        (fun j ↦ P (u_s j) - P u₀) hlin (Module.finrank_self ℝ)
      LipschitzWith 1 P ∧
        (∀ n : ℕ, (S n).card = n + 2) ∧
        Tendsto (fun n ↦ (S n).card) atTop atTop ∧
        (∀ n : ℕ, ∀ w ∈ S n, w ∈ Icc (-1 : ℝ) 0 ∧ ‖P w - Q w‖ = 0) ∧
        ‖P 1 - Q 1‖ = 2 ∧
        ∀ n : ℕ, ∀ hS : (S n).Nonempty,
          lipCdmErrorBound P Q 1 ‖P_rec‖ (S n) hS 1 = 2 := by
  intro P u₀ u_s S
  have hlin : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s j - u₀) :=
    real_fin1_linearIndependent_sub (by norm_num [u_s, u₀])
  let Q := reconstructAffineMap u₀ (P u₀) u_s (fun j ↦ P (u_s j)) hlin (Module.finrank_self ℝ)
  let P_rec := reconstructAffineLinearPart (fun j ↦ u_s j - u₀) (fun j ↦ P (u_s j) - P u₀)
    hlin (Module.finrank_self ℝ)
  have hLip : LipschitzWith 1 P := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [P, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have hQ_eq : (P_rec = -ContinuousLinearMap.id ℝ ℝ) ∧ (∀ z : ℝ, Q z = -z) := by
    have hv₀ : P u₀ = (0 : ℝ) + (-ContinuousLinearMap.id ℝ ℝ) u₀ := by
      simp [P, u₀]
    have hws : ∀ j : Fin 1, P (u_s j) = (0 : ℝ) + (-ContinuousLinearMap.id ℝ ℝ) (u_s j) := by
      intro j
      simp [P, u_s]
    have hrec := reconstructAffineMap_eq_true_affine (-ContinuousLinearMap.id ℝ ℝ) hlin
      (Module.finrank_self ℝ) hv₀ hws
    exact ⟨hrec.1, fun z ↦ by simpa [Q] using hrec.2.2 z⟩
  have hcard : ∀ n : ℕ, (S n).card = n + 2 := by
    intro n
    have hinj : Function.Injective (fun k : Fin (n + 2) ↦ -((k : ℝ) / ((n : ℝ) + 1))) := by
      intro a b hab
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : ((a : ℝ) / ((n : ℝ) + 1)) = ((b : ℝ) / ((n : ℝ) + 1)) := neg_inj.mp hab
      have hnat : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpos.ne').mp hdiv
      exact Fin.ext (Nat.cast_injective hnat)
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  have htend_card : Tendsto (fun n ↦ (S n).card) atTop atTop := by
    simp_rw [hcard]
    exact Filter.tendsto_add_atTop_nat 2
  have hsamples : ∀ n : ℕ, ∀ w ∈ S n, w ∈ Icc (-1 : ℝ) 0 ∧ ‖P w - Q w‖ = 0 := by
    intro n w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk_le : (k : ℝ) ≤ (n : ℝ) + 1 := by
      have hk : k.1 ≤ n + 1 := Nat.lt_succ_iff.mp k.2
      exact_mod_cast hk
    have hk_div_nonneg : 0 ≤ (k : ℝ) / ((n : ℝ) + 1) :=
      div_nonneg (Nat.cast_nonneg k.1) hpos.le
    have hk_div_le : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr hk_le
    have hw_mem : -((k : ℝ) / ((n : ℝ) + 1)) ∈ Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hres : ‖P (-((k : ℝ) / ((n : ℝ) + 1))) - Q (-((k : ℝ) / ((n : ℝ) + 1)))‖ = 0 := by
      rw [hQ_eq.2]
      simp only [P, abs_of_nonpos hw_mem.2, sub_self, norm_zero]
    exact ⟨hw_mem, hres⟩
  have herr1 : ‖P 1 - Q 1‖ = 2 := by
    rw [hQ_eq.2]
    norm_num [P]
  have hP_norm : ‖P_rec‖ = 1 := by
    rw [hQ_eq.1, norm_neg, ContinuousLinearMap.norm_id]
  refine ⟨hlin, hLip, hcard, htend_card, hsamples, herr1, fun n hS ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ S n := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ (0 : Fin (n + 2)), ?_⟩
    simp
  apply le_antisymm
  · refine (lipCdmErrorBound_le_of_mem P Q 1 ‖P_rec‖ hS 1 h0_mem).trans_eq ?_
    rw [hP_norm, (hsamples n 0 h0_mem).2]
    norm_num
  · rw [lipCdmErrorBound_apply, Finset.le_inf'_iff]
    intro w hw
    have hw_mem := (hsamples n w hw).1
    rw [(hsamples n w hw).2, hP_norm, zero_add, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [hw_mem.2])]
    linarith [hw_mem.2]

/-- Counterexample refuting Lemma 2 without positive inner radius `r_min > 0`: on `ℝ`,
`U = {0}` is compact star-shaped at `0` with `1`-Lipschitz MGF `ϱ ≡ 0`, and for every `ε > 0`,
`S_out ε = {-ε}` is an exterior `ε`-net of `{ϱ l • l | l ∈ sphere 0 1} = {0}`, yet
`2 ≤ Metric.hausdorffDist U (outerApproxSet 1 (S_out ε))`. -/
theorem lm2_missing_rmin_false :
    let U : Set ℝ := {0}
    let ϱ : ℝ → ℝ := fun _ ↦ 0
    IsStarShapedWithMGF U 0 ϱ ∧ HasLipRadialMGF ϱ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        let S_out : Finset ℝ := {-ε}
        (∀ u ∈ S_out, u ∉ U) ∧
        (∀ l ∈ sphere (0 : ℝ) 1, ∃ u ∈ S_out, ‖u - ϱ l • l‖ ≤ ε) ∧
        (2 : ℝ) ≤ Metric.hausdorffDist U (outerApproxSet 1 S_out) := by
  intro U ϱ
  have hStar : IsStarShapedWithMGF U 0 ϱ := by
    refine ⟨isClosed_singleton, isCompact_singleton, rfl, fun _ _ ↦ le_rfl, ?_⟩
    ext x
    rw [mem_starSegmentUnion_iff]
    constructor
    · intro hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by simp, left_mem_segment ℝ 0 _⟩
    · rintro ⟨l, -, hx⟩
      simp only [ϱ, zero_smul, add_zero, segment_same] at hx
      exact hx
  have hLip : HasLipRadialMGF ϱ 1 := ⟨zero_le_one, fun _ _ _ _ ↦ by simp [ϱ]⟩
  refine ⟨hStar, hLip, fun ε hε ↦ ?_⟩
  intro S_out
  have hout : ∀ u ∈ S_out, u ∉ U := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    simp [U, hε.ne']
  have hcov : ∀ l ∈ sphere (0 : ℝ) 1, ∃ u ∈ S_out, ‖u - ϱ l • l‖ ≤ ε := by
    intro l _
    refine ⟨-ε, Finset.mem_singleton_self _, ?_⟩
    simp [ϱ, Real.norm_eq_abs, abs_of_pos hε]
  have heps_norm : ‖-ε‖ = ε := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos hε]
  have hdir_eps : ‖-ε‖⁻¹ • (-ε) = (-1 : ℝ) := by
    rw [heps_norm, smul_eq_mul]
    field_simp [hε.ne']
  have h2_mem : (2 : ℝ) ∈ outerApproxSet 1 S_out := by
    rw [mem_outerApproxSet_iff]
    refine Or.inr fun u hu ↦ ?_
    rw [Finset.mem_singleton] at hu
    subst hu
    rw [outerRadialBound_def]
    have hdir2 : ‖(2 : ℝ)‖⁻¹ • (2 : ℝ) = (1 : ℝ) := by norm_num
    rw [hdir2, hdir_eps, heps_norm]
    norm_num
    linarith
  have hbdd : Bornology.IsBounded (outerApproxSet 1 S_out) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨ε + 2, fun x hx ↦ ?_⟩
    rw [mem_outerApproxSet_iff] at hx
    rcases hx with rfl | hall
    · rw [norm_zero]
      linarith
    · have hle := hall (-ε) (Finset.mem_singleton_self _)
      rw [outerRadialBound_def, hdir_eps, heps_norm, one_mul] at hle
      have hx_dir : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have htri : ‖‖x‖⁻¹ • x - (-1 : ℝ)‖ ≤ 2 := by
        calc
          ‖‖x‖⁻¹ • x - (-1 : ℝ)‖ ≤ ‖‖x‖⁻¹ • x‖ + ‖(-1 : ℝ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by simpa using add_le_add_right hx_dir 1
          _ = 2 := one_add_one_eq_two
      linarith
  have hne_top : Metric.hausdorffEDist (outerApproxSet 1 S_out) U ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨2, h2_mem⟩ ⟨0, rfl⟩ hbdd
      Bornology.isBounded_singleton
  have hinf2 : (2 : ℝ) ≤ Metric.infDist (2 : ℝ) U := by
    simp [U, Metric.infDist_singleton]
  refine ⟨hout, hcov, ?_⟩
  rw [Metric.hausdorffDist_comm]
  exact hinf2.trans (Metric.infDist_le_hausdorffDist_of_mem h2_mem hne_top)

end Counterexamples

end Papers.arxiv_2310_15132
