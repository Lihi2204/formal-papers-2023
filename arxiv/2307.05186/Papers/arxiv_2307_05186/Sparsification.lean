module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05186.PolynomialComplexity
public import Papers.arxiv_2307_05186.RegularizedLaplacian

/-!
# Sparsification of the Regularized Normal Matrix

Formalization of Section 5 (, lines 997–1173) of `arXiv:2307.05186v1`:

1. **Optimal basis partition, Assumption 2, threshold truncation, and sparsified normal matrix**:
   `optimalBasicSet`, `optimalNonbasicSet`, `disjoint_optimalBasicSet_optimalNonbasicSet`,
   `IsAsymptoticSplitting` (Assumption 2, ), `regDiag_basic_bounds`,
   `regDiag_nonbasic_le`, `truncThreshold`, `sparsifiedRegWeights`, `sparsifiedRegDiag`,
   `sparsifiedNormalMatrix`, weighted-Laplacian
   representation, unconditional positive definiteness and strict row diagonal dominance, and
   support identification `sparsifiedSupport_eq_optimalBasicSet` (Remark, lines 1054–1064).
2. **Truncation operator-norm error (Theorem 6, )**:
   `truncErrorWeights`, `regNormalMatrix_sub_sparsifiedNormalMatrix`, and
   `l2_opNorm_regNormalMatrix_sub_sparsified_le`.
3. **Spectral conditioning bounds (Lemma 5, )**:
   `l2_opNorm_graphIncMatrix_le`, `l2_opNorm_regNormalMatrix_le`,
   `l2_opNorm_sparsifiedNormalMatrix_inv_le`, `spectralCond_regNormal_le_inv_rho`,
   `spectralCond_sparsified_le_inv_rho`, `spectralCondConst`, `spectralCond_regNormal_le`, and
   `spectralCond_sparsified_le`.
4. **Search-direction discrepancy (Theorem 7, )**:
   `l2_opNorm_one_sub_regNormal_inv_mul_sparsified_le`,
   `l2_opNorm_sparsified_inv_sub_regNormal_inv_le`, `vecNorm_sparsified_inv_sub_regNormal_inv_le`,
   and the `K₃` counterexample `exists_k3_search_direction_proof_step_counterexample` to the
   proof-step inequality at `main.tex:1128`.
5. **Uniform bound on the reduced primal right-hand side (Lemma, lines 1135–1173)**:
   `reducedRhsPrimalBoundConst`, `vecNorm_reducedRhsPrimal_le`, and
   `uniform_boundedness_reducedRhsPrimal`.

## Main declarations

- Partition, threshold, and sparsified matrix:
  `Papers.arxiv_2307_05186.optimalBasicSet`,
  `Papers.arxiv_2307_05186.optimalNonbasicSet`,
  `Papers.arxiv_2307_05186.disjoint_optimalBasicSet_optimalNonbasicSet`,
  `Papers.arxiv_2307_05186.IsAsymptoticSplitting`,
  `Papers.arxiv_2307_05186.regDiag_basic_bounds`,
  `Papers.arxiv_2307_05186.regDiag_nonbasic_le`,
  `Papers.arxiv_2307_05186.truncThreshold`,
  `Papers.arxiv_2307_05186.sparsifiedRegWeights`,
  `Papers.arxiv_2307_05186.sparsifiedRegDiag`,
  `Papers.arxiv_2307_05186.sparsifiedNormalMatrix`,
  `Papers.arxiv_2307_05186.sparsifiedNormalMatrix_eq_shiftedWeightedLap`,
  `Papers.arxiv_2307_05186.posDef_sparsifiedNormalMatrix`,
  `Papers.arxiv_2307_05186.isStrictlyRowDiagDominant_sparsifiedNormalMatrix`,
  `Papers.arxiv_2307_05186.sparsifiedSupport`,
  `Papers.arxiv_2307_05186.sparsifiedSupport_eq_optimalBasicSet`,
  `Papers.arxiv_2307_05186.exists_mu_bound_sparsifiedSupport_eq_optimalBasicSet`.
- Truncation error, conditioning, and search-direction discrepancy:
  `Papers.arxiv_2307_05186.truncErrorWeights`,
  `Papers.arxiv_2307_05186.regNormalMatrix_sub_sparsifiedNormalMatrix`,
  `Papers.arxiv_2307_05186.l2_opNorm_regNormalMatrix_sub_sparsified_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_graphIncMatrix_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_regNormalMatrix_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_sparsifiedNormalMatrix_inv_le`,
  `Papers.arxiv_2307_05186.spectralCond_regNormal_le_inv_rho`,
  `Papers.arxiv_2307_05186.spectralCond_sparsified_le_inv_rho`,
  `Papers.arxiv_2307_05186.spectralCondConst`,
  `Papers.arxiv_2307_05186.spectralCond_regNormal_le`,
  `Papers.arxiv_2307_05186.spectralCond_sparsified_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_one_sub_regNormal_inv_mul_sparsified_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_sparsified_inv_sub_regNormal_inv_le`,
  `Papers.arxiv_2307_05186.vecNorm_sparsified_inv_sub_regNormal_inv_le`,
  `Papers.arxiv_2307_05186.exists_k3_search_direction_proof_step_counterexample`.
- Reduced RHS bound:
  `Papers.arxiv_2307_05186.reducedRhsPrimalBoundConst`,
  `Papers.arxiv_2307_05186.vecNorm_reducedRhsPrimal_le`,
  `Papers.arxiv_2307_05186.uniform_boundedness_reducedRhsPrimal`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`, Section 5 (, lines 997–1173):
- Partition, Assumption 2, sparsification rule, and Remark
  (lines 1054–1064): `optimalBasicSet`, `optimalNonbasicSet`,
  `disjoint_optimalBasicSet_optimalNonbasicSet`, `IsAsymptoticSplitting`, `regDiag_basic_bounds`,
  `regDiag_nonbasic_le`, `truncThreshold`, `sparsifiedRegWeights`, `sparsifiedRegDiag`,
  `sparsifiedNormalMatrix`, `sparsifiedNormalMatrix_eq_shiftedWeightedLap`,
  `posDef_sparsifiedNormalMatrix`, `isStrictlyRowDiagDominant_sparsifiedNormalMatrix`,
  `sparsifiedSupport`, `sparsifiedSupport_eq_optimalBasicSet`,
  `exists_mu_bound_sparsifiedSupport_eq_optimalBasicSet`.
- Theorem 6: `truncErrorWeights`,
  `regNormalMatrix_sub_sparsifiedNormalMatrix`, `l2_opNorm_regNormalMatrix_sub_sparsified_le`.
- Lemma 5: `spectralCond_regNormal_le_inv_rho`,
  `spectralCond_sparsified_le_inv_rho`, `spectralCondConst`, `spectralCond_regNormal_le`,
  `spectralCond_sparsified_le`.
- Theorem 7:
  `l2_opNorm_one_sub_regNormal_inv_mul_sparsified_le`,
  `l2_opNorm_sparsified_inv_sub_regNormal_inv_le`, `vecNorm_sparsified_inv_sub_regNormal_inv_le`,
  `exists_k3_search_direction_proof_step_counterexample`.
- Reduced RHS Lemma (lines 1135–1173): `reducedRhsPrimalBoundConst`,
  `vecNorm_reducedRhsPrimal_le`, `uniform_boundedness_reducedRhsPrimal`.

## Formalization Notes

In the proof of Theorem 7 (`main.tex:1128`), the source writes
`‖(S⁻¹ - S_hat⁻¹) v‖ ≤ ‖S_hat⁻¹‖ ‖S⁻¹‖ ‖(S - S_hat) v‖`, placing `S⁻¹` to the left of
`(S - S_hat) v`. The true resolvent identity is `S_hat⁻¹ - S⁻¹ = S_hat⁻¹ (S - S_hat) S⁻¹`, which
yields `‖(S_hat⁻¹ - S⁻¹) v‖ ≤ ‖S_hat⁻¹‖ ‖S - S_hat‖ ‖S⁻¹‖ ‖v‖`;
`exists_k3_search_direction_proof_step_counterexample` refutes the transposed bound on `K₃` for any
constant `C : ℝ`, while `vecNorm_sparsified_inv_sub_regNormal_inv_le` proves the theorem statement.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint ProbabilityTheory SimpleGraph

/-! ### Private Euclidean Norm Helpers -/

section PrivateNormHelpers

variable {m n p : Type*}

private lemma vecNorm_eq_euc [Fintype n] (v : n → ℝ) :
    vecNorm v = ‖(WithLp.equiv 2 (n → ℝ)).symm v‖ := by
  have hsq : vecNorm v ^ 2 = ‖(WithLp.equiv 2 (n → ℝ)).symm v‖ ^ 2 := by
    rw [vecNorm_sq, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (vecNorm_nonneg v))

private lemma vecNorm_mulVec_le_opNorm [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    vecNorm (M *ᵥ v) ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v := by
  rw [vecNorm_eq_euc (M *ᵥ v), vecNorm_eq_euc v]
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp] using
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm ((WithLp.equiv 2 (n → ℝ)).symm v)

private lemma l2_opNorm_le_of_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : n → ℝ, vecNorm (M *ᵥ v) ≤ B * vecNorm v) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  have hx := h (WithLp.equiv 2 (n → ℝ) x)
  rw [vecNorm_eq_euc, vecNorm_eq_euc] at hx
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    WithLp.equiv_symm_apply, WithLp.equiv_apply, Equiv.symm_apply_apply] using hx

private lemma l2_opNorm_mul_le_opNorm [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖(A * B).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  refine l2_opNorm_le_of_mulVec (A * B) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  calc
    vecNorm ((A * B) *ᵥ v) = vecNorm (A *ᵥ (B *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * vecNorm (B *ᵥ v) :=
      vecNorm_mulVec_le_opNorm A (B *ᵥ v)
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        (‖B.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v) :=
      mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_opNorm B v) (norm_nonneg _)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ *
        vecNorm v := by ring

private lemma dotProduct_le_vecNorm_mul_rhs [Fintype n] (u v : n → ℝ) :
    u ⬝ᵥ v ≤ vecNorm u * vecNorm v := by
  simpa only [dotProduct, vecNorm_def, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v

private lemma abs_dotProduct_le_vecNorm_mul [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  rw [abs_le]
  refine ⟨?_, dotProduct_le_vecNorm_mul_rhs u v⟩
  have h := dotProduct_le_vecNorm_mul_rhs (-u) v
  rw [neg_dotProduct, vecNorm_neg] at h
  linarith

end PrivateNormHelpers

/-! ### 1. Optimal Partition, Assumption 2, Truncation, and Sparsified Normal Matrix -/

section PartitionAndSparsification

variable {V E : Type*}

/-- Optimal basic edge set `{e | 0 < xStar e ∧ sStar e = 0}` corresponding to an optimal solution
`(xStar, sStar)`. -/
def optimalBasicSet (xStar sStar : E → ℝ) : Set E :=
  {e | 0 < xStar e ∧ sStar e = 0}

/-- Definitional unfolding of `optimalBasicSet`. -/
theorem optimalBasicSet_def (xStar sStar : E → ℝ) :
    optimalBasicSet xStar sStar = {e | 0 < xStar e ∧ sStar e = 0} := rfl

/-- Membership characterization for `optimalBasicSet`. -/
@[simp, grind =] theorem mem_optimalBasicSet_iff {xStar sStar : E → ℝ} {e : E} :
    e ∈ optimalBasicSet xStar sStar ↔ 0 < xStar e ∧ sStar e = 0 := Iff.rfl

/-- Optimal nonbasic edge set `{e | xStar e = 0 ∧ 0 < sStar e}` corresponding to an optimal
solution `(xStar, sStar)`. -/
def optimalNonbasicSet (xStar sStar : E → ℝ) : Set E :=
  {e | xStar e = 0 ∧ 0 < sStar e}

/-- Definitional unfolding of `optimalNonbasicSet`. -/
theorem optimalNonbasicSet_def (xStar sStar : E → ℝ) :
    optimalNonbasicSet xStar sStar = {e | xStar e = 0 ∧ 0 < sStar e} := rfl

/-- Membership characterization for `optimalNonbasicSet`. -/
@[simp, grind =] theorem mem_optimalNonbasicSet_iff {xStar sStar : E → ℝ} {e : E} :
    e ∈ optimalNonbasicSet xStar sStar ↔ xStar e = 0 ∧ 0 < sStar e := Iff.rfl

/-- `optimalBasicSet xStar sStar` and `optimalNonbasicSet xStar sStar` are disjoint. -/
theorem disjoint_optimalBasicSet_optimalNonbasicSet (xStar sStar : E → ℝ) :
    Disjoint (optimalBasicSet xStar sStar) (optimalNonbasicSet xStar sStar) := by
  rw [Set.disjoint_left]
  intro e heB heN
  rw [mem_optimalBasicSet_iff] at heB
  rw [mem_optimalNonbasicSet_iff] at heN
  linarith [heB.1, heN.1]

/-- Assumption 2: asymptotic splitting of iterates `(x, s)` relative
to an optimal partition `(optimalBasicSet xStar sStar, optimalNonbasicSet xStar sStar)` at barrier
scale `μ`, encoding `s e ∈ O(μ)`, `x e ∈ O(1)`, `s e / x e ≤ CB * μ` on basic indices and
`x e ∈ O(μ)`, `s e ∈ O(1)`, `x e / s e ≤ CN * μ` on nonbasic indices. -/
def IsAsymptoticSplitting (xStar sStar x s : E → ℝ) (μ CB CN C1 : ℝ) : Prop :=
  (∀ e ∈ optimalBasicSet xStar sStar, s e ≤ C1 * μ ∧ x e ≤ C1 ∧ s e / x e ≤ CB * μ) ∧
    (∀ e ∈ optimalNonbasicSet xStar sStar, x e ≤ C1 * μ ∧ s e ≤ C1 ∧ x e / s e ≤ CN * μ)

/-- Definitional unfolding of `IsAsymptoticSplitting`. -/
theorem isAsymptoticSplitting_def (xStar sStar x s : E → ℝ) (μ CB CN C1 : ℝ) :
    IsAsymptoticSplitting xStar sStar x s μ CB CN C1 =
      ((∀ e ∈ optimalBasicSet xStar sStar, s e ≤ C1 * μ ∧ x e ≤ C1 ∧ s e / x e ≤ CB * μ) ∧
        (∀ e ∈ optimalNonbasicSet xStar sStar, x e ≤ C1 * μ ∧ s e ≤ C1 ∧ x e / s e ≤ CN * μ)) :=
  rfl

/-- Characterization of `IsAsymptoticSplitting`. -/
@[simp, grind =] theorem isAsymptoticSplitting_iff {xStar sStar x s : E → ℝ} {μ CB CN C1 : ℝ} :
    IsAsymptoticSplitting xStar sStar x s μ CB CN C1 ↔
      (∀ e ∈ optimalBasicSet xStar sStar, s e ≤ C1 * μ ∧ x e ≤ C1 ∧ s e / x e ≤ CB * μ) ∧
        (∀ e ∈ optimalNonbasicSet xStar sStar, x e ≤ C1 * μ ∧ s e ≤ C1 ∧ x e / s e ≤ CN * μ) :=
  Iff.rfl

/-- Asymptotic estimate for basic diagonal entries `(Θ⁻¹ + ρ I)⁻¹_{ee}` under Assumption 2:
for `e ∈ optimalBasicSet xStar sStar`, `1 / (ρ + CB * μ) ≤ regDiag ρ x s e e < 1 / ρ`, giving
`regDiag ρ x s e e = Θ(1 / (ρ + μ))` whenever `0 ≤ μ ≤ μ₀`. -/
theorem regDiag_basic_bounds [DecidableEq E] {xStar sStar x s : E → ℝ} {ρ μ CB CN C1 : ℝ}
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) (hμ : 0 ≤ μ)
    (hsplit : IsAsymptoticSplitting xStar sStar x s μ CB CN C1)
    {e : E} (he : e ∈ optimalBasicSet xStar sStar) :
    1 / (ρ + CB * μ) ≤ regDiag ρ x s e e ∧ regDiag ρ x s e e < 1 / ρ ∧
      1 / (max 1 CB * (ρ + μ)) ≤ regDiag ρ x s e e := by
  have hxe : 0 < x e := (hxs e).1
  have hse : 0 < s e := (hxs e).2
  have hratio : s e / x e ≤ CB * μ := (hsplit.1 e he).2.2
  have hden_pos : 0 < s e / x e + ρ := add_pos (div_pos hse hxe) hρ
  have hval : regDiag ρ x s e e = 1 / (s e / x e + ρ) := by
    rw [regDiag_apply_same]
    field_simp [hxe.ne']
  have hlo : 1 / (ρ + CB * μ) ≤ regDiag ρ x s e e := by
    rw [hval]
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  have hCB_nn : 0 ≤ CB * μ := (div_pos hse hxe).le.trans hratio
  have hmax : ρ + CB * μ ≤ max 1 CB * (ρ + μ) := by
    have h1 : ρ ≤ max 1 CB * ρ := le_mul_of_one_le_left hρ.le (le_max_left 1 CB)
    have h2 : CB * μ ≤ max 1 CB * μ := mul_le_mul_of_nonneg_right (le_max_right 1 CB) hμ
    linarith
  have hscaled : 1 / (max 1 CB * (ρ + μ)) ≤ regDiag ρ x s e e :=
    (one_div_le_one_div_of_le (by linarith) hmax).trans hlo
  exact ⟨hlo, regDiag_diag_lt_inv_rho hρ hxs e, hscaled⟩

/-- Asymptotic estimate for nonbasic diagonal entries `(Θ⁻¹ + ρ I)⁻¹_{ee}` under Assumption 2:
for `e ∈ optimalNonbasicSet xStar sStar`, `regDiag ρ x s e e ≤ (CN * μ) / (1 + ρ * (CN * μ))`
and `regDiag ρ x s e e ≤ max 1 CN * (μ / (1 + ρ * μ))`. -/
theorem regDiag_nonbasic_le [DecidableEq E] {xStar sStar x s : E → ℝ} {ρ μ CB CN C1 : ℝ}
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) (hμ : 0 ≤ μ)
    (hsplit : IsAsymptoticSplitting xStar sStar x s μ CB CN C1)
    {e : E} (he : e ∈ optimalNonbasicSet xStar sStar) :
    regDiag ρ x s e e ≤ (CN * μ) / (1 + ρ * (CN * μ)) ∧
      regDiag ρ x s e e ≤ max 1 CN * (μ / (1 + ρ * μ)) := by
  have hxe : 0 < x e := (hxs e).1
  have hse : 0 < s e := (hxs e).2
  have hratio : x e / s e ≤ CN * μ := (hsplit.2 e he).2.2
  have hCNμ_nn : 0 ≤ CN * μ := (div_pos hxe hse).le.trans hratio
  have hden1 : 0 < 1 + ρ * (x e / s e) := by positivity
  have hden2 : 0 < 1 + ρ * (CN * μ) := by positivity
  have hval : regDiag ρ x s e e = (x e / s e) / (1 + ρ * (x e / s e)) := by
    rw [regDiag_apply_same]
    field_simp [hse.ne']
  have h1 : regDiag ρ x s e e ≤ (CN * μ) / (1 + ρ * (CN * μ)) := by
    rw [hval, div_le_div_iff₀ hden1 hden2]
    linarith
  have hden3 : 0 < 1 + ρ * μ := by positivity
  have h2 : (CN * μ) / (1 + ρ * (CN * μ)) ≤ max 1 CN * (μ / (1 + ρ * μ)) := by
    rcases eq_or_lt_of_le hμ with rfl | hμpos
    · simp
    · have hCN_nn : 0 ≤ CN := nonneg_of_mul_nonneg_left hCNμ_nn hμpos
      rw [← mul_div_assoc, div_le_div_iff₀ hden2 hden3]
      have hA : CN * μ ≤ max 1 CN * μ := mul_le_mul_of_nonneg_right (le_max_right 1 CN) hμ
      have hB : ρ * (CN * μ ^ 2) ≤ ρ * (max 1 CN * (CN * μ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hρ.le
        exact le_mul_of_one_le_left (mul_nonneg hCN_nn (sq_nonneg μ)) (le_max_left 1 CN)
      nlinarith
  exact ⟨h1, h1.trans h2⟩

/-- Truncation threshold `C_t μ / (1 + ρ μ)` from `\eqref{eq:theta_sparsification}`. -/
noncomputable def truncThreshold (Ct μ ρ : ℝ) : ℝ :=
  Ct * μ / (1 + ρ * μ)

/-- Definitional unfolding of `truncThreshold`. -/
theorem truncThreshold_def (Ct μ ρ : ℝ) :
    truncThreshold Ct μ ρ = Ct * μ / (1 + ρ * μ) := rfl

/-- `truncThreshold Ct μ ρ` is nonnegative when `0 ≤ Ct`, `0 ≤ μ`, and `0 ≤ ρ`. -/
theorem truncThreshold_nonneg {Ct μ ρ : ℝ} (hCt : 0 ≤ Ct) (hμ : 0 ≤ μ) (hρ : 0 ≤ ρ) :
    0 ≤ truncThreshold Ct μ ρ := by
  rw [truncThreshold_def]
  exact div_nonneg (mul_nonneg hCt hμ) (by positivity)

/-- `truncThreshold Ct μ ρ` is strictly positive when `0 < Ct`, `0 < μ`, and `0 ≤ ρ`. -/
theorem truncThreshold_pos {Ct μ ρ : ℝ} (hCt : 0 < Ct) (hμ : 0 < μ) (hρ : 0 ≤ ρ) :
    0 < truncThreshold Ct μ ρ := by
  rw [truncThreshold_def]
  exact div_pos (mul_pos hCt hμ) (by positivity)

/-- Sparsified regularized diagonal weights `(\widehat{\Theta}^\dagger_{C_t\mu,\rho})_{ee}` from
`\eqref{eq:theta_sparsification}`. -/
noncomputable def sparsifiedRegWeights (Ct μ ρ : ℝ) (x s : E → ℝ) (e : E) : ℝ :=
  let w := x e / (s e + ρ * x e)
  if truncThreshold Ct μ ρ ≤ w then w else 0

/-- Definitional unfolding of `sparsifiedRegWeights`. -/
theorem sparsifiedRegWeights_def (Ct μ ρ : ℝ) (x s : E → ℝ) (e : E) :
    sparsifiedRegWeights Ct μ ρ x s e =
      if truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e) then x e / (s e + ρ * x e) else 0 := rfl

/-- Evaluation of `sparsifiedRegWeights` when the entry meets `truncThreshold`. -/
@[simp, grind =] theorem sparsifiedRegWeights_eq_self {Ct μ ρ : ℝ} {x s : E → ℝ} {e : E}
    (h : truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e)) :
    sparsifiedRegWeights Ct μ ρ x s e = x e / (s e + ρ * x e) := by
  simp [sparsifiedRegWeights_def, h]

/-- Evaluation of `sparsifiedRegWeights` when the entry falls strictly below `truncThreshold`. -/
@[simp, grind =] theorem sparsifiedRegWeights_eq_zero {Ct μ ρ : ℝ} {x s : E → ℝ} {e : E}
    (h : x e / (s e + ρ * x e) < truncThreshold Ct μ ρ) :
    sparsifiedRegWeights Ct μ ρ x s e = 0 := by
  simp [sparsifiedRegWeights_def, not_le_of_gt h]

/-- Every entry of `sparsifiedRegWeights` is nonnegative when `0 ≤ ρ` and `x, s > 0`. -/
theorem sparsifiedRegWeights_nonneg {Ct μ ρ : ℝ} (hρ : 0 ≤ ρ) {x s : E → ℝ}
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) (e : E) :
    0 ≤ sparsifiedRegWeights Ct μ ρ x s e := by
  rw [sparsifiedRegWeights_def]
  split_ifs
  · exact (div_pos (hxs e).1 (by linarith [(hxs e).2, mul_nonneg hρ (hxs e).1.le])).le
  · exact le_rfl

/-- Every entry of `sparsifiedRegWeights` is bounded above by `x e / (s e + ρ * x e)`. -/
theorem sparsifiedRegWeights_le_regDiag {Ct μ ρ : ℝ} (hρ : 0 ≤ ρ) {x s : E → ℝ}
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) (e : E) :
    sparsifiedRegWeights Ct μ ρ x s e ≤ x e / (s e + ρ * x e) := by
  rw [sparsifiedRegWeights_def]
  split_ifs
  · exact le_rfl
  · exact (div_pos (hxs e).1 (by linarith [(hxs e).2, mul_nonneg hρ (hxs e).1.le])).le

/-- Every entry of `sparsifiedRegWeights` is strictly bounded above by `1 / ρ`. -/
theorem sparsifiedRegWeights_lt_inv_rho {Ct μ ρ : ℝ} (hρ : 0 < ρ) {x s : E → ℝ}
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) (e : E) :
    sparsifiedRegWeights Ct μ ρ x s e < 1 / ρ := by
  have hlt : x e / (s e + ρ * x e) < 1 / ρ := by
    have hden : 0 < s e + ρ * x e := add_pos (hxs e).2 (mul_pos hρ (hxs e).1)
    rw [div_lt_div_iff₀ hden hρ]
    linarith [(hxs e).2]
  exact (sparsifiedRegWeights_le_regDiag hρ.le hxs e).trans_lt hlt

/-- Sparsified regularized diagonal scaling matrix `\widehat{\Theta}^\dagger_{C_t\mu,\rho}`. -/
noncomputable def sparsifiedRegDiag [DecidableEq E] (Ct μ ρ : ℝ) (x s : E → ℝ) :
    Matrix E E ℝ :=
  Matrix.diagonal (sparsifiedRegWeights Ct μ ρ x s)

/-- Definitional unfolding of `sparsifiedRegDiag`. -/
theorem sparsifiedRegDiag_def [DecidableEq E] (Ct μ ρ : ℝ) (x s : E → ℝ) :
    sparsifiedRegDiag Ct μ ρ x s = Matrix.diagonal (sparsifiedRegWeights Ct μ ρ x s) := rfl

/-- Diagonal entry of `sparsifiedRegDiag`. -/
@[simp, grind =] theorem sparsifiedRegDiag_apply_same [DecidableEq E] (Ct μ ρ : ℝ)
    (x s : E → ℝ) (e : E) :
    sparsifiedRegDiag Ct μ ρ x s e e = sparsifiedRegWeights Ct μ ρ x s e := by
  simp [sparsifiedRegDiag_def]

/-- Off-diagonal entry of `sparsifiedRegDiag`. -/
@[simp, grind =] theorem sparsifiedRegDiag_apply_ne [DecidableEq E] (Ct μ ρ : ℝ)
    (x s : E → ℝ) {e₁ e₂ : E} (h : e₁ ≠ e₂) :
    sparsifiedRegDiag Ct μ ρ x s e₁ e₂ = 0 := by
  simp [sparsifiedRegDiag_def, h]

/-- `sparsifiedRegDiag` is symmetric. -/
theorem isSymm_sparsifiedRegDiag [DecidableEq E] (Ct μ ρ : ℝ) (x s : E → ℝ) :
    (sparsifiedRegDiag Ct μ ρ x s).IsSymm := by
  rw [sparsifiedRegDiag_def]
  exact Matrix.isSymm_diagonal _

/-- `sparsifiedRegDiag` is positive semidefinite when `0 ≤ ρ` and `x, s > 0`. -/
theorem posSemidef_sparsifiedRegDiag [DecidableEq E] (Ct μ : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {x s : E → ℝ} (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (sparsifiedRegDiag Ct μ ρ x s).PosSemidef := by
  rw [sparsifiedRegDiag_def, Matrix.posSemidef_diagonal_iff]
  exact sparsifiedRegWeights_nonneg hρ hxs

/-- Sparsified regularized normal-equations matrix
`S^{C_t\mu}_{\rho,\delta} = A \widehat{\Theta}^\dagger_{C_t\mu,\rho} A^T + \delta I`. -/
noncomputable def sparsifiedNormalMatrix [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V E ℝ) (Ct μ ρ δ : ℝ) (x s : E → ℝ) : Matrix V V ℝ :=
  A * sparsifiedRegDiag Ct μ ρ x s * Aᵀ + δ • 1

/-- Definitional unfolding of `sparsifiedNormalMatrix`. -/
theorem sparsifiedNormalMatrix_def [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V E ℝ) (Ct μ ρ δ : ℝ) (x s : E → ℝ) :
    sparsifiedNormalMatrix A Ct μ ρ δ x s =
      A * sparsifiedRegDiag Ct μ ρ x s * Aᵀ + δ • 1 := rfl

/-- Shifted weighted Laplacian representation of `sparsifiedNormalMatrix` on oriented graph
incidence matrices `A = graphIncMatrix src dst`. -/
theorem sparsifiedNormalMatrix_eq_shiftedWeightedLap [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) (Ct μ ρ δ : ℝ) (x s : E → ℝ) :
    sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s =
      shiftedWeightedLap src dst (sparsifiedRegWeights Ct μ ρ x s) δ := by
  rw [sparsifiedNormalMatrix_def, sparsifiedRegDiag_def,
    graphIncMatrix_mul_diagonal_mul_transpose, shiftedWeightedLap_def]

/-- `sparsifiedNormalMatrix` is symmetric. -/
theorem isSymm_sparsifiedNormalMatrix [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V E ℝ) (Ct μ ρ δ : ℝ) (x s : E → ℝ) :
    (sparsifiedNormalMatrix A Ct μ ρ δ x s).IsSymm := by
  have hD := isSymm_sparsifiedRegDiag Ct μ ρ x s
  have hquad : (A * sparsifiedRegDiag Ct μ ρ x s * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hD.eq, Matrix.mul_assoc]
  have hshift : (δ • (1 : Matrix V V ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  rw [sparsifiedNormalMatrix_def]
  exact hquad.add hshift

/-- Unconditional positive definiteness of `sparsifiedNormalMatrix` whenever `0 ≤ ρ`, `0 < δ`, and
`x, s > 0`, regardless of which columns are truncated (`main.tex:1051`). -/
theorem posDef_sparsifiedNormalMatrix [Finite V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V E ℝ) (Ct μ : ℝ) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (sparsifiedNormalMatrix A Ct μ ρ δ x s).PosDef := by
  rw [sparsifiedNormalMatrix_def]
  have hquad : (A * sparsifiedRegDiag Ct μ ρ x s * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_sparsifiedRegDiag Ct μ hρ hxs).mul_mul_conjTranspose_same A
  have hshift : (δ • (1 : Matrix V V ℝ)).PosDef := by
    have hdiag : δ • (1 : Matrix V V ℝ) = Matrix.diagonal (fun _ : V ↦ δ) := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun _ ↦ hδ
  exact hshift.posSemidef_add hquad

/-- `sparsifiedNormalMatrix` is invertible whenever `0 ≤ ρ`, `0 < δ`, and `x, s > 0`. -/
theorem isUnit_sparsifiedNormalMatrix [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Matrix V E ℝ) (Ct μ : ℝ) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    IsUnit (sparsifiedNormalMatrix A Ct μ ρ δ x s) :=
  (posDef_sparsifiedNormalMatrix A Ct μ hρ hδ hxs).isUnit

/-- Strict row diagonal dominance of `sparsifiedNormalMatrix` on oriented graph incidence matrices
`graphIncMatrix src dst` for every `0 ≤ ρ`, `0 < δ`, and `x, s > 0`, regardless of truncation. -/
theorem isStrictlyRowDiagDominant_sparsifiedNormalMatrix [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) (Ct μ : ℝ) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s).IsStrictlyRowDiagDominant := by
  rw [sparsifiedNormalMatrix_eq_shiftedWeightedLap]
  exact isStrictlyRowDiagDominant_shiftedWeightedLap src dst
    (sparsifiedRegWeights_nonneg hρ hxs) hδ

/-- Retained active edge support `{e | truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e)}` of
`sparsifiedNormalMatrix` (Remark, lines 1054–1064). -/
noncomputable def sparsifiedSupport [Fintype E] (Ct μ ρ : ℝ) (x s : E → ℝ) : Finset E :=
  let _ : DecidablePred (fun e : E ↦ truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e)) :=
    Classical.decPred _
  Finset.univ.filter fun e ↦ truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e)

/-- Definitional unfolding of `sparsifiedSupport`. -/
theorem sparsifiedSupport_def [Fintype E] (Ct μ ρ : ℝ) (x s : E → ℝ)
    [DecidablePred (fun e : E ↦ truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e))] :
    sparsifiedSupport Ct μ ρ x s =
      Finset.univ.filter (fun e ↦ truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e)) := by
  unfold sparsifiedSupport
  convert rfl

/-- Membership characterization for `sparsifiedSupport`. -/
@[simp, grind =] theorem mem_sparsifiedSupport_iff [Fintype E] {Ct μ ρ : ℝ} {x s : E → ℝ}
    {e : E} :
    e ∈ sparsifiedSupport Ct μ ρ x s ↔ truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e) := by
  classical
  rw [sparsifiedSupport_def, Finset.mem_filter]
  simp

/-- **Remark (lines 1054–1064)**: under Assumption 2 (`IsAsymptoticSplitting`) with exhaustive
optimal partition `(optimalBasicSet xStar sStar, optimalNonbasicSet xStar sStar)` and threshold
separation `Ct * μ * (ρ + CB * μ) ≤ 1 + ρ * μ` on basic indices and
`CN * (1 + ρ * μ) < Ct * (1 + ρ * CN * μ)` on nonbasic indices (e.g., `CN < Ct` and `μ`
sufficiently small), the retained sparsified support equals `optimalBasicSet xStar sStar`. -/
theorem sparsifiedSupport_eq_optimalBasicSet [Fintype E]
    {xStar sStar x s : E → ℝ} {Ct μ ρ CB CN C1 : ℝ}
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) (hμ : 0 < μ) (hCB : 0 ≤ CB) (hCN : 0 ≤ CN)
    (hsplit : IsAsymptoticSplitting xStar sStar x s μ CB CN C1)
    (hpart : ∀ e, e ∈ optimalBasicSet xStar sStar ∨ e ∈ optimalNonbasicSet xStar sStar)
    (hsmallB : Ct * μ * (ρ + CB * μ) ≤ 1 + ρ * μ)
    (hsmallN : CN * (1 + ρ * μ) < Ct * (1 + ρ * CN * μ)) :
    (sparsifiedSupport Ct μ ρ x s : Set E) = optimalBasicSet xStar sStar := by
  classical
  ext e
  rw [Finset.mem_coe, mem_sparsifiedSupport_iff]
  constructor
  · intro he
    rcases hpart e with heB | heN
    · exact heB
    · exfalso
      have hreg := (regDiag_nonbasic_le hρ hxs hμ.le hsplit heN).1
      rw [regDiag_apply_same] at hreg
      have hden1 : 0 < 1 + ρ * (CN * μ) := by positivity
      have hden2 : 0 < 1 + ρ * μ := by positivity
      have hlt : (CN * μ) / (1 + ρ * (CN * μ)) < truncThreshold Ct μ ρ := by
        rw [truncThreshold_def, div_lt_div_iff₀ hden1 hden2]
        nlinarith [mul_lt_mul_of_pos_right hsmallN hμ]
      exact (not_le_of_gt (hreg.trans_lt hlt)) he
  · intro heB
    have hreg := (regDiag_basic_bounds hρ hxs hμ.le hsplit heB).1
    rw [regDiag_apply_same] at hreg
    have hden1 : 0 < 1 + ρ * μ := by positivity
    have hden2 : 0 < ρ + CB * μ := add_pos_of_pos_of_nonneg hρ (mul_nonneg hCB hμ.le)
    have hle : truncThreshold Ct μ ρ ≤ 1 / (ρ + CB * μ) := by
      rw [truncThreshold_def, div_le_div_iff₀ hden1 hden2]
      linarith
    exact hle.trans hreg

/-- Cardinality form of the Remark (lines 1058–1060):
`#(sparsifiedSupport Ct μ ρ x s) = #(optimalBasicSet xStar sStar)`. -/
theorem card_sparsifiedSupport_eq_card_optimalBasicSet [Fintype E]
    {xStar sStar x s : E → ℝ} {Ct μ ρ CB CN C1 : ℝ}
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) (hμ : 0 < μ) (hCB : 0 ≤ CB) (hCN : 0 ≤ CN)
    (hsplit : IsAsymptoticSplitting xStar sStar x s μ CB CN C1)
    (hpart : ∀ e, e ∈ optimalBasicSet xStar sStar ∨ e ∈ optimalNonbasicSet xStar sStar)
    (hsmallB : Ct * μ * (ρ + CB * μ) ≤ 1 + ρ * μ)
    (hsmallN : CN * (1 + ρ * μ) < Ct * (1 + ρ * CN * μ)) :
    (sparsifiedSupport Ct μ ρ x s).card = (optimalBasicSet xStar sStar).ncard := by
  have hset := sparsifiedSupport_eq_optimalBasicSet hρ hxs hμ hCB hCN hsplit hpart hsmallB hsmallN
  rw [← Set.ncard_coe_finset, hset]

/-- Whenever `0 ≤ CN < Ct`, `0 < ρ`, and `0 ≤ CB`, there exists a threshold `μ_* > 0` such that
for all `0 < μ ≤ μ_*`, both `Ct * μ * (ρ + CB * μ) ≤ 1 + ρ * μ` and
`CN * (1 + ρ * μ) < Ct * (1 + ρ * CN * μ)` hold. -/
theorem exists_mu_bound_sparsifiedSupport_eq_optimalBasicSet {Ct ρ CB CN : ℝ}
    (hρ : 0 < ρ) (hCB : 0 ≤ CB) (hCN0 : 0 ≤ CN) (hCN : CN < Ct) :
    ∃ μStar > 0, ∀ {μ : ℝ}, 0 < μ → μ ≤ μStar →
      Ct * μ * (ρ + CB * μ) ≤ 1 + ρ * μ ∧
        CN * (1 + ρ * μ) < Ct * (1 + ρ * CN * μ) := by
  have hCt_pos : 0 < Ct := hCN0.trans_lt hCN
  set M1 : ℝ := min 1 (1 / (Ct * (ρ + CB)))
  set μStar : ℝ :=
    if hCNpos : 0 < CN then min M1 ((Ct - CN) / (2 * ρ * CN)) else M1
  have hM1_pos : 0 < M1 := lt_min zero_lt_one (div_pos zero_lt_one (mul_pos hCt_pos (by linarith)))
  have hμStar_pos : 0 < μStar := by
    by_cases hCNpos : 0 < CN
    · simp only [μStar, hCNpos, ↓reduceDIte]
      exact lt_min hM1_pos (div_pos (sub_pos.mpr hCN) (by positivity))
    · simp only [μStar, hCNpos, ↓reduceDIte]
      exact hM1_pos
  refine ⟨μStar, hμStar_pos, fun {μ} hμpos hμle ↦ ?_⟩
  have hμ_le_M1 : μ ≤ M1 := by
    by_cases hCNpos : 0 < CN
    · simp only [μStar, hCNpos, ↓reduceDIte] at hμle
      exact hμle.trans (min_le_left _ _)
    · simp only [μStar, hCNpos, ↓reduceDIte] at hμle
      exact hμle
  have hμ_le1 : μ ≤ 1 := hμ_le_M1.trans (min_le_left _ _)
  have hμ_le_inv : μ ≤ 1 / (Ct * (ρ + CB)) := hμ_le_M1.trans (min_le_right _ _)
  have hB : Ct * μ * (ρ + CB * μ) ≤ 1 + ρ * μ := by
    have hμ_sq : μ * CB ≤ 1 * CB := mul_le_mul_of_nonneg_right hμ_le1 hCB
    have hmul : μ * (Ct * (ρ + CB)) ≤ 1 :=
      (le_div_iff₀ (mul_pos hCt_pos (by linarith))).mp hμ_le_inv
    have hle1 : Ct * μ * (ρ + CB * μ) ≤ μ * (Ct * (ρ + CB)) := by
      have : ρ + CB * μ ≤ ρ + CB := by linarith
      nlinarith [mul_nonneg hCt_pos.le hμpos.le]
    linarith [mul_pos hρ hμpos]
  refine ⟨hB, ?_⟩
  by_cases hCNpos : 0 < CN
  · simp only [μStar, hCNpos, ↓reduceDIte] at hμle
    have hμ_N : μ ≤ (Ct - CN) / (2 * ρ * CN) := hμle.trans (min_le_right _ _)
    have hmul : μ * (2 * ρ * CN) ≤ Ct - CN :=
      (le_div_iff₀ (by positivity)).mp hμ_N
    have h1 : ρ * CN * μ < Ct - CN := by
      have hpos : 0 < ρ * CN * μ := mul_pos (mul_pos hρ hCNpos) hμpos
      linarith
    have h2 : 0 ≤ ρ * CN * Ct * μ := by positivity
    nlinarith
  · have hCN0_eq : CN = 0 := le_antisymm (not_lt.mp hCNpos) hCN0
    rw [hCN0_eq]
    simpa using hCt_pos

end PartitionAndSparsification

/-! ### 2. Truncation Operator-Norm Error (Theorem 6) -/

section Theorem6

variable {V E : Type*}

/-- Diagonal truncation error weights `E^μ_{ee} = regDiag ρ x s e e - sparsifiedRegWeights ...`
from Theorem 6. -/
noncomputable def truncErrorWeights (Ct μ ρ : ℝ) (x s : E → ℝ) (e : E) : ℝ :=
  let w := x e / (s e + ρ * x e)
  if w < truncThreshold Ct μ ρ then w else 0

/-- Definitional unfolding of `truncErrorWeights`. -/
theorem truncErrorWeights_def (Ct μ ρ : ℝ) (x s : E → ℝ) (e : E) :
    truncErrorWeights Ct μ ρ x s e =
      if x e / (s e + ρ * x e) < truncThreshold Ct μ ρ then x e / (s e + ρ * x e) else 0 := rfl

/-- `truncErrorWeights` is nonnegative when `0 ≤ ρ` and `x, s > 0`. -/
theorem truncErrorWeights_nonneg {Ct μ ρ : ℝ} (hρ : 0 ≤ ρ) {x s : E → ℝ}
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) (e : E) :
    0 ≤ truncErrorWeights Ct μ ρ x s e := by
  rw [truncErrorWeights_def]
  split_ifs
  · exact (div_pos (hxs e).1 (by linarith [(hxs e).2, mul_nonneg hρ (hxs e).1.le])).le
  · exact le_rfl

/-- Every entry of `truncErrorWeights` is bounded above by `truncThreshold Ct μ ρ` when
`0 ≤ Ct`, `0 ≤ μ`, and `0 ≤ ρ`. -/
theorem truncErrorWeights_le_truncThreshold {Ct μ ρ : ℝ} (hCt : 0 ≤ Ct) (hμ : 0 ≤ μ)
    (hρ : 0 ≤ ρ) (x s : E → ℝ) (e : E) :
    truncErrorWeights Ct μ ρ x s e ≤ truncThreshold Ct μ ρ := by
  rw [truncErrorWeights_def]
  split_ifs with hlt
  · exact hlt.le
  · exact truncThreshold_nonneg hCt hμ hρ

/-- Exact partition of `x e / (s e + ρ * x e)` into retained plus truncated weights. -/
theorem sparsifiedRegWeights_add_truncErrorWeights (Ct μ ρ : ℝ) (x s : E → ℝ) (e : E) :
    sparsifiedRegWeights Ct μ ρ x s e + truncErrorWeights Ct μ ρ x s e =
      x e / (s e + ρ * x e) := by
  by_cases h : truncThreshold Ct μ ρ ≤ x e / (s e + ρ * x e)
  · simp [truncErrorWeights_def, h, not_lt_of_ge]
  · simp [truncErrorWeights_def, h, lt_of_not_ge]

/-- Exact matrix difference formula for arbitrary `A`:
`regNormalMatrix A ρ δ x s - sparsifiedNormalMatrix A Ct μ ρ δ x s =`
`A * Matrix.diagonal (truncErrorWeights Ct μ ρ x s) * Aᵀ`. -/
theorem regNormalMatrix_sub_sparsifiedNormalMatrix_eq_mul [Fintype E]
    [DecidableEq V] [DecidableEq E] (A : Matrix V E ℝ) (Ct μ : ℝ) {ρ : ℝ} (δ : ℝ)
    {x s : E → ℝ} (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    regNormalMatrix A ρ δ x s - sparsifiedNormalMatrix A Ct μ ρ δ x s =
      A * Matrix.diagonal (truncErrorWeights Ct μ ρ x s) * Aᵀ := by
  rw [regNormalMatrix_eq_mul_regDiag A δ hρ hxs, sparsifiedNormalMatrix_def,
    add_sub_add_right_eq_sub, regDiag_def, sparsifiedRegDiag_def]
  have hdiff : Matrix.diagonal (fun e ↦ x e / (s e + ρ * x e)) -
      Matrix.diagonal (sparsifiedRegWeights Ct μ ρ x s) =
      Matrix.diagonal (truncErrorWeights Ct μ ρ x s) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      linarith [sparsifiedRegWeights_add_truncErrorWeights Ct μ ρ x s i]
    · simp [hij]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff, Matrix.mul_assoc]

/-- Exact weighted-Laplacian identity for the difference `S_{ρ,δ} - S^{C_tμ}_{ρ,δ}`
(`main.tex:1078`):
`regNormalMatrix (graphIncMatrix src dst) ρ δ x s -`
`sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s =`
`weightedLapMatrix src dst (truncErrorWeights Ct μ ρ x s)`. -/
theorem regNormalMatrix_sub_sparsifiedNormalMatrix [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V) (Ct μ : ℝ) {ρ : ℝ} (δ : ℝ)
    {x s : E → ℝ} (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    regNormalMatrix (graphIncMatrix src dst) ρ δ x s -
      sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s =
      weightedLapMatrix src dst (truncErrorWeights Ct μ ρ x s) := by
  rw [regNormalMatrix_sub_sparsifiedNormalMatrix_eq_mul _ Ct μ δ hρ hxs,
    graphIncMatrix_mul_diagonal_mul_transpose]

/-- **Theorem 6**: the Euclidean operator norm of
`S_{ρ,δ} - S^{C_tμ}_{ρ,δ}` satisfies
`‖S_{ρ,δ} - S^{C_tμ}_{ρ,δ}‖₂ ≤ 2 * G.maxDegree * (Ct * μ / (1 + ρ * μ))`. -/
theorem l2_opNorm_regNormalMatrix_sub_sparsified_le [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {src dst : E → V} (hG : IsGraphOrientation G src dst) (Ct μ : ℝ) {ρ : ℝ} (δ : ℝ)
    {x s : E → ℝ} (hCt : 0 ≤ Ct) (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    ‖(regNormalMatrix (graphIncMatrix src dst) ρ δ x s -
        sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s
      ).toEuclideanLin.toContinuousLinearMap‖ ≤
      2 * (G.maxDegree : ℝ) * truncThreshold Ct μ ρ := by
  rw [regNormalMatrix_sub_sparsifiedNormalMatrix src dst Ct μ δ hρ hxs]
  have hw0 := truncErrorWeights_nonneg (Ct := Ct) (μ := μ) hρ.le hxs
  have hwW := truncErrorWeights_le_truncThreshold hCt hμ hρ.le x s
  have hT := truncThreshold_nonneg hCt hμ hρ.le
  have hnorm := l2_opNorm_weightedLapMatrix_le hG hw0 hwW hT
  exact hnorm.trans_eq (by ring)

end Theorem6

/-! ### 3. Spectral Conditioning Bounds (Lemma 5) -/

section Lemma5

variable {V E : Type*}

/-- Euclidean operator-norm bound for an oriented graph incidence matrix:
`‖(graphIncMatrix src dst).toEuclideanLin.toContinuousLinearMap‖ ≤ √(2 * G.maxDegree)`. -/
theorem l2_opNorm_graphIncMatrix_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    ‖(graphIncMatrix src dst).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (2 * (G.maxDegree : ℝ)) := by
  set A := graphIncMatrix src dst
  refine l2_opNorm_le_of_mulVec A (Real.sqrt_nonneg _) fun z ↦ ?_
  have hq := quadForm_graphIncMatrix_mul_transpose_le hG (A *ᵥ z)
  have hAt : vecNorm (Aᵀ *ᵥ (A *ᵥ z)) ≤
      Real.sqrt (2 * (G.maxDegree : ℝ)) * vecNorm (A *ᵥ z) := by
    have hsq : vecNorm (Aᵀ *ᵥ (A *ᵥ z)) ^ 2 ≤
        (Real.sqrt (2 * (G.maxDegree : ℝ)) * vecNorm (A *ᵥ z)) ^ 2 := by
      rw [vecNorm_sq, mul_pow, Real.sq_sqrt (by positivity), vecNorm_sq]
      calc (Aᵀ *ᵥ (A *ᵥ z)) ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ z))
          = (A *ᵥ z) ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ (A *ᵥ z))) := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
        _ = (A *ᵥ z) ⬝ᵥ ((A * Aᵀ) *ᵥ (A *ᵥ z)) := by rw [← Matrix.mulVec_mulVec]
        _ ≤ 2 * (G.maxDegree : ℝ) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := hq
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))
  have hinner : vecNorm (A *ᵥ z) ^ 2 ≤
      Real.sqrt (2 * (G.maxDegree : ℝ)) * vecNorm (A *ᵥ z) * vecNorm z := by
    rw [vecNorm_sq]
    calc (A *ᵥ z) ⬝ᵥ (A *ᵥ z)
        = (Aᵀ *ᵥ (A *ᵥ z)) ⬝ᵥ z := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ ≤ vecNorm (Aᵀ *ᵥ (A *ᵥ z)) * vecNorm z := dotProduct_le_vecNorm_mul_rhs _ z
      _ ≤ (Real.sqrt (2 * (G.maxDegree : ℝ)) * vecNorm (A *ᵥ z)) * vecNorm z :=
          mul_le_mul_of_nonneg_right hAt (vecNorm_nonneg z)
  rcases eq_or_lt_of_le (vecNorm_nonneg (A *ᵥ z)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg z)
  · exact le_of_mul_le_mul_left
      (by linarith [hinner] : vecNorm (A *ᵥ z) * vecNorm (A *ᵥ z) ≤
        vecNorm (A *ᵥ z) * (Real.sqrt (2 * (G.maxDegree : ℝ)) * vecNorm z)) hpos

/-- Operator-norm upper bound for `regNormalMatrix (graphIncMatrix src dst) ρ δ x s`:
`‖S_{ρ,δ}‖₂ ≤ δ + (2 / ρ) * G.maxDegree`. -/
theorem l2_opNorm_regNormalMatrix_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    ‖(regNormalMatrix (graphIncMatrix src dst) ρ δ x s).toEuclideanLin.toContinuousLinearMap‖ ≤
      δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  rw [regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ hxs]
  have hw0 : ∀ e, 0 ≤ x e / (s e + ρ * x e) := fun e ↦
    (div_pos (hxs e).1 (add_pos (hxs e).2 (mul_pos hρ (hxs e).1))).le
  have hwW : ∀ e, x e / (s e + ρ * x e) ≤ 1 / ρ := fun e ↦ by
    simpa only [regDiag_apply_same] using (regDiag_diag_lt_inv_rho hρ hxs e).le
  have hpsd : (shiftedWeightedLap src dst (fun e ↦ x e / (s e + ρ * x e)) δ).PosSemidef := by
    rw [shiftedWeightedLap_def]
    exact (posSemidef_weightedLapMatrix src dst hw0).add (Matrix.PosSemidef.one.smul hδ)
  rw [← hpsd.maxEigenvalue_eq_l2_opNorm]
  exact (maxEigenvalue_shiftedWeightedLap_le hG hwW (by positivity) hδ).trans_eq (by ring)

/-- Inverse Euclidean operator-norm bound for `sparsifiedNormalMatrix`:
`‖(S^{C_tμ}_{ρ,δ})⁻¹‖₂ ≤ 1 / δ`. -/
theorem l2_opNorm_sparsifiedNormalMatrix_inv_le [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) (Ct μ : ℝ) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    ‖(sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x
      s)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / δ := by
  rw [sparsifiedNormalMatrix_eq_shiftedWeightedLap]
  exact l2_opNorm_shiftedWeightedLap_inv_le src dst (sparsifiedRegWeights_nonneg hρ hxs) hδ

private lemma spectralCond_shiftedWeightedLap_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W δ : ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W) (hW : 0 ≤ W) (hδ : 0 < δ)
    (hpd : (shiftedWeightedLap src dst w δ).PosDef) :
    hpd.spectralCond ≤ 1 + (2 * W * (G.maxDegree : ℝ)) / δ := by
  by_cases hV : Nonempty V
  · have hq := fun u ↦ quadForm_shiftedWeightedLap_bounds (δ := δ) hG hw0 hwW hW u
    have hcond := hpd.spectralCond_le_of_rayleigh_bounds hδ (fun u ↦ (hq u).1) (fun u ↦ (hq u).2)
    refine hcond.trans_eq ?_
    field_simp [hδ.ne']
  · have _ : IsEmpty V := not_nonempty_iff.mp hV
    rw [Matrix.PosDef.spectralCond_def, Matrix.IsSymm.minEigenvalue_def,
      Set.range_eq_empty, Real.sInf_empty, div_zero]
    positivity

/-- Spectral condition-number bound `κ₂(S_{ρ,δ}) ≤ 1 + 2 * G.maxDegree / (δ * ρ)`. -/
theorem spectralCond_regNormal_le_inv_rho [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (posDef_regNormalMatrix (graphIncMatrix src dst) hρ hδ hxs).spectralCond ≤
      1 + (2 * (G.maxDegree : ℝ)) / (δ * ρ) := by
  have hS := regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ hxs
  have hpd_s : (shiftedWeightedLap src dst (fun e ↦ x e / (s e + ρ * x e)) δ).PosDef := by
    rw [← hS]; exact posDef_regNormalMatrix (graphIncMatrix src dst) hρ hδ hxs
  have heq : (posDef_regNormalMatrix (graphIncMatrix src dst) hρ hδ hxs).spectralCond =
      hpd_s.spectralCond := by
    simp only [Matrix.PosDef.spectralCond_def, hS]
  have hw0 : ∀ e, 0 ≤ x e / (s e + ρ * x e) := fun e ↦
    (div_pos (hxs e).1 (add_pos (hxs e).2 (mul_pos hρ (hxs e).1))).le
  have hwW : ∀ e, x e / (s e + ρ * x e) ≤ 1 / ρ := fun e ↦ by
    simpa only [regDiag_apply_same] using (regDiag_diag_lt_inv_rho hρ hxs e).le
  rw [heq]
  refine (spectralCond_shiftedWeightedLap_le hG hw0 hwW (by positivity) hδ hpd_s).trans_eq ?_
  field_simp [hρ.ne', hδ.ne']

/-- Spectral condition-number bound `κ₂(S^{C_tμ}_{ρ,δ}) ≤ 1 + 2 * G.maxDegree / (δ * ρ)`. -/
theorem spectralCond_sparsified_le_inv_rho [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (Ct μ : ℝ) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (posDef_sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ hρ.le hδ hxs).spectralCond ≤
      1 + (2 * (G.maxDegree : ℝ)) / (δ * ρ) := by
  have hS := sparsifiedNormalMatrix_eq_shiftedWeightedLap src dst Ct μ ρ δ x s
  have hpd_s : (shiftedWeightedLap src dst (sparsifiedRegWeights Ct μ ρ x s) δ).PosDef := by
    rw [← hS]; exact posDef_sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ hρ.le hδ hxs
  have heq :
      (posDef_sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ hρ.le hδ hxs).spectralCond =
        hpd_s.spectralCond := by
    simp only [Matrix.PosDef.spectralCond_def, hS]
  have hw0 := sparsifiedRegWeights_nonneg (Ct := Ct) (μ := μ) hρ.le hxs
  have hwW : ∀ e, sparsifiedRegWeights Ct μ ρ x s e ≤ 1 / ρ := fun e ↦
    (sparsifiedRegWeights_lt_inv_rho hρ hxs e).le
  rw [heq]
  refine (spectralCond_shiftedWeightedLap_le hG hw0 hwW (by positivity) hδ hpd_s).trans_eq ?_
  field_simp [hρ.ne', hδ.ne']

/-- Uniform spectral condition-number constant `max 1 (2 * dMax * (1 + μ₀ / ρ))` for Lemma 5. -/
noncomputable def spectralCondConst (dMax μ₀ ρ : ℝ) : ℝ :=
  max 1 (2 * dMax * (1 + μ₀ / ρ))

/-- Definitional unfolding of `spectralCondConst`. -/
theorem spectralCondConst_def (dMax μ₀ ρ : ℝ) :
    spectralCondConst dMax μ₀ ρ = max 1 (2 * dMax * (1 + μ₀ / ρ)) := rfl

/-- `spectralCondConst` is strictly positive for all arguments. -/
theorem spectralCondConst_pos (dMax μ₀ ρ : ℝ) :
    0 < spectralCondConst dMax μ₀ ρ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma spectralCond_inv_rho_to_mu_bound {dMax μ μ₀ ρ δ : ℝ}
    (hd : 0 ≤ dMax) (hμ0 : 0 ≤ μ) (hμ : μ ≤ μ₀) (hρ : 0 < ρ) (hδ : 0 < δ) :
    1 + (2 * dMax) / (δ * ρ) ≤ spectralCondConst dMax μ₀ ρ * (1 + 1 / (δ * (ρ + μ))) := by
  have h1 : (1 : ℝ) ≤ spectralCondConst dMax μ₀ ρ := le_max_left _ _
  have h2 : 2 * dMax * (1 + μ₀ / ρ) ≤ spectralCondConst dMax μ₀ ρ := le_max_right _ _
  have hden1 : 0 < ρ + μ := by linarith
  have hratio : 1 / ρ ≤ (1 + μ₀ / ρ) / (ρ + μ) := by
    rw [div_le_div_iff₀ hρ hden1]
    have hcalc : ρ * (1 + μ₀ / ρ) = ρ + μ₀ := by field_simp [hρ.ne']
    linarith
  have hterm : (2 * dMax) / (δ * ρ) ≤
      spectralCondConst dMax μ₀ ρ * (1 / (δ * (ρ + μ))) := by
    calc (2 * dMax) / (δ * ρ)
        = (2 * dMax / δ) * (1 / ρ) := by ring
      _ ≤ (2 * dMax / δ) * ((1 + μ₀ / ρ) / (ρ + μ)) :=
          mul_le_mul_of_nonneg_left hratio (div_nonneg (mul_nonneg two_pos.le hd) hδ.le)
      _ = (2 * dMax * (1 + μ₀ / ρ)) * (1 / (δ * (ρ + μ))) := by
          field_simp [hρ.ne', hδ.ne', hden1.ne']
      _ ≤ spectralCondConst dMax μ₀ ρ * (1 / (δ * (ρ + μ))) :=
          mul_le_mul_of_nonneg_right h2 (div_nonneg zero_le_one (mul_pos hδ hden1).le)
  linarith [h1, hterm]

/-- **Lemma 5 (, full matrix)**: for `0 ≤ μ ≤ μ₀`,
`κ₂(S_{ρ,δ}) ≤ spectralCondConst (G.maxDegree) μ₀ ρ * (1 + 1 / (δ * (ρ + μ)))`. -/
theorem spectralCond_regNormal_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {μ μ₀ ρ δ : ℝ} {x s : E → ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ μ₀) (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (posDef_regNormalMatrix (graphIncMatrix src dst) hρ hδ hxs).spectralCond ≤
      spectralCondConst (G.maxDegree : ℝ) μ₀ ρ * (1 + 1 / (δ * (ρ + μ))) :=
  (spectralCond_regNormal_le_inv_rho hG hρ hδ hxs).trans
    (spectralCond_inv_rho_to_mu_bound (Nat.cast_nonneg _) hμ0 hμ hρ hδ)

/-- **Lemma 5 (, sparsified matrix)**: for
`0 ≤ μ ≤ μ₀`,
`κ₂(S^{C_tμ}_{ρ,δ}) ≤ spectralCondConst (G.maxDegree) μ₀ ρ * (1 + 1 / (δ * (ρ + μ)))`. -/
theorem spectralCond_sparsified_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (Ct : ℝ) {μ μ₀ ρ δ : ℝ} {x s : E → ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ μ₀) (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (posDef_sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ hρ.le hδ hxs).spectralCond ≤
      spectralCondConst (G.maxDegree : ℝ) μ₀ ρ * (1 + 1 / (δ * (ρ + μ))) :=
  (spectralCond_sparsified_le_inv_rho hG Ct μ hρ hδ hxs).trans
    (spectralCond_inv_rho_to_mu_bound (Nat.cast_nonneg _) hμ0 hμ hρ hδ)

end Lemma5

/-! ### 4. Search-Direction Discrepancy (Theorem 7) and Proof-Step Counterexample -/

section Theorem7

variable {V E : Type*}

/-- Relative preconditioning discrepancy bound `‖I - S_{ρ,δ}⁻¹ S^{C_tμ}_{ρ,δ}‖₂ ≤`
`(2 * G.maxDegree / δ) * truncThreshold Ct μ ρ` from the proof of Theorem 7
(`main.tex:1123`). -/
theorem l2_opNorm_one_sub_regNormal_inv_mul_sparsified_le [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {src dst : E → V} (hG : IsGraphOrientation G src dst) (Ct μ : ℝ) {ρ δ : ℝ}
    {x s : E → ℝ} (hCt : 0 ≤ Ct) (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    ‖(1 - (regNormalMatrix (graphIncMatrix src dst) ρ δ x s)⁻¹ *
        sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s
      ).toEuclideanLin.toContinuousLinearMap‖ ≤
      (2 * (G.maxDegree : ℝ) / δ) * truncThreshold Ct μ ρ := by
  set A := graphIncMatrix src dst
  set S := regNormalMatrix A ρ δ x s
  set SHat := sparsifiedNormalMatrix A Ct μ ρ δ x s
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_regNormalMatrix A hρ hδ hxs)
  have hfac : (1 : Matrix V V ℝ) - S⁻¹ * SHat = S⁻¹ * (S - SHat) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul S hS_det]
  rw [hfac]
  have hmul := l2_opNorm_mul_le_opNorm S⁻¹ (S - SHat)
  have hSinv := l2_opNorm_regNormalMatrix_inv_le src dst hρ hδ hxs
  have hdiff := l2_opNorm_regNormalMatrix_sub_sparsified_le hG Ct μ δ hCt hμ hρ hxs
  have hbound :
      ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        ‖(S - SHat).toEuclideanLin.toContinuousLinearMap‖ ≤
        (1 / δ) * (2 * (G.maxDegree : ℝ) * truncThreshold Ct μ ρ) :=
    mul_le_mul hSinv hdiff (norm_nonneg _) (by positivity)
  exact (hmul.trans hbound).trans_eq (by ring)

/-- Resolvent operator-norm discrepancy bound
`‖(S^{C_tμ}_{ρ,δ})⁻¹ - S_{ρ,δ}⁻¹‖₂ ≤ (2 * G.maxDegree / δ²) * truncThreshold Ct μ ρ`. -/
theorem l2_opNorm_sparsified_inv_sub_regNormal_inv_le [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {src dst : E → V} (hG : IsGraphOrientation G src dst) (Ct μ : ℝ) {ρ δ : ℝ}
    {x s : E → ℝ} (hCt : 0 ≤ Ct) (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    ‖((sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s)⁻¹ -
        (regNormalMatrix (graphIncMatrix src dst) ρ δ x s)⁻¹
      ).toEuclideanLin.toContinuousLinearMap‖ ≤
      (2 * (G.maxDegree : ℝ) / δ ^ 2) * truncThreshold Ct μ ρ := by
  set A := graphIncMatrix src dst
  set S := regNormalMatrix A ρ δ x s
  set SHat := sparsifiedNormalMatrix A Ct μ ρ δ x s
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_regNormalMatrix A hρ hδ hxs)
  have hSHat_det : IsUnit SHat.det :=
    (Matrix.isUnit_iff_isUnit_det SHat).mp (isUnit_sparsifiedNormalMatrix A Ct μ hρ.le hδ hxs)
  have hres : SHat⁻¹ - S⁻¹ = SHat⁻¹ * (S - SHat) * S⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc SHat⁻¹ S S⁻¹,
      Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one,
      Matrix.nonsing_inv_mul SHat hSHat_det, Matrix.one_mul]
  rw [hres]
  have hmul1 := l2_opNorm_mul_le_opNorm (SHat⁻¹ * (S - SHat)) S⁻¹
  have hmul2 := l2_opNorm_mul_le_opNorm SHat⁻¹ (S - SHat)
  have hSHatinv := l2_opNorm_sparsifiedNormalMatrix_inv_le src dst Ct μ hρ.le hδ hxs
  have hdiff := l2_opNorm_regNormalMatrix_sub_sparsified_le hG Ct μ δ hCt hμ hρ hxs
  have hSinv := l2_opNorm_regNormalMatrix_inv_le src dst hρ hδ hxs
  have hb1 :
      ‖SHat⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        ‖(S - SHat).toEuclideanLin.toContinuousLinearMap‖ ≤
        (1 / δ) * (2 * (G.maxDegree : ℝ) * truncThreshold Ct μ ρ) :=
    mul_le_mul hSHatinv hdiff (norm_nonneg _) (by positivity)
  have hb2 :
      ‖(SHat⁻¹ * (S - SHat)).toEuclideanLin.toContinuousLinearMap‖ *
        ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
        ((1 / δ) * (2 * (G.maxDegree : ℝ) * truncThreshold Ct μ ρ)) * (1 / δ) :=
    mul_le_mul (hmul2.trans hb1) hSinv (norm_nonneg _)
      (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _))
          (truncThreshold_nonneg hCt hμ hρ.le)))
  exact (hmul1.trans hb2).trans_eq (by ring)

/-- **Theorem 7**: for every `v : V → ℝ`, writing
`(S^{C_tμ}_{ρ,δ})⁻¹ *ᵥ v = S_{ρ,δ}⁻¹ *ᵥ v + ψ` with `ψ := (S^{C_tμ}_{ρ,δ})⁻¹ *ᵥ v - S_{ρ,δ}⁻¹ *ᵥ v`,
we have `vecNorm ψ ≤ (2 * G.maxDegree / δ²) * truncThreshold Ct μ ρ * vecNorm v`. -/
theorem vecNorm_sparsified_inv_sub_regNormal_inv_le [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj]
    {src dst : E → V} (hG : IsGraphOrientation G src dst) (Ct μ : ℝ) {ρ δ : ℝ}
    {x s : E → ℝ} (hCt : 0 ≤ Ct) (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hxs : ∀ e, 0 < x e ∧ 0 < s e) (v : V → ℝ) :
    vecNorm ((sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s)⁻¹ *ᵥ v -
        (regNormalMatrix (graphIncMatrix src dst) ρ δ x s)⁻¹ *ᵥ v) ≤
      (2 * (G.maxDegree : ℝ) / δ ^ 2) * truncThreshold Ct μ ρ * vecNorm v := by
  rw [← Matrix.sub_mulVec]
  have h1 := vecNorm_mulVec_le_opNorm
    ((sparsifiedNormalMatrix (graphIncMatrix src dst) Ct μ ρ δ x s)⁻¹ -
      (regNormalMatrix (graphIncMatrix src dst) ρ δ x s)⁻¹) v
  have h2 := l2_opNorm_sparsified_inv_sub_regNormal_inv_le hG Ct μ hCt hμ hρ hδ hxs
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (vecNorm_nonneg v))

private lemma k3_triangle_graph_props :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := ![0, 1, 0]
    let dst : Fin 3 → Fin 3 := ![1, 2, 2]
    IsGraphOrientation G src dst ∧ G.Connected ∧ G.maxDegree = 2 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let src : Fin 3 → Fin 3 := ![0, 1, 0]
  let dst : Fin 3 → Fin 3 := ![1, 2, 2]
  have hG : IsGraphOrientation G src dst := by
    refine ⟨fun e ↦ by fin_cases e <;> decide,
      fun e₁ e₂ he ↦ by fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst] at he ⊢,
      fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact False.elim (hab rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact False.elim (hab rfl)
  have hconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable hab
  have hdeg : G.maxDegree = 2 := by decide
  exact ⟨hG, hconn, hdeg⟩

/-- **Proof-step counterexample on `K₃` (`main.tex:1128`)**: on a genuine feasible Beckmann OT
instance over connected `K₃` with an interior iterate `(x, y, s) ∈ InInfeasibleNbhd` (`μ = 37/200`,
`ρ = 1`, `δ = 1`, `C_t = 1/4`) and vector `v = ![1, 1, 0] ∈ ker (S - S_hat)`, we have
`(S - S_hat) *ᵥ v = 0` whereas `(S⁻¹ - S_hat⁻¹) *ᵥ v ≠ 0`, refuting the transposed proof-step
bound `‖(S⁻¹ - S_hat⁻¹) *ᵥ v‖ ≤ C * ‖S_hat⁻¹‖ * ‖S⁻¹‖ * ‖(S - S_hat) *ᵥ v‖` for every `C : ℝ`.
-/
theorem exists_k3_search_direction_proof_step_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := ![0, 1, 0]
    let dst : Fin 3 → Fin 3 := ![1, 2, 2]
    let A : Matrix (Fin 3) (Fin 3) ℝ := graphIncMatrix src dst
    ∃ (ρ₀ ρ₁ v : Fin 3 → ℝ) (c xk x s : Fin 3 → ℝ) (yk y : Fin 3 → ℝ)
      (ρ δ Ct γBar γUnder γP γD : ℝ),
      IsGraphOrientation G src dst ∧
      G.Connected ∧
      G.maxDegree = 2 ∧
      IsProbDist ρ₀ ∧ IsProbDist ρ₁ ∧ (∀ e, 0 ≤ c e) ∧
      IsBeckmannFeasible A ρ₀ ρ₁ x ∧
      0 < ρ ∧ 0 < δ ∧ 0 < Ct ∧ 1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧
      InInfeasibleNbhd A (ρ₁ - ρ₀) c ρ δ xk yk γBar γUnder γP γD x y s ∧
      let μ := compMeasure x s
      let S := regNormalMatrix A ρ δ x s
      let SHat := sparsifiedNormalMatrix A Ct μ ρ δ x s
      (S - SHat) *ᵥ v = 0 ∧
      (S⁻¹ - SHat⁻¹) *ᵥ v ≠ 0 ∧
      ∀ C : ℝ,
        C * ‖SHat⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ * vecNorm ((S - SHat) *ᵥ v) <
          vecNorm ((S⁻¹ - SHat⁻¹) *ᵥ v) := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let src : Fin 3 → Fin 3 := ![0, 1, 0]
  let dst : Fin 3 → Fin 3 := ![1, 2, 2]
  let A : Matrix (Fin 3) (Fin 3) ℝ := graphIncMatrix src dst
  let ρ₀ : Fin 3 → ℝ := ![101 / 200, 9 / 200, 90 / 200]
  let ρ₁ : Fin 3 → ℝ := ![0, 0, 1]
  let v : Fin 3 → ℝ := ![1, 1, 0]
  let x : Fin 3 → ℝ := ![1 / 200, 1 / 20, 1 / 2]
  let s : Fin 3 → ℝ := ![1, 1, 1]
  let c : Fin 3 → ℝ := s
  let xk : Fin 3 → ℝ := x
  let yk : Fin 3 → ℝ := 0
  let y : Fin 3 → ℝ := 0
  obtain ⟨hG, hconn, hdeg⟩ := k3_triangle_graph_props
  have hc_nn : ∀ e : Fin 3, 0 ≤ c e := fun e ↦ by fin_cases e <;> norm_num [c, s]
  have hxs : ∀ e : Fin 3, 0 < x e ∧ 0 < s e := fun e ↦ by
    fin_cases e <;> norm_num [x, s]
  have hρ₀ : IsProbDist ρ₀ :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₀],
      by simp [ρ₀, Fin.sum_univ_three]; norm_num⟩
  have hρ₁ : IsProbDist ρ₁ :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₁],
      by simp [ρ₁, Fin.sum_univ_three]⟩
  have hAx : A *ᵥ x = ρ₁ - ρ₀ := by
    ext i
    fin_cases i <;>
      simp [A, src, dst, x, ρ₀, ρ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hfeas : IsBeckmannFeasible A ρ₀ ρ₁ x := ⟨hAx, fun e ↦ (hxs e).1.le⟩
  have hprimal : ppmPrimalResidual A (ρ₁ - ρ₀) 1 yk x y = 0 := by
    ext i
    have hi := congrFun hAx i
    simp only [ppmPrimalResidual_apply, y, yk, Pi.zero_apply, mul_zero, add_zero, hi, sub_self]
  have hdual : ppmDualResidual A c 1 xk x y s = 0 := by
    ext e
    simp [ppmDualResidual_apply, xk, y, c]
  have hdot : x ⬝ᵥ s = 111 / 200 := by
    simp [dotProduct, Fin.sum_univ_three, x, s]; norm_num
  have hμ : compMeasure x s = 37 / 200 := by
    rw [compMeasure_eq_div, hdot]; norm_num
  have hnbhd : InInfeasibleNbhd A (ρ₁ - ρ₀) c 1 1 xk yk 3 (1 / 50) 1 1 x y s := by
    rw [inInfeasibleNbhd_iff, hprimal, hdual, vecNorm_zero, hμ, hdot]
    refine ⟨fun e ↦ (hxs e).1, fun e ↦ (hxs e).2, fun e ↦ ?_, by norm_num, by norm_num⟩
    fin_cases e <;> simp [x, s] <;> norm_num
  set S := regNormalMatrix A 1 1 x s
  set SHat := sparsifiedNormalMatrix A (1 / 4) (compMeasure x s) 1 1 x s
  have hthr : truncThreshold (1 / 4) (compMeasure x s) 1 = 37 / 948 := by
    rw [truncThreshold_def, hμ]; norm_num
  have htrunc0 : truncErrorWeights (1 / 4) (compMeasure x s) 1 x s 0 = 1 / 201 := by
    rw [truncErrorWeights_def, hthr]; simp [x, s]; norm_num
  have htrunc1 : truncErrorWeights (1 / 4) (compMeasure x s) 1 x s 1 = 0 := by
    rw [truncErrorWeights_def, hthr]; simp [x, s]; norm_num
  have htrunc2 : truncErrorWeights (1 / 4) (compMeasure x s) 1 x s 2 = 0 := by
    rw [truncErrorWeights_def, hthr]; simp [x, s]; norm_num
  have hsp0 : sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s 0 = 0 := by
    rw [sparsifiedRegWeights_def, hthr]; simp [x, s]; norm_num
  have hsp1 : sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s 1 = 1 / 21 := by
    rw [sparsifiedRegWeights_def, hthr]; simp [x, s]; norm_num
  have hsp2 : sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s 2 = 1 / 3 := by
    rw [sparsifiedRegWeights_def, hthr]; simp [x, s]; norm_num
  have hker : (S - SHat) *ᵥ v = 0 := by
    rw [regNormalMatrix_sub_sparsifiedNormalMatrix_eq_mul A (1 / 4) (compMeasure x s) 1
      zero_lt_one hxs, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdiag0 :
        Matrix.diagonal (truncErrorWeights (1 / 4) (compMeasure x s) 1 x s) *ᵥ (Aᵀ *ᵥ v) = 0 := by
      ext e
      rw [Matrix.mulVec_diagonal, graphIncMatrix_transpose_mulVec_apply]
      fin_cases e
      · simp [src, dst, v]
      · change truncErrorWeights (1 / 4) (compMeasure x s) 1 x s 1 * _ = 0
        rw [htrunc1, zero_mul]
      · change truncErrorWeights (1 / 4) (compMeasure x s) 1 x s 2 * _ = 0
        rw [htrunc2, zero_mul]
    rw [hdiag0, Matrix.mulVec_zero]
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_regNormalMatrix A zero_lt_one zero_lt_one hxs)
  have hSHat_det : IsUnit SHat.det :=
    (Matrix.isUnit_iff_isUnit_det SHat).mp
      (isUnit_sparsifiedNormalMatrix A (1 / 4) (compMeasure x s) zero_le_one zero_lt_one hxs)
  have hne : (S⁻¹ - SHat⁻¹) *ᵥ v ≠ 0 := by
    intro h0
    have hz_eq : S⁻¹ *ᵥ v = SHat⁻¹ *ᵥ v := sub_eq_zero.mp (by rwa [Matrix.sub_mulVec] at h0)
    set z := S⁻¹ *ᵥ v
    have hSz : S *ᵥ z = v := by
      rw [show z = S⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_det,
        Matrix.one_mulVec]
    have hSHatz : SHat *ᵥ z = v := by
      rw [hz_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv SHat hSHat_det, Matrix.one_mulVec]
    have hquad : z ⬝ᵥ ((S - SHat) *ᵥ z) = 0 := by
      rw [Matrix.sub_mulVec, hSz, hSHatz, sub_self, dotProduct_zero]
    rw [regNormalMatrix_sub_sparsifiedNormalMatrix src dst (1 / 4) (compMeasure x s) 1
      zero_lt_one hxs, dotProduct_weightedLapMatrix_mulVec, Fin.sum_univ_three,
      htrunc0, htrunc1, htrunc2] at hquad
    have hz01 : z 1 = z 0 := by
      simp [src, dst] at hquad
      nlinarith
    let u : Fin 3 → ℝ :=
      Matrix.diagonal (sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s) *ᵥ (Aᵀ *ᵥ z)
    have hu0 : u 0 = 0 := by
      rw [show u 0 = sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s 0 * (Aᵀ *ᵥ z) 0 from
        Matrix.mulVec_diagonal _ _ 0, hsp0, zero_mul]
    have hu1 : u 1 = (1 / 21 : ℝ) * (z 2 - z 1) := by
      rw [show u 1 = sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s 1 * (Aᵀ *ᵥ z) 1 from
        Matrix.mulVec_diagonal _ _ 1, hsp1, graphIncMatrix_transpose_mulVec_apply]
      rfl
    have hu2 : u 2 = (1 / 3 : ℝ) * (z 2 - z 0) := by
      rw [show u 2 = sparsifiedRegWeights (1 / 4) (compMeasure x s) 1 x s 2 * (Aᵀ *ᵥ z) 2 from
        Matrix.mulVec_diagonal _ _ 2, hsp2, graphIncMatrix_transpose_mulVec_apply]
      rfl
    have hSHat_vec : SHat *ᵥ z = A *ᵥ u + z := by
      simp only [SHat, sparsifiedNormalMatrix_def, sparsifiedRegDiag_def, Matrix.add_mulVec,
        one_smul, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, u]
    have hr0 := congrFun (hSHat_vec.symm.trans hSHatz) 0
    have hr1 := congrFun (hSHat_vec.symm.trans hSHatz) 1
    have hr2 := congrFun (hSHat_vec.symm.trans hSHatz) 2
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, src, dst,
      v] at hr0 hr1 hr2
    rw [hu0, hu1, hu2] at hr0 hr1 hr2
    norm_num at hr0 hr1 hr2
    linarith
  have hnorm_pos : 0 < vecNorm ((S⁻¹ - SHat⁻¹) *ᵥ v) :=
    lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm (mt vecNorm_eq_zero_iff.mp hne))
  refine ⟨ρ₀, ρ₁, v, c, xk, x, s, yk, y, 1, 1, 1 / 4, 3, 1 / 50, 1, 1,
    hG, hconn, hdeg, hρ₀, hρ₁, hc_nn, hfeas, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one, hnbhd, hker, hne, fun C ↦ ?_⟩
  change C * ‖SHat⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
      ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ * vecNorm ((S - SHat) *ᵥ v) <
    vecNorm ((S⁻¹ - SHat⁻¹) *ᵥ v)
  rw [hker, vecNorm_zero, mul_zero]
  exact hnorm_pos

end Theorem7

/-! ### 5. Uniform Bound on the Reduced Primal Right-Hand Side (`main.tex:1135–1173`) -/

section ReducedRhsPrimalBound

variable {V E : Type*}

/-- Uniform upper bound `C_9` for `vecNorm (reducedRhsPrimal ...)` from Lemma
(`main.tex:1135–1173`). -/
noncomputable def reducedRhsPrimalBoundConst
    (nA ρ γBar γUnder γP γD σ μ₀ nReal : ℝ) : ℝ :=
  (μ₀ * nReal) / γP +
    nA * ((μ₀ * nReal) / (ρ * γD) +
      (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
        Real.sqrt (μ₀ * nReal))

/-- Definitional unfolding of `reducedRhsPrimalBoundConst`. -/
theorem reducedRhsPrimalBoundConst_def (nA ρ γBar γUnder γP γD σ μ₀ nReal : ℝ) :
    reducedRhsPrimalBoundConst nA ρ γBar γUnder γP γD σ μ₀ nReal =
      (μ₀ * nReal) / γP +
        nA * ((μ₀ * nReal) / (ρ * γD) +
          (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
            Real.sqrt (μ₀ * nReal)) := rfl

/-- `reducedRhsPrimalBoundConst` is strictly positive under standard PS-IPM parameter hypotheses.
-/
theorem reducedRhsPrimalBoundConst_pos
    {nA ρ γBar γUnder γP γD σ μ₀ nReal : ℝ}
    (hnA : 0 ≤ nA) (hρ : 0 < ρ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ) (hμ₀ : 0 < μ₀) (hn : 0 < nReal) :
    0 < reducedRhsPrimalBoundConst nA ρ γBar γUnder γP γD σ μ₀ nReal := by
  rw [reducedRhsPrimalBoundConst_def]
  have h1 : 0 < (μ₀ * nReal) / γP := div_pos (mul_pos hμ₀ hn) hγP
  have h2 : 0 ≤ nA * ((μ₀ * nReal) / (ρ * γD) +
      (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
        Real.sqrt (μ₀ * nReal)) := by
    have hγBar_pos : 0 < γBar := by linarith
    positivity
  linarith

private lemma vecNorm_diag_mulVec_le [Fintype E] (d u : E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ e, |d e| ≤ B) :
    vecNorm (fun e ↦ d e * u e) ≤ B * vecNorm u := by
  have hsq : vecNorm (fun e ↦ d e * u e) ^ 2 ≤ (B * vecNorm u) ^ 2 := by
    rw [vecNorm_sq, mul_pow, vecNorm_sq, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1 : d e * u e * (d e * u e) = |d e| ^ 2 * (u e * u e) := by
      rw [sq_abs]; ring
    have h2 : |d e| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg (d e)]) (hd e)
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (mul_self_nonneg (u e))
  exact le_of_sq_le_sq hsq (mul_nonneg hB (vecNorm_nonneg u))

/-- **Reduced RHS Lemma (`main.tex:1135–1173`)**: at any iterate `(x, y, s) ∈ InInfeasibleNbhd`
with `compMeasure x s ≤ μ₀`, `vecNorm (reducedRhsPrimal ...)` is bounded above by
`reducedRhsPrimalBoundConst ‖A‖ ρ γBar γUnder γP γD σ μ₀ n`. -/
theorem vecNorm_reducedRhsPrimal_le [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    {A : Matrix V E ℝ} {b : V → ℝ} {c : E → ℝ} {ρ δ : ℝ} {xk : E → ℝ} {yk : V → ℝ}
    {γBar γUnder γP γD σ μ₀ : ℝ} {x : E → ℝ} {y : V → ℝ} {s : E → ℝ}
    (hρ : 0 < ρ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 ≤ σ) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀) :
    vecNorm (reducedRhsPrimal A b c ρ δ xk yk x y s σ) ≤
      reducedRhsPrimalBoundConst ‖A.toEuclideanLin.toContinuousLinearMap‖
        ρ γBar γUnder γP γD σ μ₀ (Fintype.card E : ℝ) := by
  set nR := (Fintype.card E : ℝ)
  set μ := compMeasure x s
  have hn_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < μ := hnbhd.compMeasure_pos
  have hdot_le : x ⬝ᵥ s ≤ μ₀ * nR := by
    rw [show μ = (x ⬝ᵥ s) / nR from compMeasure_eq_div x s, div_le_iff₀ hn_pos] at hμle
    exact hμle
  have hxs := hnbhd.xs_pos
  have hξp : vecNorm (rhsPrimal A b δ yk x y) ≤ (μ₀ * nR) / γP := by
    rw [rhsPrimal_def, vecNorm_neg, le_div_iff₀ hγP, mul_comm]
    exact hnbhd.primal_bound.trans hdot_le
  have hξd : vecNorm (rhsDual A c ρ xk x y s) ≤ (μ₀ * nR) / γD := by
    rw [rhsDual_def, vecNorm_neg, le_div_iff₀ hγD, mul_comm]
    exact hnbhd.dual_bound.trans hdot_le
  have hinv_reg := inv_ipmScalingInvDiag_add_smul_one hρ hxs
  have hd_le_inv_rho : ∀ e : E, |x e / (s e + ρ * x e)| ≤ 1 / ρ := fun e ↦ by
    have hpos : 0 < x e / (s e + ρ * x e) := by
      simpa only [regDiag_apply_same] using regDiag_diag_pos hρ hxs e
    have hlt : x e / (s e + ρ * x e) < 1 / ρ := by
      simpa only [regDiag_apply_same] using regDiag_diag_lt_inv_rho hρ hxs e
    rw [abs_of_pos hpos]
    exact hlt.le
  have hterm_d :
      vecNorm (regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s) ≤ (μ₀ * nR) / (ρ * γD) := by
    have heq : regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s =
        fun e ↦ (x e / (s e + ρ * x e)) * rhsDual A c ρ xk x y s e := by
      ext e; simp [regDiag_def, Matrix.mulVec_diagonal]
    rw [heq]
    have h1 := vecNorm_diag_mulVec_le (fun e ↦ x e / (s e + ρ * x e))
      (rhsDual A c ρ xk x y s) (by positivity) hd_le_inv_rho
    calc vecNorm (fun e ↦ (x e / (s e + ρ * x e)) * rhsDual A c ρ xk x y s e)
        ≤ (1 / ρ) * vecNorm (rhsDual A c ρ xk x y s) := h1
      _ ≤ (1 / ρ) * ((μ₀ * nR) / γD) := mul_le_mul_of_nonneg_left hξd (by positivity)
      _ = (μ₀ * nR) / (ρ * γD) := by ring
  have hterm_c :
      vecNorm (regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e)) ≤
        (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
          Real.sqrt (μ₀ * nR) := by
    let w : E → ℝ := fun e ↦ Real.sqrt (x e * s e) / (s e + ρ * x e)
    let u : E → ℝ := fun e ↦ σ * μ / Real.sqrt (x e * s e) - Real.sqrt (x e * s e)
    have heq : regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e) = fun e ↦ w e * u e := by
      ext e
      have hxe : 0 < x e := (hxs e).1
      have hse : 0 < s e := (hxs e).2
      have hxs_pos : 0 < x e * s e := mul_pos hxe hse
      simp only [regDiag_def, Matrix.mulVec_diagonal, rhsComp_apply, w, u]
      rw [show compMeasure x s = μ from rfl]
      field_simp [hxe.ne', (Real.sqrt_pos.mpr hxs_pos).ne']
      rw [Real.sq_sqrt hxs_pos.le]
    have hw_bound : ∀ e : E, |w e| ≤ 1 / (2 * Real.sqrt ρ) := fun e ↦ by
      have hxe : 0 < x e := (hxs e).1
      have hse : 0 < s e := (hxs e).2
      have hden : 0 < s e + ρ * x e := add_pos hse (mul_pos hρ hxe)
      have hw_nn : 0 ≤ w e := div_nonneg (Real.sqrt_nonneg _) hden.le
      have hamgm : 2 * Real.sqrt ρ * Real.sqrt (x e * s e) ≤ s e + ρ * x e := by
        have hsq_nn : 0 ≤ (Real.sqrt (s e) - Real.sqrt ρ * Real.sqrt (x e)) ^ 2 := sq_nonneg _
        have hexp :
            (Real.sqrt (s e) - Real.sqrt ρ * Real.sqrt (x e)) ^ 2 =
              Real.sqrt (s e) ^ 2 - 2 * Real.sqrt ρ * Real.sqrt (x e * s e) +
                (Real.sqrt ρ * Real.sqrt (x e)) ^ 2 := by
          rw [Real.sqrt_mul hxe.le (s e)]; ring
        have h1 : Real.sqrt (s e) ^ 2 = s e := Real.sq_sqrt hse.le
        have h2 : (Real.sqrt ρ * Real.sqrt (x e)) ^ 2 = ρ * x e := by
          rw [mul_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt hxe.le]
        linarith
      rw [abs_of_nonneg hw_nn, div_le_div_iff₀ hden (by positivity)]
      linarith
    have hu1 : vecNorm (fun e ↦ Real.sqrt (x e * s e)) ≤
        Real.sqrt γBar * Real.sqrt (μ₀ * nR) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [vecNorm_sq, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity), dotProduct]
      have hsum_eq : ∑ e : E, Real.sqrt (x e * s e) * Real.sqrt (x e * s e) = x ⬝ᵥ s :=
        Finset.sum_congr rfl fun e _ ↦ Real.mul_self_sqrt (mul_pos (hxs e).1 (hxs e).2).le
      rw [hsum_eq]
      calc x ⬝ᵥ s = 1 * (x ⬝ᵥ s) := (one_mul _).symm
        _ ≤ γBar * (μ₀ * nR) := mul_le_mul hγBar.le hdot_le (hnbhd.dotProduct_pos.le) (by linarith)
    have hu2 : vecNorm (fun e ↦ σ * μ / Real.sqrt (x e * s e)) ≤
        (σ / Real.sqrt γUnder) * Real.sqrt (μ₀ * nR) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [vecNorm_sq, mul_pow, div_pow, Real.sq_sqrt hγUnder.le, Real.sq_sqrt (by positivity),
        dotProduct]
      calc ∑ e : E, σ * μ / Real.sqrt (x e * s e) * (σ * μ / Real.sqrt (x e * s e))
          = ∑ e : E, (σ * μ) ^ 2 / (x e * s e) := Finset.sum_congr rfl fun e _ ↦ by
            rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (mul_pos (hxs e).1 (hxs e).2).le]
        _ ≤ ∑ _e : E, (σ * μ) ^ 2 / (γUnder * μ) := Finset.sum_le_sum fun e _ ↦
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγUnder hμ_pos) (hnbhd.comp_lower e)
        _ = (σ ^ 2 / γUnder) * (x ⬝ᵥ s) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              show μ = (x ⬝ᵥ s) / nR from compMeasure_eq_div x s,
              show (Fintype.card E : ℝ) = nR from rfl]
            field_simp [hn_pos.ne', hγUnder.ne']
        _ ≤ (σ ^ 2 / γUnder) * (μ₀ * nR) :=
            mul_le_mul_of_nonneg_left hdot_le (div_nonneg (sq_nonneg σ) hγUnder.le)
    have hu_bound : vecNorm u ≤ (Real.sqrt γBar + σ / Real.sqrt γUnder) * Real.sqrt (μ₀ * nR) := by
      have hu_eq : u = (fun e ↦ σ * μ / Real.sqrt (x e * s e)) +
          (fun e ↦ -Real.sqrt (x e * s e)) := by
        ext e; simp [u, sub_eq_add_neg]
      rw [hu_eq]
      have hneg :
          vecNorm (fun e ↦ -Real.sqrt (x e * s e)) = vecNorm (fun e ↦ Real.sqrt (x e * s e)) :=
        vecNorm_neg (fun e ↦ Real.sqrt (x e * s e))
      calc vecNorm ((fun e ↦ σ * μ / Real.sqrt (x e * s e)) + (fun e ↦ -Real.sqrt (x e * s e)))
          ≤ vecNorm (fun e ↦ σ * μ / Real.sqrt (x e * s e)) +
              vecNorm (fun e ↦ -Real.sqrt (x e * s e)) := vecNorm_add_le _ _
        _ ≤ (σ / Real.sqrt γUnder) * Real.sqrt (μ₀ * nR) +
              Real.sqrt γBar * Real.sqrt (μ₀ * nR) := by rw [hneg]; exact add_le_add hu2 hu1
        _ = (Real.sqrt γBar + σ / Real.sqrt γUnder) * Real.sqrt (μ₀ * nR) := by ring
    rw [heq]
    calc vecNorm (fun e ↦ w e * u e)
        ≤ (1 / (2 * Real.sqrt ρ)) * vecNorm u :=
          vecNorm_diag_mulVec_le w u (by positivity) hw_bound
      _ ≤ (1 / (2 * Real.sqrt ρ)) *
            ((Real.sqrt γBar + σ / Real.sqrt γUnder) * Real.sqrt (μ₀ * nR)) :=
          mul_le_mul_of_nonneg_left hu_bound (by positivity)
      _ = (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
            Real.sqrt (μ₀ * nR) := by ring
  have hsplit : reducedRhsPrimal A b c ρ δ xk yk x y s σ =
      rhsPrimal A b δ yk x y +
        -(A *ᵥ (regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e) +
          regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s)) := by
    rw [reducedRhsPrimal_def, hinv_reg, Matrix.mulVec_add, sub_eq_add_neg]
  rw [hsplit, reducedRhsPrimalBoundConst_def]
  have htri1 := vecNorm_add_le (rhsPrimal A b δ yk x y)
    (-(A *ᵥ (regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e) +
      regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s)))
  rw [vecNorm_neg] at htri1
  have hA := vecNorm_mulVec_le_opNorm A
    (regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e) +
      regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s)
  have htri2 := vecNorm_add_le (regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e))
    (regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s)
  have hA_mul :
      ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          vecNorm (regDiag ρ x s *ᵥ (fun e ↦ rhsComp x s σ e / x e) +
            regDiag ρ x s *ᵥ rhsDual A c ρ xk x y s) ≤
        ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ((μ₀ * nR) / (ρ * γD) +
            (1 / (2 * Real.sqrt ρ)) * (Real.sqrt γBar + σ / Real.sqrt γUnder) *
              Real.sqrt (μ₀ * nR)) :=
    mul_le_mul_of_nonneg_left (htri2.trans (by linarith [hterm_c, hterm_d])) (norm_nonneg _)
  linarith [htri1, hA, hA_mul, hξp]

/-- **Reduced RHS Lemma along an iterate sequence (`main.tex:1135–1173`)**: along any
`IsIPMIterateSeq` with `σBar ≤ 1` and `compMeasure (x 0) (s 0) ≤ μ₀`,
`vecNorm (reducedRhsPrimal ...)` is uniformly bounded by `reducedRhsPrimalBoundConst` for all
`j : ℕ`. -/
theorem uniform_boundedness_reducedRhsPrimal [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    {A : Matrix V E ℝ} {b : V → ℝ} {c : E → ℝ} {ρ δ : ℝ} {xk : E → ℝ} {yk : V → ℝ}
    {γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ} {x s dx ds : ℕ → E → ℝ}
    {y dy ζ : ℕ → V → ℝ} {α : ℕ → ℝ}
    (hρ : 0 < ρ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 ≤ σ) (hσBar1 : σBar ≤ 1) (hμ₀ : 0 < μ₀)
    (hinit : compMeasure (x 0) (s 0) ≤ μ₀)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    ∀ j : ℕ, vecNorm (reducedRhsPrimal A b c ρ δ xk yk (x j) (y j) (s j) σ) ≤
      reducedRhsPrimalBoundConst ‖A.toEuclideanLin.toContinuousLinearMap‖
        ρ γBar γUnder γP γD σ μ₀ (Fintype.card E : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro j
  have hμj : compMeasure (x j) (s j) ≤ μ₀ := by
    rw [compMeasure_eq_div, div_le_iff₀ hn_pos]
    rw [compMeasure_eq_div, div_le_iff₀ hn_pos] at hinit
    exact (hseq.dotProduct_le_init hσBar1 j).trans hinit
  exact vecNorm_reducedRhsPrimal_le hρ hγBar hγUnder hγP hγD hσ hμ₀ (hseq.mem_nbhd j) hμj

end ReducedRhsPrimalBound

end Papers.arxiv_2307_05186
