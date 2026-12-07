module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v3), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.GradientSmoothness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multi-Token Selection, Compiled-Source Discrepancy Counterexamples, and Non-Vacuity Witnesses

Formalization under standard Lean axioms of the multi-token selection lemma for concave
quadratic prediction heads, compiling counterexamples for the six statement discrepancies in the
compiled source, and intended-domain joint non-vacuity witnesses for Davoud Ataee Tarzanagh,
Yingcong Li, Christos Thrampoulidis, and Samet Oymak, *"Transformers as Support Vector Machines"*
(`arXiv:2308.16898v3`).

## Main declarations

- **Multi-token selection**: `quadHead`, `quadHead_def`, `quadHead_apply`, `directSimplexObj`,
  `directSimplexObj_def`, `directSimplexObj_eq`, `directSimplexObj_eq_of_orthonormal`,
  `existsUnique_min_directSimplexObj`, `multitoken_selection_card_bounds`,
  `multitoken_selection_existsUnique_card_bounds`.
- **Compiled-source discrepancy counterexamples**:
  `counterexample_lossAssumptionRaw_stationary`, `counterexample_factorized_lipschitz_linear`,
  `counterexample_factorized_lipschitz_right`,
  `counterexample_empty_neighbors_notMem_separatingCone`,
  `counterexample_attSVMStar_infeasible_rank_one`,
  `counterexample_seqAttSVM_frobenius_nonunique_rank_one`,
  `counterexample_glocal_cond_missing_mu`.
- **Intended-domain joint non-vacuity witnesses**:
  `joint_nonvacuity_global_and_local_gd`, `joint_nonvacuity_multitoken`.

## Source correspondence

- `sections/multitoken.tex` (`\label{sec when}`,
  `\eqref{tau description}`, `\eqref{direct opt}`): `quadHead`, `directSimplexObj`,
  `existsUnique_min_directSimplexObj`, `multitoken_selection_card_bounds`,
  `multitoken_selection_existsUnique_card_bounds`.
- Compiled-source discrepancy counterexamples:
  1. `sections/inductive_bias.tex`, `sections/sa-gd-converge.tex`:
  `counterexample_lossAssumptionRaw_stationary`.
  2. `sections/sa-gd-converge.tex` (`\label{lem:lip}`, `\eqref{eqn:lip:cons:erm}`),
     `supp/proof_convergence.tex` (`\eqref{eqn:objqk:lipcons}`):
     `counterexample_factorized_lipschitz_linear`, `counterexample_factorized_lipschitz_right`.
  3. `sections/sa-local-gd.tex`, `sections/local-reg-path.tex`
     (`\label{lemma cone main}`, `\eqref{cone alpha eq1}`):
     `counterexample_empty_neighbors_notMem_separatingCone`.
  4. `sections/inductive_bias.tex`, `sections/prelim.tex`
     (`\eqref{eqn:sattnsvm}`, `\eqref{eqn:sattnsvmst}`):
     `counterexample_attSVMStar_infeasible_rank_one`.
  5. `supp/proof_convergence.tex` (`\label{glocal cond}`, `\eqref{zero2:g:bound}`):
     `counterexample_glocal_cond_missing_mu`.
  6. `supp/reg_path_analysis.tex`:
     `counterexample_seqAttSVM_frobenius_nonunique_rank_one`.

## Formalization Notes

This module provides compiling Lean counterexamples on canonical carriers for all six
discrepancies in `arXiv:2308.16898v3`:
1. Raw Assumption A permits `ℓ(u) = -u ^ 3` with `deriv ℓ 0 = 0`,
   producing a stationary point at `W = 0` under Assumption B.
2. Lemma 4 states linear spectral-norm factorized Lipschitz bounds
   `Matrix.l2OpNorm Q * L_W` and `Matrix.l2OpNorm K * L_W`, whereas the true bounds scale
   quadratically in `Matrix.l2OpNorm Q` and `Matrix.l2OpNorm K`.
3. Definition 2 and Lemma 5 admit locally
   optimal indices whose support-neighbor set is empty in a sequence with higher-score tokens,
   excluding `W_mm` from `separatingCone` for every `ε > 0`.
4. Theorem 2 assumes only feasibility of `(Att-SVM)`, whereas
   rank-constrained `(Att-SVM_*)` can be infeasible for `m < d`.
5. Lemma 11 (`\label{glocal cond}`, `\eqref{zero2:g:bound}`) omits the factor `μ` from the
   normalized gradient correlation lower bound.
6. Corollary 2 claims uniqueness of the Frobenius-norm solution
   to `(SAtt-SVM)` for general `m ≤ d`, whereas the nonconvex rank constraint `W.rank ≤ m`
   allows multiple distinct minimum-Frobenius-norm solutions when `m < d`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Matrix and Norm Helpers -/

section PrivateHelpers

private lemma frobenius_norm_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) : ‖A‖ = |A 0 0| := by
  refine (sq_eq_sq₀ (norm_nonneg A) (abs_nonneg (A 0 0))).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]

private lemma frobenius_norm_sq_eq_sum {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) : ‖A‖ ^ 2 = ∑ i : p, ∑ j : q, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

private lemma norm_toLp_sq_eq_sum {p : Type*} [Fintype p] (x : p → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : p, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]

private lemma dotProduct_transpose_mulVec_comm {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (v : Fin d → ℝ) (s : Fin T → ℝ) :
    v ⬝ᵥ (Xᵀ *ᵥ s) = (X *ᵥ v) ⬝ᵥ s := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_sq_transpose_mulVec_of_orthonormal {T d : ℕ}
    {X : Matrix (Fin T) (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun t : Fin T ↦ WithLp.toLp 2 (X t))) (s : Fin T → ℝ) :
    ‖WithLp.toLp 2 (Xᵀ *ᵥ s)‖ ^ 2 = ∑ t : Fin T, s t ^ 2 := by
  have hvec : WithLp.toLp 2 (Xᵀ *ᵥ s) = ∑ t : Fin T, s t • WithLp.toLp 2 (X t) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← real_inner_self_eq_norm_sq, hvec, sum_inner]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_sum]
  have hterm (τ : Fin T) :
      ⟪s t • WithLp.toLp 2 (X t), s τ • WithLp.toLp 2 (X τ)⟫_ℝ =
        if τ = t then s t ^ 2 else 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rcases eq_or_ne τ t with rfl | h
    · rw [real_inner_self_eq_norm_sq, horth.1 τ]; simp [sq]
    · rw [horth.2 (Ne.symm h)]; simp [h]
  simp [hterm]

end PrivateHelpers

/-! ### 1. Multi-Token Selection with Concave Quadratic Head -/

section MultiTokenSelection

/-- Concave quadratic prediction head $h(x) = v^\top x - \lambda \|x\|_2^2$. -/
noncomputable def quadHead {d : ℕ} (v : Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ x - lam * ‖WithLp.toLp 2 x‖ ^ 2

lemma quadHead_def {d : ℕ} (v : Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) :
    quadHead v lam x = v ⬝ᵥ x - lam * ‖WithLp.toLp 2 x‖ ^ 2 := rfl

@[simp, grind =]
lemma quadHead_apply {d : ℕ} (v : Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) :
    quadHead v lam x = v ⬝ᵥ x - lam * ‖WithLp.toLp 2 x‖ ^ 2 := rfl

/-- Direct simplex objective $-h(X^\top s)$ associated to linear loss $\ell(u) = -u$,
label $Y = 1$, and concave quadratic prediction head `quadHead v lam`. -/
noncomputable def directSimplexObj {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (v : Fin d → ℝ)
    (lam : ℝ) (s : Fin T → ℝ) : ℝ :=
  -(quadHead v lam (Xᵀ *ᵥ s))

lemma directSimplexObj_def {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (v : Fin d → ℝ)
    (lam : ℝ) (s : Fin T → ℝ) :
    directSimplexObj X v lam s = -(quadHead v lam (Xᵀ *ᵥ s)) := rfl

/-- Expanded form of `directSimplexObj X v lam s`. -/
theorem directSimplexObj_eq {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (v : Fin d → ℝ)
    (lam : ℝ) (s : Fin T → ℝ) :
    directSimplexObj X v lam s = lam * ‖WithLp.toLp 2 (Xᵀ *ᵥ s)‖ ^ 2 - v ⬝ᵥ (Xᵀ *ᵥ s) := by
  rw [directSimplexObj_def, quadHead_apply]; ring

/-- Separable quadratic expansion of `directSimplexObj` when the rows of `X` are orthonormal. -/
theorem directSimplexObj_eq_of_orthonormal {T d : ℕ} {X : Matrix (Fin T) (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun t : Fin T ↦ WithLp.toLp 2 (X t))) (v : Fin d → ℝ)
    (lam : ℝ) (s : Fin T → ℝ) :
    directSimplexObj X v lam s = lam * (∑ t : Fin T, s t ^ 2) - (X *ᵥ v) ⬝ᵥ s := by
  rw [directSimplexObj_eq, norm_sq_transpose_mulVec_of_orthonormal horth s,
    dotProduct_transpose_mulVec_comm]

/-- Existence and uniqueness of the minimizer of `directSimplexObj X v lam` over the probability
simplex `{s : Fin T → ℝ | ProbabilityTheory.IsProbDist s}` for orthonormal tokens and `lam > 0`. -/
theorem existsUnique_min_directSimplexObj {T d : ℕ} (hT : 0 < T) {v : Fin d → ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun t : Fin T ↦ WithLp.toLp 2 (X t))) {lam : ℝ} (hlam : 0 < lam) :
    ∃! s_star : Fin T → ℝ,
      ProbabilityTheory.IsProbDist s_star ∧
      ∀ s : Fin T → ℝ, ProbabilityTheory.IsProbDist s →
        directSimplexObj X v lam s_star ≤ directSimplexObj X v lam s := by
  let S : Set (Fin T → ℝ) := {s | ProbabilityTheory.IsProbDist s}
  have hS_compact : IsCompact S := by
    have hS_eq :
        S = Set.range (fun t : Convexity.StdSimplex ℝ (Fin T) ↦ (t.weights : Fin T → ℝ)) := by
      ext s; exact ProbabilityTheory.isProbDist_iff_mem_stdSimplex
    rw [hS_eq]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin T)).continuous
  have hS_nonempty : S.Nonempty :=
    ⟨Pi.single (⟨0, hT⟩ : Fin T) (1 : ℝ), ProbabilityTheory.isProbDist_pi_single (⟨0, hT⟩ : Fin T)⟩
  have hcont : Continuous (directSimplexObj X v lam) := by
    have hfun : directSimplexObj X v lam =
        fun s : Fin T → ℝ ↦ lam * (∑ t : Fin T, s t ^ 2) - ∑ t : Fin T, (X *ᵥ v) t * s t := by
      ext s; rw [directSimplexObj_eq_of_orthonormal horth v lam s, dotProduct]
    rw [hfun]; fun_prop
  obtain ⟨s_star, hs_mem, hs_min⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  refine ⟨s_star, ⟨hs_mem, fun s hs ↦ hs_min hs⟩, ?_⟩
  rintro s₁ ⟨hs₁, hmin₁⟩
  let m : Fin T → ℝ := (1 / 2 : ℝ) • (s₁ + s_star)
  have hm_prob : ProbabilityTheory.IsProbDist m := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun t ↦ ?_, ?_⟩
    · simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith [hs₁.nonneg t, hs_mem.nonneg t]
    · simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, hs₁.sum_eq_one, hs_mem.sum_eq_one]; norm_num
  have hmid :
      directSimplexObj X v lam s₁ + directSimplexObj X v lam s_star -
          2 * directSimplexObj X v lam m =
        (lam / 2) * ∑ t : Fin T, (s₁ t - s_star t) ^ 2 := by
    rw [directSimplexObj_eq_of_orthonormal horth, directSimplexObj_eq_of_orthonormal horth,
      directSimplexObj_eq_of_orthonormal horth]
    have hquad :
        ∑ t : Fin T, s₁ t ^ 2 + ∑ t : Fin T, s_star t ^ 2 - 2 * ∑ t : Fin T, m t ^ 2 =
          (1 / 2 : ℝ) * ∑ t : Fin T, (s₁ t - s_star t) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hlin : (X *ᵥ v) ⬝ᵥ s₁ + (X *ᵥ v) ⬝ᵥ s_star - 2 * ((X *ᵥ v) ⬝ᵥ m) = 0 := by
      simp only [m, dotProduct_smul, dotProduct_add, smul_eq_mul]; ring
    calc lam * ∑ t : Fin T, s₁ t ^ 2 - (X *ᵥ v) ⬝ᵥ s₁ +
          (lam * ∑ t : Fin T, s_star t ^ 2 - (X *ᵥ v) ⬝ᵥ s_star) -
          2 * (lam * ∑ t : Fin T, m t ^ 2 - (X *ᵥ v) ⬝ᵥ m)
        = lam * (∑ t : Fin T, s₁ t ^ 2 + ∑ t : Fin T, s_star t ^ 2 - 2 * ∑ t : Fin T, m t ^ 2) -
          ((X *ᵥ v) ⬝ᵥ s₁ + (X *ᵥ v) ⬝ᵥ s_star - 2 * ((X *ᵥ v) ⬝ᵥ m)) := by ring
      _ = (lam / 2) * ∑ t : Fin T, (s₁ t - s_star t) ^ 2 := by rw [hquad, hlin]; ring
  have hle0 : (lam / 2) * ∑ t : Fin T, (s₁ t - s_star t) ^ 2 ≤ 0 := by
    have hmin_star : directSimplexObj X v lam s_star ≤ directSimplexObj X v lam m :=
      hs_min hm_prob
    linarith [hmin₁ m hm_prob, hmin_star]
  have hsum_eq : ∑ t : Fin T, (s₁ t - s_star t) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
  ext t
  have hsq0 : (s₁ t - s_star t) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ sq_nonneg (s₁ τ - s_star τ)).mp hsum_eq t
      (Finset.mem_univ t)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma directSimplexObj_first_order {T d : ℕ} {v : Fin d → ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun t : Fin T ↦ WithLp.toLp 2 (X t))) {lam : ℝ} (hlam : 0 < lam)
    {s_star : Fin T → ℝ} (hs_prob : ProbabilityTheory.IsProbDist s_star)
    (hmin : ∀ s : Fin T → ℝ, ProbabilityTheory.IsProbDist s →
      directSimplexObj X v lam s_star ≤ directSimplexObj X v lam s)
    {i j : Fin T} (hi : 0 < s_star i) :
    2 * lam * s_star i - (X *ᵥ v) i ≤ 2 * lam * s_star j - (X *ᵥ v) j := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · by_contra hlt
    push Not at hlt
    let γ : Fin T → ℝ := X *ᵥ v
    let δ : ℝ := (2 * lam * s_star i - γ i) - (2 * lam * s_star j - γ j)
    have hδ : 0 < δ := sub_pos.mpr hlt
    let ε : ℝ := min (s_star i) (δ / (4 * lam))
    have hε_pos : 0 < ε := lt_min hi (div_pos hδ (by positivity))
    have hε_le_s : ε ≤ s_star i := min_le_left _ _
    have hε_le_δ : 2 * lam * ε ≤ δ / 2 := by
      have h1 : ε ≤ δ / (4 * lam) := min_le_right _ _
      have h2 : ε * (4 * lam) ≤ δ := (le_div_iff₀ (by positivity)).mp h1
      linarith
    let s' : Fin T → ℝ := fun t ↦
      s_star t + (if t = j then ε else 0) - (if t = i then ε else 0)
    have hs'_prob : ProbabilityTheory.IsProbDist s' := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun t ↦ ?_, ?_⟩
      · simp only [s']
        by_cases hti : t = i
        · simp only [hti, hij, ↓reduceIte]; linarith
        · by_cases htj : t = j
          · simp only [htj, Ne.symm hij, ↓reduceIte]; linarith [hs_prob.nonneg j]
          · simp [hti, htj, hs_prob.nonneg t]
      · simp only [s', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, hs_prob.sum_eq_one]; ring
    have hsq_diff :
        ∑ t : Fin T, s' t ^ 2 - ∑ t : Fin T, s_star t ^ 2 =
          2 * ε * (s_star j - s_star i) + 2 * ε ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm (t : Fin T) :
          s' t ^ 2 - s_star t ^ 2 =
            (if t = j then 2 * ε * s_star j + ε ^ 2 else 0) +
            (if t = i then -2 * ε * s_star i + ε ^ 2 else 0) := by
        simp only [s']
        by_cases htj : t = j
        · simp only [htj, Ne.symm hij, ↓reduceIte]; ring
        · by_cases hti : t = i
          · simp only [hti, hij, ↓reduceIte]; ring
          · simp [hti, htj]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    have hlin_diff : γ ⬝ᵥ s' - γ ⬝ᵥ s_star = ε * (γ j - γ i) := by
      rw [← dotProduct_sub]
      simp only [dotProduct, Pi.sub_apply, s']
      have hterm (t : Fin T) :
          γ t * (s_star t + (if t = j then ε else 0) - (if t = i then ε else 0) - s_star t) =
            (if t = j then γ j * ε else 0) - (if t = i then γ i * ε else 0) := by
        by_cases htj : t = j
        · simp only [htj, Ne.symm hij, ↓reduceIte]; ring
        · by_cases hti : t = i
          · simp only [hti, hij, ↓reduceIte]; ring
          · simp [hti, htj]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    have hobj_diff :
        directSimplexObj X v lam s' - directSimplexObj X v lam s_star =
          ε * (2 * lam * ε - δ) := by
      rw [directSimplexObj_eq_of_orthonormal horth, directSimplexObj_eq_of_orthonormal horth]
      change lam * (∑ t : Fin T, s' t ^ 2) - γ ⬝ᵥ s' -
          (lam * (∑ t : Fin T, s_star t ^ 2) - γ ⬝ᵥ s_star) = _
      have halg :
          lam * (∑ t : Fin T, s' t ^ 2) - γ ⬝ᵥ s' -
            (lam * (∑ t : Fin T, s_star t ^ 2) - γ ⬝ᵥ s_star) =
          lam * (∑ t : Fin T, s' t ^ 2 - ∑ t : Fin T, s_star t ^ 2) - (γ ⬝ᵥ s' - γ ⬝ᵥ s_star) := by
        ring
      rw [halg, hsq_diff, hlin_diff]; dsimp only [δ]; ring
    have hneg : directSimplexObj X v lam s' - directSimplexObj X v lam s_star < 0 := by
      rw [hobj_diff]; exact mul_neg_of_pos_of_neg hε_pos (by linarith)
    linarith [hmin s' hs'_prob]

/-- Multi-token selection cardinality bounds for a concave quadratic prediction head on
orthonormal tokens with non-increasing scores: whenever `lam` lies strictly between the first
score gap and `(τ / 2)` times the `τ`-th score gap (with `2 ≤ τ < T`), any simplex minimizer
selects at least `2` and at most `τ` tokens. -/
theorem multitoken_selection_card_bounds {T d : ℕ} {v : Fin d → ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun t : Fin T ↦ WithLp.toLp 2 (X t)))
    (hmono : Antitone (X *ᵥ v))
    {τ : ℕ} (hτ_ge : 2 ≤ τ) (hτ_lt : τ < T) {lam : ℝ}
    (hlam_lo : (X *ᵥ v) ⟨0, by omega⟩ - (X *ᵥ v) ⟨1, by omega⟩ < lam)
    (hlam_hi : lam < ((τ : ℝ) *
      ((X *ᵥ v) ⟨τ - 1, by omega⟩ - (X *ᵥ v) ⟨τ, by omega⟩)) / 2)
    {s_star : Fin T → ℝ} (hs_prob : ProbabilityTheory.IsProbDist s_star)
    (hmin : ∀ s : Fin T → ℝ, ProbabilityTheory.IsProbDist s →
      directSimplexObj X v lam s_star ≤ directSimplexObj X v lam s) :
    2 ≤ (Finset.univ.filter fun t : Fin T ↦ s_star t ≠ 0).card ∧
      (Finset.univ.filter fun t : Fin T ↦ s_star t ≠ 0).card ≤ τ := by
  let γ : Fin T → ℝ := X *ᵥ v
  have hlam_pos : 0 < lam := by
    have h01 : γ ⟨1, by omega⟩ ≤ γ ⟨0, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
    linarith
  let supp : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ s_star t ≠ 0
  have hupper : supp.card ≤ τ := by
    let A : Finset (Fin T) := Finset.univ.filter fun j : Fin T ↦ j.val < τ
    have hA_card : A.card = τ := by
      rw [← Fintype.card_fin τ]
      refine Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin τ))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin τ → ℕ) h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    have hsub : supp ⊆ A := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ t, ?_⟩
      by_contra hnotlt
      have hτ_le : τ ≤ t.val := Nat.le_of_not_lt hnotlt
      have hst_pos : 0 < s_star t := lt_of_le_of_ne (hs_prob.nonneg t) ht.2.symm
      have hA_ne : A.Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < τ; omega⟩⟩
      have hlt_each : ∀ j ∈ A, γ ⟨τ - 1, by omega⟩ - γ ⟨τ, by omega⟩ < 2 * lam * s_star j := by
        intro j hj
        have hj_lt : j.val < τ := (Finset.mem_filter.mp hj).2
        have hfo := directSimplexObj_first_order horth hlam_pos hs_prob hmin (j := j) hst_pos
        have hγj : γ ⟨τ - 1, by omega⟩ ≤ γ j := hmono (show j.val ≤ τ - 1 by omega)
        have hγt : γ t ≤ γ ⟨τ, by omega⟩ := hmono (show τ ≤ t.val from hτ_le)
        nlinarith
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hA_ne hlt_each
      rw [Finset.sum_const, nsmul_eq_mul, hA_card, ← Finset.mul_sum] at hsum_lt
      have hsum_le : ∑ j ∈ A, s_star j ≤ 1 := by
        rw [← hs_prob.sum_eq_one]
        exact Finset.sum_le_univ_sum_of_nonneg hs_prob.nonneg
      nlinarith
    exact (Finset.card_le_card hsub).trans_eq hA_card
  have hlower : 2 ≤ supp.card := by
    by_contra hlt2
    obtain ⟨i₀, hi₀_pos⟩ := hs_prob.exists_pos
    have hsupp_pos : 1 ≤ supp.card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_pos.ne'⟩⟩
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : supp.card = 1)
    have hzero_ne : ∀ t : Fin T, t ≠ i → s_star t = 0 := by
      intro t ht; by_contra hne
      have hmem : t ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩
      rw [hi_eq, Finset.mem_singleton] at hmem; exact ht hmem
    have hsi_one : s_star i = 1 := by
      have hsum : ∑ t : Fin T, s_star t = s_star i :=
        Finset.sum_eq_single i (fun t _ ht ↦ hzero_ne t ht) (fun h ↦ absurd (Finset.mem_univ i) h)
      linarith [hs_prob.sum_eq_one]
    have hsi_pos : 0 < s_star i := by linarith
    by_cases hi0 : i.val = 0
    · have hγi0 : (X *ᵥ v) i = (X *ᵥ v) ⟨0, by omega⟩ := congrArg (X *ᵥ v) (Fin.ext hi0)
      have hne1 : (⟨1, by omega⟩ : Fin T) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hfo := directSimplexObj_first_order horth hlam_pos hs_prob hmin
        (j := ⟨1, by omega⟩) hsi_pos
      rw [hsi_one, hzero_ne ⟨1, by omega⟩ hne1, hγi0] at hfo; linarith
    · have hne0 : (⟨0, by omega⟩ : Fin T) ≠ i := fun h ↦ hi0 (congrArg Fin.val h).symm
      have hfo := directSimplexObj_first_order horth hlam_pos hs_prob hmin
        (j := ⟨0, by omega⟩) hsi_pos
      rw [hsi_one, hzero_ne ⟨0, by omega⟩ hne0] at hfo
      have hγi : γ i ≤ γ ⟨0, by omega⟩ := hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
      linarith
  exact ⟨hlower, hupper⟩

/-- Combined existence, uniqueness, and support-cardinality bounds for multi-token selection with a
concave quadratic prediction head on orthonormal tokens. -/
theorem multitoken_selection_existsUnique_card_bounds {T d : ℕ} {v : Fin d → ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun t : Fin T ↦ WithLp.toLp 2 (X t)))
    (hmono : Antitone (X *ᵥ v))
    {τ : ℕ} (hτ_ge : 2 ≤ τ) (hτ_lt : τ < T) {lam : ℝ}
    (hlam_lo : (X *ᵥ v) ⟨0, by omega⟩ - (X *ᵥ v) ⟨1, by omega⟩ < lam)
    (hlam_hi : lam < ((τ : ℝ) *
      ((X *ᵥ v) ⟨τ - 1, by omega⟩ - (X *ᵥ v) ⟨τ, by omega⟩)) / 2) :
    ∃! s_star : Fin T → ℝ,
      ProbabilityTheory.IsProbDist s_star ∧
      (∀ s : Fin T → ℝ, ProbabilityTheory.IsProbDist s →
        directSimplexObj X v lam s_star ≤ directSimplexObj X v lam s) ∧
      2 ≤ (Finset.univ.filter fun t : Fin T ↦ s_star t ≠ 0).card ∧
      (Finset.univ.filter fun t : Fin T ↦ s_star t ≠ 0).card ≤ τ := by
  have hT : 0 < T := by omega
  have hlam_pos : 0 < lam := by
    have h01 : (X *ᵥ v) ⟨1, by omega⟩ ≤ (X *ᵥ v) ⟨0, by omega⟩ :=
      hmono (Fin.mk_le_mk.mpr (by omega))
    linarith
  obtain ⟨s_star, ⟨hs_prob, hmin⟩, huniq⟩ := existsUnique_min_directSimplexObj hT horth hlam_pos
  obtain ⟨hlo, hhi⟩ :=
    multitoken_selection_card_bounds horth hmono hτ_ge hτ_lt hlam_lo hlam_hi hs_prob hmin
  exact ⟨s_star, ⟨hs_prob, hmin, hlo, hhi⟩, fun s ⟨hs, hms, _, _⟩ ↦ huniq s ⟨hs, hms⟩⟩

end MultiTokenSelection

/-! ### 2. Compiling Counterexamples for Compiled-Source Discrepancies -/

section ErrataCounterexamples

/-- Counterexample showing that raw loss smoothness without strict derivative negativity permits a
strictly decreasing smooth loss (`ℓ(u) = -u ^ 3`) under which `W = 0` is a stationary point of
`empRiskW` and gradient descent remains fixed at `0`, even when binary labels, unique optimal
tokens, `TokenScoreAssumption`, and `IsAttSVM` all hold. -/
theorem counterexample_lossAssumptionRaw_stationary :
    ∃ (ℓ : ℝ → ℝ) (v : Fin 1 → ℝ) (Y : Fin 1 → ℝ)
      (X : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 1 → (Fin 1 → ℝ))
      (opt : Fin 1 → Fin 2) (W_mm : Matrix (Fin 1) (Fin 1) ℝ),
      IsBinaryLabel Y ∧ LossAssumptionRaw ℓ ∧ TokenScoreAssumption v Y X z opt ∧
      IsAttSVM X z opt W_mm ∧ gradient (empRiskW ℓ v Y X z) 0 = 0 ∧
      ∀ (η : ℝ) (k : ℕ), gdIterateW ℓ v Y X z η 0 k = 0 := by
  let ℓ : ℝ → ℝ := fun u ↦ -u ^ 3
  let v : Fin 1 → ℝ := fun _ ↦ 1
  let Y : Fin 1 → ℝ := fun _ ↦ 1
  let X : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun (t : Fin 2) (_ : Fin 1) ↦ if t = 0 then (1 : ℝ) else -1
  let z : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
  let opt : Fin 1 → Fin 2 := fun _ ↦ 0
  let W_mm : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hY : IsBinaryLabel Y := fun _ ↦ Or.inl rfl
  have hℓ : LossAssumptionRaw ℓ := lossAssumptionRaw_neg_cube
  have hopt : ∀ i : Fin 1, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i) := by
    intro i t ht; fin_cases i; fin_cases t
    · exact absurd rfl ht
    · simp [tokenScore_apply, v, Y, X, opt, dotProduct]
  have hactive : ∀ (i : Fin 1) (t : Fin 2), t ≠ opt i →
      (X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1 := by
    intro i t ht; fin_cases i; fin_cases t
    · exact absurd rfl ht
    · simp [X, z, opt, W_mm, Matrix.mulVec, dotProduct]; norm_num
  have hsvm : IsAttSVM X z opt W_mm := by
    rw [isAttSVM_iff]
    refine ⟨(separatesTokens_iff X z opt W_mm).mpr fun i t ht ↦ (hactive i t ht).ge,
      fun W' hW' ↦ ?_⟩
    have h1 := (separatesTokens_iff X z opt W').mp hW' 0 1 (by decide)
    simp only [X, z, opt, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
      Matrix.of_apply, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, mul_one] at h1
    rw [frobenius_norm_fin_one, frobenius_norm_fin_one]
    have hWmm0 : W_mm 0 0 = 1 / 2 := rfl
    rw [hWmm0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (by linarith : (1 / 2 : ℝ) ≤ W' 0 0).trans (le_abs_self _)
  have hgrad0 : gradient (empRiskW ℓ v Y X z) 0 = 0 := by
    rw [gradient_empRiskW hℓ.1 0, empRiskWGrad_def]
    have hscore0 : Y 0 * (v ⬝ᵥ attnOutput (X 0) 0 (z 0)) = 0 := by
      simp only [attnOutput_def, attnProbs_def, attnLogits_def, softmaxVec_apply,
        Matrix.zero_mulVec, Matrix.mulVec_zero, Pi.zero_apply, Real.exp_zero,
        Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one,
        X, v, Y, Matrix.of_apply, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
      ring
    have hderiv0 : deriv ℓ 0 = 0 := by simp [ℓ]
    simp [hscore0, hderiv0]
  have hgd : ∀ (η : ℝ) (k : ℕ), gdIterateW ℓ v Y X z η 0 k = 0 := by
    intro η k
    induction k with
    | zero => exact gdIterateW_zero ℓ v Y X z η 0
    | succ k ih => rw [gdIterateW_succ, ih, hgrad0, smul_zero, sub_zero]
  exact ⟨ℓ, v, Y, X, z, opt, W_mm, hY, hℓ, ⟨hopt, Or.inl ⟨W_mm, hsvm, hactive⟩⟩, hsvm, hgrad0, hgd⟩

private def unitSeqX : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun (t : Fin 2) (_ : Fin 1) ↦ if t = 0 then (1 : ℝ) else 0

private lemma gradW_unitSeq_apply (W : Matrix (Fin 1) (Fin 1) ℝ) :
    gradient (empRiskW (fun u : ℝ ↦ -u) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
      unitSeqX (fun _ _ : Fin 1 ↦ 1)) W 0 0 =
      -(Real.exp (W 0 0) / (Real.exp (W 0 0) + 1) ^ 2) := by
  rw [gradient_empRiskW lossAssumption_neg_id.1 W, empRiskWGrad_def]
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ -x) u = -1 := fun u ↦ by simp
  have hl0 : attnLogits (unitSeqX 0) W (fun _ ↦ 1) 0 = W 0 0 := by
    simp [attnLogits_apply, unitSeqX, Matrix.mulVec, dotProduct]
  have hl1 : attnLogits (unitSeqX 0) W (fun _ ↦ 1) 1 = 0 := by
    simp [attnLogits_apply, unitSeqX, Matrix.mulVec, dotProduct]
  have hs0 : softmaxVec (attnLogits (unitSeqX 0) W (fun _ ↦ 1)) 0 =
      Real.exp (W 0 0) / (Real.exp (W 0 0) + 1) := by
    rw [softmaxVec_apply, Fin.sum_univ_two, hl0, hl1, Real.exp_zero]
  have hS00 : softmaxJacobian (attnLogits (unitSeqX 0) W (fun _ ↦ 1)) 0 0 =
      Real.exp (W 0 0) / (Real.exp (W 0 0) + 1) ^ 2 := by
    simp only [softmaxJacobian_apply, ↓reduceIte, hs0]
    have hpos : 0 < Real.exp (W 0 0) + 1 := by positivity
    field_simp [hpos.ne']; ring
  have hX00 : unitSeqX 0 0 0 = 1 := rfl
  have hX10 : unitSeqX 0 1 0 = 0 := rfl
  rw [Fin.sum_univ_one, Nat.cast_one, one_div_one, one_smul, hd]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Pi.smul_apply, smul_eq_mul, hX00, hX10, hS00]
  ring

private lemma factorized_lipschitz_gap {L q : ℝ} (hL : 0 ≤ L) (hq : q = 20 * L + 1) :
    q * L * q⁻¹ < |-(1 / 4 : ℝ) * q - -(Real.exp 1 / (Real.exp 1 + 1) ^ 2) * q| := by
  have hq_pos : 0 < q := by linarith
  have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hden : 0 < (Real.exp 1 + 1) ^ 2 := by positivity
  have hgap : (1 / 20 : ℝ) < 1 / 4 - Real.exp 1 / (Real.exp 1 + 1) ^ 2 := by
    have hlt : Real.exp 1 / (Real.exp 1 + 1) ^ 2 < 1 / 5 := by rw [div_lt_iff₀ hden]; nlinarith
    linarith
  have hdiff : -(1 / 4 : ℝ) * q - -(Real.exp 1 / (Real.exp 1 + 1) ^ 2) * q =
      -(q * (1 / 4 - Real.exp 1 / (Real.exp 1 + 1) ^ 2)) := by ring
  rw [hdiff, abs_neg, abs_of_pos (mul_pos hq_pos (by linarith))]
  have hcancel : q * L * q⁻¹ = L := by field_simp [hq_pos.ne']
  rw [hcancel]; nlinarith

/-- Counterexample showing that the left partial gradient `∇_K L(K, Q)` is not globally
`(Matrix.l2OpNorm Q * lipConstW v X z M₁ M₀)`-Lipschitz in `K` for any nonnegative `M₁, M₀`,
because the true Lipschitz constant scales quadratically as
`Matrix.l2OpNorm Q ^ 2 * lipConstW v X z M₁ M₀`. -/
theorem counterexample_factorized_lipschitz_linear :
    ∃ (ℓ : ℝ → ℝ) (v : Fin 1 → ℝ) (Y : Fin 1 → ℝ)
      (X : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 1 → (Fin 1 → ℝ)),
      LossAssumption ℓ ∧ IsBinaryLabel Y ∧
      (∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ 1) ∧
      (∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
          |deriv ℓ u - deriv ℓ w| ≤ 0 * |u - w|) ∧
      ∀ M₁ M₀ : ℝ, 0 ≤ M₁ → 0 ≤ M₀ →
        ∃ Q K₁ K₂ : Matrix (Fin 1) (Fin 1) ℝ,
          Matrix.l2OpNorm Q * lipConstW v X z M₁ M₀ * ‖K₁ - K₂‖ <
            ‖gradient (fun K ↦ empRiskKQ ℓ v Y X z K Q) K₁ -
              gradient (fun K ↦ empRiskKQ ℓ v Y X z K Q) K₂‖ := by
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ -x) u = -1 := fun u ↦ by simp
  refine ⟨fun u ↦ -u, fun _ ↦ 1, fun _ ↦ 1, unitSeqX, fun _ _ ↦ 1,
    lossAssumption_neg_id, fun _ ↦ Or.inl rfl,
    fun u _ ↦ by rw [hd]; norm_num, fun u _ w _ ↦ by rw [hd, hd]; norm_num,
    fun M₁ M₀ hM₁ hM₀ ↦ ?_⟩
  let L : ℝ := lipConstW (fun _ : Fin 1 ↦ 1) unitSeqX (fun _ _ : Fin 1 ↦ 1) M₁ M₀
  have hL : 0 ≤ L := lipConstW_nonneg _ _ _ hM₁ hM₀
  let q : ℝ := 20 * L + 1
  have hq_pos : 0 < q := by linarith
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ q
  let K₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ q⁻¹
  refine ⟨Q, K₁, K₂, ?_⟩
  have hQ_eq : Q = Matrix.single (0 : Fin 1) (0 : Fin 1) q := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Matrix.single]
  have hQ_norm : Matrix.l2OpNorm Q = q := by
    rw [hQ_eq, Matrix.l2OpNorm_single, Real.norm_of_nonneg hq_pos.le]
  have hK_norm : ‖K₁ - K₂‖ = q⁻¹ := by
    rw [frobenius_norm_fin_one]; simp [K₁, K₂, abs_of_pos (inv_pos.mpr hq_pos)]
  have hmul1 : K₁ * Qᵀ = 0 := by simp [K₁]
  have hmul2 : (K₂ * Qᵀ) 0 0 = 1 := by
    simp [K₂, Q, Matrix.mul_apply, inv_mul_cancel₀ hq_pos.ne']
  rw [hQ_norm, hK_norm, gradient_empRiskKQ_left lossAssumption_neg_id.1 K₁ Q,
    gradient_empRiskKQ_left lossAssumption_neg_id.1 K₂ Q, frobenius_norm_fin_one]
  have hg1 : (gradient (empRiskW (fun u ↦ -u) (fun _ ↦ 1) (fun _ ↦ 1) unitSeqX (fun _ _ ↦ 1))
      (K₁ * Qᵀ) * Q) 0 0 = -(1 / 4 : ℝ) * q := by
    rw [hmul1, Matrix.mul_apply, Fin.sum_univ_one, gradW_unitSeq_apply, Matrix.zero_apply,
      Real.exp_zero]
    simp only [Q, Matrix.of_apply]; ring
  have hg2 : (gradient (empRiskW (fun u ↦ -u) (fun _ ↦ 1) (fun _ ↦ 1) unitSeqX (fun _ _ ↦ 1))
      (K₂ * Qᵀ) * Q) 0 0 = -(Real.exp 1 / (Real.exp 1 + 1) ^ 2) * q := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, gradW_unitSeq_apply, hmul2]; simp [Q]
  rw [Matrix.sub_apply, hg1, hg2]
  exact factorized_lipschitz_gap hL rfl

/-- Symmetric counterexample showing that the right partial gradient `∇_Q L(K, Q)` is not globally
`(Matrix.l2OpNorm K * lipConstW v X z M₁ M₀)`-Lipschitz in `Q` for any nonnegative `M₁, M₀`,
because the true Lipschitz constant scales quadratically as
`Matrix.l2OpNorm K ^ 2 * lipConstW v X z M₁ M₀`. -/
theorem counterexample_factorized_lipschitz_right :
    ∃ (ℓ : ℝ → ℝ) (v : Fin 1 → ℝ) (Y : Fin 1 → ℝ)
      (X : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 1 → (Fin 1 → ℝ)),
      LossAssumption ℓ ∧ IsBinaryLabel Y ∧
      (∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ 1) ∧
      (∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
          |deriv ℓ u - deriv ℓ w| ≤ 0 * |u - w|) ∧
      ∀ M₁ M₀ : ℝ, 0 ≤ M₁ → 0 ≤ M₀ →
        ∃ K Q₁ Q₂ : Matrix (Fin 1) (Fin 1) ℝ,
          Matrix.l2OpNorm K * lipConstW v X z M₁ M₀ * ‖Q₁ - Q₂‖ <
            ‖gradient (fun Q ↦ empRiskKQ ℓ v Y X z K Q) Q₁ -
              gradient (fun Q ↦ empRiskKQ ℓ v Y X z K Q) Q₂‖ := by
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ -x) u = -1 := fun u ↦ by simp
  refine ⟨fun u ↦ -u, fun _ ↦ 1, fun _ ↦ 1, unitSeqX, fun _ _ ↦ 1,
    lossAssumption_neg_id, fun _ ↦ Or.inl rfl,
    fun u _ ↦ by rw [hd]; norm_num, fun u _ w _ ↦ by rw [hd, hd]; norm_num,
    fun M₁ M₀ hM₁ hM₀ ↦ ?_⟩
  let L : ℝ := lipConstW (fun _ : Fin 1 ↦ 1) unitSeqX (fun _ _ : Fin 1 ↦ 1) M₁ M₀
  have hL : 0 ≤ L := lipConstW_nonneg _ _ _ hM₁ hM₀
  let q : ℝ := 20 * L + 1
  have hq_pos : 0 < q := by linarith
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ q
  let Q₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ q⁻¹
  refine ⟨K, Q₁, Q₂, ?_⟩
  have hK_eq : K = Matrix.single (0 : Fin 1) (0 : Fin 1) q := by
    ext i j; fin_cases i; fin_cases j; simp [K, Matrix.single]
  have hK_norm : Matrix.l2OpNorm K = q := by
    rw [hK_eq, Matrix.l2OpNorm_single, Real.norm_of_nonneg hq_pos.le]
  have hQ_norm : ‖Q₁ - Q₂‖ = q⁻¹ := by
    rw [frobenius_norm_fin_one]; simp [Q₁, Q₂, abs_of_pos (inv_pos.mpr hq_pos)]
  have hmul1 : K * Q₁ᵀ = 0 := by simp [Q₁]
  have hmul2 : (K * Q₂ᵀ) 0 0 = 1 := by
    simp [K, Q₂, Matrix.mul_apply, mul_inv_cancel₀ hq_pos.ne']
  rw [hK_norm, hQ_norm, gradient_empRiskKQ_right lossAssumption_neg_id.1 K Q₁,
    gradient_empRiskKQ_right lossAssumption_neg_id.1 K Q₂, frobenius_norm_fin_one]
  have hg1 : ((gradient (empRiskW (fun u ↦ -u) (fun _ ↦ 1) (fun _ ↦ 1) unitSeqX (fun _ _ ↦ 1))
      (K * Q₁ᵀ))ᵀ * K) 0 0 = -(1 / 4 : ℝ) * q := by
    rw [hmul1, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, gradW_unitSeq_apply,
      Matrix.zero_apply, Real.exp_zero]
    simp only [K, Matrix.of_apply]; ring
  have hg2 : ((gradient (empRiskW (fun u ↦ -u) (fun _ ↦ 1) (fun _ ↦ 1) unitSeqX (fun _ _ ↦ 1))
      (K * Q₂ᵀ))ᵀ * K) 0 0 = -(Real.exp 1 / (Real.exp 1 + 1) ^ 2) * q := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, gradW_unitSeq_apply, hmul2]
    simp [K]
  rw [Matrix.sub_apply, hg1, hg2]
  exact factorized_lipschitz_gap hL rfl

/-- Counterexample showing that locally optimal indices can have an empty support-neighbor set in a
sequence where higher-score tokens exist, in which case `W_mm` fails to belong to
`separatingCone 1 (linearHead v) Y X z α ε` for every `ε > 0`. -/
theorem counterexample_empty_neighbors_notMem_separatingCone :
    ∃ (v : Fin 1 → ℝ) (Y : Fin 2 → ℝ) (X : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (z : Fin 2 → (Fin 1 → ℝ)) (α : Fin 2 → Fin 2) (W_mm : Matrix (Fin 1) (Fin 1) ℝ),
      IsBinaryLabel Y ∧ IsLocallyOptimalIndices v Y X z α W_mm ∧
      (highScoreTokens (linearHead v) (Y 1) (X 1) (α 1)).Nonempty ∧
      neighborTokens X z α W_mm 1 = ∅ ∧
      ∀ ε : ℝ, 0 < ε → W_mm ∉ separatingCone 1 (linearHead v) Y X z α ε := by
  let v : Fin 1 → ℝ := fun _ ↦ 1
  let Y : Fin 2 → ℝ := ![1, -1]
  let X : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦
    Matrix.of fun (t : Fin 2) (_ : Fin 1) ↦
      if i = 0 then (if t = 0 then (1 : ℝ) else 0) else (if t = 0 then (2 : ℝ) else 0)
  let z : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 1
  let α : Fin 2 → Fin 2 := fun _ ↦ 0
  let W_mm : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hY : IsBinaryLabel Y := fun i ↦ by fin_cases i <;> simp [Y]
  have hsep : SeparatesTokens X z α W_mm := by
    rw [separatesTokens_iff]
    intro i t ht; fin_cases i <;> fin_cases t <;> first | exact absurd rfl ht |
      simp [X, z, α, W_mm, Matrix.mulVec, dotProduct]
  have hsvm : IsAttSVM X z α W_mm := by
    rw [isAttSVM_iff]
    refine ⟨hsep, fun W' hW' ↦ ?_⟩
    have h0 := (separatesTokens_iff X z α W').mp hW' 0 1 (by decide)
    simp only [X, z, α, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
      Matrix.of_apply, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
      sub_zero, one_mul, mul_one] at h0
    rw [frobenius_norm_fin_one, frobenius_norm_fin_one]
    have hWmm0 : W_mm 0 0 = 1 := rfl
    rw [hWmm0, abs_one]; exact h0.trans (le_abs_self _)
  have hnei1 : neighborTokens X z α W_mm 1 = ∅ := by
    ext t; simp only [mem_neighborTokens_iff, Finset.notMem_empty, iff_false]
    fin_cases t <;> simp [X, z, α, W_mm, Matrix.mulVec, dotProduct]
  have hloc : IsLocallyOptimalIndices v Y X z α W_mm := by
    rw [isLocallyOptimalIndices_iff]
    refine ⟨hsvm, fun i t ht ↦ ?_⟩
    fin_cases i
    · have hne : t ≠ α 0 := (mem_neighborTokens_iff X z α W_mm 0 t).mp ht |>.1
      fin_cases t
      · exact absurd rfl hne
      · simp [tokenScore_apply, v, Y, X, α, dotProduct]
    · change t ∈ neighborTokens X z α W_mm 1 at ht
      rw [hnei1] at ht; exact absurd ht (Finset.notMem_empty t)
  have hhigh : (highScoreTokens (linearHead v) (Y 1) (X 1) (α 1)).Nonempty := by
    refine ⟨1, (mem_highScoreTokens_iff (linearHead v) (Y 1) (X 1) (α 1) 1).mpr ⟨by decide, ?_⟩⟩
    simp [tokenScoreGen_apply, linearHead_apply, v, Y, X, α, dotProduct]
  have hnotmem : ∀ ε : ℝ, 0 < ε → W_mm ∉ separatingCone 1 (linearHead v) Y X z α ε := by
    intro ε _ hmem
    obtain ⟨_, hcond⟩ := (mem_separatingCone_iff (m := 1) (linearHead v) Y X z α W_mm ε).mp hmem
    obtain ⟨t, ht_low, _⟩ := hcond 1 hhigh
    have hlt := (mem_lowScoreTokens_iff (linearHead v) (Y 1) (X 1) (α 1) t).mp ht_low
    fin_cases t
    · exact lt_irrefl _ hlt
    · simp only [tokenScoreGen_apply, linearHead_apply, v, Y, X, α, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_one, Matrix.of_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
        ite_true] at hlt
      norm_num at hlt
  exact ⟨v, Y, X, z, α, W_mm, hY, hloc, hhigh, hnei1, hnotmem⟩

/-- Counterexample showing that feasibility of the unconstrained Frobenius attention SVM
`(Att-SVM)` does not imply feasibility of the rank-constrained nuclear-norm attention SVM
`(Att-SVM_*)` when `m < d`: there is a 4-sequence, 2-token, 2-dimensional binary-label dataset
with unique optimal tokens that is separable by a rank-2 matrix yet admits no rank-`≤ 1`
separating matrix. -/
theorem counterexample_attSVMStar_infeasible_rank_one :
    ∃ (v : Fin 2 → ℝ) (Y : Fin 4 → ℝ) (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
      (z : Fin 4 → (Fin 2 → ℝ)) (opt : Fin 4 → Fin 2),
      IsBinaryLabel Y ∧
      (∀ i : Fin 4, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      (∃ W : Matrix (Fin 2) (Fin 2) ℝ, SeparatesTokens X z opt W) ∧
      (¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W.rank ≤ 1 ∧ SeparatesTokens X z opt W) ∧
      (¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ, IsAttSVMStar 1 X z opt W) := by
  let v : Fin 2 → ℝ := ![1, 1]
  let Y : Fin 4 → ℝ := fun _ ↦ 1
  let dvec : Fin 4 → (Fin 2 → ℝ) := fun k ↦ if k.val = 0 ∨ k.val = 2 then ![1, 0] else ![0, 1]
  let X : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    Matrix.of fun (t j : Fin 2) ↦ if t = 0 then dvec k j else 0
  let z : Fin 4 → (Fin 2 → ℝ) := fun k ↦
    if k.val = 0 ∨ k.val = 3 then ![1, 0] else if k.val = 1 then ![0, 1] else ![0, -1]
  let opt : Fin 4 → Fin 2 := fun _ ↦ 0
  have hY : IsBinaryLabel Y := fun _ ↦ Or.inl rfl
  have hopt : ∀ i : Fin 4, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i) := by
    intro i t ht; fin_cases t
    · exact absurd rfl ht
    · fin_cases i <;> simp [tokenScore_apply, v, Y, X, dvec, opt, dotProduct, Fin.sum_univ_two]
  have hfeas : ∃ W : Matrix (Fin 2) (Fin 2) ℝ, SeparatesTokens X z opt W := by
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 1 then (-1 : ℝ) else 1
    refine ⟨W₀, (separatesTokens_iff X z opt W₀).mpr fun i t ht ↦ ?_⟩
    fin_cases t
    · exact absurd rfl ht
    · fin_cases i <;> simp [X, dvec, z, opt, W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinfeas : ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W.rank ≤ 1 ∧ SeparatesTokens X z opt W := by
    rintro ⟨W, hrank, hsep⟩
    have h0 := (separatesTokens_iff X z opt W).mp hsep 0 1 (by decide)
    have h1 := (separatesTokens_iff X z opt W).mp hsep 1 1 (by decide)
    have h2 := (separatesTokens_iff X z opt W).mp hsep 2 1 (by decide)
    have h3 := (separatesTokens_iff X z opt W).mp hsep 3 1 (by decide)
    simp [X, dvec, z, opt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    have hdet_pos : 0 < W.det := by rw [Matrix.det_fin_two]; nlinarith
    have hunit : IsUnit W.det := hdet_pos.ne'.isUnit
    have hrange : LinearMap.range W.mulVecLin = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun y ↦ ⟨W⁻¹ *ᵥ y, ?_⟩
      change W *ᵥ (W⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hunit, Matrix.one_mulVec]
    have hrank2 : W.rank = 2 := by
      change Module.finrank ℝ (LinearMap.range W.mulVecLin) = 2
      rw [hrange, finrank_top, Module.finrank_fin_fun]
    omega
  exact ⟨v, Y, X, z, opt, hY, hopt, hfeas, hinfeas, fun ⟨W, hW⟩ ↦ hinfeas ⟨W, hW.1, hW.2.1⟩⟩

/-- Counterexample showing that the normalized gradient correlation lower bound on the global
separating cone cannot hold with a `μ`-independent constant `(c / C) * (Θ / A_bar)`: for any
dataset-dependent constants `C, c > 0`, choosing `μ ∈ (0, 1)` sufficiently small yields
`W ∈ globalSepCone` of arbitrarily large norm `R` and `V ∈ globalSepSphere` with `‖V‖ = ‖W_mm‖`
whose normalized correlation with `-gradient (empRiskW ℓ v Y X z) W` equals `μ < c / C`. -/
theorem counterexample_glocal_cond_missing_mu :
    ∃ (ℓ : ℝ → ℝ) (v : Fin 2 → ℝ) (Y : Fin 1 → ℝ)
      (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 1 → (Fin 2 → ℝ))
      (opt : Fin 1 → Fin 2) (W_mm : Matrix (Fin 2) (Fin 2) ℝ),
      IsBinaryLabel Y ∧ LossAssumption ℓ ∧
      (∀ i : Fin 1, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      IsAttSVM X z opt W_mm ∧ ‖W_mm‖ = 1 ∧
      (∀ t τ : Fin 2, ‖WithLp.toLp 2 (X 0 t - X 0 τ)‖ * ‖WithLp.toLp 2 (z 0)‖ ≤ 1) ∧
      ‖WithLp.toLp 2 (X 0 0 - X 0 1)‖ * ‖WithLp.toLp 2 (z 0)‖ = 1 ∧
      ∀ C c : ℝ, 0 < C → 0 < c →
        ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∀ R : ℝ, 0 < R →
          ∃ W ∈ globalSepCone X z opt W_mm μ R,
            ∃ V ∈ globalSepSphere X z opt W_mm μ, ‖V‖ = ‖W_mm‖ ∧
              -⟪‖V‖⁻¹ • V, ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ •
                gradient (empRiskW ℓ v Y X z) W⟫_ℝ < (c / C) * (1 / ‖W_mm‖ / 1) := by
  let ℓ : ℝ → ℝ := fun u ↦ -u
  let v : Fin 2 → ℝ := ![1, 0]
  let Y : Fin 1 → ℝ := fun _ ↦ 1
  let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun (t j : Fin 2) ↦ if t = 0 ∧ j = 0 then (1 : ℝ) else 0
  let z : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
  let opt : Fin 1 → Fin 2 := fun _ ↦ 0
  let W_mm : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else 0
  have hY : IsBinaryLabel Y := fun _ ↦ Or.inl rfl
  have hWmm_norm : ‖W_mm‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_eq_sum]; simp only [Fin.sum_univ_two, W_mm, Matrix.of_apply]; norm_num
  have hopt : ∀ i : Fin 1, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i) := by
    intro i t ht; fin_cases i; fin_cases t
    · exact absurd rfl ht
    · simp [tokenScore_apply, v, Y, X, opt, dotProduct]
  have hsvm : IsAttSVM X z opt W_mm := by
    rw [isAttSVM_iff]
    refine ⟨(separatesTokens_iff X z opt W_mm).mpr fun i t ht ↦ ?_, fun W' hW' ↦ ?_⟩
    · fin_cases i; fin_cases t
      · exact absurd rfl ht
      · simp [X, z, opt, W_mm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h0 := (separatesTokens_iff X z opt W').mp hW' 0 1 (by decide)
      simp [X, z, opt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hWmm_norm, frobenius_norm_sq_eq_sum]; simp only [Fin.sum_univ_two]
      nlinarith [sq_nonneg (W' 0 1), sq_nonneg (W' 1 0), sq_nonneg (W' 1 1)]
  have hz_norm : ‖WithLp.toLp 2 (z 0)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_toLp_sq_eq_sum]; simp [z, Fin.sum_univ_two]
  have hA_eq : ‖WithLp.toLp 2 (X 0 0 - X 0 1)‖ * ‖WithLp.toLp 2 (z 0)‖ = 1 := by
    rw [hz_norm, mul_one]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_toLp_sq_eq_sum]; simp [X]
  have hA_le : ∀ t τ : Fin 2, ‖WithLp.toLp 2 (X 0 t - X 0 τ)‖ * ‖WithLp.toLp 2 (z 0)‖ ≤ 1 := by
    intro t τ; rw [hz_norm, mul_one]; refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_toLp_sq_eq_sum]; fin_cases t <;> fin_cases τ <;> simp [X]
  refine ⟨ℓ, v, Y, X, z, opt, W_mm, hY, lossAssumption_neg_id, hopt, hsvm, hWmm_norm,
    hA_le, hA_eq, fun C c hC hc ↦ ?_⟩
  let μ : ℝ := min (1 / 2) ((c / C) / 2)
  have hμ_pos : 0 < μ := lt_min (by norm_num) (by positivity)
  have hμ_lt_one : μ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hμ_lt_ratio : μ < c / C := by
    have hle : μ ≤ (c / C) / 2 := min_le_right _ _
    have hr : 0 < c / C := div_pos hc hC; linarith
  refine ⟨μ, ⟨hμ_pos, hμ_lt_one⟩, fun R _ ↦ ?_⟩
  let r : ℝ := max R 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let W : Matrix (Fin 2) (Fin 2) ℝ := r • W_mm
  have hW_norm : ‖W‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hWmm_norm, mul_one]
  have hW_dir : ‖W‖⁻¹ • W = W_mm := by
    rw [hW_norm, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  have hW_mem : W ∈ globalSepCone X z opt W_mm μ R := by
    rw [mem_globalSepCone_iff, mem_globalSepSphere_iff]
    refine ⟨⟨norm_pos_iff.mp (hW_norm.symm ▸ hr_pos), fun i t ht ↦ ?_⟩,
      hW_norm.symm ▸ le_max_left R 1⟩
    rw [hW_dir, ← dotProduct_mulVec_eq_frobenius_inner, hWmm_norm, div_one]
    fin_cases i; fin_cases t
    · exact absurd rfl ht
    · simpa [X, z, opt, W_mm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hμ_lt_one.le
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (a b : Fin 2) ↦
    if a = 0 ∧ b = 0 then μ else if a = 1 ∧ b = 1 then Real.sqrt (1 - μ ^ 2) else 0
  have hV_norm : ‖V‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_eq_sum]
    have hnonneg : 0 ≤ 1 - μ ^ 2 := by nlinarith
    simp [V, Fin.sum_univ_two, Real.sq_sqrt hnonneg]
  have hV_mem : V ∈ globalSepSphere X z opt W_mm μ := by
    rw [mem_globalSepSphere_iff]
    refine ⟨norm_pos_iff.mp (hV_norm.symm ▸ zero_lt_one), fun i t ht ↦ ?_⟩
    rw [hV_norm, inv_one, one_smul, ← dotProduct_mulVec_eq_frobenius_inner, hWmm_norm, div_one]
    fin_cases i; fin_cases t
    · exact absurd rfl ht
    · simp [X, z, opt, V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨W, hW_mem, V, hV_mem, hV_norm.trans hWmm_norm.symm, ?_⟩
  let p : ℝ := Real.exp r / (Real.exp r + 1)
  have hp_pos : 0 < p := div_pos (Real.exp_pos r) (by positivity)
  have hp_lt_one : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hcoeff_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hgradW : gradient (empRiskW ℓ v Y X z) W = (-(p * (1 - p))) • W_mm := by
    rw [gradient_empRiskW lossAssumption_neg_id.1 W, empRiskWGrad_def]
    have hd : ∀ u : ℝ, deriv ℓ u = -1 := fun u ↦ by simp [ℓ]
    have hl0 : attnLogits (X 0) W (z 0) 0 = r := by
      simp [attnLogits_apply, X, W, W_mm, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hl1 : attnLogits (X 0) W (z 0) 1 = 0 := by
      simp [attnLogits_apply, X, W, W_mm, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hs0 : softmaxVec (attnLogits (X 0) W (z 0)) 0 = p := by
      rw [softmaxVec_apply, Fin.sum_univ_two, hl0, hl1, Real.exp_zero]
    have hu : (X 0)ᵀ *ᵥ (softmaxJacobian (attnLogits (X 0) W (z 0)) *ᵥ (Y 0 • (X 0 *ᵥ v))) =
        ![p * (1 - p), 0] := by
      have hS00 : softmaxJacobian (attnLogits (X 0) W (z 0)) 0 0 = p * (1 - p) := by
        simp only [softmaxJacobian_apply, ↓reduceIte, hs0]; ring
      have hX00 : X 0 0 0 = 1 := rfl
      have hX10 : X 0 1 0 = 0 := rfl
      have hY0 : Y 0 = 1 := rfl
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = 0 := rfl
      ext j; fin_cases j
      · change ((X 0)ᵀ *ᵥ (softmaxJacobian (attnLogits (X 0) W (z 0)) *ᵥ (Y 0 • (X 0 *ᵥ v)))) 0 =
          p * (1 - p)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
          Pi.smul_apply, smul_eq_mul, hX00, hX10, hY0, hv0, hv1, hS00]
        ring
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
          X, Matrix.of_apply]
        norm_num
    rw [Fin.sum_univ_one, Nat.cast_one, one_div_one, one_smul, hd, hu]
    ext a b; fin_cases a <;> fin_cases b <;> simp [z, W_mm]
  have hgrad_norm : ‖gradient (empRiskW ℓ v Y X z) W‖ = p * (1 - p) := by
    rw [hgradW, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hcoeff_pos, hWmm_norm, mul_one]
  have hgrad_dir : ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ • gradient (empRiskW ℓ v Y X z) W =
      -W_mm := by
    rw [hgrad_norm, hgradW, smul_smul, mul_neg, inv_mul_cancel₀ hcoeff_pos.ne', neg_one_smul]
  rw [hV_norm, inv_one, one_smul, hgrad_dir, inner_neg_right, neg_neg,
    Matrix.frobenius_real_inner_eq_sum_mul, hWmm_norm]
  simp only [Fin.sum_univ_two, V, W_mm, Matrix.of_apply, and_self, ite_true,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, and_false, false_and, ite_false,
    mul_one, mul_zero, add_zero, div_one]
  exact hμ_lt_ratio

/-- Counterexample showing that the rank-constrained Frobenius-norm sequential attention SVM
`IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt` need not have a unique solution when `m < d` (Corollary
2): on a `n = 2, K = 1, T = 2, d = 2, m = 1` binary-label dataset
with unique optimal tokens and linear prediction head, two distinct rank-1 matrices
`W₁ = [[1, 1], [1, 1]]` and `W₂ = [[1, -1], [-1, 1]]` both attain the minimum Frobenius norm `2`. -/
theorem counterexample_seqAttSVM_frobenius_nonunique_rank_one :
    ∃ (v : Fin 2 → ℝ) (Y : Fin 2 → Fin 1 → ℝ) (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Z : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) (opt : Fin 2 → Fin 1 → Fin 2)
      (W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i k, Y i k = 1 ∨ Y i k = -1) ∧
      HeadPreservesTopScore (fun _ : Fin 1 ↦ linearHead v) Y X opt ∧
      (∀ i k, IsUniqueOptimalToken
        (fun t ↦ tokenScoreGen (linearHead v) (Y i k) (X i t)) (opt i k)) ∧
      IsSeqAttSVM (fun A ↦ ‖A‖) 1 X Z opt W₁ ∧
      IsSeqAttSVM (fun A ↦ ‖A‖) 1 X Z opt W₂ ∧
      W₁ ≠ W₂ := by
  let v : Fin 2 → ℝ := ![1, 1]
  let Y : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    Matrix.of fun (t j : Fin 2) ↦ if t = 0 ∧ j = i then (1 : ℝ) else 0
  let Z : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun i ↦
    Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = i then (1 : ℝ) else 0
  let opt : Fin 2 → Fin 1 → Fin 2 := fun _ _ ↦ 0
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else -1
  have hY : ∀ i k, Y i k = 1 ∨ Y i k = -1 := fun _ _ ↦ Or.inl rfl
  have hopt : ∀ i k, IsUniqueOptimalToken
      (fun t ↦ tokenScoreGen (linearHead v) (Y i k) (X i t)) (opt i k) := by
    intro i k t ht; fin_cases t
    · exact absurd rfl ht
    · fin_cases i <;>
        simp [tokenScoreGen_apply, linearHead_apply, v, Y, X, opt, dotProduct]
  have hrank_le : ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ u w : Fin 2 → ℝ, W = Matrix.vecMulVec u w) → W.rank ≤ 1 := by
    rintro W ⟨u, w, rfl⟩
    have hfac : Matrix.vecMulVec u w =
        (Matrix.of fun i (_ : Fin 1) ↦ u i) * (Matrix.of fun (_ : Fin 1) j ↦ w j) := by
      ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  have hW₁_rank : W₁.rank ≤ 1 := hrank_le W₁ ⟨![1, 1], ![1, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₁, Matrix.vecMulVec_apply]⟩
  have hW₂_rank : W₂.rank ≤ 1 := hrank_le W₂ ⟨![1, -1], ![1, -1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₂, Matrix.vecMulVec_apply]⟩
  have hW₁_sep : SeqSeparatesTokens X Z opt W₁ := by
    rw [seqSeparatesTokens_iff]
    intro i k t ht; fin_cases t
    · exact absurd rfl ht
    · fin_cases i <;> simp [X, Z, opt, W₁, Matrix.mulVec, dotProduct]
  have hW₂_sep : SeqSeparatesTokens X Z opt W₂ := by
    rw [seqSeparatesTokens_iff]
    intro i k t ht; fin_cases t
    · exact absurd rfl ht
    · fin_cases i <;> simp [X, Z, opt, W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hW₁_sq : ‖W₁‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_eq_sum]; simp [W₁]; norm_num
  have hW₂_sq : ‖W₂‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_eq_sum]; simp [W₂]; norm_num
  have hlb : ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, W'.rank ≤ 1 → SeqSeparatesTokens X Z opt W' →
      4 ≤ ‖W'‖ ^ 2 := by
    intro W' hrank hsep
    have h0 := (seqSeparatesTokens_iff X Z opt W').mp hsep 0 0 1 (by decide)
    have h1 := (seqSeparatesTokens_iff X Z opt W').mp hsep 1 0 1 (by decide)
    simp [X, Z, opt, Matrix.mulVec, dotProduct] at h0 h1
    have hdet : W'.det = 0 := by
      by_contra hne
      have hunit : IsUnit W'.det := isUnit_iff_ne_zero.mpr hne
      have hrange : LinearMap.range W'.mulVecLin = ⊤ := by
        refine Submodule.eq_top_iff'.mpr fun y ↦ ⟨W'⁻¹ *ᵥ y, ?_⟩
        change W' *ᵥ (W'⁻¹ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W' hunit, Matrix.one_mulVec]
      have hrank2 : W'.rank = 2 := by
        change Module.finrank ℝ (LinearMap.range W'.mulVecLin) = 2
        rw [hrange, finrank_top, Module.finrank_fin_fun]
      omega
    rw [Matrix.det_fin_two] at hdet
    rw [frobenius_norm_sq_eq_sum]; simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (W' 0 1 - W' 1 0), sq_nonneg (W' 0 1 + W' 1 0)]
  have hW₁_svm : IsSeqAttSVM (fun A ↦ ‖A‖) 1 X Z opt W₁ :=
    ⟨hW₁_rank, hW₁_sep, fun W' hr hs ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hW₁_sq.symm ▸ hlb W' hr hs)⟩
  have hW₂_svm : IsSeqAttSVM (fun A ↦ ‖A‖) 1 X Z opt W₂ :=
    ⟨hW₂_rank, hW₂_sep, fun W' hr hs ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hW₂_sq.symm ▸ hlb W' hr hs)⟩
  have hne : W₁ ≠ W₂ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [W₁, W₂] at h01
    norm_num at h01
  exact ⟨v, Y, X, Z, opt, W₁, W₂, hY, linearHead_const_preservesTopScore v Y X opt, hopt,
    hW₁_svm, hW₂_svm, hne⟩

end ErrataCounterexamples

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

section JointNonVacuity

/-- Intended-domain joint non-vacuity check on a non-degenerate `n = 2, T = 3, d = 3` binary
classification dataset with both `+1` and `-1` labels, distinct optimal token positions, and
strictly separated token scores in every sequence, simultaneously satisfying `IsBinaryLabel`,
`LossAssumption`, unique optimal tokens, `AllSupportTokens`, `TokenScoreAssumption`,
`InitialGradSeparating`, `IsAttSVM`, `IsLocallyOptimalIndices`, `HasNonemptyNeighborsWhenHigh`,
and `HeadPreservesTopScore`. -/
theorem joint_nonvacuity_global_and_local_gd :
    ∃ (v : Fin 3 → ℝ) (Y : Fin 2 → ℝ) (X : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (z : Fin 2 → (Fin 3 → ℝ)) (opt : Fin 2 → Fin 3)
      (W_mm : Matrix (Fin 3) (Fin 3) ℝ) (ι : ℝ),
      IsBinaryLabel Y ∧ LossAssumption (fun u : ℝ ↦ -u) ∧
      (∀ i : Fin 2, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      AllSupportTokens X z opt ∧
      TokenScoreAssumption v Y X z opt ∧
      InitialGradSeparating (fun u : ℝ ↦ -u) v Y X z opt ι ∧
      IsAttSVM X z opt W_mm ∧
      IsLocallyOptimalIndices v Y X z opt W_mm ∧
      HasNonemptyNeighborsWhenHigh v Y X z opt W_mm ∧
      HeadPreservesTopScore (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X
        (fun i _ ↦ opt i) := by
  let v : Fin 3 → ℝ := ![4, 1, 1]
  let Y : Fin 2 → ℝ := ![1, -1]
  let X₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun (t j : Fin 3) ↦
    if t = 0 then (if j = 0 then (1 : ℝ) else 0)
    else if t = 1 then (if j = 1 then (1 : ℝ) else 0)
    else (if j = 1 then (-1 : ℝ) else 0)
  let X₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun (t j : Fin 3) ↦
    if t = 0 then (if j = 2 then (1 : ℝ) else 0)
    else if t = 1 then (if j = 0 then (-1 : ℝ) else 0)
    else (if j = 2 then (-1 : ℝ) else 0)
  let X : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ if i = 0 then X₀ else X₁
  let z : Fin 2 → (Fin 3 → ℝ) := fun i ↦ if i = 0 then ![1, 0, 0] else ![0, 1, 0]
  let opt : Fin 2 → Fin 3 := ![0, 1]
  let W_mm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun (a b : Fin 3) ↦
    if a = 0 ∧ b = 0 then (1 : ℝ) else if a = 0 ∧ b = 1 then (-1 : ℝ) else 0
  have hY : IsBinaryLabel Y := fun i ↦ by fin_cases i <;> simp [Y]
  have hopt : ∀ i : Fin 2, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i) := by
    intro i t ht
    fin_cases i <;> fin_cases t <;> first
      | exact absurd rfl ht
      | (simp [tokenScore_apply, v, Y, X, X₀, X₁, opt, dotProduct]; done)
      | (simp [tokenScore_apply, v, Y, X, X₀, X₁, opt, dotProduct]; norm_num)
  have hactive : ∀ (i : Fin 2) (t : Fin 3), t ≠ opt i →
      (X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1 := by
    intro i t ht
    fin_cases i <;> fin_cases t <;> first | exact absurd rfl ht |
      simp [X, X₀, X₁, z, opt, W_mm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsvm : IsAttSVM X z opt W_mm := by
    rw [isAttSVM_iff]
    refine ⟨(separatesTokens_iff X z opt W_mm).mpr fun i t ht ↦ (hactive i t ht).ge,
      fun W' hW' ↦ ?_⟩
    have h01 := (separatesTokens_iff X z opt W').mp hW' 0 1 (by decide)
    have h02 := (separatesTokens_iff X z opt W').mp hW' 0 2 (by decide)
    have h10 := (separatesTokens_iff X z opt W').mp hW' 1 0 (by decide)
    have h12 := (separatesTokens_iff X z opt W').mp hW' 1 2 (by decide)
    simp [X, X₀, X₁, z, opt, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h01 h02 h10 h12
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    have hWmm_sq : ∑ a : Fin 3, ∑ b : Fin 3, W_mm a b ^ 2 = 2 := by
      simp only [Fin.sum_univ_three, W_mm, Matrix.of_apply]; norm_num
    rw [hWmm_sq]; simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (W' 0 2), sq_nonneg (W' 1 0), sq_nonneg (W' 1 1), sq_nonneg (W' 1 2),
      sq_nonneg (W' 2 0), sq_nonneg (W' 2 1), sq_nonneg (W' 2 2)]
  have hall : AllSupportTokens X z opt := ⟨W_mm, hsvm, hactive⟩
  have hinit : InitialGradSeparating (fun u : ℝ ↦ -u) v Y X z opt (1 / 9 : ℝ) := by
    rw [initialGradSeparating_iff]
    refine ⟨by norm_num, fun i t ht ↦ ?_⟩
    rw [gradient_empRiskW lossAssumption_neg_id.1 0, empRiskWGrad_def]
    have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ -x) u = -1 := fun u ↦ by simp
    have hs0 : ∀ (k : Fin 2) (τ : Fin 3),
        softmaxVec (attnLogits (X k) 0 (z k)) τ = 1 / 3 := fun k τ ↦ by
      simp only [softmaxVec_apply, attnLogits_apply, Matrix.zero_mulVec, dotProduct_zero,
        Real.exp_zero, Fin.sum_univ_three]; norm_num
    have hu0 : (X 0)ᵀ *ᵥ (softmaxJacobian (attnLogits (X 0) 0 (z 0)) *ᵥ (Y 0 • (X 0 *ᵥ v))) =
        ![8 / 9, 2 / 3, 0] := by
      ext j; fin_cases j <;>
        (simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          softmaxJacobian_apply, Pi.smul_apply, smul_eq_mul, X, X₀, v, Y,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
         norm_num)
    have hu1 : (X 1)ᵀ *ᵥ (softmaxJacobian (attnLogits (X 1) 0 (z 1)) *ᵥ (Y 1 • (X 1 *ᵥ v))) =
        ![-8 / 9, 0, -2 / 3] := by
      ext j; fin_cases j <;>
        (simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          softmaxJacobian_apply, hs0, Pi.smul_apply, smul_eq_mul, X, X₁, v, Y,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
         norm_num)
    rw [Fin.sum_univ_two, hd, hd, hu0, hu1]
    fin_cases i <;> fin_cases t <;> first | exact absurd rfl ht |
      (simp [X, X₀, X₁, z, opt, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
  exact ⟨v, Y, X, z, opt, W_mm, 1 / 9, hY, lossAssumption_neg_id, hopt, hall,
    ⟨hopt, Or.inl hall⟩, hinit, hsvm,
    isLocallyOptimalIndices_of_unique_optimal hopt hsvm,
    hasNonemptyNeighborsWhenHigh_of_unique_optimal W_mm hopt,
    linearHead_const_preservesTopScore v (fun i _ ↦ Y i) X (fun i _ ↦ opt i)⟩

/-- Intended-domain joint non-vacuity witness for multi-token selection on a `T = 4, d = 4, τ = 2`
orthonormal dataset, exhibiting a unique simplex minimizer selecting exactly `2` tokens. -/
theorem joint_nonvacuity_multitoken :
    ∃ (v : Fin 4 → ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ) (lam : ℝ),
      Orthonormal ℝ (fun t : Fin 4 ↦ WithLp.toLp 2 (X t)) ∧
      Antitone (X *ᵥ v) ∧
      (X *ᵥ v) ⟨0, by decide⟩ - (X *ᵥ v) ⟨1, by decide⟩ < lam ∧
      lam < ((2 : ℕ) * ((X *ᵥ v) ⟨1, by decide⟩ - (X *ᵥ v) ⟨2, by decide⟩)) / 2 ∧
      ∃! s_star : Fin 4 → ℝ,
        ProbabilityTheory.IsProbDist s_star ∧
        (∀ s : Fin 4 → ℝ, ProbabilityTheory.IsProbDist s →
          directSimplexObj X v lam s_star ≤ directSimplexObj X v lam s) ∧
        2 ≤ (Finset.univ.filter fun t : Fin 4 ↦ s_star t ≠ 0).card ∧
        (Finset.univ.filter fun t : Fin 4 ↦ s_star t ≠ 0).card ≤ 2 := by
  let v : Fin 4 → ℝ := ![10, 9, 3, 0]
  let X : Matrix (Fin 4) (Fin 4) ℝ := 1
  let lam : ℝ := 2
  have horth : Orthonormal ℝ (fun t : Fin 4 ↦ WithLp.toLp 2 (X t)) := by
    refine ⟨fun t ↦ ?_, fun t τ hne ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_toLp_sq_eq_sum]
      fin_cases t <;> simp [X, Matrix.one_apply]
    · dsimp only; rw [PiLp.inner_apply]
      fin_cases t <;> fin_cases τ <;> first | exact absurd rfl hne | simp [X, Matrix.one_apply]
  have hXv : X *ᵥ v = v := Matrix.one_mulVec v
  have hmono : Antitone (X *ᵥ v) := by
    rw [hXv]; intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | (simp [v]; done) | (simp [v]; norm_num)
  have hlo : (X *ᵥ v) ⟨0, by decide⟩ - (X *ᵥ v) ⟨1, by decide⟩ < lam := by
    rw [hXv]; simp [v, lam]; norm_num
  have hhi : lam < ((2 : ℕ) * ((X *ᵥ v) ⟨1, by decide⟩ - (X *ᵥ v) ⟨2, by decide⟩)) / 2 := by
    rw [hXv]; simp [v, lam]; norm_num
  exact ⟨v, X, lam, horth, hmono, hlo, hhi,
    multitoken_selection_existsUnique_card_bounds horth hmono (τ := 2) le_rfl (by decide) hlo hhi⟩

end JointNonVacuity

end Papers.arxiv_2308_16898
