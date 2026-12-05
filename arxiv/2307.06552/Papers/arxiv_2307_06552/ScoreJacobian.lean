module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06552.Consistency

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Estimating-Equation Jacobians and Uniform Hessian Convergence for LAGO Trials

This module formalizes the estimating-equation Jacobian calculus, rowwise Mean Value Theorem
linearization, Euclidean matrix perturbation norms, and uniform Hessian convergence in probability
for multi-stage Learn-As-you-GO (LAGO) trials from Bing, Spiegelman, Nevo, and Lok
(`arXiv:2307.06552v1`):

1. **Estimating Equation Jacobian & Rowwise Mean Value Theorem**: exact Fréchet derivative
   `lagoEstDeriv` of `lagoEstEq` (`hasFDerivAt_lagoEstEq`), coordinatewise 1D Mean Value Theorem
   linearization (`exists_rowwise_mvt_lagoEstEq`), Euclidean matrix norm bridges (`matToEuclid`,
   `opNorm_rowwise_mat_sub_le`), and operator-norm coercivity (`norm_sub_inv_le_of_apply_eq`).
2. **Uniform Jacobian Convergence**: uniform convergence in probability of `-lagoEstDeriv` to
   `lagoLimitNegDeriv` on compact parameter sets (`tendsto_measureReal_sSup_lagoEstDeriv_ge`).

## Main declarations

* `Papers.arxiv_2307_06552.lagoEstDeriv`, `Papers.arxiv_2307_06552.hasFDerivAt_lagoEstEq`,
  `Papers.arxiv_2307_06552.exists_rowwise_mvt_lagoEstEq`: exact Jacobian and rowwise MVT
  linearization of the $K$-stage LAGO estimating equations.
* `Papers.arxiv_2307_06552.matToEuclid`, `Papers.arxiv_2307_06552.opNorm_rowwise_mat_sub_le`,
  `Papers.arxiv_2307_06552.norm_sub_inv_le_of_apply_eq`: Euclidean matrix embeddings and
  coercivity bounds for perturbed linear systems.
* `Papers.arxiv_2307_06552.lagoLimitNegDeriv`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_lagoEstDeriv_ge`: uniform convergence in
  probability of empirical estimating-equation Jacobians over compact sets.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Appendix `\ref{an_appendix_generallink}`, eqs. `(\ref{ubeta*forderivation})`--
  `(\ref{Jbeta proof done})`: `lagoEstDeriv`, `hasFDerivAt_lagoEstEq`,
  `exists_rowwise_mvt_lagoEstEq`, `lagoLimitNegDeriv`,
  `tendsto_measureReal_sSup_lagoEstDeriv_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. Exact Jacobian of `lagoEstEq`, Rowwise Mean Value Theorem, and Matrix Norms -/

section JacobianAndMVT

/-- Exact Jacobian matrix $\frac{\partial}{\partial \boldsymbol{\beta}}
\boldsymbol{U}_K^{(g)}(\boldsymbol{\beta})$ of the $K$-stage LAGO estimating equations. -/
noncomputable def lagoEstDeriv {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
    ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
      (((Y k j i - glmMean h (a k j) (z k j) β) *
        deriv (deriv h) ⟪designVec (a k j) (z k j), β⟫_ℝ) •
          outerProd (designVec (a k j) (z k j)) -
        outerProd (glmScoreFactor h (a k j) (z k j) β))

/-- Unfolding lemma for `lagoEstDeriv`. -/
theorem lagoEstDeriv_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstDeriv h J n_jk a z Y β =
      ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
          (((Y k j i - glmMean h (a k j) (z k j) β) *
            deriv (deriv h) ⟪designVec (a k j) (z k j), β⟫_ℝ) •
              outerProd (designVec (a k j) (z k j)) -
            outerProd (glmScoreFactor h (a k j) (z k j) β)) := by rfl

/-- Exact Fréchet differentiability of the $K$-stage LAGO estimating equations `lagoEstEq` with
derivative `Matrix.toEuclideanCLM (lagoEstDeriv h J n_jk a z Y β)` when `h` is $C^2$. -/
theorem hasFDerivAt_lagoEstEq {K p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (J : Fin K → ℕ) (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    HasFDerivAt (lagoEstEq h J n_jk a z Y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (lagoEstDeriv h J n_jk a z Y β)) β := by
  have hsum : HasFDerivAt
      (fun β' ↦ ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
        glmObsScore h (a k j) (z k j) (Y k j i) β')
      (∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (((Y k j i - glmMean h (a k j) (z k j) β) *
            deriv (deriv h) ⟪designVec (a k j) (z k j), β⟫_ℝ) •
              outerProd (designVec (a k j) (z k j)) -
            outerProd (glmScoreFactor h (a k j) (z k j) β))) β :=
    HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun i _ ↦
      hasFDerivAt_glmObsScore (a k j) (z k j) (Y k j i) β hh
  have hsmul := hsum.const_smul ((1 : ℝ) / (totalSampleSize J n_jk : ℝ))
  have hclm : ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
      (∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (((Y k j i - glmMean h (a k j) (z k j) β) *
            deriv (deriv h) ⟪designVec (a k j) (z k j), β⟫_ℝ) •
              outerProd (designVec (a k j) (z k j)) -
            outerProd (glmScoreFactor h (a k j) (z k j) β))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagoEstDeriv h J n_jk a z Y β) := by
    simp only [lagoEstDeriv_def, map_smul, map_sum]
  have hfun : lagoEstEq h J n_jk a z Y =
      fun β' ↦ ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
          glmObsScore h (a k j) (z k j) (Y k j i) β' :=
    funext fun β' ↦ lagoEstEq_def h J n_jk a z Y β'
  rw [hfun, ← hclm]
  exact hsmul

/-- Rowwise 1D Mean Value Theorem for `lagoEstEq`: for any `βStar` and `βHat`, each coordinate `r`
admits a midpoint `βTilde r` on the line segment between `βStar` and `βHat` such that the
row-assembled negative Jacobian `M` satisfies
`M.toEuclideanCLM (βHat - βStar) = lagoEstEq ... βStar - lagoEstEq ... βHat`. -/
theorem exists_rowwise_mvt_lagoEstEq {K p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (J : Fin K → ℕ) (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βStar βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    ∃ βTilde : ParamIdx p q → EuclideanSpace ℝ (ParamIdx p q),
      (∀ r, dist (βTilde r) βStar ≤ dist βHat βStar) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun r c ↦ -lagoEstDeriv h J n_jk a z Y (βTilde r) r c)
        (βHat - βStar) =
        lagoEstEq h J n_jk a z Y βStar - lagoEstEq h J n_jk a z Y βHat := by
  let δ : EuclideanSpace ℝ (ParamIdx p q) := βHat - βStar
  let γ : ℝ → EuclideanSpace ℝ (ParamIdx p q) := fun t ↦ βStar + t • δ
  have hγ : ∀ t : ℝ, HasDerivAt γ δ t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s • δ) ((1 : ℝ) • δ) t := (hasDerivAt_id t).smul_const δ
    simpa [γ] using ht.const_add βStar
  have hcoord : ∀ r : ParamIdx p q, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagoEstDeriv h J n_jk a z Y (γ t)) δ r =
        ((lagoEstEq h J n_jk a z Y βHat r - lagoEstEq h J n_jk a z Y βStar r) / (1 - 0)) := by
    intro r
    have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) r) (lagoEstEq h J n_jk a z Y (γ s)))
          ((EuclideanSpace.proj (𝕜 := ℝ) r)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (lagoEstDeriv h J n_jk a z Y (γ t)) δ)) t :=
      fun t _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp_hasDerivAt t
          ((hasFDerivAt_lagoEstEq hh J n_jk a z Y (γ t)).comp_hasDerivAt t (hγ t))
    have hcont : ContinuousOn
        (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) r) (lagoEstEq h J n_jk a z Y (γ s)))
        (Set.Icc (0 : ℝ) 1) :=
      fun t ht ↦ (hcomp t ht).continuousAt.continuousWithinAt
    have hmvt := exists_hasDerivAt_eq_slope
      (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) r) (lagoEstEq h J n_jk a z Y (γ s)))
      (fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) r)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (lagoEstDeriv h J n_jk a z Y (γ t)) δ))
      zero_lt_one hcont (fun t ht ↦ hcomp t (Set.Ioo_subset_Icc_self ht))
    simpa [γ, δ] using hmvt
  choose t htIoo htSlope using hcoord
  refine ⟨fun r ↦ γ (t r), fun r ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t r := le_of_lt (htIoo r).1
    have ht1 : t r ≤ 1 := le_of_lt (htIoo r).2
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : γ (t r) - βStar = t r • (βHat - βStar) := by
      dsimp [γ, δ]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  · ext r
    rw [Matrix.toEuclideanCLM_apply_apply, PiLp.sub_apply]
    simp only [Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    have hr := htSlope r
    rw [sub_zero, div_one] at hr
    have hlin :
        Matrix.toEuclideanCLM (𝕜 := ℝ) (lagoEstDeriv h J n_jk a z Y (γ (t r))) δ r =
        ∑ c : ParamIdx p q,
          lagoEstDeriv h J n_jk a z Y (γ (t r)) r c * (βHat.ofLp c - βStar.ofLp c) := by
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp [δ]
    rw [hlin] at hr
    have hSubEq :
        (∑ x : ParamIdx p q,
          lagoEstDeriv h J n_jk a z Y (γ (t r)) r x * (βHat - βStar).ofLp x) =
        ∑ c : ParamIdx p q,
          lagoEstDeriv h J n_jk a z Y (γ (t r)) r c * (βHat.ofLp c - βStar.ofLp c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [PiLp.sub_apply]
    change -(∑ x : ParamIdx p q,
      lagoEstDeriv h J n_jk a z Y (γ (t r)) r x * (βHat - βStar).ofLp x) = _
    rw [hSubEq, hr]
    ring

/-- Linear embedding of a matrix into `EuclideanSpace ℝ (ι × ι)` for uniform norm bounds. -/
noncomputable def matToEuclid {ι : Type*} (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)

/-- Coordinate evaluation of `matToEuclid`. -/
@[simp, grind =]
theorem matToEuclid_apply {ι : Type*} (A : Matrix ι ι ℝ) (p : ι × ι) :
    matToEuclid A p = A p.1 p.2 := by rfl

/-- Addition compatibility of `matToEuclid`. -/
theorem matToEuclid_add {ι : Type*} (A B : Matrix ι ι ℝ) :
    matToEuclid (A + B) = matToEuclid A + matToEuclid B := by rfl

/-- Negation compatibility of `matToEuclid`. -/
theorem matToEuclid_neg {ι : Type*} (A : Matrix ι ι ℝ) :
    matToEuclid (-A) = -matToEuclid A := by rfl

/-- Subtraction compatibility of `matToEuclid`. -/
theorem matToEuclid_sub {ι : Type*} (A B : Matrix ι ι ℝ) :
    matToEuclid (A - B) = matToEuclid A - matToEuclid B := by rfl

/-- Scalar multiplication compatibility of `matToEuclid`. -/
theorem matToEuclid_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    matToEuclid (c • A) = c • matToEuclid A := by rfl

/-- Finite sum compatibility of `matToEuclid`. -/
theorem matToEuclid_sum {ι α : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    matToEuclid (∑ i ∈ s, f i) = ∑ i ∈ s, matToEuclid (f i) := by
  ext p
  simp [matToEuclid, Matrix.sum_apply, Finset.sum_apply]

/-- Continuity of `matToEuclid`. -/
theorem continuous_matToEuclid {ι : Type*} [Finite ι] :
    Continuous (matToEuclid : Matrix ι ι ℝ → EuclideanSpace ℝ (ι × ι)) := by
  let _ := Fintype.ofFinite ι
  refine PiLp.continuous_toLp 2 (fun _ : ι × ι ↦ ℝ) |>.comp (continuous_pi_iff.mpr fun p ↦ ?_)
  exact (continuous_apply p.2).comp (continuous_apply p.1)

/-- Frobenius/Euclidean norm upper bound on the operator norm of `Matrix.toEuclideanCLM A`. -/
theorem opNorm_toEuclideanCLM_le_norm_matToEuclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ‖matToEuclid A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (‖matToEuclid A‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ r : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x r‖ ^ 2 ≤
        (∑ c : ι, A r c ^ 2) * ‖x‖ ^ 2 := fun r ↦ by
      rw [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanCLM_apply_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c : ι ↦ A r c) (fun c : ι ↦ x c)
      simpa [Matrix.mulVec, dotProduct, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        using hcs
    calc ∑ r : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x r‖ ^ 2
        ≤ ∑ r : ι, (∑ c : ι, A r c ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun r _ ↦ hrow r
      _ = (∑ r : ι, ∑ c : ι, A r c ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ‖matToEuclid A‖ ^ 2 * ‖x‖ ^ 2 := by
        congr 1
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simp [matToEuclid, Real.norm_eq_abs, sq_abs]
      _ = (‖matToEuclid A‖ * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x),
    mul_nonneg (norm_nonneg (matToEuclid A)) (norm_nonneg x)]

/-- Rowwise Euclidean norm bound on the operator norm of a row-assembled matrix perturbation. -/
theorem opNorm_rowwise_mat_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.of fun r c ↦ F r r c) - B)‖ ≤
      ∑ r : ι, ‖matToEuclid (F r) - matToEuclid B‖ := by
  let D : Matrix ι ι ℝ := (Matrix.of fun r c ↦ F r r c) - B
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ≤ ‖matToEuclid D‖ :=
    opNorm_toEuclideanCLM_le_norm_matToEuclid D
  have h2 : ‖matToEuclid D‖ ≤ ∑ r : ι, ‖matToEuclid (F r - B)‖ := by
    have hsq : ‖matToEuclid D‖ ^ 2 ≤ (∑ r : ι, ‖matToEuclid (F r - B)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hterm : ∀ r : ι, ∑ c : ι, ‖matToEuclid D (r, c)‖ ^ 2 ≤
          ‖matToEuclid (F r - B)‖ ^ 2 := fun r ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.single_le_sum
          (f := fun r' : ι ↦ ∑ c : ι, ‖matToEuclid (F r - B) (r', c)‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r) |>.trans_eq' ?_
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [D, matToEuclid]
      calc ∑ r : ι, ∑ c : ι, ‖matToEuclid D (r, c)‖ ^ 2
          ≤ ∑ r : ι, ‖matToEuclid (F r - B)‖ ^ 2 := Finset.sum_le_sum fun r _ ↦ hterm r
        _ ≤ (∑ r : ι, ‖matToEuclid (F r - B)‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (matToEuclid D),
      Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ : Finset ι)) ↦
        norm_nonneg (matToEuclid (F r - B))]
  exact h1.trans h2

/-- Pure operator-norm coercivity bound for approximate inverse linear equations `M v = u`:
if `T₀Inv (T₀ v) = v` for all `v`, `‖T₀Inv‖ ≤ C` with `0 < C`, and `‖M - T₀‖ ≤ (2 * C)⁻¹`, then
`‖v - T₀Inv u‖ ≤ 2 * C ^ 2 * ‖M - T₀‖ * ‖u‖`. -/
theorem norm_sub_inv_le_of_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T₀ T₀Inv : E →L[ℝ] E) (hInv : ∀ v, T₀Inv (T₀ v) = v)
    {C : ℝ} (hC_pos : 0 < C) (hOp : ‖T₀Inv‖ ≤ C)
    (M : E →L[ℝ] E) {v u : E} (hMv : M v = u)
    (hClose : ‖M - T₀‖ ≤ (2 * C)⁻¹) :
    ‖v - T₀Inv u‖ ≤ 2 * C ^ 2 * ‖M - T₀‖ * ‖u‖ := by
  have hv_le : ‖v‖ ≤ C * ‖T₀ v‖ := by
    calc ‖v‖ = ‖T₀Inv (T₀ v)‖ := by rw [hInv v]
      _ ≤ ‖T₀Inv‖ * ‖T₀ v‖ := T₀Inv.le_opNorm _
      _ ≤ C * ‖T₀ v‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg _)
  have hT₀v_le : ‖T₀ v‖ ≤ ‖u‖ + (2 * C)⁻¹ * ‖v‖ := by
    have heq : T₀ v = u - (M - T₀) v := by
      rw [sub_apply, hMv]
      abel
    calc ‖T₀ v‖ = ‖u - (M - T₀) v‖ := by rw [heq]
      _ ≤ ‖u‖ + ‖(M - T₀) v‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ‖M - T₀‖ * ‖v‖ := add_le_add le_rfl ((M - T₀).le_opNorm _)
      _ ≤ ‖u‖ + (2 * C)⁻¹ * ‖v‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hClose (norm_nonneg _))
  have hChalf : C * (2 * C)⁻¹ = 1 / 2 := by
    field_simp
  have hv_bound : ‖v‖ ≤ 2 * C * ‖u‖ := by
    have hmul : C * ‖T₀ v‖ ≤ C * ‖u‖ + (1 / 2 : ℝ) * ‖v‖ := by
      calc C * ‖T₀ v‖ ≤ C * (‖u‖ + (2 * C)⁻¹ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hT₀v_le hC_pos.le
        _ = C * ‖u‖ + (C * (2 * C)⁻¹) * ‖v‖ := by ring
        _ = C * ‖u‖ + (1 / 2 : ℝ) * ‖v‖ := by rw [hChalf]
    linarith
  have hdiff : v - T₀Inv u = T₀Inv ((T₀ - M) v) := by
    rw [sub_apply, hMv, map_sub, hInv v]
  calc ‖v - T₀Inv u‖
      = ‖T₀Inv ((T₀ - M) v)‖ := by rw [hdiff]
    _ ≤ ‖T₀Inv‖ * ‖(T₀ - M) v‖ := T₀Inv.le_opNorm _
    _ ≤ C * (‖T₀ - M‖ * ‖v‖) :=
      mul_le_mul hOp ((T₀ - M).le_opNorm v) (norm_nonneg _) hC_pos.le
    _ = C * (‖M - T₀‖ * ‖v‖) := by rw [norm_sub_rev]
    _ ≤ C * (‖M - T₀‖ * (2 * C * ‖u‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_bound (norm_nonneg _)) hC_pos.le
    _ = 2 * C ^ 2 * ‖M - T₀‖ * ‖u‖ := by ring

end JacobianAndMVT

/-! ### 2. Uniform Jacobian Convergence -/

section JacobianConvergence

/-- Limiting expected negative Hessian matrix for a general evaluation point `β`: equals `lagoInfoJ`
when `β = βStar`. -/
noncomputable def lagoLimitNegDeriv {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ∑ k : Fin K, ∑ j : Fin (J k), α k j •
    (outerProd (glmScoreFactor h (aLim k j) (z k j) β) -
      ((glmMean h (aLim k j) (z k j) βStar - glmMean h (aLim k j) (z k j) β) *
        deriv (deriv h) ⟪designVec (aLim k j) (z k j), β⟫_ℝ) •
          outerProd (designVec (aLim k j) (z k j)))

/-- Unfolding lemma for `lagoLimitNegDeriv`. -/
theorem lagoLimitNegDeriv_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitNegDeriv h J α aLim z βStar β =
      ∑ k : Fin K, ∑ j : Fin (J k), α k j •
        (outerProd (glmScoreFactor h (aLim k j) (z k j) β) -
          ((glmMean h (aLim k j) (z k j) βStar - glmMean h (aLim k j) (z k j) β) *
            deriv (deriv h) ⟪designVec (aLim k j) (z k j), β⟫_ℝ) •
              outerProd (designVec (aLim k j) (z k j))) := by rfl

/-- At `β = βStar`, `lagoLimitNegDeriv` coincides with `lagoInfoJ`. -/
@[simp]
theorem lagoLimitNegDeriv_self {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitNegDeriv h J α aLim z βStar βStar = lagoInfoJ h J α aLim z βStar := by
  simp [lagoLimitNegDeriv_def, lagoInfoJ_def]

/-- Continuity of `lagoLimitNegDeriv` in `β` when `h` is $C^2$. -/
theorem continuous_lagoLimitNegDeriv {K p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (J : Fin K → ℕ) (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Continuous (lagoLimitNegDeriv h J α aLim z βStar) := by
  refine continuous_finsetSum Finset.univ fun k _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hη : Continuous (fun β : EuclideanSpace ℝ (ParamIdx p q) ↦
      ⟪designVec (aLim k j) (z k j), β⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hscore : Continuous (fun β ↦ glmScoreFactor h (aLim k j) (z k j) β) :=
    ((hh.of_le one_le_two).continuous_deriv_one.comp hη).smul continuous_const
  have h1 : Continuous (fun β ↦ outerProd (glmScoreFactor h (aLim k j) (z k j) β)) :=
    continuous_outerProd.comp hscore
  have hmean : Continuous (fun β ↦
      glmMean h (aLim k j) (z k j) βStar - glmMean h (aLim k j) (z k j) β) :=
    continuous_const.sub ((hh.of_le one_le_two).continuous.comp hη)
  have hd2 : Continuous (fun β ↦ deriv (deriv h) ⟪designVec (aLim k j) (z k j), β⟫_ℝ) :=
    (hh.deriv' (n := 1)).continuous_deriv_one.comp hη
  exact ((h1.sub ((hmean.mul hd2).smul continuous_const)).const_smul (α k j))

/-- Uniform convergence in probability of the empirical negative Jacobian `-lagoEstDeriv` to
`lagoLimitNegDeriv` on any compact parameter set `B` when `h` is $C^2$. -/
theorem tendsto_measureReal_sSup_lagoEstDeriv_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : κ → (k : Fin K) → Fin (J k) → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop)
    (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ))
      l (𝓝 (α k j)))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hX_conv : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              ε n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω)
        inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K)
      (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s)
    (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦
        ‖matToEuclid (-lagoEstDeriv h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
          (fun k j i ↦ Y n k j i ω) β.1) -
        matToEuclid (lagoLimitNegDeriv h J α (fun k j ↦ hAdh k j (xLim k j)) z
          βStar β.1)‖) '' Set.univ)}) l (𝓝 0) := by
  intro δ hδ
  rcases B.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
  · have hEmpty : ∀ n,
        {ω : Ω n | δ ≤ sSup ((fun β : (∅ : Set (EuclideanSpace ℝ (ParamIdx p q))) ↦
          ‖matToEuclid (-lagoEstDeriv h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
            (fun k j i ↦ Y n k j i ω) β.1) -
          matToEuclid (lagoLimitNegDeriv h J α (fun k j ↦ hAdh k j (xLim k j)) z
            βStar β.1)‖) '' Set.univ)} = ∅ := fun n ↦ by
      ext ω
      simp [Set.range_eq_empty, hδ]
    simp_rw [hEmpty, measureReal_empty]
    exact tendsto_const_nhds
  let φ₁ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q × ParamIdx p q) :=
    fun a z₀ β ↦
      -(deriv (deriv h) ⟪designVec a z₀, β⟫_ℝ) • matToEuclid (outerProd (designVec a z₀))
  let ψ₁ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q × ParamIdx p q) :=
    fun a z₀ β ↦
      matToEuclid (outerProd (glmScoreFactor h a z₀ β) -
        ((glmMean h a z₀ βStar - glmMean h a z₀ β) *
          deriv (deriv h) ⟪designVec a z₀, β⟫_ℝ) • outerProd (designVec a z₀))
  have hη_joint : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦
      ⟪designVec x.1.1 x.1.2, x.2⟫_ℝ) :=
    (continuous_designVec.comp continuous_fst).inner continuous_snd
  have hφ₁ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦
      φ₁ x.1.1 x.1.2 x.2) := by
    have hd2 : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦
        -(deriv (deriv h) ⟪designVec x.1.1 x.1.2, x.2⟫_ℝ)) :=
      ((hh.deriv' (n := 1)).continuous_deriv_one.comp hη_joint).neg
    have hout : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦
        matToEuclid (outerProd (designVec x.1.1 x.1.2))) :=
      continuous_matToEuclid.comp
        (continuous_outerProd.comp (continuous_designVec.comp continuous_fst))
    exact hd2.smul hout
  have hψ₁ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦
      ψ₁ x.1.1 x.1.2 x.2) := by
    refine continuous_matToEuclid.comp ?_
    have hscore : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦
        outerProd (glmScoreFactor h x.1.1 x.1.2 x.2)) :=
      continuous_outerProd.comp (continuous_glmScoreFactor (hh.of_le one_le_two))
    have hmeanDiff : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦
        glmMean h x.1.1 x.1.2 βStar - glmMean h x.1.1 x.1.2 x.2) :=
      ((hh.of_le one_le_two).continuous.comp
        ((continuous_designVec.comp continuous_fst).inner continuous_const)).sub
        (continuous_glmMean (hh.of_le one_le_two).continuous)
    have hd2 : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦
        deriv (deriv h) ⟪designVec x.1.1 x.1.2, x.2⟫_ℝ) :=
      (hh.deriv' (n := 1)).continuous_deriv_one.comp hη_joint
    have hout : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦
        outerProd (designVec x.1.1 x.1.2)) :=
      continuous_outerProd.comp (continuous_designVec.comp continuous_fst)
    exact hscore.sub ((hmeanDiff.mul hd2).smul hout)
  let totalN : κ → ℕ := totalSampleSize J ∘ N
  have htotalN : ∀ n k j, N n k j ≤ totalN n := fun n k j ↦ by
    dsimp [totalN]
    rw [totalSampleSize_def]
    have hkj : ∑ j' : Fin (J k), N n k j' ≤ ∑ k' : Fin K, ∑ j' : Fin (J k'), N n k' j' :=
      Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (J k'), N n k' j')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hkj
  have hN : ∀ k j, Tendsto (fun n ↦ N n k j) l atTop :=
    fun k j ↦ tendsto_natCast_of_ratio_pos (hα_pos k j) htot (hRatio k j)
  have hIndep := fun n ↦ iIndepFun_all_errors J (N n) (X_rec n) (hX_meas n)
    (fun k x j ↦ hAdh k j (x j))
    (fun k ↦ measurable_pi_iff.mpr fun j ↦
      (hhAdh_cont k j).measurable.comp (measurable_pi_apply j))
    (ε n) (hε_meas n) ν_center (hCI n) (hCondLaw n)
  have hε_indep : ∀ n k j, iIndepFun (ε n k j) (P n) := fun n k j ↦ by
    let f : Fin (N n k j) → (Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j')) :=
      fun i ↦ ⟨k, j, i⟩
    have hf : Function.Injective f := fun i₁ i₂ h ↦ by
      have : (⟨k, j, i₁⟩ : Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j')) = ⟨k, j, i₂⟩ := h
      cases this; rfl
    exact iIndepFun.precomp (g := f) hf (hIndep n).1
  have hε_mean : ∀ n k j i, ∫ ω, ε n k j i ω ∂(P n) = 0 := fun n k j i ↦ by
    have hMap := (hIndep n).2 k j i
    have h1 : (∫ e, e ∂((P n).map (ε n k j i))) = ∫ ω, ε n k j i ω ∂(P n) := by
      simpa using integral_map (hε_meas n k j i).aemeasurable aestronglyMeasurable_id
    rw [← h1, hMap]
    exact hν_mean k j
  have hA_conv : ∀ k j δ, 0 < δ → Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ dist (hAdh k j (X_rec n k ω j)) (hAdh k j (xLim k j))}) l (𝓝 0) := fun k j ↦
    tendsto_measureReal_actualIntervention_dist_ge (fun n ω ↦ X_rec n k ω j) (xLim k j)
      (hAdh k j) (hX_conv k j) (hhAdh_cont k j).continuousAt
  have hSplit : ∀ n (ω : Ω n) (β : EuclideanSpace ℝ (ParamIdx p q)),
      matToEuclid (-lagoEstDeriv h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
        (fun k j i ↦ Y n k j i ω) β) -
      matToEuclid (lagoLimitNegDeriv h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar β) =
      ((totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • φ₁ (hAdh k j (X_rec n k ω j)) (z k j) β +
        (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), (N n k j : ℝ) •
          ψ₁ (hAdh k j (X_rec n k ω j)) (z k j) β) -
      ∑ k : Fin K, ∑ j : Fin (J k), α k j •
        ψ₁ (hAdh k j (xLim k j)) (z k j) β := fun n ω β ↦ by
    dsimp [totalN, φ₁, ψ₁, lagoEstDeriv, lagoLimitNegDeriv]
    simp_rw [hY_eq]
    rw [← matToEuclid_sub, add_sub_assoc]
    have hMat :
        -((1 / (totalSampleSize J (N n) : ℝ)) •
            ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
              (((glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω -
                  glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) *
                deriv (deriv h) ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ) •
                  outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j)) -
                outerProd (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β))) -
          ∑ k : Fin K, ∑ j : Fin (J k), α k j •
            (outerProd (glmScoreFactor h (hAdh k j (xLim k j)) (z k j) β) -
              ((glmMean h (hAdh k j (xLim k j)) (z k j) βStar -
                glmMean h (hAdh k j (xLim k j)) (z k j) β) *
                deriv (deriv h) ⟪designVec (hAdh k j (xLim k j)) (z k j), β⟫_ℝ) •
                  outerProd (designVec (hAdh k j (xLim k j)) (z k j))) =
        ((totalSampleSize J (N n) : ℝ)⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            (ε n k j i ω * -deriv (deriv h)
              ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ) •
                outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j))) +
        ((totalSampleSize J (N n) : ℝ)⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), (N n k j : ℝ) •
            (outerProd (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β) -
              ((glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) *
                deriv (deriv h) ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ) •
                  outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j))) -
          ∑ k : Fin K, ∑ j : Fin (J k), α k j •
            (outerProd (glmScoreFactor h (hAdh k j (xLim k j)) (z k j) β) -
              ((glmMean h (hAdh k j (xLim k j)) (z k j) βStar -
                glmMean h (hAdh k j (xLim k j)) (z k j) β) *
                deriv (deriv h) ⟪designVec (hAdh k j (xLim k j)) (z k j), β⟫_ℝ) •
                  outerProd (designVec (hAdh k j (xLim k j)) (z k j)))) := by
      ext r c
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.add_apply, smul_eq_mul, one_div]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      have hInner :
          (∑ k : Fin K, -∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ((glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω -
                glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) *
              deriv (deriv h) ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ *
                outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j)) r c -
              outerProd (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β) r c)) =
          (∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω * -deriv (deriv h)
              ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ *
                outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j)) r c) +
          (∑ k : Fin K, ∑ j : Fin (J k), (N n k j : ℝ) *
            (outerProd (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β) r c -
              (glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) *
                deriv (deriv h) ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ *
                  outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j)) r c)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        have hConst : (N n k j : ℝ) *
            (outerProd (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β) r c -
              (glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) *
                deriv (deriv h) ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ *
                  outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j)) r c) =
            ∑ _ : Fin (N n k j),
              (outerProd (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β) r c -
                (glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                  glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) *
                  deriv (deriv h) ⟪designVec (hAdh k j (X_rec n k ω j)) (z k j), β⟫_ℝ *
                    outerProd (designVec (hAdh k j (X_rec n k ω j)) (z k j)) r c) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [hConst, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hInner]
      ring
    rw [hMat]
    simp only [matToEuclid_add, matToEuclid_sub, matToEuclid_smul, matToEuclid_sum, smul_smul]
  simp_rw [hSplit]
  exact tendsto_measureReal_sSup_estimatingEq_ge φ₁ hφ₁ ψ₁ hψ₁ hB N totalN htotalN hN α hRatio z
    (fun n k j ω ↦ hAdh k j (X_rec n k ω j)) (fun k j ↦ hAdh k j (xLim k j))
    hA_conv ε hε_meas hε_indep hε_mean hε_bdd δ hδ

end JacobianConvergence

end Papers.arxiv_2307_06552
