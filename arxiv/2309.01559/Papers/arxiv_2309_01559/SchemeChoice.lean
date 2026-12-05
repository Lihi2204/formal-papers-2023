module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Homomorphically encrypted gradient descent algorithms for quadratic
   programming", arXiv:2309.01559, https://arxiv.org/abs/2309.01559. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Papers.arxiv_2309_01559.QuadraticOptimization

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 3.1 and Homomorphic Encryption Scheme Choice (Section III-B)

Formalizes Section III-B of Bertolace, Gatsis, and Margellos (`arXiv:2309.01559`,
`main.tex:252-271`), including:

- Exact affine GD recurrence `x_{t+1} = (I - η Q) x_t - η p` and error contraction
  `‖x_t - x*‖ ≤ ‖I - η Q‖^t * ‖x₀ - x*‖` (`main.tex:260`).
- **Proposition 3.1 (`main.tex:255-261`)**:
  - `proposition_3_1_posDef`: exponential convergence to the unique minimizer `x*` when `Q ≻ 0`
    and `0 < η < 2 / λ_max(Q)`.
  - `proposition_3_1_posSemidef`: convergence to a minimizer `xLim` (the projection of `x₀` onto
    the minimizer affine subspace `x* + ker Q`) for general `Q ≽ 0` with `λ_max(Q) > 0`,
    `0 < η < 2 / λ_max(Q)`, and existence of an unconstrained minimizer `x*`.
  - Sharpness counterexamples (`proposition_3_1_counterexample_no_minimizer`,
    `proposition_3_1_counterexample_nonpos_stepsize`,
    `proposition_3_1_counterexample_psd_opNorm_eq_one`) establishing necessity of the clarified
    hypotheses (`0 < η`, minimizer existence, and `Q ≻ 0` for `‖I - η Q‖ < 1`).
- **Integer step-size and integer SPD rigidity (`main.tex:263-270`)**:
  - `exists_pos_int_stepsize_iff`: positive integer step-size `< 2 / λ_max` exists iff `λ_max < 2`.
  - `int_posDef_eq_one_of_maxEigenvalue_lt_two`: every symmetric positive-definite integer matrix
    with `λ_max(Q) < 2` is necessarily the identity matrix `Q = I`.
  - `isIntegral_eigenvalue_of_similar_int` and `int_spd_irrational_eigenvalue_counterexample`:
    matrices similar to integer matrices have algebraic-integer eigenvalues, which need not have
    integer real parts (demonstrated by `[[1, 1], [1, 2]]`).
-/

public section

namespace Papers.arxiv_2309_01559

open scoped InnerProductSpace RealInnerProductSpace
open Matrix Filter Topology

/-! ### Proposition 3.1: Gradient Descent Convergence for Unconstrained QP -/

section Proposition31

variable {ι : Type*} [Fintype ι]

/-- Exact one-step linear recurrence for Gradient Descent on an unconstrained QP (`main.tex:260`):
`x_{t+1} = (I - η Q) x_t - η p`. -/
theorem gdIter_qp_step [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (p x₀ : EuclideanSpace ℝ ι) (η : ℝ) (t : ℕ) :
    gdIter (qpObj Q p) η x₀ (t + 1) =
      toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ) (gdIter (qpObj Q p) η x₀ t) - η • p := by
  rw [gdIter_succ, gradient_qpObj hQ, qpGrad_eq]
  ext i
  simp only [toEuclideanCLM_apply, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mulVec, one_mulVec, smul_mulVec]
  ring

/-- Error propagation identity `x_{t+1} - x* = (I - η Q)(x_t - x*)` at any stationary point
`Q x* + p = 0` (`main.tex:260`). -/
theorem gdIter_qp_sub_minimizer_step [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {p xStar : EuclideanSpace ℝ ι} (hstat : qpGrad Q p xStar = 0)
    (x₀ : EuclideanSpace ℝ ι) (η : ℝ) (t : ℕ) :
    gdIter (qpObj Q p) η x₀ (t + 1) - xStar =
      toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ) (gdIter (qpObj Q p) η x₀ t - xStar) := by
  have hfixed : xStar = toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ) xStar - η • p := by
    have hgrad : WithLp.toLp 2 (Q *ᵥ xStar.ofLp) + p = 0 := by
      rwa [← qpGrad_eq]
    ext i
    have hi : (Q *ᵥ xStar.ofLp) i + p.ofLp i = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hgrad
      simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply] using h0
    simp only [toEuclideanCLM_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_mulVec, one_mulVec, smul_mulVec]
    have hmul : η * (Q *ᵥ xStar.ofLp) i + η * p.ofLp i = 0 := by
      rw [← mul_add, hi, mul_zero]
    linarith
  rw [gdIter_qp_step hQ p x₀ η t, map_sub]
  conv_lhs => rw [hfixed]
  abel

/-- Norm contraction bound for GD on a symmetric QP (`main.tex:260`):
`‖x_t - x*‖ ≤ ‖I - η Q‖^t * ‖x₀ - x*‖`. -/
theorem gdIter_qp_norm_sub_le [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {p xStar : EuclideanSpace ℝ ι} (hstat : qpGrad Q p xStar = 0)
    (x₀ : EuclideanSpace ℝ ι) (η : ℝ) (t : ℕ) :
    ‖gdIter (qpObj Q p) η x₀ t - xStar‖ ≤
      ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ ^ t * ‖x₀ - xStar‖ := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [gdIter_qp_sub_minimizer_step hQ hstat x₀ η n]
    calc ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ) (gdIter (qpObj Q p) η x₀ n - xStar)‖
        ≤ ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ *
            ‖gdIter (qpObj Q p) η x₀ n - xStar‖ :=
          (toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)).le_opNorm _
      _ ≤ ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ *
            (‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ ^ n * ‖x₀ - xStar‖) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ ^ (n + 1) * ‖x₀ - xStar‖ := by
          rw [pow_succ']
          ring

/-- **Proposition 3.1 (positive-definite case, `main.tex:255-261`)**:
For a symmetric positive-definite QP (`Q ≻ 0`) on a nonempty finite-dimensional Euclidean space,
Gradient Descent with any step-size `0 < η < 2 / λ_max(Q)` converges exponentially to the unique
unconstrained minimizer `x*`. -/
theorem proposition_3_1_posDef [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (p x₀ : EuclideanSpace ℝ ι) {η : ℝ} (hη0 : 0 < η)
    (hη_hi : η < 2 / hQ.isHermitian.isSymm.maxEigenvalue)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (qpObj Q p) Set.univ xStar) :
    Tendsto (fun t ↦ gdIter (qpObj Q p) η x₀ t) atTop (𝓝 xStar) := by
  classical
  have hSymm := hQ.isHermitian.isSymm
  have hstat : qpGrad Q p xStar = 0 :=
    (isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef p xStar).mp hmin
  have hρ_lt : ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ < 1 :=
    opNorm_one_sub_smul_lt_one hQ hη0 hη_hi
  have hρ_pow : Tendsto (fun t : ℕ ↦ ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ ^ t)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hρ_lt
  have hnorm : Tendsto (fun t ↦ ‖gdIter (qpObj Q p) η x₀ t - xStar‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ gdIter_qp_norm_sub_le hSymm hstat x₀ η t) ?_
    simpa only [zero_mul] using hρ_pow.mul_const ‖x₀ - xStar‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- **Proposition 3.1 (general positive-semidefinite case, `main.tex:255-261`)**:
For a symmetric positive-semidefinite QP (`Q ≽ 0`) with `λ_max(Q) > 0` admitting an unconstrained
minimizer `x*`, Gradient Descent with any step-size `0 < η < 2 / λ_max(Q)` converges to an
unconstrained minimizer `xLim` (with objective value converging to `f(x*)` and gradient converging
to `0`). -/
theorem proposition_3_1_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (hmax_pos : 0 < hQ.isHermitian.isSymm.maxEigenvalue)
    (p x₀ : EuclideanSpace ℝ ι) {η : ℝ} (hη0 : 0 < η)
    (hη_hi : η < 2 / hQ.isHermitian.isSymm.maxEigenvalue)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn (qpObj Q p) Set.univ xStar) :
    ∃ xLim : EuclideanSpace ℝ ι,
      IsMinOn (qpObj Q p) Set.univ xLim ∧
        Tendsto (fun t ↦ gdIter (qpObj Q p) η x₀ t) atTop (𝓝 xLim) ∧
        Tendsto (fun t ↦ qpObj Q p (gdIter (qpObj Q p) η x₀ t)) atTop (𝓝 (qpObj Q p xStar)) ∧
        Tendsto (fun t ↦ gradient (qpObj Q p) (gdIter (qpObj Q p) η x₀ t)) atTop (𝓝 0) := by
  classical
  have hSymm := hQ.isHermitian.isSymm
  let hH := isHermitian_iff_isSymm.mpr hSymm
  let b := hH.eigenvectorBasis
  have hstat : qpGrad Q p xStar = 0 :=
    (isMinOn_qpObj_iff_qpGrad_eq_zero hQ p xStar).mp hmin
  -- Coordinate evolution in the eigenbasis b: c_t(i) = (1 - η λ_i)^t * c_0(i).
  have hcoord : ∀ t i,
      b.repr (gdIter (qpObj Q p) η x₀ t - xStar) i =
        (1 - η * hH.eigenvalues i) ^ t * b.repr (x₀ - xStar) i := by
    intro t
    induction t with
    | zero =>
      intro i
      simp
    | succ n ih =>
      intro i
      rw [gdIter_qp_sub_minimizer_step hSymm hstat x₀ η n]
      have hstep_coord : ∀ v : EuclideanSpace ℝ ι,
          b.repr (toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ) v) i =
            (1 - η * hH.eigenvalues i) * b.repr v i := by
        intro v
        rw [b.repr_apply_apply, b.repr_apply_apply]
        simp only [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hS : (1 - η • Q : Matrix ι ι ℝ).IsSymm := isSymm_one_sub_smul hSymm η
        have heig : (1 - η • Q : Matrix ι ι ℝ) *ᵥ (b i).ofLp =
            (1 - η * hH.eigenvalues i) • (b i).ofLp := by
          rw [sub_mulVec, one_mulVec, smul_mulVec, hH.mulVec_eigenvectorBasis, smul_smul,
            sub_smul, one_smul]
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS.eq, heig,
          smul_dotProduct, smul_eq_mul, dotProduct_comm]
      rw [hstep_coord, ih, pow_succ', mul_assoc]
  -- Define xLim = xStar + projection of (x₀ - xStar) onto ker Q.
  let kerCoord : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i ↦ if hH.eigenvalues i = 0 then b.repr (x₀ - xStar) i else 0)
  let u₀ : EuclideanSpace ℝ ι := b.repr.symm kerCoord
  let xLim : EuclideanSpace ℝ ι := xStar + u₀
  have hQu₀ : Q *ᵥ u₀.ofLp = 0 := by
    have hto : toEuclideanCLM Q u₀ = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero, b.repr_apply_apply]
      simp only [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_zero, Pi.zero_apply]
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hSymm.eq,
        hH.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul, dotProduct_comm]
      have hrepr_u₀ : u₀.ofLp ⬝ᵥ (b i).ofLp = kerCoord.ofLp i := by
        have h1 := b.repr_apply_apply u₀ i
        have h2 : b.repr u₀ = kerCoord := b.repr.apply_symm_apply kerCoord
        rw [h2] at h1
        simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h1.symm
      rw [hrepr_u₀]
      simp only [kerCoord]
      split_ifs with h0
      · simp [h0]
      · simp
    have h0 := congrArg WithLp.ofLp hto
    simpa [toEuclideanCLM_apply] using h0
  have hstat_lim : qpGrad Q p xLim = 0 := by
    ext i
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hstat
    rw [qpGrad_eq] at h0 ⊢
    simp only [xLim, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
      mulVec_add, hQu₀, add_zero] at h0 ⊢
    exact h0
  have hmin_lim : IsMinOn (qpObj Q p) Set.univ xLim :=
    (isMinOn_qpObj_iff_qpGrad_eq_zero hQ p xLim).mpr hstat_lim
  -- Show ‖x_t - xLim‖² → 0 coordinatewise in the eigenbasis b.
  have heig_nonneg : ∀ i, 0 ≤ hH.eigenvalues i := fun i ↦ by
    have h1 := hQ.dotProduct_mulVec_nonneg (b i).ofLp
    rw [star_trivial, hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at h1
    have hnorm1 : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
      have hsq := EuclideanSpace.real_norm_sq_eq (b i)
      rw [b.orthonormal.1 i, one_pow] at hsq
      simpa [dotProduct, sq] using hsq.symm
    rwa [hnorm1, mul_one] at h1
  have heig_le : ∀ i, hH.eigenvalues i ≤ hSymm.maxEigenvalue := fun i ↦ by
    rw [Matrix.IsSymm.maxEigenvalue_def]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have hcoord_lim : ∀ i, Tendsto (fun t ↦ (b.repr (gdIter (qpObj Q p) η x₀ t - xLim) i) ^ 2)
      atTop (𝓝 0) := by
    intro i
    have hsub_eq : ∀ t, b.repr (gdIter (qpObj Q p) η x₀ t - xLim) i =
        b.repr (gdIter (qpObj Q p) η x₀ t - xStar) i - kerCoord i := by
      intro t
      have hvec : gdIter (qpObj Q p) η x₀ t - xLim = (gdIter (qpObj Q p) η x₀ t - xStar) - u₀ := by
        dsimp only [xLim]
        abel
      rw [hvec, map_sub, b.repr.apply_symm_apply]
      rfl
    by_cases h0 : hH.eigenvalues i = 0
    · have hzero : ∀ t, (b.repr (gdIter (qpObj Q p) η x₀ t - xLim) i) ^ 2 = 0 := by
        intro t
        rw [hsub_eq t, hcoord t i, h0]
        simp [kerCoord, h0]
      simp_rw [hzero]
      exact tendsto_const_nhds
    · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (heig_nonneg i) (Ne.symm h0)
      have hηmax : η * hSymm.maxEigenvalue < 2 := (lt_div_iff₀ hmax_pos).mp hη_hi
      have hηi_pos : 0 < η * hH.eigenvalues i := mul_pos hη0 hpos
      have hηi_lt : η * hH.eigenvalues i < 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (heig_le i) hη0.le) hηmax
      have habs : |1 - η * hH.eigenvalues i| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hpow0 : Tendsto (fun t : ℕ ↦ ((1 - η * hH.eigenvalues i) ^ 2) ^ t) atTop (𝓝 0) := by
        refine tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ?_
        rw [← sq_abs]
        have h1 : |1 - η * hH.eigenvalues i| ^ 2 < 1 ^ 2 :=
          pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
        simpa using h1
      have heq_t : ∀ t, (b.repr (gdIter (qpObj Q p) η x₀ t - xLim) i) ^ 2 =
          ((1 - η * hH.eigenvalues i) ^ 2) ^ t * (b.repr (x₀ - xStar) i) ^ 2 := by
        intro t
        rw [hsub_eq t, hcoord t i]
        simp only [kerCoord, h0, ↓reduceIte, sub_zero, mul_pow, pow_right_comm]
      simp_rw [heq_t]
      simpa only [zero_mul] using hpow0.mul_const ((b.repr (x₀ - xStar) i) ^ 2)
  have hnorm_sq : Tendsto (fun t ↦ ‖gdIter (qpObj Q p) η x₀ t - xLim‖ ^ 2) atTop (𝓝 0) := by
    have hsum_eq : ∀ t, ‖gdIter (qpObj Q p) η x₀ t - xLim‖ ^ 2 =
        ∑ i, (b.repr (gdIter (qpObj Q p) η x₀ t - xLim) i) ^ 2 := fun t ↦ by
      rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.real_norm_sq_eq]
    simp_rw [hsum_eq]
    have hfin : ∀ s : Finset ι,
        Tendsto (fun t ↦ ∑ i ∈ s, (b.repr (gdIter (qpObj Q p) η x₀ t - xLim) i) ^ 2)
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa only [add_zero] using (hcoord_lim a).add ih
    exact hfin Finset.univ
  have hnorm : Tendsto (fun t ↦ ‖gdIter (qpObj Q p) η x₀ t - xLim‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hlim : Tendsto (fun t ↦ gdIter (qpObj Q p) η x₀ t) atTop (𝓝 xLim) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hf_eq : qpObj Q p xLim = qpObj Q p xStar :=
    le_antisymm (hmin_lim (Set.mem_univ xStar)) (hmin (Set.mem_univ xLim))
  have hf_lim : Tendsto (fun t ↦ qpObj Q p (gdIter (qpObj Q p) η x₀ t))
      atTop (𝓝 (qpObj Q p xStar)) := by
    rw [← hf_eq]
    exact ((contDiff_qpObj Q p).continuous.tendsto xLim).comp hlim
  have hgrad_lim : Tendsto (fun t ↦ gradient (qpObj Q p) (gdIter (qpObj Q p) η x₀ t))
      atTop (𝓝 0) := by
    have hgrad_eq : (fun x ↦ gradient (qpObj Q p) x) = fun x ↦ toEuclideanCLM Q x + p := by
      ext x
      rw [gradient_qpObj hSymm, qpGrad_eq, toEuclideanCLM_apply]
    have hcont : Continuous (fun x ↦ gradient (qpObj Q p) x) := by
      rw [hgrad_eq]
      exact (toEuclideanCLM Q).continuous.add continuous_const
    have h0 : gradient (qpObj Q p) xLim = 0 := by
      rw [gradient_qpObj hSymm, hstat_lim]
    rw [← h0]
    exact (hcont.tendsto xLim).comp hlim
  exact ⟨xLim, hmin_lim, hlim, hf_lim, hgrad_lim⟩

end Proposition31

/-! ### Formalization Notes Counterexamples for Proposition 3.1 -/

section Proposition31Counterexamples

/-- **Formalization Note (Proposition 3.1, `main.tex:255-261`)**:
Without assuming existence of an unconstrained minimizer (or strict positive definiteness `Q ≻ 0`),
the literal statement for `Q ≽ 0` fails: for `Q = diag(1, 0) ≽ 0`, `p = (0, 1)`, `λ_max = 1`, and
`η = 1 < 2 / λ_max`, the GD iterates satisfy `x_t = (0, -t)` and diverge. -/
theorem proposition_3_1_counterexample_no_minimizer :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    ∃ (hQ : Q.PosSemidef),
      hQ.isHermitian.isSymm.maxEigenvalue = 1 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 / hQ.isHermitian.isSymm.maxEigenvalue ∧
      ¬ ∃ L : EuclideanSpace ℝ (Fin 2), Tendsto (gdIter (qpObj Q p) 1 x₀) atTop (𝓝 L) := by
  intro Q p x₀
  have hQ : Q.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSymm := hQ.isHermitian.isSymm
  have hmax : hSymm.maxEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 1)]
    · have h := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![1, 0]
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two] at h
      linarith
  refine ⟨hQ, hmax, zero_lt_one, by rw [hmax]; norm_num, ?_⟩
  rintro ⟨L, hL⟩
  have hcoord1 : ∀ t : ℕ, (gdIter (qpObj Q p) 1 x₀ t) 1 = -(t : ℝ) := by
    intro t
    induction t with
    | zero => simp [x₀]
    | succ n ih =>
      rw [gdIter_succ, gradient_qpObj hSymm, qpGrad_eq]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, one_mul, ih, Q, p, Matrix.mulVec_diagonal,
        Matrix.cons_val_one]
      push_cast
      ring
  have hL1 : Tendsto (fun t : ℕ ↦ (gdIter (qpObj Q p) 1 x₀ t) 1) atTop (𝓝 (L 1)) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto L |>.comp hL
  simp_rw [hcoord1] at hL1
  have hbot : Tendsto (fun t : ℕ ↦ -(t : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atBot hbot (L 1) hL1

/-- **Formalization Note (Proposition 3.1, `main.tex:255-261`)**:
Without the positivity condition `0 < η`, the literal inequality `η < 2 / λ_max` allows `η = -1`,
for which GD on `Q = [1] ≻ 0`, `p = 0` gives `x_t = 2^t x₀` and diverges for `x₀ = 1`. -/
theorem proposition_3_1_counterexample_nonpos_stepsize :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let p : EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ∃ (hQ : Q.PosDef),
      hQ.isHermitian.isSymm.maxEigenvalue = 1 ∧
      (-1 : ℝ) < 2 / hQ.isHermitian.isSymm.maxEigenvalue ∧
      ¬ ∃ L : EuclideanSpace ℝ (Fin 1), Tendsto (gdIter (qpObj Q p) (-1) x₀) atTop (𝓝 L) := by
  intro Q p x₀
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hSymm := hQ.isHermitian.isSymm
  have hmax : hSymm.maxEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      simp [Q]
    · have h := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![1]
      simp [Q, dotProduct] at h
      linarith
  refine ⟨hQ, hmax, by rw [hmax]; norm_num, ?_⟩
  rintro ⟨L, hL⟩
  have hcoord0 : ∀ t : ℕ, (gdIter (qpObj Q p) (-1) x₀ t) 0 = (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp [x₀]
    | succ n ih =>
      rw [gdIter_succ, gradient_qpObj hSymm, qpGrad_eq]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Q, p,
        one_mulVec, add_zero, ih]
      rw [pow_succ]
      ring
  have hL0 : Tendsto (fun t : ℕ ↦ (gdIter (qpObj Q p) (-1) x₀ t) 0) atTop (𝓝 (L 0)) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto L |>.comp hL
  simp_rw [hcoord0] at hL0
  have htop : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact not_tendsto_nhds_of_tendsto_atTop htop (L 0) hL0

/-- **Formalization Note (Proposition 3.1 proof, `main.tex:260`)**:
For singular positive-semidefinite `Q = diag(1, 0) ≽ 0` with `p = 0` and `η = 1 ∈ (0, 2 / λ_max)`,
the iteration matrix has operator norm `‖I - η Q‖ = 1` (not `< 1`), and GD starting from
`x₀ = (0, 1)` stays constant at `(0, 1)` rather than converging to the minimizer `x* = (0, 0)`. -/
theorem proposition_3_1_counterexample_psd_opNorm_eq_one :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ∃ (hQ : Q.PosSemidef),
      hQ.isHermitian.isSymm.maxEigenvalue = 1 ∧
      ‖toEuclideanCLM (1 - (1 : ℝ) • Q : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 ∧
      IsMinOn (qpObj Q p) Set.univ 0 ∧
      ∀ t : ℕ, gdIter (qpObj Q p) 1 x₀ t = x₀ := by
  intro Q p x₀
  have hQ : Q.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSymm := hQ.isHermitian.isSymm
  have hmin : hSymm.minEigenvalue = 0 := by
    refine le_antisymm ?_ ?_
    · have h := hSymm.minEigenvalue_mul_dotProduct_le ![0, 1]
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two] at h
      linarith
    · refine hSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg c
  have hmax : hSymm.maxEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 1)]
    · have h := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![1, 0]
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two] at h
      linarith
  have hop : ‖toEuclideanCLM (1 - (1 : ℝ) • Q : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [opNorm_one_sub_smul_eq hSymm zero_le_one, hmin, hmax]
    norm_num
  have hmin0 : IsMinOn (qpObj Q p) Set.univ 0 := by
    rw [isMinOn_qpObj_iff_qpGrad_eq_zero hQ]
    simp [p]
  have hconst : ∀ t, gdIter (qpObj Q p) 1 x₀ t = x₀ := by
    intro t
    induction t with
    | zero => exact gdIter_zero _ _ _
    | succ n ih =>
      rw [gdIter_succ, ih, gradient_qpObj hSymm, qpGrad_eq]
      ext i
      fin_cases i <;> simp [Q, p, x₀, Matrix.mulVec_diagonal]
  exact ⟨hQ, hmax, hop, hmin0, hconst⟩

end Proposition31Counterexamples

/-! ### Section III-B: Integer Step-Sizes and Integer SPD Rigidity (`Q = I`) -/

section IntegerRigidity

/-- **Section III-B (`main.tex:263`)**: For `λ_max > 0`, a positive integer step-size `η ∈ ℤ`
satisfying `0 < η < 2 / λ_max` exists if and only if `λ_max < 2`. -/
theorem exists_pos_int_stepsize_iff {lmax : ℝ} (hlmax : 0 < lmax) :
    (∃ η : ℤ, 0 < (η : ℝ) ∧ (η : ℝ) < 2 / lmax) ↔ lmax < 2 := by
  constructor
  · rintro ⟨η, hη0, hηlt⟩
    have hη_ge1 : (1 : ℝ) ≤ (η : ℝ) := by
      have : (1 : ℤ) ≤ η := by
        have hpos : (0 : ℤ) < η := Int.cast_pos.mp hη0
        omega
      exact_mod_cast this
    have h1 : (1 : ℝ) < 2 / lmax := lt_of_le_of_lt hη_ge1 hηlt
    have h2 := (lt_div_iff₀ hlmax).mp h1
    linarith
  · intro hlt
    refine ⟨1, by norm_num, ?_⟩
    rw [Int.cast_one, lt_div_iff₀ hlmax]
    linarith

/-- **Section III-B (`main.tex:263`)**: When `1 ≤ λ_max < 2`, the unique positive integer step-size
satisfying `η < 2 / λ_max` is `η = 1`. -/
theorem pos_int_stepsize_eq_one_of_ge_one {lmax : ℝ} (hlo : 1 ≤ lmax) {η : ℤ}
    (hη0 : 0 < (η : ℝ)) (hηlt : (η : ℝ) < 2 / lmax) : η = 1 := by
  have hlmax : 0 < lmax := lt_of_lt_of_le zero_lt_one hlo
  have hη_lt2 : (η : ℝ) < 2 := by
    have hdiv : 2 / lmax ≤ 2 := by
      rw [div_le_iff₀ hlmax]
      linarith
    exact lt_of_lt_of_le hηlt hdiv
  have hpos : (0 : ℤ) < η := Int.cast_pos.mp hη0
  have hlt2 : η < 2 := by exact_mod_cast hη_lt2
  omega

/-- **Section III-B (`main.tex:270`)**: Any integer matrix `Q ∈ ℤ^{n × n}` whose real embedding is
symmetric positive definite with `λ_max(Q) < 2` must be the identity matrix `Q = I`. -/
theorem int_posDef_eq_one_of_maxEigenvalue_lt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℤ}
    (hQ : (Q.map (Int.cast : ℤ → ℝ)).PosDef)
    (hmax : hQ.isHermitian.isSymm.maxEigenvalue < 2) :
    Q = 1 := by
  let Qℝ : Matrix ι ι ℝ := Q.map (Int.cast : ℤ → ℝ)
  have hSymm : Qℝ.IsSymm := hQ.isHermitian.isSymm
  have hbasis_dot : ∀ a b : ι,
      (Pi.single a (1 : ℝ)) ⬝ᵥ (Qℝ *ᵥ Pi.single b (1 : ℝ)) = (Q a b : ℝ) := fun a b ↦ by
    simp [dotProduct, mulVec, Pi.single_apply, Qℝ]
  -- Step 1: Every diagonal entry satisfies 1 ≤ Q i i < 2, hence Q i i = 1.
  have hdiag : ∀ i : ι, Q i i = 1 := by
    intro i
    let e : ι → ℝ := Pi.single i 1
    have he_ne : e ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [e] at this
    have hdot_e : e ⬝ᵥ e = 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have hquad_e : e ⬝ᵥ (Qℝ *ᵥ e) = (Q i i : ℝ) := hbasis_dot i i
    have hpos : (0 : ℝ) < (Q i i : ℝ) := by
      rw [← hquad_e]
      simpa [star_trivial] using hQ.dotProduct_mulVec_pos he_ne
    have hupper : (Q i i : ℝ) < 2 := by
      have hray := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul e
      rw [hquad_e, hdot_e, mul_one] at hray
      exact lt_of_le_of_lt hray hmax
    have hposZ : (0 : ℤ) < Q i i := Int.cast_pos.mp hpos
    have hlt2Z : Q i i < 2 := by exact_mod_cast hupper
    omega
  -- Step 2: For i ≠ j, testing e_i ± e_j gives 2 ± 2 Q i j > 0, hence Q i j = 0.
  have hoff : ∀ i j : ι, i ≠ j → Q i j = 0 := by
    intro i j hij
    have hsym_ij : Q j i = Q i j := by
      have h := congrFun (congrFun hSymm.eq i) j
      simp only [Qℝ, Matrix.transpose_apply, Matrix.map_apply] at h
      exact Int.cast_injective h
    let vp : ι → ℝ := Pi.single i 1 + Pi.single j 1
    let vm : ι → ℝ := Pi.single i 1 - Pi.single j 1
    have hvp_ne : vp ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [vp, hij] at this
    have hvm_ne : vm ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [vm, hij] at this
    have hqp : vp ⬝ᵥ (Qℝ *ᵥ vp) = 2 + 2 * (Q i j : ℝ) := by
      simp only [vp, dotProduct_add, add_dotProduct, mulVec_add, hbasis_dot, hdiag i, hdiag j,
        hsym_ij, Int.cast_one]
      ring
    have hqm : vm ⬝ᵥ (Qℝ *ᵥ vm) = 2 - 2 * (Q i j : ℝ) := by
      simp only [vm, dotProduct_sub, sub_dotProduct, mulVec_sub, hbasis_dot, hdiag i, hdiag j,
        hsym_ij, Int.cast_one]
      ring
    have hp_pos : 0 < 2 + 2 * (Q i j : ℝ) := by
      rw [← hqp]
      simpa [star_trivial] using hQ.dotProduct_mulVec_pos hvp_ne
    have hm_pos : 0 < 2 - 2 * (Q i j : ℝ) := by
      rw [← hqm]
      simpa [star_trivial] using hQ.dotProduct_mulVec_pos hvm_ne
    have hgt : (-1 : ℤ) < Q i j := by
      have : (-1 : ℝ) < (Q i j : ℝ) := by linarith
      exact_mod_cast this
    have hlt : Q i j < 1 := by
      have : (Q i j : ℝ) < 1 := by linarith
      exact_mod_cast this
    omega
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  · simp [hij, hoff i j hij]

/-- **Section III-B (`main.tex:266-269`)**: If a real matrix `Q` is similar to an integer matrix
`A ∈ ℤ^{n × n}` via an invertible `T` (`T * Q * T⁻¹ = A`), then every real eigenvalue `μ` of `Q`
is an algebraic integer (`IsIntegral ℤ μ`), being a root of the monic integer polynomial
`A.charpoly`. -/
theorem isIntegral_eigenvalue_of_similar_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q T : Matrix ι ι ℝ} {A : Matrix ι ι ℤ}
    (hT : IsUnit T.det) (hsim : T * Q * T⁻¹ = A.map (Int.cast : ℤ → ℝ))
    {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (heig : Q *ᵥ v = μ • v) :
    IsIntegral ℤ μ := by
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  have hchar_eq : (A.map (Int.cast : ℤ → ℝ)).charpoly = Q.charpoly := by
    rw [← hsim]
    have hinv' : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
    have h1 : (T * Q * T⁻¹).charpoly = ((T * Q) * T⁻¹).charpoly := rfl
    rw [h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
  have hmap : A.charpoly.map (Int.castRingHom ℝ) = (A.map (Int.cast : ℤ → ℝ)).charpoly := by
    change (Polynomial.mapRingHom (Int.castRingHom ℝ)) (Matrix.charmatrix A).det =
      (Matrix.charmatrix (A.map (Int.cast : ℤ → ℝ))).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  have halg : (algebraMap ℤ ℝ) = Int.castRingHom ℝ := rfl
  rw [halg, Polynomial.eval₂_eq_eval_map, hmap, hchar_eq]
  have hdet_eval : Q.charpoly.eval μ = (Matrix.scalar ι μ - Q).det := by
    change (Polynomial.evalRingHom μ) (Matrix.charmatrix Q).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [hdet_eval]
  have hmul0 : (Matrix.scalar ι μ - Q) *ᵥ v = 0 := by
    ext i
    simp [sub_mulVec, Matrix.scalar_apply, heig]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul0⟩

/-- **Formalization Note (`main.tex:269`)**: An integer symmetric positive-definite matrix (already
in `ℤ^{2 × 2}`, so `T = I` satisfies `T Q T⁻¹ ∈ ℤ^{2 × 2}`) need not have integer eigenvalues:
`A = [[1, 1], [1, 2]]` is symmetric positive definite with irrational eigenvalue `(3 + √5) / 2`. -/
theorem int_spd_irrational_eigenvalue_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 1
    let Aℝ : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)
    let μ : ℝ := (3 + Real.sqrt 5) / 2
    let v : Fin 2 → ℝ := ![1, (1 + Real.sqrt 5) / 2]
    Aℝ.PosDef ∧ v ≠ 0 ∧ Aℝ *ᵥ v = μ • v ∧ ¬ ∃ k : ℤ, (k : ℝ) = μ := by
  intro A Aℝ μ v
  have hA_symm : Aℝ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Aℝ, A]
  have hA_posDef : Aℝ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA_symm, fun x hx ↦ ?_⟩
    have hcalc : star x ⬝ᵥ (Aℝ *ᵥ x) = (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
      simp [Aℝ, A, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hcalc]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · rw [hx1, add_zero, zero_pow two_ne_zero, add_zero]
        exact sq_pos_of_ne_zero h0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx1)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have heig : Aℝ *ᵥ v = μ • v := by
    have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    ext i
    fin_cases i <;> simp [Aℝ, A, v, μ, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
  have hnotint : ¬ ∃ k : ℤ, (k : ℝ) = μ := by
    rintro ⟨k, hk⟩
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq_real : ((2 * k - 3 : ℤ) : ℝ) ^ 2 = 5 := by
      dsimp only [μ] at hk
      have hlin : ((2 * k - 3 : ℤ) : ℝ) = Real.sqrt 5 := by
        push_cast
        linarith
      rw [hlin, hsq5]
    have hsq_int : (2 * k - 3) ^ 2 = (5 : ℤ) := by exact_mod_cast hsq_real
    have hcases : 2 * k - 3 ≤ -3 ∨ 2 * k - 3 = -2 ∨ 2 * k - 3 = -1 ∨ 2 * k - 3 = 0 ∨
        2 * k - 3 = 1 ∨ 2 * k - 3 = 2 ∨ 3 ≤ 2 * k - 3 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> nlinarith
  exact ⟨hA_posDef, hv_ne, heig, hnotint⟩

end IntegerRigidity

end Papers.arxiv_2309_01559

end
