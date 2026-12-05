module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_12235.Preliminaries

/-!
# Vanilla Distributed CG, DC-Grad Algorithm, and One-Step Sequence Bounds

Formalization of the vanilla distributed conjugate gradient method and its fixed-point failure at
global optima, the Distributed Conjugate Gradient Method (`DC-Grad`), per-agent communication
equivalence, mean-sequence and dynamic average consensus identities, and the repaired Frobenius-norm
one-step sequence bounds (Lemma 1).

## Main declarations

* **Matrix row-vector and consensus helpers**: `rowVec_mul`, `rowVec_diagonal_mul`,
  `mul_replicateRowVec_of_mulVec_one`, `rowMean_mul_of_one_vecMul`.
* **Vanilla distributed CG**: `VanillaState`, `vanillaInit`, `vanillaNext`, `vanillaIter`, the
  non-fixed-point theorem `vanillaIter_one_x_ne_replicateRowVec`, and the concrete two-agent
  witness `vanillaIter_non_fixed_point_witness`.
* **DC-Grad algorithm**: `DCGradState`, `dcGradInit`, `dcGradStep`, `dcGradIter`, together with
  per-agent update equivalences `rowVec_dcGradIter_succ_x_of_isCompatible`,
  `rowVec_dcGradIter_succ_s`, `rowVec_dcGradIter_succ_z_of_isCompatible`, and fixed-point
  characterization `dcGradStep_fixedPoint`.
* **Mean-sequence and consensus-violation identities**: `rowMean_dcGradIter_succ_x`,
  `rowMean_dcGradIter_succ_s`, `rowMean_dcGradIter_succ_z`, `rowMean_dcGradIter_z_eq_s`,
  `consensusViolation_dcGradIter_succ_x`, `consensusViolation_dcGradIter_succ_s`,
  `consensusViolation_dcGradIter_succ_z`.
* **One-step Frobenius-norm sequence bounds**: `consensusViolation_dcGradIter_succ_x_norm_le`,
  `consensusViolation_dcGradIter_succ_s_norm_le`,
  `consensusViolation_dcGradIter_succ_s_norm_le_of_abs_le`,
  `consensusViolation_dcGradIter_succ_s_norm_le_of_uniform`,
  `consensusViolation_dcGradIter_succ_z_norm_le`,
  `consensusViolation_dcGradIter_succ_z_norm_le_zero`,
  `consensusViolation_dcGradIter_succ_z_norm_le_succ`,
  `dcGradIter_one_s_sub_zero_norm_le_of_uniform`, and `dcGradIter_succ_s_sub_norm_le_of_uniform`.

## Source correspondence

* `sections/distributed_algorithm.tex`
  (`\label{sec:distirbuted_alg}`, `arXiv:2309.12235v1`): equations (12)–(23) and Algorithm 1.
* `sections/convergence_analysis.tex`: mean sequences (25)–(30) and Lemma
  `\label{lem:sequence_bounds}` (31)–(33).
* `sections/appendix.tex`:
  one-step sequence-bound derivation.

## Formalization Notes

* Lemma `\label{lem:sequence_bounds}` in `convergence_analysis.tex` and Appendix A of
  `arXiv:2309.12235v1` state bounds in the matrix spectral norm `‖·‖₂` using `‖g̃^{(k+1)}‖₂` and
  `‖g^{(k+1)} - g^{(k)}‖₂ ≤ L ‖x^{(k+1)} - x^{(k)}‖₂`, which omits a `√N` dimension factor in
  spectral norm; here the bounds are formalized in the Frobenius norm `‖·‖`, where
  `frobenius_norm_gradMatrix_sub_le` holds without dimension loss.
* Equation (33) of `convergence_analysis.tex` writes `‖β^{(k-1)} · s^{(k-1)}‖` for all `k`; we
  separate the `k = 0` step (`consensusViolation_dcGradIter_succ_z_norm_le_zero`) from `k + 1`
  (`consensusViolation_dcGradIter_succ_z_norm_le_succ`) to avoid `0 - 1` truncation on `ℕ`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_12235

/-! ### 1. Row-Vector and Mixing-Matrix Algebraic Helpers -/

section MatrixHelpers
variable {N n : ℕ}

/-- Row extraction distributes over left matrix multiplication as a linear combination of rows. -/
theorem rowVec_mul (W : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (W * B) i = ∑ j : Fin N, W i j • rowVec B j := by
  ext m; simp [rowVec_apply, Matrix.mul_apply, Finset.sum_apply]

@[simp, grind =] theorem rowVec_diagonal_mul (v : Fin N → ℝ) (B : Matrix (Fin N) (Fin n) ℝ)
    (i : Fin N) : rowVec (Matrix.diagonal v * B) i = v i • rowVec B i := by
  ext m; simp [rowVec_apply, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Left multiplication by a row-stochastic matrix fixes any consensus-replicated matrix. -/
theorem mul_replicateRowVec_of_mulVec_one {W : Matrix (Fin N) (Fin N) ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : EuclideanSpace ℝ (Fin n)) :
    W * replicateRowVec N x = replicateRowVec N x := by
  ext i m
  have hi := congrFun hrow i
  simp only [Matrix.mulVec, dotProduct, mul_one] at hi
  simp only [Matrix.mul_apply, replicateRowVec_apply, ← Finset.sum_mul, hi, one_mul]

/-- Left multiplication by a column-stochastic matrix preserves the row-mean. -/
theorem rowMean_mul_of_one_vecMul {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (W * B) = rowMean B := by
  have havg : avgMatrix N * W = avgMatrix N := by
    ext i j
    have hj := congrFun hcol j
    simp only [Matrix.vecMul, dotProduct, one_mul] at hj
    simp only [Matrix.mul_apply, avgMatrix_apply, ← Finset.mul_sum, hj, mul_one]
  rw [rowMean_def, rowMean_def, ← Matrix.mul_assoc, havg]

/-- Multiplying `(W - avgMatrix N)` on the right by `B` equals multiplying by
`consensusViolation B` whenever `W` is a mixing matrix. -/
theorem sub_avgMatrix_mul_eq_consensusViolation [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (B : Matrix (Fin N) (Fin n) ℝ) :
    (W - avgMatrix N) * B = (W - avgMatrix N) * consensusViolation B := by
  conv_lhs => rw [← consensusViolation_add_rowMean B]
  rw [Matrix.mul_add, hW.sub_avgMatrix_mul_rowMean, add_zero]

private lemma sum_filter_adj_or_self_smul {N n : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {W : Matrix (Fin N) (Fin N) ℝ} (hcompat : IsCompatibleMixingMatrix G W)
    (i : Fin N) (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin N, W i j • u j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∨ j = i), W i j • u j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj_not
  rw [(isCompatibleMixingMatrix_iff G W).mp hcompat i j hj_not.2 hj_not.1, zero_smul]

end MatrixHelpers

/-! ### 2. Vanilla Distributed Conjugate Gradient and Non-Fixed-Point Proposition -/

section VanillaDistributedCG
variable {N n : ℕ}

/-- State `(x, s)` of the vanilla distributed conjugate gradient algorithm. -/
@[ext]
structure VanillaState (N n : ℕ) where
  /-- Local iterate matrix `X ∈ ℝ^{N × n}`. -/
  x : Matrix (Fin N) (Fin n) ℝ
  /-- Local conjugate direction matrix `S ∈ ℝ^{N × n}`. -/
  s : Matrix (Fin N) (Fin n) ℝ

/-- Initialization of vanilla distributed CG: `X(0) = X₀`, `S(0) = -gradMatrix f X₀`. -/
noncomputable def vanillaInit (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : VanillaState N n := ⟨X₀, -gradMatrix f X₀⟩

/-- Definitional expansion of `vanillaInit`. -/
theorem vanillaInit_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : vanillaInit f X₀ = ⟨X₀, -gradMatrix f X₀⟩ := rfl
@[simp, grind =] theorem vanillaInit_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : (vanillaInit f X₀).x = X₀ := rfl
@[simp, grind =] theorem vanillaInit_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : (vanillaInit f X₀).s = -gradMatrix f X₀ := rfl

/-- One iteration step of the vanilla distributed conjugate gradient method. -/
noncomputable def vanillaNext (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : VanillaState N n) :
    VanillaState N n :=
  let x' := W * st.x + Matrix.diagonal α * st.s
  ⟨x', -gradMatrix f x' + Matrix.diagonal β * st.s⟩

/-- Definitional expansion of `vanillaNext`. -/
theorem vanillaNext_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : VanillaState N n) :
    vanillaNext f W α β st =
      ⟨W * st.x + Matrix.diagonal α * st.s,
        -gradMatrix f (W * st.x + Matrix.diagonal α * st.s) + Matrix.diagonal β * st.s⟩ := rfl
@[simp, grind =] theorem vanillaNext_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : VanillaState N n) :
    (vanillaNext f W α β st).x = W * st.x + Matrix.diagonal α * st.s := rfl
@[simp, grind =] theorem vanillaNext_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : VanillaState N n) :
    (vanillaNext f W α β st).s =
      -gradMatrix f (vanillaNext f W α β st).x + Matrix.diagonal β * st.s := rfl

/-- Trajectory `k ↦ VanillaState N n` generated by vanilla distributed CG from `X₀`. -/
noncomputable def vanillaIter (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    ℕ → VanillaState N n
  | 0 => vanillaInit f X₀
  | k + 1 => vanillaNext f W (α k) (β k) (vanillaIter f W α β X₀ k)

/-- Step `0` of `vanillaIter` equals `vanillaInit f X₀`. -/
theorem vanillaIter_zero (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    vanillaIter f W α β X₀ 0 = vanillaInit f X₀ := rfl
/-- Step `k + 1` of `vanillaIter` applies `vanillaNext` to step `k`. -/
theorem vanillaIter_succ (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    vanillaIter f W α β X₀ (k + 1) =
      vanillaNext f W (α k) (β k) (vanillaIter f W α β X₀ k) := rfl
@[simp, grind =] theorem vanillaIter_zero_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    (vanillaIter f W α β X₀ 0).x = X₀ := rfl
@[simp, grind =] theorem vanillaIter_zero_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    (vanillaIter f W α β X₀ 0).s = -gradMatrix f X₀ := rfl
@[simp, grind =] theorem vanillaIter_succ_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    (vanillaIter f W α β X₀ (k + 1)).x =
      W * (vanillaIter f W α β X₀ k).x +
        Matrix.diagonal (α k) * (vanillaIter f W α β X₀ k).s := rfl
@[simp, grind =] theorem vanillaIter_succ_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    (vanillaIter f W α β X₀ (k + 1)).s =
      -gradMatrix f (vanillaIter f W α β X₀ (k + 1)).x +
        Matrix.diagonal (β k) * (vanillaIter f W α β X₀ k).s := rfl

/-- Starting from consensus `replicateRowVec N xStar` under a row-stochastic matrix `W`, step `1`
of vanilla distributed CG moves agent `i` to `xStar - α 0 i • gradient (f i) xStar`. -/
theorem vanillaIter_one_x_rowVec_replicateRowVec (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (α β : ℕ → Fin N → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    rowVec (vanillaIter f W α β (replicateRowVec N xStar) 1).x i =
      xStar - α 0 i • gradient (f i) xStar := by
  rw [vanillaIter_succ_x, vanillaIter_zero_x, vanillaIter_zero_s,
    mul_replicateRowVec_of_mulVec_one hrow xStar, rowVec_add, rowVec_replicateRowVec,
    rowVec_diagonal_mul, rowVec_neg, rowVec_gradMatrix, rowVec_replicateRowVec, smul_neg,
    sub_eq_add_neg]

/-- **Non-Fixed-Point Proposition for Vanilla Distributed CG**: if `W` is row-stochastic and
some agent `i` has `α 0 i ≠ 0` and `gradient (f i) xStar ≠ 0`, then consensus at `xStar` is not a
fixed point of `vanillaIter`: agent `i`'s iterate at step `1` differs from `xStar`, and hence the
step-`1` iterate matrix differs from `replicateRowVec N xStar`. -/
theorem vanillaIter_one_x_ne_replicateRowVec (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (α β : ℕ → Fin N → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) {i : Fin N}
    (hα : α 0 i ≠ 0) (hg : gradient (f i) xStar ≠ 0) :
    rowVec (vanillaIter f W α β (replicateRowVec N xStar) 1).x i ≠ xStar ∧
      (vanillaIter f W α β (replicateRowVec N xStar) 1).x ≠ replicateRowVec N xStar := by
  have hrow_i : rowVec (vanillaIter f W α β (replicateRowVec N xStar) 1).x i ≠ xStar := by
    rw [vanillaIter_one_x_rowVec_replicateRowVec f hrow α β xStar i]
    intro heq
    rcases smul_eq_zero.mp (sub_eq_self.mp heq) with h0 | h0
    · exact hα h0
    · exact hg h0
  exact ⟨hrow_i, fun hmat ↦ hrow_i (by rw [hmat, rowVec_replicateRowVec])⟩

private lemma hasGradientAt_quad_oneDim (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2)
      ((x 0 - c) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) x := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hinner : ∀ h : EuclideanSpace ℝ (Fin 1), ⟪(x 0 - c) • u, h⟫_ℝ = (x 0 - c) * h 0 := by
    intro h; rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, u]
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε; rw [Metric.eventually_nhds_iff]
  refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hdiff : ((x + h) 0 - c) ^ 2 / 2 - (x 0 - c) ^ 2 / 2 - ⟪(x 0 - c) • u, h⟫_ℝ =
      (h 0) ^ 2 / 2 := by rw [hinner h, PiLp.add_apply]; ring
  have hnorm_sq : ‖h‖ ^ 2 = (h 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  rw [hdiff, Real.norm_of_nonneg (by positivity), ← hnorm_sq]; nlinarith [norm_nonneg h]

private lemma isLSmooth_quad_oneDim (c : ℝ) :
    IsLSmooth 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hgrad : ∀ y, gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - c) ^ 2 / 2) y =
      (y 0 - c) • u := fun y ↦ (hasGradientAt_quad_oneDim c y).gradient
  refine ⟨zero_lt_one, fun y ↦ (hasGradientAt_quad_oneDim c y).differentiableAt, fun x y ↦ ?_⟩
  have hu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [u])
  have hxy : |x 0 - y 0| = ‖x - y‖ := (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    (by rw [sq_abs, EuclideanSpace.norm_sq_eq]; simp [sq])
  rw [hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs, one_mul,
    show (x 0 - c) - (y 0 - c) = x 0 - y 0 by ring, hu, mul_one, hxy]

private lemma convexOn_quad_oneDim (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hdiff : a * ((x 0 - c) ^ 2 / 2) + b * ((y 0 - c) ^ 2 / 2) -
      (a * x 0 + b * y 0 - c) ^ 2 / 2 = a * b * (x 0 - y 0) ^ 2 / 2 := by
    rw [show a = 1 - b by linarith]; ring
  have hnonneg : 0 ≤ a * b * (x 0 - y 0) ^ 2 / 2 := by positivity
  linarith

private lemma isCoercive_quad_oneDim (c : ℝ) :
    IsCoercive (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) := by
  rw [isCoercive_iff_forall_exists]; intro M
  refine ⟨|c| + Real.sqrt (2 * max M 0) + 1, fun x hx ↦ ?_⟩
  have hx0 : ‖x‖ = |x 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    (by rw [EuclideanSpace.norm_sq_eq, sq_abs]; simp [sq])
  rw [hx0] at hx
  have habs_sub : Real.sqrt (2 * max M 0) ≤ |x 0 - c| := by
    linarith [abs_sub_abs_le_abs_sub (x 0) c]
  have hsq : 2 * max M 0 ≤ (x 0 - c) ^ 2 := by
    rw [← sq_abs (x 0 - c)]
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) habs_sub 2)
  linarith [le_max_left M 0]

/-- Concrete 2-agent non-vacuity witness for the Non-Fixed-Point Proposition: for `N = 2`,
`n = 1`, `f₀(x) = (x - 1)² / 2`, and `f₁(x) = (x + 1)² / 2`, all standing convexity,
smoothness, and coercivity assumptions hold and `xStar = 0` is a global minimizer with zero global
gradient, yet `xStar` is not a fixed point of vanilla distributed CG for any row-stochastic `W` and
any step sizes `α` with `∃ i, α 0 i ≠ 0` (in particular, any positive step size). -/
theorem vanillaIter_non_fixed_point_witness :
    ∃ f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      ∃ xStar : EuclideanSpace ℝ (Fin 1),
        (∀ i, ConvexOn ℝ Set.univ (f i) ∧ IsLSmooth 1 (f i) ∧ IsCoercive (f i)) ∧
        IsMinOn (globalObj f) Set.univ xStar ∧
        gradient (globalObj f) xStar = 0 ∧
        ∀ (W : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℕ → Fin 2 → ℝ),
          (W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) → (∃ i, α 0 i ≠ 0) →
          (vanillaIter f W α β (replicateRowVec 2 xStar) 1).x ≠ replicateRowVec 2 xStar := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i y ↦ if i = 0 then (y 0 - 1) ^ 2 / 2 else (y 0 + 1) ^ 2 / 2
  have hf1 : f 1 = fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - (-1)) ^ 2 / 2 := by
    ext y; simp [f, sub_neg_eq_add]
  refine ⟨f, 0, ?_, ?_, ?_, ?_⟩
  · intro i; rcases i with ⟨_ | k, hi⟩
    · exact ⟨convexOn_quad_oneDim 1, isLSmooth_quad_oneDim 1, isCoercive_quad_oneDim 1⟩
    · have hk : k = 0 := by omega
      subst hk; change ConvexOn ℝ Set.univ (f 1) ∧ IsLSmooth 1 (f 1) ∧ IsCoercive (f 1); rw [hf1]
      exact ⟨convexOn_quad_oneDim (-1), isLSmooth_quad_oneDim (-1), isCoercive_quad_oneDim (-1)⟩
  · intro y _
    change globalObj f 0 ≤ globalObj f y
    rw [globalObj_def, globalObj_def]; simp_rw [Fin.sum_univ_two]
    have h0 : f 0 0 = 1 / 2 := by simp [f]
    have h1 : f 1 0 = 1 / 2 := by simp [f]
    have hy0 : f 0 y = (y 0 - 1) ^ 2 / 2 := by simp [f]
    have hy1 : f 1 y = (y 0 + 1) ^ 2 / 2 := by simp [f]
    rw [h0, h1, hy0, hy1]; nlinarith [sq_nonneg (y 0)]
  · have hdiff : ∀ i, Differentiable ℝ (f i) := fun i ↦ by
      rcases i with ⟨_ | k, hi⟩
      · exact (isLSmooth_quad_oneDim 1).2.1
      · have hk : k = 0 := by omega
        subst hk; change Differentiable ℝ (f 1); rw [hf1]; exact (isLSmooth_quad_oneDim (-1)).2.1
    rw [gradient_globalObj hdiff 0, Fin.sum_univ_two]
    have hg0 : gradient (f 0) 0 = (-1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      simpa [f] using (hasGradientAt_quad_oneDim 1 0).gradient
    have hg1 : gradient (f 1) 0 = (1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      simpa [hf1] using (hasGradientAt_quad_oneDim (-1) 0).gradient
    rw [hg0, hg1]; simp
  · intro W α β hrow ⟨i, hi⟩
    have hg : gradient (f i) 0 ≠ 0 := by
      let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
      have hu : u ≠ 0 := by
        intro h0; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [u] at hc
      rcases i with ⟨_ | k, hi⟩
      · have hg0 : gradient (f 0) 0 = (-1 : ℝ) • u := by
          simpa [f, u] using (hasGradientAt_quad_oneDim 1 0).gradient
        change gradient (f 0) 0 ≠ 0; rw [hg0]; exact smul_ne_zero (by norm_num) hu
      · have hk : k = 0 := by omega
        subst hk; have hg1 : gradient (f 1) 0 = (1 : ℝ) • u := by
          simpa [hf1, u] using (hasGradientAt_quad_oneDim (-1) 0).gradient
        change gradient (f 1) 0 ≠ 0; rw [hg1]; exact smul_ne_zero one_ne_zero hu
    exact (vanillaIter_one_x_ne_replicateRowVec f hrow α β 0 hi hg).2

end VanillaDistributedCG

/-! ### 3. DC-Grad Algorithm, Per-Agent Equivalence, and Fixed-Point Property -/

section DCGrad
variable {N n : ℕ}

/-- State `(x, s, z)` of the Distributed Conjugate Gradient Method (`DC-Grad`). -/
@[ext]
structure DCGradState (N n : ℕ) where
  /-- Local iterate matrix `X ∈ ℝ^{N × n}`. -/
  x : Matrix (Fin N) (Fin n) ℝ
  /-- Local conjugate direction matrix `S ∈ ℝ^{N × n}`. -/
  s : Matrix (Fin N) (Fin n) ℝ
  /-- Dynamic average consensus tracker `Z ∈ ℝ^{N × n}` estimating `s̄`. -/
  z : Matrix (Fin N) (Fin n) ℝ

/-- Initialization of `DC-Grad`: `X(0) = X₀`, `S(0) = -gradMatrix f X₀`, `Z(0) = S(0)`. -/
noncomputable def dcGradInit (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : DCGradState N n :=
  ⟨X₀, -gradMatrix f X₀, -gradMatrix f X₀⟩

/-- Definitional expansion of `dcGradInit`. -/
theorem dcGradInit_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    dcGradInit f X₀ = ⟨X₀, -gradMatrix f X₀, -gradMatrix f X₀⟩ := rfl
@[simp, grind =] theorem dcGradInit_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : (dcGradInit f X₀).x = X₀ := rfl
@[simp, grind =] theorem dcGradInit_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : (dcGradInit f X₀).s = -gradMatrix f X₀ := rfl
@[simp, grind =] theorem dcGradInit_z (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) : (dcGradInit f X₀).z = -gradMatrix f X₀ := rfl

/-- One iteration step of `DC-Grad` in matrix form. -/
noncomputable def dcGradStep (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : DCGradState N n) : DCGradState N n :=
  let x' := W * (st.x + Matrix.diagonal α * st.z)
  let s' := -gradMatrix f x' + Matrix.diagonal β * st.s
  let z' := W * (st.z + s' - st.s)
  ⟨x', s', z'⟩

/-- Definitional expansion of `dcGradStep`. -/
theorem dcGradStep_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : DCGradState N n) :
    dcGradStep f W α β st =
      let x' := W * (st.x + Matrix.diagonal α * st.z)
      let s' := -gradMatrix f x' + Matrix.diagonal β * st.s
      let z' := W * (st.z + s' - st.s)
      ⟨x', s', z'⟩ := rfl
@[simp, grind =] theorem dcGradStep_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : DCGradState N n) :
    (dcGradStep f W α β st).x = W * (st.x + Matrix.diagonal α * st.z) := rfl
@[simp, grind =] theorem dcGradStep_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : DCGradState N n) :
    (dcGradStep f W α β st).s =
      -gradMatrix f (dcGradStep f W α β st).x + Matrix.diagonal β * st.s := rfl
@[simp, grind =] theorem dcGradStep_z (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : Fin N → ℝ) (st : DCGradState N n) :
    (dcGradStep f W α β st).z =
      W * (st.z + (dcGradStep f W α β st).s - st.s) := rfl

/-- Trajectory `k ↦ DCGradState N n` generated by `DC-Grad` starting from `X₀`. -/
noncomputable def dcGradIter (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    ℕ → DCGradState N n
  | 0 => dcGradInit f X₀
  | k + 1 => dcGradStep f W (α k) (β k) (dcGradIter f W α β X₀ k)

/-- Step `0` of `dcGradIter` equals `dcGradInit f X₀`. -/
theorem dcGradIter_zero (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    dcGradIter f W α β X₀ 0 = dcGradInit f X₀ := rfl
/-- Step `k + 1` of `dcGradIter` applies `dcGradStep` to step `k`. -/
theorem dcGradIter_succ (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    dcGradIter f W α β X₀ (k + 1) =
      dcGradStep f W (α k) (β k) (dcGradIter f W α β X₀ k) := rfl
@[simp, grind =] theorem dcGradIter_zero_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    (dcGradIter f W α β X₀ 0).x = X₀ := rfl
@[simp, grind =] theorem dcGradIter_zero_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    (dcGradIter f W α β X₀ 0).s = -gradMatrix f X₀ := rfl
@[simp, grind =] theorem dcGradIter_zero_z (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) :
    (dcGradIter f W α β X₀ 0).z = -gradMatrix f X₀ := rfl
@[simp, grind =] theorem dcGradIter_succ_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    (dcGradIter f W α β X₀ (k + 1)).x =
      W * ((dcGradIter f W α β X₀ k).x +
        Matrix.diagonal (α k) * (dcGradIter f W α β X₀ k).z) := rfl
@[simp, grind =] theorem dcGradIter_succ_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    (dcGradIter f W α β X₀ (k + 1)).s =
      -gradMatrix f (dcGradIter f W α β X₀ (k + 1)).x +
        Matrix.diagonal (β k) * (dcGradIter f W α β X₀ k).s := rfl
@[simp, grind =] theorem dcGradIter_succ_z (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    (dcGradIter f W α β X₀ (k + 1)).z =
      W * ((dcGradIter f W α β X₀ k).z + (dcGradIter f W α β X₀ (k + 1)).s -
        (dcGradIter f W α β X₀ k).s) := rfl

/-- Per-agent primal update in `DC-Grad` without graph sparsity. -/
theorem rowVec_dcGradIter_succ_x (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) (i : Fin N) :
    let st := dcGradIter f W α β X₀ k
    rowVec (dcGradIter f W α β X₀ (k + 1)).x i =
      ∑ j : Fin N, W i j • (rowVec st.x j + α k j • rowVec st.z j) := by
  dsimp only; rw [dcGradIter_succ_x, rowVec_mul]; simp only [rowVec_add, rowVec_diagonal_mul]

/-- Per-agent primal update equivalence: when `W` is compatible with graph `G`, agent `i`'s
`x`-update aggregates only over neighbors `G.Adj i j` and `i` itself. -/
theorem rowVec_dcGradIter_succ_x_of_isCompatible (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {W : Matrix (Fin N) (Fin N) ℝ} (hcompat : IsCompatibleMixingMatrix G W)
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) (i : Fin N) :
    let st := dcGradIter f W α β X₀ k
    rowVec (dcGradIter f W α β X₀ (k + 1)).x i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∨ j = i),
        W i j • (rowVec st.x j + α k j • rowVec st.z j) := by
  dsimp only; rw [rowVec_dcGradIter_succ_x]; exact sum_filter_adj_or_self_smul G hcompat i _

/-- Per-agent conjugate-direction update in `DC-Grad`. -/
theorem rowVec_dcGradIter_succ_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) (i : Fin N) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    rowVec st'.s i = -gradient (f i) (rowVec st'.x i) + β k i • rowVec st.s i := by
  dsimp only; rw [dcGradIter_succ_s, rowVec_add, rowVec_neg, rowVec_gradMatrix, rowVec_diagonal_mul]

/-- Per-agent tracker update in `DC-Grad` without graph sparsity. -/
theorem rowVec_dcGradIter_succ_z (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) (i : Fin N) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    rowVec st'.z i =
      ∑ j : Fin N, W i j • (rowVec st.z j + rowVec st'.s j - rowVec st.s j) := by
  dsimp only; rw [dcGradIter_succ_z, rowVec_mul]; simp only [rowVec_sub, rowVec_add]

/-- Per-agent tracker update equivalence: when `W` is compatible with graph `G`, agent `i`'s
`z`-update aggregates only over neighbors `G.Adj i j` and `i` itself. -/
theorem rowVec_dcGradIter_succ_z_of_isCompatible (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {W : Matrix (Fin N) (Fin N) ℝ} (hcompat : IsCompatibleMixingMatrix G W)
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) (i : Fin N) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    rowVec st'.z i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∨ j = i),
        W i j • (rowVec st.z j + rowVec st'.s j - rowVec st.s j) := by
  dsimp only; rw [rowVec_dcGradIter_succ_z]; exact sum_filter_adj_or_self_smul G hcompat i _

/-- **Fixed-Point Characterization for DC-Grad**: when `W` is row-stochastic, `β` is uniform
with `b < 1`, and `xStar` is stationary for `globalObj f` (`gradient (globalObj f) xStar = 0`),
the state `⟨replicateRowVec N xStar, -(1 - b)⁻¹ • gradMatrix f (replicateRowVec N xStar), 0⟩` is
an exact fixed point of `dcGradStep` for every choice of uncoordinated step sizes `α : Fin N → ℝ`,
and satisfies the dynamic average consensus invariant `rowMean st.z = rowMean st.s`. -/
theorem dcGradStep_fixedPoint {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hdiff : ∀ i, Differentiable ℝ (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hstat : gradient (globalObj f) xStar = 0) {b : ℝ} (hb : b < 1) (α : Fin N → ℝ) :
    let st : DCGradState N n :=
      ⟨replicateRowVec N xStar, -((1 - b)⁻¹ • gradMatrix f (replicateRowVec N xStar)), 0⟩
    dcGradStep f W α (fun _ ↦ b) st = st ∧ rowMean st.z = rowMean st.s := by
  dsimp only
  set GStar := gradMatrix f (replicateRowVec N xStar)
  set st : DCGradState N n := ⟨replicateRowVec N xStar, -((1 - b)⁻¹ • GStar), 0⟩
  have h1mb : 1 - b ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hx' : (dcGradStep f W α (fun _ ↦ b) st).x = st.x := by
    rw [dcGradStep_x]
    change W * (replicateRowVec N xStar + Matrix.diagonal α * 0) = replicateRowVec N xStar
    rw [Matrix.mul_zero, add_zero, mul_replicateRowVec_of_mulVec_one hrow xStar]
  have hs' : (dcGradStep f W α (fun _ ↦ b) st).s = st.s := by
    rw [dcGradStep_s, hx']
    change -GStar + Matrix.diagonal (fun _ ↦ b) * (-((1 - b)⁻¹ • GStar)) = -((1 - b)⁻¹ • GStar)
    have hdiag : Matrix.diagonal (fun _ : Fin N ↦ b) * (-((1 - b)⁻¹ • GStar)) =
        (b * -((1 - b)⁻¹)) • GStar := by ext i j; simp [Matrix.diagonal_mul]; ring
    rw [hdiag, show -GStar = (-1 : ℝ) • GStar by simp, ← add_smul, ← neg_smul]
    congr 1; field_simp [h1mb]; ring
  have hz' : (dcGradStep f W α (fun _ ↦ b) st).z = st.z := by
    rw [dcGradStep_z, hs']; change W * (0 + st.s - st.s) = 0; simp
  have hmean_s : rowMean st.s = 0 := by
    change rowMean (-((1 - b)⁻¹ • GStar)) = 0
    rw [rowMean_neg, rowMean_smul, rowMean_eq_replicateRowVec_rowMeanVec,
      rowMeanVec_gradMatrix_replicateRowVec hdiff xStar, hstat, replicateRowVec_zero, smul_zero,
      neg_zero]
  refine ⟨DCGradState.ext hx' hs' hz', ?_⟩
  rw [hmean_s]; exact rowMean_zero

end DCGrad

/-! ### 4. Mean-Sequence Identities and Consensus-Violation Equations -/

section MeanAndViolation
variable {N n : ℕ}

/-- Mean-sequence update for `x` (`rowMean`):
`x̄^{(k+1)} = x̄^{(k)} + \overline{α^{(k)} ⋅ z^{(k)}}`. -/
theorem rowMean_dcGradIter_succ_x {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    rowMean (dcGradIter f W α β X₀ (k + 1)).x =
      rowMean st.x + rowMean (Matrix.diagonal (α k) * st.z) := by
  dsimp only; rw [dcGradIter_succ_x, rowMean_mul_of_one_vecMul hcol, rowMean_add]

/-- Mean-sequence update for `s` (`rowMean`):
`s̄^{(k+1)} = -\overline{g^{(k+1)}} + \overline{β^{(k)} ⋅ s^{(k)}}`. -/
theorem rowMean_dcGradIter_succ_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    rowMean st'.s = -rowMean (gradMatrix f st'.x) + rowMean (Matrix.diagonal (β k) * st.s) := by
  dsimp only; rw [dcGradIter_succ_s, rowMean_add, rowMean_neg]

/-- Mean-sequence update for `z` (`rowMean`): `z̄^{(k+1)} = z̄^{(k)} + s̄^{(k+1)} - s̄^{(k)}`. -/
theorem rowMean_dcGradIter_succ_z {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    rowMean st'.z = rowMean st.z + rowMean st'.s - rowMean st.s := by
  dsimp only; rw [dcGradIter_succ_z, rowMean_mul_of_one_vecMul hcol, rowMean_sub, rowMean_add]

/-- **Dynamic Average Consensus Invariant**: when `W` is column-stochastic, the row-mean of the
tracking variable `z` equals the row-mean of `s` at every iteration `k`. -/
theorem rowMean_dcGradIter_z_eq_s {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    rowMean (dcGradIter f W α β X₀ k).z = rowMean (dcGradIter f W α β X₀ k).s := by
  induction k with
  | zero => simp
  | succ k ih => rw [rowMean_dcGradIter_succ_z hcol, ih, add_sub_cancel_left]

/-- Vector form of the Dynamic Average Consensus Invariant for `N ≠ 0`. -/
theorem rowMeanVec_dcGradIter_z_eq_s [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    rowMeanVec (dcGradIter f W α β X₀ k).z = rowMeanVec (dcGradIter f W α β X₀ k).s := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  rw [← rowVec_rowMean _ i₀, ← rowVec_rowMean _ i₀, rowMean_dcGradIter_z_eq_s hcol]

/-- Exact consensus-violation recurrence for `x` under a mixing matrix `W`. -/
theorem consensusViolation_dcGradIter_succ_x [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    consensusViolation (dcGradIter f W α β X₀ (k + 1)).x =
      (W - avgMatrix N) * consensusViolation st.x +
        (W - avgMatrix N) *
          (Matrix.diagonal (α k) * consensusViolation st.z +
            diagViolation (α k) * rowMean st.z) := by
  dsimp only
  set st := dcGradIter f W α β X₀ k
  have hdiag : Matrix.diagonal (α k) * st.z =
      Matrix.diagonal (α k) * consensusViolation st.z +
        diagMeanMatrix (α k) * rowMean st.z + diagViolation (α k) * rowMean st.z := by
    calc
      Matrix.diagonal (α k) * st.z
          = Matrix.diagonal (α k) * (consensusViolation st.z + rowMean st.z) := by
              rw [consensusViolation_add_rowMean]
      _ = Matrix.diagonal (α k) * consensusViolation st.z +
            (diagMeanMatrix (α k) + diagViolation (α k)) * rowMean st.z := by
              rw [Matrix.mul_add, diagViolation_def, add_sub_cancel]
      _ = _ := by rw [Matrix.add_mul, add_assoc]
  have hann : (W - avgMatrix N) * (diagMeanMatrix (α k) * rowMean st.z) = 0 := by
    rw [diagMeanMatrix_mul, Matrix.mul_smul, hW.sub_avgMatrix_mul_rowMean, smul_zero]
  rw [dcGradIter_succ_x, hW.consensusViolation_mul, ← sub_avgMatrix_mul_eq_consensusViolation hW,
    Matrix.mul_add, ← sub_avgMatrix_mul_eq_consensusViolation hW st.x, hdiag, Matrix.mul_add,
    Matrix.mul_add, hann, add_zero, Matrix.mul_add]

/-- Exact consensus-violation recurrence for `s`. -/
theorem consensusViolation_dcGradIter_succ_s (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    consensusViolation st'.s =
      -consensusViolation (gradMatrix f st'.x) +
        (Matrix.diagonal (β k) * st.s - rowMean (Matrix.diagonal (β k) * st.s)) := by
  dsimp only; rw [dcGradIter_succ_s, consensusViolation_add, consensusViolation_neg]
  conv_lhs => rhs; rw [consensusViolation_def]

/-- Exact consensus-violation recurrence for `z` under a mixing matrix `W`. -/
theorem consensusViolation_dcGradIter_succ_z [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    consensusViolation st'.z =
      (W - avgMatrix N) * consensusViolation st.z + (W - avgMatrix N) * (st'.s - st.s) := by
  dsimp only
  set st := dcGradIter f W α β X₀ k
  set st' := dcGradIter f W α β X₀ (k + 1)
  rw [dcGradIter_succ_z, hW.consensusViolation_mul, ← sub_avgMatrix_mul_eq_consensusViolation hW,
    add_sub_assoc, Matrix.mul_add, ← sub_avgMatrix_mul_eq_consensusViolation hW st.z]

end MeanAndViolation

/-! ### 5. Repaired Lemma 1: One-Step Frobenius-Norm Sequence Bounds -/

section SequenceBounds
variable {N n : ℕ}

private lemma frobenius_norm_mul_rowMean_le_of_bounds [NeZero N] {v : Fin N → ℝ} {C r : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ C) (hmean : 0 < diagMean v) (hr : C / diagMean v ≤ r)
    (B : Matrix (Fin N) (Fin n) ℝ) :
    C * ‖rowMean B‖ ≤ C * r * ‖consensusViolation B‖ + r * ‖rowMean (Matrix.diagonal v * B)‖ := by
  have hrev := frobenius_norm_rowMean_diagonal_mul_ge v B
  rw [abs_of_pos hmean] at hrev
  have hdv := frobenius_norm_diagViolation_mul_le hC hv (consensusViolation B)
  have h1 : diagMean v * ‖rowMean B‖ ≤
      ‖rowMean (Matrix.diagonal v * B)‖ + C * ‖consensusViolation B‖ := by linarith
  have h2 : C * ‖rowMean B‖ = (C / diagMean v) * (diagMean v * ‖rowMean B‖) := by
    field_simp [hmean.ne']
  have h3 := mul_le_mul hr h1 (mul_nonneg hmean.le (norm_nonneg _))
    (le_trans (div_nonneg hC hmean.le) hr)
  linarith

/-- **Repaired Lemma 1, Bound 1**: one-step Frobenius-norm bound on
`consensusViolation st_{k+1}.x`. -/
theorem consensusViolation_dcGradIter_succ_x_norm_le [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ)
    {α_max r_α : ℝ} (hα_max : 0 ≤ α_max) (hα : ∀ i, 0 ≤ α k i ∧ α k i ≤ α_max)
    (hα_mean : 0 < diagMean (α k)) (hrα : α_max / diagMean (α k) ≤ r_α) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let st := dcGradIter f W α β X₀ k
    ‖consensusViolation (dcGradIter f W α β X₀ (k + 1)).x‖ ≤
      lam * ‖consensusViolation st.x‖ +
        lam * α_max * (1 + r_α) * ‖consensusViolation st.z‖ +
        lam * r_α * ‖rowMean (Matrix.diagonal (α k) * st.z)‖ := by
  dsimp only
  set lam := Matrix.spectralNorm (W - avgMatrix N)
  set st := dcGradIter f W α β X₀ k
  have hlam : 0 ≤ lam := Matrix.spectralNorm_nonneg _
  have h1 : ‖consensusViolation (dcGradIter f W α β X₀ (k + 1)).x‖ ≤
      lam * ‖consensusViolation st.x‖ +
        lam * (‖Matrix.diagonal (α k) * consensusViolation st.z‖ +
          ‖diagViolation (α k) * rowMean st.z‖) := by
    rw [consensusViolation_dcGradIter_succ_x hW]
    refine (norm_add_le _ _).trans
      (add_le_add (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _) ?_)
    exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) hlam)
  have hdiag_z := frobenius_norm_diagonal_mul_le hα_max
    (fun i ↦ by rw [abs_of_nonneg (hα i).1]; exact (hα i).2) (consensusViolation st.z)
  have hdv_z := frobenius_norm_diagViolation_mul_le hα_max hα (rowMean st.z)
  have hrm := frobenius_norm_mul_rowMean_le_of_bounds hα_max hα hα_mean hrα st.z
  have hinner : ‖Matrix.diagonal (α k) * consensusViolation st.z‖ +
      ‖diagViolation (α k) * rowMean st.z‖ ≤
      α_max * (1 + r_α) * ‖consensusViolation st.z‖ +
        r_α * ‖rowMean (Matrix.diagonal (α k) * st.z)‖ := by linarith only [hdiag_z, hdv_z, hrm]
  have hscaled := mul_le_mul_of_nonneg_left hinner hlam
  linarith only [h1, hscaled]

/-- **Repaired Lemma 1, Bound 2**: one-step Frobenius-norm bound on `consensusViolation st_{k+1}.s`
when `diagMean (β k) > 0`. -/
theorem consensusViolation_dcGradIter_succ_s_norm_le [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ)
    {β_max r_β : ℝ} (hβ_max : 0 ≤ β_max) (hβ : ∀ i, 0 ≤ β k i ∧ β k i ≤ β_max)
    (hβ_mean : 0 < diagMean (β k)) (hrβ : β_max / diagMean (β k) ≤ r_β) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    ‖consensusViolation st'.s‖ ≤
      ‖consensusViolation (gradMatrix f st'.x)‖ +
        β_max * (1 + r_β) * ‖consensusViolation st.s‖ +
        (1 + r_β) * ‖rowMean (Matrix.diagonal (β k) * st.s)‖ := by
  dsimp only
  set st := dcGradIter f W α β X₀ k
  set st' := dcGradIter f W α β X₀ (k + 1)
  have h1 : ‖consensusViolation st'.s‖ ≤
      ‖consensusViolation (gradMatrix f st'.x)‖ +
        ‖Matrix.diagonal (β k) * st.s‖ + ‖rowMean (Matrix.diagonal (β k) * st.s)‖ := by
    rw [consensusViolation_dcGradIter_succ_s]
    have ha := norm_add_le (-consensusViolation (gradMatrix f st'.x))
      (Matrix.diagonal (β k) * st.s - rowMean (Matrix.diagonal (β k) * st.s))
    rw [norm_neg] at ha
    linarith only [ha, norm_sub_le (Matrix.diagonal (β k) * st.s)
      (rowMean (Matrix.diagonal (β k) * st.s))]
  have hsplit : ‖Matrix.diagonal (β k) * st.s‖ ≤
      ‖Matrix.diagonal (β k) * consensusViolation st.s‖ +
        ‖Matrix.diagonal (β k) * rowMean st.s‖ := by
    conv_lhs => rw [← consensusViolation_add_rowMean st.s, Matrix.mul_add]
    exact norm_add_le _ _
  have hdiag_cv := frobenius_norm_diagonal_mul_le hβ_max
    (fun i ↦ by rw [abs_of_nonneg (hβ i).1]; exact (hβ i).2) (consensusViolation st.s)
  have hdiag_rm := frobenius_norm_diagonal_mul_le hβ_max
    (fun i ↦ by rw [abs_of_nonneg (hβ i).1]; exact (hβ i).2) (rowMean st.s)
  have hrm := frobenius_norm_mul_rowMean_le_of_bounds hβ_max hβ hβ_mean hrβ st.s
  linarith only [h1, hsplit, hdiag_cv, hdiag_rm, hrm]

/-- Sharp version of Bound 2 for general bounded `β` (including `β k = 0`), without requiring
`0 < diagMean (β k)`. -/
theorem consensusViolation_dcGradIter_succ_s_norm_le_of_abs_le
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ)
    {β_max : ℝ} (hβ_max : 0 ≤ β_max) (hβ : ∀ i, |β k i| ≤ β_max) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    ‖consensusViolation st'.s‖ ≤
      ‖consensusViolation (gradMatrix f st'.x)‖ + β_max * ‖st.s‖ := by
  dsimp only
  set st := dcGradIter f W α β X₀ k
  set st' := dcGradIter f W α β X₀ (k + 1)
  rw [consensusViolation_dcGradIter_succ_s, ← consensusViolation_def]
  calc
    ‖-consensusViolation (gradMatrix f st'.x) + consensusViolation (Matrix.diagonal (β k) * st.s)‖
        ≤ ‖-consensusViolation (gradMatrix f st'.x)‖ +
            ‖consensusViolation (Matrix.diagonal (β k) * st.s)‖ := norm_add_le _ _
    _ ≤ ‖consensusViolation (gradMatrix f st'.x)‖ + ‖Matrix.diagonal (β k) * st.s‖ := by
        rw [norm_neg]; exact add_le_add le_rfl (frobenius_norm_consensusViolation_le _)
    _ ≤ ‖consensusViolation (gradMatrix f st'.x)‖ + β_max * ‖st.s‖ :=
        add_le_add le_rfl (frobenius_norm_diagonal_mul_le hβ_max hβ st.s)

/-- Sharp version of Bound 2 when `β k` is uniform across agents (`∀ i, β k i = b`), eliminating
any `‖rowMean‖` or `diagMean > 0` requirement and holding for all `b ∈ ℝ` (including `b = 0`). -/
theorem consensusViolation_dcGradIter_succ_s_norm_le_of_uniform
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) {b : ℝ}
    (hβ : ∀ i, β k i = b) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    ‖consensusViolation st'.s‖ ≤
      ‖consensusViolation (gradMatrix f st'.x)‖ + |b| * ‖consensusViolation st.s‖ := by
  dsimp only
  set st := dcGradIter f W α β X₀ k
  set st' := dcGradIter f W α β X₀ (k + 1)
  have hdiag : Matrix.diagonal (β k) * st.s = b • st.s := by
    ext i j; simp [Matrix.diagonal_mul, hβ i]
  rw [consensusViolation_dcGradIter_succ_s, hdiag, rowMean_smul, ← smul_sub,
    ← consensusViolation_def]
  calc
    ‖-consensusViolation (gradMatrix f st'.x) + b • consensusViolation st.s‖
        ≤ ‖-consensusViolation (gradMatrix f st'.x)‖ + ‖b • consensusViolation st.s‖ :=
          norm_add_le _ _
    _ = ‖consensusViolation (gradMatrix f st'.x)‖ + |b| * ‖consensusViolation st.s‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]

/-- General one-step `z`-contraction bound:
`‖consensusViolation st_{k+1}.z‖ ≤ lam * ‖consensusViolation st_k.z‖ + lam * ‖st_{k+1}.s - st_k.s‖`.
-/
theorem consensusViolation_dcGradIter_succ_z_norm_le [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    ‖consensusViolation st'.z‖ ≤ lam * ‖consensusViolation st.z‖ + lam * ‖st'.s - st.s‖ := by
  dsimp only; rw [consensusViolation_dcGradIter_succ_z hW]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _)
    (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _))

private lemma dcGradIter_succ_x_sub_norm_le {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    ‖st'.x - st.x‖ ≤
      ‖consensusViolation st'.x‖ + ‖consensusViolation st.x‖ +
        ‖rowMean (Matrix.diagonal (α k) * st.z)‖ := by
  dsimp only
  set st := dcGradIter f W α β X₀ k
  set st' := dcGradIter f W α β X₀ (k + 1)
  have hx_diff : st'.x - st.x =
      consensusViolation st'.x - consensusViolation st.x +
        rowMean (Matrix.diagonal (α k) * st.z) := by
    calc
      st'.x - st.x = (consensusViolation st'.x + rowMean st'.x) -
          (consensusViolation st.x + rowMean st.x) := by
            rw [consensusViolation_add_rowMean, consensusViolation_add_rowMean]
      _ = consensusViolation st'.x - consensusViolation st.x + (rowMean st'.x - rowMean st.x) := by
            abel
      _ = _ := by rw [rowMean_dcGradIter_succ_x hcol, add_sub_cancel_left]
  rw [hx_diff]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

private lemma frobenius_norm_gradMatrix_succ_sub_le [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ)
    {α_max r_α : ℝ} (hα_max : 0 ≤ α_max) (hα : ∀ i, 0 ≤ α k i ∧ α k i ≤ α_max)
    (hα_mean : 0 < diagMean (α k)) (hrα : α_max / diagMean (α k) ≤ r_α) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let st := dcGradIter f W α β X₀ k
    let st' := dcGradIter f W α β X₀ (k + 1)
    ‖gradMatrix f st'.x - gradMatrix f st.x‖ ≤
      lam * L * α_max * (1 + r_α) * ‖consensusViolation st.z‖ +
        L * (lam + 1) * ‖consensusViolation st.x‖ +
        L * (lam * r_α + 1) * ‖rowMean (Matrix.diagonal (α k) * st.z)‖ := by
  dsimp only
  set lam := Matrix.spectralNorm (W - avgMatrix N)
  set st := dcGradIter f W α β X₀ k
  set st' := dcGradIter f W α β X₀ (k + 1)
  have hx_norm := dcGradIter_succ_x_sub_norm_le hW.2.1 f α β X₀ k
  have hbd1 := consensusViolation_dcGradIter_succ_x_norm_le hW f α β X₀ k hα_max hα hα_mean hrα
  have hcomb : ‖st'.x - st.x‖ ≤
      lam * α_max * (1 + r_α) * ‖consensusViolation st.z‖ +
        (lam + 1) * ‖consensusViolation st.x‖ +
        (lam * r_α + 1) * ‖rowMean (Matrix.diagonal (α k) * st.z)‖ := by
    linarith only [hx_norm, hbd1]
  calc
    ‖gradMatrix f st'.x - gradMatrix f st.x‖ ≤ L * ‖st'.x - st.x‖ :=
      frobenius_norm_gradMatrix_sub_le hL hf st'.x st.x
    _ ≤ L * (lam * α_max * (1 + r_α) * ‖consensusViolation st.z‖ +
          (lam + 1) * ‖consensusViolation st.x‖ +
          (lam * r_α + 1) * ‖rowMean (Matrix.diagonal (α k) * st.z)‖) :=
        mul_le_mul_of_nonneg_left hcomb hL
    _ = _ := by ring

/-- **Repaired Lemma 1, Bound 3 (`k = 0` case)**: Frobenius-norm bound on
`consensusViolation st_1.z`, avoiding the `β^{(-1)} · s^{(-1)}` term present at `k ≥ 1`. -/
theorem consensusViolation_dcGradIter_succ_z_norm_le_zero [NeZero N]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsMixingMatrix W)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {α_max r_α : ℝ} (hα_max : 0 ≤ α_max) (hα : ∀ i, 0 ≤ α 0 i ∧ α 0 i ≤ α_max)
    (hα_mean : 0 < diagMean (α 0)) (hrα : α_max / diagMean (α 0) ≤ r_α) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let st₀ := dcGradIter f W α β X₀ 0
    let st₁ := dcGradIter f W α β X₀ 1
    ‖consensusViolation st₁.z‖ ≤
      (lam + lam ^ 2 * L * α_max * (1 + r_α)) * ‖consensusViolation st₀.z‖ +
        lam * L * (lam + 1) * ‖consensusViolation st₀.x‖ +
        lam * L * (lam * r_α + 1) * ‖rowMean (Matrix.diagonal (α 0) * st₀.z)‖ +
        lam * ‖Matrix.diagonal (β 0) * st₀.s‖ := by
  dsimp only
  set lam := Matrix.spectralNorm (W - avgMatrix N)
  set st₀ := dcGradIter f W α β X₀ 0
  set st₁ := dcGradIter f W α β X₀ 1
  have hlam : 0 ≤ lam := Matrix.spectralNorm_nonneg _
  have hs_diff : st₁.s - st₀.s =
      -(gradMatrix f st₁.x - gradMatrix f st₀.x) + Matrix.diagonal (β 0) * st₀.s := by
    change (dcGradIter f W α β X₀ (0 + 1)).s - st₀.s = _
    rw [dcGradIter_succ_s]
    change -gradMatrix f st₁.x + Matrix.diagonal (β 0) * st₀.s - st₀.s = _
    rw [show st₀.s = -gradMatrix f st₀.x from rfl]; abel
  have hs_norm : ‖st₁.s - st₀.s‖ ≤
      ‖gradMatrix f st₁.x - gradMatrix f st₀.x‖ + ‖Matrix.diagonal (β 0) * st₀.s‖ := by
    rw [hs_diff]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have hg := frobenius_norm_gradMatrix_succ_sub_le hW hL hf α β X₀ 0 hα_max hα hα_mean hrα
  have hz := consensusViolation_dcGradIter_succ_z_norm_le hW f α β X₀ 0
  have hscaled := mul_le_mul_of_nonneg_left (hs_norm.trans (add_le_add hg le_rfl)) hlam
  linarith only [hz, hscaled]

/-- **Repaired Lemma 1, Bound 3 (`k + 1` case, i.e., `k ≥ 1`)**: one-step Frobenius-norm bound on
`consensusViolation st_{k+2}.z`. -/
theorem consensusViolation_dcGradIter_succ_z_norm_le_succ [NeZero N]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsMixingMatrix W)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ)
    {α_max r_α : ℝ} (hα_max : 0 ≤ α_max) (hα : ∀ i, 0 ≤ α (k + 1) i ∧ α (k + 1) i ≤ α_max)
    (hα_mean : 0 < diagMean (α (k + 1))) (hrα : α_max / diagMean (α (k + 1)) ≤ r_α) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let st₀ := dcGradIter f W α β X₀ k
    let st₁ := dcGradIter f W α β X₀ (k + 1)
    let st₂ := dcGradIter f W α β X₀ (k + 2)
    ‖consensusViolation st₂.z‖ ≤
      (lam + lam ^ 2 * L * α_max * (1 + r_α)) * ‖consensusViolation st₁.z‖ +
        lam * L * (lam + 1) * ‖consensusViolation st₁.x‖ +
        lam * L * (lam * r_α + 1) * ‖rowMean (Matrix.diagonal (α (k + 1)) * st₁.z)‖ +
        lam * (‖Matrix.diagonal (β (k + 1)) * st₁.s‖ + ‖Matrix.diagonal (β k) * st₀.s‖) := by
  dsimp only
  set lam := Matrix.spectralNorm (W - avgMatrix N)
  set st₀ := dcGradIter f W α β X₀ k
  set st₁ := dcGradIter f W α β X₀ (k + 1)
  set st₂ := dcGradIter f W α β X₀ (k + 2)
  have hlam : 0 ≤ lam := Matrix.spectralNorm_nonneg _
  have hs_diff : st₂.s - st₁.s =
      -(gradMatrix f st₂.x - gradMatrix f st₁.x) +
        Matrix.diagonal (β (k + 1)) * st₁.s - Matrix.diagonal (β k) * st₀.s := by
    change (dcGradIter f W α β X₀ (k + 1 + 1)).s - (dcGradIter f W α β X₀ (k + 1)).s = _
    rw [dcGradIter_succ_s, dcGradIter_succ_s]; abel
  have hs_norm : ‖st₂.s - st₁.s‖ ≤
      ‖gradMatrix f st₂.x - gradMatrix f st₁.x‖ +
        (‖Matrix.diagonal (β (k + 1)) * st₁.s‖ + ‖Matrix.diagonal (β k) * st₀.s‖) := by
    rw [hs_diff]
    have h1 := norm_sub_le
      (-(gradMatrix f st₂.x - gradMatrix f st₁.x) + Matrix.diagonal (β (k + 1)) * st₁.s)
      (Matrix.diagonal (β k) * st₀.s)
    have h2 := norm_add_le (-(gradMatrix f st₂.x - gradMatrix f st₁.x))
      (Matrix.diagonal (β (k + 1)) * st₁.s)
    rw [norm_neg] at h2; linarith only [h1, h2]
  have hg := frobenius_norm_gradMatrix_succ_sub_le hW hL hf α β X₀ (k + 1) hα_max hα hα_mean hrα
  have hz := consensusViolation_dcGradIter_succ_z_norm_le hW f α β X₀ (k + 1)
  have hscaled := mul_le_mul_of_nonneg_left (hs_norm.trans (add_le_add hg le_rfl)) hlam
  linarith only [hz, hscaled]

/-- Initial difference bound `‖st₁.s - st₀.s‖` for uniform `β 0 i = b ≥ 0`. -/
theorem dcGradIter_one_s_sub_zero_norm_le_of_uniform {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hβ₀ : ∀ i, β 0 i = b) :
    let st₀ := dcGradIter f W α β X₀ 0
    let st₁ := dcGradIter f W α β X₀ 1
    ‖st₁.s - st₀.s‖ ≤
      b * ‖st₀.s‖ +
        L * (‖consensusViolation st₁.x‖ + ‖consensusViolation st₀.x‖ +
          ‖rowMean (Matrix.diagonal (α 0) * st₀.z)‖) := by
  dsimp only
  set st₀ := dcGradIter f W α β X₀ 0
  set st₁ := dcGradIter f W α β X₀ 1
  have hdiag : Matrix.diagonal (β 0) * st₀.s = b • st₀.s := by
    ext i j; simp [Matrix.diagonal_mul, hβ₀ i]
  have hs_diff : st₁.s - st₀.s = -(gradMatrix f st₁.x - gradMatrix f st₀.x) + b • st₀.s := by
    change (dcGradIter f W α β X₀ (0 + 1)).s - st₀.s = _
    rw [dcGradIter_succ_s]
    change -gradMatrix f st₁.x + Matrix.diagonal (β 0) * st₀.s - st₀.s = _
    rw [hdiag, show st₀.s = -gradMatrix f st₀.x from rfl]; abel
  have hx_norm := dcGradIter_succ_x_sub_norm_le hcol f α β X₀ 0
  calc
    ‖st₁.s - st₀.s‖ ≤ ‖-(gradMatrix f st₁.x - gradMatrix f st₀.x)‖ + ‖b • st₀.s‖ := by
      rw [hs_diff]; exact norm_add_le _ _
    _ = ‖gradMatrix f st₁.x - gradMatrix f st₀.x‖ + b * ‖st₀.s‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hb]
    _ ≤ L * ‖st₁.x - st₀.x‖ + b * ‖st₀.s‖ :=
      add_le_add (frobenius_norm_gradMatrix_sub_le hL hf st₁.x st₀.x) le_rfl
    _ ≤ _ := by have hmul := mul_le_mul_of_nonneg_left hx_norm hL; linarith only [hmul]

/-- One-step contraction bound for the `s`-difference `‖st_{k+2}.s - st_{k+1}.s‖` under uniform
momentum `b ≥ 0`. -/
theorem dcGradIter_succ_s_sub_norm_le_of_uniform {W : Matrix (Fin N) (Fin N) ℝ}
    (hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hβ₁ : ∀ i, β (k + 1) i = b) (hβ₀ : ∀ i, β k i = b) :
    let st₀ := dcGradIter f W α β X₀ k
    let st₁ := dcGradIter f W α β X₀ (k + 1)
    let st₂ := dcGradIter f W α β X₀ (k + 2)
    ‖st₂.s - st₁.s‖ ≤
      b * ‖st₁.s - st₀.s‖ +
        L * (‖consensusViolation st₂.x‖ + ‖consensusViolation st₁.x‖ +
          ‖rowMean (Matrix.diagonal (α (k + 1)) * st₁.z)‖) := by
  dsimp only
  set st₀ := dcGradIter f W α β X₀ k
  set st₁ := dcGradIter f W α β X₀ (k + 1)
  set st₂ := dcGradIter f W α β X₀ (k + 2)
  have hdiag₁ : Matrix.diagonal (β (k + 1)) * st₁.s = b • st₁.s := by
    ext i j; simp [Matrix.diagonal_mul, hβ₁ i]
  have hdiag₀ : Matrix.diagonal (β k) * st₀.s = b • st₀.s := by
    ext i j; simp [Matrix.diagonal_mul, hβ₀ i]
  have hs_diff : st₂.s - st₁.s =
      -(gradMatrix f st₂.x - gradMatrix f st₁.x) + b • (st₁.s - st₀.s) := by
    have h2 : st₂.s = -gradMatrix f st₂.x + b • st₁.s := by
      change (dcGradIter f W α β X₀ (k + 1 + 1)).s = _; rw [dcGradIter_succ_s, hdiag₁]
    have h1 : st₁.s = -gradMatrix f st₁.x + b • st₀.s := by
      change (dcGradIter f W α β X₀ (k + 1)).s = _; rw [dcGradIter_succ_s, hdiag₀]
    rw [h2, h1, smul_sub]; abel
  have hx_norm := dcGradIter_succ_x_sub_norm_le hcol f α β X₀ (k + 1)
  calc
    ‖st₂.s - st₁.s‖ ≤ ‖-(gradMatrix f st₂.x - gradMatrix f st₁.x)‖ + ‖b • (st₁.s - st₀.s)‖ := by
      rw [hs_diff]; exact norm_add_le _ _
    _ = ‖gradMatrix f st₂.x - gradMatrix f st₁.x‖ + b * ‖st₁.s - st₀.s‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hb]
    _ ≤ L * ‖st₂.x - st₁.x‖ + b * ‖st₁.s - st₀.s‖ :=
      add_le_add (frobenius_norm_gradMatrix_sub_le hL hf st₂.x st₁.x) le_rfl
    _ ≤ _ := by have hmul := mul_le_mul_of_nonneg_left hx_norm hL; linarith only [hmul]

end SequenceBounds

end Papers.arxiv_2309_12235
