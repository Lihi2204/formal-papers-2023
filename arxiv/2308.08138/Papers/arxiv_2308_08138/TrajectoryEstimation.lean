module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.Concentration.SubgaussianMatrixNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2308_08138.Definitions

import PaperLib.Probability.Concentration.Quadratic.HansonWrightBound
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Probability.Independence.Integration

/-!
# Exploration Block-Toeplitz Operator and High-Probability Clean Trajectory Estimation

This module formalizes the Stage 1 exploration model, matrix inverse perturbation identity, and
high-probability clean trajectory estimation error bound of Section 3.1, Section 4.2, and
Appendix A–C of Liu and Chen (`arXiv:2308.08138v1`):

1. **Exploration block-Toeplitz Markov operator (`paper.tex:355-366`)**:
   `blockToeplitzMarkov`, operator norm bounds `blockToeplitzMarkov_opNorm_le_one_sub` and
   `blockToeplitzMarkov_opNorm_le` (via `l2_opNorm_transpose`), stacked accumulated
   disturbances `stackedTrajAccW`, flattened trajectory vectors `stackTraj`, and the
   exploration decomposition `stackedTrajStates_eq_mul_add`.
2. **Miller matrix inverse perturbation (`proof.tex:16-21`, Lemma A.3)**:
   `miller_matrix_inv_sub` deriving $(A + \delta A)^{-1} - A^{-1} = -A^{-1}\delta A A^{-1}
   (I + \delta A A^{-1})^{-1}$ from Woodbury and Searle push-through identities.
3. **High-probability clean trajectory estimation (`paper.tex:457-461`, Lemma 4)**:
   `estErrorBound` and `clean_trajectory_estimation_high_prob` bounding
   $\|\hat{x}^d - x^d\|_2$ with probability at least $1 - 4\exp(-\delta^2)$ via sub-Gaussian
   and Hanson–Wright quadratic-form spectral norm concentration.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator InnerProductSpace ProbabilityTheory

/-! ### 1. Exploration Block-Toeplitz Operator & Algebraic Decomposition -/

section ExplorationBlockToeplitz

/-- Lower-triangular block-Toeplitz Markov operator
$\Phi \in \mathbb{R}^{(N \cdot n) \times (N \cdot m)}$ with $(t, s)$-block $A^{t - s} B$ for
$s \le t$ and $0$ for $t < s$. -/
def blockToeplitzMarkov {n m : ℕ} (lti : LTIMatrices n m) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦ if q.1.1 ≤ p.1.1 then (lti.A ^ (p.1.1 - q.1.1) * lti.B) p.2 q.2 else 0

/-- Definitional entry formula for `blockToeplitzMarkov`. -/
theorem blockToeplitzMarkov_def {n m : ℕ} (lti : LTIMatrices n m) (N : ℕ) :
    blockToeplitzMarkov lti N =
      Matrix.of fun p q ↦ if q.1.1 ≤ p.1.1 then (lti.A ^ (p.1.1 - q.1.1) * lti.B) p.2 q.2 else 0 :=
  rfl

@[simp, grind =]
lemma blockToeplitzMarkov_apply {n m : ℕ} (lti : LTIMatrices n m) (N : ℕ)
    (t : Fin N) (r : Fin n) (s : Fin N) (c : Fin m) :
    blockToeplitzMarkov lti N (t, r) (s, c) =
      if s.1 ≤ t.1 then (lti.A ^ (t.1 - s.1) * lti.B) r c else 0 := rfl

/-- Stacked exploration accumulated disturbance matrix
$\mathbf{W} \in \mathbb{R}^{(N \cdot n) \times I_0}$ whose $k$-th column stacks
$\mathbf{w}_0^{(k)}, \dots, \mathbf{w}_{N-1}^{(k)}$. -/
def stackedTrajAccW {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N I₀ : ℕ)
    (wRollouts : Fin I₀ → ℕ → Fin n → ℝ) :
    Matrix (Fin N × Fin n) (Fin I₀) ℝ :=
  Matrix.of fun p k ↦ accDisturbance A (wRollouts k) p.1.1 p.2

@[simp, grind =]
lemma stackedTrajAccW_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N I₀ : ℕ)
    (wRollouts : Fin I₀ → ℕ → Fin n → ℝ) (p : Fin N × Fin n) (k : Fin I₀) :
    stackedTrajAccW A N I₀ wRollouts p k = accDisturbance A (wRollouts k) p.1.1 p.2 := rfl

/-- Flattens the first $N$ vectors of a sequence $z : \mathbb{N} \to \mathbb{R}^d$ into a single
stacked vector in $\mathbb{R}^{N \cdot d}$. -/
def stackTraj {d : ℕ} (N : ℕ) (z : ℕ → Fin d → ℝ) : Fin (N * d) → ℝ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    z p.1.1 p.2

@[simp]
lemma stackTraj_apply {d : ℕ} (N : ℕ) (z : ℕ → Fin d → ℝ) (idx : Fin (N * d)) :
    stackTraj N z idx = z (finProdFinEquiv.symm idx).1.1 (finProdFinEquiv.symm idx).2 := rfl

/-- Bound on the Euclidean $\ell^2$ operator norm from a quadratic image bound. -/
lemma l2_opNorm_le_of_sq_mulVec_le {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ c,
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := r) (n := c) M) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2) :
    ‖M‖ ≤ C := by
  let T : EuclideanSpace ℝ c →L[ℝ] EuclideanSpace ℝ r :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := r) (n := c)).trans LinearMap.toContinuousLinearMap M
  have hT : ‖T‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  rw [← hT]
  refine T.opNorm_le_bound hC fun v ↦ ?_
  have hv : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := h v
  nlinarith [norm_nonneg (T v), mul_nonneg hC (norm_nonneg v)]

/-- Transpose preserves the Euclidean $\ell^2$ operator norm of a real matrix. -/
lemma l2_opNorm_transpose {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c] (M : Matrix r c ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Underlying coordinate action of `Matrix.toEuclideanLin`. -/
lemma toEuclideanLin_ofLp_eq_mulVec {r c : Type*} [Finite r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (v : EuclideanSpace ℝ c) :
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := r) (n := c) M) v).ofLp = M *ᵥ v.ofLp := by
  classical
  let _ := Fintype.ofFinite r
  ext i
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mem_univ]

/-- General index-type $\ell^2$ operator norm multiplication inequality. -/
lemma euclideanVecNorm_mulVec_general_le {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (M : Matrix r c ℝ) (x : c → ℝ) :
    ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ r)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ c)‖ := by
  have heq : (WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ r) =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := r) (n := c) M) (WithLp.toLp 2 x) := by
    ext i
    exact (congr_fun (toEuclideanLin_ofLp_eq_mulVec M (WithLp.toLp 2 x)) i).symm
  rw [heq]
  exact Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)

private def blockToeplitzSubdiag {n m : ℕ} (lti : LTIMatrices n m) (N d : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 + d then (lti.A ^ d * lti.B) p.2 q.2 else 0

private lemma blockToeplitzMarkov_eq_sum_subdiag {n m : ℕ} (lti : LTIMatrices n m) (N : ℕ) :
    blockToeplitzMarkov lti N = ∑ d ∈ Finset.range N, blockToeplitzSubdiag lti N d := by
  ext ⟨t, r⟩ ⟨s, c⟩
  simp only [blockToeplitzMarkov_apply, Matrix.sum_apply, blockToeplitzSubdiag, Matrix.of_apply]
  split_ifs with hst
  · have hd : t.1 - s.1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (t.1 - s.1)]
    · simp [Nat.add_sub_of_le hst]
    · intro d _ hne; simp [show t.1 ≠ s.1 + d by omega]
    · intro hnot; exact False.elim (hnot hd)
  · symm
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [show t.1 ≠ s.1 + d by omega]

private lemma blockToeplitzSubdiag_opNorm_le {n m : ℕ} (lti : LTIMatrices n m) (N d : ℕ) :
    ‖blockToeplitzSubdiag lti N d‖ ≤ ‖lti.A ^ d * lti.B‖ := by
  let Φd := blockToeplitzSubdiag lti N d
  refine l2_opNorm_le_of_sq_mulVec_le Φd (norm_nonneg _) fun y ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrow : ∀ t : Fin N, ∑ r : Fin n, ‖((toEuclideanLin Φd) y).ofLp (t, r)‖ ^ 2 ≤
      if d ≤ t.1 then ‖lti.A ^ d * lti.B‖ ^ 2 *
        euclideanVecNorm (fun c ↦ y.ofLp (⟨t.1 - d, by omega⟩, c)) ^ 2 else 0 := by
    intro t
    split_ifs with hd
    · let s₀ : Fin N := ⟨t.1 - d, by omega⟩
      have hvec : (fun r ↦ ((toEuclideanLin Φd) y).ofLp (t, r)) =
          (lti.A ^ d * lti.B) *ᵥ (fun c ↦ y.ofLp (s₀, c)) := by
        ext r
        rw [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Finset.sum_eq_single s₀]
        · simp [Φd, blockToeplitzSubdiag, s₀, Nat.sub_add_cancel hd, Matrix.mulVec, dotProduct]
        · intro s _ hs
          have hne : t.1 ≠ s.1 + d := by intro h; apply hs; exact Fin.ext (by dsimp [s₀]; omega)
          simp [Φd, blockToeplitzSubdiag, hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ s₀))
      have hnorm : ∑ r : Fin n, ‖((toEuclideanLin Φd) y).ofLp (t, r)‖ ^ 2 =
          euclideanVecNorm (fun r ↦ ((toEuclideanLin Φd) y).ofLp (t, r)) ^ 2 := by
        rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
      rw [hnorm, hvec]
      have hmul := euclideanVecNorm_mulVec_le (lti.A ^ d * lti.B) (fun c ↦ y.ofLp (s₀, c))
      calc euclideanVecNorm ((lti.A ^ d * lti.B) *ᵥ fun c ↦ y.ofLp (s₀, c)) ^ 2
          ≤ (‖lti.A ^ d * lti.B‖ * euclideanVecNorm (fun c ↦ y.ofLp (s₀, c))) ^ 2 :=
            pow_le_pow_left₀ (euclideanVecNorm_nonneg _) hmul 2
        _ = ‖lti.A ^ d * lti.B‖ ^ 2 * euclideanVecNorm (fun c ↦ y.ofLp (s₀, c)) ^ 2 := by ring
    · have hzero : ∀ r : Fin n, ((toEuclideanLin Φd) y).ofLp (t, r) = 0 := by
        intro r
        rw [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [Φd, blockToeplitzSubdiag, show t.1 ≠ q.1.1 + d by omega]
      simp [hzero]
  have hySq : ‖y‖ ^ 2 = ∑ s : Fin N, euclideanVecNorm (fun c ↦ y.ofLp (s, c)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
  calc ∑ t : Fin N, ∑ r : Fin n, ‖((toEuclideanLin Φd) y).ofLp (t, r)‖ ^ 2
      ≤ ∑ t : Fin N, (if d ≤ t.1 then ‖lti.A ^ d * lti.B‖ ^ 2 *
          euclideanVecNorm (fun c ↦ y.ofLp (⟨t.1 - d, by omega⟩, c)) ^ 2 else 0) :=
        Finset.sum_le_sum fun t _ ↦ hrow t
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ d ≤ t.1),
          ‖lti.A ^ d * lti.B‖ ^ 2 *
            euclideanVecNorm (fun c ↦ y.ofLp (⟨t.1 - d, by omega⟩, c)) ^ 2 := by
        rw [← Finset.sum_filter]
    _ ≤ ∑ s : Fin N, ‖lti.A ^ d * lti.B‖ ^ 2 *
          euclideanVecNorm (fun c ↦ y.ofLp (s, c)) ^ 2 := by
        refine Finset.sum_le_sum_of_injOn
          (fun t : Fin N ↦ (⟨t.1 - d, by omega⟩ : Fin N))
          (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ le_rfl)
          (fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        have hval : t₁.1 - d = t₂.1 - d := congr_arg Fin.val heq
        ext; omega
    _ = ‖lti.A ^ d * lti.B‖ ^ 2 * ∑ s : Fin N, euclideanVecNorm (fun c ↦ y.ofLp (s, c)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (‖lti.A ^ d * lti.B‖ * ‖y‖) ^ 2 := by rw [← hySq]; ring

/-- Tight operator norm bound $\|\Phi\| \le \frac{\|B\|}{1 - \rho}$ for $(1, \rho)$-exponentially
stable $A$. -/
theorem blockToeplitzMarkov_opNorm_le_one_sub {n m : ℕ} (lti : LTIMatrices n m) (N : ℕ)
    {ρ : ℝ} (hA : ExpStable lti.A 1 ρ) :
    ‖blockToeplitzMarkov lti N‖ ≤ ‖lti.B‖ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hgeom : ∑ d ∈ Finset.range N, ρ ^ d ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq (ne_of_lt hA.rho_lt_one), ← neg_div_neg_eq, neg_sub, neg_sub]
    have hpow : 0 ≤ ρ ^ N := pow_nonneg hA.rho_pos.le N
    exact div_le_div_of_nonneg_right (by linarith) h1ρ.le
  calc ‖blockToeplitzMarkov lti N‖
      = ‖∑ d ∈ Finset.range N, blockToeplitzSubdiag lti N d‖ := by
        rw [blockToeplitzMarkov_eq_sum_subdiag]
    _ ≤ ∑ d ∈ Finset.range N, ‖blockToeplitzSubdiag lti N d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.range N, ‖lti.A ^ d * lti.B‖ :=
        Finset.sum_le_sum fun d _ ↦ blockToeplitzSubdiag_opNorm_le lti N d
    _ ≤ ∑ d ∈ Finset.range N, ρ ^ d * ‖lti.B‖ := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        calc ‖lti.A ^ d * lti.B‖ ≤ ‖lti.A ^ d‖ * ‖lti.B‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ρ ^ d * ‖lti.B‖ := mul_le_mul_of_nonneg_right (hA.norm_pow_le_one d) (norm_nonneg _)
    _ = (∑ d ∈ Finset.range N, ρ ^ d) * ‖lti.B‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / (1 - ρ)) * ‖lti.B‖ := mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
    _ = ‖lti.B‖ / (1 - ρ) := by ring

/-- Exploration operator norm bound $\|\Phi\| \le \frac{N \|B\|}{1 - \rho}$ (`proof.tex:214`). -/
theorem blockToeplitzMarkov_opNorm_le {n m : ℕ} (lti : LTIMatrices n m) (N : ℕ)
    {ρ : ℝ} (hA : ExpStable lti.A 1 ρ) :
    ‖blockToeplitzMarkov lti N‖ ≤ (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by
  cases N with
  | zero =>
    have hempty : IsEmpty (Fin 0 × Fin n) := inferInstance
    have hzero : blockToeplitzMarkov lti 0 = 0 := Subsingleton.elim _ _
    simp [hzero]
  | succ N =>
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
    have hnonneg : 0 ≤ ‖lti.B‖ / (1 - ρ) := div_nonneg (norm_nonneg _) h1ρ.le
    have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    calc ‖blockToeplitzMarkov lti (N + 1)‖
        ≤ ‖lti.B‖ / (1 - ρ) := blockToeplitzMarkov_opNorm_le_one_sub lti (N + 1) hA
      _ = 1 * (‖lti.B‖ / (1 - ρ)) := (one_mul _).symm
      _ ≤ ((N + 1 : ℕ) : ℝ) * (‖lti.B‖ / (1 - ρ)) := mul_le_mul_of_nonneg_right h1N hnonneg
      _ = ((N + 1 : ℕ) : ℝ) * ‖lti.B‖ / (1 - ρ) := by ring

private lemma sum_fin_ite_le_eq_range {N : ℕ} (t : ℕ) (ht : t < N) (g : ℕ → ℝ) :
    (∑ x : Fin N, if x.1 ≤ t then g x.1 else 0) = ∑ s ∈ Finset.range (t + 1), g s := by
  rw [← Finset.sum_subset (f := fun x : Fin N ↦ if x.1 ≤ t then g x.1 else 0)
    (Finset.filter_subset (fun x : Fin N ↦ x.1 ≤ t) Finset.univ)]
  · symm
    refine Finset.sum_bij
      (fun (s : ℕ) hs ↦ (⟨s, by have := Finset.mem_range.mp hs; omega⟩ : Fin N))
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hs; omega⟩)
      (fun _ _ _ _ h ↦ congr_arg Fin.val h)
      (fun (x : Fin N) hx ↦ ⟨x.1,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2), Fin.ext rfl⟩)
      (fun s hs ↦ by
        have hsle : s ≤ t := by have := Finset.mem_range.mp hs; omega
        simp [hsle])
  · intro x _ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx]

private lemma sum_fintype_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

/-- Algebraic decomposition $X = \Phi U + \mathbf{W}$ of stacked exploration state rollouts
(`paper.tex:357-366`, Eq. `\eqref{eq: X=}`). -/
theorem stackedTrajStates_eq_mul_add {n m : ℕ} (lti : LTIMatrices n m) (N I₀ : ℕ)
    {xRollouts : Fin I₀ → ℕ → Fin n → ℝ}
    {uRollouts : Fin I₀ → ℕ → Fin m → ℝ}
    {wRollouts : Fin I₀ → ℕ → Fin n → ℝ}
    (hx0 : ∀ k : Fin I₀, xRollouts k 0 = 0)
    (htraj : ∀ k : Fin I₀, ∀ t : ℕ,
      xRollouts k (t + 1) = lti.A *ᵥ xRollouts k t + lti.B *ᵥ uRollouts k t + wRollouts k t) :
    stackedTrajStates N I₀ xRollouts =
      blockToeplitzMarkov lti N * stackedTrajInputs N I₀ uRollouts +
        stackedTrajAccW lti.A N I₀ wRollouts := by
  have hnoisy : ∀ k : Fin I₀, ∀ t : ℕ,
      xRollouts k t = noisyTrajectory lti 0 (uRollouts k) (wRollouts k) t := by
    intro k t
    induction t with
    | zero => exact hx0 k
    | succ t ih => rw [htraj k t, ih, noisyTrajectory_succ]
  ext ⟨t, r⟩ k
  simp only [stackedTrajStates_apply, stackedTrajInputs_apply, stackedTrajAccW_apply,
    Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockToeplitzMarkov_apply]
  rw [hnoisy k (t.1 + 1), noisyState_eq_cleanState_add_accDisturbance,
    controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add, Pi.add_apply]
  congr 1
  simp only [Finset.sum_apply, mulVec, dotProduct, ite_mul, zero_mul, Nat.add_sub_cancel,
    ← Matrix.mul_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [sum_fintype_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
  exact (sum_fin_ite_le_eq_range t.1 t.2
    (fun s ↦ (lti.A ^ (t.1 - s) * lti.B) r y * uRollouts k s y)).symm

end ExplorationBlockToeplitz

/-! ### 2. Miller Matrix Inverse Perturbation Identity (`proof.tex:16-21`) -/

section MatrixInversePerturbation

/-- Lemma A.3 (`proof.tex:16-21`, `\label{lemma: inv A+dA}`): for invertible matrices $A$ and
$A + \delta A$ over a commutative ring, $(A + \delta A)^{-1} - A^{-1} =
-A^{-1} \delta A A^{-1} (I + \delta A A^{-1})^{-1}$. -/
theorem miller_matrix_inv_sub {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A δA : Matrix ι ι R} (hA : IsUnit A) (hAdd : IsUnit (A + δA)) :
    (A + δA)⁻¹ - A⁻¹ = -(A⁻¹ * δA * A⁻¹ * (1 + δA * A⁻¹)⁻¹) := by
  have hAdd' : IsUnit (A + δA * 1) := by simpa only [Matrix.mul_one] using hAdd
  have hWood := Matrix.woodbury_inv_add_mul_of_isUnit hA hAdd'
  have hUnit1 : IsUnit ((1 : Matrix ι ι R) + A⁻¹ * δA) := by
    have h := (Matrix.isUnit_add_mul_iff δA (1 : Matrix ι ι R) hA).mp hAdd'
    simpa only [Matrix.one_mul] using h
  have hPush := Matrix.one_add_mul_inv_mul_eq (A₂ := A⁻¹) (A₄ := δA) hUnit1
  have hInv : (A + δA)⁻¹ = A⁻¹ - A⁻¹ * δA * A⁻¹ * (1 + δA * A⁻¹)⁻¹ := by
    calc (A + δA)⁻¹ = (A + δA * 1)⁻¹ := by simp only [Matrix.mul_one]
      _ = A⁻¹ - A⁻¹ * δA * ((1 : Matrix ι ι R) + 1 * A⁻¹ * δA)⁻¹ * 1 * A⁻¹ := hWood
      _ = A⁻¹ - A⁻¹ * δA * (((1 : Matrix ι ι R) + A⁻¹ * δA)⁻¹ * A⁻¹) := by
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = A⁻¹ - A⁻¹ * δA * (A⁻¹ * (1 + δA * A⁻¹)⁻¹) := by rw [hPush]
      _ = A⁻¹ - A⁻¹ * δA * A⁻¹ * (1 + δA * A⁻¹)⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hInv, sub_sub_cancel_left]

end MatrixInversePerturbation

/-! ### 3. High-Probability Clean Trajectory Estimation (`paper.tex:457-461`) -/

section CleanTrajectoryConcentration

/-- High-probability clean trajectory estimation error bound
$\frac{C_1 \varepsilon \sqrt{N} (\sqrt{m N} + \sqrt{n N} + \delta) +
C_2 \|B\| N (\sqrt{m N} + \delta)}{(1 - \rho)\sqrt{I_0}}$ (`paper.tex:459-460`). -/
noncomputable def estErrorBound (C₁ C₂ ρ ε normB : ℝ) (m n N I₀ : ℕ) (δ : ℝ) : ℝ :=
  (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + δ) +
    C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + δ)) /
    ((1 - ρ) * Real.sqrt I₀)

/-- Definitional unfolding of `estErrorBound`. -/
theorem estErrorBound_def (C₁ C₂ ρ ε normB : ℝ) (m n N I₀ : ℕ) (δ : ℝ) :
    estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ =
      (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + δ) +
        C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + δ)) /
        ((1 - ρ) * Real.sqrt I₀) :=
  rfl

private lemma inner_toEuclideanLin_eq_sum {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (x : EuclideanSpace ℝ r) (y : EuclideanSpace ℝ c) :
    inner ℝ x (M.toEuclideanLin y) = ∑ i : r, ∑ j : c, x.ofLp i * M i j * y.ofLp j := by
  classical
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_ofLp_eq_mulVec, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_ofLp_sq_eq_one {d : Type*} [Fintype d] {x : EuclideanSpace ℝ d} (hx : ‖x‖ = 1) :
    ∑ i : d, (x.ofLp i) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma abs_sum_mul_le_norm_mul_sqrt {d : Type*} [Fintype d]
    (x : EuclideanSpace ℝ d) (v : d → ℝ) :
    |∑ i : d, x.ofLp i * v i| ≤ ‖x‖ * Real.sqrt (∑ i : d, (v i) ^ 2) := by
  have hCS := abs_real_inner_le_norm x (WithLp.toLp 2 v)
  have hInner : inner ℝ x (WithLp.toLp 2 v) = ∑ i : d, x.ofLp i * v i := by
    simp [PiLp.inner_apply, mul_comm]
  have hNorm : ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : d, (v i) ^ 2) := by
    have hSq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)
    simp only [Real.norm_eq_abs, sq_abs] at hSq
    have hSqrtSq : (Real.sqrt (∑ i : d, (v i) ^ 2)) ^ 2 = ∑ i : d, (v i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 v), Real.sqrt_nonneg (∑ i : d, (v i) ^ 2)]
  rwa [hInner, hNorm] at hCS

private lemma rademacher_abs_eq_one {x : ℝ} (hx : x ∈ ({-1, 1} : Set ℝ)) : |x| = 1 := by
  rcases hx with h1 | h2; · simp [h1]
  · simp only [Set.mem_singleton_iff] at h2; simp [h2]

private lemma rademacher_sq_eq_one {x : ℝ} (hx : x ∈ ({-1, 1} : Set ℝ)) : x ^ 2 = 1 := by
  rw [← sq_abs, rademacher_abs_eq_one hx, one_pow]

private lemma hasSubgaussianMGF_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hMeas : Measurable ξ) (hVal : ∀ ω, ξ ω ∈ ({-1, 1} : Set ℝ))
    (hMean : ∫ ω, ξ ω ∂P = 0) : HasSubgaussianMGF ξ 1 P := by
  have hMem : ∀ᵐ ω ∂P, ξ ω ∈ Set.Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω ↦
      Set.mem_Icc.mpr (abs_le.mp (rademacher_abs_eq_one (hVal ω)).le)
  have hSub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hMeas.aemeasurable hMem hMean
  have hProxy : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    apply NNReal.eq; push_cast; rw [show ‖(1 : ℝ) - -1‖ = 2 by norm_num]; norm_num
  rwa [hProxy] at hSub

private lemma hasSubgaussianMGF_bilinear_accW_mul_transpose
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m N I₀ : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ ε : ℝ}
    (hA : ExpStable A 1 ρ) (hI₀ : 0 < I₀)
    {uRollouts : Ω → Fin I₀ → ℕ → Fin m → ℝ} {wRollouts : Ω → Fin I₀ → ℕ → Fin n → ℝ}
    (huMeas : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m), Measurable (fun ω ↦ uRollouts ω k t.1 j))
    (hwMeas : ∀ (k : Fin I₀) (t : Fin N) (r : Fin n), Measurable (fun ω ↦ wRollouts ω k t.1 r))
    (huIndep : iIndepFun
      (fun idx : Fin I₀ × Fin N × Fin m ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P)
    (huRad : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m),
      (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0)
    (huwIndep : IndepFun
      (fun ω (idx : Fin I₀ × Fin N × Fin m) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
      (fun ω (idx : Fin I₀ × Fin N × Fin n) ↦ wRollouts ω idx.1 idx.2.1.1 idx.2.2) P)
    (hwBound : ∀ ω, ∀ k : Fin I₀, IsBoundedDisturbance (wRollouts ω k) ε)
    (x : EuclideanSpace ℝ (Fin N × Fin n)) (y : EuclideanSpace ℝ (Fin N × Fin m))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    HasSubgaussianMGF
      (fun ω ↦ inner ℝ x (((I₀ : ℝ)⁻¹ •
        (stackedTrajAccW A N I₀ (wRollouts ω) *
          (stackedTrajInputs N I₀ (uRollouts ω))ᵀ)).toEuclideanLin y))
      (Real.toNNReal ((Real.sqrt N * ε / ((1 - ρ) * Real.sqrt I₀)) ^ 2)) P := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  let idxType := Fin I₀ × Fin N × Fin m
  let Ucoord : Ω → idxType → ℝ := fun ω idx ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2
  let Wcoord : Ω → Fin I₀ × Fin N × Fin n → ℝ := fun ω idx ↦ wRollouts ω idx.1 idx.2.1.1 idx.2.2
  have hUm : Measurable Ucoord := measurable_pi_iff.mpr fun idx ↦ huMeas idx.1 idx.2.1 idx.2.2
  have hWm : Measurable Wcoord := measurable_pi_iff.mpr fun idx ↦ hwMeas idx.1 idx.2.1 idx.2.2
  let wFromCoord : (Fin I₀ × Fin N × Fin n → ℝ) → Fin I₀ → ℕ → Fin n → ℝ :=
    fun wVec k t r ↦ if ht : t < N then wVec (k, ⟨t, ht⟩, r) else 0
  have hwAccEq : ∀ ω (k : Fin I₀) (t : Fin N) (r : Fin n),
      accDisturbance A (wRollouts ω k) t.1 r =
        accDisturbance A (wFromCoord (Wcoord ω) k) t.1 r := by
    intro ω k t r; simp only [accDisturbance_def, Finset.sum_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hlt : t.1 - i < N := by have := Finset.mem_range.mp hi; omega
    simp [wFromCoord, Wcoord, hlt]
  let coeff : (Fin I₀ × Fin N × Fin n → ℝ) → idxType → ℝ := fun wVec idx ↦
    (I₀ : ℝ)⁻¹ * (∑ p : Fin N × Fin n,
      x.ofLp p * accDisturbance A (wFromCoord wVec idx.1) p.1.1 p.2) * y.ofLp idx.2
  have hCoeffMeas : ∀ idx : idxType, Measurable (fun wVec ↦ coeff wVec idx) := by
    intro idx; simp only [coeff, accDisturbance_def, Finset.sum_apply, mulVec, dotProduct,
      wFromCoord]; fun_prop
  let K₁ : ℝ := Real.sqrt N * ε / ((1 - ρ) * Real.sqrt I₀)
  have hCoeffSqBound : ∀ ω, ∑ idx : idxType, (coeff (Wcoord ω) idx) ^ 2 ≤ K₁ ^ 2 := by
    intro ω
    have hinnerSq : ∀ k : Fin I₀,
        (∑ p : Fin N × Fin n, x.ofLp p * accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2 ≤
          (N : ℝ) * (ε / (1 - ρ)) ^ 2 := by
      intro k
      have hCS := abs_sum_mul_le_norm_mul_sqrt x
        (fun p : Fin N × Fin n ↦ accDisturbance A (wRollouts ω k) p.1.1 p.2)
      rw [hx, one_mul] at hCS
      have hsumW : ∑ p : Fin N × Fin n, (accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2 ≤
          (N : ℝ) * (ε / (1 - ρ)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        calc ∑ t : Fin N, ∑ r : Fin n, (accDisturbance A (wRollouts ω k) t.1 r) ^ 2
            = ∑ t : Fin N, euclideanVecNorm (accDisturbance A (wRollouts ω k) t.1) ^ 2 :=
              Finset.sum_congr rfl fun t _ ↦ by
                rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
                simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _t : Fin N, (ε / (1 - ρ)) ^ 2 := Finset.sum_le_sum fun t _ ↦
              pow_le_pow_left₀ (euclideanVecNorm_nonneg _)
                (euclideanVecNorm_accDisturbance_le hA (hwBound ω k) t.1) 2
          _ = (N : ℝ) * (ε / (1 - ρ)) ^ 2 := by simp
      calc (∑ p : Fin N × Fin n, x.ofLp p * accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2
          ≤ (Real.sqrt (∑ p : Fin N × Fin n,
              (accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hCS 2
        _ = ∑ p : Fin N × Fin n, (accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (N : ℝ) * (ε / (1 - ρ)) ^ 2 := hsumW
    have hySq := sum_ofLp_sq_eq_one hy
    have hcoeffEq : ∀ idx : idxType, coeff (Wcoord ω) idx =
        (I₀ : ℝ)⁻¹ * (∑ p : Fin N × Fin n,
          x.ofLp p * accDisturbance A (wRollouts ω idx.1) p.1.1 p.2) * y.ofLp idx.2 := by
      intro idx; simp only [coeff]; congr 2
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hwAccEq ω idx.1 p.1 p.2]
    simp_rw [hcoeffEq]; rw [Fintype.sum_prod_type]
    calc ∑ k : Fin I₀, ∑ q : Fin N × Fin m,
          ((I₀ : ℝ)⁻¹ * (∑ p : Fin N × Fin n,
            x.ofLp p * accDisturbance A (wRollouts ω k) p.1.1 p.2) * y.ofLp q) ^ 2
        = ∑ k : Fin I₀, ((I₀ : ℝ)⁻¹ ^ 2 *
            (∑ p : Fin N × Fin n,
              x.ofLp p * accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2) *
            (∑ q : Fin N × Fin m, (y.ofLp q) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum (Finset.univ : Finset (Fin N × Fin m)) (fun q ↦ (y.ofLp q) ^ 2)
            ((I₀ : ℝ)⁻¹ ^ 2 *
              (∑ p : Fin N × Fin n, x.ofLp p * accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ = ∑ k : Fin I₀, ((I₀ : ℝ)⁻¹ ^ 2 *
            (∑ p : Fin N × Fin n,
              x.ofLp p * accDisturbance A (wRollouts ω k) p.1.1 p.2) ^ 2) := by simp [hySq]
      _ ≤ ∑ _k : Fin I₀, ((I₀ : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (ε / (1 - ρ)) ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hinnerSq k) (sq_nonneg _)
      _ = K₁ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K₁]
          simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hI₀Pos.le,
            inv_pow]
          field_simp [hI₀Pos.ne', h1ρ.ne']
  have hBilinEq : ∀ ω,
      inner ℝ x (((I₀ : ℝ)⁻¹ •
        (stackedTrajAccW A N I₀ (wRollouts ω) *
          (stackedTrajInputs N I₀ (uRollouts ω))ᵀ)).toEuclideanLin y) =
      ∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx := by
    intro ω; rw [inner_toEuclideanLin_eq_sum]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      stackedTrajAccW_apply, stackedTrajInputs_apply, smul_eq_mul, coeff, Ucoord]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hwAccEq ω k p.1 p.2]; ring
  have hSubU : ∀ idx : idxType, HasSubgaussianMGF (fun ω ↦ Ucoord ω idx) 1 P :=
    fun idx ↦ hasSubgaussianMGF_rademacher
      (huMeas idx.1 idx.2.1 idx.2.2) (huRad idx.1 idx.2.1 idx.2.2).1 (huRad idx.1 idx.2.1 idx.2.2).2
  have hIntP : ∀ t : ℝ,
      Integrable
        (fun ω ↦ Real.exp (t * ∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx)) P := by
    intro t
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    have hK1nn : 0 ≤ K₁ := by have : 0 ≤ ε := (hwBound ω₀ ⟨0, hI₀⟩).1; positivity
    have hmeasExp : Measurable
        (fun ω ↦ Real.exp (t * ∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx)) :=
      Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun idx _ ↦
        ((hCoeffMeas idx).comp hWm).mul (huMeas idx.1 idx.2.1 idx.2.2)))
    refine Integrable.of_bound hmeasExp.aestronglyMeasurable
      (Real.exp (|t| * (Fintype.card idxType : ℝ) * K₁)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have habsSum : |∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx| ≤
        (Fintype.card idxType : ℝ) * K₁ := by
      calc _ ≤ ∑ idx : idxType, |coeff (Wcoord ω) idx * Ucoord ω idx| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _idx : idxType, K₁ := Finset.sum_le_sum fun idx _ ↦ by
            have hcSq : (coeff (Wcoord ω) idx) ^ 2 ≤ K₁ ^ 2 :=
              (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)).trans
                (hCoeffSqBound ω)
            have hcAbs : |coeff (Wcoord ω) idx| ≤ K₁ := by
              nlinarith [abs_nonneg (coeff (Wcoord ω) idx), sq_abs (coeff (Wcoord ω) idx)]
            rw [abs_mul, rademacher_abs_eq_one ((huRad idx.1 idx.2.1 idx.2.2).1 ω), mul_one]
            exact hcAbs
        _ = (Fintype.card idxType : ℝ) * K₁ := by simp
    calc t * ∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx
        ≤ |t| * |∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |t| * ((Fintype.card idxType : ℝ) * K₁) :=
          mul_le_mul_of_nonneg_left habsSum (abs_nonneg t)
      _ = |t| * (Fintype.card idxType : ℝ) * K₁ := by ring
  have hProdMeas : Measure.map (fun ω ↦ (Wcoord ω, Ucoord ω)) P =
      (Measure.map Wcoord P).prod (Measure.map Ucoord P) :=
    huwIndep.symm.map_prod_eq_prod_map_map hWm.aemeasurable hUm.aemeasurable
  have hProbW : IsProbabilityMeasure (Measure.map Wcoord P) :=
    ⟨by rw [Measure.map_apply hWm MeasurableSet.univ]; simp⟩
  have hProbU : IsProbabilityMeasure (Measure.map Ucoord P) :=
    ⟨by rw [Measure.map_apply hUm MeasurableSet.univ]; simp⟩
  simp_rw [hBilinEq]; refine ⟨hIntP, fun t ↦ ?_⟩; simp_rw [mgf]
  let g : (Fin I₀ × Fin N × Fin n → ℝ) × (idxType → ℝ) → ℝ :=
    fun p ↦ Real.exp (t * ∑ idx : idxType, coeff p.1 idx * p.2 idx)
  have hgMeas : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun idx _ ↦
      ((hCoeffMeas idx).comp measurable_fst).mul ((measurable_pi_apply idx).comp measurable_snd)))
  have hIntProd : Integrable g ((Measure.map Wcoord P).prod (Measure.map Ucoord P)) := by
    rw [← hProdMeas]
    exact (integrable_map_measure hgMeas.aestronglyMeasurable (hWm.prodMk hUm).aemeasurable).mpr
      (hIntP t)
  have hMapEq : ∫ ω, Real.exp (t * ∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω idx) ∂P =
      ∫ p, g p ∂((Measure.map Wcoord P).prod (Measure.map Ucoord P)) := by
    rw [← hProdMeas]
    exact (integral_map (hWm.prodMk hUm).aemeasurable hgMeas.aestronglyMeasurable).symm
  rw [hMapEq, MeasureTheory.integral_prod g hIntProd,
    integral_map hWm.aemeasurable hIntProd.integral_prod_left.aestronglyMeasurable]
  have hPointwise : ∀ ω, (∫ uVec, g (Wcoord ω, uVec) ∂(Measure.map Ucoord P)) ≤
      Real.exp ((Real.toNNReal (K₁ ^ 2) : ℝ) * t ^ 2 / 2) := by
    intro ω
    have hsumSub : HasSubgaussianMGF
        (fun ω' ↦ ∑ idx : idxType, coeff (Wcoord ω) idx * Ucoord ω' idx)
        (∑ idx : idxType, Real.toNNReal ((coeff (Wcoord ω) idx) ^ 2) * (1 : ℝ≥0)) P := by
      refine HasSubgaussianMGF.sum_of_iIndepFun
        (huIndep.comp (fun idx z ↦ coeff (Wcoord ω) idx * z)
          (fun _ ↦ measurable_const.mul measurable_id)) fun idx _ ↦ ?_
      have h := (hSubU idx).const_mul (coeff (Wcoord ω) idx)
      have hEq : (⟨(coeff (Wcoord ω) idx) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
          Real.toNNReal ((coeff (Wcoord ω) idx) ^ 2) :=
        NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
      rwa [hEq] at h
    have hmapU : ∫ uVec, g (Wcoord ω, uVec) ∂(Measure.map Ucoord P) =
        ∫ ω', g (Wcoord ω, Ucoord ω') ∂P :=
      integral_map hUm.aemeasurable
        (hgMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [hmapU]
    have hmgf := hsumSub.mgf_le t; simp only [mgf] at hmgf; refine hmgf.trans ?_
    rw [Real.exp_le_exp]
    simp only [NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _), mul_one]
    have hsqLe := hCoeffSqBound ω; have htSq : 0 ≤ t ^ 2 := sq_nonneg t; nlinarith
  calc ∫ ω, (∫ uVec, g (Wcoord ω, uVec) ∂(Measure.map Ucoord P)) ∂P
      ≤ ∫ _ω, Real.exp ((Real.toNNReal (K₁ ^ 2) : ℝ) * t ^ 2 / 2) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
          Real.exp_nonneg _) (integrable_const _) (Filter.Eventually.of_forall hPointwise)
    _ = Real.exp ((Real.toNNReal (K₁ ^ 2) : ℝ) * t ^ 2 / 2) := by simp [Measure.real, measure_univ]

private lemma inner_gram_sub_one_eq {m N I₀ : ℕ}
    (u : Fin I₀ → ℕ → Fin m → ℝ) (x y : EuclideanSpace ℝ (Fin N × Fin m)) :
    inner ℝ x (((I₀ : ℝ)⁻¹ •
        (stackedTrajInputs N I₀ u * (stackedTrajInputs N I₀ u)ᵀ) - 1).toEuclideanLin y) =
      (I₀ : ℝ)⁻¹ * ∑ k : Fin I₀,
        (∑ p : Fin N × Fin m, x.ofLp p * u k p.1.1 p.2) *
          (∑ q : Fin N × Fin m, y.ofLp q * u k q.1.1 q.2) -
      ∑ p : Fin N × Fin m, x.ofLp p * y.ofLp p := by
  rw [inner_toEuclideanLin_eq_sum ((I₀ : ℝ)⁻¹ •
    (stackedTrajInputs N I₀ u * (stackedTrajInputs N I₀ u)ᵀ) - 1) x y]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, stackedTrajInputs_apply, smul_eq_mul]
  have hdiag : ∑ p : Fin N × Fin m, ∑ q : Fin N × Fin m,
      x.ofLp p * (if p = q then (1 : ℝ) else 0) * y.ofLp q =
      ∑ p : Fin N × Fin m, x.ofLp p * y.ofLp p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))
  have hcross : ∑ p : Fin N × Fin m, ∑ q : Fin N × Fin m,
      x.ofLp p * ((I₀ : ℝ)⁻¹ * ∑ k : Fin I₀, u k p.1.1 p.2 * u k q.1.1 q.2) * y.ofLp q =
      (I₀ : ℝ)⁻¹ * ∑ k : Fin I₀,
        (∑ p : Fin N × Fin m, x.ofLp p * u k p.1.1 p.2) *
          (∑ q : Fin N × Fin m, y.ofLp q * u k q.1.1 q.2) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [sum_fintype_comm]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [sum_fintype_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun q _ ↦ ?_
    conv_lhs => rw [sum_fintype_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hcross, hdiag]

private lemma gram_sub_one_transpose {d : Type*} [DecidableEq d] {I₀ : ℕ}
    (U : Matrix d (Fin I₀) ℝ) :
    ((I₀ : ℝ)⁻¹ • (U * Uᵀ) - (1 : Matrix d d ℝ))ᵀ =
      (I₀ : ℝ)⁻¹ • (U * Uᵀ) - (1 : Matrix d d ℝ) := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_one]

private lemma inner_polarize_of_transpose_eq {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : Mᵀ = M) (x y : EuclideanSpace ℝ d) :
    4 * inner ℝ x (M.toEuclideanLin y) =
      inner ℝ (x + y) (M.toEuclideanLin (x + y)) -
        inner ℝ (x - y) (M.toEuclideanLin (x - y)) := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
  have hsym : ∑ i : d, ∑ j : d, y.ofLp i * M i j * x.ofLp j =
      ∑ i : d, ∑ j : d, x.ofLp i * M i j * y.ofLp j := by
    rw [sum_fintype_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : M j i = M i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM i) j
    rw [hij]; ring
  have hdiff :
      ∑ i : d, ∑ j : d,
        ((x.ofLp i + y.ofLp i) * M i j * (x.ofLp j + y.ofLp j) -
          (x.ofLp i - y.ofLp i) * M i j * (x.ofLp j - y.ofLp j)) =
      2 * (∑ i : d, ∑ j : d, x.ofLp i * M i j * y.ofLp j) +
        2 * (∑ i : d, ∑ j : d, y.ofLp i * M i j * x.ofLp j) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [← Finset.sum_sub_distrib]
  rw [hdiff, hsym]; ring

private lemma opNorm_le_of_unit_bilinear {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : EuclideanSpace ℝ d, ‖x‖ = 1 → ‖y‖ = 1 →
      |inner ℝ x (M.toEuclideanLin y)| ≤ C) :
    ‖M‖ ≤ C := by
  let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := d) (n := d)).trans LinearMap.toContinuousLinearMap M
  have hTnorm : ‖T‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  rw [← hTnorm]
  refine T.opNorm_le_bound hC fun y ↦ ?_
  by_cases hy : y = 0
  · simp only [hy, map_zero, norm_zero, mul_zero, le_refl]
  by_cases hTy : T y = 0
  · simp only [hTy, norm_zero]; exact mul_nonneg hC (norm_nonneg y)
  have hyPos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hTyPos : 0 < ‖T y‖ := norm_pos_iff.mpr hTy
  let x : EuclideanSpace ℝ d := (‖T y‖)⁻¹ • T y
  let y₀ : EuclideanSpace ℝ d := (‖y‖)⁻¹ • y
  have hInner : inner ℝ x (T y₀) = ‖T y‖ / ‖y‖ := by
    dsimp [x, y₀]
    rw [map_smul, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hTyPos.ne', hyPos.ne']
  have hle : ‖T y‖ / ‖y‖ ≤ C := by
    have h1 := h x y₀ (norm_smul_inv_norm hTy) (norm_smul_inv_norm hy)
    change |inner ℝ x (T y₀)| ≤ C at h1
    rw [hInner, abs_of_nonneg (div_nonneg hTyPos.le hyPos.le)] at h1
    exact h1
  exact (div_le_iff₀ hyPos).mp hle

private lemma gram_sub_one_opNorm_le {m N I₀ : ℕ} (hI₀ : 0 < I₀)
    (u : Fin I₀ → ℕ → Fin m → ℝ)
    (hu : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m), u k t.1 j ∈ ({-1, 1} : Set ℝ)) :
    ‖(I₀ : ℝ)⁻¹ • (stackedTrajInputs N I₀ u * (stackedTrajInputs N I₀ u)ᵀ) -
      (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)‖ ≤ (m * N + 1 : ℝ) := by
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  refine opNorm_le_of_unit_bilinear _ (by positivity) fun x y hx hy ↦ ?_
  rw [inner_gram_sub_one_eq u x y]
  have hsq1 : ∀ k : Fin I₀, ∑ p : Fin N × Fin m, (u k p.1.1 p.2) ^ 2 = (m * N : ℝ) := fun k ↦ by
    simp_rw [fun p : Fin N × Fin m ↦ rademacher_sq_eq_one (hu k p.1 p.2)]
    simp [Fintype.card_prod, Nat.mul_comm]
  have hProdBound : ∀ k : Fin I₀,
      |(∑ p : Fin N × Fin m, x.ofLp p * u k p.1.1 p.2) *
        (∑ q : Fin N × Fin m, y.ofLp q * u k q.1.1 q.2)| ≤ (m * N : ℝ) := fun k ↦ by
    have hCSx := abs_sum_mul_le_norm_mul_sqrt x (fun p : Fin N × Fin m ↦ u k p.1.1 p.2)
    have hCSy := abs_sum_mul_le_norm_mul_sqrt y (fun q : Fin N × Fin m ↦ u k q.1.1 q.2)
    rw [hx, one_mul, hsq1 k] at hCSx; rw [hy, one_mul, hsq1 k] at hCSy; rw [abs_mul]
    calc _ ≤ Real.sqrt (m * N) * Real.sqrt (m * N) := by gcongr
      _ = (m * N : ℝ) := by rw [← sq, Real.sq_sqrt (by positivity)]
  have hAvgBound :
      |(I₀ : ℝ)⁻¹ * ∑ k : Fin I₀,
        (∑ p : Fin N × Fin m, x.ofLp p * u k p.1.1 p.2) *
          (∑ q : Fin N × Fin m, y.ofLp q * u k q.1.1 q.2)| ≤ (m * N : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hI₀Pos)]
    calc (I₀ : ℝ)⁻¹ * |∑ k : Fin I₀, _|
        ≤ (I₀ : ℝ)⁻¹ * ∑ k : Fin I₀,
            |(∑ p : Fin N × Fin m, x.ofLp p * u k p.1.1 p.2) *
              (∑ q : Fin N × Fin m, y.ofLp q * u k q.1.1 q.2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (I₀ : ℝ)⁻¹ * ∑ _k : Fin I₀, (m * N : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hProdBound k) (by positivity)
      _ = (m * N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hI₀Pos.ne']
  have hxy : |∑ p : Fin N × Fin m, x.ofLp p * y.ofLp p| ≤ 1 := by
    have hCS := abs_real_inner_le_norm x y
    have hIn : inner ℝ x y = ∑ p : Fin N × Fin m, x.ofLp p * y.ofLp p := by
      simp [PiLp.inner_apply, mul_comm]
    rwa [hIn, hx, hy, one_mul] at hCS
  exact (abs_sub _ _).trans (add_le_add hAvgBound hxy)

private def hwTripleEquiv (I₀ N m : ℕ) : Fin I₀ × (Fin N × Fin m) ≃ Fin (I₀ * (N * m)) :=
  (Equiv.prodCongr (Equiv.refl (Fin I₀)) finProdFinEquiv).trans finProdFinEquiv

private noncomputable def hwBlockMatrix {m N I₀ : ℕ} (z : Fin N × Fin m → ℝ) :
    Matrix (Fin (I₀ * (N * m))) (Fin (I₀ * (N * m))) ℝ :=
  let eIdx := hwTripleEquiv I₀ N m
  Matrix.of fun i j ↦
    if (eIdx.symm i).1 = (eIdx.symm j).1 then
      (I₀ : ℝ)⁻¹ * z (eIdx.symm i).2 * z (eIdx.symm j).2
    else 0

private lemma hwBlockMatrix_ne_zero {m N I₀ : ℕ} (hI₀ : 0 < I₀)
    {z : EuclideanSpace ℝ (Fin N × Fin m)} (hz : z ≠ 0) :
    hwBlockMatrix (I₀ := I₀) z.ofLp ≠ 0 := by
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  obtain ⟨q₀, hq₀⟩ : ∃ q : Fin N × Fin m, z.ofLp q ≠ 0 := by
    by_contra h; push Not at h; exact hz (by ext q; exact h q)
  let i₀ : Fin (I₀ * (N * m)) := hwTripleEquiv I₀ N m (⟨0, hI₀⟩, q₀)
  have hdiag0 : hwBlockMatrix (I₀ := I₀) z.ofLp i₀ i₀ ≠ 0 := by
    simp only [hwBlockMatrix, Matrix.of_apply, i₀, Equiv.symm_apply_apply, ↓reduceIte]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hI₀Pos.ne') hq₀) hq₀
  intro h; exact hdiag0 (congr_fun (congr_fun h i₀) i₀)

private lemma hwBlockMatrix_quadFormVec_sub_trace {m N I₀ : ℕ} (hI₀ : 0 < I₀)
    (u : Fin I₀ → ℕ → Fin m → ℝ) (z : EuclideanSpace ℝ (Fin N × Fin m)) :
    ProbabilityTheory.QuadraticConc.quadFormVec (hwBlockMatrix (I₀ := I₀) z.ofLp)
        (fun i ↦ let p := (hwTripleEquiv I₀ N m).symm i; u p.1 p.2.1.1 p.2.2) -
      (hwBlockMatrix (I₀ := I₀) z.ofLp).trace =
    inner ℝ z (((I₀ : ℝ)⁻¹ •
      (stackedTrajInputs N I₀ u * (stackedTrajInputs N I₀ u)ᵀ) - 1).toEuclideanLin z) := by
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  have hquad :
      ProbabilityTheory.QuadraticConc.quadFormVec (hwBlockMatrix (I₀ := I₀) z.ofLp)
        (fun i ↦ let p := (hwTripleEquiv I₀ N m).symm i; u p.1 p.2.1.1 p.2.2) =
      (I₀ : ℝ)⁻¹ * ∑ k : Fin I₀,
        (∑ q₁ : Fin N × Fin m, z.ofLp q₁ * u k q₁.1.1 q₁.2) *
          (∑ q₂ : Fin N × Fin m, z.ofLp q₂ * u k q₂.1.1 q₂.2) := by
    rw [ProbabilityTheory.QuadraticConc.quadFormVec_eq_sum,
      ← Equiv.sum_comp (hwTripleEquiv I₀ N m)]
    simp_rw [← Equiv.sum_comp (hwTripleEquiv I₀ N m)]
    simp only [hwBlockMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun k₁ _ ↦ ?_
    have hinner : ∀ q₁ : Fin N × Fin m,
        (∑ x : Fin I₀ × (Fin N × Fin m),
          (if k₁ = x.1 then (I₀ : ℝ)⁻¹ * z.ofLp q₁ * z.ofLp x.2 else 0) *
            u k₁ q₁.1.1 q₁.2 * u x.1 x.2.1.1 x.2.2) =
        ∑ q₂ : Fin N × Fin m,
          (I₀ : ℝ)⁻¹ * z.ofLp q₁ * z.ofLp q₂ * u k₁ q₁.1.1 q₁.2 * u k₁ q₂.1.1 q₂.2 := by
      intro q₁
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
      · simp
      · intro k₂ _ hk; simp [hk.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k₁))
    simp_rw [hinner]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr (M := ℝ) rfl fun q₁ _ ↦
      Finset.sum_congr (M := ℝ) rfl fun q₂ _ ↦ by ring
  have htr : (hwBlockMatrix (I₀ := I₀) z.ofLp).trace =
      ∑ q : Fin N × Fin m, z.ofLp q * z.ofLp q := by
    rw [Matrix.trace, ← Equiv.sum_comp (hwTripleEquiv I₀ N m)]
    simp only [Matrix.diag_apply, hwBlockMatrix, Matrix.of_apply, Equiv.symm_apply_apply,
      ↓reduceIte]
    rw [Fintype.sum_prod_type, sum_fintype_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun q _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hI₀Pos.ne']
  rw [hquad, htr, inner_gram_sub_one_eq u z z]

private lemma hwBlockMatrix_frobeniusNorm_sq {m N I₀ : ℕ} (hI₀ : 0 < I₀)
    (z : EuclideanSpace ℝ (Fin N × Fin m)) :
    ProbabilityTheory.QuadraticConc.frobeniusNorm (hwBlockMatrix (I₀ := I₀) z.ofLp) ^ 2 =
      ‖z‖ ^ 4 / I₀ := by
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  have hzNormSq : ∑ q : Fin N × Fin m, z.ofLp q ^ 2 = ‖z‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq z).symm
  rw [ProbabilityTheory.QuadraticConc.frobeniusNorm_sq,
    ProbabilityTheory.QuadraticConc.frobeniusNormSq_def, ← Equiv.sum_comp (hwTripleEquiv I₀ N m)]
  simp_rw [← Equiv.sum_comp (hwTripleEquiv I₀ N m)]
  simp only [hwBlockMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (k₁ : Fin I₀) (q₁ : Fin N × Fin m),
      (∑ x : Fin I₀ × (Fin N × Fin m),
        (if k₁ = x.1 then (I₀ : ℝ)⁻¹ * z.ofLp q₁ * z.ofLp x.2 else 0) ^ 2) =
      ∑ q₂ : Fin N × Fin m, ((I₀ : ℝ)⁻¹ * z.ofLp q₁ * z.ofLp q₂) ^ 2 := by
    intro k₁ q₁
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
    · simp
    · intro k₂ _ hk; simp [hk.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k₁))
  simp_rw [hinner]
  have h1 :
      (∑ _k₁ : Fin I₀, ∑ q₁ : Fin N × Fin m, ∑ q₂ : Fin N × Fin m,
        ((I₀ : ℝ)⁻¹ * z.ofLp q₁ * z.ofLp q₂) ^ 2) =
      ∑ _k₁ : Fin I₀, ((I₀ : ℝ)⁻¹) ^ 2 *
        (∑ q₁ : Fin N × Fin m, z.ofLp q₁ ^ 2) * (∑ q₂ : Fin N × Fin m, z.ofLp q₂ ^ 2) := by
    refine Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ ?_
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, hzNormSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hI₀Pos.ne']

private lemma hwBlockMatrix_opNorm_le {m N I₀ : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖hwBlockMatrix (I₀ := I₀) z.ofLp‖ ≤ ‖z‖ ^ 2 / I₀ := by
  let eIdx := hwTripleEquiv I₀ N m
  let A_z := hwBlockMatrix (I₀ := I₀) z.ofLp
  have hzNormSq : ∑ q : Fin N × Fin m, z.ofLp q ^ 2 = ‖z‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq z).symm
  refine l2_opNorm_le_of_sq_mulVec_le A_z (by positivity) fun v ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ (k : Fin I₀) (q : Fin N × Fin m),
      ((toEuclideanLin A_z) v).ofLp (eIdx (k, q)) =
        (I₀ : ℝ)⁻¹ * z.ofLp q * ∑ q₂ : Fin N × Fin m, z.ofLp q₂ * v.ofLp (eIdx (k, q₂)) := by
    intro k q
    rw [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec, dotProduct, ← Equiv.sum_comp eIdx,
      Fintype.sum_prod_type]
    simp only [A_z, hwBlockMatrix, Matrix.of_apply, eIdx, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr (M := ℝ) rfl fun q₂ _ ↦ by ring
    · intro k₂ _ hk; simp [hk.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
  have hvSq : ∑ k : Fin I₀, ∑ q₂ : Fin N × Fin m, v.ofLp (eIdx (k, q₂)) ^ 2 = ‖v‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  calc ∑ k : Fin I₀, ∑ q : Fin N × Fin m, (((toEuclideanLin A_z) v).ofLp (eIdx (k, q))) ^ 2
      = ∑ k : Fin I₀, ((I₀ : ℝ)⁻¹) ^ 2 * (∑ q : Fin N × Fin m, z.ofLp q ^ 2) *
          (∑ q₂ : Fin N × Fin m, z.ofLp q₂ * v.ofLp (eIdx (k, q₂))) ^ 2 := by
        refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
        simp_rw [hcoord k, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ∑ k : Fin I₀, ((I₀ : ℝ)⁻¹) ^ 2 * (∑ q : Fin N × Fin m, z.ofLp q ^ 2) *
          ((∑ q₂ : Fin N × Fin m, z.ofLp q₂ ^ 2) *
            (∑ q₂ : Fin N × Fin m, v.ofLp (eIdx (k, q₂)) ^ 2)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z.ofLp (fun q₂ ↦ v.ofLp (eIdx (k, q₂))))
          (by positivity)
    _ = ((I₀ : ℝ)⁻¹) ^ 2 * ‖z‖ ^ 4 *
          (∑ k : Fin I₀, ∑ q₂ : Fin N × Fin m, v.ofLp (eIdx (k, q₂)) ^ 2) := by
        rw [hzNormSq, Finset.mul_sum]
        exact Finset.sum_congr (M := ℝ) rfl fun k _ ↦ by ring
    _ = ((‖z‖ ^ 2 / I₀) * ‖v‖) ^ 2 := by rw [hvSq]; ring

private lemma hansonWright_gram_sub_one_quadForm_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m N I₀ : ℕ} (hI₀ : 0 < I₀)
    {uRollouts : Ω → Fin I₀ → ℕ → Fin m → ℝ}
    (huMeas : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m), Measurable (fun ω ↦ uRollouts ω k t.1 j))
    (huIndep : iIndepFun
      (fun idx : Fin I₀ × Fin N × Fin m ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P)
    (huRad : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m),
      (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0)
    (z : EuclideanSpace ℝ (Fin N × Fin m)) (hz : ‖z‖ ≤ 2) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 2 * s ≤ |inner ℝ z (((I₀ : ℝ)⁻¹ •
        (stackedTrajInputs N I₀ (uRollouts ω) *
          (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - 1).toEuclideanLin z)|} ≤
      2 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096)) := by
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  by_cases hz0 : z = 0
  · subst hz0
    simp only [inner_zero_left, abs_zero]
    rcases eq_or_lt_of_le hs with rfl | hsPos
    · simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, min_self, neg_zero,
        Real.exp_zero, mul_one]
      exact (measureReal_le_one).trans (by norm_num)
    · have hempty : {ω : Ω | 2 * s ≤ (0 : ℝ)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; linarith
      rw [hempty, measureReal_empty]; positivity
  · let eIdx := hwTripleEquiv I₀ N m
    let X : Ω → Fin (I₀ * (N * m)) → ℝ :=
      fun ω i ↦ uRollouts ω (eIdx.symm i).1 (eIdx.symm i).2.1.1 (eIdx.symm i).2.2
    have hindepX : iIndepFun (fun i ω ↦ X ω i) P := huIndep.precomp eIdx.symm.injective
    have hsubX : ∀ i : Fin (I₀ * (N * m)),
        HasSubgaussianMGF (fun ω ↦ X ω i) ((1 : ℝ≥0) ^ 2) P := fun i ↦ by
      simpa only [one_pow] using hasSubgaussianMGF_rademacher
        (huMeas _ _ _) (huRad _ _ _).1 (huRad _ _ _).2
    have hvarX : ∀ i : Fin (I₀ * (N * m)), ∫ ω, X ω i ^ 2 ∂P = 1 := fun i ↦ by
      have h1 : (fun ω ↦ X ω i ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext fun ω ↦ rademacher_sq_eq_one ((huRad _ _ _).1 ω)
      rw [h1]; simp [Measure.real, measure_univ]
    let A_z := hwBlockMatrix (I₀ := I₀) z.ofLp
    have hAz : A_z ≠ 0 := hwBlockMatrix_ne_zero hI₀ hz0
    have hHW := ProbabilityTheory.QuadraticConc.hanson_wright_sub_trace_abs_ge
      hindepX hsubX hvarX (by norm_num : 0 < ((1 : ℝ≥0) : ℝ)) hAz (by positivity : 0 ≤ 2 * s)
    have hSetEq :
        {ω | 2 * s ≤ |ProbabilityTheory.QuadraticConc.quadFormVec A_z (X ω) - A_z.trace|} =
        {ω | 2 * s ≤ |inner ℝ z (((I₀ : ℝ)⁻¹ •
          (stackedTrajInputs N I₀ (uRollouts ω) *
            (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - 1).toEuclideanLin z)|} := by
      ext ω
      dsimp only [Set.mem_ofPred_eq, A_z, X, eIdx]
      rw [hwBlockMatrix_quadFormVec_sub_trace hI₀ (uRollouts ω) z]
    rw [hSetEq] at hHW
    refine hHW.trans ?_
    have hFrobPos : 0 < ProbabilityTheory.QuadraticConc.frobeniusNorm A_z ^ 2 := by
      rw [ProbabilityTheory.QuadraticConc.frobeniusNorm_sq]
      exact (ProbabilityTheory.QuadraticConc.frobeniusNormSq_pos_iff A_z).mpr hAz
    have hOpPos : 0 < ‖A_z‖ := norm_pos_iff.mpr hAz
    have hFrob16 : ProbabilityTheory.QuadraticConc.frobeniusNorm A_z ^ 2 ≤ 16 / I₀ := by
      rw [hwBlockMatrix_frobeniusNorm_sq hI₀ z]
      exact div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg z) hz 4).trans (by norm_num)) hI₀Pos.le
    have hOp4 : ‖A_z‖ ≤ 4 / I₀ :=
      (hwBlockMatrix_opNorm_le z).trans (div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg z) hz 2).trans (by norm_num)) hI₀Pos.le)
    have hTerm1 : I₀ * s ^ 2 / 4 ≤ (2 * s) ^ 2 /
        (((1 : ℝ≥0) : ℝ) ^ 4 * ProbabilityTheory.QuadraticConc.frobeniusNorm A_z ^ 2) := by
      rw [show I₀ * s ^ 2 / 4 = (2 * s) ^ 2 / (16 / I₀) by field_simp [hI₀Pos.ne']; ring]
      simp only [NNReal.coe_one, one_pow, one_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hFrobPos hFrob16
    have hTerm2 : I₀ * s / 2 ≤ (2 * s) / (((1 : ℝ≥0) : ℝ) ^ 2 * ‖A_z‖) := by
      rw [show I₀ * s / 2 = (2 * s) / (4 / I₀) by field_simp [hI₀Pos.ne']; ring]
      simp only [NNReal.coe_one, one_pow, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) hOpPos hOp4
    have hMinLe := le_min ((min_le_left _ _).trans hTerm1) ((min_le_right _ _).trans hTerm2)
    gcongr
    rw [ProbabilityTheory.QuadraticConc.hansonWrightConst_def]
    have hscaled : min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096) =
        (1 / 2048 : ℝ) * min (I₀ * s ^ 2 / 4) (I₀ * s / 2) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      congr 1 <;> ring
    rw [hscaled]
    nlinarith only [hMinLe]

private lemma hansonWright_net_exponent_le (m N I₀ : ℕ) (hm : 0 < m) (hN : 0 < N) (hI₀ : 0 < I₀)
    {δ : ℝ} (hδ : 0 < δ) :
    let K_hw : ℝ := 4096 * (2 * Real.log 9 + 2)
    let s : ℝ := K_hw * ((Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀)
    2 * ((m : ℝ) * (N : ℝ)) * Real.log 9 + 2 +
      (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096)) ≤ -δ ^ 2 := by
  intro K_hw s
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  have hLogNonneg : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  let L₀ : ℝ := 2 * Real.log 9 + 2
  have hL₀2 : 2 ≤ L₀ := by dsimp [L₀]; linarith
  let u : ℝ := (Real.sqrt ((m : ℝ) * (N : ℝ)) + δ) / Real.sqrt I₀
  let v : ℝ := ((m : ℝ) * (N : ℝ) + δ ^ 2) / I₀
  have huNN : 0 ≤ u := by positivity
  have hvNN : 0 ≤ v := by positivity
  have hsEq : s = 4096 * L₀ * (u + v) := rfl
  have hSqrtMN : 0 ≤ Real.sqrt ((m : ℝ) * (N : ℝ)) := Real.sqrt_nonneg _
  have hIuSq : (m : ℝ) * (N : ℝ) + δ ^ 2 ≤ (I₀ : ℝ) * (u + v) ^ 2 := by
    have huv2 : u ^ 2 ≤ (u + v) ^ 2 := by nlinarith only [huNN, hvNN]
    have hsq : Real.sqrt ((m : ℝ) * (N : ℝ)) ^ 2 = (m : ℝ) * (N : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hnum : (m : ℝ) * (N : ℝ) + δ ^ 2 ≤ (Real.sqrt ((m : ℝ) * (N : ℝ)) + δ) ^ 2 := by
      nlinarith only [hSqrtMN, hδ, hsq]
    have hIu2 : (m : ℝ) * (N : ℝ) + δ ^ 2 ≤ (I₀ : ℝ) * u ^ 2 := by
      dsimp [u]
      rw [div_pow, Real.sq_sqrt hI₀Pos.le,
        show (I₀ : ℝ) * ((Real.sqrt ((m : ℝ) * (N : ℝ)) + δ) ^ 2 / I₀) =
          (Real.sqrt ((m : ℝ) * (N : ℝ)) + δ) ^ 2 by field_simp [hI₀Pos.ne']]
      exact hnum
    nlinarith only [hI₀Pos, huv2, hIu2]
  have hIv : (m : ℝ) * (N : ℝ) + δ ^ 2 ≤ (I₀ : ℝ) * (u + v) := by
    have hIv1 : (m : ℝ) * (N : ℝ) + δ ^ 2 = (I₀ : ℝ) * v := by
      dsimp [v]; field_simp [hI₀Pos.ne']
    nlinarith only [hI₀Pos, huNN, hIv1]
  have hBranch1 : L₀ * ((m : ℝ) * (N : ℝ) + δ ^ 2) ≤ I₀ * s ^ 2 / 8192 := by
    rw [show I₀ * s ^ 2 / 8192 = (2048 * L₀ ^ 2) * ((I₀ : ℝ) * (u + v) ^ 2) by rw [hsEq]; ring]
    have hCoeff : L₀ ≤ 2048 * L₀ ^ 2 := by nlinarith only [hL₀2]
    exact (mul_le_mul_of_nonneg_right hCoeff (by positivity)).trans
      (mul_le_mul_of_nonneg_left hIuSq (by positivity))
  have hBranch2 : L₀ * ((m : ℝ) * (N : ℝ) + δ ^ 2) ≤ I₀ * s / 4096 := by
    rw [show I₀ * s / 4096 = L₀ * ((I₀ : ℝ) * (u + v)) by rw [hsEq]; ring]
    exact mul_le_mul_of_nonneg_left hIv (by positivity)
  have hMinGe := le_min hBranch1 hBranch2
  have hmNge1 : (1 : ℝ) ≤ (m : ℝ) * (N : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith only [hm1, hN1]
  have hExpand : L₀ * ((m : ℝ) * (N : ℝ) + δ ^ 2) =
      2 * ((m : ℝ) * (N : ℝ)) * Real.log 9 + 2 * ((m : ℝ) * (N : ℝ)) + L₀ * δ ^ 2 := by
    dsimp [L₀]; ring
  have hDelta : δ ^ 2 ≤ L₀ * δ ^ 2 := by nlinarith only [hL₀2, sq_nonneg δ]
  linarith only [hMinGe, hmNge1, hExpand, hDelta]

private lemma hansonWright_gram_sub_one_opNorm_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m N I₀ : ℕ} (hm : 0 < m) (hN : 0 < N) (hI₀ : 0 < I₀)
    {uRollouts : Ω → Fin I₀ → ℕ → Fin m → ℝ}
    (huMeas : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m), Measurable (fun ω ↦ uRollouts ω k t.1 j))
    (huIndep : iIndepFun
      (fun idx : Fin I₀ × Fin N × Fin m ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P)
    (huRad : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m),
      (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let K_hw : ℝ := 4096 * (2 * Real.log 9 + 2)
    let s : ℝ := K_hw * ((Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀)
    P.real {ω | 2 * s ≤ ‖(I₀ : ℝ)⁻¹ •
        (stackedTrajInputs N I₀ (uRollouts ω) *
          (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - 1‖} ≤
      2 * Real.exp (-δ ^ 2) := by
  classical
  intro K_hw s
  have hLogNonneg : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hsNonneg : 0 ≤ s := by positivity
  let M₂ : Ω → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ := fun ω ↦
    (I₀ : ℝ)⁻¹ •
      (stackedTrajInputs N I₀ (uRollouts ω) * (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - 1
  have hBilinTail : ∀ x y : EuclideanSpace ℝ (Fin N × Fin m),
      ‖x‖ = 1 → ‖y‖ = 1 →
        P.real {ω | s ≤ |inner ℝ x ((M₂ ω).toEuclideanLin y)|} ≤
          4 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096)) := by
    intro x y hx hy
    have hSub :
        {ω | s ≤ |inner ℝ x ((M₂ ω).toEuclideanLin y)|} ⊆
          {ω | 2 * s ≤ |inner ℝ (x + y) ((M₂ ω).toEuclideanLin (x + y))|} ∪
          {ω | 2 * s ≤ |inner ℝ (x - y) ((M₂ ω).toEuclideanLin (x - y))|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have hPol := inner_polarize_of_transpose_eq
        (gram_sub_one_transpose (stackedTrajInputs N I₀ (uRollouts ω))) x y
      by_contra hnot
      push Not at hnot
      have habs4 :
          4 * |inner ℝ x ((M₂ ω).toEuclideanLin y)| =
            |inner ℝ (x + y) ((M₂ ω).toEuclideanLin (x + y)) -
              inner ℝ (x - y) ((M₂ ω).toEuclideanLin (x - y))| := by
        rw [← hPol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have htri := abs_sub
        (inner ℝ (x + y) ((M₂ ω).toEuclideanLin (x + y)))
        (inner ℝ (x - y) ((M₂ ω).toEuclideanLin (x - y)))
      linarith only [hω, hnot.1, hnot.2, habs4, htri]
    have h1 := hansonWright_gram_sub_one_quadForm_tail hI₀ huMeas huIndep huRad
      (x + y) ((norm_add_le x y).trans (by linarith only [hx, hy])) hsNonneg
    have h2 := hansonWright_gram_sub_one_quadForm_tail hI₀ huMeas huIndep huRad
      (x - y) ((norm_sub_le x y).trans (by linarith only [hx, hy])) hsNonneg
    calc P.real {ω | s ≤ |inner ℝ x ((M₂ ω).toEuclideanLin y)|}
        ≤ P.real ({ω | 2 * s ≤ |inner ℝ (x + y) ((M₂ ω).toEuclideanLin (x + y))|} ∪
            {ω | 2 * s ≤ |inner ℝ (x - y) ((M₂ ω).toEuclideanLin (x - y))|}) :=
          measureReal_mono hSub (measure_ne_top P _)
      _ ≤ P.real {ω | 2 * s ≤ |inner ℝ (x + y) ((M₂ ω).toEuclideanLin (x + y))|} +
            P.real {ω | 2 * s ≤ |inner ℝ (x - y) ((M₂ ω).toEuclideanLin (x - y))|} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096)) +
            2 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096)) := add_le_add h1 h2
      _ = 4 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096)) := by ring
  let η : ℝ≥0 := (1 / 4 : ℝ≥0)
  obtain ⟨N_d, hN_d_sub, hN_d_cov, hN_d_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin N × Fin m)) (η := η)
      (by norm_num [η])
  have hN_d_norm : ∀ x ∈ N_d, ‖x‖ = 1 := fun x hx ↦ by
    simpa [Metric.sphere, dist_zero_right] using hN_d_sub hx
  have hN_d_ne : N_d.Nonempty := by
    let u₀ : EuclideanSpace ℝ (Fin N × Fin m) := PiLp.single 2 (⟨0, hN⟩, ⟨0, hm⟩) (1 : ℝ)
    have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Fin m)) 1 := by
      simp [Metric.sphere, dist_zero_right, u₀, PiLp.norm_single]
    obtain ⟨x, hx, _⟩ := hN_d_cov.exists_norm_sub_le hu₀
    exact ⟨x, Finset.mem_coe.mp hx⟩
  let pairs := N_d ×ˢ N_d
  have hEventSub :
      {ω | 2 * s ≤ ‖M₂ ω‖} ⊆
        ⋃ p ∈ pairs, {ω | s ≤ |inner ℝ p.1 ((M₂ ω).toEuclideanLin p.2)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨p₀, hp₀, hMax⟩ := Finset.exists_max_image pairs
      (fun p ↦ |inner ℝ p.1 ((M₂ ω).toEuclideanLin p.2)|) (hN_d_ne.product hN_d_ne)
    let T : EuclideanSpace ℝ (Fin N × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin m) :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin N × Fin m) (n := Fin N × Fin m)).trans
        LinearMap.toContinuousLinearMap (M₂ ω)
    have hTnorm : ‖T‖ = ‖M₂ ω‖ := (Matrix.l2_opNorm_def (M₂ ω)).symm
    have hTle : ‖T‖ ≤
        (1 - 2 * (η : ℝ))⁻¹ * |inner ℝ p₀.1 ((M₂ ω).toEuclideanLin p₀.2)| := by
      refine T.opNorm_le_of_isCover_sphere (by norm_num [η]) (abs_nonneg _)
        (hN_d_sub.trans
          (Metric.sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin N × Fin m)))))
        (fun u hu v hv ↦ hMax (v, u)
          (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hv, Finset.mem_coe.mp hu⟩))
        hN_d_cov hN_d_cov
    rw [hTnorm, show (1 - 2 * (η : ℝ))⁻¹ = 2 by norm_num [η]] at hTle
    have hsp₀ : s ≤ |inner ℝ p₀.1 ((M₂ ω).toEuclideanLin p₀.2)| := by linarith
    exact Set.mem_biUnion hp₀ hsp₀
  have hUnionBound :
      P.real {ω | 2 * s ≤ ‖M₂ ω‖} ≤
        ∑ p ∈ pairs, P.real {ω | s ≤ |inner ℝ p.1 ((M₂ ω).toEuclideanLin p.2)|} :=
    (measureReal_mono hEventSub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  have hSumBound :
      ∑ p ∈ pairs, P.real {ω | s ≤ |inner ℝ p.1 ((M₂ ω).toEuclideanLin p.2)|} ≤
        (pairs.card : ℝ) * (4 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) := by
    calc ∑ p ∈ pairs, P.real {ω | s ≤ |inner ℝ p.1 ((M₂ ω).toEuclideanLin p.2)|}
        ≤ ∑ _p ∈ pairs, (4 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) :=
          Finset.sum_le_sum fun p hp ↦
            hBilinTail p.1 p.2 (hN_d_norm p.1 (Finset.mem_product.mp hp).1)
              (hN_d_norm p.2 (Finset.mem_product.mp hp).2)
      _ = (pairs.card : ℝ) * (4 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hCardLe :
      (pairs.card : ℝ) ≤ Real.exp (2 * ((m : ℝ) * (N : ℝ)) * Real.log 9) := by
    have hDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N × Fin m)) = m * N := by
      simp [finrank_euclideanSpace, Fintype.card_prod, Nat.mul_comm]
    rw [hDim, show (1 + 2 / (η : ℝ)) = 9 by norm_num [η]] at hN_d_card
    have hMulLe : (pairs.card : ℝ) ≤ (9 : ℝ) ^ (m * N) * (9 : ℝ) ^ (m * N) := by
      rw [Finset.card_product, Nat.cast_mul]
      exact mul_le_mul hN_d_card hN_d_card (Nat.cast_nonneg _) (by positivity)
    refine hMulLe.trans_eq ?_
    rw [← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
      Nat.cast_add, Nat.cast_mul]
    ring
  have hTwoLeExp2 : (2 : ℝ) ≤ Real.exp 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ≤ 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul hexp1 hexp1 (by norm_num) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hMinExp := hansonWright_net_exponent_le m N I₀ hm hN hI₀ hδ
  calc P.real {ω | 2 * s ≤ ‖M₂ ω‖}
      ≤ (pairs.card : ℝ) * (4 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) :=
        hUnionBound.trans hSumBound
    _ = 2 * ((pairs.card : ℝ) * 2 * Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) := by
        ring
    _ ≤ 2 * (Real.exp (2 * ((m : ℝ) * (N : ℝ)) * Real.log 9) * Real.exp 2 *
          Real.exp (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) := by
        gcongr
    _ = 2 * Real.exp (2 * ((m : ℝ) * (N : ℝ)) * Real.log 9 + 2 +
          (-min (I₀ * s ^ 2 / 8192) (I₀ * s / 4096))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-δ ^ 2) := by gcongr

private lemma min_hw_bound_le {m N I₀ : ℕ} (hmN : m ≤ N) (hN : 1 ≤ N) (hI₀ : 1 ≤ I₀)
    {δ : ℝ} (hδ : 0 < δ) :
    min ((Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀) (m * N + 1 : ℝ) ≤
      2 * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hI1 : (1 : ℝ) ≤ (I₀ : ℝ) := by exact_mod_cast hI₀
  have hNpos : (0 : ℝ) < N := by linarith
  have hIpos : (0 : ℝ) < I₀ := by linarith
  have hSqrtIpos : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hIpos
  have hSqrtMN_nn : 0 ≤ Real.sqrt ((m : ℝ) * (N : ℝ)) := Real.sqrt_nonneg _
  rcases le_or_gt δ ((N : ℝ) * Real.sqrt I₀) with hCase | hCase
  · refine (min_le_left _ _).trans ?_
    have hSqrtMN_le : Real.sqrt ((m : ℝ) * (N : ℝ)) ≤ (N : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    have hmN_le : (m : ℝ) * (N : ℝ) ≤ (N : ℝ) * Real.sqrt ((m : ℝ) * (N : ℝ)) := by
      calc (m : ℝ) * (N : ℝ)
          = Real.sqrt ((m : ℝ) * (N : ℝ)) * Real.sqrt ((m : ℝ) * (N : ℝ)) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ (N : ℝ) * Real.sqrt ((m : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hSqrtMN_le hSqrtMN_nn
    have hSqrtI_le_I : Real.sqrt I₀ ≤ (I₀ : ℝ) := by
      calc Real.sqrt I₀ = Real.sqrt I₀ * 1 := (mul_one _).symm
        _ ≤ Real.sqrt I₀ * Real.sqrt I₀ := by
            gcongr; rw [Real.le_sqrt (by positivity) (by positivity)]; linarith
        _ = (I₀ : ℝ) := Real.mul_self_sqrt hIpos.le
    have hTerm1 : (Real.sqrt (m * N) + δ) / Real.sqrt I₀ ≤
        (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by
      rw [div_le_div_iff_of_pos_right hSqrtIpos]; nlinarith
    have hTerm2 : ((m : ℝ) * (N : ℝ) + δ ^ 2) / I₀ ≤
        (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by
      have hNum : (m : ℝ) * (N : ℝ) + δ ^ 2 ≤
          (N : ℝ) * Real.sqrt (m * N) + (N : ℝ) * δ * Real.sqrt I₀ := by
        have hδ2 : δ ^ 2 ≤ (N : ℝ) * δ * Real.sqrt I₀ := by nlinarith
        linarith
      have hDiv1 := div_le_div_of_nonneg_right hNum hIpos.le
      have hDiv2 : (N : ℝ) * Real.sqrt (m * N) / I₀ ≤
          (N : ℝ) * Real.sqrt (m * N) / Real.sqrt I₀ :=
        div_le_div_of_nonneg_left (by positivity) hSqrtIpos hSqrtI_le_I
      have hEq3 : (N : ℝ) * δ * Real.sqrt I₀ / I₀ = (N : ℝ) * δ / Real.sqrt I₀ := by
        field_simp [hIpos.ne', hSqrtIpos.ne']; rw [Real.sq_sqrt hIpos.le]
      calc ((m : ℝ) * (N : ℝ) + δ ^ 2) / I₀
          ≤ ((N : ℝ) * Real.sqrt (m * N) + (N : ℝ) * δ * Real.sqrt I₀) / I₀ := hDiv1
        _ = (N : ℝ) * Real.sqrt (m * N) / I₀ + (N : ℝ) * δ * Real.sqrt I₀ / I₀ := by ring
        _ ≤ (N : ℝ) * Real.sqrt (m * N) / Real.sqrt I₀ + (N : ℝ) * δ / Real.sqrt I₀ := by
            rw [hEq3]; exact add_le_add hDiv2 le_rfl
        _ = (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by ring
    calc (Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀
        ≤ (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ +
            (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := add_le_add hTerm1 hTerm2
      _ = 2 * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by ring
  · refine (min_le_right _ _).trans ?_
    have hmN_le : (m : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    have h1_le : (1 : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    have hN_lt : (N : ℝ) < δ / Real.sqrt I₀ := (lt_div_iff₀ hSqrtIpos).mpr hCase
    calc (m * N + 1 : ℝ)
        ≤ 2 * ((N : ℝ) * (N : ℝ)) := by linarith
      _ ≤ 2 * (N : ℝ) * (δ / Real.sqrt I₀) := by nlinarith
      _ ≤ 2 * (N : ℝ) * ((Real.sqrt (m * N) + δ) / Real.sqrt I₀) := by gcongr; linarith
      _ = 2 * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by ring

/-- Equality of stacked trajectory Euclidean distance with product-indexed Euclidean distance. -/
lemma euclideanVecNorm_stackTraj_sub {d : ℕ} (N : ℕ) (f g : ℕ → Fin d → ℝ) :
    euclideanVecNorm (stackTraj N f - stackTraj N g) =
      ‖WithLp.toLp 2 (fun p : Fin N × Fin d ↦ f p.1.1 p.2 - g p.1.1 p.2)‖ := by
  simp only [euclideanVecNorm_def]
  have hsq : ‖WithLp.toLp 2 (stackTraj N f - stackTraj N g)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun p : Fin N × Fin d ↦ f p.1.1 p.2 - g p.1.1 p.2)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv]
    simp [Real.norm_eq_abs, sq_abs, stackTraj_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lemma 4 (`paper.tex:457-461`, `\label{lemmma: delta_d}`): high-probability clean trajectory
estimation bound $\|\hat{x}^d - x^d\|_2 \le \mathrm{estErrorBound}$ with probability at least
$1 - 4 \exp(-\delta^2)$. -/
theorem clean_trajectory_estimation_high_prob :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m N I₀ : ℕ} {lti : LTIMatrices n m} {ρ ε : ℝ},
        ExpStable lti.A 1 ρ → 0 < N → 0 < I₀ → m ≤ N →
        ∀ {uRollouts : Ω → Fin I₀ → ℕ → Fin m → ℝ}
          {wRollouts : Ω → Fin I₀ → ℕ → Fin n → ℝ}
          {xRollouts : Ω → Fin I₀ → ℕ → Fin n → ℝ},
          (∀ (k : Fin I₀) (t : Fin N) (j : Fin m), Measurable (fun ω ↦ uRollouts ω k t.1 j)) →
          (∀ (k : Fin I₀) (t : Fin N) (r : Fin n), Measurable (fun ω ↦ wRollouts ω k t.1 r)) →
          iIndepFun
            (fun idx : Fin I₀ × Fin N × Fin m ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P →
          (∀ (k : Fin I₀) (t : Fin N) (j : Fin m),
            (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0) →
          IndepFun
            (fun ω (idx : Fin I₀ × Fin N × Fin m) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
            (fun ω (idx : Fin I₀ × Fin N × Fin n) ↦ wRollouts ω idx.1 idx.2.1.1 idx.2.2) P →
          (∀ ω, ∀ k : Fin I₀, IsBoundedDisturbance (wRollouts ω k) ε) →
          (∀ ω, ∀ k : Fin I₀, xRollouts ω k 0 = 0) →
          (∀ ω, ∀ k : Fin I₀, ∀ t : ℕ,
            xRollouts ω k (t + 1) =
              lti.A *ᵥ xRollouts ω k t + lti.B *ᵥ uRollouts ω k t + wRollouts ω k t) →
          ∀ {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ},
            (∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) →
            xData 0 = 0 →
            IsCleanLTITrajectory lti.A lti.B (N + 1) uData xData →
            ∀ {δ : ℝ}, 0 < δ →
              P.real {ω | estErrorBound C₁ C₂ ρ ε ‖lti.B‖ m n N I₀ δ <
                euclideanVecNorm
                  (stackTraj N (estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
                    stackTraj N (fun t ↦ xData (t + 1)))} ≤
                4 * Real.exp (-δ ^ 2) := by
  have hLogPos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  let c₀ : ℝ := 2 * Real.sqrt (2 * Real.log 9 + 2); have hc₀ : 0 < c₀ := by positivity
  let K_hw : ℝ := 4096 * (2 * Real.log 9 + 2); have hKhw : 0 < K_hw := by positivity
  let C₁ : ℝ := c₀; let C₂ : ℝ := 8 * K_hw
  refine ⟨C₁, by positivity, C₂, by positivity, ?_⟩
  intro Ω _ P _ n m N I₀ lti ρ ε hA hN hI₀ hmN uRollouts wRollouts xRollouts
    huMeas hwMeas huIndep huRad huwIndep hwBound hx0 htraj uData xData huData hxData0 hxDataClean
    δ hδ
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hNPos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  let Φ : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ := blockToeplitzMarkov lti N
  let M₁ : Ω → Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ := fun ω ↦
    (I₀ : ℝ)⁻¹ •
      (stackedTrajAccW lti.A N I₀ (wRollouts ω) * (stackedTrajInputs N I₀ (uRollouts ω))ᵀ)
  let M₂ : Ω → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ := fun ω ↦
    (I₀ : ℝ)⁻¹ •
      (stackedTrajInputs N I₀ (uRollouts ω) * (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - 1
  let uVec : Fin N × Fin m → ℝ := fun p ↦ uData p.1.1 p.2
  have huVecNorm : ‖WithLp.toLp 2 uVec‖ ≤ 1 := by
    have hSq : ‖WithLp.toLp 2 uVec‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ t : Fin N, ∑ j : Fin m, (uData t.1 j) ^ 2
          = ∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 := Finset.sum_congr rfl fun t _ ↦ by
              rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        _ ≤ 1 := huData
    nlinarith [norm_nonneg (WithLp.toLp 2 uVec)]
  have herrBound : ∀ ω,
      euclideanVecNorm
        (stackTraj N (estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
          stackTraj N (fun t ↦ xData (t + 1))) ≤ ‖Φ‖ * ‖M₂ ω‖ + ‖M₁ ω‖ := by
    intro ω; rw [euclideanVecNorm_stackTraj_sub]
    have hX := stackedTrajStates_eq_mul_add lti N I₀ (hx0 ω) (htraj ω)
    have hdiffVec :
        (fun p : Fin N × Fin n ↦
          estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData p.1.1 p.2 -
            xData (p.1.1 + 1) p.2) = (Φ * M₂ ω + M₁ ω) *ᵥ uVec := by
      ext p; simp only [estimateCleanTrajectory_def, p.1.2, dite_true]
      have hxClean : xData (p.1.1 + 1) p.2 = (Φ *ᵥ uVec) p := by
        rw [hxDataClean.eq_controlTrajectory (Nat.succ_lt_succ p.1.2), hxData0,
          controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add]
        simp only [Φ, blockToeplitzMarkov, Matrix.of_apply, mulVec, dotProduct,
          Fintype.sum_prod_type, Finset.sum_apply, ite_mul, zero_mul, uVec]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [sum_fintype_comm]
        refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
        exact (sum_fin_ite_le_eq_range p.1.1 p.1.2
          (fun s ↦ (lti.A ^ (p.1.1 - s) * lti.B) p.2 y * uData s y)).symm
      rw [hxClean, hX]
      have hmat : (I₀ : ℝ)⁻¹ • ((Φ * stackedTrajInputs N I₀ (uRollouts ω) +
          stackedTrajAccW lti.A N I₀ (wRollouts ω)) * (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - Φ =
          Φ * M₂ ω + M₁ ω := by
        ext r c; simp only [M₁, M₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
        have hid : ∀ x : Fin N × Fin m, Φ r x * (if x = c then (1 : ℝ) else 0) =
            if x = c then Φ r c else 0 := fun x ↦ by split_ifs with h <;> simp [h]
        simp only [mul_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          hid, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        conv_lhs => rw [sum_fintype_comm]
        have hsumEq :
            (∑ x : Fin N × Fin m, ∑ x_1 : Fin I₀,
              (I₀ : ℝ)⁻¹ * (Φ r x * stackedTrajInputs N I₀ (uRollouts ω) x x_1 *
                (stackedTrajInputs N I₀ (uRollouts ω))ᵀ x_1 c)) =
            ∑ x : Fin N × Fin m, ∑ x_1 : Fin I₀,
              Φ r x * ((I₀ : ℝ)⁻¹ * stackedTrajInputs N I₀ (uRollouts ω) x x_1 *
                (stackedTrajInputs N I₀ (uRollouts ω))ᵀ x_1 c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsumEq, sub_add_eq_add_sub]; simp_rw [mul_assoc]
      have hvecEq :
          (((I₀ : ℝ)⁻¹ • (stackedTrajStates N I₀ (xRollouts ω) *
            (stackedTrajInputs N I₀ (uRollouts ω))ᵀ)) *ᵥ uVec) p - (Φ *ᵥ uVec) p =
          (((I₀ : ℝ)⁻¹ • (stackedTrajStates N I₀ (xRollouts ω) *
            (stackedTrajInputs N I₀ (uRollouts ω))ᵀ) - Φ) *ᵥ uVec) p := by simp [Matrix.sub_mulVec]
      rw [hX] at hvecEq; rw [hvecEq, hmat]
    rw [hdiffVec]
    calc ‖WithLp.toLp 2 ((Φ * M₂ ω + M₁ ω) *ᵥ uVec)‖
        ≤ ‖Φ * M₂ ω + M₁ ω‖ * ‖WithLp.toLp 2 uVec‖ := euclideanVecNorm_mulVec_general_le _ _
      _ ≤ ‖Φ * M₂ ω + M₁ ω‖ * 1 := mul_le_mul_of_nonneg_left huVecNorm (norm_nonneg _)
      _ ≤ ‖Φ * M₂ ω‖ + ‖M₁ ω‖ := (mul_one _).le.trans (norm_add_le _ _)
      _ ≤ ‖Φ‖ * ‖M₂ ω‖ + ‖M₁ ω‖ := add_le_add (Matrix.l2_opNorm_mul _ _) le_rfl
  let T₁ : ℝ := C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + δ) /
    ((1 - ρ) * Real.sqrt I₀)
  let T₂ : ℝ := C₂ * ‖lti.B‖ * (N : ℝ) * (Real.sqrt (m * N) + δ) / ((1 - ρ) * Real.sqrt I₀)
  have hTsum : estErrorBound C₁ C₂ ρ ε ‖lti.B‖ m n N I₀ δ = T₁ + T₂ := by
    dsimp [estErrorBound, T₁, T₂]; ring
  have hEventSub :
      {ω | estErrorBound C₁ C₂ ρ ε ‖lti.B‖ m n N I₀ δ <
        euclideanVecNorm
          (stackTraj N (estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
            stackTraj N (fun t ↦ xData (t + 1)))} ⊆
      {ω | T₁ < ‖M₁ ω‖} ∪ {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hle := herrBound ω; rw [hTsum] at hω; by_contra hnot; push Not at hnot; linarith
  have hTail1 : P.real {ω | T₁ < ‖M₁ ω‖} ≤ 2 * Real.exp (-δ ^ 2) := by
    have hεnn : 0 ≤ ε := (hwBound ω₀ ⟨0, hI₀⟩).1
    rcases eq_or_lt_of_le hεnn with rfl | hεpos
    · have hM1Zero : ∀ ω, M₁ ω = 0 := fun ω ↦ by
        ext p q; simp only [M₁, stackedTrajAccW, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
        have hw0 : accDisturbance lti.A (wRollouts ω k) p.1.1 = 0 := by
          have hnorm0 := euclideanVecNorm_accDisturbance_le hA (hwBound ω k) p.1.1
          rw [zero_div] at hnorm0; ext r
          have habs := abs_apply_le_euclideanVecNorm (accDisturbance lti.A (wRollouts ω k) p.1.1) r
          exact abs_eq_zero.mp (le_antisymm (habs.trans hnorm0) (abs_nonneg _))
        simp [hw0]
      have hempty : {ω | T₁ < ‖M₁ ω‖} = ∅ := by ext ω; simp [T₁, hM1Zero ω]
      rw [hempty, measureReal_empty]; positivity
    · let K₁ : ℝ := Real.sqrt N * ε / ((1 - ρ) * Real.sqrt I₀); have hK₁ : 0 < K₁ := by positivity
      have hConc := measureReal_l2_opNorm_ge_le_of_bilinear_subgaussian hK₁
        (fun x y hx hy ↦ hasSubgaussianMGF_bilinear_accW_mul_transpose
          hA hI₀ huMeas hwMeas huIndep huRad huwIndep hwBound x y hx hy) hδ
      have hThrLe : c₀ * K₁ * (Real.sqrt (Fintype.card (Fin N × Fin n)) +
            Real.sqrt (Fintype.card (Fin N × Fin m)) + δ) ≤ T₁ := by
        have hCard1 : (Fintype.card (Fin N × Fin n) : ℝ) = n * N := by
          simp [Fintype.card_prod, Nat.mul_comm]
        have hCard2 : (Fintype.card (Fin N × Fin m) : ℝ) = m * N := by
          simp [Fintype.card_prod, Nat.mul_comm]
        rw [hCard1, hCard2]; dsimp [T₁, C₁, K₁]; exact le_of_eq (by ring)
      exact (measureReal_mono (fun ω hω ↦ hThrLe.trans (le_of_lt hω))
        (measure_ne_top P _)).trans hConc
  have hTail2 : P.real {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖} ≤ 2 * Real.exp (-δ ^ 2) := by
    have hΦle : ‖Φ‖ ≤ ‖lti.B‖ / (1 - ρ) := blockToeplitzMarkov_opNorm_le_one_sub lti N hA
    rcases eq_or_lt_of_le (norm_nonneg lti.B) with hB0 | hBpos
    · have hΦ0 : ‖Φ‖ = 0 := le_antisymm (hΦle.trans (by simp [← hB0])) (norm_nonneg _)
      have hempty : {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖} = ∅ := by ext ω; simp [T₂, ← hB0, hΦ0]
      rw [hempty, measureReal_empty]; positivity
    · rcases Nat.eq_zero_or_pos m with rfl | hmPos
      · have hemptyM : IsEmpty (Fin N × Fin 0) := inferInstance
        have hM2Zero : ∀ ω, M₂ ω = 0 := fun ω ↦ Subsingleton.elim _ _
        have hempty : {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            hM2Zero ω, norm_zero, mul_zero]; dsimp [T₂]; positivity
        rw [hempty, measureReal_empty]; positivity
      · let s : ℝ := K_hw * ((Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀)
        have hHW := hansonWright_gram_sub_one_opNorm_tail hmPos hN hI₀ huMeas huIndep huRad hδ
        dsimp only at hHW
        have hSub2 : {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖} ⊆ {ω | 2 * s ≤ ‖M₂ ω‖} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
          by_contra hnot
          have hlt2s : ‖M₂ ω‖ < 2 * s := lt_of_not_ge hnot
          have hCap : ‖M₂ ω‖ ≤ (m * N + 1 : ℝ) :=
            gram_sub_one_opNorm_le hI₀ (uRollouts ω) fun k t j ↦ (huRad k t j).1 ω
          have h2Khw : 1 ≤ 2 * K_hw := by dsimp [K_hw]; linarith
          have hDivCap : ‖M₂ ω‖ / (2 * K_hw) ≤ (m * N + 1 : ℝ) :=
            (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h2Khw).trans_eq (div_one _)
              |>.trans hCap
          have hDiv2s : ‖M₂ ω‖ / (2 * K_hw) ≤
              (Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀ := by
            rw [show (Real.sqrt (m * N) + δ) / Real.sqrt I₀ + (m * N + δ ^ 2) / I₀ =
              (2 * s) / (2 * K_hw) by dsimp [s]; field_simp [hKhw.ne']]
            exact div_le_div_of_nonneg_right hlt2s.le (by positivity)
          have hDivMin := (le_min hDiv2s hDivCap).trans (min_hw_bound_le hmN hN hI₀ hδ)
          have hM2Le4 : ‖M₂ ω‖ ≤
              4 * K_hw * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by
            have h1 := mul_le_mul_of_nonneg_left hDivMin (by positivity : 0 ≤ 2 * K_hw)
            rw [show 2 * K_hw * (‖M₂ ω‖ / (2 * K_hw)) = ‖M₂ ω‖ by field_simp [hKhw.ne'],
              show 2 * K_hw * (2 * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀) =
                4 * K_hw * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ by ring] at h1
            exact h1
          have hM2Le : ‖M₂ ω‖ ≤ C₂ * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by
            refine hM2Le4.trans ?_
            have hnn : 0 ≤ 4 * K_hw * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ := by
              positivity
            rw [show C₂ * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀ =
              2 * (4 * K_hw * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀) by
                dsimp [C₂]; ring]
            linarith only [hnn]
          have hProdLe : ‖Φ‖ * ‖M₂ ω‖ ≤ T₂ := by
            calc ‖Φ‖ * ‖M₂ ω‖
                ≤ (‖lti.B‖ / (1 - ρ)) *
                    (C₂ * (N : ℝ) * (Real.sqrt (m * N) + δ) / Real.sqrt I₀) :=
                  mul_le_mul hΦle hM2Le (norm_nonneg _) (by positivity)
              _ = T₂ := by
                  dsimp [T₂]; rw [div_mul_div_comm, mul_comm (1 - ρ) (Real.sqrt I₀)]; ring
          linarith only [hω, hProdLe]
        exact (measureReal_mono hSub2 (measure_ne_top P _)).trans hHW
  calc P.real {ω | estErrorBound C₁ C₂ ρ ε ‖lti.B‖ m n N I₀ δ <
          euclideanVecNorm
            (stackTraj N (estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
              stackTraj N (fun t ↦ xData (t + 1)))}
      ≤ P.real ({ω | T₁ < ‖M₁ ω‖} ∪ {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖}) :=
        measureReal_mono hEventSub (measure_ne_top P _)
    _ ≤ P.real {ω | T₁ < ‖M₁ ω‖} + P.real {ω | T₂ < ‖Φ‖ * ‖M₂ ω‖} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-δ ^ 2) + 2 * Real.exp (-δ ^ 2) := add_le_add hTail1 hTail2
    _ = 4 * Real.exp (-δ ^ 2) := by ring

end CleanTrajectoryConcentration

end Papers.arxiv_2308_08138
