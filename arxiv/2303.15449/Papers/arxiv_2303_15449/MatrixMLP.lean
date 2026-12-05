module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, Ekin Akyurek, Yuyang Wang,
   "Backpropagation through Back Substitution with a Backslash", arXiv:2303.15449 (v2),
   https://arxiv.org/abs/2303.15449. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15449.MatrixOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Matrix Multi-Layer Perceptron Forward Pass and Operator Back Substitution

This module formalizes the matrix multi-layer perceptron forward pass, its layerwise Fréchet
differential, and the forward-mode and reverse-mode operator-composition identities from Table 2
row (iii), Section 5.3, and Section 5.4 of Edelman, Akyürek, and Wang, *Backpropagation through
Back Substitution with a Backslash* (`arXiv:2303.15449v2`), under standard Lean axioms. The
operator-matrix backslash theorem `∇J = Mᵀ ((I - L)ᵀ \ g)` and per-layer loss gradients are
proved in `Papers.arxiv_2303_15449.MatrixMLPBackprop`.

## Main Definitions

* `Papers.arxiv_2303_15449.LayerWeight`, `LayerBias`, `MatrixMlpState`, `MatrixMlpLayerParam`,
  `MatrixMlpParams` — Frobenius / `L²`-product Hilbert spaces of weights, biases, and activations.
* `Papers.arxiv_2303_15449.matrixMlpAct`, `matrixMlpPreAct`, `matrixMlpDelta`,
  `matrixMlpOutput`, `matrixMlpActAll` — the matrix neural network forward pass.
* `Papers.arxiv_2303_15449.matrixMlpSpineOp`, `matrixMlpOutSpineOp`, `matrixMlpBackSubst` —
  forward operator spine compositions and explicit reverse-mode operator back substitution.

## Main Results

* `hasFDerivAt_matrix_map`, `hasFDerivAt_matrix_mul_pair`, `hasFDerivAt_matrixLayer` — one-step
  matrix layer Fréchet differential.
* `adjoint_matrixMlpSpineOp_apply`, `forward_eq_reverse_weight_op`, `forward_eq_reverse_bias_op` —
  equivalence of forward-mode and reverse-mode operator formulas via transpose-dot reversal.
-/

public section

namespace Papers.arxiv_2303_15449

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section IndexAndCast

/-- The final layer index `N - 1` inside `Fin N` for a network of positive depth `N`. -/
def lastLayer (N : ℕ) [NeZero N] : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩

/-- Definitional expansion of `lastLayer`. -/
theorem lastLayer_def (N : ℕ) [NeZero N] :
    lastLayer N = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by rfl

/-- Underlying natural number value of `lastLayer N`. -/
@[simp] theorem lastLayer_val (N : ℕ) [NeZero N] : (lastLayer N).val = N - 1 := by rfl

/-- Every layer index in `Fin N` is at most `lastLayer N`. -/
theorem le_lastLayer {N : ℕ} [NeZero N] (i : Fin N) : i ≤ lastLayer N :=
  Nat.le_sub_one_of_lt i.isLt

/-- The successor of `lastLayer N` in `Fin (N + 1)` is `Fin.last N`. -/
@[simp] theorem lastLayer_succ (N : ℕ) [NeZero N] : (lastLayer N).succ = Fin.last N :=
  Fin.ext (Nat.sub_add_cancel NeZero.one_le)

/-- Frobenius linear isometry reindexing the row dimension of a real matrix along `m₁ = m₂`. -/
noncomputable def matRowCast {m₁ m₂ k : ℕ} (h : m₁ = m₂) :
    Matrix (Fin m₁) (Fin k) ℝ ≃ₗᵢ[ℝ] Matrix (Fin m₂) (Fin k) ℝ where
  toFun M := M.submatrix (Fin.cast h.symm) id
  invFun M := M.submatrix (Fin.cast h) id
  left_inv M := by ext r c; simp
  right_inv M := by ext r c; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' M := by
    have hsq : ‖M.submatrix (Fin.cast h.symm) id‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Fintype.sum_equiv (finCongr h.symm) _ _ fun r ↦ by simp [finCongr]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Definitional formula for `matRowCast`. -/
theorem matRowCast_def {m₁ m₂ k : ℕ} (h : m₁ = m₂) :
    (matRowCast (k := k) h : Matrix (Fin m₁) (Fin k) ℝ → Matrix (Fin m₂) (Fin k) ℝ) =
      fun M ↦ M.submatrix (Fin.cast h.symm) id := by rfl

/-- Entrywise evaluation of `matRowCast`. -/
@[simp] theorem matRowCast_apply {m₁ m₂ k : ℕ} (h : m₁ = m₂)
    (M : Matrix (Fin m₁) (Fin k) ℝ) (r : Fin m₂) (c : Fin k) :
    matRowCast h M r c = M (r.cast h.symm) c := by rfl

/-- Row casting along a self-equality is the identity. -/
@[simp] theorem matRowCast_self {m k : ℕ} (h : m = m) (M : Matrix (Fin m) (Fin k) ℝ) :
    matRowCast h M = M := by ext r c; simp

/-- Composing `matRowCast h` with `matRowCast h.symm` yields the original matrix. -/
@[simp] theorem matRowCast_matRowCast_symm {m₁ m₂ k : ℕ} (h : m₁ = m₂)
    (M : Matrix (Fin m₂) (Fin k) ℝ) :
    matRowCast h (matRowCast h.symm M) = M := by ext r c; simp

/-- `matRowCast` preserves the Frobenius inner product. -/
theorem matRowCast_inner {m₁ m₂ k : ℕ} (h : m₁ = m₂)
    (A B : Matrix (Fin m₁) (Fin k) ℝ) :
    ⟪matRowCast h A, matRowCast h B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Fintype.sum_equiv (finCongr h.symm) _ _ fun r ↦ by simp [finCongr]

/-- The Frobenius Hilbert-space adjoint of `matRowCast h` is `matRowCast h.symm`. -/
theorem adjoint_matRowCast {m₁ m₂ k : ℕ} (h : m₁ = m₂) :
    frobeniusAdjoint (matRowCast (k := k) h).toContinuousLinearMap =
      (matRowCast (k := k) h.symm).toContinuousLinearMap := by
  refine ((eq_frobeniusAdjoint_iff
    (matRowCast (k := k) h.symm).toContinuousLinearMap
    (matRowCast (k := k) h).toContinuousLinearMap).2 fun Y X ↦ ?_).symm
  change ⟪matRowCast h.symm X, Y⟫_ℝ = ⟪X, matRowCast h Y⟫_ℝ
  simpa only [matRowCast_matRowCast_symm] using
    (matRowCast_inner (k := k) h (matRowCast h.symm X) Y).symm

private theorem frobeniusAdjoint_comp_apply {m n p q r s : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    (A : Matrix p q ℝ →L[ℝ] Matrix r s ℝ) (B : Matrix m n ℝ →L[ℝ] Matrix p q ℝ)
    (X : Matrix r s ℝ) :
    frobeniusAdjoint (A.comp B) X = frobeniusAdjoint B (frobeniusAdjoint A X) :=
  congrArg (fun T : Matrix r s ℝ →L[ℝ] Matrix m n ℝ ↦ T X) (frobeniusAdjoint_comp A B)

private theorem adjoint_leftMulOp_apply {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (G : Matrix p n ℝ) :
    frobeniusAdjoint (leftMulOp (n := n) A) G = leftMulOp Aᵀ G :=
  congrArg (fun T : Matrix p n ℝ →L[ℝ] Matrix m n ℝ ↦ T G) (adjoint_leftMulOp A)

private theorem adjoint_rightMulOp_apply {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (B : Matrix n p ℝ) (G : Matrix m p ℝ) :
    frobeniusAdjoint (rightMulOp (m := m) B) G = rightMulOp Bᵀ G :=
  congrArg (fun T : Matrix m p ℝ →L[ℝ] Matrix m n ℝ ↦ T G) (adjoint_rightMulOp B)

private theorem adjoint_hadamardOp_apply {m n : Type*} [Fintype m] [Fintype n]
    (M G : Matrix m n ℝ) :
    frobeniusAdjoint (hadamardOp M) G = hadamardOp M G :=
  congrArg (fun T : Matrix m n ℝ →L[ℝ] Matrix m n ℝ ↦ T G) (adjoint_hadamardOp M)

private theorem hasFDerivAt_congr_deriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f L₁ x) (hL : L₁ = L₂) : HasFDerivAt f L₂ x :=
  hL ▸ hf

end IndexAndCast

section ForwardPass

variable {N : ℕ} (d : Fin (N + 1) → ℕ) (k : ℕ)

/-- Weight matrix space for layer `i` of a matrix MLP with layer widths `d`. -/
abbrev LayerWeight (i : Fin N) := Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ

/-- Bias matrix space for layer `i` of a matrix MLP with widths `d` and batch size `k`. -/
abbrev LayerBias (i : Fin N) := Matrix (Fin (d i.succ)) (Fin k) ℝ

/-- Stacked post-activation state space `X_1, …, X_N` with the `L²` Frobenius inner product. -/
abbrev MatrixMlpState := PiLp 2 (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)

/-- Per-layer parameter space `(W_i, B_i)` with the `L²` Frobenius inner product. -/
abbrev MatrixMlpLayerParam (i : Fin N) := WithLp 2 (LayerWeight d i × LayerBias d k i)

/-- Full parameter space `{(W_i, B_i)}_{i=0}^{N-1}` with the `L²` Frobenius inner product. -/
abbrev MatrixMlpParams := PiLp 2 (MatrixMlpLayerParam d k)

/-- Scoped topological add-group instance on `MatrixMlpState d k`. -/
scoped instance instIsTopologicalAddGroupMatrixMlpState :
    IsTopologicalAddGroup (MatrixMlpState d k) :=
  (PiLp.seminormedAddCommGroup 2 _).toIsTopologicalAddGroup

/-- Scoped continuous scalar multiplication on `MatrixMlpState d k`. -/
scoped instance instContinuousSMulMatrixMlpState : ContinuousSMul ℝ (MatrixMlpState d k) :=
  @IsBoundedSMul.continuousSMul ℝ (MatrixMlpState d k) _
    (PiLp.seminormedAddCommGroup 2 _).toPseudoMetricSpace _ _ _ (PiLp.instIsBoundedSMul 2 ℝ _)

/-- Scoped topological add-group instance on `MatrixMlpParams d k`. -/
scoped instance instIsTopologicalAddGroupMatrixMlpParams :
    IsTopologicalAddGroup (MatrixMlpParams d k) :=
  (PiLp.seminormedAddCommGroup 2 _).toIsTopologicalAddGroup

/-- Scoped continuous scalar multiplication on `MatrixMlpParams d k`. -/
scoped instance instContinuousSMulMatrixMlpParams : ContinuousSMul ℝ (MatrixMlpParams d k) :=
  @IsBoundedSMul.continuousSMul ℝ (MatrixMlpParams d k) _
    (PiLp.seminormedAddCommGroup 2 _).toPseudoMetricSpace _ _ _ (PiLp.instIsBoundedSMul 2 ℝ _)

variable {d k}
variable (h h' : Fin N → ℝ → ℝ) (X₀ : Matrix (Fin (d 0)) (Fin k) ℝ) (params : MatrixMlpParams d k)

/-- Forward-pass activations `X_0, X_1, …, X_N` of a depth-`N` matrix neural network. -/
def matrixMlpAct : (i : Fin (N + 1)) → Matrix (Fin (d i)) (Fin k) ℝ :=
  Fin.induction X₀ (fun i prev ↦ ((params i).fst * prev + (params i).snd).map (h i))

/-- Definitional expansion of `matrixMlpAct`. -/
theorem matrixMlpAct_def :
    matrixMlpAct h X₀ params =
      Fin.induction X₀ (fun i prev ↦ ((params i).fst * prev + (params i).snd).map (h i)) := by rfl

/-- Base layer activation equals the input matrix `X₀`. -/
@[simp] theorem matrixMlpAct_zero : matrixMlpAct h X₀ params 0 = X₀ := Fin.induction_zero _ _

/-- Recursive step of the forward pass: `X_{i+1} = h_i(W_i X_i + B_i)`. -/
@[simp] theorem matrixMlpAct_succ (i : Fin N) :
    matrixMlpAct h X₀ params i.succ =
      ((params i).fst * matrixMlpAct h X₀ params i.castSucc + (params i).snd).map (h i) :=
  Fin.induction_succ _ _ i

/-- Layer `i` pre-activation matrix `Z_i = W_i X_i + B_i`. -/
def matrixMlpPreAct (i : Fin N) : Matrix (Fin (d i.succ)) (Fin k) ℝ :=
  (params i).fst * matrixMlpAct h X₀ params i.castSucc + (params i).snd

/-- Definitional expansion of `matrixMlpPreAct`. -/
theorem matrixMlpPreAct_def :
    matrixMlpPreAct h X₀ params =
      fun i ↦ (params i).fst * matrixMlpAct h X₀ params i.castSucc + (params i).snd := by rfl

/-- Evaluation of `matrixMlpPreAct` at layer `i`. -/
@[simp] theorem matrixMlpPreAct_apply (i : Fin N) :
    matrixMlpPreAct h X₀ params i =
      (params i).fst * matrixMlpAct h X₀ params i.castSucc + (params i).snd := by rfl

/-- Entrywise derivative matrix `Δ_i = h_i'(W_i X_i + B_i)` at layer `i`. -/
def matrixMlpDelta (i : Fin N) : Matrix (Fin (d i.succ)) (Fin k) ℝ :=
  (matrixMlpPreAct h X₀ params i).map (h' i)

/-- Definitional expansion of `matrixMlpDelta`. -/
theorem matrixMlpDelta_def :
    matrixMlpDelta h h' X₀ params = fun i ↦ (matrixMlpPreAct h X₀ params i).map (h' i) := by rfl

/-- Evaluation of `matrixMlpDelta` at layer `i`. -/
@[simp] theorem matrixMlpDelta_apply (i : Fin N) :
    matrixMlpDelta h h' X₀ params i = (matrixMlpPreAct h X₀ params i).map (h' i) := by rfl

/-- Final output matrix `X_N` of the matrix MLP. -/
def matrixMlpOutput : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ :=
  matrixMlpAct h X₀ params (Fin.last N)

/-- Definitional expansion of `matrixMlpOutput`. -/
theorem matrixMlpOutput_def :
    matrixMlpOutput h X₀ = fun p ↦ matrixMlpAct h X₀ p (Fin.last N) := by rfl

/-- Evaluation of `matrixMlpOutput` at `params`. -/
@[simp] theorem matrixMlpOutput_apply :
    matrixMlpOutput h X₀ params = matrixMlpAct h X₀ params (Fin.last N) := by rfl

/-- Stacked post-activation vector `(X_1, …, X_N) ∈ MatrixMlpState d k`. -/
def matrixMlpActAll : MatrixMlpState d k :=
  WithLp.toLp 2 fun i : Fin N ↦ matrixMlpAct h X₀ params i.succ

/-- Definitional expansion of `matrixMlpActAll`. -/
theorem matrixMlpActAll_def :
    matrixMlpActAll h X₀ =
      fun p ↦ WithLp.toLp 2 fun i : Fin N ↦ matrixMlpAct h X₀ p i.succ := by rfl

/-- Coordinate evaluation of `matrixMlpActAll`. -/
@[simp] theorem matrixMlpActAll_apply (i : Fin N) :
    matrixMlpActAll h X₀ params i = matrixMlpAct h X₀ params i.succ := by rfl

end ForwardPass

section OneStepDifferential

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

private noncomputable def entryCLM (r : m) (c : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Y ↦ Y r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun Y ↦ by
      change ‖Y r c‖ ≤ 1 * ‖Y‖
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm Y r c

private theorem sum_single_entry [DecidableEq m] [DecidableEq n] (f : m → n → ℝ) (r₀ : m)
    (c₀ : n) :
    (∑ r : m, ∑ c : n, f r c • Matrix.single r c (1 : ℝ)) r₀ c₀ = f r₀ c₀ := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r₀, Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [hc]
  · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
  · intro r _ hr; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro hmem; exact absurd (Finset.mem_univ r₀) hmem

/-- Entrywise application of a differentiable scalar function `h : ℝ → ℝ` to a real matrix has
Fréchet derivative `hadamardOp (Z.map h')` at `Z`. -/
theorem hasFDerivAt_matrix_map {h h' : ℝ → ℝ} {Z : Matrix m n ℝ}
    (hh : ∀ r c, HasDerivAt h (h' (Z r c)) (Z r c)) :
    HasFDerivAt (fun Y : Matrix m n ℝ ↦ Y.map h) (hadamardOp (Z.map h')) Z := by
  classical
  have hsum :
      HasFDerivAt (fun Y : Matrix m n ℝ ↦ ∑ r : m, ∑ c : n, h (Y r c) • Matrix.single r c (1 : ℝ))
        (∑ r : m, ∑ c : n, (h' (Z r c) • entryCLM r c).smulRight (Matrix.single r c (1 : ℝ))) Z :=
    HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun c _ ↦
      ((hh r c).comp_hasFDerivAt Z (entryCLM r c).hasFDerivAt).smul_const
        (Matrix.single r c (1 : ℝ))
  have hfun :
      (fun Y : Matrix m n ℝ ↦ ∑ r : m, ∑ c : n, h (Y r c) • Matrix.single r c (1 : ℝ)) =
        fun Y : Matrix m n ℝ ↦ Y.map h :=
    funext fun Y ↦ Matrix.ext fun r₀ c₀ ↦ sum_single_entry (fun r c ↦ h (Y r c)) r₀ c₀
  have hderiv :
      (∑ r : m, ∑ c : n, (h' (Z r c) • entryCLM r c).smulRight (Matrix.single r c (1 : ℝ))) =
        hadamardOp (Z.map h') :=
    ContinuousLinearMap.ext fun dY ↦ Matrix.ext fun r₀ c₀ ↦ by
      have h1 :
          ((∑ r : m, ∑ c : n, (h' (Z r c) • entryCLM r c).smulRight (Matrix.single r c (1 : ℝ)))
            dY) r₀ c₀ =
          (∑ r : m, ∑ c : n, (h' (Z r c) * dY r c) • Matrix.single r c (1 : ℝ)) r₀ c₀ := by
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
        rfl
      rw [h1, sum_single_entry, hadamardOp_apply]
      rfl
  rw [hfun] at hsum
  exact hasFDerivAt_congr_deriv hsum hderiv

/-- Matrix multiplication `(W, X) ↦ W * X` is Fréchet differentiable at `(W, X)` with differential
`(dW, dX) ↦ rightMulOp X dW + leftMulOp W dX`. -/
theorem hasFDerivAt_matrix_mul_pair (W : Matrix m n ℝ) (X : Matrix n p ℝ) :
    HasFDerivAt (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2)
      ((rightMulOp X).comp (ContinuousLinearMap.fst ℝ (Matrix m n ℝ) (Matrix n p ℝ)) +
        (leftMulOp W).comp (ContinuousLinearMap.snd ℝ (Matrix m n ℝ) (Matrix n p ℝ)))
      (W, X) := by
  have hB : IsBoundedBilinearMap ℝ (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
    { add_left := Matrix.add_mul
      smul_left := fun r A B ↦ Matrix.smul_mul r A B
      add_right := Matrix.mul_add
      smul_right := fun r A B ↦ Matrix.mul_smul A r B
      bound := ⟨1, zero_lt_one, fun A B ↦ by
        simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩ }
  exact hasFDerivAt_congr_deriv (hB.hasFDerivAt (W, X)) <|
    ContinuousLinearMap.ext fun q ↦ Matrix.ext fun r c ↦ by
      change (W * q.2 + q.1 * X) r c = (rightMulOp X q.1 + leftMulOp W q.2) r c
      rw [rightMulOp_apply, leftMulOp_apply]
      simp only [Matrix.add_apply]
      exact add_comm _ _

/-- One-step matrix layer Fréchet differential: for `Δ = (W * X + B).map h'`, the map
`(W, B, X) ↦ (W * X + B).map h` has differential sending `(dW, dB, dX)` to
`hadamardOp Δ (rightMulOp X dW) + hadamardOp Δ dB + hadamardOp Δ (leftMulOp W dX)`. -/
theorem hasFDerivAt_matrixLayer {h h' : ℝ → ℝ}
    (W : Matrix m n ℝ) (B : Matrix m p ℝ) (X : Matrix n p ℝ)
    (hh : ∀ r c, HasDerivAt h (h' ((W * X + B) r c)) ((W * X + B) r c)) :
    let Δ : Matrix m p ℝ := (W * X + B).map h'
    let pW := ContinuousLinearMap.fst ℝ (Matrix m n ℝ) (Matrix m p ℝ × Matrix n p ℝ)
    let pBX := ContinuousLinearMap.snd ℝ (Matrix m n ℝ) (Matrix m p ℝ × Matrix n p ℝ)
    let pB := (ContinuousLinearMap.fst ℝ (Matrix m p ℝ) (Matrix n p ℝ)).comp pBX
    let pX := (ContinuousLinearMap.snd ℝ (Matrix m p ℝ) (Matrix n p ℝ)).comp pBX
    HasFDerivAt
      (fun t : Matrix m n ℝ × Matrix m p ℝ × Matrix n p ℝ ↦ (t.1 * t.2.2 + t.2.1).map h)
      (((hadamardOp Δ).comp ((rightMulOp X).comp pW)) +
        ((hadamardOp Δ).comp pB) +
        ((hadamardOp Δ).comp ((leftMulOp W).comp pX)))
      (W, B, X) := by
  intro Δ pW pBX pB pX
  have hWX_comp := (hasFDerivAt_matrix_mul_pair W X).comp (W, B, X)
    (pW.hasFDerivAt.prodMk pX.hasFDerivAt)
  have hWX : HasFDerivAt
      (fun t : Matrix m n ℝ × Matrix m p ℝ × Matrix n p ℝ ↦ t.1 * t.2.2)
      ((rightMulOp X).comp pW + (leftMulOp W).comp pX) (W, B, X) :=
    hasFDerivAt_congr_deriv hWX_comp
      (ContinuousLinearMap.ext fun t ↦ Matrix.ext fun r c ↦ rfl)
  have hpre : HasFDerivAt
      (fun t : Matrix m n ℝ × Matrix m p ℝ × Matrix n p ℝ ↦ t.1 * t.2.2 + t.2.1)
      ((rightMulOp X).comp pW + (leftMulOp W).comp pX + pB) (W, B, X) :=
    hWX.add pB.hasFDerivAt
  have hfull := (hasFDerivAt_matrix_map hh).comp (W, B, X) hpre
  exact hasFDerivAt_congr_deriv hfull <|
    ContinuousLinearMap.ext fun t ↦ Matrix.ext fun r c ↦ by
      change (hadamardOp Δ (rightMulOp X t.1 + leftMulOp W t.2.2 + t.2.1)) r c =
        (hadamardOp Δ (rightMulOp X t.1) + hadamardOp Δ t.2.1 +
          hadamardOp Δ (leftMulOp W t.2.2)) r c
      simp only [hadamardOp_apply, rightMulOp_apply, leftMulOp_apply, Matrix.hadamard_apply,
        Matrix.add_apply]
      ring

end OneStepDifferential

section SpineAndBackSubst

variable {N : ℕ} {d : Fin (N + 1) → ℕ} {k : ℕ}
variable (h h' : Fin N → ℝ → ℝ) (X₀ : Matrix (Fin (d 0)) (Fin k) ℝ) (params : MatrixMlpParams d k)

/-- Forward spine composition operator propagating a perturbation from layer `i` to layer `j`
(`i ≤ j`): `(Δ_j)_H ∘ (W_j)_L ∘ ⋯ ∘ (Δ_{i+1})_H ∘ (W_{i+1})_L`. -/
noncomputable def matrixMlpSpineOp (i j : Fin N) (hij : i ≤ j) :
    Matrix (Fin (d i.succ)) (Fin k) ℝ →L[ℝ] Matrix (Fin (d j.succ)) (Fin k) ℝ :=
  if heq : i = j then
    (matRowCast (congrArg (fun a : Fin N ↦ d a.succ) heq)).toContinuousLinearMap
  else
    let jPrev : Fin N := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦
      heq (Fin.ext ((Nat.eq_zero_of_le_zero (h0 ▸ hij)).trans h0.symm))
    have hle' : i ≤ jPrev := by
      change i.val ≤ j.val - 1
      have hlt : i.val < j.val := lt_of_le_of_ne hij (fun hne ↦ heq (Fin.ext hne))
      omega
    have hcast : d jPrev.succ = d j.castSucc := congrArg d (Fin.ext (Nat.sub_add_cancel hjpos))
    ((hadamardOp (matrixMlpDelta h h' X₀ params j)).comp (leftMulOp (params j).fst)).comp
      ((matRowCast hcast).toContinuousLinearMap.comp (matrixMlpSpineOp i jPrev hle'))
termination_by j.val
decreasing_by exact Nat.sub_lt hjpos zero_lt_one

/-- The forward spine operator from layer `i` to itself is the identity operator. -/
@[simp] theorem matrixMlpSpineOp_self (i : Fin N) :
    matrixMlpSpineOp h h' X₀ params i i (le_refl i) =
      ContinuousLinearMap.id ℝ (Matrix (Fin (d i.succ)) (Fin k) ℝ) := by
  rw [matrixMlpSpineOp]; ext X r c; simp

/-- Stepping the target layer of `matrixMlpSpineOp` forward from `j` to `j + 1`. -/
@[simp] theorem matrixMlpSpineOp_step (i j : Fin N) (hij : i ≤ j) (hj : j.val + 1 < N) :
    matrixMlpSpineOp h h' X₀ params i ⟨j.val + 1, hj⟩ (hij.trans (Nat.le_succ j.val)) =
      ((hadamardOp (matrixMlpDelta h h' X₀ params ⟨j.val + 1, hj⟩)).comp
        (leftMulOp (params ⟨j.val + 1, hj⟩).fst)).comp
        (matrixMlpSpineOp h h' X₀ params i j hij) := by
  have hne : i ≠ ⟨j.val + 1, hj⟩ := fun heq ↦ by
    have h1 : i.val = j.val + 1 := congrArg Fin.val heq
    have h2 : i.val ≤ j.val := hij
    omega
  rw [matrixMlpSpineOp]
  split_ifs with hc
  · exact absurd hc hne
  · ext X r c
    change ((hadamardOp (matrixMlpDelta h h' X₀ params ⟨j.val + 1, hj⟩))
      ((leftMulOp (params ⟨j.val + 1, hj⟩).fst)
        (matRowCast (rfl : d j.succ = d (⟨j.val + 1, hj⟩ : Fin N).castSucc)
          (matrixMlpSpineOp h h' X₀ params i j hij X)))) r c = _
    rw [matRowCast_self]; rfl

/-- Peeling off the first step on the left of `matrixMlpSpineOp` when `i < j`. -/
theorem matrixMlpSpineOp_step_left (i j : Fin N) (hij : i < j) :
    let i' : Fin N := ⟨i.val + 1, Nat.lt_of_le_of_lt hij j.isLt⟩
    matrixMlpSpineOp h h' X₀ params i j (le_of_lt hij) =
      (matrixMlpSpineOp h h' X₀ params i' j hij).comp
        ((hadamardOp (matrixMlpDelta h h' X₀ params i')).comp (leftMulOp (params i').fst)) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact absurd hij (Nat.not_lt_zero i.val)
  | succ n ih =>
    intro i'
    by_cases hni : i.val = n
    · have hij_eq : i = ⟨n, Nat.lt_of_succ_lt hm⟩ := Fin.ext hni
      subst hij_eq
      have hstep := matrixMlpSpineOp_step h h' X₀ params ⟨n, Nat.lt_of_succ_lt hm⟩
        ⟨n, Nat.lt_of_succ_lt hm⟩ (le_refl _) hm
      rw [matrixMlpSpineOp_self, ContinuousLinearMap.comp_id] at hstep
      have hself' : matrixMlpSpineOp h h' X₀ params i' ⟨n + 1, hm⟩ hij =
          ContinuousLinearMap.id ℝ _ := matrixMlpSpineOp_self h h' X₀ params i'
      rw [hstep, hself', ContinuousLinearMap.id_comp]
    · have hlt : i < (⟨n, Nat.lt_of_succ_lt hm⟩ : Fin N) :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hij) hni
      rw [matrixMlpSpineOp_step h h' X₀ params i ⟨n, Nat.lt_of_succ_lt hm⟩ (le_of_lt hlt) hm,
        ih (Nat.lt_of_succ_lt hm) hlt, ← ContinuousLinearMap.comp_assoc,
        ← matrixMlpSpineOp_step h h' X₀ params i' ⟨n, Nat.lt_of_succ_lt hm⟩ hlt hm]

/-- Forward spine operator from layer `i` to the network output space `Matrix (Fin (d (last N)))`.
-/
noncomputable def matrixMlpOutSpineOp [NeZero N] (i : Fin N) :
    Matrix (Fin (d i.succ)) (Fin k) ℝ →L[ℝ] Matrix (Fin (d (Fin.last N))) (Fin k) ℝ :=
  (matRowCast (congrArg d (lastLayer_succ N))).toContinuousLinearMap.comp
    (matrixMlpSpineOp h h' X₀ params i (lastLayer N) (le_lastLayer i))

/-- Definitional expansion of `matrixMlpOutSpineOp`. -/
theorem matrixMlpOutSpineOp_def [NeZero N] (i : Fin N) :
    matrixMlpOutSpineOp h h' X₀ params i =
      (matRowCast (congrArg d (lastLayer_succ N))).toContinuousLinearMap.comp
        (matrixMlpSpineOp h h' X₀ params i (lastLayer N) (le_lastLayer i)) := by rfl

/-- Evaluation of `matrixMlpOutSpineOp`. -/
@[simp] theorem matrixMlpOutSpineOp_apply [NeZero N] (i : Fin N)
    (X : Matrix (Fin (d i.succ)) (Fin k) ℝ) :
    matrixMlpOutSpineOp h h' X₀ params i X =
      matRowCast (congrArg d (lastLayer_succ N))
        (matrixMlpSpineOp h h' X₀ params i (lastLayer N) (le_lastLayer i) X) := by rfl

private noncomputable def matrixMlpBackSubstAt [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    Matrix (Fin (d i.succ)) (Fin k) ℝ :=
  if hi : i.val + 1 < N then
    let i' : Fin N := ⟨i.val + 1, hi⟩
    leftMulOp (params i').fstᵀ
      (hadamardOp (matrixMlpDelta h h' X₀ params i') (matrixMlpBackSubstAt G i'))
  else
    have hlast : Fin.last N = i.succ := Fin.ext (by
      have hpos : 0 < N := NeZero.pos N
      have hlt : i.val < N := i.isLt
      simp only [Fin.val_last, Fin.val_succ]; omega)
    matRowCast (congrArg d hlast) G
termination_by N - 1 - i.val
decreasing_by omega

/-- Explicit reverse-mode operator back substitution `Λ = (I - L)† \ g` computed downward from
the final layer `N - 1` to layer `0`. -/
noncomputable def matrixMlpBackSubst [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) : MatrixMlpState d k :=
  WithLp.toLp 2 (matrixMlpBackSubstAt h h' X₀ params G)

/-- Terminal boundary condition of operator back substitution at the last layer. -/
@[simp] theorem matrixMlpBackSubst_last [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) :
    matrixMlpBackSubst h h' X₀ params G (lastLayer N) =
      matRowCast (congrArg d (lastLayer_succ N).symm) G := by
  change matrixMlpBackSubstAt h h' X₀ params G (lastLayer N) = _
  rw [matrixMlpBackSubstAt]
  split_ifs with hc
  · have hpos : 0 < N := NeZero.pos N
    simp only [lastLayer_val] at hc; omega
  · rfl

/-- Downward recurrence of operator back substitution:
`Λ_i = (W_{i+1}ᵀ)_L ((Δ_{i+1})_H Λ_{i+1})`. -/
theorem matrixMlpBackSubst_step [NeZero N] (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ)
    (i : Fin N) (hi : i.val + 1 < N) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    matrixMlpBackSubst h h' X₀ params G i =
      leftMulOp (params i').fstᵀ
        (hadamardOp (matrixMlpDelta h h' X₀ params i')
          (matrixMlpBackSubst h h' X₀ params G i')) := by
  intro i'
  change matrixMlpBackSubstAt h h' X₀ params G i = _
  rw [matrixMlpBackSubstAt]
  split_ifs
  rfl

/-- Adjoint of `matrixMlpSpineOp` applied to the terminal gradient equals the reverse-mode
back-substitution state `matrixMlpBackSubst`. -/
theorem adjoint_matrixMlpSpineOp_apply [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    frobeniusAdjoint
        (matrixMlpSpineOp h h' X₀ params i (lastLayer N) (le_lastLayer i))
        (matRowCast (congrArg d (lastLayer_succ N).symm) G) =
      matrixMlpBackSubst h h' X₀ params G i := by
  suffices ∀ (r : ℕ) (i : Fin N), N - 1 - i.val = r →
      frobeniusAdjoint
          (matrixMlpSpineOp h h' X₀ params i (lastLayer N) (le_lastLayer i))
          (matRowCast (congrArg d (lastLayer_succ N).symm) G) =
        matrixMlpBackSubst h h' X₀ params G i from this (N - 1 - i.val) i rfl
  intro r
  induction r with
  | zero =>
    intro i hr
    have hi : i = lastLayer N := Fin.ext (by
      have hpos : 0 < N := NeZero.pos N
      have hlt : i.val < N := i.isLt
      simp only [lastLayer_val]; omega)
    subst hi
    have hself := matrixMlpSpineOp_self h h' X₀ params (lastLayer N)
    have h1 : frobeniusAdjoint
          (matrixMlpSpineOp h h' X₀ params (lastLayer N) (lastLayer N) (le_lastLayer _)) =
        ContinuousLinearMap.id ℝ _ :=
      (congrArg frobeniusAdjoint hself).trans frobeniusAdjoint_id
    exact (congrArg (fun T : _ →L[ℝ] _ ↦ T _) h1).trans
      (matrixMlpBackSubst_last h h' X₀ params G).symm
  | succ r ih =>
    intro i hr
    have hlt : i < lastLayer N := by change i.val < N - 1; omega
    have hi' : i.val + 1 < N := Nat.lt_of_le_of_lt hlt (lastLayer N).isLt
    let i' : Fin N := ⟨i.val + 1, hi'⟩
    have hr' : N - 1 - i'.val = r := by simp only [i']; omega
    let G' := matRowCast (congrArg d (lastLayer_succ N).symm) G
    have h1 := congrArg (fun T : _ →L[ℝ] _ ↦ frobeniusAdjoint T G')
      (matrixMlpSpineOp_step_left h h' X₀ params i (lastLayer N) hlt)
    exact h1.trans <| (frobeniusAdjoint_comp_apply _ _ G').trans <|
      (frobeniusAdjoint_comp_apply _ _ _).trans <| (adjoint_leftMulOp_apply _ _).trans <|
        (congrArg _ ((adjoint_hadamardOp_apply _ _).trans (congrArg _ (ih i' hr')))).trans
          (matrixMlpBackSubst_step h h' X₀ params G i hi').symm

/-- Adjoint of `matrixMlpOutSpineOp` applied directly to `G` yields `matrixMlpBackSubst`. -/
theorem adjoint_matrixMlpOutSpineOp_apply [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    frobeniusAdjoint (matrixMlpOutSpineOp h h' X₀ params i) G =
      matrixMlpBackSubst h h' X₀ params G i := by
  have h1 := frobeniusAdjoint_comp_apply
    (matRowCast (k := k) (congrArg d (lastLayer_succ N))).toContinuousLinearMap
    (matrixMlpSpineOp h h' X₀ params i (lastLayer N) (le_lastLayer i)) G
  have h2 := congrArg (fun T : _ →L[ℝ] _ ↦ T G)
    (adjoint_matRowCast (k := k) (congrArg d (lastLayer_succ N)))
  exact h1.trans <| (congrArg _ h2).trans (adjoint_matrixMlpSpineOp_apply h h' X₀ params G i)

/-- Forward-mode equals reverse-mode operator identity for layer weight `W_i`. -/
theorem forward_eq_reverse_weight_op [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    (transposeDotOp G).comp
        ((matrixMlpOutSpineOp h h' X₀ params i).comp
          ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp
            (rightMulOp (matrixMlpAct h X₀ params i.castSucc)))) =
      transposeDotOp
        (rightMulOp (matrixMlpAct h X₀ params i.castSucc)ᵀ
          (hadamardOp (matrixMlpDelta h h' X₀ params i)
            (matrixMlpBackSubst h h' X₀ params G i))) := by
  rw [← transposeDotOp_adjoint_eq_comp]
  exact congrArg transposeDotOp <|
    (frobeniusAdjoint_comp_apply _ _ G).trans <| (frobeniusAdjoint_comp_apply _ _ _).trans <|
      (adjoint_rightMulOp_apply _ _).trans <|
        congrArg _ ((adjoint_hadamardOp_apply _ _).trans
          (congrArg _ (adjoint_matrixMlpOutSpineOp_apply h h' X₀ params G i)))

/-- Forward-mode equals reverse-mode operator identity for layer bias `B_i`. -/
theorem forward_eq_reverse_bias_op [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    (transposeDotOp G).comp
        ((matrixMlpOutSpineOp h h' X₀ params i).comp
          (hadamardOp (matrixMlpDelta h h' X₀ params i))) =
      transposeDotOp
        (hadamardOp (matrixMlpDelta h h' X₀ params i)
          (matrixMlpBackSubst h h' X₀ params G i)) := by
  rw [← transposeDotOp_adjoint_eq_comp]
  exact congrArg transposeDotOp <|
    (frobeniusAdjoint_comp_apply _ _ G).trans <| (adjoint_hadamardOp_apply _ _).trans <|
      congrArg _ (adjoint_matrixMlpOutSpineOp_apply h h' X₀ params G i)

end SpineAndBackSubst

end Papers.arxiv_2303_15449
