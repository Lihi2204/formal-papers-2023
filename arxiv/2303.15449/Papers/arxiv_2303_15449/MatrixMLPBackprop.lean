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

public import Papers.arxiv_2303_15449.MatrixMLP
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Operator-Matrix Backslash Backpropagation for Matrix MLPs

This module proves the showcase operator-matrix backslash gradient theorem
`∇J = Mᵀ ((I - L)ᵀ \ g)` and its layerwise weight and bias backpropagation specializations from the
Preface, Sections 5.3–5.4, and Algorithm 5.2 of Edelman, Akyürek, and Wang,
*Backpropagation through Back Substitution with a Backslash* (`arXiv:2303.15449v2`), under standard
Lean axioms.

## Main Definitions

* `Papers.arxiv_2303_15449.matrixMlpLOp`, `matrixMlpMOp`, `matrixMlpSinkVec` — the strictly
  lower-triangular layer-transition operator `L`, the block-diagonal parameter operator `M`, and
  the sink gradient vector `g`.
* `Papers.arxiv_2303_15449.stateAdjoint`, `paramStateAdjoint` — Frobenius Hilbert-space
  adjoints on stacked state and parameter-to-state operators constructed from
  `ContinuousLinearMap.adjoint` on `Matrix.frobeniusInnerProductSpace`.
* `Papers.arxiv_2303_15449.updateWeight`, `updateBias` — single-layer parameter update maps.

## Main Results

* `adjoint_matrixMlpLOp_apply`, `adjoint_matrixMlpMOp_apply`, `matrixMlpLOp_pow_eq_zero`,
  `adjoint_matrixMlpLOp_pow_eq_zero`, `one_sub_adjoint_matrixMlpLOp_backSubst`,
  `one_sub_adjoint_matrixMlpLOp_eq_iff`, `matrixMlpBackSubst_eq_neumann_sum` — adjoints,
  nilpotency, and unique back-substitution solution of `(I - L)† Λ = g`.
* `hasFDerivAt_matrixMlpActAll` — stacked forward differential equation `(I - L) ∘ D = M`.
* `hasGradientAt_matrixMlpLoss_backslash`, `hasFDerivAt_matrixMlpLoss_weight`,
  `hasGradientAt_matrixMlpLoss_weight`, `hasFDerivAt_matrixMlpLoss_bias`,
  `hasGradientAt_matrixMlpLoss_bias` — full-parameter and per-layer backpropagation theorems.
* `exists_nondegenerate_matrixMlp_backslash_gradient` — concrete 2-layer rectangular witness.
-/

public section

namespace Papers.arxiv_2303_15449

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section OperatorMatrixBackslash

variable {N : ℕ} {d : Fin (N + 1) → ℕ} {k : ℕ}
variable (h h' : Fin N → ℝ → ℝ) (X₀ : Matrix (Fin (d 0)) (Fin k) ℝ) (params : MatrixMlpParams d k)

private theorem hasFDerivAt_congr_deriv' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f L₁ x) (hL : L₁ = L₂) : HasFDerivAt f L₂ x :=
  hL ▸ hf

private noncomputable def projWeight (i : Fin N) : MatrixMlpParams d k →L[ℝ] LayerWeight d i :=
  (WithLp.fstL 2 ℝ (LayerWeight d i) (LayerBias d k i)).comp
    (PiLp.proj 2 (MatrixMlpLayerParam d k) i)

private noncomputable def projBias (i : Fin N) : MatrixMlpParams d k →L[ℝ] LayerBias d k i :=
  (WithLp.sndL 2 ℝ (LayerWeight d i) (LayerBias d k i)).comp
    (PiLp.proj 2 (MatrixMlpLayerParam d k) i)

/-- Strictly lower-triangular layer-transition operator `L` on `MatrixMlpState d k`. -/
noncomputable def matrixMlpLOp : MatrixMlpState d k →L[ℝ] MatrixMlpState d k :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N ↦
      if hi : 0 < i.val then
        let iPrev : Fin N := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        let hPrev : d iPrev.succ = d i.castSucc := congrArg d (Fin.ext (Nat.sub_add_cancel hi))
        ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp (leftMulOp (params i).fst)).comp
          ((matRowCast hPrev).toContinuousLinearMap.comp (PiLp.proj 2 _ iPrev))
      else 0)

/-- Definitional expansion of `matrixMlpLOp`. -/
theorem matrixMlpLOp_def :
    matrixMlpLOp h h' X₀ params =
      (PiLp.continuousLinearEquiv 2 ℝ
          (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin N ↦
          if hi : 0 < i.val then
            let iPrev : Fin N := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            let hPrev : d iPrev.succ = d i.castSucc :=
              congrArg d (Fin.ext (Nat.sub_add_cancel hi))
            ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp (leftMulOp (params i).fst)).comp
              ((matRowCast hPrev).toContinuousLinearMap.comp (PiLp.proj 2 _ iPrev))
          else 0) := by rfl

/-- The first component (`i.val = 0`) of `matrixMlpLOp v` vanishes. -/
theorem matrixMlpLOp_apply_of_val_eq_zero (v : MatrixMlpState d k) (i : Fin N) (hi : i.val = 0) :
    matrixMlpLOp h h' X₀ params v i = 0 := by simp [matrixMlpLOp, hi]

/-- At layer `0` (when `N > 0`), `matrixMlpLOp v 0 = 0`. -/
@[simp] theorem matrixMlpLOp_apply_zero [NeZero N] (v : MatrixMlpState d k) :
    matrixMlpLOp h h' X₀ params v 0 = 0 :=
  matrixMlpLOp_apply_of_val_eq_zero h h' X₀ params v 0 rfl

/-- At a positive layer index `j' = ⟨j.val + 1, hj⟩`, `matrixMlpLOp v j'` applies
`(Δ_{j'})_H ∘ (W_{j'})_L` to `v j`. -/
theorem matrixMlpLOp_apply_succ (v : MatrixMlpState d k) (j : Fin N) (hj : j.val + 1 < N) :
    let j' : Fin N := ⟨j.val + 1, hj⟩
    matrixMlpLOp h h' X₀ params v j' =
      hadamardOp (matrixMlpDelta h h' X₀ params j') (leftMulOp (params j').fst (v j)) := by
  intro j'
  change (if hi : 0 < j'.val then
      hadamardOp (matrixMlpDelta h h' X₀ params j')
        (leftMulOp (params j').fst
          (matRowCast (congrArg d (Fin.ext (Nat.sub_add_cancel hi)))
            (v ⟨j'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j'.isLt⟩)))
    else 0) = _
  split_ifs with hc
  · change hadamardOp _ (leftMulOp _ (matRowCast (rfl : d j.succ = d j'.castSucc) (v j))) = _
    rw [matRowCast_self]
  · exact absurd (Nat.succ_pos j.val) hc

/-- Block-diagonal parameter-to-state sensitivity operator `M`. -/
noncomputable def matrixMlpMOp : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N ↦
      (((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp
          (rightMulOp (matrixMlpAct h X₀ params i.castSucc))).comp (projWeight i)) +
      ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp (projBias i)))

/-- Definitional expansion of `matrixMlpMOp` as a function. -/
theorem matrixMlpMOp_def :
    (matrixMlpMOp h h' X₀ params : MatrixMlpParams d k → MatrixMlpState d k) = fun p ↦
      WithLp.toLp 2 fun i : Fin N ↦
        hadamardOp (matrixMlpDelta h h' X₀ params i)
          (rightMulOp (matrixMlpAct h X₀ params i.castSucc) (p i).fst) +
        hadamardOp (matrixMlpDelta h h' X₀ params i) (p i).snd := by rfl

/-- Coordinatewise evaluation of `matrixMlpMOp`. -/
@[simp] theorem matrixMlpMOp_apply (p : MatrixMlpParams d k) (i : Fin N) :
    matrixMlpMOp h h' X₀ params p i =
      hadamardOp (matrixMlpDelta h h' X₀ params i)
        (rightMulOp (matrixMlpAct h X₀ params i.castSucc) (p i).fst) +
      hadamardOp (matrixMlpDelta h h' X₀ params i) (p i).snd := by rfl

/-- The sink gradient vector `g = (0, …, 0, G)` in `MatrixMlpState d k`. -/
noncomputable def matrixMlpSinkVec [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) : MatrixMlpState d k :=
  WithLp.toLp 2 fun i : Fin N ↦
    if hi : i = lastLayer N then
      matRowCast (congrArg d (show Fin.last N = i.succ by rw [hi, lastLayer_succ])) G
    else 0

/-- Definitional expansion of `matrixMlpSinkVec`. -/
theorem matrixMlpSinkVec_def [NeZero N] (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) :
    matrixMlpSinkVec (d := d) G =
      WithLp.toLp 2 fun i : Fin N ↦
        if hi : i = lastLayer N then
          matRowCast (congrArg d (show Fin.last N = i.succ by rw [hi, lastLayer_succ])) G
        else 0 := by rfl

/-- The last component of `matrixMlpSinkVec G` is `G` cast along `(lastLayer N).succ = last N`. -/
@[simp] theorem matrixMlpSinkVec_last [NeZero N] (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) :
    matrixMlpSinkVec (d := d) G (lastLayer N) =
      matRowCast (congrArg d (lastLayer_succ N).symm) G := by simp [matrixMlpSinkVec]

/-- Every non-terminal component of `matrixMlpSinkVec G` vanishes. -/
theorem matrixMlpSinkVec_ne [NeZero N] (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ)
    {i : Fin N} (hi : i ≠ lastLayer N) :
    matrixMlpSinkVec (d := d) G i = 0 := by simp [matrixMlpSinkVec, hi]

private theorem module_eq_of_smul_eq' {R M : Type*} [Semiring R] [AddCommMonoid M]
    (m₁ m₂ : Module R M) (h : ∀ (c : R) (x : M), m₁.toSMul.smul c x = m₂.toSMul.smul c x) :
    m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; ext c x; exact h c x

private theorem state_module_eq :
    (PiLp.innerProductSpace
      (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).toNormedSpace.toModule =
      WithLp.instModule 2 ℝ (∀ i : Fin N, Matrix (Fin (d i.succ)) (Fin k) ℝ) := by
  refine module_eq_of_smul_eq' _ _ fun c v ↦ ext_inner_right ℝ fun w ↦ ?_
  have h1 : ⟪(PiLp.innerProductSpace
      (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).toNormedSpace.toModule.toSMul.smul c v,
      w⟫_ℝ = c * ⟪v, w⟫_ℝ :=
    @real_inner_smul_left (MatrixMlpState d k) (PiLp.seminormedAddCommGroup 2 _)
      (PiLp.innerProductSpace _) v w c
  rw [h1, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change c * ⟪v i, w i⟫_ℝ = ⟪c • v i, w i⟫_ℝ
  simpa only [conj_trivial] using (Matrix.frobenius_inner_smul_left c (v i) (w i)).symm

private theorem params_module_eq :
    (PiLp.innerProductSpace (MatrixMlpLayerParam d k)).toNormedSpace.toModule =
      WithLp.instModule 2 ℝ (∀ i : Fin N, MatrixMlpLayerParam d k i) := by
  refine module_eq_of_smul_eq' _ _ fun c p ↦ ext_inner_right ℝ fun q ↦ ?_
  have h1 : ⟪(PiLp.innerProductSpace
      (MatrixMlpLayerParam d k)).toNormedSpace.toModule.toSMul.smul c p,
      q⟫_ℝ = c * ⟪p, q⟫_ℝ :=
    @real_inner_smul_left (MatrixMlpParams d k) (PiLp.seminormedAddCommGroup 2 _)
      (PiLp.innerProductSpace _) p q c
  rw [h1, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, mul_add]
  change c * ⟪(p i).fst, (q i).fst⟫_ℝ + c * ⟪(p i).snd, (q i).snd⟫_ℝ =
    ⟪c • (p i).fst, (q i).fst⟫_ℝ + ⟪c • (p i).snd, (q i).snd⟫_ℝ
  congr 1 <;> simpa only [conj_trivial] using (Matrix.frobenius_inner_smul_left c _ _).symm

private noncomputable def transportCLM' {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    {tE₁ tE₂ : TopologicalSpace E} {tF₁ tF₂ : TopologicalSpace F}
    {mE₁ mE₂ : Module ℝ E} {mF₁ mF₂ : Module ℝ F}
    (htE : tE₁ = tE₂) (htF : tF₁ = tF₂) (hE : mE₁ = mE₂) (hF : mF₁ = mF₂)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E tE₁ _ F tF₁ _ mE₁ mF₁) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E tE₂ _ F tF₂ _ mE₂ mF₂ := by
  subst htE; subst htF; subst hE; subst hF; exact L

private theorem transportCLM'_apply {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    {tE₁ tE₂ : TopologicalSpace E} {tF₁ tF₂ : TopologicalSpace F}
    {mE₁ mE₂ : Module ℝ E} {mF₁ mF₂ : Module ℝ F}
    (htE : tE₁ = tE₂) (htF : tF₁ = tF₂) (hE : mE₁ = mE₂) (hF : mF₁ = mF₂)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E tE₁ _ F tF₁ _ mE₁ mF₁) (x : E) :
    transportCLM' htE htF hE hF L x = L x := by
  subst htE; subst htF; subst hE; subst hF; rfl

/-- Hilbert-space adjoint on stacked matrix MLP state operators
`MatrixMlpState d k →L[ℝ] MatrixMlpState d k` with respect to the `L²` Frobenius inner product. -/
noncomputable def stateAdjoint (T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k) :
    MatrixMlpState d k →L[ℝ] MatrixMlpState d k :=
  transportCLM' rfl rfl state_module_eq state_module_eq
    (ContinuousLinearMap.adjoint
      (transportCLM' rfl rfl state_module_eq.symm state_module_eq.symm T))

/-- Adjointness on the left for `stateAdjoint`. -/
theorem stateAdjoint_inner_left (T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k)
    (v u : MatrixMlpState d k) : ⟪stateAdjoint T u, v⟫_ℝ = ⟪u, T v⟫_ℝ :=
  (congrArg (⟪·, v⟫_ℝ) (transportCLM'_apply rfl rfl state_module_eq state_module_eq _ u)).trans <|
    (ContinuousLinearMap.adjoint_inner_left
      (transportCLM' rfl rfl state_module_eq.symm state_module_eq.symm T) v u).trans <|
    congrArg (⟪u, ·⟫_ℝ) (transportCLM'_apply rfl rfl state_module_eq.symm state_module_eq.symm T v)

/-- Uniqueness characterization of `stateAdjoint`. -/
theorem eq_stateAdjoint_iff (T' T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k) :
    T' = stateAdjoint T ↔ ∀ v u, ⟪T' u, v⟫_ℝ = ⟪u, T v⟫_ℝ :=
  ⟨fun h v u ↦ h ▸ stateAdjoint_inner_left T v u, fun h ↦ by
    ext u : 1; refine ext_inner_right ℝ fun v ↦ ?_; rw [h v u, stateAdjoint_inner_left]⟩

private theorem stateAdjoint_id :
    stateAdjoint (ContinuousLinearMap.id ℝ (MatrixMlpState d k)) =
      ContinuousLinearMap.id ℝ (MatrixMlpState d k) :=
  ((eq_stateAdjoint_iff _ _).2 fun _ _ ↦ rfl).symm

private theorem stateAdjoint_zero :
    stateAdjoint (0 : MatrixMlpState d k →L[ℝ] MatrixMlpState d k) = 0 :=
  ((eq_stateAdjoint_iff _ _).2 fun _ _ ↦ by simp).symm

private theorem stateAdjoint_comp (A B : MatrixMlpState d k →L[ℝ] MatrixMlpState d k) :
    stateAdjoint (A.comp B) = (stateAdjoint B).comp (stateAdjoint A) := by
  refine ((eq_stateAdjoint_iff _ _).2 fun v u ↦ ?_).symm
  rw [ContinuousLinearMap.comp_apply, stateAdjoint_inner_left, stateAdjoint_inner_left,
    ContinuousLinearMap.comp_apply]

/-- Hilbert-space adjoint on parameter-to-state operators
`MatrixMlpParams d k →L[ℝ] MatrixMlpState d k` with respect to the `L²` Frobenius inner product. -/
noncomputable def paramStateAdjoint (T : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k) :
    MatrixMlpState d k →L[ℝ] MatrixMlpParams d k :=
  transportCLM' rfl rfl state_module_eq params_module_eq
    (ContinuousLinearMap.adjoint
      (transportCLM' rfl rfl params_module_eq.symm state_module_eq.symm T))

/-- Adjointness on the left for `paramStateAdjoint`. -/
theorem paramStateAdjoint_inner_left (T : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k)
    (p : MatrixMlpParams d k) (u : MatrixMlpState d k) :
    ⟪paramStateAdjoint T u, p⟫_ℝ = ⟪u, T p⟫_ℝ :=
  (congrArg (⟪·, p⟫_ℝ) (transportCLM'_apply rfl rfl state_module_eq params_module_eq _ u)).trans <|
    (ContinuousLinearMap.adjoint_inner_left
      (transportCLM' rfl rfl params_module_eq.symm state_module_eq.symm T) p u).trans <|
    congrArg (⟪u, ·⟫_ℝ) (transportCLM'_apply rfl rfl params_module_eq.symm state_module_eq.symm T p)

/-- Uniqueness characterization of `paramStateAdjoint`. -/
theorem eq_paramStateAdjoint_iff (T' : MatrixMlpState d k →L[ℝ] MatrixMlpParams d k)
    (T : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k) :
    T' = paramStateAdjoint T ↔ ∀ p u, ⟪T' u, p⟫_ℝ = ⟪u, T p⟫_ℝ :=
  ⟨fun h p u ↦ h ▸ paramStateAdjoint_inner_left T p u, fun h ↦ by
    ext u : 1; refine ext_inner_right ℝ fun p ↦ ?_; rw [h p u, paramStateAdjoint_inner_left]⟩

/-- Explicit coordinate formula for the Hilbert-space adjoint `L†` of `matrixMlpLOp`. -/
theorem adjoint_matrixMlpLOp_apply (v : MatrixMlpState d k) (i : Fin N) :
    stateAdjoint (matrixMlpLOp h h' X₀ params) v i =
      if hi : i.val + 1 < N then
        leftMulOp (params ⟨i.val + 1, hi⟩).fstᵀ
          (hadamardOp (matrixMlpDelta h h' X₀ params ⟨i.val + 1, hi⟩) (v ⟨i.val + 1, hi⟩))
      else 0 := by
  let Ladj : MatrixMlpState d k →L[ℝ] MatrixMlpState d k :=
    (PiLp.continuousLinearEquiv 2 ℝ
        (fun j : Fin N ↦ Matrix (Fin (d j.succ)) (Fin k) ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin N ↦
        if hj : j.val + 1 < N then
          ((leftMulOp (params ⟨j.val + 1, hj⟩).fstᵀ).comp
            (hadamardOp (matrixMlpDelta h h' X₀ params ⟨j.val + 1, hj⟩))).comp
            (PiLp.proj 2 _ (⟨j.val + 1, hj⟩ : Fin N))
        else 0)
  have hLadj_apply (u : MatrixMlpState d k) (j : Fin N) :
      Ladj u j =
        if hj : j.val + 1 < N then
          leftMulOp (params ⟨j.val + 1, hj⟩).fstᵀ
            (hadamardOp (matrixMlpDelta h h' X₀ params ⟨j.val + 1, hj⟩) (u ⟨j.val + 1, hj⟩))
        else 0 := by
    by_cases hj : j.val + 1 < N
    · simp only [Ladj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, hj, ↓reduceDIte]
      rfl
    · simp only [Ladj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, hj, ↓reduceDIte,
        zero_apply]
  have hEq : Ladj = stateAdjoint (matrixMlpLOp h h' X₀ params) := by
    refine (eq_stateAdjoint_iff Ladj (matrixMlpLOp h h' X₀ params)).2 fun w u ↦ ?_
    change ∑ j : Fin N, ⟪Ladj u j, w j⟫_ℝ = ∑ j : Fin N, ⟪u j, matrixMlpLOp h h' X₀ params w j⟫_ℝ
    have hlhs : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), ⟪Ladj u j, w j⟫_ℝ =
        ∑ j : Fin N, ⟪Ladj u j, w j⟫_ℝ :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
        have hnot : ¬(j.val + 1 < N) := fun hlt ↦
          hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        rw [hLadj_apply, dite_eq_right hnot, inner_zero_left]
    have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.val),
          ⟪u j, matrixMlpLOp h h' X₀ params w j⟫_ℝ =
        ∑ j : Fin N, ⟪u j, matrixMlpLOp h h' X₀ params w j⟫_ℝ :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
        have h0 : j.val = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
        rw [matrixMlpLOp_apply_of_val_eq_zero h h' X₀ params w j h0, inner_zero_right]
    rw [← hlhs, ← hrhs]
    refine Finset.sum_bij
      (fun j hj ↦ (⟨j.val + 1, (Finset.mem_filter.1 hj).2⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos j.val⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
    · intro j hj
      have hpos : 0 < j.val := (Finset.mem_filter.1 hj).2
      refine ⟨⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, ?_,
        Fin.ext (Nat.sub_add_cancel hpos)⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by change j.val - 1 + 1 < N; omega⟩
    · intro j hj
      have hlt : j.val + 1 < N := (Finset.mem_filter.1 hj).2
      rw [hLadj_apply, dite_eq_left hlt, matrixMlpLOp_apply_succ h h' X₀ params w j hlt]
      simp only [leftMulOp_apply, hadamardOp_apply]
      rw [← frobenius_inner_leftMul, ← frobenius_inner_hadamard]
  exact (congrArg (fun T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k ↦ T v i) hEq.symm).trans
    (hLadj_apply v i)

/-- Explicit coordinate formula for the Hilbert-space adjoint `M†` of `matrixMlpMOp`. -/
theorem adjoint_matrixMlpMOp_apply (v : MatrixMlpState d k) (i : Fin N) :
    paramStateAdjoint (matrixMlpMOp h h' X₀ params) v i =
      WithLp.toLp 2
        (rightMulOp (matrixMlpAct h X₀ params i.castSucc)ᵀ
            (hadamardOp (matrixMlpDelta h h' X₀ params i) (v i)),
          hadamardOp (matrixMlpDelta h h' X₀ params i) (v i)) := by
  let Madj : MatrixMlpState d k →L[ℝ] MatrixMlpParams d k :=
    (PiLp.continuousLinearEquiv 2 ℝ (MatrixMlpLayerParam d k)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin N ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ
            (LayerWeight d j) (LayerBias d k j)).symm.toContinuousLinearMap.comp
          ((((rightMulOp (matrixMlpAct h X₀ params j.castSucc)ᵀ).comp
              (hadamardOp (matrixMlpDelta h h' X₀ params j))).comp (PiLp.proj 2 _ j)).prod
            ((hadamardOp (matrixMlpDelta h h' X₀ params j)).comp (PiLp.proj 2 _ j))))
  have hEq : Madj = paramStateAdjoint (matrixMlpMOp h h' X₀ params) := by
    refine (eq_paramStateAdjoint_iff Madj (matrixMlpMOp h h' X₀ params)).2 fun p u ↦ ?_
    change ∑ j : Fin N, ⟪Madj u j, p j⟫_ℝ = ∑ j : Fin N, ⟪u j, matrixMlpMOp h h' X₀ params p j⟫_ℝ
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.prod_inner_apply, matrixMlpMOp_apply, inner_add_right]
    change ⟪rightMulOp (matrixMlpAct h X₀ params j.castSucc)ᵀ
          (hadamardOp (matrixMlpDelta h h' X₀ params j) (u j)), (p j).fst⟫_ℝ +
        ⟪hadamardOp (matrixMlpDelta h h' X₀ params j) (u j), (p j).snd⟫_ℝ = _
    simp only [rightMulOp_apply, hadamardOp_apply]
    rw [← frobenius_inner_rightMul, ← frobenius_inner_hadamard, ← frobenius_inner_hadamard]
  exact congrArg (fun T : MatrixMlpState d k →L[ℝ] MatrixMlpParams d k ↦ T v i) hEq.symm

/-- Strict lower-triangular nilpotency: `(matrixMlpLOp)^N = 0`. -/
theorem matrixMlpLOp_pow_eq_zero : (matrixMlpLOp h h' X₀ params) ^ N = 0 := by
  have hvanish : ∀ (r : ℕ) (v : MatrixMlpState d k) (i : Fin N),
      i.val < r → ((matrixMlpLOp h h' X₀ params ^ r) v) i = 0 := by
    intro r
    induction r with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ r ih =>
      intro v i hi
      rw [pow_succ']
      change matrixMlpLOp h h' X₀ params ((matrixMlpLOp h h' X₀ params ^ r) v) i = 0
      rcases Nat.eq_zero_or_pos i.val with h0 | hpos
      · exact matrixMlpLOp_apply_of_val_eq_zero h h' X₀ params _ i h0
      · let j : Fin N := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hj : j.val + 1 < N := by simp only [j]; omega
        rw [show i = ⟨j.val + 1, hj⟩ from Fin.ext (by simp only [j]; omega),
          matrixMlpLOp_apply_succ h h' X₀ params _ j hj,
          ih v j (by simp only [j]; omega), map_zero, map_zero]
  ext v i r c; simp [hvanish N v i i.isLt]

/-- Adjoint nilpotency: `(matrixMlpLOp†)^N = 0`. -/
theorem adjoint_matrixMlpLOp_pow_eq_zero :
    (stateAdjoint (matrixMlpLOp h h' X₀ params)) ^ N = 0 := by
  have hadj_pow : ∀ r : ℕ,
      (stateAdjoint (matrixMlpLOp h h' X₀ params)) ^ r =
        stateAdjoint ((matrixMlpLOp h h' X₀ params) ^ r) := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, pow_zero]
      exact stateAdjoint_id.symm
    | succ r ih =>
      rw [pow_succ', pow_succ]
      exact (congrArg (stateAdjoint (matrixMlpLOp h h' X₀ params)).comp ih).trans
        (stateAdjoint_comp _ _).symm
  exact (hadj_pow N).trans <|
    (congrArg stateAdjoint (matrixMlpLOp_pow_eq_zero h h' X₀ params)).trans stateAdjoint_zero

private theorem neumann_left_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {n : ℕ} (hT : T ^ n = 0) :
    (∑ r ∈ Finset.range n, T ^ r) * (1 - T) = 1 := by
  have h := geom_sum_mul_neg T n; rwa [hT, sub_zero] at h

/-- Operator back substitution solves `(I - L†) Λ = g`. -/
theorem one_sub_adjoint_matrixMlpLOp_backSubst [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) :
    (1 - stateAdjoint (matrixMlpLOp h h' X₀ params))
        (matrixMlpBackSubst h h' X₀ params G) =
      matrixMlpSinkVec G := by
  ext i r c
  have hmat : ((1 - stateAdjoint (matrixMlpLOp h h' X₀ params))
        (matrixMlpBackSubst h h' X₀ params G)) i = matrixMlpSinkVec (d := d) G i := by
    change matrixMlpBackSubst h h' X₀ params G i -
        stateAdjoint (matrixMlpLOp h h' X₀ params)
          (matrixMlpBackSubst h h' X₀ params G) i = _
    rw [adjoint_matrixMlpLOp_apply]
    split_ifs with hi
    · have hne : i ≠ lastLayer N := fun heq ↦ by rw [heq, lastLayer_val] at hi; omega
      rw [matrixMlpSinkVec_ne G hne, ← matrixMlpBackSubst_step h h' X₀ params G i hi, sub_self]
    · have heq : i = lastLayer N := Fin.ext (by
        have hpos : 0 < N := NeZero.pos N
        have hlt : i.val < N := i.isLt
        simp only [lastLayer_val]; omega)
      subst heq
      rw [matrixMlpBackSubst_last, matrixMlpSinkVec_last, sub_zero]
  exact congrArg (fun M : Matrix _ _ ℝ ↦ M r c) hmat

/-- Neumann series representation `(I - L†)⁻¹ g = (∑_{r=0}^{N-1} (L†)^r) g` of operator back
substitution. -/
theorem matrixMlpBackSubst_eq_neumann_sum [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) :
    matrixMlpBackSubst h h' X₀ params G =
      (∑ r ∈ Finset.range N, (stateAdjoint (matrixMlpLOp h h' X₀ params)) ^ r)
        (matrixMlpSinkVec G) := by
  have hmul := congrArg
    (fun T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k ↦
      T (matrixMlpBackSubst h h' X₀ params G))
    (neumann_left_inv (stateAdjoint (matrixMlpLOp h h' X₀ params))
      (adjoint_matrixMlpLOp_pow_eq_zero h h' X₀ params))
  change (∑ r ∈ Finset.range N, (stateAdjoint (matrixMlpLOp h h' X₀ params)) ^ r)
      ((1 - stateAdjoint (matrixMlpLOp h h' X₀ params))
        (matrixMlpBackSubst h h' X₀ params G)) =
      matrixMlpBackSubst h h' X₀ params G at hmul
  rw [one_sub_adjoint_matrixMlpLOp_backSubst] at hmul
  exact hmul.symm

/-- Uniqueness of the back-substitution solution: `(I - L†) Λ = g ↔ Λ = matrixMlpBackSubst G`. -/
theorem one_sub_adjoint_matrixMlpLOp_eq_iff [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (Λ : MatrixMlpState d k) :
    (1 - stateAdjoint (matrixMlpLOp h h' X₀ params)) Λ = matrixMlpSinkVec G ↔
      Λ = matrixMlpBackSubst h h' X₀ params G := by
  constructor
  · intro hΛ
    have hmul := congrArg (fun T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k ↦ T Λ)
      (neumann_left_inv (stateAdjoint (matrixMlpLOp h h' X₀ params))
        (adjoint_matrixMlpLOp_pow_eq_zero h h' X₀ params))
    change (∑ r ∈ Finset.range N, (stateAdjoint (matrixMlpLOp h h' X₀ params)) ^ r)
        ((1 - stateAdjoint (matrixMlpLOp h h' X₀ params)) Λ) = Λ at hmul
    rw [hΛ, ← matrixMlpBackSubst_eq_neumann_sum] at hmul
    exact hmul.symm
  · rintro rfl; exact one_sub_adjoint_matrixMlpLOp_backSubst h h' X₀ params G

private noncomputable def actDerivRec :
    (i : Fin (N + 1)) → MatrixMlpParams d k →L[ℝ] Matrix (Fin (d i)) (Fin k) ℝ :=
  Fin.induction (0 : MatrixMlpParams d k →L[ℝ] Matrix (Fin (d 0)) (Fin k) ℝ)
    fun i prev ↦
      ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp
        ((rightMulOp (matrixMlpAct h X₀ params i.castSucc)).comp (projWeight i))) +
      ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp (projBias i)) +
      ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp ((leftMulOp (params i).fst).comp prev))

private theorem actDerivRec_zero : actDerivRec h h' X₀ params 0 = 0 := Fin.induction_zero _ _

private theorem actDerivRec_succ (i : Fin N) (p : MatrixMlpParams d k) :
    actDerivRec h h' X₀ params i.succ p =
      hadamardOp (matrixMlpDelta h h' X₀ params i)
        (rightMulOp (matrixMlpAct h X₀ params i.castSucc) (p i).fst) +
      hadamardOp (matrixMlpDelta h h' X₀ params i) (p i).snd +
      hadamardOp (matrixMlpDelta h h' X₀ params i)
        (leftMulOp (params i).fst (actDerivRec h h' X₀ params i.castSucc p)) := by
  unfold actDerivRec
  rw [Fin.induction_succ]
  rfl

private theorem hasFDerivAt_matrixMlpAct_rec
    (hh : ∀ (i : Fin N) r c,
      HasDerivAt (h i) (h' i (matrixMlpPreAct h X₀ params i r c))
        (matrixMlpPreAct h X₀ params i r c)) :
    ∀ i : Fin (N + 1),
      HasFDerivAt (fun p : MatrixMlpParams d k ↦ matrixMlpAct h X₀ p i)
        (actDerivRec h h' X₀ params i) params := by
  intro i
  induction i using Fin.induction with
  | zero =>
    simpa only [matrixMlpAct_zero, actDerivRec_zero] using hasFDerivAt_const X₀ params
  | succ i ih =>
    have htriple := (projWeight i).hasFDerivAt.prodMk ((projBias i).hasFDerivAt.prodMk ih)
    have hcomp := (hasFDerivAt_matrixLayer (params i).fst (params i).snd
      (matrixMlpAct h X₀ params i.castSucc)
      (fun r c ↦ by simpa only [matrixMlpPreAct_apply] using hh i r c)).comp params htriple
    have hfun :
        ((fun t : LayerWeight d i × LayerBias d k i × Matrix (Fin (d i.castSucc)) (Fin k) ℝ ↦
            (t.1 * t.2.2 + t.2.1).map (h i)) ∘
          fun x : MatrixMlpParams d k ↦
            (projWeight i x, projBias i x, matrixMlpAct h X₀ x i.castSucc)) =
        (fun p : MatrixMlpParams d k ↦ matrixMlpAct h X₀ p i.succ) :=
      funext fun p ↦ (matrixMlpAct_succ h X₀ p i).symm
    rw [hfun] at hcomp
    have hδ : ((params i).fst * matrixMlpAct h X₀ params i.castSucc + (params i).snd).map (h' i) =
        matrixMlpDelta h h' X₀ params i := by
      rw [matrixMlpDelta_apply, matrixMlpPreAct_apply]
    exact hasFDerivAt_congr_deriv' hcomp <| ContinuousLinearMap.ext fun p ↦
      (congrArg (fun M ↦
        hadamardOp M (rightMulOp (matrixMlpAct h X₀ params i.castSucc) (p i).fst) +
        hadamardOp M (p i).snd +
        hadamardOp M (leftMulOp (params i).fst (actDerivRec h h' X₀ params i.castSucc p)))
        hδ).trans (actDerivRec_succ h h' X₀ params i p).symm

/-- Forward differential equation `(I - L) ∘ D = M` for the stacked matrix MLP forward pass
`matrixMlpActAll`. -/
theorem hasFDerivAt_matrixMlpActAll
    (hh : ∀ (i : Fin N) r c,
      HasDerivAt (h i) (h' i (matrixMlpPreAct h X₀ params i r c))
        (matrixMlpPreAct h X₀ params i r c)) :
    ∃ D : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k,
      HasFDerivAt (matrixMlpActAll h X₀) D params ∧
      (1 - matrixMlpLOp h h' X₀ params).comp D = matrixMlpMOp h h' X₀ params ∧
      D = (∑ r ∈ Finset.range N, (matrixMlpLOp h h' X₀ params) ^ r).comp
        (matrixMlpMOp h h' X₀ params) := by
  let D : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k :=
    (PiLp.continuousLinearEquiv 2 ℝ
        (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin N ↦ actDerivRec h h' X₀ params i.succ)
  have hD : HasFDerivAt (matrixMlpActAll h X₀) D params := by
    rw [matrixMlpActAll_def]
    exact (PiLp.continuousLinearEquiv 2 ℝ
        (fun i : Fin N ↦ Matrix (Fin (d i.succ)) (Fin k) ℝ)).symm.hasFDerivAt.comp params
      (hasFDerivAt_pi.2 fun i ↦ hasFDerivAt_matrixMlpAct_rec h h' X₀ params hh i.succ)
  have hEq : (1 - matrixMlpLOp h h' X₀ params).comp D = matrixMlpMOp h h' X₀ params := by
    ext p i r c
    have hmat : actDerivRec h h' X₀ params i.succ p - matrixMlpLOp h h' X₀ params (D p) i =
        matrixMlpMOp h h' X₀ params p i := by
      rw [actDerivRec_succ, matrixMlpMOp_apply]
      rcases Nat.eq_zero_or_pos i.val with h0 | hpos
      · have hi0 : i.castSucc = 0 := Fin.ext h0
        have hact0 : actDerivRec h h' X₀ params i.castSucc p = 0 := by
          rw [hi0, actDerivRec_zero]; rfl
        rw [matrixMlpLOp_apply_of_val_eq_zero h h' X₀ params (D p) i h0, hact0, map_zero,
          map_zero, add_zero, sub_zero]
      · let j : Fin N := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hj : j.val + 1 < N := by simp only [j]; omega
        have hi_eq : i = ⟨j.val + 1, hj⟩ := Fin.ext (by simp only [j]; omega)
        have hstep := matrixMlpLOp_apply_succ h h' X₀ params (D p) j hj
        have hstep' : matrixMlpLOp h h' X₀ params (D p) ⟨j.val + 1, hj⟩ =
            hadamardOp (matrixMlpDelta h h' X₀ params ⟨j.val + 1, hj⟩)
              (leftMulOp (params ⟨j.val + 1, hj⟩).fst
                (actDerivRec h h' X₀ params (⟨j.val + 1, hj⟩ : Fin N).castSucc p)) := hstep
        have hL : matrixMlpLOp h h' X₀ params (D p) i =
            hadamardOp (matrixMlpDelta h h' X₀ params i)
              (leftMulOp (params i).fst (actDerivRec h h' X₀ params i.castSucc p)) := by
          generalize hdef : (⟨j.val + 1, hj⟩ : Fin N) = i' at hstep' hi_eq
          subst hi_eq
          exact hstep'
        rw [hL, add_sub_cancel_right]
    exact congrArg (fun M : Matrix _ _ ℝ ↦ M r c) hmat
  have hNeumann : D = (∑ r ∈ Finset.range N, (matrixMlpLOp h h' X₀ params) ^ r).comp
      (matrixMlpMOp h h' X₀ params) := by
    have hinv := neumann_left_inv (matrixMlpLOp h h' X₀ params)
      (matrixMlpLOp_pow_eq_zero h h' X₀ params)
    calc
      D = (1 : MatrixMlpState d k →L[ℝ] MatrixMlpState d k).comp D := rfl
      _ = ((∑ r ∈ Finset.range N, (matrixMlpLOp h h' X₀ params) ^ r) *
            (1 - matrixMlpLOp h h' X₀ params)).comp D :=
          congrArg (fun T : MatrixMlpState d k →L[ℝ] MatrixMlpState d k ↦ T.comp D) hinv.symm
      _ = (∑ r ∈ Finset.range N, (matrixMlpLOp h h' X₀ params) ^ r).comp
            ((1 - matrixMlpLOp h h' X₀ params).comp D) := ContinuousLinearMap.comp_assoc _ _ _
      _ = (∑ r ∈ Finset.range N, (matrixMlpLOp h h' X₀ params) ^ r).comp
            (matrixMlpMOp h h' X₀ params) := by rw [hEq]
  exact ⟨D, hD, hEq, hNeumann⟩

private noncomputable def outputProj [NeZero N] :
    MatrixMlpState d k →L[ℝ] Matrix (Fin (d (Fin.last N))) (Fin k) ℝ :=
  (matRowCast (congrArg d (lastLayer_succ N))).toContinuousLinearMap.comp
    (PiLp.proj 2 _ (lastLayer N))

private theorem inner_matrixMlpSinkVec_left [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (v : MatrixMlpState d k) :
    ⟪matrixMlpSinkVec (d := d) G, v⟫_ℝ = ⟪G, outputProj v⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (lastLayer N)]
  · rw [matrixMlpSinkVec_last]
    change ⟪matRowCast (congrArg d (lastLayer_succ N)).symm G, v (lastLayer N)⟫_ℝ =
      ⟪G, matRowCast (congrArg d (lastLayer_succ N)) (v (lastLayer N))⟫_ℝ
    simpa only [matRowCast_matRowCast_symm] using
      (matRowCast_inner (k := k) (congrArg d (lastLayer_succ N))
        (matRowCast (congrArg d (lastLayer_succ N)).symm G) (v (lastLayer N))).symm
  · intro i _ hne; rw [matrixMlpSinkVec_ne G hne, inner_zero_left]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem hasGradientAt_matrixMlpParams_of_hasFDerivAt
    {f : MatrixMlpParams d k → ℝ} {L : MatrixMlpParams d k →L[ℝ] ℝ} {g p : MatrixMlpParams d k}
    (hf : HasFDerivAt f L p) (hL : ∀ v, L v = ⟪g, v⟫_ℝ) :
    HasGradientAt f g p := by
  rw [hasGradientAt_iff_isLittleO]
  simp_rw [← hL]
  exact (@hasFDerivAt_iff_isLittleO ℝ _ (MatrixMlpParams d k) (PiLp.seminormedAddCommGroup 2 _)
    (PiLp.normedSpace 2 ℝ _) ℝ _ _ f L p).mp hf

private theorem matrixMlpAct_cast {a b : Fin (N + 1)} (hab : a = b) (p : MatrixMlpParams d k) :
    matRowCast (congrArg d hab) (matrixMlpAct h X₀ p a) = matrixMlpAct h X₀ p b := by
  subst hab; exact matRowCast_self rfl _

private theorem hasFDerivAt_matrixMlpLoss_inner [NeZero N]
    (loss : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ → ℝ)
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ)
    (hh : ∀ (i : Fin N) r c,
      HasDerivAt (h i) (h' i (matrixMlpPreAct h X₀ params i r c))
        (matrixMlpPreAct h X₀ params i r c))
    (hloss : HasGradientAt loss G (matrixMlpOutput h X₀ params)) :
    ∃ L : MatrixMlpParams d k →L[ℝ] ℝ,
      HasFDerivAt (fun p : MatrixMlpParams d k ↦ loss (matrixMlpOutput h X₀ p)) L params ∧
      ∀ v : MatrixMlpParams d k,
        L v = ⟪paramStateAdjoint (matrixMlpMOp h h' X₀ params)
          (matrixMlpBackSubst h h' X₀ params G), v⟫_ℝ := by
  obtain ⟨D, hD, hLD, _⟩ := hasFDerivAt_matrixMlpActAll h h' X₀ params hh
  have hout_fun : (⇑(outputProj (d := d) (k := k)) ∘ matrixMlpActAll h X₀) =
      matrixMlpOutput h X₀ := funext fun p ↦
    (congrArg (matRowCast (congrArg d (lastLayer_succ N)))
      (matrixMlpActAll_apply h X₀ p (lastLayer N))).trans <|
    (matrixMlpAct_cast h X₀ (lastLayer_succ N) p).trans (matrixMlpOutput_apply h X₀ p).symm
  have hout : HasFDerivAt (matrixMlpOutput h X₀) (outputProj.comp D) params := by
    have hc := outputProj.hasFDerivAt.comp params hD; rwa [hout_fun] at hc
  refine ⟨(transposeDotOp G).comp (outputProj.comp D),
    (hasGradientAt_iff_hasFDerivAt_transposeDotOp.mp hloss).comp params hout, fun v ↦ ?_⟩
  calc ((transposeDotOp G).comp (outputProj.comp D)) v
      = ⟪G, outputProj (D v)⟫_ℝ := transposeDotOp_apply_eq_inner G _
    _ = ⟪matrixMlpSinkVec G, D v⟫_ℝ := (inner_matrixMlpSinkVec_left G (D v)).symm
    _ = ⟪(1 - stateAdjoint (matrixMlpLOp h h' X₀ params))
          (matrixMlpBackSubst h h' X₀ params G), D v⟫_ℝ := by
        rw [one_sub_adjoint_matrixMlpLOp_backSubst]
    _ = ⟪matrixMlpBackSubst h h' X₀ params G,
          (1 - matrixMlpLOp h h' X₀ params) (D v)⟫_ℝ := by
        change ⟪matrixMlpBackSubst h h' X₀ params G -
            stateAdjoint (matrixMlpLOp h h' X₀ params)
              (matrixMlpBackSubst h h' X₀ params G), D v⟫_ℝ =
          ⟪matrixMlpBackSubst h h' X₀ params G,
            D v - matrixMlpLOp h h' X₀ params (D v)⟫_ℝ
        rw [inner_sub_left, inner_sub_right, stateAdjoint_inner_left]
    _ = ⟪matrixMlpBackSubst h h' X₀ params G, matrixMlpMOp h h' X₀ params v⟫_ℝ := by
        have hv := congrArg (fun T : MatrixMlpParams d k →L[ℝ] MatrixMlpState d k ↦ T v) hLD
        exact congrArg (fun w ↦ ⟪matrixMlpBackSubst h h' X₀ params G, w⟫_ℝ) hv
    _ = ⟪paramStateAdjoint (matrixMlpMOp h h' X₀ params)
          (matrixMlpBackSubst h h' X₀ params G), v⟫_ℝ :=
        (paramStateAdjoint_inner_left _ v _).symm

/-- **Showcase Backpropagation Theorem (`∇J = Mᵀ ((I - L)ᵀ \ g)`)**: for a depth-`N` (`N > 0`)
matrix MLP with differentiable activations `h` and loss `loss` having Frobenius gradient `G` at
the network output, the full-parameter gradient of `p ↦ loss (matrixMlpOutput h X₀ p)` at `params`
is `M† ((I - L)† \ g) = paramStateAdjoint (matrixMlpMOp) (matrixMlpBackSubst G)`. -/
theorem hasGradientAt_matrixMlpLoss_backslash [NeZero N]
    (loss : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ → ℝ)
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ)
    (hh : ∀ (i : Fin N) r c,
      HasDerivAt (h i) (h' i (matrixMlpPreAct h X₀ params i r c))
        (matrixMlpPreAct h X₀ params i r c))
    (hloss : HasGradientAt loss G (matrixMlpOutput h X₀ params)) :
    HasGradientAt (fun p : MatrixMlpParams d k ↦ loss (matrixMlpOutput h X₀ p))
      (paramStateAdjoint (matrixMlpMOp h h' X₀ params)
        (matrixMlpBackSubst h h' X₀ params G))
      params := by
  obtain ⟨L, hL, hL_eq⟩ := hasFDerivAt_matrixMlpLoss_inner h h' X₀ params loss G hh hloss
  exact hasGradientAt_matrixMlpParams_of_hasFDerivAt hL hL_eq

/-- Parameter update replacing only layer `i`'s weight matrix with `W`. -/
def updateWeight (i : Fin N) (W : LayerWeight d i) : MatrixMlpParams d k :=
  WithLp.toLp 2 fun j : Fin N ↦
    if hij : j = i then WithLp.toLp 2 (hij ▸ W, (params j).snd) else params j

/-- Definitional expansion of `updateWeight`. -/
theorem updateWeight_def (i : Fin N) :
    updateWeight params i = fun W ↦
      WithLp.toLp 2 fun j : Fin N ↦
        if hij : j = i then WithLp.toLp 2 (hij ▸ W, (params j).snd) else params j := by rfl

/-- Updating layer `i`'s weight with its existing value returns `params`. -/
@[simp] theorem updateWeight_self (i : Fin N) :
    updateWeight params i (params i).fst = params := by
  ext j
  by_cases hij : j = i
  · subst hij; simp only [updateWeight, WithLp.ofLp_toLp, ↓reduceDIte]; rfl
  · simp [updateWeight, hij]

/-- Parameter update replacing only layer `i`'s bias matrix with `B`. -/
def updateBias (i : Fin N) (B : LayerBias d k i) : MatrixMlpParams d k :=
  WithLp.toLp 2 fun j : Fin N ↦
    if hij : j = i then WithLp.toLp 2 ((params j).fst, hij ▸ B) else params j

/-- Definitional expansion of `updateBias`. -/
theorem updateBias_def (i : Fin N) :
    updateBias params i = fun B ↦
      WithLp.toLp 2 fun j : Fin N ↦
        if hij : j = i then WithLp.toLp 2 ((params j).fst, hij ▸ B) else params j := by rfl

/-- Updating layer `i`'s bias with its existing value returns `params`. -/
@[simp] theorem updateBias_self (i : Fin N) :
    updateBias params i (params i).snd = params := by
  ext j
  by_cases hij : j = i
  · subst hij; simp only [updateBias, WithLp.ofLp_toLp, ↓reduceDIte]; rfl
  · simp [updateBias, hij]

private noncomputable def singleLayerCLM (i : Fin N) :
    MatrixMlpLayerParam d k i →L[ℝ] MatrixMlpParams d k :=
  (PiLp.continuousLinearEquiv 2 ℝ (MatrixMlpLayerParam d k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦
      if hij : j = i then by subst hij; exact ContinuousLinearMap.id ℝ _ else 0)

private theorem singleLayerCLM_apply_self (i : Fin N) (q : MatrixMlpLayerParam d k i) :
    singleLayerCLM (d := d) (k := k) i q i = q := by
  simp [singleLayerCLM, PiLp.continuousLinearEquiv_symm_apply]

private theorem singleLayerCLM_apply_ne {i j : Fin N} (hne : j ≠ i)
    (q : MatrixMlpLayerParam d k i) : singleLayerCLM (d := d) (k := k) i q j = 0 := by
  simp [singleLayerCLM, PiLp.continuousLinearEquiv_symm_apply, hne]

private noncomputable def singleWeightCLM (i : Fin N) :
    LayerWeight d i →L[ℝ] MatrixMlpParams d k :=
  (singleLayerCLM i).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ
        (LayerWeight d i) (LayerBias d k i)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (LayerWeight d i)).prod 0)

private noncomputable def singleBiasCLM (i : Fin N) :
    LayerBias d k i →L[ℝ] MatrixMlpParams d k :=
  (singleLayerCLM i).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ
        (LayerWeight d i) (LayerBias d k i)).symm.toContinuousLinearMap.comp
      ((0 : LayerBias d k i →L[ℝ] LayerWeight d i).prod
        (ContinuousLinearMap.id ℝ (LayerBias d k i)))

private theorem hasFDerivAt_updateWeight (i : Fin N) :
    HasFDerivAt (updateWeight params i) (singleWeightCLM i) (params i).fst := by
  have heq : updateWeight params i =
      fun W ↦ params + singleWeightCLM i (W - (params i).fst) := by
    funext W; ext j
    rw [PiLp.add_apply]
    by_cases hij : j = i
    · subst hij
      simp only [updateWeight, WithLp.ofLp_toLp, ↓reduceDIte, singleWeightCLM,
        ContinuousLinearMap.comp_apply, singleLayerCLM_apply_self]
      apply WithLp.ofLp_injective 2
      ext r c <;> simp [WithLp.prodContinuousLinearEquiv_symm_apply]
    · simp only [updateWeight, WithLp.ofLp_toLp, hij, ↓reduceDIte, singleWeightCLM,
        ContinuousLinearMap.comp_apply, singleLayerCLM_apply_ne hij, add_zero]
  rw [heq]
  exact hasFDerivAt_congr_deriv'
    (((singleWeightCLM i).hasFDerivAt.comp (params i).fst
      ((hasFDerivAt_id (params i).fst).sub_const (params i).fst)).const_add params)
    (ContinuousLinearMap.comp_id _)

private theorem hasFDerivAt_updateBias (i : Fin N) :
    HasFDerivAt (updateBias params i) (singleBiasCLM i) (params i).snd := by
  have heq : updateBias params i =
      fun B ↦ params + singleBiasCLM i (B - (params i).snd) := by
    funext B; ext j
    rw [PiLp.add_apply]
    by_cases hij : j = i
    · subst hij
      simp only [updateBias, WithLp.ofLp_toLp, ↓reduceDIte, singleBiasCLM,
        ContinuousLinearMap.comp_apply, singleLayerCLM_apply_self]
      apply WithLp.ofLp_injective 2
      ext r c <;> simp [WithLp.prodContinuousLinearEquiv_symm_apply]
    · simp only [updateBias, WithLp.ofLp_toLp, hij, ↓reduceDIte, singleBiasCLM,
        ContinuousLinearMap.comp_apply, singleLayerCLM_apply_ne hij, add_zero]
  rw [heq]
  exact hasFDerivAt_congr_deriv'
    (((singleBiasCLM i).hasFDerivAt.comp (params i).snd
      ((hasFDerivAt_id (params i).snd).sub_const (params i).snd)).const_add params)
    (ContinuousLinearMap.comp_id _)

private theorem inner_singleWeightCLM (i : Fin N) (p : MatrixMlpParams d k) (dW : LayerWeight d i) :
    ⟪p, singleWeightCLM (d := d) (k := k) i dW⟫_ℝ = ⟪(p i).fst, dW⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change ⟪p i, singleLayerCLM i (WithLp.toLp 2 (dW, 0)) i⟫_ℝ = _
    rw [singleLayerCLM_apply_self, WithLp.prod_inner_apply]; simp
  · intro j _ hne
    change ⟪p j, singleLayerCLM i (WithLp.toLp 2 (dW, 0)) j⟫_ℝ = 0
    rw [singleLayerCLM_apply_ne hne, inner_zero_right]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private theorem inner_singleBiasCLM (i : Fin N) (p : MatrixMlpParams d k) (dB : LayerBias d k i) :
    ⟪p, singleBiasCLM (d := d) (k := k) i dB⟫_ℝ = ⟪(p i).snd, dB⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change ⟪p i, singleLayerCLM i (WithLp.toLp 2 (0, dB)) i⟫_ℝ = _
    rw [singleLayerCLM_apply_self, WithLp.prod_inner_apply]; simp
  · intro j _ hne
    change ⟪p j, singleLayerCLM i (WithLp.toLp 2 (0, dB)) j⟫_ℝ = 0
    rw [singleLayerCLM_apply_ne hne, inner_zero_right]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Reverse-mode gradient with respect to layer `i`'s weight matrix `W_i`. -/
theorem hasGradientAt_matrixMlpLoss_weight [NeZero N]
    (loss : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ → ℝ)
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N)
    (hh : ∀ (j : Fin N) r c,
      HasDerivAt (h j) (h' j (matrixMlpPreAct h X₀ params j r c))
        (matrixMlpPreAct h X₀ params j r c))
    (hloss : HasGradientAt loss G (matrixMlpOutput h X₀ params)) :
    HasGradientAt
      (fun W : LayerWeight d i ↦ loss (matrixMlpOutput h X₀ (updateWeight params i W)))
      (rightMulOp (matrixMlpAct h X₀ params i.castSucc)ᵀ
        (hadamardOp (matrixMlpDelta h h' X₀ params i)
          (matrixMlpBackSubst h h' X₀ params G i)))
      (params i).fst := by
  obtain ⟨L, hL, hL_eq⟩ := hasFDerivAt_matrixMlpLoss_inner h h' X₀ params loss G hh hloss
  rw [← updateWeight_self params i] at hL
  have hcomp := hL.comp (params i).fst (hasFDerivAt_updateWeight params i)
  rw [hasGradientAt_iff_hasFDerivAt_transposeDotOp]
  refine hasFDerivAt_congr_deriv' hcomp (ContinuousLinearMap.ext fun dW ↦ ?_)
  change L (singleWeightCLM i dW) = _
  rw [hL_eq, inner_singleWeightCLM, adjoint_matrixMlpMOp_apply]
  exact (transposeDotOp_apply_eq_inner _ dW).symm

/-- Forward-mode Fréchet derivative with respect to layer `i`'s weight matrix `W_i`. -/
theorem hasFDerivAt_matrixMlpLoss_weight [NeZero N]
    (loss : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ → ℝ)
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N)
    (hh : ∀ (j : Fin N) r c,
      HasDerivAt (h j) (h' j (matrixMlpPreAct h X₀ params j r c))
        (matrixMlpPreAct h X₀ params j r c))
    (hloss : HasGradientAt loss G (matrixMlpOutput h X₀ params)) :
    HasFDerivAt (fun W : LayerWeight d i ↦ loss (matrixMlpOutput h X₀ (updateWeight params i W)))
      ((transposeDotOp G).comp
        ((matrixMlpOutSpineOp h h' X₀ params i).comp
          ((hadamardOp (matrixMlpDelta h h' X₀ params i)).comp
            (rightMulOp (matrixMlpAct h X₀ params i.castSucc)))))
      (params i).fst := by
  rw [forward_eq_reverse_weight_op, ← hasGradientAt_iff_hasFDerivAt_transposeDotOp]
  exact hasGradientAt_matrixMlpLoss_weight h h' X₀ params loss G i hh hloss

/-- Reverse-mode gradient with respect to layer `i`'s bias matrix `B_i`. -/
theorem hasGradientAt_matrixMlpLoss_bias [NeZero N]
    (loss : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ → ℝ)
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N)
    (hh : ∀ (j : Fin N) r c,
      HasDerivAt (h j) (h' j (matrixMlpPreAct h X₀ params j r c))
        (matrixMlpPreAct h X₀ params j r c))
    (hloss : HasGradientAt loss G (matrixMlpOutput h X₀ params)) :
    HasGradientAt (fun B : LayerBias d k i ↦ loss (matrixMlpOutput h X₀ (updateBias params i B)))
      (hadamardOp (matrixMlpDelta h h' X₀ params i)
        (matrixMlpBackSubst h h' X₀ params G i))
      (params i).snd := by
  obtain ⟨L, hL, hL_eq⟩ := hasFDerivAt_matrixMlpLoss_inner h h' X₀ params loss G hh hloss
  rw [← updateBias_self params i] at hL
  have hcomp := hL.comp (params i).snd (hasFDerivAt_updateBias params i)
  rw [hasGradientAt_iff_hasFDerivAt_transposeDotOp]
  refine hasFDerivAt_congr_deriv' hcomp (ContinuousLinearMap.ext fun dB ↦ ?_)
  change L (singleBiasCLM i dB) = _
  rw [hL_eq, inner_singleBiasCLM, adjoint_matrixMlpMOp_apply]
  exact (transposeDotOp_apply_eq_inner _ dB).symm

/-- Forward-mode Fréchet derivative with respect to layer `i`'s bias matrix `B_i`. -/
theorem hasFDerivAt_matrixMlpLoss_bias [NeZero N]
    (loss : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ → ℝ)
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N)
    (hh : ∀ (j : Fin N) r c,
      HasDerivAt (h j) (h' j (matrixMlpPreAct h X₀ params j r c))
        (matrixMlpPreAct h X₀ params j r c))
    (hloss : HasGradientAt loss G (matrixMlpOutput h X₀ params)) :
    HasFDerivAt (fun B : LayerBias d k i ↦ loss (matrixMlpOutput h X₀ (updateBias params i B)))
      ((transposeDotOp G).comp
        ((matrixMlpOutSpineOp h h' X₀ params i).comp
          (hadamardOp (matrixMlpDelta h h' X₀ params i))))
      (params i).snd := by
  rw [forward_eq_reverse_bias_op, ← hasGradientAt_iff_hasFDerivAt_transposeDotOp]
  exact hasGradientAt_matrixMlpLoss_bias h h' X₀ params loss G i hh hloss

/-- The `i`-th weight block of `M† ((I - L)† \ g)` coincides with the reverse-mode weight
gradient. -/
theorem adjoint_matrixMlpMOp_backSubst_fst [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    (paramStateAdjoint (matrixMlpMOp h h' X₀ params)
        (matrixMlpBackSubst h h' X₀ params G) i).fst =
      rightMulOp (matrixMlpAct h X₀ params i.castSucc)ᵀ
        (hadamardOp (matrixMlpDelta h h' X₀ params i)
          (matrixMlpBackSubst h h' X₀ params G i)) := by
  rw [adjoint_matrixMlpMOp_apply]; rfl

/-- The `i`-th bias block of `M† ((I - L)† \ g)` coincides with the reverse-mode bias
gradient. -/
theorem adjoint_matrixMlpMOp_backSubst_snd [NeZero N]
    (G : Matrix (Fin (d (Fin.last N))) (Fin k) ℝ) (i : Fin N) :
    (paramStateAdjoint (matrixMlpMOp h h' X₀ params)
        (matrixMlpBackSubst h h' X₀ params G) i).snd =
      hadamardOp (matrixMlpDelta h h' X₀ params i)
        (matrixMlpBackSubst h h' X₀ params G i) := by
  rw [adjoint_matrixMlpMOp_apply]; rfl

end OperatorMatrixBackslash

section NonVacuity

/-- The half squared Frobenius norm `Y ↦ (1 / 2) ‖Y‖²` has Frobenius gradient `Y` at `Y`. -/
theorem hasGradientAt_half_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (Y : Matrix m n ℝ) :
    HasGradientAt (fun X : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2) Y Y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by positivity, fun X hX ↦ ?_⟩
  have hsq := @norm_add_sq_real (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace Y (X - Y)
  rw [add_sub_cancel] at hsq
  have hdiff : (1 / 2 : ℝ) * ‖X‖ ^ 2 - (1 / 2 : ℝ) * ‖Y‖ ^ 2 - ⟪Y, X - Y⟫_ℝ =
      (1 / 2 : ℝ) * ‖X - Y‖ ^ 2 := by linarith
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity), sq, ← mul_assoc]
  have hdist : ‖X - Y‖ < 2 * c := by simpa only [dist_eq_norm] using hX
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Concrete non-degenerate intended-domain witness: a 2-layer rectangular Matrix MLP with widths
`![2, 3, 2]`, batch size `2`, nonlinear activation `t ↦ t² + t`, nonzero input/weights/biases,
and half squared Frobenius loss satisfies every hypothesis of
`hasGradientAt_matrixMlpLoss_backslash` with a strictly nonzero parameter gradient. -/
theorem exists_nondegenerate_matrixMlp_backslash_gradient :
    let d : Fin 3 → ℕ := ![2, 3, 2]
    let h : Fin 2 → ℝ → ℝ := fun _ t ↦ t ^ 2 + t
    let h' : Fin 2 → ℝ → ℝ := fun _ t ↦ 2 * t + 1
    let loss : Matrix (Fin (d (Fin.last 2))) (Fin 2) ℝ → ℝ := fun Y ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2
    ∃ (X₀ : Matrix (Fin (d 0)) (Fin 2) ℝ) (params : MatrixMlpParams d 2),
      X₀ ≠ 0 ∧
      (∀ i : Fin 2, (params i).fst ≠ 0 ∧ (params i).snd ≠ 0) ∧
      (∀ (i : Fin 2) r c,
        HasDerivAt (h i) (h' i (matrixMlpPreAct h X₀ params i r c))
          (matrixMlpPreAct h X₀ params i r c)) ∧
      HasGradientAt loss (matrixMlpOutput h X₀ params) (matrixMlpOutput h X₀ params) ∧
      HasGradientAt (fun p : MatrixMlpParams d 2 ↦ loss (matrixMlpOutput h X₀ p))
        (paramStateAdjoint (matrixMlpMOp h h' X₀ params)
          (matrixMlpBackSubst h h' X₀ params (matrixMlpOutput h X₀ params)))
        params ∧
      paramStateAdjoint (matrixMlpMOp h h' X₀ params)
        (matrixMlpBackSubst h h' X₀ params (matrixMlpOutput h X₀ params)) ≠ 0 := by
  intro d h h' loss
  let X₀ : Matrix (Fin (d 0)) (Fin 2) ℝ := Matrix.of fun r c ↦ (r.val + 1 : ℝ) + (c.val : ℝ)
  let params : MatrixMlpParams d 2 := WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2
    (Matrix.of fun r c ↦ (r.val + 1 : ℝ) + (c.val : ℝ),
      Matrix.of fun r c ↦ (r.val + 1 : ℝ) + (c.val : ℝ))
  have hX₀_pos : ∀ r c, 0 < X₀ r c := fun r c ↦ by dsimp [X₀]; positivity
  have hW_pos : ∀ (i : Fin 2) r c, 0 < (params i).fst r c := fun i r c ↦ by
    dsimp [params]; positivity
  have hB_pos : ∀ (i : Fin 2) r c, 0 < (params i).snd r c := fun i r c ↦ by
    dsimp [params]; positivity
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ by
    have hlt := hX₀_pos ⟨0, by decide⟩ ⟨0, by decide⟩; rw [h0] at hlt; exact lt_irrefl 0 hlt
  have hparams_ne : ∀ i : Fin 2, (params i).fst ≠ 0 ∧ (params i).snd ≠ 0 := fun i ↦ by
    have hd1 : 0 < d i.succ := by fin_cases i <;> decide
    have hd0 : 0 < d i.castSucc := by fin_cases i <;> decide
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hlt := hW_pos i ⟨0, hd1⟩ ⟨0, hd0⟩; rw [h0] at hlt; exact lt_irrefl 0 hlt
    · have hlt := hB_pos i ⟨0, hd1⟩ ⟨0, by decide⟩; rw [h0] at hlt; exact lt_irrefl 0 hlt
  have hh : ∀ (i : Fin 2) r c,
      HasDerivAt (h i) (h' i (matrixMlpPreAct h X₀ params i r c))
        (matrixMlpPreAct h X₀ params i r c) := fun i r c ↦ by
    have hd := (hasDerivAt_pow 2 (matrixMlpPreAct h X₀ params i r c)).fun_add
      (hasDerivAt_id' (matrixMlpPreAct h X₀ params i r c))
    have hval : (2 : ℕ) * matrixMlpPreAct h X₀ params i r c ^ (2 - 1) + 1 =
        h' i (matrixMlpPreAct h X₀ params i r c) := by dsimp only [h']; push_cast; ring
    rwa [hval] at hd
  have hloss := hasGradientAt_half_frobenius_norm_sq (matrixMlpOutput h X₀ params)
  have hgrad := hasGradientAt_matrixMlpLoss_backslash h h' X₀ params loss
    (matrixMlpOutput h X₀ params) hh hloss
  have hact_pos : ∀ (i : Fin 3) r c, 0 < matrixMlpAct h X₀ params i r c := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun r c ↦ by simpa only [matrixMlpAct_zero] using hX₀_pos r c
    | succ i ih =>
      intro r c
      rw [matrixMlpAct_succ, Matrix.map_apply]
      have hmul : 0 ≤ ((params i).fst * matrixMlpAct h X₀ params i.castSucc) r c := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (le_of_lt (hW_pos i r s)) (le_of_lt (ih s c))
      have hpre := add_pos_of_nonneg_of_pos hmul (hB_pos i r c)
      exact add_pos (pow_pos hpre 2) hpre
  have hgrad_ne :
      paramStateAdjoint (matrixMlpMOp h h' X₀ params)
        (matrixMlpBackSubst h h' X₀ params (matrixMlpOutput h X₀ params)) ≠ 0 := fun h0 ↦ by
    have h2pos : 0 < d (lastLayer 2).succ := by rw [lastLayer_succ 2]; decide
    have hsnd :
        (paramStateAdjoint (matrixMlpMOp h h' X₀ params)
          (matrixMlpBackSubst h h' X₀ params (matrixMlpOutput h X₀ params))
          (lastLayer 2)).snd = 0 := by rw [h0]; rfl
    rw [adjoint_matrixMlpMOp_backSubst_snd, matrixMlpBackSubst_last, hadamardOp_apply] at hsnd
    have hentry := congrArg (fun M ↦ M ⟨0, h2pos⟩ ⟨0, by decide⟩) hsnd
    simp only [Matrix.hadamard_apply, Matrix.zero_apply, matRowCast_apply,
      matrixMlpDelta_apply, Matrix.map_apply, matrixMlpOutput_apply] at hentry
    have hmul : 0 ≤ ((params (lastLayer 2)).fst *
        matrixMlpAct h X₀ params (lastLayer 2).castSucc) ⟨0, h2pos⟩ ⟨0, by decide⟩ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun s _ ↦
        mul_nonneg (le_of_lt (hW_pos (lastLayer 2) _ s)) (le_of_lt (hact_pos _ s _))
    have hpre : 0 < matrixMlpPreAct h X₀ params (lastLayer 2) ⟨0, h2pos⟩ ⟨0, by decide⟩ := by
      rw [matrixMlpPreAct_apply]
      exact add_pos_of_nonneg_of_pos hmul (hB_pos (lastLayer 2) _ _)
    exact ne_of_gt (mul_pos (add_pos (mul_pos two_pos hpre) one_pos)
      (hact_pos (Fin.last 2) _ _)) hentry
  exact ⟨X₀, params, hX₀_ne, hparams_ne, hh, hloss, hgrad, hgrad_ne⟩

end NonVacuity

end Papers.arxiv_2303_15449
