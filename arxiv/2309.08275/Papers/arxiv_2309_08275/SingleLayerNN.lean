module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08275.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Real-Domain Single-Layer Neural Network Reformulation for IRS Channel Estimation

This module formalizes the real-domain single-layer neural network reformulation, phase-ambiguity
recovery characterization, and $1$-bit reflection conjugate-ambiguity analysis from Section III-B
of He Sun, Weidong Mei, Lipeng Zhu, and Rui Zhang, *"User Power Measurement Based IRS Channel
Estimation via Single-Layer Neural Network"* (`arXiv:2309.08275v1`):

1. **Realification isomorphism**: linear isometric equivalence `realifyVec` mapping
   $\boldsymbol{v} \in \mathbb{C}^{N+1}$ to
   $\boldsymbol{x} = [\mathrm{Re}(\boldsymbol{v})^T, \mathrm{Im}(\boldsymbol{v})^T]^T \in
   \mathbb{R}^{2N+2}$, together with `@[simp]` coordinate formulas for `realifyVec` and
   `realifyVec.symm`.
2. **Skew-block weight and real channel matrices**: block matrix constructor `skewBlockMatrix`
   and real-valued stacked channel matrix $\boldsymbol{R}_k$ (`realChannelMatrix`).
3. **Single-layer neural network**: real-valued two-hidden-neuron network `SingleLayerNN` with
   skew-block weight matrix $\boldsymbol{W}_k$ (`SingleLayerNN.weightMatrix`), associated complex
   channel vector $\boldsymbol{w}_k = \boldsymbol{w}_{1,k} + j\boldsymbol{w}_{2,k}$
   (`SingleLayerNN.complexWeights`), exact channel embedding (`SingleLayerNN.ofChannel`), hidden
   layer $[a_k, b_k]^T = \boldsymbol{x}^T \boldsymbol{W}_k$ (`SingleLayerNN.hiddenLayer`), and
   squared-norm output $\hat{p}_k(\boldsymbol{v}) = a_k^2 + b_k^2$ (`SingleLayerNN.forward`),
   establishing $a_k = \mathrm{Re}(\langle \boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}})$,
   $b_k = \mathrm{Im}(\langle \boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}})$, and
   $\hat{p}_k(\boldsymbol{v}) = |\langle \boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}}|^2$.
4. **Channel recovery up to common phase**: equality of forward outputs across all
   $\boldsymbol{x} \in \mathbb{R}^{2N+2}$ implies equality of rank-one channel covariance matrices
   $\boldsymbol{h}_k \boldsymbol{h}_k^H = \boldsymbol{w}_k \boldsymbol{w}_k^H$
   (`channelCov_eq_of_forall_forward_eq`) and $\boldsymbol{h}_k = e^{j\phi_k}\boldsymbol{w}_k$
   for some $\phi_k \in [0, 2\pi)$ (`channel_eq_exp_smul_of_forall_forward_eq`), together with
   its converse (`forall_forward_eq_of_channel_eq_exp_smul`).
5. **One-bit IRS phase-shift conjugate ambiguity**: for $\alpha = 1$, feasible reflection vectors
   satisfy $\boldsymbol{v}^* = \boldsymbol{v}$ (`one_bit_reflection_conj_eq_self`), yielding
   $p_k(\boldsymbol{v}) = |\langle \boldsymbol{v}, \boldsymbol{h}_k^* \rangle_{\mathbb{C}}|^2$
   (`one_bit_signalPower_conj_eq`, `one_bit_signalPower_conj_phase_eq`) and an explicit $N = 1$
   counterexample (`exists_one_bit_ambiguous_conj_channel`) where $\boldsymbol{w}_k =
   \boldsymbol{h}_k^*$ matches all $1$-bit power measurements without being a scalar phase
   multiple of $\boldsymbol{h}_k$.

## Main declarations

- `realifyVec`, `realifyVec_apply_castAdd`, `realifyVec_apply_natAdd`, `realifyVec_symm_apply`
- `skewBlockMatrix`, `realChannelMatrix`
- `SingleLayerNN`, `SingleLayerNN.weightMatrix`, `SingleLayerNN.complexWeights`,
  `SingleLayerNN.ofChannel`, `SingleLayerNN.hiddenLayer`, `SingleLayerNN.forward`,
  `SingleLayerNN.hiddenLayer_realifyVec_zero`, `SingleLayerNN.hiddenLayer_realifyVec_one`,
  `SingleLayerNN.forward_realifyVec`, `normSq_vecMul_realChannelMatrix`,
  `SingleLayerNN.forward_ofChannel`
- `channelCov_eq_of_forall_forward_eq`, `channel_eq_exp_smul_of_forall_forward_eq`,
  `forall_forward_eq_of_channel_eq_exp_smul`, `forall_forward_eq_iff_exists_exp_smul`
- `one_bit_reflection_conj_eq_self`, `one_bit_signalPower_conj_eq`,
  `one_bit_quadForm_channelCov_conj_eq`, `one_bit_signalPower_conj_phase_eq`,
  `exists_one_bit_ambiguous_conj_channel`

## Source correspondence

- Section III-B (`NN-enabled Channel Estimation`, `arXiv:2309.08275v1`):
  - Real-domain signal power reformulation:
    `realifyVec`, `realChannelMatrix`, `normSq_vecMul_realChannelMatrix`.
  - Single-layer NN architecture (`Fig. 2`, , ,
    ): `skewBlockMatrix`, `SingleLayerNN`, `SingleLayerNN.weightMatrix`,
    `SingleLayerNN.hiddenLayer`, `SingleLayerNN.forward`, `SingleLayerNN.forward_realifyVec`.
  - Channel recovery up to common phase (`Lemma 1`, --):
    `channelCov_eq_of_forall_forward_eq`, `channel_eq_exp_smul_of_forall_forward_eq`,
    `forall_forward_eq_of_channel_eq_exp_smul`.
  - One-bit IRS conjugate ambiguity (`Remark 1`, , ):
    `one_bit_reflection_conj_eq_self`, `one_bit_signalPower_conj_eq`,
    `one_bit_quadForm_channelCov_conj_eq`, `one_bit_signalPower_conj_phase_eq`,
    `exists_one_bit_ambiguous_conj_channel`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2309_08275

section Realification

/-- Simplification of `Fin.append` evaluated at `Fin.addNat`. -/
@[simp]
private lemma fin_append_addNat {n : ℕ} {α : Type*} (u v : Fin n → α) (r : Fin n) :
    Fin.append u v (Fin.addNat r n) = v r := by
  rw [← Fin.natAdd_eq_addNat, Fin.append_right]

/-- Helper splitting a sum over `Fin (2 * N + 2)` into the first `N + 1` indices and the second
`N + 1` indices. -/
private lemma sum_univ_two_mul_add_two {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : Fin (2 * N + 2) → M) :
    (∑ i : Fin (2 * N + 2), f i) =
      (∑ r : Fin (N + 1), f (Fin.cast (by omega) (Fin.castAdd (N + 1) r))) +
        (∑ r : Fin (N + 1), f (Fin.cast (by omega) (Fin.natAdd (N + 1) r))) := by
  have hcast :
      (∑ i : Fin (2 * N + 2), f i) =
        ∑ j : Fin ((N + 1) + (N + 1)), f (Fin.cast (by omega) j) := by
    refine Fintype.sum_equiv (finCongr (by omega)).symm _ _ fun i ↦ ?_
    rfl
  rw [hcast, Fin.sum_univ_add]

/-- Realification linear isometric equivalence mapping $\boldsymbol{v} \in \mathbb{C}^{N+1}$ to
$\boldsymbol{x} = [\mathrm{Re}(\boldsymbol{v})^T, \mathrm{Im}(\boldsymbol{v})^T]^T \in
\mathbb{R}^{2N+2}$. -/
noncomputable def realifyVec (N : ℕ) :
    EuclideanSpace ℂ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * N + 2)) where
  toFun v :=
    WithLp.toLp 2
      (Fin.append (fun r : Fin (N + 1) ↦ (v r).re) (fun r : Fin (N + 1) ↦ (v r).im) ∘
        Fin.cast (by omega))
  invFun x :=
    WithLp.toLp 2 fun r : Fin (N + 1) ↦
      ⟨x (Fin.cast (by omega) (Fin.castAdd (N + 1) r)),
        x (Fin.cast (by omega) (Fin.natAdd (N + 1) r))⟩
  left_inv v := by
    ext r
    simp
  right_inv x := by
    ext i
    have hi : Fin.cast (by omega : (N + 1) + (N + 1) = 2 * N + 2) (Fin.cast (by omega) i) = i :=
      Fin.ext rfl
    set j : Fin ((N + 1) + (N + 1)) := Fin.cast (by omega) i
    rw [← hi]
    cases j using Fin.addCases <;> simp
  map_add' u v := by
    ext i
    have hi : Fin.cast (by omega : (N + 1) + (N + 1) = 2 * N + 2) (Fin.cast (by omega) i) = i :=
      Fin.ext rfl
    set j : Fin ((N + 1) + (N + 1)) := Fin.cast (by omega) i
    rw [← hi]
    cases j using Fin.addCases <;> simp
  map_smul' c v := by
    ext i
    have hi : Fin.cast (by omega : (N + 1) + (N + 1) = 2 * N + 2) (Fin.cast (by omega) i) = i :=
      Fin.ext rfl
    set j : Fin ((N + 1) + (N + 1)) := Fin.cast (by omega) i
    rw [← hi]
    cases j using Fin.addCases <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.norm_sq_eq, sum_univ_two_mul_add_two N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring

/-- First $N + 1$ coordinates of `realifyVec N v` extract $\mathrm{Re}(v_r)$. -/
@[simp, grind =]
lemma realifyVec_apply_castAdd {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (v : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realifyVec N v (Fin.cast h (Fin.castAdd (N + 1) r)) = (v r).re := by
  dsimp [realifyVec]
  simp

/-- Second $N + 1$ coordinates of `realifyVec N v` extract $\mathrm{Im}(v_r)$ (written with
`Fin.addNat`). -/
@[simp, grind =]
lemma realifyVec_apply_addNat {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (v : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realifyVec N v (Fin.cast h (Fin.addNat r (N + 1))) = (v r).im := by
  dsimp [realifyVec]
  simp

/-- Second $N + 1$ coordinates of `realifyVec N v` extract $\mathrm{Im}(v_r)$ (written with
`Fin.natAdd`). -/
@[grind =]
lemma realifyVec_apply_natAdd {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (v : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realifyVec N v (Fin.cast h (Fin.natAdd (N + 1) r)) = (v r).im := by
  rw [Fin.natAdd_eq_addNat, realifyVec_apply_addNat]

/-- Coordinate formula for the inverse realification map `(realifyVec N).symm x`. -/
@[simp, grind =]
lemma realifyVec_symm_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * N + 2)))
    (r : Fin (N + 1)) :
    (realifyVec N).symm x r =
      ⟨x (Fin.cast (by omega) (Fin.castAdd (N + 1) r)),
        x (Fin.cast (by omega) (Fin.natAdd (N + 1) r))⟩ :=
  rfl

end Realification

section SkewBlockMatrix

/-- Skew-block matrix $\begin{bmatrix} \boldsymbol{w}_1 & \boldsymbol{w}_2 \\
\boldsymbol{w}_2 & -\boldsymbol{w}_1 \end{bmatrix} \in \mathbb{R}^{(2N+2) \times 2}$ formed
from two real vectors $\boldsymbol{w}_1, \boldsymbol{w}_2 \in \mathbb{R}^{N+1}$. -/
def skewBlockMatrix {N : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    Matrix (Fin (2 * N + 2)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.append (fun r : Fin (N + 1) ↦ ![w₁ r, w₂ r] j)
      (fun r : Fin (N + 1) ↦ ![w₂ r, -w₁ r] j) (Fin.cast (by omega) i)

/-- Definitional unfolding of `skewBlockMatrix`. -/
lemma skewBlockMatrix_def {N : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    skewBlockMatrix w₁ w₂ =
      Matrix.of fun i j ↦
        Fin.append (fun r : Fin (N + 1) ↦ ![w₁ r, w₂ r] j)
          (fun r : Fin (N + 1) ↦ ![w₂ r, -w₁ r] j) (Fin.cast (by omega) i) :=
  rfl

/-- Top-left block entry of `skewBlockMatrix w₁ w₂`. -/
@[simp, grind =]
lemma skewBlockMatrix_castAdd_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    skewBlockMatrix w₁ w₂ (Fin.cast h (Fin.castAdd (N + 1) r)) 0 = w₁ r := by
  dsimp [skewBlockMatrix]
  simp

/-- Top-right block entry of `skewBlockMatrix w₁ w₂`. -/
@[simp, grind =]
lemma skewBlockMatrix_castAdd_one {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    skewBlockMatrix w₁ w₂ (Fin.cast h (Fin.castAdd (N + 1) r)) 1 = w₂ r := by
  dsimp [skewBlockMatrix]
  simp

/-- Bottom-left block entry of `skewBlockMatrix w₁ w₂` (written with `Fin.addNat`). -/
@[simp, grind =]
lemma skewBlockMatrix_addNat_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    skewBlockMatrix w₁ w₂ (Fin.cast h (Fin.addNat r (N + 1))) 0 = w₂ r := by
  dsimp [skewBlockMatrix]
  simp

/-- Bottom-left block entry of `skewBlockMatrix w₁ w₂` (written with `Fin.natAdd`). -/
@[grind =]
lemma skewBlockMatrix_natAdd_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    skewBlockMatrix w₁ w₂ (Fin.cast h (Fin.natAdd (N + 1) r)) 0 = w₂ r := by
  rw [Fin.natAdd_eq_addNat, skewBlockMatrix_addNat_zero]

/-- Bottom-right block entry of `skewBlockMatrix w₁ w₂` (written with `Fin.addNat`). -/
@[simp, grind =]
lemma skewBlockMatrix_addNat_one {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    skewBlockMatrix w₁ w₂ (Fin.cast h (Fin.addNat r (N + 1))) 1 = -w₁ r := by
  dsimp [skewBlockMatrix]
  simp

/-- Bottom-right block entry of `skewBlockMatrix w₁ w₂` (written with `Fin.natAdd`). -/
@[grind =]
lemma skewBlockMatrix_natAdd_one {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    skewBlockMatrix w₁ w₂ (Fin.cast h (Fin.natAdd (N + 1) r)) 1 = -w₁ r := by
  rw [Fin.natAdd_eq_addNat, skewBlockMatrix_addNat_one]

/-- Real-valued stacked channel matrix $\boldsymbol{R}_k =
\begin{bmatrix} \mathrm{Re}(\boldsymbol{h}_k) & \mathrm{Im}(\boldsymbol{h}_k) \\
\mathrm{Im}(\boldsymbol{h}_k) & -\mathrm{Re}(\boldsymbol{h}_k) \end{bmatrix} \in
\mathbb{R}^{(2N+2) \times 2}$ associated with $\boldsymbol{h}_k \in \mathbb{C}^{N+1}$. -/
def realChannelMatrix {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    Matrix (Fin (2 * N + 2)) (Fin 2) ℝ :=
  skewBlockMatrix (WithLp.toLp 2 fun r ↦ (h r).re) (WithLp.toLp 2 fun r ↦ (h r).im)

/-- Definitional unfolding of `realChannelMatrix`. -/
lemma realChannelMatrix_def {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    realChannelMatrix h =
      skewBlockMatrix (WithLp.toLp 2 fun r ↦ (h r).re) (WithLp.toLp 2 fun r ↦ (h r).im) :=
  rfl

/-- Top-left block entry of `realChannelMatrix h`. -/
@[simp, grind =]
lemma realChannelMatrix_castAdd_zero {N : ℕ} (hd : (N + 1) + (N + 1) = 2 * N + 2)
    (h : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realChannelMatrix h (Fin.cast hd (Fin.castAdd (N + 1) r)) 0 = (h r).re := by
  rw [realChannelMatrix_def, skewBlockMatrix_castAdd_zero]

/-- Top-right block entry of `realChannelMatrix h`. -/
@[simp, grind =]
lemma realChannelMatrix_castAdd_one {N : ℕ} (hd : (N + 1) + (N + 1) = 2 * N + 2)
    (h : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realChannelMatrix h (Fin.cast hd (Fin.castAdd (N + 1) r)) 1 = (h r).im := by
  rw [realChannelMatrix_def, skewBlockMatrix_castAdd_one]

/-- Bottom-left block entry of `realChannelMatrix h` (written with `Fin.addNat`). -/
@[simp, grind =]
lemma realChannelMatrix_addNat_zero {N : ℕ} (hd : (N + 1) + (N + 1) = 2 * N + 2)
    (h : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realChannelMatrix h (Fin.cast hd (Fin.addNat r (N + 1))) 0 = (h r).im := by
  rw [realChannelMatrix_def, skewBlockMatrix_addNat_zero]

/-- Bottom-left block entry of `realChannelMatrix h` (written with `Fin.natAdd`). -/
@[grind =]
lemma realChannelMatrix_natAdd_zero {N : ℕ} (hd : (N + 1) + (N + 1) = 2 * N + 2)
    (h : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realChannelMatrix h (Fin.cast hd (Fin.natAdd (N + 1) r)) 0 = (h r).im := by
  rw [realChannelMatrix_def, skewBlockMatrix_natAdd_zero]

/-- Bottom-right block entry of `realChannelMatrix h` (written with `Fin.addNat`). -/
@[simp, grind =]
lemma realChannelMatrix_addNat_one {N : ℕ} (hd : (N + 1) + (N + 1) = 2 * N + 2)
    (h : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realChannelMatrix h (Fin.cast hd (Fin.addNat r (N + 1))) 1 = -(h r).re := by
  rw [realChannelMatrix_def, skewBlockMatrix_addNat_one]

/-- Bottom-right block entry of `realChannelMatrix h` (written with `Fin.natAdd`). -/
@[grind =]
lemma realChannelMatrix_natAdd_one {N : ℕ} (hd : (N + 1) + (N + 1) = 2 * N + 2)
    (h : EuclideanSpace ℂ (Fin (N + 1))) (r : Fin (N + 1)) :
    realChannelMatrix h (Fin.cast hd (Fin.natAdd (N + 1) r)) 1 = -(h r).re := by
  rw [realChannelMatrix_def, skewBlockMatrix_natAdd_one]

end SkewBlockMatrix

section SingleLayerNeuralNetwork

/-- Real-domain single-layer neural network for estimating a user's $(N + 1)$-dimensional stacked
channel, parameterized by real weight vectors $\boldsymbol{w}_{1,k}, \boldsymbol{w}_{2,k} \in
\mathbb{R}^{N+1}$. -/
@[ext]
structure SingleLayerNN (N : ℕ) where
  /-- First weight block $\boldsymbol{w}_{1,k} \in \mathbb{R}^{N+1}$ corresponding to
  $\mathrm{Re}(\boldsymbol{h}_k)$. -/
  realWeights : EuclideanSpace ℝ (Fin (N + 1))
  /-- Second weight block $\boldsymbol{w}_{2,k} \in \mathbb{R}^{N+1}$ corresponding to
  $\mathrm{Im}(\boldsymbol{h}_k)$. -/
  imagWeights : EuclideanSpace ℝ (Fin (N + 1))

/-- Default zero-initialized single-layer neural network. -/
instance (N : ℕ) : Inhabited (SingleLayerNN N) where
  default := ⟨0, 0⟩

/-- Skew-block weight matrix $\boldsymbol{W}_k \in \mathbb{R}^{(2N+2) \times 2}$ of `net`. -/
def SingleLayerNN.weightMatrix {N : ℕ} (net : SingleLayerNN N) :
    Matrix (Fin (2 * N + 2)) (Fin 2) ℝ :=
  skewBlockMatrix net.realWeights net.imagWeights

/-- Definitional unfolding of `SingleLayerNN.weightMatrix`. -/
lemma SingleLayerNN.weightMatrix_def {N : ℕ} (net : SingleLayerNN N) :
    net.weightMatrix = skewBlockMatrix net.realWeights net.imagWeights :=
  rfl

/-- Complex-valued channel estimate $\boldsymbol{w}_k = \boldsymbol{w}_{1,k} +
j\boldsymbol{w}_{2,k} \in \mathbb{C}^{N+1}$ represented by `net`. -/
def SingleLayerNN.complexWeights {N : ℕ} (net : SingleLayerNN N) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 fun r : Fin (N + 1) ↦ ⟨net.realWeights r, net.imagWeights r⟩

/-- Definitional unfolding of `SingleLayerNN.complexWeights`. -/
lemma SingleLayerNN.complexWeights_def {N : ℕ} (net : SingleLayerNN N) :
    net.complexWeights =
      WithLp.toLp 2 fun r : Fin (N + 1) ↦ ⟨net.realWeights r, net.imagWeights r⟩ :=
  rfl

/-- Coordinate evaluation of `SingleLayerNN.complexWeights`. -/
@[simp, grind =]
lemma SingleLayerNN.complexWeights_apply {N : ℕ} (net : SingleLayerNN N) (r : Fin (N + 1)) :
    net.complexWeights r = ⟨net.realWeights r, net.imagWeights r⟩ :=
  rfl

/-- Construct the exact-channel single-layer neural network from a complex channel vector
$\boldsymbol{h} \in \mathbb{C}^{N+1}$ so that $\boldsymbol{W}_k = \boldsymbol{R}_k$. -/
def SingleLayerNN.ofChannel {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) : SingleLayerNN N where
  realWeights := WithLp.toLp 2 fun r ↦ (h r).re
  imagWeights := WithLp.toLp 2 fun r ↦ (h r).im

/-- Definitional unfolding of `SingleLayerNN.ofChannel`. -/
lemma SingleLayerNN.ofChannel_def {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    SingleLayerNN.ofChannel h =
      ⟨WithLp.toLp 2 fun r ↦ (h r).re, WithLp.toLp 2 fun r ↦ (h r).im⟩ :=
  rfl

/-- The weight matrix of `SingleLayerNN.ofChannel h` equals `realChannelMatrix h`. -/
@[simp, grind =]
lemma SingleLayerNN.weightMatrix_ofChannel {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    (SingleLayerNN.ofChannel h).weightMatrix = realChannelMatrix h :=
  rfl

/-- Recovering complex weights from `SingleLayerNN.ofChannel h` returns `h`. -/
@[simp, grind =]
lemma SingleLayerNN.complexWeights_ofChannel {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    (SingleLayerNN.ofChannel h).complexWeights = h := by
  ext r; rfl

/-- Constructing a network from `net.complexWeights` recovers `net`. -/
@[simp, grind =]
lemma SingleLayerNN.ofChannel_complexWeights {N : ℕ} (net : SingleLayerNN N) :
    SingleLayerNN.ofChannel net.complexWeights = net := by
  ext r <;> rfl

/-- Two-neuron hidden layer output $[a_k, b_k]^T = \boldsymbol{x}^T \boldsymbol{W}_k \in
\mathbb{R}^2$ of `net` on input $\boldsymbol{x} \in \mathbb{R}^{2N+2}$. -/
def SingleLayerNN.hiddenLayer {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (net.weightMatrix.vecMul x.ofLp)

/-- Definitional unfolding of `SingleLayerNN.hiddenLayer`. -/
lemma SingleLayerNN.hiddenLayer_def {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    net.hiddenLayer x = WithLp.toLp 2 (net.weightMatrix.vecMul x.ofLp) :=
  rfl

/-- Coordinate evaluation of `SingleLayerNN.hiddenLayer`. -/
@[simp, grind =]
lemma SingleLayerNN.hiddenLayer_apply {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) (j : Fin 2) :
    net.hiddenLayer x j = net.weightMatrix.vecMul x.ofLp j :=
  rfl

/-- Scalar output $\hat{p}_k(\boldsymbol{v}) = a_k^2 + b_k^2 =
\|\boldsymbol{x}^T \boldsymbol{W}_k\|^2$ of the single-layer neural network `net`. -/
noncomputable def SingleLayerNN.forward {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) : ℝ :=
  ‖net.hiddenLayer x‖ ^ 2

/-- Definitional unfolding of `SingleLayerNN.forward`. -/
lemma SingleLayerNN.forward_def {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    net.forward x = ‖net.hiddenLayer x‖ ^ 2 :=
  rfl

/-- The forward output $\hat{p}_k(\boldsymbol{v}) \ge 0$ is always nonnegative. -/
lemma SingleLayerNN.forward_nonneg {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    0 ≤ net.forward x :=
  sq_nonneg _

/-- Expansion of `SingleLayerNN.forward` as $a_k^2 + b_k^2$. -/
lemma SingleLayerNN.forward_eq_sum_sq {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    net.forward x = (net.hiddenLayer x 0) ^ 2 + (net.hiddenLayer x 1) ^ 2 := by
  rw [SingleLayerNN.forward_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- First hidden neuron output equals $\mathrm{Re}(\langle \boldsymbol{v}, \boldsymbol{w}_k
\rangle_{\mathbb{C}})$ when $\boldsymbol{x} = \mathrm{realify}(\boldsymbol{v})$. -/
theorem SingleLayerNN.hiddenLayer_realifyVec_zero {N : ℕ} (net : SingleLayerNN N)
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    (net.hiddenLayer (realifyVec N v)) 0 = (⟪v, net.complexWeights⟫_ℂ).re := by
  rw [SingleLayerNN.hiddenLayer_apply, Matrix.vecMul, dotProduct, sum_univ_two_mul_add_two N,
    SingleLayerNN.weightMatrix_def]
  simp_rw [realifyVec_apply_castAdd, skewBlockMatrix_castAdd_zero, skewBlockMatrix_natAdd_zero]
  rw [PiLp.inner_apply, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [realifyVec_apply_natAdd]
  simp only [RCLike.inner_apply, starRingEnd_apply, Complex.mul_re]
  dsimp [SingleLayerNN.complexWeights]
  ring

/-- Second hidden neuron output equals $\mathrm{Im}(\langle \boldsymbol{v}, \boldsymbol{w}_k
\rangle_{\mathbb{C}})$ when $\boldsymbol{x} = \mathrm{realify}(\boldsymbol{v})$. -/
theorem SingleLayerNN.hiddenLayer_realifyVec_one {N : ℕ} (net : SingleLayerNN N)
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    (net.hiddenLayer (realifyVec N v)) 1 = (⟪v, net.complexWeights⟫_ℂ).im := by
  rw [SingleLayerNN.hiddenLayer_apply, Matrix.vecMul, dotProduct, sum_univ_two_mul_add_two N,
    SingleLayerNN.weightMatrix_def]
  simp_rw [realifyVec_apply_castAdd, skewBlockMatrix_castAdd_one, skewBlockMatrix_natAdd_one]
  rw [PiLp.inner_apply, Complex.im_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [realifyVec_apply_natAdd]
  simp only [RCLike.inner_apply, starRingEnd_apply, Complex.mul_im]
  dsimp [SingleLayerNN.complexWeights]
  ring

/-- Forward pass of `net` on `realifyVec N v` equals the complex signal power
$|\langle \boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}}|^2$. -/
theorem SingleLayerNN.forward_realifyVec {N : ℕ} (net : SingleLayerNN N)
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    net.forward (realifyVec N v) = signalPower net.complexWeights v := by
  rw [SingleLayerNN.forward_eq_sum_sq, SingleLayerNN.hiddenLayer_realifyVec_zero,
    SingleLayerNN.hiddenLayer_realifyVec_one, signalPower_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- Forward pass of `net` on `realifyVec N v` expressed as the real part of the covariance
quadratic form $\mathrm{Re}(\boldsymbol{v}^H \boldsymbol{w}_k \boldsymbol{w}_k^H
\boldsymbol{v})$. -/
theorem SingleLayerNN.forward_realifyVec_eq_re_quadForm {N : ℕ} (net : SingleLayerNN N)
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    net.forward (realifyVec N v) =
      (star v.ofLp ⬝ᵥ (channelCov net.complexWeights).mulVec v.ofLp).re := by
  rw [SingleLayerNN.forward_realifyVec, signalPower_eq_re_quadForm]

/-- Forward pass of `net` on any real vector $\boldsymbol{x} \in \mathbb{R}^{2N+2}$ equals
`signalPower net.complexWeights ((realifyVec N).symm x)`. -/
theorem SingleLayerNN.forward_eq {N : ℕ} (net : SingleLayerNN N)
    (x : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    net.forward x = signalPower net.complexWeights ((realifyVec N).symm x) := by
  conv_lhs => rw [← (realifyVec N).apply_symm_apply x]
  exact net.forward_realifyVec ((realifyVec N).symm x)

/-- Real-domain reformulation of received signal power:
$\|\boldsymbol{x}^T \boldsymbol{R}_k\|^2 = p_k(\boldsymbol{v})$. -/
theorem normSq_vecMul_realChannelMatrix {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1)))
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    ‖WithLp.toLp 2 ((realChannelMatrix h).vecMul (realifyVec N v).ofLp)‖ ^ 2 =
      signalPower h v := by
  have hnet := (SingleLayerNN.ofChannel h).forward_realifyVec v
  simpa [SingleLayerNN.forward_def, SingleLayerNN.hiddenLayer_def] using hnet

/-- Evaluating the exact-channel network `SingleLayerNN.ofChannel h` on `realifyVec N v`
recovers $p_k(\boldsymbol{v}) = |\langle \boldsymbol{v}, \boldsymbol{h}_k \rangle_{\mathbb{C}}|^2$.
-/
theorem SingleLayerNN.forward_ofChannel {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1)))
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    (SingleLayerNN.ofChannel h).forward (realifyVec N v) = signalPower h v := by
  rw [SingleLayerNN.forward_realifyVec, SingleLayerNN.complexWeights_ofChannel]

end SingleLayerNeuralNetwork

section ChannelRecoveryLemma

/-- Polarization helper: a complex square matrix whose quadratic form vanishes identically is the
zero matrix. -/
private lemma eq_zero_of_forall_star_dotProduct_mulVec_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ v : Fin n → ℂ, star v ⬝ᵥ A.mulVec v = 0) :
    A = 0 := by
  have hbilin : ∀ u v : Fin n → ℂ, star u ⬝ᵥ A.mulVec v = 0 := by
    intro u v
    have h1 :
        (star u ⬝ᵥ A.mulVec v) + (star v ⬝ᵥ A.mulVec u) = 0 := by
      have huv := hA (u + v)
      have hexp :
          star (u + v) ⬝ᵥ A.mulVec (u + v) =
            (star u ⬝ᵥ A.mulVec u) + (star u ⬝ᵥ A.mulVec v) +
              (star v ⬝ᵥ A.mulVec u) + (star v ⬝ᵥ A.mulVec v) := by
        simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        ring
      rw [hexp, hA u, hA v, zero_add, add_zero] at huv
      exact huv
    have h2 :
        (-Complex.I) * (star u ⬝ᵥ A.mulVec v) + Complex.I * (star v ⬝ᵥ A.mulVec u) = 0 := by
      have hiuv := hA (Complex.I • u + v)
      have hexp :
          star (Complex.I • u + v) ⬝ᵥ A.mulVec (Complex.I • u + v) =
            (star (Complex.I • u) ⬝ᵥ A.mulVec (Complex.I • u)) +
              (-Complex.I) * (star u ⬝ᵥ A.mulVec v) +
              Complex.I * (star v ⬝ᵥ A.mulVec u) +
              (star v ⬝ᵥ A.mulVec v) := by
        simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_add,
          Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [hexp, hA (Complex.I • u), hA v, zero_add, add_zero] at hiuv
      exact hiuv
    have hvu : star v ⬝ᵥ A.mulVec u = -(star u ⬝ᵥ A.mulVec v) := eq_neg_of_add_eq_zero_right h1
    rw [hvu] at h2
    have hmul : (-2 * Complex.I) * (star u ⬝ᵥ A.mulVec v) = 0 := by
      calc (-2 * Complex.I) * (star u ⬝ᵥ A.mulVec v)
        _ = (-Complex.I) * (star u ⬝ᵥ A.mulVec v) +
              Complex.I * -(star u ⬝ᵥ A.mulVec v) := by ring
        _ = 0 := h2
    have hne : (-2 * Complex.I : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  ext r s
  have hrs := hbilin (Pi.single r 1) (Pi.single s 1)
  have hmul : A.mulVec (Pi.single s (1 : ℂ)) = fun i ↦ A i s := by
    ext i
    simp [Matrix.mulVec]
  rw [hmul] at hrs
  have hdot : star (Pi.single r (1 : ℂ)) ⬝ᵥ (fun i ↦ A i s) = A r s := by
    simp only [dotProduct, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdot] at hrs
  exact hrs

/-- If the single-layer NN forward output matches $\|\boldsymbol{x}^T \boldsymbol{R}_k\|^2$
for all $\boldsymbol{x} \in \mathbb{R}^{2N+2}$, then the rank-one channel covariance matrices
coincide: $\boldsymbol{h}_k \boldsymbol{h}_k^H = \boldsymbol{w}_k \boldsymbol{w}_k^H$. -/
theorem channelCov_eq_of_forall_forward_eq {N : ℕ} (net : SingleLayerNN N)
    (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hEq : ∀ x : EuclideanSpace ℝ (Fin (2 * N + 2)),
      net.forward x = ‖WithLp.toLp 2 ((realChannelMatrix h).vecMul x.ofLp)‖ ^ 2) :
    channelCov h = channelCov net.complexWeights := by
  have hDiff : channelCov h - channelCov net.complexWeights = 0 := by
    refine eq_zero_of_forall_star_dotProduct_mulVec_eq_zero _ fun v ↦ ?_
    have hv := hEq (realifyVec N (WithLp.toLp 2 v))
    rw [net.forward_realifyVec, normSq_vecMul_realChannelMatrix] at hv
    have hquad :
        star v ⬝ᵥ (channelCov h).mulVec v =
          star v ⬝ᵥ (channelCov net.complexWeights).mulVec v := by
      have h1 := quadForm_channelCov_eq h (WithLp.toLp 2 v)
      have h2 := quadForm_channelCov_eq net.complexWeights (WithLp.toLp 2 v)
      rw [h1, h2, hv]
    simp only [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero, hquad]
  exact sub_eq_zero.mp hDiff

/-- If the single-layer NN forward output matches $\|\boldsymbol{x}^T \boldsymbol{R}_k\|^2$
for all $\boldsymbol{x} \in \mathbb{R}^{2N+2}$, then $\boldsymbol{h}_k = e^{j\phi_k}
\boldsymbol{w}_k$ for some phase $\phi_k \in [0, 2\pi)$. -/
theorem channel_eq_exp_smul_of_forall_forward_eq {N : ℕ} (net : SingleLayerNN N)
    (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hEq : ∀ x : EuclideanSpace ℝ (Fin (2 * N + 2)),
      net.forward x = ‖WithLp.toLp 2 ((realChannelMatrix h).vecMul x.ofLp)‖ ^ 2) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      h = Complex.exp ((φ : ℂ) * Complex.I) • net.complexWeights := by
  set w := net.complexWeights
  have hcov : channelCov h = channelCov w := channelCov_eq_of_forall_forward_eq net h hEq
  by_cases hw : w = 0
  · refine ⟨0, le_rfl, Real.two_pi_pos, ?_⟩
    rw [hw, smul_zero]
    ext r
    have hrr : h r * star (h r) = 0 := by
      have hentry := congr_arg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦ M r r) hcov
      simpa [channelCov_apply, hw] using hentry
    rcases mul_eq_zero.mp hrr with hr | hr
    · exact hr
    · exact star_eq_zero.mp hr
  · have hex : ∃ r₀ : Fin (N + 1), w r₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hw (by ext r; exact hnone r)
    obtain ⟨r₀, hr₀⟩ := hex
    have hdiag : h r₀ * star (h r₀) = w r₀ * star (w r₀) := by
      have hentry := congr_arg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦ M r₀ r₀) hcov
      simpa [channelCov_apply] using hentry
    have hhr₀ : h r₀ ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hdiag
      rcases mul_eq_zero.mp hdiag.symm with hw0 | hw0
      · exact hr₀ hw0
      · exact hr₀ (star_eq_zero.mp hw0)
    set c : ℂ := h r₀ / w r₀
    have hnorm_c : ‖c‖ = 1 := by
      have hnorm_eq : ‖h r₀‖ = ‖w r₀‖ := by
        have hmul : (Complex.normSq (h r₀) : ℂ) = (Complex.normSq (w r₀) : ℂ) := by
          simpa [← starRingEnd_apply, Complex.mul_conj] using hdiag
        have hnsq : Complex.normSq (h r₀) = Complex.normSq (w r₀) := by exact_mod_cast hmul
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hnsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnsq
      rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hr₀)]
    have hsmul : h = c • w := by
      ext r
      have hrr₀ : h r * star (h r₀) = w r * star (w r₀) := by
        have hentry := congr_arg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦ M r r₀) hcov
        simpa [channelCov_apply] using hentry
      have hne_denom : star (h r₀) * w r₀ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hhr₀) hr₀
      apply mul_right_cancel₀ hne_denom
      calc h r * (star (h r₀) * w r₀)
        _ = (h r * star (h r₀)) * w r₀ := by ring
        _ = (w r * star (w r₀)) * w r₀ := by rw [hrr₀]
        _ = w r * (w r₀ * star (w r₀)) := by ring
        _ = w r * (h r₀ * star (h r₀)) := by rw [hdiag]
        _ = (c * w r₀) * w r * star (h r₀) := by
          dsimp [c]
          rw [div_mul_cancel₀ _ hr₀]
          ring
        _ = (c * w r) * (star (h r₀) * w r₀) := by ring
    let φ : ℝ := if 0 ≤ c.arg then c.arg else c.arg + 2 * Real.pi
    have hφ0 : 0 ≤ φ := by
      dsimp [φ]
      split_ifs with harg
      · exact harg
      · have hnegpi : -Real.pi < c.arg := Complex.neg_pi_lt_arg c
        linarith [Real.pi_pos]
    have hφ2pi : φ < 2 * Real.pi := by
      dsimp [φ]
      split_ifs with harg
      · have hlepi : c.arg ≤ Real.pi := Complex.arg_le_pi c
        linarith [Real.pi_pos]
      · have hlt : c.arg < 0 := lt_of_not_ge harg
        linarith
    have hexp : Complex.exp ((φ : ℂ) * Complex.I) = c := by
      have hpolar : Complex.exp ((c.arg : ℂ) * Complex.I) = c := by
        have hmul := Complex.norm_mul_exp_arg_mul_I c
        rw [hnorm_c, Complex.ofReal_one, one_mul] at hmul
        exact hmul
      dsimp [φ]
      split_ifs with harg
      · exact hpolar
      · push_cast
        rw [add_mul, Complex.exp_add, hpolar]
        have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by ring
        rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
    exact ⟨φ, hφ0, hφ2pi, hexp ▸ hsmul⟩

/-- Converse of the channel recovery characterization: scaling `net.complexWeights` by any unit
phase $e^{j\phi}$ preserves the forward output on all real inputs $\boldsymbol{x} \in
\mathbb{R}^{2N+2}$. -/
theorem forall_forward_eq_of_channel_eq_exp_smul {N : ℕ} (net : SingleLayerNN N)
    (h : EuclideanSpace ℂ (Fin (N + 1))) {φ : ℝ}
    (hEq : h = Complex.exp ((φ : ℂ) * Complex.I) • net.complexWeights) :
    ∀ x : EuclideanSpace ℝ (Fin (2 * N + 2)),
      net.forward x = ‖WithLp.toLp 2 ((realChannelMatrix h).vecMul x.ofLp)‖ ^ 2 := by
  intro x
  have hx : x = realifyVec N ((realifyVec N).symm x) := ((realifyVec N).apply_symm_apply x).symm
  rw [hx, net.forward_realifyVec, normSq_vecMul_realChannelMatrix, hEq, signalPower_apply,
    signalPower_apply, inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Equivalence between identical forward outputs across all $\boldsymbol{x} \in
\mathbb{R}^{2N+2}$ and $\boldsymbol{h}_k = e^{j\phi_k}\boldsymbol{w}_k$ for some
$\phi_k \in [0, 2\pi)$. -/
theorem forall_forward_eq_iff_exists_exp_smul {N : ℕ} (net : SingleLayerNN N)
    (h : EuclideanSpace ℂ (Fin (N + 1))) :
    (∀ x : EuclideanSpace ℝ (Fin (2 * N + 2)),
      net.forward x = ‖WithLp.toLp 2 ((realChannelMatrix h).vecMul x.ofLp)‖ ^ 2) ↔
      ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
        h = Complex.exp ((φ : ℂ) * Complex.I) • net.complexWeights := by
  refine ⟨channel_eq_exp_smul_of_forall_forward_eq net h, ?_⟩
  rintro ⟨φ, _, _, hEq⟩
  exact forall_forward_eq_of_channel_eq_exp_smul net h hEq

end ChannelRecoveryLemma

section OneBitRemark

/-- Under $1$-bit IRS phase quantization ($\alpha = 1$), every feasible extended reflection vector
$\boldsymbol{v}$ is real-valued and hence satisfies $\boldsymbol{v}^* = \boldsymbol{v}$. -/
theorem one_bit_reflection_conj_eq_self {N : ℕ} {θ : Fin N → ℝ} (hθ : IsP1Feasible 1 θ) :
    star (extReflectionVec θ).ofLp = (extReflectionVec θ).ofLp := by
  ext r
  refine Fin.cases ?_ ?_ r
  · simp
  · intro i
    have h01 := exp_mul_I_mem_neg_one_one_of_mem_phaseAlphabet_one (hθ i)
    have hconj :
        extReflectionVec θ i.succ = star (Complex.exp ((θ i : ℂ) * Complex.I)) := by
      rw [extReflectionVec_succ, ← starRingEnd_apply, ← Complex.exp_conj]
      simp
    rw [Pi.star_apply, hconj, star_star]
    rcases h01 with hneg | hpos
    · rw [hneg]
      simp
    · rw [hpos]
      simp

/-- Under $1$-bit IRS phase quantization ($\alpha = 1$), conjugating the stacked channel vector
$\boldsymbol{h}_k \mapsto \boldsymbol{h}_k^*$ leaves the received signal power
$p_k(\boldsymbol{v})$ unchanged for every feasible reflection vector $\boldsymbol{v}$. -/
theorem one_bit_signalPower_conj_eq {N : ℕ} {θ : Fin N → ℝ} (hθ : IsP1Feasible 1 θ)
    (h : EuclideanSpace ℂ (Fin (N + 1))) :
    signalPower (WithLp.toLp 2 (star h.ofLp)) (extReflectionVec θ) =
      signalPower h (extReflectionVec θ) := by
  have hv : star (extReflectionVec θ).ofLp = (extReflectionVec θ).ofLp :=
    one_bit_reflection_conj_eq_self hθ
  have hinner :
      ⟪extReflectionVec θ, WithLp.toLp 2 (star h.ofLp)⟫_ℂ = star ⟪extReflectionVec θ, h⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hvr : star (extReflectionVec θ r) = extReflectionVec θ r :=
      congr_fun hv r
    simp only [RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
    rw [hvr]
    exact mul_comm _ _
  rw [signalPower_apply, signalPower_apply, hinner, norm_star]

/-- Quadratic-form version of the $1$-bit conjugate invariance identity:
$\boldsymbol{v}^H (\boldsymbol{h}_k \boldsymbol{h}_k^H) \boldsymbol{v} =
\boldsymbol{v}^H (\boldsymbol{h}_k^* \boldsymbol{h}_k^T) \boldsymbol{v}$ for every $1$-bit
feasible reflection configuration. -/
theorem one_bit_quadForm_channelCov_conj_eq {N : ℕ} {θ : Fin N → ℝ} (hθ : IsP1Feasible 1 θ)
    (h : EuclideanSpace ℂ (Fin (N + 1))) :
    star (extReflectionVec θ).ofLp ⬝ᵥ
        (channelCov h).mulVec (extReflectionVec θ).ofLp =
      star (extReflectionVec θ).ofLp ⬝ᵥ
        (channelCov (WithLp.toLp 2 (star h.ofLp))).mulVec (extReflectionVec θ).ofLp := by
  rw [quadForm_channelCov_eq, quadForm_channelCov_eq, one_bit_signalPower_conj_eq hθ h]

/-- Under $1$-bit IRS phase quantization ($\alpha = 1$), if the conjugate channel
$\boldsymbol{h}_k^*$ is estimated as $e^{j\phi_k}\boldsymbol{w}_k$, then $\boldsymbol{w}_k$
produces the exact same received signal power $p_k(\boldsymbol{v})$ as $\boldsymbol{h}_k$ on
every feasible reflection configuration. -/
theorem one_bit_signalPower_conj_phase_eq {N : ℕ} {θ : Fin N → ℝ} (hθ : IsP1Feasible 1 θ)
    (h w : EuclideanSpace ℂ (Fin (N + 1))) {φ : ℝ}
    (hw : WithLp.toLp 2 (star h.ofLp) = Complex.exp ((φ : ℂ) * Complex.I) • w) :
    signalPower w (extReflectionVec θ) = signalPower h (extReflectionVec θ) := by
  rw [← one_bit_signalPower_conj_eq hθ h, hw, signalPower_apply, signalPower_apply,
    inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Equivalent form of `one_bit_signalPower_conj_phase_eq` written with
$\boldsymbol{h}_k = e^{-j\phi_k}\boldsymbol{w}_k^*$. -/
theorem one_bit_signalPower_conj_phase_eq' {N : ℕ} {θ : Fin N → ℝ} (hθ : IsP1Feasible 1 θ)
    (h w : EuclideanSpace ℂ (Fin (N + 1))) {φ : ℝ}
    (hw : h = Complex.exp (-(φ : ℂ) * Complex.I) • WithLp.toLp 2 (star w.ofLp)) :
    signalPower w (extReflectionVec θ) = signalPower h (extReflectionVec θ) := by
  refine one_bit_signalPower_conj_phase_eq hθ h w (φ := φ) ?_
  ext r
  have hr := congr_arg (fun u : EuclideanSpace ℂ (Fin (N + 1)) ↦ u r) hw
  have hexp :
      star (Complex.exp (-(φ : ℂ) * Complex.I)) = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← starRingEnd_apply, ← Complex.exp_conj]
    simp
  rw [PiLp.toLp_apply, Pi.star_apply, hr, PiLp.smul_apply, smul_eq_mul, star_mul, hexp,
    PiLp.toLp_apply, Pi.star_apply, star_star]
  simp [PiLp.smul_apply, mul_comm]

/-- Counterexample for $N = 1, \alpha = 1$: exhibiting $\boldsymbol{h}, \boldsymbol{w} \in
\mathbb{C}^2$ (namely $\boldsymbol{h} = [1, j]^T$ and $\boldsymbol{w} = [1, -j]^T$) that yield
identical received signal power across all $1$-bit feasible IRS configurations yet do not satisfy
$\boldsymbol{h} = e^{j\phi}\boldsymbol{w}$ for any $\phi \in \mathbb{R}$. -/
theorem exists_one_bit_ambiguous_conj_channel :
    ∃ h w : EuclideanSpace ℂ (Fin 2),
      (∀ θ : Fin 1 → ℝ, IsP1Feasible 1 θ →
        signalPower w (extReflectionVec θ) = signalPower h (extReflectionVec θ)) ∧
      ¬ ∃ φ : ℝ, h = Complex.exp ((φ : ℂ) * Complex.I) • w := by
  refine ⟨WithLp.toLp 2 ![1, Complex.I], WithLp.toLp 2 ![1, -Complex.I], ?_, ?_⟩
  · intro θ hθ
    have hw :
        WithLp.toLp 2 (star (WithLp.toLp 2 ![1, Complex.I] : EuclideanSpace ℂ (Fin 2)).ofLp) =
          (WithLp.toLp 2 ![1, -Complex.I] : EuclideanSpace ℂ (Fin 2)) := by
      ext r
      fin_cases r <;> simp
    rw [← hw]
    exact one_bit_signalPower_conj_eq hθ (WithLp.toLp 2 ![1, Complex.I])
  · rintro ⟨φ, hEq⟩
    have h0 := congr_arg (fun u : EuclideanSpace ℂ (Fin 2) ↦ (u 0).re) hEq
    have h1 := congr_arg (fun u : EuclideanSpace ℂ (Fin 2) ↦ (u 1).im) hEq
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.one_re, Complex.I_im] at h0 h1
    have h0' : 1 = (Complex.exp ((φ : ℂ) * Complex.I)).re := by simpa using h0
    have h1' : 1 = -(Complex.exp ((φ : ℂ) * Complex.I)).re := by
      simpa [Complex.mul_im] using h1
    linarith

end OneBitRemark

section BenchmarkSanityCheck

/-- Concrete sanity check on `SingleLayerNN.ofChannel`: for $N = 1$, stacked channel
$\boldsymbol{h} = [1, j]^T$, and $1$-bit reflection angle $\theta_0 = 2\pi$ (so $\boldsymbol{v} =
[1, 1]^T$), the real-domain network forward pass equals $|\langle \boldsymbol{v}, \boldsymbol{h}
\rangle_{\mathbb{C}}|^2 = |1 + j|^2 = 2$. -/
theorem singleLayerNN_forward_example :
    (SingleLayerNN.ofChannel (WithLp.toLp 2 ![1, Complex.I])).forward
      (realifyVec 1 (extReflectionVec ![2 * Real.pi])) = 2 := by
  rw [SingleLayerNN.forward_ofChannel, signalPower_apply, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  have hv1 : extReflectionVec ![2 * Real.pi] (0 : Fin 1).succ = 1 := by
    rw [extReflectionVec_succ]
    simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
  rw [extReflectionVec_zero, hv1]
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

end BenchmarkSanityCheck

end Papers.arxiv_2309_08275
