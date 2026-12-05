module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Drucker, Itamar Zimerman, "Efficient
   Skip Connections Realization for Secure Inference on Encrypted Data", arXiv:2306.06736,
   https://arxiv.org/abs/2306.06736, DOI: https://doi.org/10.1007/978-3-031-34671-2_5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2306_06736.ChainIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Dirac Parameterization and Zero HE Inference-Depth Overhead

Formalizes the Dirac parameterization identity and its homomorphic encryption inference cost
properties from Section 3.1 (`main.tex:387`, `402`) of Drucker and Zimerman (`arXiv:2306.06736`):

- Standard ResNet residual layer: `y = x + σ(W ⊙ x)` (`resnetLayer`).
- Matrix/linear Dirac parameterization: `y = σ((diag(a) I + W) ⊙ x) = σ(diag(a) x + W ⊙ x)`
  (`diracWeight`, `diracLinearLayer`, `diracLinearLayer_eq_add`, `diracLinearLayer_eq_pointwise`).
- Stride-1 multi-channel 2D convolutional Dirac parameterization (`ConvKernel2D`, `conv2D`,
  `diracConvKernel2D`, `diracConv2DLayer_eq_add`) matching ResNet50's stride-1 convolutions
  (`main.tex:402`), plus the `1 × 1` convolution specialization (`conv2D_one_by_one`).
- Zero HE inference overhead (`dirac_zero_extra_depth_and_cost`): folding `diag(a) I + W` in
  cleartext prior to secure inference gives identical `CIdx`, bootstrap count, and rescale count to
  a plain skip-less layer, whereas a standard ResNet skip layer strictly incurs alignment cost by
  Observation 1 (`resnet_skip_incurs_alignment_overhead`).
-/

public section

namespace Papers.arxiv_2306_06736

universe u v

/-! ### Linear / Matrix Dirac Parameterization -/

/-- Standard ResNet residual layer `y = x + σ(lin x)` (`main.tex:387`). -/
@[expose] def resnetLayer {α : Type u} [Add α] (σ : α → α) (lin : α → α) (x : α) : α :=
  x + σ (lin x)

/-- Plain (skip-less) layer `y = σ(lin x)`. -/
@[expose] def plainLayer {α : Type u} (σ : α → α) (lin : α → α) (x : α) : α :=
  σ (lin x)

/-- Effective cleartext weight matrix `diag(a) I + W` for Dirac parameterization
(`main.tex:387`). -/
def diracWeight {R : Type u} {ι : Type v} [Semiring R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (W : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.diagonal a * (1 : Matrix ι ι R) + W

/-- `diag(a) I + W` simplifies to `diag(a) + W`. -/
theorem diracWeight_eq {R : Type u} {ι : Type v} [Semiring R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (W : Matrix ι ι R) :
    diracWeight a W = Matrix.diagonal a + W := by
  simp only [diracWeight, Matrix.mul_one]

/-- Dirac-parameterized linear layer `y = σ((diag(a) I + W) x)` (`main.tex:387`). -/
def diracLinearLayer {R : Type u} {ι : Type v} [Semiring R] [Fintype ι] [DecidableEq ι]
    (σ : (ι → R) → (ι → R)) (a : ι → R) (W : Matrix ι ι R) (x : ι → R) : ι → R :=
  σ ((diracWeight a W).mulVec x)

/-- **Dirac parameterization identity (matrix form, `main.tex:387`)**:
`σ((diag(a) I + W) x) = σ(diag(a) x + W x)`. -/
theorem diracLinearLayer_eq_add {R : Type u} {ι : Type v} [Semiring R] [Fintype ι] [DecidableEq ι]
    (σ : (ι → R) → (ι → R)) (a : ι → R) (W : Matrix ι ι R) (x : ι → R) :
    diracLinearLayer σ a W x = σ ((Matrix.diagonal a).mulVec x + W.mulVec x) := by
  simp only [diracLinearLayer, diracWeight_eq, Matrix.add_mulVec]

/-- Entrywise form of the Dirac parameterization identity (`main.tex:387`):
`σ((diag(a) I + W) x) = σ(fun i ↦ a i * x i + (W.mulVec x) i)`. -/
theorem diracLinearLayer_eq_pointwise {R : Type u} {ι : Type v} [Semiring R] [Fintype ι]
    [DecidableEq ι] (σ : (ι → R) → (ι → R)) (a : ι → R) (W : Matrix ι ι R) (x : ι → R) :
    diracLinearLayer σ a W x = σ (fun i ↦ a i * x i + W.mulVec x i) := by
  rw [diracLinearLayer_eq_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Matrix.mulVec_diagonal]

/-- Setting `a = 0` recovers the standard skip-less layer `σ(W x)`. -/
theorem diracLinearLayer_zero_a {R : Type u} {ι : Type v} [Semiring R] [Fintype ι] [DecidableEq ι]
    (σ : (ι → R) → (ι → R)) (W : Matrix ι ι R) (x : ι → R) :
    diracLinearLayer σ 0 W x = plainLayer σ W.mulVec x := by
  rw [diracLinearLayer_eq_pointwise, plainLayer]
  congr 1
  funext i
  simp only [Pi.zero_apply, zero_mul, zero_add]

/-- Identity initialization (`a = 1`, `W = 0`): `σ((diag(1) I + 0) x) = σ x`. -/
theorem diracLinearLayer_identity_init {R : Type u} {ι : Type v} [Semiring R] [Fintype ι]
    [DecidableEq ι] (σ : (ι → R) → (ι → R)) (x : ι → R) :
    diracLinearLayer σ 1 0 x = σ x := by
  rw [diracLinearLayer_eq_pointwise]
  congr 1
  funext i
  simp only [Pi.one_apply, one_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero]

/-! ### Stride-1 Multi-Channel 2D Convolutional Dirac Parameterization -/

/-- Multi-channel 2D feature map of shape `(C, H, W)` with entries in `R`. -/
abbrev FeatureMap2D (R : Type u) (C H W : ℕ) : Type u :=
  Fin C → Fin H → Fin W → R

/-- Odd-sized `(2 * kh + 1) × (2 * kw + 1)` 2D convolutional kernel mapping `C_in` input channels
to `C_out` output channels (`kh = kw = 0` gives `1 × 1` convolution; `kh = kw = 1` gives `3 × 3`
convolution as in ResNet50, `main.tex:402`). -/
@[ext]
structure ConvKernel2D (R : Type u) (C_out C_in kh kw : ℕ) where
  /-- Kernel tensor entries indexed by `(outChannel, inChannel, dy, dx)`. -/
  weight : Fin C_out → Fin C_in → Fin (2 * kh + 1) → Fin (2 * kw + 1) → R

/-- Entrywise sum of two 2D convolutional kernels of matching dimensions. -/
def addConvKernel2D {R : Type u} [Add R] {C_out C_in kh kw : ℕ}
    (K₁ K₂ : ConvKernel2D R C_out C_in kh kw) : ConvKernel2D R C_out C_in kh kw where
  weight co ci di dj := K₁.weight co ci di dj + K₂.weight co ci di dj

/-- Center-tap Dirac delta 2D convolutional kernel scaled per channel by `a : Fin C → R`
(`main.tex:387`, `402`). -/
def diracConvKernel2D {R : Type u} [Zero R] {C kh kw : ℕ} (a : Fin C → R) :
    ConvKernel2D R C C kh kw where
  weight co ci di dj := if co = ci ∧ di.1 = kh ∧ dj.1 = kw then a co else 0

/-- Channel-wise diagonal scaling `diag(a) X` on a 2D feature map. -/
def channelScale {R : Type u} [Mul R] {C H W : ℕ} (a : Fin C → R)
    (X : FeatureMap2D R C H W) : FeatureMap2D R C H W :=
  fun c i j ↦ a c * X c i j

/-- Zero-padded same-size stride-1 2D multi-channel convolution `K ⊙ X`. -/
def conv2D {R : Type u} [Semiring R] {C_out C_in H W kh kw : ℕ}
    (K : ConvKernel2D R C_out C_in kh kw) (X : FeatureMap2D R C_in H W) :
    FeatureMap2D R C_out H W :=
  fun co i j ↦
    ∑ ci : Fin C_in, ∑ di : Fin (2 * kh + 1), ∑ dj : Fin (2 * kw + 1),
      if h₁ : kh ≤ i.1 + di.1 ∧ i.1 + di.1 < H + kh then
        if h₂ : kw ≤ j.1 + dj.1 ∧ j.1 + dj.1 < W + kw then
          K.weight co ci di dj *
            X ci ⟨i.1 + di.1 - kh, by omega⟩ ⟨j.1 + dj.1 - kw, by omega⟩
        else 0
      else 0

/-- Stride-1 2D convolution is additive in the kernel. -/
theorem conv2D_addKernel {R : Type u} [Semiring R] {C_out C_in H W kh kw : ℕ}
    (K₁ K₂ : ConvKernel2D R C_out C_in kh kw) (X : FeatureMap2D R C_in H W) :
    conv2D (addConvKernel2D K₁ K₂) X = conv2D K₁ X + conv2D K₂ X := by
  funext co i j
  simp only [conv2D, addConvKernel2D, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ci _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun di _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dj _ ↦ ?_
  split_ifs
  · exact add_mul _ _ _
  · simp
  · simp

/-- Convolving a feature map with the center-tap Dirac kernel `diracConvKernel2D a` acts as
exact channel-wise scaling `channelScale a X`. -/
theorem conv2D_diracConvKernel2D {R : Type u} [Semiring R] {C H W kh kw : ℕ}
    (a : Fin C → R) (X : FeatureMap2D R C H W) :
    conv2D (diracConvKernel2D (kh := kh) (kw := kw) a) X = channelScale a X := by
  funext co i j
  simp only [conv2D, diracConvKernel2D, channelScale]
  let centerI : Fin (2 * kh + 1) := ⟨kh, by omega⟩
  let centerJ : Fin (2 * kw + 1) := ⟨kw, by omega⟩
  rw [Finset.sum_eq_single co]
  · rw [Finset.sum_eq_single centerI]
    · rw [Finset.sum_eq_single centerJ]
      · have h₁ : kh ≤ i.1 + centerI.1 ∧ i.1 + centerI.1 < H + kh := by
          dsimp only [centerI]; exact ⟨by omega, by omega⟩
        have h₂ : kw ≤ j.1 + centerJ.1 ∧ j.1 + centerJ.1 < W + kw := by
          dsimp only [centerJ]; exact ⟨by omega, by omega⟩
        split_ifs with h₁'
        · have hi : (⟨i.1 + centerI.1 - kh, by omega⟩ : Fin H) = i := by
            ext; dsimp only [centerI]; omega
          have hj : (⟨j.1 + centerJ.1 - kw, by omega⟩ : Fin W) = j := by
            ext; dsimp only [centerJ]; omega
          rw [hi, hj]
        · exact (h₁' ⟨rfl, rfl, rfl⟩).elim
      · intro dj _ hdj
        have hne : dj.1 ≠ kw := fun h ↦ hdj (Fin.ext h)
        split_ifs <;> simp_all
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro di _ hdi
      refine Finset.sum_eq_zero fun dj _ ↦ ?_
      have hne : di.1 ≠ kh := fun h ↦ hdi (Fin.ext h)
      split_ifs <;> simp_all
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro ci _ hci
    refine Finset.sum_eq_zero fun di _ ↦ Finset.sum_eq_zero fun dj _ ↦ ?_
    split_ifs <;> simp_all
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Dirac parameterization identity (2D stride-1 convolutional form, `main.tex:387`, `402`)**:
for any nonlinearity+BN function `σ`, convolving with the cleartext-folded kernel
`diracConvKernel2D a + K` yields `σ(channelScale a X + conv2D K X)`. -/
theorem diracConv2DLayer_eq_add {R : Type u} [Semiring R] {C H W kh kw : ℕ}
    (σ : FeatureMap2D R C H W → FeatureMap2D R C H W)
    (a : Fin C → R) (K : ConvKernel2D R C C kh kw) (X : FeatureMap2D R C H W) :
    σ (conv2D (addConvKernel2D (diracConvKernel2D a) K) X) =
      σ (channelScale a X + conv2D K X) := by
  rw [conv2D_addKernel, conv2D_diracConvKernel2D]

/-- Specialization of `conv2D` to `1 × 1` convolutions (`kh = kw = 0`, used on the shared-source
dimension-matching branches in `main.tex:402`): pointwise linear channel mixing. -/
theorem conv2D_one_by_one {R : Type u} [Semiring R] {C_out C_in H W : ℕ}
    (K : ConvKernel2D R C_out C_in 0 0) (X : FeatureMap2D R C_in H W)
    (co : Fin C_out) (i : Fin H) (j : Fin W) :
    conv2D K X co i j = ∑ ci : Fin C_in, K.weight co ci 0 0 * X ci i j := by
  unfold conv2D
  refine Finset.sum_congr rfl fun ci _ ↦ ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have h₁ : 0 ≤ i.1 + (0 : Fin 1).1 ∧ i.1 + (0 : Fin 1).1 < H + 0 := ⟨Nat.zero_le _, by omega⟩
  have h₂ : 0 ≤ j.1 + (0 : Fin 1).1 ∧ j.1 + (0 : Fin 1).1 < W + 0 := ⟨Nat.zero_le _, by omega⟩
  split_ifs
  · rfl
  · contradiction

/-! ### Zero HE Inference-Depth Overhead vs. Standard ResNet Skip Connection -/

/-- Evaluation of a cleartext-weighted linear/convolutional layer (multiplicative depth `δ_lin`)
followed by a polynomial activation+BN map `σ` (multiplicative depth `δ_act`) on a leveled
ciphertext without bootstrapping: advances `CIdx` by `δ_lin + δ_act` and incurs `δ_lin + δ_act`
post-multiplication `ReScale` operations and `0` `Bootstrap` operations. -/
def evalPlainLayerHE {C : Type u} (lin : C → C) (σ : C → C) (δ_lin δ_act : ℕ)
    (x : LeveledCiphertext C) : LeveledOpResult C where
  out := ⟨σ (lin x.val), x.cidx + δ_lin + δ_act⟩
  cost := ⟨δ_lin + δ_act, 0⟩

/-- **Zero HE inference overhead of Dirac parameterization (`main.tex:387`)**:
because `diag(a) I + W` (or `diracConvKernel2D a + K`) is folded in cleartext into a single
effective linear operator before encrypted inference, evaluating a Dirac-parameterized layer has
the exact same output `CIdx` and exact same `OpCost` (rescales and bootstraps) as evaluating a
plain skip-less layer of the same dimensions. -/
theorem dirac_zero_extra_depth_and_cost {R : Type u} {ι : Type v} [Semiring R] [Fintype ι]
    [DecidableEq ι] (σ : (ι → R) → (ι → R)) (a : ι → R) (W : Matrix ι ι R)
    (δ_lin δ_act : ℕ) (x : LeveledCiphertext (ι → R)) :
    (evalPlainLayerHE (diracWeight a W).mulVec σ δ_lin δ_act x).out.cidx =
      (evalPlainLayerHE W.mulVec σ δ_lin δ_act x).out.cidx ∧
    (evalPlainLayerHE (diracWeight a W).mulVec σ δ_lin δ_act x).cost =
      (evalPlainLayerHE W.mulVec σ δ_lin δ_act x).cost ∧
    (evalPlainLayerHE (diracWeight a W).mulVec σ δ_lin δ_act x).out.val =
      σ ((Matrix.diagonal a).mulVec x.val + W.mulVec x.val) := by
  refine ⟨rfl, rfl, ?_⟩
  exact diracLinearLayer_eq_add σ a W x.val

/-- Same zero-overhead property for 2D stride-1 convolutional Dirac parameterization
(`main.tex:387`, `402`). -/
theorem diracConv2D_zero_extra_depth_and_cost {R : Type u} [Semiring R] {C H W kh kw : ℕ}
    (σ : FeatureMap2D R C H W → FeatureMap2D R C H W)
    (a : Fin C → R) (K : ConvKernel2D R C C kh kw)
    (δ_lin δ_act : ℕ) (x : LeveledCiphertext (FeatureMap2D R C H W)) :
    (evalPlainLayerHE (conv2D (addConvKernel2D (diracConvKernel2D a) K)) σ δ_lin δ_act x).out.cidx =
      (evalPlainLayerHE (conv2D K) σ δ_lin δ_act x).out.cidx ∧
    (evalPlainLayerHE (conv2D (addConvKernel2D (diracConvKernel2D a) K)) σ δ_lin δ_act x).cost =
      (evalPlainLayerHE (conv2D K) σ δ_lin δ_act x).cost ∧
    (evalPlainLayerHE (conv2D (addConvKernel2D (diracConvKernel2D a) K)) σ δ_lin δ_act x).out.val =
      σ (channelScale a x.val + conv2D K x.val) := by
  refine ⟨rfl, rfl, ?_⟩
  exact diracConv2DLayer_eq_add σ a K x.val

/-- Contrast with a standard ResNet skip layer `y = x + σ(W ⊙ x)` (`main.tex:383`, `387`):
whenever the linear+activation subnetwork consumes positive multiplicative depth (`0 < δ_lin +
δ_act`), the skip connection mismatches `CIdx` and strictly incurs alignment cost under every
alignment strategy, strictly exceeding Dirac parameterization's zero alignment overhead. -/
theorem resnet_skip_incurs_alignment_overhead {C : Type u} [Add C] (s : AlignStrategy)
    (lin σ : C → C) {δ_lin δ_act : ℕ} (hpos : 0 < δ_lin + δ_act) (x : LeveledCiphertext C) :
    let f := fun c ↦ (evalPlainLayerHE lin σ δ_lin δ_act c).out
    0 < (heSkipConnection s f x).cost.rescales ∨
      0 < (heSkipConnection s f x).cost.bootstraps := by
  intro f
  apply observation_3_1_part2_alignment_cost s f x
  change x.cidx ≠ x.cidx + δ_lin + δ_act
  omega

/-- Non-degenerate intended-domain witness for 2D stride-1 convolutional Dirac parameterization:
on a `2`-channel `2 × 2` feature map with a `3 × 3` kernel (`kh = kw = 1`), the folded Dirac
kernel `diracConvKernel2D a + K` strictly differs from `K`, yet `diracConv2DLayer_eq_add` holds
identically with zero extra HE chain-index depth. -/
theorem diracConv2D_nonvacuous :
    let a : Fin 2 → ℤ := ![2, 3]
    let K : ConvKernel2D ℤ 2 2 1 1 := ⟨fun _ _ _ _ ↦ 1⟩
    let X : FeatureMap2D ℤ 2 2 2 := fun c i j ↦ (c.1 : ℤ) + (i.1 : ℤ) + (j.1 : ℤ) + 1
    let σ : FeatureMap2D ℤ 2 2 2 → FeatureMap2D ℤ 2 2 2 := fun Y c i j ↦ Y c i j * Y c i j
    addConvKernel2D (diracConvKernel2D a) K ≠ K ∧
      σ (conv2D (addConvKernel2D (diracConvKernel2D a) K) X) =
        σ (channelScale a X + conv2D K X) := by
  intro a K X σ
  refine ⟨?_, diracConv2DLayer_eq_add σ a K X⟩
  intro h
  have hentry := congrFun (congrFun (congrFun (congrFun (congrArg ConvKernel2D.weight h) 0) 0) 1) 1
  simp [addConvKernel2D, diracConvKernel2D, a, K] at hentry

end Papers.arxiv_2306_06736
