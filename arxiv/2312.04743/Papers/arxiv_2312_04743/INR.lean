module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Liu, Peng Luo, Yan Ke, Dang Qian, Zhang
   Minqing, Mu Dejun, "Hiding Functions within Functions: Steganography by Implicit Neural
   Representations", arXiv:2312.04743, https://arxiv.org/abs/2312.04743. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Implicit Neural Representations, Data Representation, and Random Fourier Features

This module formalizes the implicit neural representation (INR) foundations from Sections III,
IV-B, and V-E of Liu–Luo–Ke–Dang–Zhang–Mu (`arXiv:2312.04743`), built on the canonical MLP
specification `TauCeti.Neuromanifold.MLPSpec` and `Cslib.MachineLearning.empiricalRisk`.

## Main definitions

* `Papers.arxiv_2312_04743.CoordinateDataset`: coordinate-feature dataset
  `{(x_i, y_i)}_{i=1}^n` (Section III-B, Section IV-B, `main.tex:137, 187`).
* `Papers.arxiv_2312_04743.squaredErrorLoss`: total squared Euclidean fitting loss
  `∑ i, ‖f (x_i) - y_i‖₂²` (Eq. (2), `main.tex:139`).
* `Papers.arxiv_2312_04743.imageSquaredErrorLoss`: 2D-coordinate RGB image fitting loss
  (Eq. (1), `main.tex:132`).
* `Papers.arxiv_2312_04743.rffEncode`: Random Fourier Features encoding
  `γ_B(x) = (cos(2πBx), sin(2πBx))` (Eq. (3), `main.tex:151`).
* `Papers.arxiv_2312_04743.inrSample`: sampling an MLP implicit neural representation on a
  finite set of coordinates (Eq. (8), Eq. (18), `main.tex:181, 308`).

## Main results

* `Papers.arxiv_2312_04743.squaredErrorLoss_eq_card_mul_empiricalRisk`: links Eq. (2) to
  `Cslib.MachineLearning.empiricalRisk`.
* `Papers.arxiv_2312_04743.squaredErrorLoss_eq_zero_iff`: zero loss characterizes exact
  interpolation of all coordinate-feature pairs.
* `Papers.arxiv_2312_04743.squaredErrorLoss_subdataset_le`: training on a subset of
  coordinates gives a lower bound on the full dataset loss (Section IV-B).
* `Papers.arxiv_2312_04743.rffEncode_norm_sq` and `rffEncode_inner`: RFF vectors lie on the
  sphere of radius `√m` and induce a shift-invariant cosine kernel depending only on `x - y`.
* `Papers.arxiv_2312_04743.continuous_mlp_realize`: MLPs with continuous hidden activations
  define continuous functions, and likewise when composed with RFF encoding.
-/

public section

open Matrix Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_04743

/-- A finite coordinate-feature dataset `{(x_i, y_i)}_{i=1}^n` with coordinates in `ℝ^d` and
features in `ℝ^c` (`main.tex:137, 187`). -/
@[ext]
structure CoordinateDataset (d c n : ℕ) where
  /-- Coordinate vector `x_i ∈ ℝ^d` of the `i`-th sample point. -/
  coord : Fin n → Fin d → ℝ
  /-- Target feature vector `y_i ∈ ℝ^c` of the `i`-th sample point. -/
  feature : Fin n → Fin c → ℝ

/-- Pointwise squared Euclidean loss `‖f(x) - y‖₂²` on a single coordinate-feature pair
`(x, y) ∈ ℝ^d × ℝ^c`. -/
noncomputable def pointSquaredLoss {d c : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (p : (Fin d → ℝ) × (Fin c → ℝ)) : ℝ :=
  ‖WithLp.toLp 2 (f p.1) - WithLp.toLp 2 p.2‖ ^ 2

/-- Pointwise squared Euclidean loss equals the sum of squared coordinate differences. -/
theorem pointSquaredLoss_eq_sum {d c : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (p : (Fin d → ℝ) × (Fin c → ℝ)) :
    pointSquaredLoss f p = ∑ j : Fin c, (f p.1 j - p.2 j) ^ 2 := by
  unfold pointSquaredLoss
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Pointwise squared Euclidean loss is nonnegative. -/
theorem pointSquaredLoss_nonneg {d c : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (p : (Fin d → ℝ) × (Fin c → ℝ)) :
    0 ≤ pointSquaredLoss f p := by
  unfold pointSquaredLoss
  positivity

/-- Pointwise squared Euclidean loss vanishes iff `f` matches the target feature at the point. -/
theorem pointSquaredLoss_eq_zero_iff {d c : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (p : (Fin d → ℝ) × (Fin c → ℝ)) :
    pointSquaredLoss f p = 0 ↔ f p.1 = p.2 := by
  rw [pointSquaredLoss_eq_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext j
    have hj := h j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hj]
  · intro h j _
    simp [h]

/-- General implicit neural representation squared-error loss `∑_{i=1}^n ‖f(x_i) - y_i‖₂²`
(Eq. (2), `main.tex:139`). -/
noncomputable def squaredErrorLoss {d c n : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (D : CoordinateDataset d c n) : ℝ :=
  ∑ i : Fin n, pointSquaredLoss f (D.coord i, D.feature i)

/-- The INR squared-error loss equals the double sum of squared coordinate residuals. -/
theorem squaredErrorLoss_eq_sum {d c n : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (D : CoordinateDataset d c n) :
    squaredErrorLoss f D = ∑ i : Fin n, ∑ j : Fin c, (f (D.coord i) j - D.feature i j) ^ 2 := by
  unfold squaredErrorLoss
  refine Finset.sum_congr rfl fun i _ ↦ pointSquaredLoss_eq_sum f (D.coord i, D.feature i)

/-- The INR squared-error loss is nonnegative. -/
theorem squaredErrorLoss_nonneg {d c n : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (D : CoordinateDataset d c n) :
    0 ≤ squaredErrorLoss f D :=
  Finset.sum_nonneg fun i _ ↦ pointSquaredLoss_nonneg f (D.coord i, D.feature i)

/-- The INR squared-error loss vanishes iff `f` interpolates every dataset pair `(x_i, y_i)`. -/
theorem squaredErrorLoss_eq_zero_iff {d c n : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (D : CoordinateDataset d c n) :
    squaredErrorLoss f D = 0 ↔ ∀ i : Fin n, f (D.coord i) = D.feature i := by
  unfold squaredErrorLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ pointSquaredLoss_nonneg f _)]
  simp only [Finset.mem_univ, forall_true_left, pointSquaredLoss_eq_zero_iff]

/-- The INR squared-error loss equals `n` times the empirical risk
(`Cslib.MachineLearning.empiricalRisk`) of `pointSquaredLoss` on the coordinate-feature pairs. -/
theorem squaredErrorLoss_eq_card_mul_empiricalRisk {d c n : ℕ} (hn : 0 < n)
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (D : CoordinateDataset d c n) :
    squaredErrorLoss f D =
      (n : ℝ) * Cslib.MachineLearning.empiricalRisk
        (fun (g : (Fin d → ℝ) → (Fin c → ℝ)) p ↦ pointSquaredLoss g p)
        (fun i ↦ (D.coord i, D.feature i)) f := by
  rw [Cslib.MachineLearning.empiricalRisk_eq_sum_div]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_div_cancel₀ _ hnr]
  rfl

/-- Restricting a coordinate-feature dataset to an injective subset of indices (Section IV-B,
`main.tex:187`). -/
def CoordinateDataset.subsample {d c n m : ℕ}
    (D : CoordinateDataset d c n) (idx : Fin m ↪ Fin n) : CoordinateDataset d c m where
  coord i := D.coord (idx i)
  feature i := D.feature (idx i)

/-- The squared-error loss on any subset of sample points is at most the full dataset loss
(Section IV-B, `main.tex:187`). -/
theorem squaredErrorLoss_subsample_le {d c n m : ℕ}
    (f : (Fin d → ℝ) → (Fin c → ℝ)) (D : CoordinateDataset d c n) (idx : Fin m ↪ Fin n) :
    squaredErrorLoss f (D.subsample idx) ≤ squaredErrorLoss f D := by
  unfold squaredErrorLoss CoordinateDataset.subsample
  have hmap : ∑ i : Fin m, pointSquaredLoss f (D.coord (idx i), D.feature (idx i)) =
      ∑ j ∈ Finset.univ.map idx, pointSquaredLoss f (D.coord j, D.feature j) := by
    rw [Finset.sum_map]
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ pointSquaredLoss_nonneg f _

/-- Single-image implicit representation loss `∑_{x,y} ‖f(x, y) - I[x, y]‖₂²` on a grid of
resolution `H × W` with pixel coordinates in `ℝ²` and RGB features in `ℝ³`
(Eq. (1), `main.tex:132`). -/
noncomputable def imageSquaredErrorLoss {H W : ℕ}
    (f : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (pixelCoord : Fin H → Fin W → Fin 2 → ℝ)
    (img : Fin H → Fin W → Fin 3 → ℝ) : ℝ :=
  ∑ r : Fin H, ∑ c : Fin W, pointSquaredLoss f (pixelCoord r c, img r c)

/-- The image INR loss is nonnegative. -/
theorem imageSquaredErrorLoss_nonneg {H W : ℕ}
    (f : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (pixelCoord : Fin H → Fin W → Fin 2 → ℝ)
    (img : Fin H → Fin W → Fin 3 → ℝ) :
    0 ≤ imageSquaredErrorLoss f pixelCoord img :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointSquaredLoss_nonneg _ _

/-- Flattening an `H × W` RGB image into a coordinate-feature dataset of size `H * W`
(Section III-B, `main.tex:137`). -/
def imageToDataset {H W : ℕ}
    (pixelCoord : Fin H → Fin W → Fin 2 → ℝ)
    (img : Fin H → Fin W → Fin 3 → ℝ) : CoordinateDataset 2 3 (H * W) where
  coord idx :=
    let rc := finProdFinEquiv.symm idx
    pixelCoord rc.1 rc.2
  feature idx :=
    let rc := finProdFinEquiv.symm idx
    img rc.1 rc.2

/-- The image INR loss (Eq. (1)) coincides with the general coordinate-feature loss (Eq. (2))
applied to the flattened pixel dataset (`main.tex:132, 139`). -/
theorem imageSquaredErrorLoss_eq_squaredErrorLoss {H W : ℕ}
    (f : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (pixelCoord : Fin H → Fin W → Fin 2 → ℝ)
    (img : Fin H → Fin W → Fin 3 → ℝ) :
    imageSquaredErrorLoss f pixelCoord img =
      squaredErrorLoss f (imageToDataset pixelCoord img) := by
  unfold imageSquaredErrorLoss squaredErrorLoss imageToDataset
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv
    (fun rc ↦ pointSquaredLoss f (pixelCoord rc.1 rc.2, img rc.1 rc.2))
    (fun idx ↦ pointSquaredLoss f
      (pixelCoord (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
       img (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))
    (fun rc ↦ by simp)

/-! ### Random Fourier Features (RFF) Encoding (Eq. (3), `main.tex:151`) -/

/-- Random Fourier Features (RFF) coordinate encoding
`γ_B(x) = (cos(2π B x), sin(2π B x)) ∈ ℝ^{2m}` for `B ∈ ℝ^{m × d}` and `x ∈ ℝ^d`
(Eq. (3), `main.tex:151`). -/
noncomputable def rffEncode {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin (2 * m) → ℝ :=
  fun k ↦
    if hk : k.val < m then
      Real.cos (2 * Real.pi * (B *ᵥ x) ⟨k.val, hk⟩)
    else
      Real.sin (2 * Real.pi * (B *ᵥ x) ⟨k.val - m, by omega⟩)

/-- The first `m` coordinates of `rffEncode B x` are `cos(2π (B x)_j)`. -/
@[simp]
theorem rffEncode_apply_lt {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (j : Fin m) :
    rffEncode B x ⟨j.val, by omega⟩ = Real.cos (2 * Real.pi * (B *ᵥ x) j) := by
  unfold rffEncode
  simp [j.isLt]

/-- The last `m` coordinates of `rffEncode B x` are `sin(2π (B x)_j)`. -/
@[simp]
theorem rffEncode_apply_add {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (j : Fin m) :
    rffEncode B x ⟨m + j.val, by omega⟩ = Real.sin (2 * Real.pi * (B *ᵥ x) j) := by
  unfold rffEncode
  have hnot : ¬ (m + j.val < m) := by omega
  simp only [hnot, dite_false]
  have hidx : (⟨m + j.val - m, by omega⟩ : Fin m) = j := by
    ext
    simp
  rw [hidx]

private theorem sum_fin_two_mul {m : ℕ} (g : Fin (2 * m) → ℝ) :
    ∑ k : Fin (2 * m), g k =
      ∑ j : Fin m, g ⟨j.val, by omega⟩ + ∑ j : Fin m, g ⟨m + j.val, by omega⟩ := by
  have heq : 2 * m = m + m := two_mul m
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr heq.symm)
  rw [← Fintype.sum_equiv e (fun s ↦ g (e s)) g (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg g (Fin.ext (by simp [e]))
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg g (Fin.ext (by simp [e, Nat.add_comm]))

/-- Every RFF feature vector `γ_B(x) ∈ ℝ^{2m}` has constant squared Euclidean norm `m`. -/
theorem rffEncode_norm_sq {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 (rffEncode B x)‖ ^ 2 = (m : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_fin_two_mul]
  simp only [rffEncode_apply_lt, rffEncode_apply_add]
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin m,
      Real.cos (2 * Real.pi * (B *ᵥ x) j) ^ 2 + Real.sin (2 * Real.pi * (B *ᵥ x) j) ^ 2 = 1 :=
    fun j ↦ Real.cos_sq_add_sin_sq _
  simp [h1]

/-- The Euclidean inner product of two RFF feature vectors is the shift-invariant cosine kernel
`∑_{j=1}^m cos(2π (B (x - y))_j)`, depending only on `x - y`. -/
theorem rffEncode_inner {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) (x y : Fin d → ℝ) :
    ⟪WithLp.toLp 2 (rffEncode B x), WithLp.toLp 2 (rffEncode B y)⟫ =
      ∑ j : Fin m, Real.cos (2 * Real.pi * (B *ᵥ (x - y)) j) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [sum_fin_two_mul]
  simp only [rffEncode_apply_lt, rffEncode_apply_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_sub, Pi.sub_apply, mul_sub, Real.cos_sub]
  ring

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + (fun x ↦ ∑ i ∈ s, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact hfa.add hfs

/-- The RFF encoding map `γ_B : ℝ^d → ℝ^{2m}` is continuous. -/
@[fun_prop]
theorem continuous_rffEncode {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    Continuous (rffEncode B) := by
  rw [continuous_pi_iff]
  intro k
  unfold rffEncode
  split_ifs with hk
  · have hcoord : Continuous fun x : Fin d → ℝ ↦ (B *ᵥ x) ⟨k.val, hk⟩ := by
      simpa [mulVec, dotProduct] using
        continuous_finset_sum_real Finset.univ
          (fun i (x : Fin d → ℝ) ↦ B ⟨k.val, hk⟩ i * x i)
          fun i _ ↦ continuous_const.mul (continuous_apply i)
    exact Real.continuous_cos.comp (continuous_const.mul hcoord)
  · have hcoord : Continuous fun x : Fin d → ℝ ↦ (B *ᵥ x) ⟨k.val - m, by omega⟩ := by
      simpa [mulVec, dotProduct] using
        continuous_finset_sum_real Finset.univ
          (fun i (x : Fin d → ℝ) ↦ B ⟨k.val - m, by omega⟩ i * x i)
          fun i _ ↦ continuous_const.mul (continuous_apply i)
    exact Real.continuous_sin.comp (continuous_const.mul hcoord)

/-! ### MLP Implicit Neural Representation Evaluation and Sampling (Eqs. (8), (18)) -/

/-- ReLU activation `t ↦ max 0 t` (`main.tex:153`). -/
def relu (t : ℝ) : ℝ := max 0 t

/-- ReLU is the identity on nonnegative inputs. -/
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t :=
  max_eq_right ht

/-- ReLU vanishes on nonpositive inputs. -/
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 :=
  max_eq_left ht

/-- ReLU at zero equals zero. -/
@[simp]
theorem relu_zero : relu 0 = 0 :=
  relu_of_nonneg le_rfl

/-- ReLU is continuous. -/
@[fun_prop]
theorem continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

/-- Sampling an MLP implicit neural representation `f_θ` on a finite set of coordinates
`{x_i}_{i=1}^n` (`INR_s`, Eq. (8) `main.tex:181` and Eq. (18) `main.tex:308`). -/
def inrSample {L n : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (coords : Fin n → Fin (A.width 0) → ℝ) : Fin n → Fin (A.width (Fin.last L)) → ℝ :=
  fun i ↦ A.realize θ (coords i)

/-- Sampling an MLP with an RFF coordinate front-end `γ_B` (`f_θ(γ_B(x))`, `main.tex:153`). -/
noncomputable def inrSampleRFF {L m d n : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (h₀ : A.width 0 = 2 * m) (B : Matrix (Fin m) (Fin d) ℝ) (θ : A.Parameters)
    (coords : Fin n → Fin d → ℝ) : Fin n → Fin (A.width (Fin.last L)) → ℝ :=
  inrSample A θ (fun i ↦ rffEncode B (coords i) ∘ Fin.cast h₀)

/-- If two parameter sets of `A` coincide, sampling on any coordinate set produces identical
outputs. -/
theorem inrSample_congr {L n : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    {θ₁ θ₂ : A.Parameters} (h : θ₁ = θ₂) (coords : Fin n → Fin (A.width 0) → ℝ) :
    inrSample A θ₁ coords = inrSample A θ₂ coords := by
  rw [h]

/-- If two parameter sets of `A` coincide, RFF-encoded sampling produces identical outputs. -/
theorem inrSampleRFF_congr {L m d n : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (h₀ : A.width 0 = 2 * m) (B : Matrix (Fin m) (Fin d) ℝ)
    {θ₁ θ₂ : A.Parameters} (h : θ₁ = θ₂) (coords : Fin n → Fin d → ℝ) :
    inrSampleRFF A h₀ B θ₁ coords = inrSampleRFF A h₀ B θ₂ coords := by
  rw [h]

/-- Prefix evaluations of an MLP with continuous hidden activations are continuous functions of
the input coordinates. -/
@[fun_prop]
theorem continuous_mlp_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (θ : A.Parameters) (i : Fin (L + 1)) :
    Continuous (fun x ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    simpa [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero] using continuous_id'
  | succ i ih =>
    rw [continuous_pi_iff]
    intro j
    have hlayer : Continuous (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [A.layerActivation_of_lt i hi]
        exact hact ⟨i.val, by omega⟩
      · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
        exact continuous_id
    have haff : Continuous fun x ↦
        ((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j + (θ i).2 j := by
      have hmv : Continuous fun x ↦ ((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j := by
        simpa [mulVec, dotProduct] using
          continuous_finset_sum_real Finset.univ
            (fun r x ↦ (θ i).1 j r * A.evalPrefix θ x i.castSucc r)
            fun r _ ↦ continuous_const.mul ((continuous_apply r).comp ih)
      exact hmv.add continuous_const
    have heq : (fun x ↦ A.evalPrefix θ x i.succ j) =
        A.layerActivation i ∘
          fun x ↦ ((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j + (θ i).2 j := by
      funext x
      simp [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
    rw [heq]
    exact hlayer.comp haff

/-- Every MLP with continuous hidden activations realizes a continuous function
`ℝ^{d_0} → ℝ^{d_L}` (`main.tex:63, 83`). -/
@[fun_prop]
theorem continuous_mlp_realize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (θ : A.Parameters) :
    Continuous (A.realize θ) := by
  have heq : A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) :=
    funext (A.realize_def θ)
  rw [heq]
  exact continuous_mlp_evalPrefix A hact θ (Fin.last L)

/-- Composing a continuous-activation MLP with RFF encoding produces a continuous function
`ℝ^d → ℝ^{d_L}` (`main.tex:153`). -/
@[fun_prop]
theorem continuous_rff_mlp_realize {L m d : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (h₀ : A.width 0 = 2 * m)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (B : Matrix (Fin m) (Fin d) ℝ) (θ : A.Parameters) :
    Continuous (fun x ↦ A.realize θ (rffEncode B x ∘ Fin.cast h₀)) := by
  have hcast : Continuous (fun v : Fin (2 * m) → ℝ ↦ v ∘ Fin.cast h₀) := by
    rw [continuous_pi_iff]
    intro i
    exact continuous_apply (Fin.cast h₀ i)
  exact (continuous_mlp_realize A hact θ).comp (hcast.comp (continuous_rffEncode B))

end Papers.arxiv_2312_04743
